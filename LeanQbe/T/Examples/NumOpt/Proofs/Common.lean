/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.Float64ModelBridge
public import LeanQbe.T.Examples.NumOpt.Spec.Wire
public import LeanQbe.T.Examples.NumOpt.Spec.BwenConvergence
public import LeanQbe.T.Logic.FrameCalc.HeadRules
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalc.Std.ArrayView
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Common`: Shared IEEE-754 Bridge, LP64 Struct Layouts & Certified Witnesses

Zero-Mathlib (`<= std3`), `FastInterp`-free shared library for all NumOpt Pillar 4 WP proofs:
1. **`floatResultRel` & IEEE-754 finiteness/overflow/bracketing bridges** connecting `FC.Head`'s
   `floatResultRel .d` directly to `Float64ModelBridge` (`f64Add`, `f64Sub`, `f64Mul`, `f64Div`,
   `f64Sqrt`, `ivNextUp`, `ivNextDn`, `sqrt_bracket_rat`).
2. **Exact SysV LP64 C0 struct memory predicates** (`BwenProbStruct`/`BwenProbMem`,
   `BwenCertOutStruct`/`BwenCertOutMem`, `BwenSolveCfgStruct`/`BwenSolveCfgMem`,
   `BwenSolveStateStruct`/`BwenSolveStateMem`), verified byte-for-byte against `bwen_checker.h`
   and `bwen_solver.h`.
3. **Unified Tier-1 + Tier-2 Optimality & Dual-Sphere Witness (`UnifiedCertWitness`)** connecting
   `Wire.UnifiedProb` to BOTH `UnifiedProb.weak_duality`/`dual_gap_sphere` AND Tier-1
   `BwenDuality.BwenProblem` optimality gap + `universal_dual_sphere`.
4. **Shared `List` / `finSum` / `u32` word-view lemmas** for Rump dot-product & wire loops.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.GrindCheckers.Common
open Float.Model

/-! ## 1. IEEE-754 `floatResultRel` & Overflow/Bracketing Lemmas -/

public section

/-- Bit constants matching `iv64.h:44-52`. -/
@[expose] public def ivSignMask : BitVec 64 := 0x8000000000000000#64
@[expose] public def ivAbsMask  : BitVec 64 := 0x7FFFFFFFFFFFFFFF#64
@[expose] public def ivExpMask  : BitVec 64 := 0x7FF0000000000000#64
@[expose] public def ivPInfBits : BitVec 64 := 0x7FF0000000000000#64
@[expose] public def ivNInfBits : BitVec 64 := 0xFFF0000000000000#64
@[expose] public def ivQNaNBits : BitVec 64 := 0x7FF8000000000000#64
@[expose] public def ivUBits    : BitVec 64 := 0x3CA0000000000000#64
@[expose] public def ivEtaBits  : BitVec 64 := 0x0000000000000001#64
@[expose] public def ivMaxFinP  : BitVec 64 := 0x7FEFFFFFFFFFFFFF#64
@[expose] public def ivMaxFinN  : BitVec 64 := 0xFFEFFFFFFFFFFFFF#64
@[expose] public def ivDotMaxN  : Nat := 2251799813685248

theorem f64IsFinite_pinf : f64IsFinite ivPInfBits = false := by decide
theorem f64IsFinite_ninf : f64IsFinite ivNInfBits = false := by decide
theorem f64IsFinite_qnan : f64IsFinite ivQNaNBits = false := by decide
theorem f64IsFinite_maxFinP : f64IsFinite ivMaxFinP = true := by decide
theorem f64IsFinite_maxFinN : f64IsFinite ivMaxFinN = true := by decide

theorem isFloatNaN_of_f64IsFinite_true {b : BitVec 64} (hf : f64IsFinite b = true) :
    isFloatNaN .d b = false := by
  have h1 : (unpackFloat .d b).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  unfold isFloatNaN
  cases hu : unpackFloat .d b <;> rw [hu] at h1 <;> cases h1 <;> rfl

theorem f64IsFinite_false_of_isFloatNaN {b : BitVec 64} (hn : isFloatNaN .d b = true) :
    f64IsFinite b = false := by
  by_cases hf : f64IsFinite b = true
  · have := isFloatNaN_of_f64IsFinite_true hf; rw [hn] at this; cases this
  · exact Bool.eq_false_iff.mpr hf

theorem floatResultRel_eq_pack_of_not_nan {res : UnpackedFloat} {r : BitVec 64}
    (hr : floatResultRel .d res r) (hn : isFloatNaN .d r = false) :
    res.isNaN = false ∧ r = packFloat .d res := by
  unfold floatResultRel at hr
  by_cases h : res.isNaN = true
  · simp [h, hn] at hr
  · have hf := Bool.eq_false_iff.mpr h
    simp [hf] at hr
    exact ⟨hf, hr⟩

theorem floatResultRel_eq_pack_of_finite {res : UnpackedFloat} {r : BitVec 64}
    (hr : floatResultRel .d res r) (hf : f64IsFinite r = true) :
    res.isNaN = false ∧ r = packFloat .d res :=
  floatResultRel_eq_pack_of_not_nan hr (isFloatNaN_of_f64IsFinite_true hf)

theorem floatResultRel_eq_pack_of_res_not_nan {res : UnpackedFloat} {r : BitVec 64}
    (hr : floatResultRel .d res r) (hn : res.isNaN = false) :
    r = packFloat .d res := by
  unfold floatResultRel at hr
  simp [hn] at hr
  exact hr

theorem f64IsFinite_ivNextUp_false_of_nan {b : BitVec 64} (hn : isFloatNaN .d b = true) :
    f64IsFinite (ivNextUp b) = false := by
  have hlt := (f64IsNaN_iff b).mp hn
  unfold ivNextUp
  simp only [hlt, ↓reduceIte]; exact f64IsFinite_qnan

theorem f64IsFinite_ivNextDn_false_of_nan {b : BitVec 64} (hn : isFloatNaN .d b = true) :
    f64IsFinite (ivNextDn b) = false := by
  have hlt := (f64IsNaN_iff b).mp hn
  unfold ivNextDn
  simp only [hlt, ↓reduceIte]; exact f64IsFinite_qnan

theorem ivNextUp_pinf : ivNextUp ivPInfBits = ivPInfBits := by decide
theorem ivNextDn_ninf : ivNextDn ivNInfBits = ivNInfBits := by decide
theorem ivNextDn_pinf : ivNextDn ivPInfBits = ivMaxFinP := by decide
theorem ivNextUp_ninf : ivNextUp ivNInfBits = ivMaxFinN := by decide

theorem isFloatNaN_false_of_ivNextUp_finite {b : BitVec 64}
    (hf : f64IsFinite (ivNextUp b) = true) : isFloatNaN .d b = false := by
  by_cases hn : isFloatNaN .d b = true
  · rw [f64IsFinite_ivNextUp_false_of_nan hn] at hf; cases hf
  · exact Bool.eq_false_iff.mpr hn

theorem isFloatNaN_false_of_ivNextDn_finite {b : BitVec 64}
    (hf : f64IsFinite (ivNextDn b) = true) : isFloatNaN .d b = false := by
  by_cases hn : isFloatNaN .d b = true
  · rw [f64IsFinite_ivNextDn_false_of_nan hn] at hf; cases hf
  · exact Bool.eq_false_iff.mpr hn

theorem f64IsFinite_pack_nan : f64IsFinite (packFloat .d .notANumber) = false := by decide
theorem f64IsFinite_pack_inf (s : UnpackedFloat.Sign) :
    f64IsFinite (packFloat .d (.infinity s)) = false := by
  cases s with | positive => decide | negative => decide

@[expose] public def ivInfOfSign : UnpackedFloat.Sign → BitVec 64
  | .positive => ivPInfBits
  | .negative => ivNInfBits

private theorem packedInfinity_eq (s : UnpackedFloat.Sign) :
    UnpackedFloat.packedInfinity .binary64 s = ivInfOfSign s := by
  cases s <;> decide

private theorem round_eq_roundWithAccuracy (s : UnpackedFloat.Sign) (m : Nat) (e : Int) :
    UnpackedFloat.round .binary64 s m e =
      UnpackedFloat.roundWithAccuracy .binary64 s
        (m <<< (e - min e (Format.binary64.targetExponent (totalExponent m e))).toNat)
        (min e (Format.binary64.targetExponent (totalExponent m e))) .exact := by
  dsimp only [UnpackedFloat.round, UnpackedFloat.decreaseExponent]
  congr 1
  · congr 1; omega
  · omega

private theorem f64IsFinite_pack_finite_of_exp_le (s : UnpackedFloat.Sign) (m : Nat) (e : Int)
    (hm : 0 < m) (he : e ≤ 971) :
    f64IsFinite (packFloat .d (.finite s m e hm)) = true := by
  change f64IsFinite (UnpackedFloat.pack .binary64 (.finite s m e hm)) = true
  unfold UnpackedFloat.pack; dsimp only
  split
  · rename_i hge
    change 2048 ≤ (e + 1023 + 52 : Int).toNat + 1 at hge
    omega
  · split
    · rw [f64IsFinite_iff_exp_lt, ← unpackExponent_toNat_eq_f64Exp,
        UnpackedFloat.unpackExponent_packComponents, BitVec.toNat_ofNat]
      change (e + 1023 + 52 : Int).toNat % 2 ^ 11 < 2047
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [f64IsFinite_iff_exp_lt, ← unpackExponent_toNat_eq_f64Exp,
        UnpackedFloat.unpackExponent_packComponents]; decide

private theorem roundWithAccuracy_isNaN_false (s : UnpackedFloat.Sign) (m : Nat) (e : Int)
    (acc : UnpackedFloat.Accuracy) :
    (UnpackedFloat.roundWithAccuracy .binary64 s m e acc).isNaN = false := by
  unfold UnpackedFloat.roundWithAccuracy; dsimp only
  split <;> rfl

private theorem em_shiftRight_mantissa (em : UnpackedFloat.ExtendedMantissa) :
    ∀ k : Nat, (em >>> k).mantissa = em.mantissa / 2 ^ k
  | 0 => by simp [HShiftRight.hShiftRight, Nat.repeat]
  | k + 1 => by
    change (em >>> k).mantissa / 2 = em.mantissa / 2 ^ (k + 1)
    rw [em_shiftRight_mantissa em k, Nat.div_div_eq_div_mul, Nat.pow_succ]

/-- Non-finiteness propagates monotonically through `f64Add`: if `f64Add a b` is finite, both
operands `a` and `b` MUST be finite. -/
theorem f64IsFinite_operands_of_fadd {a b : BitVec 64}
    (hf : f64IsFinite (f64Add a b) = true) :
    f64IsFinite a = true ∧ f64IsFinite b = true := by
  rw [f64IsFinite_iff_isFinite a, f64IsFinite_iff_isFinite b]
  unfold f64Add at hf
  cases ha : unpackFloat .d a with
  | notANumber =>
    rw [ha] at hf; unfold UnpackedFloat.add at hf; rw [f64IsFinite_pack_nan] at hf; cases hf
  | infinity sa =>
    rw [ha] at hf
    cases hb : unpackFloat .d b with
    | notANumber =>
      rw [hb] at hf; unfold UnpackedFloat.add at hf; rw [f64IsFinite_pack_nan] at hf; cases hf
    | infinity sb =>
      rw [hb] at hf; unfold UnpackedFloat.add at hf
      by_cases hs : sa = sb
      · simp [hs, f64IsFinite_pack_inf] at hf
      · simp [hs, f64IsFinite_pack_nan] at hf
    | zero _ | finite _ _ _ _ =>
      rw [hb] at hf; unfold UnpackedFloat.add at hf; rw [f64IsFinite_pack_inf] at hf; cases hf
  | zero _ | finite _ _ _ _ =>
    cases hb : unpackFloat .d b with
    | notANumber =>
      rw [ha, hb] at hf; unfold UnpackedFloat.add at hf; rw [f64IsFinite_pack_nan] at hf; cases hf
    | infinity _ =>
      rw [ha, hb] at hf; unfold UnpackedFloat.add at hf; rw [f64IsFinite_pack_inf] at hf; cases hf
    | zero _ | finite _ _ _ _ => exact ⟨rfl, rfl⟩

/-- Non-finiteness propagates monotonically through `f64Sub`: if `f64Sub a b` is finite, both
operands `a` and `b` MUST be finite. -/
theorem f64IsFinite_operands_of_fsub {a b : BitVec 64}
    (hf : f64IsFinite (f64Sub a b) = true) :
    f64IsFinite a = true ∧ f64IsFinite b = true := by
  rw [f64IsFinite_iff_isFinite a, f64IsFinite_iff_isFinite b]
  unfold f64Sub at hf
  cases ha : unpackFloat .d a with
  | notANumber =>
    rw [ha] at hf; unfold UnpackedFloat.sub at hf; rw [f64IsFinite_pack_nan] at hf; cases hf
  | infinity sa =>
    rw [ha] at hf
    cases hb : unpackFloat .d b with
    | notANumber =>
      rw [hb] at hf; unfold UnpackedFloat.sub at hf; rw [f64IsFinite_pack_nan] at hf; cases hf
    | infinity sb =>
      rw [hb] at hf; unfold UnpackedFloat.sub at hf
      cases sa <;> cases sb <;> exact absurd hf (by decide)
    | zero _ | finite _ _ _ _ =>
      rw [hb] at hf; unfold UnpackedFloat.sub at hf; rw [f64IsFinite_pack_inf] at hf; cases hf
  | zero _ | finite _ _ _ _ =>
    cases hb : unpackFloat .d b with
    | notANumber =>
      rw [ha, hb] at hf; unfold UnpackedFloat.sub at hf; rw [f64IsFinite_pack_nan] at hf; cases hf
    | infinity _ =>
      rw [ha, hb] at hf; unfold UnpackedFloat.sub at hf; rw [f64IsFinite_pack_inf] at hf; cases hf
    | zero _ | finite _ _ _ _ => exact ⟨rfl, rfl⟩

/-- Non-finiteness propagates monotonically through `f64Mul`: if `f64Mul a b` is finite, both
operands `a` and `b` MUST be finite. -/
theorem f64IsFinite_operands_of_fmul {a b : BitVec 64}
    (hf : f64IsFinite (f64Mul a b) = true) :
    f64IsFinite a = true ∧ f64IsFinite b = true := by
  rw [f64IsFinite_iff_isFinite a, f64IsFinite_iff_isFinite b]
  unfold f64Mul at hf
  cases ha : unpackFloat .d a with
  | notANumber =>
    rw [ha] at hf; unfold UnpackedFloat.mul at hf; rw [f64IsFinite_pack_nan] at hf; cases hf
  | infinity _ =>
    rw [ha] at hf
    cases hb : unpackFloat .d b with
    | notANumber | zero _ =>
      rw [hb] at hf; unfold UnpackedFloat.mul at hf; rw [f64IsFinite_pack_nan] at hf; cases hf
    | infinity _ | finite _ _ _ _ =>
      rw [hb] at hf; unfold UnpackedFloat.mul at hf; rw [f64IsFinite_pack_inf] at hf; cases hf
  | zero _ =>
    rw [ha] at hf
    cases hb : unpackFloat .d b with
    | notANumber | infinity _ =>
      rw [hb] at hf; unfold UnpackedFloat.mul at hf; rw [f64IsFinite_pack_nan] at hf; cases hf
    | zero _ | finite _ _ _ _ => exact ⟨rfl, rfl⟩
  | finite _ _ _ _ =>
    rw [ha] at hf
    cases hb : unpackFloat .d b with
    | notANumber =>
      rw [hb] at hf; unfold UnpackedFloat.mul at hf; rw [f64IsFinite_pack_nan] at hf; cases hf
    | infinity _ =>
      rw [hb] at hf; unfold UnpackedFloat.mul at hf; rw [f64IsFinite_pack_inf] at hf; cases hf
    | zero _ | finite _ _ _ _ => exact ⟨rfl, rfl⟩

/-- Non-finiteness propagates monotonically through `f64Fma`: if `f64Fma a b c` is finite, all
three operands `a`, `b`, and `c` MUST be finite. -/
theorem f64IsFinite_operands_of_ffma {a b c : BitVec 64}
    (hf : f64IsFinite (f64Fma a b c) = true) :
    f64IsFinite a = true ∧ f64IsFinite b = true ∧ f64IsFinite c = true := by
  rw [f64IsFinite_iff_isFinite a, f64IsFinite_iff_isFinite b, f64IsFinite_iff_isFinite c]
  unfold f64Fma at hf
  cases ha : unpackFloat .d a <;> cases hb : unpackFloat .d b <;> cases hc : unpackFloat .d c <;>
    rw [ha, hb, hc] at hf
  all_goals try exact ⟨rfl, rfl, rfl⟩
  all_goals
    dsimp only [UnpackedFloat.fma] at hf
    try (rw [f64IsFinite_pack_nan] at hf; cases hf)
    try (rw [f64IsFinite_pack_inf] at hf; cases hf)
    try (split at hf <;> first
      | (rw [f64IsFinite_pack_inf] at hf; cases hf)
      | (rw [f64IsFinite_pack_nan] at hf; cases hf))

/-- Exact maximum finite binary64 value: `((2^53 - 1) : Rat) * pow2Z 971`. -/
theorem f64ValRat_maxFinP :
    f64ValRat ivMaxFinP = ((2 ^ 53 - 1 : Nat) : Rat) * pow2Z 971 := by
  unfold ivMaxFinP f64ValRat f64Sign f64MagRat f64Exp f64Mant
  simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
  rfl

theorem f64ValRat_maxFinN :
    f64ValRat ivMaxFinN = -(((2 ^ 53 - 1 : Nat) : Rat) * pow2Z 971) := by
  have hneg : ivMaxFinN = ivMaxFinP ^^^ ivSignMask := by decide
  rw [hneg, ivSignMask, f64ValRat_neg, f64ValRat_maxFinP]

/-- Exact overflow bound for `roundWithAccuracy .binary64`: if rounding `signRat s * x` overflows
to `+Inf` (resp. `-Inf`), then `f64ValRat ivMaxFinP ≤ signRat s * x` (resp.
`signRat s * x ≤ f64ValRat ivMaxFinN`). -/
public theorem roundWithAccuracy_overflow_bound {s : UnpackedFloat.Sign} {m : Nat} {e : Int}
    {acc : UnpackedFloat.Accuracy} {x : Rat}
    (hle : e ≤ Format.binary64.targetExponent (totalExponent m e))
    (hbr : AccBracket m e acc x)
    (hinf : f64IsFinite (packFloat .d (UnpackedFloat.roundWithAccuracy .binary64 s m e acc)) =
      false) :
    packFloat .d (UnpackedFloat.roundWithAccuracy .binary64 s m e acc) = ivInfOfSign s ∧
    f64ValRat ivMaxFinP ≤ x := by
  let p1 := UnpackedFloat.shiftToTargetExponent .binary64 m e acc
  let te₀ := Format.binary64.targetExponent (totalExponent m e)
  let sh := (te₀ - e).toNat
  have he₁_eq : p1.2 = te₀ := by
    dsimp only [p1, UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent, te₀, sh]
    omega
  have he₁_ge : -1074 ≤ p1.2 := by rw [he₁_eq]; dsimp only [te₀]; rw [targetExponent_b64]; omega
  have hbr1 : AccBracket p1.1.mantissa p1.2 p1.1.accuracy x := by
    dsimp only [p1, UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent]
    exact AccBracket_shiftRight (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy m acc) e x
      (by rw [ofMantissaAndAccuracy_mant, ofMantissaAndAccuracy_acc]; exact hbr) _
  have hm_lt53 : p1.1.mantissa < 2 ^ 53 := by
    dsimp only [p1, UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent]
    rw [show (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy m acc >>>
        (te₀ - e).toNat).mantissa
      = m / 2 ^ sh by
        have aux : ∀ (em : UnpackedFloat.ExtendedMantissa) (k : Nat),
            (em >>> k).mantissa = em.mantissa / 2 ^ k := fun em k => by
          induction k with
          | zero => simp [HShiftRight.hShiftRight, Nat.repeat]
          | succ k ih =>
            change (em >>> k).mantissa / 2 = em.mantissa / 2 ^ (k + 1)
            rw [ih, Nat.div_div_eq_div_mul, Nat.pow_succ]
        rw [aux, ofMantissaAndAccuracy_mant]]
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp
    · have hlog := Nat.lt_log2_self (n := m)
      have hte : (m.log2 : Int) + e - 52 ≤ te₀ := by
        dsimp only [te₀]; rw [targetExponent_b64]; omega
      have hsh_ge : m.log2 + 1 ≤ sh + 53 := by dsimp only [sh]; omega
      have hpow := Nat.pow_le_pow_right (n := 2) (by omega) hsh_ge
      have hmul : 2 ^ (sh + 53) = 2 ^ 53 * 2 ^ sh := by rw [Nat.pow_add, Nat.mul_comm]
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hmul]; exact Nat.lt_of_lt_of_le hlog hpow)
  have hr_le : p1.1.roundedMantissa ≤ 2 ^ 53 := by
    unfold UnpackedFloat.ExtendedMantissa.roundedMantissa
    cases p1.1.accuracy with
    | exact => simp [UnpackedFloat.Accuracy.roundToNearestEven]; omega
    | inexact o => cases o <;> simp [UnpackedFloat.Accuracy.roundToNearestEven] <;> omega
  have hge971 : 971 < p1.2 ∨ (p1.2 = 971 ∧ p1.1.roundedMantissa = 2 ^ 53) := by
    by_cases hge : 971 < p1.2 ∨ (p1.2 = 971 ∧ p1.1.roundedMantissa = 2 ^ 53)
    · exact hge
    · exfalso
      have hnot : p1.2 ≤ 971 ∧ (p1.2 = 971 → p1.1.roundedMantissa ≠ 2 ^ 53) :=
        ⟨by omega, fun heq hc => hge (Or.inr ⟨heq, hc⟩)⟩
      have hfin' :
          f64IsFinite (packFloat .d (UnpackedFloat.roundWithAccuracy .binary64 s m e acc)) =
            true := by
        rcases Nat.eq_zero_or_pos p1.1.roundedMantissa with hr0 | hrpos
        · have : UnpackedFloat.roundWithAccuracy .binary64 s m e acc = .zero s := by
            unfold UnpackedFloat.roundWithAccuracy
            dsimp only
            have hz : (UnpackedFloat.shiftToTargetExponent .binary64
                p1.1.roundedMantissa p1.2 .exact).1.mantissa = 0 := by
              rw [hr0]
              dsimp only [UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent]
              rw [em_shiftRight_mantissa, ofMantissaAndAccuracy_mant]; simp
            split
            · rfl
            · rename_i hne; exact absurd hz hne
          rw [this]; exact (pack_zero_props s).1
        · by_cases hcarry : p1.1.roundedMantissa = 2 ^ 53
          · have he_lt971 : p1.2 < 971 := by omega
            have hfin_c := pack_canonical_isFinite s (2 ^ 52) (p1.2 + 1) (Nat.two_pow_pos 52)
              (Or.inr ⟨Nat.le_refl _, Nat.pow_lt_pow_right (by omega) (by omega),
                by omega, by omega⟩)
            have hsh2 : UnpackedFloat.shiftToTargetExponent .binary64
                p1.1.roundedMantissa p1.2 .exact =
                (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy (2 ^ 52) .exact,
                 p1.2 + 1) := by
              dsimp only [UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent]
              rw [targetExponent_b64, hcarry, Nat.log2_two_pow,
                show max (((53 : Nat) : Int) + p1.2 - 52) (-1074) = p1.2 + 1 by omega,
                show (p1.2 + 1 - p1.2).toNat = 1 by omega]
              change (UnpackedFloat.ExtendedMantissa.shiftRightOne
                  (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy (2 ^ 53) .exact),
                  p1.2 + (1 : Nat)) = _
              rw [show (2 ^ 53 : Nat) = 2 ^ 52 * 2 by rw [Nat.pow_succ]]
              simp [UnpackedFloat.ExtendedMantissa.shiftRightOne,
                UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy]
            unfold UnpackedFloat.roundWithAccuracy
            simpa [p1, hsh2, UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy,
              Nat.ne_of_gt (Nat.two_pow_pos 52)] using hfin_c
          · have hr_lt53 : p1.1.roundedMantissa < 2 ^ 53 := by omega
            have he_le971 : p1.2 ≤ 971 := by omega
            have hm_ge52 : p1.2 > -1074 → 2 ^ 52 ≤ p1.1.mantissa := fun hgt => by
              have hte_eq : te₀ = (m.log2 : Int) + e - 52 := by
                rw [he₁_eq] at hgt; dsimp only [te₀] at hgt ⊢
                rw [targetExponent_b64] at hgt ⊢; omega
              dsimp only [p1, UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent]
              have hmpos : 0 < m := by
                rcases Nat.eq_zero_or_pos m with rfl | h
                · rw [Nat.log2_zero] at hte_eq; dsimp only [te₀] at hle hte_eq; omega
                · exact h
              have hsh_eq : sh = m.log2 - 52 ∧ 52 ≤ m.log2 := by dsimp only [sh]; omega
              have hmul : 2 ^ 52 * 2 ^ sh = 2 ^ m.log2 := by rw [← Nat.pow_add]; congr 1; omega
              rw [em_shiftRight_mantissa, ofMantissaAndAccuracy_mant]
              exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos sh)).mpr
                (by rw [hmul]; exact Nat.log2_self_le (Nat.ne_of_gt hmpos))
            have hr_ge : p1.1.mantissa ≤ p1.1.roundedMantissa := by
              unfold UnpackedFloat.ExtendedMantissa.roundedMantissa
              cases p1.1.accuracy with
              | exact => simp [UnpackedFloat.Accuracy.roundToNearestEven]
              | inexact o => cases o <;> simp [UnpackedFloat.Accuracy.roundToNearestEven] <;> omega
            have hcanon : (p1.2 = -1074 ∧ p1.1.roundedMantissa < 2 ^ 52) ∨
                (2 ^ 52 ≤ p1.1.roundedMantissa ∧ p1.1.roundedMantissa < 2 ^ 53 ∧
                  -1074 ≤ p1.2 ∧ p1.2 ≤ 971) := by
              by_cases h52 : p1.1.roundedMantissa < 2 ^ 52
              · left; refine ⟨?_, h52⟩
                by_cases hgt : p1.2 > -1074
                · have := hm_ge52 hgt; omega
                · omega
              · right; exact ⟨by omega, hr_lt53, he₁_ge, he_le971⟩
            have hte2 : Format.binary64.targetExponent (totalExponent p1.1.roundedMantissa p1.2) =
                p1.2 := by
              rw [targetExponent_b64]
              have hlog_le : p1.1.roundedMantissa.log2 ≤ 52 := by
                have := (Nat.log2_lt (Nat.ne_of_gt hrpos)).mpr hr_lt53; omega
              rcases hcanon with ⟨h1, _⟩ | ⟨hge52, _, _, _⟩
              · rw [h1]; omega
              · have := (Nat.le_log2 (Nat.ne_of_gt hrpos)).mpr hge52; omega
            have hsh2 : UnpackedFloat.shiftToTargetExponent .binary64
                p1.1.roundedMantissa p1.2 .exact =
                (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy p1.1.roundedMantissa .exact,
                 p1.2) := by
              dsimp only [UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent]
              rw [hte2, Int.sub_self, Int.toNat_zero, Int.ofNat_zero, Int.add_zero]; rfl
            have hfin_c := pack_canonical_isFinite s p1.1.roundedMantissa p1.2 hrpos hcanon
            unfold UnpackedFloat.roundWithAccuracy
            simpa [p1, hsh2, UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy,
              Nat.ne_of_gt hrpos] using hfin_c
      rw [hfin'] at hinf; cases hinf
  have hpack_inf :
      packFloat .d (UnpackedFloat.roundWithAccuracy .binary64 s m e acc) =
        UnpackedFloat.packedInfinity .binary64 s := by
    change UnpackedFloat.pack .binary64 (UnpackedFloat.roundWithAccuracy .binary64 s m e acc) = _
    rcases hge971 with hgt971 | ⟨he971, hcarry⟩
    · have hmant_ge52 : 2 ^ 52 ≤ p1.1.mantissa := by
        have hte_eq : te₀ = (m.log2 : Int) + e - 52 := by
          have hgt' : 971 < te₀ := by rw [← he₁_eq]; exact hgt971
          dsimp only [te₀] at hgt' ⊢; rw [targetExponent_b64] at hgt' ⊢; omega
        dsimp only [p1, UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent]
        have hmpos : 0 < m := by
          rcases Nat.eq_zero_or_pos m with rfl | h
          · rw [Nat.log2_zero] at hte_eq; dsimp only [te₀] at hle hte_eq; omega
          · exact h
        have hsh_eq : sh = m.log2 - 52 ∧ 52 ≤ m.log2 := by dsimp only [sh]; omega
        have hmul : 2 ^ 52 * 2 ^ sh = 2 ^ m.log2 := by rw [← Nat.pow_add]; congr 1; omega
        rw [em_shiftRight_mantissa, ofMantissaAndAccuracy_mant]
        exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos sh)).mpr
          (by rw [hmul]; exact Nat.log2_self_le (Nat.ne_of_gt hmpos))
      have hr_ge : p1.1.mantissa ≤ p1.1.roundedMantissa := by
        unfold UnpackedFloat.ExtendedMantissa.roundedMantissa
        cases p1.1.accuracy with
        | exact => simp [UnpackedFloat.Accuracy.roundToNearestEven]
        | inexact o => cases o <;> simp [UnpackedFloat.Accuracy.roundToNearestEven] <;> omega
      have hrpos : 0 < p1.1.roundedMantissa := Nat.lt_of_lt_of_le (Nat.two_pow_pos 52) (by omega)
      have hp2_ge : 972 ≤ (UnpackedFloat.shiftToTargetExponent .binary64
          p1.1.roundedMantissa p1.2 .exact).2 := by
        dsimp only [UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent]
        omega
      have hnz : (UnpackedFloat.shiftToTargetExponent .binary64
          p1.1.roundedMantissa p1.2 .exact).1.mantissa ≠ 0 := by
        dsimp only [UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent]
        have hte2 : Format.binary64.targetExponent (totalExponent p1.1.roundedMantissa p1.2) ≤
            p1.2 + 1 := by
          rw [targetExponent_b64]
          have hlog : p1.1.roundedMantissa.log2 ≤ 53 := by
            have := (Nat.log2_lt (Nat.ne_of_gt hrpos)).mpr
              (by omega : p1.1.roundedMantissa < 2 ^ 54)
            omega
          omega
        have hsh_le1 : (Format.binary64.targetExponent
            (totalExponent p1.1.roundedMantissa p1.2) - p1.2).toNat ≤ 1 := by omega
        rw [em_shiftRight_mantissa, ofMantissaAndAccuracy_mant]
        have h2pow : 2 ^ (Format.binary64.targetExponent
            (totalExponent p1.1.roundedMantissa p1.2) - p1.2).toNat ≤ 2 :=
          Nat.pow_le_pow_right (by omega) hsh_le1
        have h2le : 2 ≤ p1.1.roundedMantissa := by
          have := Nat.two_pow_pos 52; have : 2 ≤ 2 ^ 52 := by decide
          omega
        exact Nat.ne_of_gt (Nat.div_pos (Nat.le_trans h2pow h2le) (Nat.two_pow_pos _))
      unfold UnpackedFloat.roundWithAccuracy
      dsimp only
      split
      · rename_i hzero; exact absurd hzero hnz
      · dsimp only [UnpackedFloat.pack]
        split
        · rfl
        · rename_i hlt
          change ¬(2048 ≤ ((UnpackedFloat.shiftToTargetExponent .binary64
            p1.1.roundedMantissa p1.2 .exact).2 + 1023 + 52 : Int).toNat + 1) at hlt
          omega
    · have hsh2 : UnpackedFloat.shiftToTargetExponent .binary64 p1.1.roundedMantissa p1.2 .exact =
          (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy (2 ^ 52) .exact, 972) := by
        dsimp only [UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent]
        rw [targetExponent_b64, hcarry, he971, Nat.log2_two_pow]
        change (UnpackedFloat.ExtendedMantissa.shiftRightOne
            (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy (2 ^ 53) .exact), 972) = _
        rw [show (2 ^ 53 : Nat) = 2 ^ 52 * 2 by rw [Nat.pow_succ]]
        simp [UnpackedFloat.ExtendedMantissa.shiftRightOne,
          UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy]
      unfold UnpackedFloat.roundWithAccuracy
      dsimp only
      rw [show UnpackedFloat.shiftToTargetExponent .binary64
            (UnpackedFloat.shiftToTargetExponent .binary64 m e acc).1.roundedMantissa
            (UnpackedFloat.shiftToTargetExponent .binary64 m e acc).2 .exact =
          (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy (2 ^ 52) .exact, 972) from hsh2]
      cases s <;> decide
  refine ⟨hpack_inf.trans (packedInfinity_eq s), ?_⟩
  rw [f64ValRat_maxFinP]
  rcases hge971 with hgt971 | ⟨he971, hcarry⟩
  · have hm_ge52 : 2 ^ 52 ≤ p1.1.mantissa := by
      have hte_eq : te₀ = (m.log2 : Int) + e - 52 := by
        rw [he₁_eq] at hgt971; dsimp only [te₀] at hgt971 ⊢
        rw [targetExponent_b64] at hgt971 ⊢; omega
      dsimp only [p1, UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent]
      have hmpos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | h
        · rw [Nat.log2_zero] at hte_eq; dsimp only [te₀] at hle hte_eq; omega
        · exact h
      have hsh_eq : sh = m.log2 - 52 ∧ 52 ≤ m.log2 := by dsimp only [sh]; omega
      have hmul : 2 ^ 52 * 2 ^ sh = 2 ^ m.log2 := by rw [← Nat.pow_add]; congr 1; omega
      rw [em_shiftRight_mantissa, ofMantissaAndAccuracy_mant]
      exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos sh)).mpr
        (by rw [hmul]; exact Nat.log2_self_le (Nat.ne_of_gt hmpos))
    have hlow := AccBracket_lower hbr1
    have hp1 := pow2Z_le_of_le (show (972 : Int) ≤ p1.2 by omega)
    have h972 : pow2Z 972 = 2 * pow2Z 971 := by rw [← pow2Z_add_one]; rfl
    have h53 : ((2 ^ 53 - 1 : Nat) : Rat) ≤ 2 * ((2 ^ 52 : Nat) : Rat) := by
      have : 2 ^ 53 - 1 ≤ 2 * 2 ^ 52 := by decide
      have := Rat.natCast_le_natCast.mpr this; rwa [Rat.natCast_mul] at this
    have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hm_ge52)
      (Rat.le_of_lt (pow2Z_pos p1.2))
    have h2 := Rat.mul_le_mul_of_nonneg_left hp1 (Rat.natCast_nonneg (a := 2 ^ 52))
    have h3 := Rat.mul_le_mul_of_nonneg_right h53 (Rat.le_of_lt (pow2Z_pos 971))
    rw [h972] at h2; grind
  · have hm_eq : p1.1.mantissa = 2 ^ 53 - 1 := by
      unfold UnpackedFloat.ExtendedMantissa.roundedMantissa at hcarry
      cases hacc : p1.1.accuracy with
      | exact =>
        rw [hacc] at hcarry; simp [UnpackedFloat.Accuracy.roundToNearestEven] at hcarry; omega
      | inexact o =>
        rw [hacc] at hcarry
        cases o <;> simp [UnpackedFloat.Accuracy.roundToNearestEven] at hcarry <;> omega
    have hlow := AccBracket_lower hbr1
    rwa [hm_eq, he971] at hlow

/-- Master outward-bracketing corollary: for ANY finite `z` or overflow infinity `z` satisfying
`NearestOrOverflow x z`, if `ivNextDn z` is finite then `f64ValRat (ivNextDn z) ≤ x`, and if
`ivNextUp z` is finite then `x ≤ f64ValRat (ivNextUp z)`! -/
public def NearestOrOverflow (x : Rat) (z : BitVec 64) : Prop :=
  (f64IsFinite z = true ∧ IsNearestF64 x z) ∨
  (z = ivPInfBits ∧ f64ValRat ivMaxFinP ≤ x) ∨
  (z = ivNInfBits ∧ x ≤ f64ValRat ivMaxFinN)

public theorem ivNextDn_le_of_nearestOrOverflow {x : Rat} {z : BitVec 64}
    (h : NearestOrOverflow x z) (hf : f64IsFinite (ivNextDn z) = true) :
    f64ValRat (ivNextDn z) ≤ x := by
  rcases h with ⟨hzf, hnear⟩ | ⟨rfl, hge⟩ | ⟨rfl, _⟩
  · have hnan := isFloatNaN_of_f64IsFinite_true hzf
    rw [ivNextDn_valRat_eq_f64NextDn z hnan]
    have hdnf : f64IsFinite (f64NextDn z) = true := by rwa [← f64IsFinite_ivNextDn z hnan]
    have hlt := f64NextDn_lt_valRat hzf hdnf
    by_cases hle : f64ValRat (f64NextDn z) ≤ x
    · exact hle
    · exfalso
      have hmin := hnear.2 (f64NextDn z) hdnf
      have h1 : (f64ValRat (f64NextDn z) - x).abs = f64ValRat (f64NextDn z) - x := by
        rw [rat_abs_eq]; simp [show 0 ≤ f64ValRat (f64NextDn z) - x by grind]
      have h2 : (f64ValRat z - x).abs = f64ValRat z - x := by
        rw [rat_abs_eq]; simp [show 0 ≤ f64ValRat z - x by grind]
      rw [h1, h2] at hmin; grind
  · rw [ivNextDn_pinf]; exact hge
  · rw [ivNextDn_ninf, f64IsFinite_ninf] at hf; cases hf

public theorem le_ivNextUp_of_nearestOrOverflow {x : Rat} {z : BitVec 64}
    (h : NearestOrOverflow x z) (hf : f64IsFinite (ivNextUp z) = true) :
    x ≤ f64ValRat (ivNextUp z) := by
  rcases h with ⟨hzf, hnear⟩ | ⟨rfl, _⟩ | ⟨rfl, hle⟩
  · have hnan := isFloatNaN_of_f64IsFinite_true hzf
    rw [ivNextUp_valRat_eq_f64NextUp z hnan]
    have hupf : f64IsFinite (f64NextUp z) = true := by rwa [← f64IsFinite_ivNextUp z hnan]
    have hgt := f64ValRat_lt_nextUp hzf hupf
    by_cases hle' : x ≤ f64ValRat (f64NextUp z)
    · exact hle'
    · exfalso
      have hmin := hnear.2 (f64NextUp z) hupf
      have h1 : (f64ValRat (f64NextUp z) - x).abs = x - f64ValRat (f64NextUp z) := by
        rw [rat_abs_eq]; simp [show ¬(0 ≤ f64ValRat (f64NextUp z) - x) by grind]; grind
      have h2 : (f64ValRat z - x).abs = x - f64ValRat z := by
        rw [rat_abs_eq]; simp [show ¬(0 ≤ f64ValRat z - x) by grind]; grind
      rw [h1, h2] at hmin; grind
  · rw [ivNextUp_pinf, f64IsFinite_pinf] at hf; cases hf
  · rw [ivNextUp_ninf]; exact hle

public theorem f64IsFinite_of_nearestOrOverflow_lt {x : Rat} {z : BitVec 64}
    (h : NearestOrOverflow x z) (hbd : x.abs < f64ValRat ivMaxFinP) :
    f64IsFinite z = true := by
  rcases h with ⟨hfin, _⟩ | ⟨_, hge⟩ | ⟨_, hle⟩
  · exact hfin
  · exfalso; have := rat_le_abs x; grind
  · exfalso; have := rat_neg_le_abs x
    rw [f64ValRat_maxFinN] at hle; rw [f64ValRat_maxFinP] at hbd; grind

/-- Any finite nearest `binary64` approximation to `x ≥ 0` is nonnegative (`<= std3`). -/
public theorem isNearestF64_nonneg_of_nonneg {x : Rat} {z : BitVec 64}
    (hnear : IsNearestF64 x z) (hx : 0 ≤ x) : 0 ≤ f64ValRat z := by
  have h0 := hnear.2 0#64 f64IsFinite_zero
  rw [f64ValRat_zero] at h0
  have h0abs : ((0 : Rat) - x).abs = x := by
    rw [show (0 : Rat) - x = -x by grind, rat_abs_neg, rat_abs_eq]; simp [hx]
  rw [h0abs, rat_abs_le_iff] at h0
  grind

public theorem fadd_nonneg_of_nonneg {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hfin : f64IsFinite (f64Add a b) = true)
    (haNN : 0 ≤ f64ValRat a) (hbNN : 0 ≤ f64ValRat b) :
    0 ≤ f64ValRat (f64Add a b) :=
  isNearestF64_nonneg_of_nonneg (fadd_isNearestF64 ha hb hfin) (by grind)

public theorem ffma_nonneg_of_nonneg {a b c : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true) (hc : f64IsFinite c = true)
    (hfin : f64IsFinite (f64Fma a b c) = true)
    (hnn : 0 ≤ f64ValRat a * f64ValRat b + f64ValRat c) :
    0 ≤ f64ValRat (f64Fma a b c) :=
  isNearestF64_nonneg_of_nonneg (ffma_isNearestF64 ha hb hc hfin) hnn

/-- `ivNextUp b` is finite for every finite `b` strictly below `ivMaxFinP`. -/
public theorem ivNextUp_finite_of_bound {b : BitVec 64}
    (hb : f64IsFinite b = true) (hlt : f64ValRat b < f64ValRat ivMaxFinP) :
    f64IsFinite (ivNextUp b) = true := by
  have hneMax : b ≠ ivMaxFinP := fun h => by rw [h] at hlt; grind
  have hnan : isFloatNaN .d b = false := isFloatNaN_of_f64IsFinite_true hb
  have hnotNan : ¬(0x7FF0000000000000#64 < (b &&& 0x7FFFFFFFFFFFFFFF#64)) := fun h => by
    have := (f64IsNaN_iff b).mpr h; rw [hnan] at this; cases this
  have hexpLt : f64Exp b < 2047 := (f64IsFinite_iff_exp_lt b).mp hb
  have hmantLt : f64Mant b < 2 ^ 52 := f64Mant_lt b
  have hmagEq : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat = f64Exp b * 2 ^ 52 + f64Mant b :=
    f64AbsBits_eq_exp_mant b
  have h2pow52 : 0 < 2 ^ 52 := Nat.two_pow_pos 52
  have hmagLt : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat < 2047 * 2 ^ 52 := by
    have h1 := Nat.mul_le_mul_right (2 ^ 52) (show f64Exp b ≤ 2046 by omega)
    omega
  have hnotPinf : (b == 0x7FF0000000000000#64) = false := by
    rw [beq_eq_false_iff_ne]; intro heq; rw [heq] at hb; exact absurd hb (by decide)
  unfold ivNextUp
  simp only [hnotNan, hnotPinf, Bool.false_eq_true, ↓reduceIte]
  by_cases hz : ((b &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64) = true
  · simp only [hz, ↓reduceIte]; decide
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have hmagPos : 0 < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat := by
      have hne : (b &&& 0x7FFFFFFFFFFFFFFF#64) ≠ 0#64 := fun h => hz (beq_iff_eq.mpr h)
      have : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat ≠ 0 := fun ht => hne (BitVec.eq_of_toNat_eq ht)
      omega
    have hdecomp := f64_toNat_decomp b
    have h2047lt : 2047 * 2 ^ 52 < 2 ^ 63 := by
      have : 2 ^ 63 = 2048 * 2 ^ 52 := by change 2 ^ 63 = 2 ^ 11 * 2 ^ 52; rw [← Nat.pow_add]
      omega
    by_cases hneg : ((b &&& 0x8000000000000000#64) != 0#64) = true
    · simp only [hneg, ↓reduceIte]
      by_cases hnu0 : (b - 1#64 == 0x8000000000000000#64) = true
      · simp only [hnu0, ↓reduceIte]; exact f64IsFinite_zero
      · simp only [hnu0, Bool.false_eq_true, ↓reduceIte]
        have hs : f64Sign b = true := (f64Sign_iff_mask b).mpr (bne_iff_ne.mp hneg)
        simp only [hs, ↓reduceIte] at hdecomp
        have hsubNat : (b - 1#64).toNat = 2 ^ 63 + (f64Exp b * 2 ^ 52 + f64Mant b - 1) := by
          rw [BitVec.toNat_sub]; change (2 ^ 64 - 1 + b.toNat) % 2 ^ 64 = _
          have : 2 ^ 64 = 2 ^ 63 + 2 ^ 63 := by omega
          omega
        rw [f64IsFinite_iff_exp_lt]
        unfold f64Exp
        rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hsubNat]
        have hdiv : (2 ^ 63 + (f64Exp b * 2 ^ 52 + f64Mant b - 1)) / 2 ^ 52 =
            2048 + (f64Exp b * 2 ^ 52 + f64Mant b - 1) / 2 ^ 52 := by
          have : 2 ^ 63 = 2 ^ 52 * 2048 := by
            change 2 ^ 63 = 2 ^ 52 * 2 ^ 11; rw [← Nat.pow_add]
          rw [this, Nat.mul_add_div h2pow52]
        have hqLt : (f64Exp b * 2 ^ 52 + f64Mant b - 1) / 2 ^ 52 < 2047 :=
          Nat.div_lt_of_lt_mul (by omega)
        have hmod : (2048 + (f64Exp b * 2 ^ 52 + f64Mant b - 1) / 2 ^ 52) &&& 0x7FF =
            (f64Exp b * 2 ^ 52 + f64Mant b - 1) / 2 ^ 52 := by
          rw [show (0x7FF : Nat) = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
          change (2048 + _) % 2048 = _
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hdiv]; change (2048 + (f64Exp b * 2 ^ 52 + f64Mant b - 1) / 2 ^ 52) &&& 0x7FF < 2047
        rw [hmod]; exact hqLt
    · simp only [hneg, Bool.false_eq_true, ↓reduceIte]
      have hs : f64Sign b = false := by
        cases h : f64Sign b
        · rfl
        · exfalso; exact hneg (bne_iff_ne.mpr ((f64Sign_iff_mask b).mp h))
      simp only [hs, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hdecomp
      have hneMaxNat : b.toNat ≠ 2047 * 2 ^ 52 - 1 := fun h => hneMax (BitVec.eq_of_toNat_eq (by
        rw [h]; decide))
      have hbLtMax : b.toNat + 1 < 2047 * 2 ^ 52 := by omega
      have haddNat : (b + 1#64).toNat = b.toNat + 1 := by
        rw [BitVec.toNat_add]; change (b.toNat + 1) % 2 ^ 64 = b.toNat + 1
        have : 2 ^ 63 < 2 ^ 64 := by decide
        exact Nat.mod_eq_of_lt (by omega)
      rw [f64IsFinite_iff_exp_lt]
      unfold f64Exp
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, haddNat]
      have hqLt : (b.toNat + 1) / 2 ^ 52 < 2047 := Nat.div_lt_of_lt_mul (by omega)
      have hmod : ((b.toNat + 1) / 2 ^ 52) &&& 0x7FF = (b.toNat + 1) / 2 ^ 52 := by
        rw [show (0x7FF : Nat) = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_eq_of_lt (by omega)
      change ((b.toNat + 1) / 2 ^ 52) &&& 0x7FF < 2047
      rw [hmod]; exact hqLt

/-- `ivNextDn b` is finite for every finite `b` strictly above `ivMaxFinN`. -/
public theorem ivNextDn_finite_of_bound {b : BitVec 64}
    (hb : f64IsFinite b = true) (hgt : f64ValRat ivMaxFinN < f64ValRat b) :
    f64IsFinite (ivNextDn b) = true := by
  let nb := b ^^^ 0x8000000000000000#64
  have hnbFin : f64IsFinite nb = true := by dsimp only [nb]; rwa [f64IsFinite_fneg]
  have hnbLt : f64ValRat nb < f64ValRat ivMaxFinP := by
    dsimp only [nb]; rw [f64ValRat_neg]
    rw [f64ValRat_maxFinN] at hgt; rw [f64ValRat_maxFinP]; grind
  have hupFin := ivNextUp_finite_of_bound hnbFin hnbLt
  have hupFin' : f64IsFinite (f64NextUp nb) = true := by
    rwa [← f64IsFinite_ivNextUp nb (isFloatNaN_of_f64IsFinite_true hnbFin)]
  rw [f64IsFinite_ivNextDn b (isFloatNaN_of_f64IsFinite_true hb)]
  unfold f64NextDn
  rw [f64IsFinite_fneg]
  exact hupFin'

/-- Nonnegative square-root monotonicity over `Rat` (`<= std3`):
`0 ≤ a → 0 ≤ b → a² ≤ b² → a ≤ b`. -/
public theorem rat_le_of_ratSq_le_of_nonneg {a b : Rat}
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (hsq : ratSq a ≤ ratSq b) : a ≤ b := by
  by_cases h : a ≤ b
  · exact h
  · exfalso
    have hm := rat_mul_pos (by grind : 0 < a - b) (by grind : 0 < a + b)
    unfold ratSq at hsq; grind

/-- `f64Add`, `f64Sub`, `f64Mul`, `f64Div` all satisfy `NearestOrOverflow` on finite inputs! -/
public theorem fadd_nearestOrOverflow {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true) :
    (UnpackedFloat.add .binary64 (unpackFloat .d a) (unpackFloat .d b)).isNaN = false ∧
    NearestOrOverflow (f64ValRat a + f64ValRat b) (f64Add a b) := by
  have hfa : (unpackFloat .d a).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hfb : (unpackFloat .d b).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hnotNan :
      (UnpackedFloat.add .binary64 (unpackFloat .d a) (unpackFloat .d b)).isNaN = false := by
    cases hua : unpackFloat .d a with
    | notANumber | infinity _ => rw [hua] at hfa; cases hfa
    | zero sa =>
      cases hub : unpackFloat .d b with
      | notANumber | infinity _ => rw [hub] at hfb; cases hfb
      | zero sb => cases sa <;> cases sb <;> rfl
      | finite _ _ _ _ => rfl
    | finite _ _ _ _ =>
      cases hub : unpackFloat .d b with
      | notANumber | infinity _ => rw [hub] at hfb; cases hfb
      | zero _ => rfl
      | finite _ _ _ _ =>
        unfold UnpackedFloat.add UnpackedFloat.decreaseExponent UnpackedFloat.normalize
        dsimp only
        split
        · exact roundWithAccuracy_isNaN_false _ _ _ _
        · rfl
        · exact roundWithAccuracy_isNaN_false _ _ _ _
  refine ⟨hnotNan, ?_⟩
  by_cases hfin : f64IsFinite (f64Add a b) = true
  · exact Or.inl ⟨hfin, fadd_isNearestF64 ha hb hfin⟩
  · have hfinF := Bool.eq_false_iff.mpr hfin
    have hva := unpacked_finite_val_eq a (unpackFloat .d a) rfl hfa
    have hvb := unpacked_finite_val_eq b (unpackFloat .d b) rfl hfb
    unfold f64Add at hfinF ⊢
    cases hua : unpackFloat .d a <;> cases hub : unpackFloat .d b <;>
      simp [hua, hub, UnpackedFloat.isFinite] at hfa hfb hfinF ⊢
    · rename_i sa sb
      exfalso; cases sa <;> cases sb <;>
        (change f64IsFinite (packFloat .d (.zero _)) = false at hfinF
         rw [(pack_zero_props _).1] at hfinF; cases hfinF)
    · rename_i sa sb mb eb hmb
      exfalso
      have h1 : packFloat .d (UnpackedFloat.add .binary64 (.zero sa) (.finite sb mb eb hmb)) =
          packFloat .d (unpackFloat .d b) := by rw [hub]; rfl
      rw [h1, (pack_unpack_props hb).1] at hfinF; cases hfinF
    · rename_i sa ma ea hma sb
      exfalso
      have h1 : packFloat .d (UnpackedFloat.add .binary64 (.finite sa ma ea hma) (.zero sb)) =
          packFloat .d (unpackFloat .d a) := by rw [hua]; rfl
      rw [h1, (pack_unpack_props ha).1] at hfinF; cases hfinF
    · rename_i sa ma ea hma sb mb eb hmb
      rw [hua] at hva; rw [hub] at hvb; simp only [unpackedToRat?, Option.some.injEq] at hva hvb
      unfold UnpackedFloat.add UnpackedFloat.decreaseExponent at hfinF ⊢; dsimp only at hfinF ⊢
      let se := min ea eb
      let mant : Int := sa.apply (ma <<< (ea - se).toNat) + sb.apply (mb <<< (eb - se).toNat)
      have hsum_eq : (mant : Rat) * pow2Z se = f64ValRat a + f64ValRat b := by
        dsimp only [mant]; rw [Rat.intCast_add, signRat_apply, signRat_apply, ← hva, ← hvb]
        have h1 : ((ma <<< (ea - se).toNat : Nat) : Rat) * pow2Z se = (ma : Rat) * pow2Z ea := by
          rw [Nat.shiftLeft_eq, Rat.natCast_mul, ← pow2Z_ofNat_eq]
          have : pow2Z ((ea - se).toNat : Int) * pow2Z se = pow2Z ea := by
            rw [← pow2Z_add]; congr 1; dsimp only [se]; omega
          grind
        have h2 : ((mb <<< (eb - se).toNat : Nat) : Rat) * pow2Z se = (mb : Rat) * pow2Z eb := by
          rw [Nat.shiftLeft_eq, Rat.natCast_mul, ← pow2Z_ofNat_eq]
          have : pow2Z ((eb - se).toNat : Int) * pow2Z se = pow2Z eb := by
            rw [← pow2Z_add]; congr 1; dsimp only [se]; omega
          grind
        grind
      unfold UnpackedFloat.normalize at hfinF ⊢
      generalize hcmp :
        compare (sa.apply (ma <<< (ea - se).toNat) + sb.apply (mb <<< (eb - se).toNat)) 0 = ord
        at hfinF ⊢
      cases ord with
      | lt =>
        have hcmp' : compare mant 0 = .lt := hcmp
        have hmpos : 0 < (-mant).toNat := by
          simp only [Ord.compare, compareOfLessAndEq] at hcmp'
          split at hcmp'
          · omega
          · split at hcmp' <;> cases hcmp'
        let te := min se (Format.binary64.targetExponent (totalExponent (-mant).toNat se))
        let sh := (se - te).toNat
        have hfinF' : f64IsFinite (packFloat .d
            (UnpackedFloat.roundWithAccuracy .binary64 .negative
              ((-mant).toNat <<< sh) te .exact)) = false :=
          (congrArg (fun u => f64IsFinite (packFloat .d u))
            (round_eq_roundWithAccuracy .negative (-mant).toNat se)).symm.trans hfinF
        have hte_le : te ≤ Format.binary64.targetExponent
            (totalExponent ((-mant).toNat <<< sh) te) := by
          rw [targetExponent_b64]
          have hlog : ((-mant).toNat <<< sh).log2 = (-mant).toNat.log2 + sh := by
            rw [Nat.shiftLeft_eq]; exact log2_mul_two_pow hmpos sh
          rw [hlog]; dsimp only [te, sh]; rw [targetExponent_b64]; omega
        have hx_eq : (((-mant).toNat <<< sh : Nat) : Rat) * pow2Z te =
            -(f64ValRat a + f64ValRat b) := by
          rw [← hsum_eq, Nat.shiftLeft_eq, Rat.natCast_mul, ← pow2Z_ofNat_eq]
          have hpe : pow2Z (sh : Int) * pow2Z te = pow2Z se := by
            rw [← pow2Z_add]; congr 1; dsimp only [sh, te]; omega
          have hnegm : (((-mant).toNat : Nat) : Rat) = -(mant : Rat) := by
            rw [← Rat.intCast_natCast, Int.toNat_of_nonneg (by omega), Rat.intCast_neg]
          grind
        obtain ⟨hpack, hge⟩ := roundWithAccuracy_overflow_bound (s := .negative) (acc := .exact)
          hte_le (x := -(f64ValRat a + f64ValRat b))
          (by unfold AccBracket; exact hx_eq.symm) hfinF'
        have hpack' : packFloat .d (UnpackedFloat.round .binary64 .negative (-mant).toNat se) =
            ivInfOfSign .negative :=
          (congrArg (packFloat .d)
            (round_eq_roundWithAccuracy .negative (-mant).toNat se)).trans hpack
        exact Or.inr (Or.inr ⟨hpack',
          by rw [f64ValRat_maxFinN]; rw [f64ValRat_maxFinP] at hge; grind⟩)
      | eq => rw [(pack_zero_props _).1] at hfinF; cases hfinF
      | gt =>
        have hcmp' : compare mant 0 = .gt := hcmp
        have hmpos : 0 < mant.toNat := by
          simp only [Ord.compare, compareOfLessAndEq] at hcmp'
          split at hcmp'
          · cases hcmp'
          · split at hcmp'
            · cases hcmp'
            · omega
        let te := min se (Format.binary64.targetExponent (totalExponent mant.toNat se))
        let sh := (se - te).toNat
        have hfinF' : f64IsFinite (packFloat .d
            (UnpackedFloat.roundWithAccuracy .binary64 .positive
              (mant.toNat <<< sh) te .exact)) = false :=
          (congrArg (fun u => f64IsFinite (packFloat .d u))
            (round_eq_roundWithAccuracy .positive mant.toNat se)).symm.trans hfinF
        have hte_le : te ≤ Format.binary64.targetExponent
            (totalExponent (mant.toNat <<< sh) te) := by
          rw [targetExponent_b64]
          have hlog : (mant.toNat <<< sh).log2 = mant.toNat.log2 + sh := by
            rw [Nat.shiftLeft_eq]; exact log2_mul_two_pow hmpos sh
          rw [hlog]; dsimp only [te, sh]; rw [targetExponent_b64]; omega
        have hx_eq : ((mant.toNat <<< sh : Nat) : Rat) * pow2Z te = f64ValRat a + f64ValRat b := by
          rw [← hsum_eq, Nat.shiftLeft_eq, Rat.natCast_mul, ← pow2Z_ofNat_eq]
          have hpe : pow2Z (sh : Int) * pow2Z te = pow2Z se := by
            rw [← pow2Z_add]; congr 1; dsimp only [sh, te]; omega
          have hposm : ((mant.toNat : Nat) : Rat) = (mant : Rat) := by
            rw [← Rat.intCast_natCast, Int.toNat_of_nonneg (by omega)]
          grind
        obtain ⟨hpack, hge⟩ := roundWithAccuracy_overflow_bound (s := .positive) (acc := .exact)
          hte_le (x := f64ValRat a + f64ValRat b)
          (by unfold AccBracket; exact hx_eq.symm) hfinF'
        have hpack' : packFloat .d (UnpackedFloat.round .binary64 .positive mant.toNat se) =
            ivInfOfSign .positive :=
          (congrArg (packFloat .d)
            (round_eq_roundWithAccuracy .positive mant.toNat se)).trans hpack
        exact Or.inr (Or.inl ⟨hpack', hge⟩)

public theorem fsub_nearestOrOverflow {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true) :
    (UnpackedFloat.sub .binary64 (unpackFloat .d a) (unpackFloat .d b)).isNaN = false ∧
    NearestOrOverflow (f64ValRat a - f64ValRat b) (f64Sub a b) := by
  have hnb : f64IsFinite (b ^^^ ivSignMask) = true := by rw [ivSignMask, f64IsFinite_fneg]; exact hb
  have ⟨hnan, hno⟩ := fadd_nearestOrOverflow ha hnb
  have hsub_unp : UnpackedFloat.sub .binary64 (unpackFloat .d a) (unpackFloat .d b) =
      UnpackedFloat.add .binary64 (unpackFloat .d a) (unpackFloat .d (b ^^^ ivSignMask)) := by
    have hnbu : unpackFloat .d (b ^^^ ivSignMask) =
        match unpackFloat .d b with
        | .notANumber => .notANumber
        | .infinity s => .infinity (-s)
        | .zero s => .zero (-s)
        | .finite s m e h => .finite (-s) m e h := by
      have hexp : UnpackedFloat.unpackExponent (spec := .binary64) (b ^^^ ivSignMask) =
          UnpackedFloat.unpackExponent (spec := .binary64) b :=
        BitVec.eq_of_toNat_eq (by
          rw [unpackExponent_toNat_eq_f64Exp, unpackExponent_toNat_eq_f64Exp,
            ivSignMask, f64Exp_fneg])
      have hman : UnpackedFloat.unpackMantissa (spec := .binary64) (b ^^^ ivSignMask) =
          UnpackedFloat.unpackMantissa (spec := .binary64) b :=
        BitVec.eq_of_toNat_eq (by
          rw [unpackMantissa_toNat_eq_f64Mant, unpackMantissa_toNat_eq_f64Mant, ivSignMask,
            f64Mant_fneg])
      have hsg : UnpackedFloat.Sign.ofBitVec
          (UnpackedFloat.unpackSign (spec := .binary64) (b ^^^ ivSignMask)) =
          -(UnpackedFloat.Sign.ofBitVec (UnpackedFloat.unpackSign (spec := .binary64) b)) := by
        rw [unpackSign_eq_f64Sign, unpackSign_eq_f64Sign, ivSignMask,
          show f64Sign (b ^^^ 0x8000000000000000#64) = !f64Sign b by unfold f64Sign; simp]
        cases f64Sign b <;> rfl
      change UnpackedFloat.unpack .binary64 (b ^^^ ivSignMask) =
        match UnpackedFloat.unpack .binary64 b with
        | .notANumber => .notANumber | .infinity s => .infinity (-s)
        | .zero s => .zero (-s) | .finite s m e h => .finite (-s) m e h
      unfold UnpackedFloat.unpack
      by_cases h1 : UnpackedFloat.unpackExponent (spec := .binary64) b = -1#11
      · have h1' := hexp.trans h1
        by_cases hm : UnpackedFloat.unpackMantissa (spec := .binary64) b = 0#52
        · have hm' := hman.trans hm; simp only [h1, h1', hm, hm', ↓reduceIte, hsg]
        · have hm' : UnpackedFloat.unpackMantissa (spec := .binary64) (b ^^^ ivSignMask) ≠ 0#52 :=
            by rwa [hman]
          simp only [h1, h1', hm, hm', ↓reduceIte]
      · have h1' : UnpackedFloat.unpackExponent (spec := .binary64) (b ^^^ ivSignMask) ≠ -1#11 :=
          by rwa [hexp]
        simp only [h1, h1', ↓reduceIte]
        by_cases h0 : UnpackedFloat.unpackExponent (spec := .binary64) b = 0#11
        · have h0' := hexp.trans h0
          simp only [h0, h0', ↓reduceIte]
          by_cases hm : UnpackedFloat.unpackMantissa (spec := .binary64) b = 0#52
          · have hm' := hman.trans hm; simp only [hm, hm', ↓reduceDIte, hsg]
          · have hm' : UnpackedFloat.unpackMantissa (spec := .binary64) (b ^^^ ivSignMask) ≠ 0#52 :=
              by rwa [hman]
            simp only [hm, hm', ↓reduceDIte]
            rw [UnpackedFloat.finite.injEq]; exact ⟨hsg, by rw [hman], rfl⟩
        · have h0' : UnpackedFloat.unpackExponent (spec := .binary64) (b ^^^ ivSignMask) ≠ 0#11 :=
            by rwa [hexp]
          simp only [h0, h0', ↓reduceIte]
          rw [UnpackedFloat.finite.injEq]; exact ⟨hsg, by rw [hman], by rw [hexp]⟩
    rw [hnbu]
    cases unpackFloat .d a <;> cases unpackFloat .d b <;> try rfl
    unfold UnpackedFloat.sub UnpackedFloat.add; dsimp only; congr 1
    have hneg_apply : ∀ (s : UnpackedFloat.Sign) (k : Int), -s.apply k = (-s).apply k := fun s k =>
      by cases s with
         | positive => rfl
         | negative => change -(-k) = k; exact Int.neg_neg k
    rw [Int.sub_eq_add_neg, hneg_apply]
  rw [hsub_unp]; refine ⟨hnan, ?_⟩
  unfold f64Sub; rw [hsub_unp]
  rw [ivSignMask, f64ValRat_neg, show f64ValRat a + -f64ValRat b = f64ValRat a - f64ValRat b by
    grind] at hno
  exact hno

public theorem fmul_nearestOrOverflow {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true) :
    (UnpackedFloat.mul .binary64 (unpackFloat .d a) (unpackFloat .d b)).isNaN = false ∧
    NearestOrOverflow (f64ValRat a * f64ValRat b) (f64Mul a b) := by
  have hfa : (unpackFloat .d a).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hfb : (unpackFloat .d b).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hnotNan :
      (UnpackedFloat.mul .binary64 (unpackFloat .d a) (unpackFloat .d b)).isNaN = false := by
    cases hua : unpackFloat .d a <;> cases hub : unpackFloat .d b <;>
      simp [hua, hub, UnpackedFloat.isFinite] at hfa hfb ⊢
    all_goals unfold UnpackedFloat.mul; try rfl
    · exact roundWithAccuracy_isNaN_false _ _ _ _
  refine ⟨hnotNan, ?_⟩
  by_cases hfin : f64IsFinite (f64Mul a b) = true
  · exact Or.inl ⟨hfin, fmul_isNearestF64 ha hb hfin⟩
  · have hfinF := Bool.eq_false_iff.mpr hfin
    have hva := unpacked_finite_val_eq a (unpackFloat .d a) rfl hfa
    have hvb := unpacked_finite_val_eq b (unpackFloat .d b) rfl hfb
    unfold f64Mul at hfinF ⊢
    cases hua : unpackFloat .d a <;> cases hub : unpackFloat .d b <;>
      simp [hua, hub, UnpackedFloat.isFinite] at hfa hfb hfinF ⊢
    · exfalso; unfold UnpackedFloat.mul at hfinF; rw [(pack_zero_props _).1] at hfinF; cases hfinF
    · exfalso; unfold UnpackedFloat.mul at hfinF; rw [(pack_zero_props _).1] at hfinF; cases hfinF
    · exfalso; unfold UnpackedFloat.mul at hfinF; rw [(pack_zero_props _).1] at hfinF; cases hfinF
    rename_i sa ma ea hma sb mb eb hmb
    rw [hua] at hva; rw [hub] at hvb; simp only [unpackedToRat?, Option.some.injEq] at hva hvb
    have hbda := unpacked_bounds_of_unpack a sa ma ea hma hua
    have hbdb := unpacked_bounds_of_unpack b sb mb eb hmb hub
    have hle : ea + eb ≤ Format.binary64.targetExponent (totalExponent (ma * mb) (ea + eb)) := by
      rw [targetExponent_b64]
      rcases hbda with ⟨rfl, _⟩ | ⟨hma52, _, _, _⟩
      · rcases hbdb with ⟨rfl, _⟩ | ⟨hmb52, _, _, _⟩
        · omega
        · have := (Nat.le_log2 (Nat.ne_of_gt (Nat.mul_pos hma hmb))).mpr
            (Nat.le_trans hmb52 (Nat.le_mul_of_pos_left mb hma)); omega
      · have := (Nat.le_log2 (Nat.ne_of_gt (Nat.mul_pos hma hmb))).mpr
          (Nat.le_trans hma52 (Nat.le_mul_of_pos_right ma hmb)); omega
    have hprod : signRat (sa * sb) * (((ma * mb : Nat) : Rat) * pow2Z (ea + eb)) =
        f64ValRat a * f64ValRat b := by
      rw [← hva, ← hvb, signRat_mul, Rat.natCast_mul, pow2Z_add]; grind
    unfold UnpackedFloat.mul at hfinF ⊢
    obtain ⟨hpack, hge⟩ := roundWithAccuracy_overflow_bound hle
      (acc := .exact) (x := ((ma * mb : Nat) : Rat) * pow2Z (ea + eb))
      (by unfold AccBracket; rfl) hfinF
    cases sa <;> cases sb
    · exact Or.inr (Or.inl ⟨hpack, by
        have h1 : signRat (UnpackedFloat.Sign.negative * UnpackedFloat.Sign.negative) = 1 := rfl
        rw [h1] at hprod; grind⟩)
    · exact Or.inr (Or.inr ⟨hpack, by
        have h1 : signRat (UnpackedFloat.Sign.negative * UnpackedFloat.Sign.positive) = -1 := rfl
        rw [h1] at hprod; rw [f64ValRat_maxFinN]; rw [f64ValRat_maxFinP] at hge; grind⟩)
    · exact Or.inr (Or.inr ⟨hpack, by
        have h1 : signRat (UnpackedFloat.Sign.positive * UnpackedFloat.Sign.negative) = -1 := rfl
        rw [h1] at hprod; rw [f64ValRat_maxFinN]; rw [f64ValRat_maxFinP] at hge; grind⟩)
    · exact Or.inr (Or.inl ⟨hpack, by
        have h1 : signRat (UnpackedFloat.Sign.positive * UnpackedFloat.Sign.positive) = 1 := rfl
        rw [h1] at hprod; grind⟩)

public theorem fdiv_nearestOrOverflow {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true) (hb0 : f64ValRat b ≠ 0) :
    (UnpackedFloat.div .binary64 (unpackFloat .d a) (unpackFloat .d b)).isNaN = false ∧
    NearestOrOverflow (f64ValRat a / f64ValRat b) (f64Div a b) := by
  have hfa : (unpackFloat .d a).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hfb : (unpackFloat .d b).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hva := unpacked_finite_val_eq a (unpackFloat .d a) rfl hfa
  have hvb := unpacked_finite_val_eq b (unpackFloat .d b) rfl hfb
  have hnotNan :
      (UnpackedFloat.div .binary64 (unpackFloat .d a) (unpackFloat .d b)).isNaN = false := by
    cases hub : unpackFloat .d b <;>
      simp [hub, UnpackedFloat.isFinite, unpackedToRat?] at hfb hvb
    · exact absurd hvb.symm hb0
    · cases hua : unpackFloat .d a <;> simp [hua, UnpackedFloat.isFinite] at hfa
      · rfl
      · unfold UnpackedFloat.div UnpackedFloat.divCore
        dsimp only; exact roundWithAccuracy_isNaN_false _ _ _ _
  refine ⟨hnotNan, ?_⟩
  by_cases hfin : f64IsFinite (f64Div a b) = true
  · exact Or.inl ⟨hfin, fdiv_isNearestF64 ha hb hb0 hfin⟩
  · have hfinF := Bool.eq_false_iff.mpr hfin
    unfold f64Div at hfinF ⊢
    cases hub : unpackFloat .d b <;>
      simp [hub, UnpackedFloat.isFinite, unpackedToRat?] at hfb hvb
    · exact absurd hvb.symm hb0
    · rename_i sb mb eb hmb
      cases hua : unpackFloat .d a <;>
        simp [hua, UnpackedFloat.isFinite, unpackedToRat?] at hfa hva
      · exfalso; rw [hua, hub] at hfinF; unfold UnpackedFloat.div at hfinF
        rw [(pack_zero_props _).1] at hfinF; cases hfinF
      · rename_i sa ma ea hma
        rw [hua, hub] at hfinF
        unfold UnpackedFloat.div UnpackedFloat.divCore at hfinF ⊢; dsimp only at hfinF ⊢
        let te := min (ea - eb)
          (Format.binary64.targetExponent (totalExponent ma ea - totalExponent mb eb))
        let sh := (ea - eb - te).toNat; let m := ma <<< sh
        let q := m / mb; let rem := m % mb
        let acc := UnpackedFloat.accuracyOfFraction rem mb
        have hte_le : te ≤ Format.binary64.targetExponent (totalExponent q te) := by
          rw [targetExponent_b64]
          by_cases hsub : totalExponent ma ea - totalExponent mb eb - 53 < -1074
          · have hte_min : Format.binary64.targetExponent
                (totalExponent ma ea - totalExponent mb eb) = -1074 := by
              dsimp only [Format.targetExponent, Format.minExponent, Format.mantissaBits,
                Format.binary64]; omega
            have : te ≤ -1074 := by dsimp only [te]; rw [hte_min]; omega
            omega
          · have hte_bnd : te ≤ (ma.log2 : Int) - (mb.log2 : Int) + ea - eb - 53 := by
              have h1 : te ≤ Format.binary64.targetExponent
                  (totalExponent ma ea - totalExponent mb eb) := Int.min_le_right _ _
              dsimp only [Format.targetExponent, totalExponent, Format.minExponent,
                Format.mantissaBits, Format.binary64] at h1 hsub
              omega
            have hm_ge : 2 ^ 52 * mb ≤ m := by
              have hp1 := Nat.pow_le_pow_right (n := 2) (by omega)
                (show mb.log2 + 53 ≤ ma.log2 + sh by dsimp only [sh]; omega)
              have hp2 : 2 ^ (mb.log2 + 53) = 2 ^ 52 * 2 ^ (mb.log2 + 1) := by
                rw [← Nat.pow_add]; congr 1; omega
              have hmul1 : 2 ^ (ma.log2 + sh) ≤ ma * 2 ^ sh := by
                rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ (Nat.log2_self_le (Nat.ne_of_gt hma))
              have hmul2 := Nat.mul_le_mul_left (2 ^ 52) (Nat.le_of_lt (Nat.lt_log2_self (n := mb)))
              have hm_eq : m = ma * 2 ^ sh := Nat.shiftLeft_eq _ _; omega
            have hq_ge : 2 ^ 52 ≤ q := (Nat.le_div_iff_mul_le hmb).mpr hm_ge
            have := (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos 52) hq_ge))).mpr
              hq_ge
            omega
        let x : Rat := ((ma : Rat) * pow2Z ea) / ((mb : Rat) * pow2Z eb)
        have hmb_pos : (0 : Rat) < (mb : Rat) := Rat.natCast_pos.mpr hmb
        have hx_eq : x = ((m : Rat) / (mb : Rat)) * pow2Z te := by
          dsimp only [x, m]; rw [Nat.shiftLeft_eq, Rat.natCast_mul, ← pow2Z_ofNat_eq sh]
          have hdiv_pow : pow2Z ea / pow2Z eb = pow2Z (ea - eb) := by
            have : pow2Z ea = pow2Z (ea - eb) * pow2Z eb := by rw [← pow2Z_add]; congr 1; omega
            have := pow2Z_pos eb; grind
          have hpe : pow2Z (ea - eb) = pow2Z (sh : Int) * pow2Z te := by
            rw [← pow2Z_add]; congr 1; dsimp only [sh, te]; omega
          have := pow2Z_pos eb
          calc ((ma : Rat) * pow2Z ea) / ((mb : Rat) * pow2Z eb)
              = ((ma : Rat) / (mb : Rat)) * (pow2Z ea / pow2Z eb) := by grind
            _ = ((ma : Rat) / (mb : Rat)) * (pow2Z (sh : Int) * pow2Z te) := by rw [hdiv_pow, hpe]
            _ = _ := by grind
        have hbr : AccBracket q te acc x := by
          rw [hx_eq]
          have hdm : (m : Rat) = (q : Rat) * (mb : Rat) + (rem : Rat) := by
            conv => lhs; rw [(Nat.div_add_mod m mb).symm]
            rw [Rat.natCast_add, Rat.natCast_mul]; grind
          have hpt := pow2Z_pos te; have hrem_lt := Nat.mod_lt m hmb
          rw [show (m : Rat) / (mb : Rat) = (q : Rat) + (rem : Rat) / (mb : Rat) by rw [hdm]; grind]
          unfold acc UnpackedFloat.accuracyOfFraction
          by_cases hr0 : rem = 0
          · simp only [hr0, ↓reduceIte, AccBracket]; simp; grind
          · simp only [hr0, ↓reduceIte]
            have hfrac_pos := rat_div_pos (Rat.natCast_pos.mpr (show 0 < rem by omega)) hmb_pos
            have hfrac_lt1 : (rem : Rat) / (mb : Rat) < 1 := by
              have hlt_r := Rat.natCast_lt_natCast.mpr hrem_lt
              have := (rat_div_le_iff hmb_pos).mpr (show (rem : Rat) ≤ 1 * (mb : Rat) by grind)
              have : (rem : Rat) / (mb : Rat) ≠ 1 := fun heq => by
                have := congrArg (· * (mb : Rat)) heq; grind
              grind
            by_cases hlt : 2 * rem < mb
            · rw [show compare (2 * rem) mb = .lt by simp [Ord.compare, compareOfLessAndEq, hlt]]
              unfold AccBracket
              have h2r : 2 * (rem : Rat) < (mb : Rat) := by
                have := Rat.natCast_lt_natCast.mpr hlt; rwa [Rat.natCast_mul] at this
              have := rat_div_pos (by grind : 0 < (mb : Rat) - 2 * (rem : Rat))
                (by grind : 0 < 2 * (mb : Rat))
              have : ((mb : Rat) - 2 * (rem : Rat)) / (2 * (mb : Rat)) =
                  1 / 2 - (rem : Rat) / (mb : Rat) := by grind
              have := rat_mul_pos hfrac_pos hpt
              have := rat_mul_pos (by grind : 0 < 1 / 2 - (rem : Rat) / (mb : Rat)) hpt; grind
            · by_cases heq2 : 2 * rem = mb
              · rw [show compare (2 * rem) mb = .eq by
                  simp [Ord.compare, compareOfLessAndEq, heq2]]
                unfold AccBracket
                have h2r : 2 * (rem : Rat) = (mb : Rat) := by
                  have := congrArg (fun n : Nat => (n : Rat)) heq2; rwa [Rat.natCast_mul] at this
                rw [show (rem : Rat) / (mb : Rat) = 1 / 2 by grind]
              · rw [show compare (2 * rem) mb = .gt by
                  simp [Ord.compare, compareOfLessAndEq, hlt, heq2]]
                unfold AccBracket
                have h2r : (mb : Rat) < 2 * (rem : Rat) := by
                  have := Rat.natCast_lt_natCast.mpr (show mb < 2 * rem by omega)
                  rwa [Rat.natCast_mul] at this
                have := rat_div_pos (by grind : 0 < 2 * (rem : Rat) - (mb : Rat))
                  (by grind : 0 < 2 * (mb : Rat))
                have : (2 * (rem : Rat) - (mb : Rat)) / (2 * (mb : Rat)) =
                    (rem : Rat) / (mb : Rat) - 1 / 2 := by grind
                have := rat_mul_pos (by grind : 0 < (rem : Rat) / (mb : Rat) - 1 / 2) hpt
                have := rat_mul_pos (by grind : 0 < 1 - (rem : Rat) / (mb : Rat)) hpt; grind
        have hquot : signRat (sa / sb) * x = f64ValRat a / f64ValRat b := by
          rw [← hva, ← hvb, signRat_div]; dsimp only [x]
          have : signRat sb * signRat sb = 1 := by cases sb <;> (unfold signRat; grind)
          have : signRat sb ≠ 0 := by cases sb <;> (unfold signRat; grind)
          have := rat_mul_pos hmb_pos (pow2Z_pos eb); grind
        obtain ⟨hpack, hge⟩ := roundWithAccuracy_overflow_bound hte_le hbr hfinF
        cases sa <;> cases sb
        · exact Or.inr (Or.inl ⟨hpack, by
            have h1 : signRat (UnpackedFloat.Sign.negative / UnpackedFloat.Sign.negative) = 1 := rfl
            rw [h1] at hquot; grind⟩)
        · exact Or.inr (Or.inr ⟨hpack, by
            have h1 : signRat (UnpackedFloat.Sign.negative / UnpackedFloat.Sign.positive) = -1 :=
              rfl
            rw [h1] at hquot; rw [f64ValRat_maxFinN]; rw [f64ValRat_maxFinP] at hge; grind⟩)
        · exact Or.inr (Or.inr ⟨hpack, by
            have h1 : signRat (UnpackedFloat.Sign.positive / UnpackedFloat.Sign.negative) = -1 :=
              rfl
            rw [h1] at hquot; rw [f64ValRat_maxFinN]; rw [f64ValRat_maxFinP] at hge; grind⟩)
        · exact Or.inr (Or.inl ⟨hpack, by
            have h1 : signRat (UnpackedFloat.Sign.positive / UnpackedFloat.Sign.positive) = 1 := rfl
            rw [h1] at hquot; grind⟩)

public theorem ffma_nearestOrOverflow {a b c : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true) (hc : f64IsFinite c = true) :
    (UnpackedFloat.fma .binary64
      (unpackFloat .d a) (unpackFloat .d b) (unpackFloat .d c)).isNaN = false ∧
    NearestOrOverflow (f64ValRat a * f64ValRat b + f64ValRat c) (f64Fma a b c) := by
  have hfa : (unpackFloat .d a).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hfb : (unpackFloat .d b).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hfc : (unpackFloat .d c).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hnotNan :
      (UnpackedFloat.fma .binary64
        (unpackFloat .d a) (unpackFloat .d b) (unpackFloat .d c)).isNaN = false := by
    cases hua : unpackFloat .d a <;> cases hub : unpackFloat .d b <;>
      cases huc : unpackFloat .d c <;>
      simp [hua, hub, huc, UnpackedFloat.isFinite] at hfa hfb hfc ⊢
    all_goals dsimp only [UnpackedFloat.fma]
    all_goals try rfl
    all_goals try (split <;> rfl)
    · exact roundWithAccuracy_isNaN_false _ _ _ _
    · dsimp only [UnpackedFloat.decreaseExponent, UnpackedFloat.normalize]
      split
      · exact roundWithAccuracy_isNaN_false _ _ _ _
      · rfl
      · exact roundWithAccuracy_isNaN_false _ _ _ _
  refine ⟨hnotNan, ?_⟩
  by_cases hfin : f64IsFinite (f64Fma a b c) = true
  · exact Or.inl ⟨hfin, ffma_isNearestF64 ha hb hc hfin⟩
  · have hfinF := Bool.eq_false_iff.mpr hfin
    have hva := unpacked_finite_val_eq a (unpackFloat .d a) rfl hfa
    have hvb := unpacked_finite_val_eq b (unpackFloat .d b) rfl hfb
    have hvc := unpacked_finite_val_eq c (unpackFloat .d c) rfl hfc
    unfold f64Fma at hfinF ⊢
    cases hua : unpackFloat .d a <;> cases hub : unpackFloat .d b <;>
      cases huc : unpackFloat .d c <;>
      simp [hua, hub, huc, UnpackedFloat.isFinite] at hfa hfb hfc hfinF ⊢
    · exfalso; dsimp only [UnpackedFloat.fma] at hfinF
      split at hfinF <;> (rw [(pack_zero_props _).1] at hfinF; cases hfinF)
    · exfalso; dsimp only [UnpackedFloat.fma] at hfinF
      rw [← huc, (pack_unpack_props hc).1] at hfinF; cases hfinF
    · exfalso; dsimp only [UnpackedFloat.fma] at hfinF
      split at hfinF <;> (rw [(pack_zero_props _).1] at hfinF; cases hfinF)
    · exfalso; dsimp only [UnpackedFloat.fma] at hfinF
      rw [← huc, (pack_unpack_props hc).1] at hfinF; cases hfinF
    · exfalso; dsimp only [UnpackedFloat.fma] at hfinF
      split at hfinF <;> (rw [(pack_zero_props _).1] at hfinF; cases hfinF)
    · exfalso; dsimp only [UnpackedFloat.fma] at hfinF
      rw [← huc, (pack_unpack_props hc).1] at hfinF; cases hfinF
    · rename_i sa ma ea hma sb mb eb hmb sc
      rw [hua] at hva; rw [hub] at hvb; rw [huc] at hvc
      simp only [unpackedToRat?, Option.some.injEq] at hva hvb hvc
      have hbda := unpacked_bounds_of_unpack a sa ma ea hma hua
      have hbdb := unpacked_bounds_of_unpack b sb mb eb hmb hub
      have hle : ea + eb ≤
          Format.binary64.targetExponent (totalExponent (ma * mb) (ea + eb)) := by
        rw [targetExponent_b64]
        rcases hbda with ⟨rfl, _⟩ | ⟨hma52, _, _, _⟩
        · rcases hbdb with ⟨rfl, _⟩ | ⟨hmb52, _, _, _⟩
          · omega
          · have := (Nat.le_log2 (Nat.ne_of_gt (Nat.mul_pos hma hmb))).mpr
              (Nat.le_trans hmb52 (Nat.le_mul_of_pos_left mb hma)); omega
        · have := (Nat.le_log2 (Nat.ne_of_gt (Nat.mul_pos hma hmb))).mpr
            (Nat.le_trans hma52 (Nat.le_mul_of_pos_right ma hmb)); omega
      have hprod : signRat (sa * sb) * (((ma * mb : Nat) : Rat) * pow2Z (ea + eb)) =
          f64ValRat a * f64ValRat b + f64ValRat c := by
        rw [← hva, ← hvb, ← hvc, signRat_mul, Rat.natCast_mul, pow2Z_add]; grind
      unfold UnpackedFloat.fma at hfinF ⊢
      obtain ⟨hpack, hge⟩ := roundWithAccuracy_overflow_bound hle
        (acc := .exact) (x := ((ma * mb : Nat) : Rat) * pow2Z (ea + eb))
        (by unfold AccBracket; rfl) hfinF
      cases sa <;> cases sb
      · exact Or.inr (Or.inl ⟨hpack, by
          have h1 : signRat (UnpackedFloat.Sign.negative * UnpackedFloat.Sign.negative) = 1 := rfl
          rw [h1] at hprod; grind⟩)
      · exact Or.inr (Or.inr ⟨hpack, by
          have h1 : signRat (UnpackedFloat.Sign.negative * UnpackedFloat.Sign.positive) = -1 := rfl
          rw [h1] at hprod; rw [f64ValRat_maxFinN]; rw [f64ValRat_maxFinP] at hge; grind⟩)
      · exact Or.inr (Or.inr ⟨hpack, by
          have h1 : signRat (UnpackedFloat.Sign.positive * UnpackedFloat.Sign.negative) = -1 := rfl
          rw [h1] at hprod; rw [f64ValRat_maxFinN]; rw [f64ValRat_maxFinP] at hge; grind⟩)
      · exact Or.inr (Or.inl ⟨hpack, by
          have h1 : signRat (UnpackedFloat.Sign.positive * UnpackedFloat.Sign.positive) = 1 := rfl
          rw [h1] at hprod; grind⟩)
    · rename_i sa ma ea hma sb mb eb hmb sc mc ec hmc
      rw [hua] at hva; rw [hub] at hvb; rw [huc] at hvc
      simp only [unpackedToRat?, Option.some.injEq] at hva hvb hvc
      unfold UnpackedFloat.fma UnpackedFloat.decreaseExponent at hfinF ⊢; dsimp only at hfinF ⊢
      let se := min (ea + eb) ec
      let mant : Int :=
        (sa * sb).apply ((ma * mb) <<< (ea + eb - se).toNat) +
        sc.apply (mc <<< (ec - se).toNat)
      have hsum_eq : (mant : Rat) * pow2Z se = f64ValRat a * f64ValRat b + f64ValRat c := by
        dsimp only [mant]
        rw [Rat.intCast_add, signRat_apply, signRat_apply, ← hva, ← hvb, ← hvc]
        have h1 := shiftLeft_pow2Z (ma * mb) (ea + eb) se (by omega)
        have h2 := shiftLeft_pow2Z mc ec se (by omega)
        calc (signRat (sa * sb) * (((ma * mb) <<< (ea + eb - se).toNat : Nat) : Rat) +
              signRat sc * ((mc <<< (ec - se).toNat : Nat) : Rat)) * pow2Z se
            = signRat (sa * sb) *
                ((((ma * mb) <<< (ea + eb - se).toNat : Nat) : Rat) * pow2Z se) +
              signRat sc * (((mc <<< (ec - se).toNat : Nat) : Rat) * pow2Z se) := by grind
          _ = signRat (sa * sb) * (((ma * mb : Nat) : Rat) * pow2Z (ea + eb)) +
              signRat sc * ((mc : Rat) * pow2Z ec) := by rw [h1, h2]
          _ = _ := by rw [signRat_mul, Rat.natCast_mul, pow2Z_add]; grind
      unfold UnpackedFloat.normalize at hfinF ⊢
      generalize hcmp :
        compare ((sa * sb).apply ((ma * mb) <<< (ea + eb - se).toNat) +
          sc.apply (mc <<< (ec - se).toNat)) 0 = ord
        at hfinF ⊢
      cases ord with
      | lt =>
        have hcmp' : compare mant 0 = .lt := hcmp
        have hmpos : 0 < (-mant).toNat := by
          simp only [Ord.compare, compareOfLessAndEq] at hcmp'
          split at hcmp'
          · omega
          · split at hcmp' <;> cases hcmp'
        let te := min se (Format.binary64.targetExponent (totalExponent (-mant).toNat se))
        let sh := (se - te).toNat
        have hfinF' : f64IsFinite (packFloat .d
            (UnpackedFloat.roundWithAccuracy .binary64 .negative
              ((-mant).toNat <<< sh) te .exact)) = false :=
          (congrArg (fun u => f64IsFinite (packFloat .d u))
            (round_eq_roundWithAccuracy .negative (-mant).toNat se)).symm.trans hfinF
        have hte_le : te ≤ Format.binary64.targetExponent
            (totalExponent ((-mant).toNat <<< sh) te) := by
          rw [targetExponent_b64]
          have hlog : ((-mant).toNat <<< sh).log2 = (-mant).toNat.log2 + sh := by
            rw [Nat.shiftLeft_eq]; exact log2_mul_two_pow hmpos sh
          rw [hlog]; dsimp only [te, sh]; rw [targetExponent_b64]; omega
        have hx_eq : (((-mant).toNat <<< sh : Nat) : Rat) * pow2Z te =
            -(f64ValRat a * f64ValRat b + f64ValRat c) := by
          rw [← hsum_eq, Nat.shiftLeft_eq, Rat.natCast_mul, ← pow2Z_ofNat_eq]
          have hpe : pow2Z (sh : Int) * pow2Z te = pow2Z se := by
            rw [← pow2Z_add]; congr 1; dsimp only [sh, te]; omega
          have hnegm : (((-mant).toNat : Nat) : Rat) = -(mant : Rat) := by
            rw [← Rat.intCast_natCast, Int.toNat_of_nonneg (by omega), Rat.intCast_neg]
          grind
        obtain ⟨hpack, hge⟩ := roundWithAccuracy_overflow_bound (s := .negative) (acc := .exact)
          hte_le (x := -(f64ValRat a * f64ValRat b + f64ValRat c))
          (by unfold AccBracket; exact hx_eq.symm) hfinF'
        have hpack' : packFloat .d (UnpackedFloat.round .binary64 .negative (-mant).toNat se) =
            ivInfOfSign .negative :=
          (congrArg (packFloat .d)
            (round_eq_roundWithAccuracy .negative (-mant).toNat se)).trans hpack
        exact Or.inr (Or.inr ⟨hpack',
          by rw [f64ValRat_maxFinN]; rw [f64ValRat_maxFinP] at hge; grind⟩)
      | eq => rw [(pack_zero_props _).1] at hfinF; cases hfinF
      | gt =>
        have hcmp' : compare mant 0 = .gt := hcmp
        have hmpos : 0 < mant.toNat := by
          simp only [Ord.compare, compareOfLessAndEq] at hcmp'
          split at hcmp'
          · cases hcmp'
          · split at hcmp'
            · cases hcmp'
            · omega
        let te := min se (Format.binary64.targetExponent (totalExponent mant.toNat se))
        let sh := (se - te).toNat
        have hfinF' : f64IsFinite (packFloat .d
            (UnpackedFloat.roundWithAccuracy .binary64 .positive
              (mant.toNat <<< sh) te .exact)) = false :=
          (congrArg (fun u => f64IsFinite (packFloat .d u))
            (round_eq_roundWithAccuracy .positive mant.toNat se)).symm.trans hfinF
        have hte_le : te ≤ Format.binary64.targetExponent
            (totalExponent (mant.toNat <<< sh) te) := by
          rw [targetExponent_b64]
          have hlog : (mant.toNat <<< sh).log2 = mant.toNat.log2 + sh := by
            rw [Nat.shiftLeft_eq]; exact log2_mul_two_pow hmpos sh
          rw [hlog]; dsimp only [te, sh]; rw [targetExponent_b64]; omega
        have hx_eq : ((mant.toNat <<< sh : Nat) : Rat) * pow2Z te =
            f64ValRat a * f64ValRat b + f64ValRat c := by
          rw [← hsum_eq, Nat.shiftLeft_eq, Rat.natCast_mul, ← pow2Z_ofNat_eq]
          have hpe : pow2Z (sh : Int) * pow2Z te = pow2Z se := by
            rw [← pow2Z_add]; congr 1; dsimp only [sh, te]; omega
          have hposm : ((mant.toNat : Nat) : Rat) = (mant : Rat) := by
            rw [← Rat.intCast_natCast, Int.toNat_of_nonneg (by omega)]
          grind
        obtain ⟨hpack, hge⟩ := roundWithAccuracy_overflow_bound (s := .positive) (acc := .exact)
          hte_le (x := f64ValRat a * f64ValRat b + f64ValRat c)
          (by unfold AccBracket; exact hx_eq.symm) hfinF'
        have hpack' : packFloat .d (UnpackedFloat.round .binary64 .positive mant.toNat se) =
            ivInfOfSign .positive :=
          (congrArg (packFloat .d)
            (round_eq_roundWithAccuracy .positive mant.toNat se)).trans hpack
        exact Or.inr (Or.inl ⟨hpack', hge⟩)

/-- `f64Sqrt` on any finite `x ≥ 0` is NEVER NaN and NEVER overflows! -/
public theorem fsqrt_finite_of_nonneg {x : BitVec 64}
    (hxFin : f64IsFinite x = true) (hxNN : 0 ≤ f64ValRat x) :
    (UnpackedFloat.sqrt .binary64 (unpackFloat .d x)).isNaN = false ∧
    f64IsFinite (f64Sqrt x) = true := by
  have hfx : (unpackFloat .d x).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hvx := unpacked_finite_val_eq x (unpackFloat .d x) rfl hfx
  cases hux : unpackFloat .d x with
  | notANumber | infinity _ => rw [hux] at hfx; cases hfx
  | zero sx =>
    refine ⟨rfl, ?_⟩
    unfold f64Sqrt; rw [hux]; exact (pack_zero_props sx).1
  | finite sx m e hm =>
    rw [hux] at hvx; simp only [unpackedToRat?, Option.some.injEq] at hvx
    cases sx with
    | negative =>
      have := rat_mul_pos (Rat.natCast_pos.mpr hm) (pow2Z_pos e)
      rw [← hvx] at hxNN; unfold signRat at hxNN; grind
    | positive =>
      have hnotNan : (UnpackedFloat.sqrt .binary64 (.finite .positive m e hm)).isNaN = false := by
        unfold UnpackedFloat.sqrt UnpackedFloat.sqrtCore
        dsimp only; exact roundWithAccuracy_isNaN_false _ _ _ _
      refine ⟨hnotNan, ?_⟩
      -- Every finite `x ≥ 0` has `x < 2^1024`, so `sqrt(x) < 2^512 << 2^1024`: cannot overflow!
      have hbd := unpacked_bounds_of_unpack x .positive m e hm hux
      have hm_lt53 : m < 2 ^ 53 := by
        have := Nat.pow_lt_pow_right (by decide : 1 < 2) (show 52 < 53 by omega)
        rcases hbd with ⟨_, h⟩ | ⟨_, h, _, _⟩ <;> omega
      have he_le971 : e ≤ 971 := by rcases hbd with ⟨rfl, _⟩ | ⟨_, _, _, h⟩ <;> omega
      unfold f64Sqrt; rw [hux]
      unfold UnpackedFloat.sqrt UnpackedFloat.sqrtCore; dsimp only
      let te := min (e.ediv 2)
        (Format.binary64.targetExponent ((totalExponent m e + 1).ediv 2))
      let sh := (e - 2 * te).toNat; let m' := m <<< sh
      let root := Nat.sqrt m'
      have h2te_le : 2 * te ≤ e := by
        have h1 : te ≤ e / 2 := Int.min_le_left _ _
        have h2 := Int.mul_ediv_add_emod e 2
        have h3 := Int.emod_nonneg e (by decide : (2 : Int) ≠ 0); omega
      have hte_lt : Format.binary64.targetExponent (totalExponent root te) ≤ 600 := by
        rw [targetExponent_b64]
        let k := (53 + sh + 1) / 2
        have hm'_lt : m' < 2 ^ (2 * k) := by
          dsimp only [m']; rw [Nat.shiftLeft_eq]
          have h1 := Nat.mul_lt_mul_of_pos_right hm_lt53 (Nat.two_pow_pos sh)
          have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 53 + sh ≤ 2 * k by omega)
          rw [← Nat.pow_add] at h1; exact Nat.lt_of_lt_of_le h1 h2
        have hrt_lt : root < 2 ^ k := by
          by_cases hlt : root < 2 ^ k
          · exact hlt
          · exfalso
            have hsq : root * root ≤ m' := Nat.sqrt_le m'
            have hmul := Nat.mul_le_mul (show 2 ^ k ≤ root by omega) (show 2 ^ k ≤ root by omega)
            rw [← Nat.pow_add, show k + k = 2 * k by omega] at hmul
            omega
        have hlog_root : root.log2 < k := by
          by_cases hr0 : root = 0
          · simp [hr0]; omega
          · exact (Nat.log2_lt hr0).mpr hrt_lt
        have hsh_eq : (sh : Int) = e - 2 * te := by dsimp only [sh]; omega
        omega
      -- Since `targetExponent (totalExponent root te) ≤ 600 < 971`, packing cannot overflow!
      generalize hacc :
        (if m' - root * root = 0 then UnpackedFloat.Accuracy.exact
         else .inexact (if m' - root * root ≤ root then .lt else .gt)) = acc
      let p1 := UnpackedFloat.shiftToTargetExponent .binary64 root te acc
      unfold UnpackedFloat.roundWithAccuracy; dsimp only
      have hp1_le : p1.2 ≤ 600 := by
        dsimp only [p1, UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent]; omega
      rcases Nat.eq_zero_or_pos p1.1.roundedMantissa with hr0 | hrpos
      · have hz : (UnpackedFloat.shiftToTargetExponent .binary64
            p1.1.roundedMantissa p1.2 .exact).1.mantissa = 0 := by
          rw [hr0]; dsimp only [UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent]
          rw [em_shiftRight_mantissa, ofMantissaAndAccuracy_mant]; simp
        split
        · exact (pack_zero_props .positive).1
        · rename_i hne; exact absurd hz hne
      · have hp2_le : (UnpackedFloat.shiftToTargetExponent .binary64
            p1.1.roundedMantissa p1.2 .exact).2 ≤ 900 := by
          dsimp only [UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent]
          rw [targetExponent_b64]
          have : p1.1.roundedMantissa < 2 ^ 54 := by
            have hm_lt : p1.1.mantissa < 2 ^ 53 := by
              dsimp only [p1, UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent]
              rcases Nat.eq_zero_or_pos root with hrt0 | hrtpos
              · rw [em_shiftRight_mantissa, ofMantissaAndAccuracy_mant, hrt0]; simp
              · rw [em_shiftRight_mantissa, ofMantissaAndAccuracy_mant]
                have hlog := Nat.lt_log2_self (n := root)
                have hte : (root.log2 : Int) + te - 52 ≤
                    Format.binary64.targetExponent (totalExponent root te) := by
                  rw [targetExponent_b64]; omega
                have hpow := Nat.pow_le_pow_right (n := 2) (by omega)
                  (show root.log2 + 1 ≤
                    (Format.binary64.targetExponent (totalExponent root te) - te).toNat + 53 by
                    omega)
                have hmul : 2 ^ ((Format.binary64.targetExponent
                    (totalExponent root te) - te).toNat + 53) =
                    2 ^ 53 * 2 ^ (Format.binary64.targetExponent
                      (totalExponent root te) - te).toNat := by
                  rw [Nat.pow_add, Nat.mul_comm]
                exact Nat.div_lt_of_lt_mul
                  (by rw [Nat.mul_comm, ← hmul]; exact Nat.lt_of_lt_of_le hlog hpow)
            unfold UnpackedFloat.ExtendedMantissa.roundedMantissa
            cases p1.1.accuracy with
            | exact => simp [UnpackedFloat.Accuracy.roundToNearestEven]; omega
            | inexact o =>
              cases o <;> simp [UnpackedFloat.Accuracy.roundToNearestEven] <;> omega
          have := (Nat.log2_lt (Nat.ne_of_gt hrpos)).mpr this
          omega
        split
        · exact (pack_zero_props .positive).1
        · exact f64IsFinite_pack_finite_of_exp_le .positive _ _ _ (Int.le_trans hp2_le (by omega))

/-- Exact `f64ValRat` of `f64_sub_lo` / `f64_sub_hi` / `f64_add_*` / `f64_mul_*` / `f64_div_*`. -/
theorem fcmpLeaf_eq_zero_iff {a : BitVec 64} (ha : f64IsFinite a = true) :
    fcmpLeaf .eq .d a 0#64 = true ↔ f64ValRat a = 0 := by
  simpa [f64ValRat_zero] using fcmpLeaf_eq_rat_eq ha f64IsFinite_zero

theorem fcmpLeaf_ne_zero_iff {a : BitVec 64} (ha : f64IsFinite a = true) :
    fcmpLeaf .ne .d a 0#64 = true ↔ f64ValRat a ≠ 0 := by
  simpa [f64ValRat_zero] using fcmpLeaf_eq_rat_ne ha f64IsFinite_zero

theorem fcmpLeaf_lt_zero_iff {a : BitVec 64} (ha : f64IsFinite a = true) :
    fcmpLeaf .lt .d a 0#64 = true ↔ f64ValRat a < 0 := by
  simpa [f64ValRat_zero] using fcmpLeaf_eq_rat_lt ha f64IsFinite_zero

theorem fcmpLeaf_le_zero_iff {a : BitVec 64} (ha : f64IsFinite a = true) :
    fcmpLeaf .le .d a 0#64 = true ↔ f64ValRat a ≤ 0 := by
  simpa [f64ValRat_zero] using fcmpLeaf_eq_rat_le ha f64IsFinite_zero

theorem fcmpLeaf_gt_zero_iff {a : BitVec 64} (ha : f64IsFinite a = true) :
    fcmpLeaf .gt .d a 0#64 = true ↔ 0 < f64ValRat a := by
  simpa [f64ValRat_zero] using fcmpLeaf_eq_rat_gt ha f64IsFinite_zero

theorem fcmpLeaf_ge_zero_iff {a : BitVec 64} (ha : f64IsFinite a = true) :
    fcmpLeaf .ge .d a 0#64 = true ↔ 0 ≤ f64ValRat a := by
  simpa [f64ValRat_zero] using fcmpLeaf_eq_rat_ge ha f64IsFinite_zero

theorem f64ValRat_nonneg_of_fabs (b : BitVec 64) :
    0 ≤ f64ValRat (b &&& ivAbsMask) := by
  rw [ivAbsMask, f64ValRat_fabs]; exact rat_abs_nonneg _

theorem f64_le_of_lo_hi_bounds {a b : BitVec 64}
    (ha : f64IsFinite a = true ∨ a = ivNInfBits)
    (hb : f64IsFinite b = true ∨ b = ivPInfBits) :
    fcmpLeaf .le .d a b = true ↔
      match decodeLoBound a, decodeHiBound b with
      | some lo, some hi => optBoundLe lo hi = true
      | _, _ => False := by
  rcases ha with haf | rfl <;> rcases hb with hbf | rfl
  · simp only [decodeLoBound, decodeHiBound, haf, hbf, ↓reduceIte, optBoundLe, decide_eq_true_eq]
    exact fcmpLeaf_eq_rat_le haf hbf
  · have hpi : (ivPInfBits == 0x7FF0000000000000#64) = true := rfl
    simp only [decodeLoBound, decodeHiBound, haf, f64IsFinite_pinf, hpi,
      Bool.false_eq_true, ↓reduceIte, optBoundLe, iff_true]
    exact fcmpLeaf_le_pinf haf
  · have hni : (ivNInfBits == 0xFFF0000000000000#64) = true := rfl
    simp only [decodeLoBound, decodeHiBound, f64IsFinite_ninf, hni, hbf,
      Bool.false_eq_true, ↓reduceIte, optBoundLe, iff_true]
    exact fcmpLeaf_ninf_le hbf
  · have hpi : (ivPInfBits == 0x7FF0000000000000#64) = true := rfl
    have hni : (ivNInfBits == 0xFFF0000000000000#64) = true := rfl
    simp only [decodeLoBound, decodeHiBound, f64IsFinite_ninf, f64IsFinite_pinf, hpi, hni,
      Bool.false_eq_true, ↓reduceIte, optBoundLe, iff_true]
    decide

/-! ## 2. Exact SysV LP64 Struct Models (`bwen_checker.h` & `bwen_solver.h`) -/

/-- Pure 13-word model of `BwenProb` (`bwen_checker.h:45-59`, `sizeof = 104`). -/
public structure BwenProbStruct where
  n : BitVec 64
  p : BitVec 64
  nGroups : BitVec 64
  pX : BitVec 64
  pY : BitVec 64
  pLamPos : BitVec 64
  pLamNeg : BitVec 64
  pRho : BitVec 64
  pLo : BitVec 64
  pHi : BitVec 64
  pGroupPtr : BitVec 64
  pGroupKind : BitVec 64
  pGroupW : BitVec 64
  deriving DecidableEq, Repr

/-- Exact 13-word (`104`-byte) memory image of `BwenProb` at address `addr`. -/
@[expose] public def BwenProbStruct.toWords (s : BwenProbStruct) : List (BitVec 64) :=
  [s.n, s.p, s.nGroups, s.pX, s.pY, s.pLamPos, s.pLamNeg, s.pRho,
   s.pLo, s.pHi, s.pGroupPtr, s.pGroupKind, s.pGroupW]

@[expose] public def BwenProbMem (addr : BitVec 64) (s : BwenProbStruct) : Mem 64 → Prop :=
  array64 addr s.toWords

/-- Pure 9-word model of `BwenCertOut` (`bwen_checker.h:61-71`, `sizeof = 72`). -/
public structure BwenCertOutStruct where
  D_lo : BitVec 64
  P_hi : BitVec 64
  gap_hi : BitVec 64
  rad_hi : BitVec 64
  tmp_lo : BitVec 64
  tmp_hi : BitVec 64
  certified : BitVec 64
  screenedCount : BitVec 64
  errCode : BitVec 64
  deriving DecidableEq, Repr

@[expose] public def BwenCertOutStruct.toWords (s : BwenCertOutStruct) : List (BitVec 64) :=
  [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi, s.tmp_lo, s.tmp_hi,
   s.certified, s.screenedCount, s.errCode]

@[expose] public def BwenCertOutMem (addr : BitVec 64) (s : BwenCertOutStruct) : Mem 64 → Prop :=
  array64 addr s.toWords

/-- Pure 4-word (`32`-byte) model of `BwenSolveCfg` (`bwen_solver.h:32-39`). -/
public structure BwenSolveCfgStruct where
  tol : BitVec 64
  maxIters : BitVec 64
  andersonM : BitVec 32
  enableScreen : BitVec 32
  checkFreq : BitVec 32
  warmStart : BitVec 32
  deriving DecidableEq, Repr

@[expose] public def BwenSolveCfgStruct.toWords (c : BwenSolveCfgStruct) : List (BitVec 64) :=
  [c.tol, c.maxIters,
   u32PairToU64 c.andersonM c.enableScreen,
   u32PairToU64 c.checkFreq c.warmStart]

@[expose] public def BwenSolveCfgMem (addr : BitVec 64) (c : BwenSolveCfgStruct) : Mem 64 → Prop :=
  array64 addr c.toWords

/-- Pure 33-word (`264`-byte) model of `BwenSolveState` (`bwen_solver.h:42-70`). -/
public structure BwenSolveStateStruct where
  cert : BwenCertOutStruct
  pBeta : BitVec 64
  pTheta : BitVec 64
  pScreen : BitVec 64
  pColNorm2 : BitVec 64
  pColNormHi : BitVec 64
  pGrpLip : BitVec 64
  pGrpFrob : BitVec 64
  pR : BitVec 64
  pWork2n : BitVec 64
  pBetaPrev : BitVec 64
  pBetaTmp : BitVec 64
  pRTmp : BitVec 64
  pWsGrp : BitVec 64
  pWsCoord : BitVec 64
  pExtraPool : BitVec 64
  pAaMat : BitVec 64
  pVR : BitVec 64
  pWsList : BitVec 64
  extraBytes : BitVec 64
  wsLen : BitVec 64
  iters : BitVec 64
  alphaTmp : BitVec 64
  aaCap : BitVec 32
  aaLen : BitVec 32
  rHistLen : BitVec 32
  dualKCap : BitVec 32
  deriving DecidableEq, Repr

@[expose] public def BwenSolveStateStruct.toWords (st : BwenSolveStateStruct) : List (BitVec 64) :=
  st.cert.toWords ++
  [st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi, st.pGrpLip, st.pGrpFrob,
   st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.pWsGrp, st.pWsCoord,
   st.pExtraPool, st.pAaMat, st.pVR, st.pWsList, st.extraBytes, st.wsLen, st.iters, st.alphaTmp,
   u32PairToU64 st.aaCap st.aaLen, u32PairToU64 st.rHistLen st.dualKCap]

@[expose] public def BwenSolveStateMem (addr : BitVec 64) (st : BwenSolveStateStruct) :
    Mem 64 → Prop :=
  array64 addr st.toWords

theorem bwenProbStruct_toWords_length (s : BwenProbStruct) : s.toWords.length = 13 := rfl
theorem bwenCertOutStruct_toWords_length (s : BwenCertOutStruct) : s.toWords.length = 9 := rfl
theorem bwenSolveCfgStruct_toWords_length (c : BwenSolveCfgStruct) : c.toWords.length = 4 := rfl
theorem bwenSolveStateStruct_toWords_length (st : BwenSolveStateStruct) :
    st.toWords.length = 33 := rfl

/-- Raw backing buffers referenced by a `BwenProbStruct` in memory. -/
public structure ProbBufs where
  xWs : List (BitVec 64)
  yWs : List (BitVec 64)
  lpWs : List (BitVec 64)
  lnWs : List (BitVec 64)
  rhoWs : List (BitVec 64)
  loWs : List (BitVec 64)
  hiWs : List (BitVec 64)
  gPtrWs : List (BitVec 32)
  gKindWs : List (BitVec 32)
  gWws : List (BitVec 64)

/-- Disjoint heap ownership of a `BwenProb` struct AND all its backing arrays. -/
@[expose] public def ProbMem (probPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs) :
    Mem 64 → Prop :=
  BwenProbMem probPtr ps ⋆
  array64 ps.pX pb.xWs ⋆
  array64 ps.pY pb.yWs ⋆
  array64 ps.pLamPos pb.lpWs ⋆
  array64 ps.pLamNeg pb.lnWs ⋆
  array64 ps.pRho pb.rhoWs ⋆
  array64 ps.pLo pb.loWs ⋆
  array64 ps.pHi pb.hiWs ⋆
  (if ps.nGroups = 0#64 then emp
   else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
        array (t := i32) ps.pGroupKind pb.gKindWs ⋆
        array64 ps.pGroupW pb.gWws)

/-- Validated semantic correspondence linking `(BwenProbStruct, ProbBufs)` to `UnifiedProb`. -/
@[expose] public def ValidatedProb (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) : Prop :=
  ps.n.toNat = P.n ∧ ps.p.toNat = P.p ∧ ps.nGroups.toNat = P.ng ∧
  ps.pX ≠ 0#64 ∧ ps.pY ≠ 0#64 ∧ ps.pLamPos ≠ 0#64 ∧ ps.pLamNeg ≠ 0#64 ∧
  ps.pRho ≠ 0#64 ∧ ps.pLo ≠ 0#64 ∧ ps.pHi ≠ 0#64 ∧
  (P.ng > 0 → ps.pGroupPtr ≠ 0#64 ∧ ps.pGroupKind ≠ 0#64 ∧ ps.pGroupW ≠ 0#64) ∧
  pb.xWs.length = P.n * P.p ∧ pb.yWs.length = P.n ∧
  pb.lpWs.length = P.p ∧ pb.lnWs.length = P.p ∧ pb.rhoWs.length = P.p ∧
  pb.loWs.length = P.p ∧ pb.hiWs.length = P.p ∧
  (P.ng > 0 → pb.gPtrWs.length = P.ng + 1 ∧ pb.gKindWs.length = P.ng ∧ pb.gWws.length = P.ng) ∧
  (∀ (i : Fin P.n) (j : Fin P.p),
    let w := pb.xWs.getD (j.val * P.n + i.val) 0#64
    f64IsFinite w = true ∧ f64ValRat w = P.X i j) ∧
  (∀ i : Fin P.n,
    let w := pb.yWs.getD i.val 0#64
    f64IsFinite w = true ∧ f64ValRat w = P.y i) ∧
  (∀ j : Fin P.p,
    let wLp := pb.lpWs.getD j.val 0#64
    let wLn := pb.lnWs.getD j.val 0#64
    let wRh := pb.rhoWs.getD j.val 0#64
    let wLo := pb.loWs.getD j.val 0#64
    let wHi := pb.hiWs.getD j.val 0#64
    f64IsFinite wLp = true ∧ f64ValRat wLp = P.lamPos j ∧
    f64IsFinite wLn = true ∧ f64ValRat wLn = P.lamNeg j ∧
    f64IsFinite wRh = true ∧ f64ValRat wRh = P.rho j ∧
    decodeLoBound wLo = some (P.lo j) ∧ decodeHiBound wHi = some (P.hi j)) ∧
  (P.ng > 0 →
    (∀ k : Fin (P.effNg + 1), (pb.gPtrWs.getD k.val 0#32).toNat = P.gPtr k) ∧
    (∀ g : Fin P.effNg,
      decodeBlockKind (pb.gKindWs.getD g.val 0#32).toNat = some (P.gKind g) ∧
      f64IsFinite (pb.gWws.getD g.val 0#64) = true ∧
      f64ValRat (pb.gWws.getD g.val 0#64) = P.gWeight g)) ∧
  (P.ng = 0 →
    P.gPtr ⟨0, Nat.zero_lt_succ _⟩ = 0 ∧
    P.gPtr ⟨P.effNg, Nat.lt_succ_self _⟩ = P.p ∧
    (∀ g : Fin P.effNg, P.gKind g = .bwen ∧ P.gWeight g = 0))

/-! ## 3. Master Unified Tier-1 + Tier-2 Optimality Witness -/

/-- **Master Certified Optimality Witness (`<= std3`):**
Produced whenever `bwen_check_cert_validated`, `bwen_check_cert`, `bwen_check_bytes`, or
`bwen_solve_and_check_bytes` certifies `(P, β, θ, tol)` with `(D_lo, P_hi, gap_hi)`.
Simultaneously witnesses:
1. Finiteness and ordering `0 ≤ gap_hi ≤ tol`, `P_hi - D_lo ≤ gap_hi`.
2. Primal box feasibility `P.BoxFeas β` and valid group-norm bounds `s_β` with
   `P.unifiedObj β s_β ≤ P_hi`.
3. Valid dual vector `θ` and block conjugate bounds `C` with
   `D_lo ≤ ⟨y, θ⟩ - ½‖θ‖₂² - ∑_g C_g`.
4. **Tier-2 + Tier-1 weak-duality optimality gap** for EVERY box-feasible `β'` and `s'`:
   `P.unifiedObj β s_β - P.unifiedObj β' s' ≤ gap_hi ≤ tol`!
5. **Dual-sphere bound** for EVERY box-feasible `β'` and `s'`:
   `½‖res(β') - θ‖₂² ≤ P.unifiedObj β' s' - D_lo`! -/
@[expose] public def UnifiedCertWitness (P : UnifiedProb)
    (betaWs : List (BitVec 64)) (tolBits DloBits PhiBits gapHiBits : BitVec 64) : Prop :=
  betaWs.length = P.p ∧
  f64IsFinite tolBits = true ∧ 0 ≤ f64ValRat tolBits ∧
  f64IsFinite DloBits = true ∧ f64IsFinite PhiBits = true ∧ f64IsFinite gapHiBits = true ∧
  0 ≤ f64ValRat gapHiBits ∧ f64ValRat gapHiBits ≤ f64ValRat tolBits ∧
  f64ValRat PhiBits - f64ValRat DloBits ≤ f64ValRat gapHiBits ∧
  (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  ∃ (sβ : Fin P.effNg → Rat) (θ : RVec P.n) (C : Fin P.effNg → Rat),
    P.BoxFeas β ∧
    P.NormBounds β sβ ∧
    P.unifiedObj β sβ ≤ f64ValRat PhiBits ∧
    f64ValRat DloBits ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C ∧
    (∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g))

/-- **Unified Tier-1 + Tier-2 Optimality Gap Corollary (`<= std3`):** -/
public theorem UnifiedCertWitness.unified_opt_gap {P : UnifiedProb} {betaWs : List (BitVec 64)}
    {tolBits DloBits PhiBits gapHiBits : BitVec 64}
    (hw : UnifiedCertWitness P betaWs tolBits DloBits PhiBits gapHiBits) :
    let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
    ∃ sβ : Fin P.effNg → Rat, P.BoxFeas β ∧ P.NormBounds β sβ ∧
      ∀ (β' : RVec P.p) (s' : Fin P.effNg → Rat), P.BoxFeas β' → P.NormBounds β' s' →
        P.unifiedObj β sβ - P.unifiedObj β' s' ≤ f64ValRat gapHiBits ∧
        f64ValRat gapHiBits ≤ f64ValRat tolBits := by
  rcases hw with ⟨_, _, _, _, _, _, _, hgt, hsub, _, sβ, θ, C, hβ, hsβ, hPhi, hDlo, hC⟩
  refine ⟨sβ, hβ, hsβ, fun β' s' hβ' hs' => ?_⟩
  have hwd := P.weak_duality hβ' hs' hC
  exact ⟨by grind, hgt⟩

/-- **Tier-1 `BwenProblem` Optimality Gap + Universal Dual Sphere Corollary (`<= std3`):** -/
public theorem UnifiedCertWitness.tier1_gap_and_sphere {P : UnifiedProb}
    {betaWs : List (BitVec 64)} {tolBits DloBits PhiBits gapHiBits : BitVec 64}
    (hw : UnifiedCertWitness P betaWs tolBits DloBits PhiBits gapHiBits)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0) :
    let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
    let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
    ∃ θ : RVec P.n,
      B.BoxFeas β ∧
      (∀ β' : RVec P.p, B.BoxFeas β' →
        B.obj β - B.obj β' ≤ f64ValRat gapHiBits ∧
        f64ValRat gapHiBits ≤ f64ValRat tolBits) ∧
      (∀ βstar : RVec P.p, B.BoxFeas βstar → (∀ γ, B.BoxFeas γ → B.obj βstar ≤ B.obj γ) →
        normSq (vecSub (B.res βstar) θ) ≤ 2 * f64ValRat gapHiBits) := by
  rcases hw with ⟨_, _, _, _, _, _, _, hgt, hsub, _, sβ, θ, C, hβ, _, hPhi, hDlo, hC⟩
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hobj0 : P.unifiedObj β (fun _ => 0) = P.unifiedObj β sβ := by
    have h1 := P.toBwenProblem_obj_eq loVal hiVal hlo hhi hcurv hbwen β (fun _ => 0)
    have h2 := P.toBwenProblem_obj_eq loVal hiVal hlo hhi hcurv hbwen β sβ
    rw [← h1, h2]
  have hPhi0 : P.unifiedObj β (fun _ => 0) ≤ f64ValRat PhiBits := hobj0 ▸ hPhi
  have ⟨hgap, hsph⟩ :=
    P.tier1_certified_gap_and_sphere loVal hiVal hlo hhi hcurv hbwen hβ hPhi0 hDlo hsub hC
  refine ⟨θ, (P.toBwenProblem_boxFeas_iff loVal hiVal hlo hhi hcurv β).mpr hβ,
    fun β' hβ' => ⟨hgap β' hβ', hgt⟩, hsph⟩

/-! ## 4. Shared `finSum` / `List.range` / `u32` Word-View Helpers -/

/-- Exact identity connecting `finSum` over `Fin n` to `List.foldl` over `List.range n`. -/
public theorem finSum_eq_foldl_range {n : Nat} (f : Fin n → Rat) (g : Nat → Rat)
    (h : ∀ i : Fin n, f i = g i.val) :
    finSum f = (List.range n).foldl (fun acc k => acc + g k) 0 := by
  unfold finSum
  have aux : ∀ (k : Nat) (hk : k ≤ n),
      ((List.finRange n).take k).foldl (fun acc i => acc + f i) 0 =
        (List.range k).foldl (fun acc j => acc + g j) 0 := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have hklt : k < (List.finRange n).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hklt, List.foldl_append, List.range_succ,
        List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil, List.getElem_finRange]
      have hcast : Fin.cast (List.length_finRange) ⟨k, hklt⟩ = ⟨k, by omega⟩ := rfl
      rw [hcast, h ⟨k, by omega⟩]
  have htake : (List.finRange n).take n = List.finRange n := by
    rw [List.take_of_length_le (by simp)]
  rw [← htake]; exact aux n (Nat.le_refl n)

/-- Split `rangeSum` incrementally across `[g0, j)` and `[j, j + 1)`. -/
public theorem rangeSum_step {p g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < p) (f : Fin p → Rat) :
    rangeSum g0 (j + 1) f = rangeSum g0 j f + f ⟨j, hj⟩ := by
  unfold rangeSum
  have heq : finSum (fun k : Fin p => if g0 ≤ k.val ∧ k.val < j + 1 then f k else 0) =
      finSum (fun k : Fin p => (if g0 ≤ k.val ∧ k.val < j then f k else 0) +
        (if k = ⟨j, hj⟩ then f ⟨j, hj⟩ else 0)) := by
    refine finSum_congr fun k => ?_
    by_cases hkj : k = ⟨j, hj⟩
    · subst hkj; simp [hg0]; grind
    · have hne : k.val ≠ j := fun hv => hkj (Fin.ext hv)
      by_cases hr : g0 ≤ k.val ∧ k.val < j
      · have hr1 : g0 ≤ k.val ∧ k.val < j + 1 := ⟨hr.1, by omega⟩
        simp [hr, hr1, hkj]; grind
      · have hr1 : ¬(g0 ≤ k.val ∧ k.val < j + 1) := by omega
        simp [hr, hr1, hkj]; grind
  rw [heq, finSum_add, finSum_ite_eq]

public theorem rangeSum_empty {p g0 : Nat} (f : Fin p → Rat) : rangeSum g0 g0 f = 0 := by
  unfold rangeSum
  rw [finSum_congr (g := fun _ => (0 : Rat)) (fun k => by
    have : ¬(g0 ≤ k.val ∧ k.val < g0) := by omega
    simp [this]), finSum_zero]

/-- Exact link between unpacked `u32` words (`unpackU64ToU32`) and `Wire.getU32Word`. -/
public theorem unpackU64ToU32_getD_eq_getU32Word (pws : List (BitVec 64)) (off len idx : Nat)
    (hidx : idx < 2 * len) (hlen : off + len ≤ pws.length) :
    ((unpackU64ToU32 ((pws.drop off).take len)).getD idx 0#32).toNat =
      getU32Word pws off idx := by
  have htkLen : ((pws.drop off).take len).length = len := by simp; omega
  have hunpLen : (unpackU64ToU32 ((pws.drop off).take len)).length = 2 * len := by
    rw [unpackU64ToU32_length, htkLen]
  rw [getD_eq_getElem _ _ _ (by omega)]
  let k := idx / 2
  have hq : k < len := by omega
  have hword : ((pws.drop off).take len)[k]'(by rw [htkLen]; exact hq) =
      pws.getD (off + k) 0#64 := by
    rw [List.getElem_take, List.getElem_drop, getElem_eq_getD pws 0#64 (by omega) rfl]
  unfold getU32Word
  rcases Nat.mod_two_eq_zero_or_one idx with hmod | hmod
  · have hidxEq : idx = 2 * k := by omega
    have h2k : (2 * k) / 2 = k := by omega
    have hmod2 : (2 * k) % 2 = 0 := by omega
    have hge : (unpackU64ToU32 ((pws.drop off).take len))[idx]'(by omega) =
        (unpackU64ToU32 ((pws.drop off).take len))[2 * k]'(by omega) := by
      congr 1
    rw [hge, unpackU64ToU32_getElem_even _ k (by rw [htkLen]; omega), u64ToU32Lo,
      BitVec.toNat_setWidth, hword]
    simp only [hmod, beq_self_eq_true, ↓reduceIte]; rfl
  · have hidxEq : idx = 2 * k + 1 := by omega
    have hge : (unpackU64ToU32 ((pws.drop off).take len))[idx]'(by omega) =
        (unpackU64ToU32 ((pws.drop off).take len))[2 * k + 1]'(by omega) := by
      congr 1
    rw [hge, unpackU64ToU32_getElem_odd _ k (by rw [htkLen]; omega), u64ToU32Hi,
      BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hword]
    have hlt : (pws.getD (off + k) 0#64).toNat / 2 ^ 32 < 2 ^ 32 := by
      have := (pws.getD (off + k) 0#64).isLt; omega
    simp only [hmod, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      Nat.mod_eq_of_lt hlt]; rfl

/-- `AllFns` builder from universal `∀ f ∈ fs, P f`. -/
public theorem allFns_of_mem {P : Fn → Prop} :
    ∀ {fs : List Fn}, (∀ f ∈ fs, P f) → AllFns P fs
  | [], _ => trivial
  | _ :: _, h => ⟨h _ (by simp), allFns_of_mem (fun _ hf => h _ (by simp [hf]))⟩

end

/-! ## 5. `#assert_std3` Kernel Axiom Audits for Tier-0 Convergence & FMA Bridge -/

#assert_std3 BwenProblem.gap_safe_lower_sat_cert
#assert_std3 contractive_floor_step
#assert_std3 certifiedPreGuardedStep_contraction
#assert_std3 certifiedPreGuarded_contractive_floor
#assert_std3 reciprocal_trapping_step
#assert_std3 reciprocal_trapping_last_iterate_le
#assert_std3 BwenProblem.actualStepSq_le_of_step_slack
#assert_std3 BwenProblem.coord_obj_lipschitz_excess
#assert_std3 BwenProblem.obj_sub_le_of_coord_err
#assert_std3 BwenProblem.correlationLipschitz_of_entry_bound
#assert_std3 BwenProblem.perturbed_ccd_cycle_reciprocal
#assert_std3 rat_le_ratCeilNat
#assert_std3 bwenCodeIterBound_hit
#assert_std3 bwenCodeIterBoundRho0_fuel
#assert_std3 f64IsFinite_operands_of_ffma
#assert_std3 ffma_nearestOrOverflow
#assert_std3 f64IsFinite_of_nearestOrOverflow_lt
#assert_std3 ffma_nonneg_of_nonneg
#assert_std3 fadd_nonneg_of_nonneg
#assert_std3 ivNextUp_finite_of_bound
#assert_std3 ivNextDn_finite_of_bound
#assert_std3 rat_le_of_ratSq_le_of_nonneg

end LeanQbe.T.Examples.NumOpt.Proofs
