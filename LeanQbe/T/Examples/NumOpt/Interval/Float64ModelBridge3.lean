/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Interval.Float64ModelBridge2
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.Float64ModelBridge3`: Free `X`-Finiteness, `iv_dot_norm`, & `X_f32 + delta_j`

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`) theorems building on `Float64ModelBridge2`:
1. **Free `X`-Finiteness (`f64_sq_sum_finite_implies_all_finite`)**: if an IEEE-754 RN-even sum
   (via `f64Add`/`f64Mul` or `f64Fma`) of squares starting from `0#64` produces a finite `f64`,
   then every input `x_i` is finite.
2. **Theorem 1 (`iv_dot_norm_enclosure`)**: zero-`abs_s` Cauchy–Schwarz dot-product enclosure for
   both RN-even mul+add trees of depth `≤ n - 1` and hardware FMA chains/trees of depth `≤ n`, plus
   concrete `BitVec 64` corollaries matching `iv_dot_norm_f64`.
3. **Theorem 2A (`iv_dot_f32_enclosure`)**: pure `Rat` mixed-precision `X_f32 + delta_j` enclosure.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

open LeanQbe.T Float.Model

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem r_ne_of_gt {a b : Rat} (h : b < a) : a ≠ b :=
  fun heq => Rat.not_le.mpr h (heq ▸ Rat.le_refl)

private theorem r_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (Rat.le_trans h h1)

private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

private theorem r_add_nn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := r_add_le ha hb; rwa [Rat.zero_add] at h

private theorem r_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]

private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)

private theorem r_sub_nonneg {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := r_sub_le h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1

private theorem r_sub_pos {a b : Rat} (h : b < a) : 0 < a - b :=
  Rat.not_le.mp fun hle => Rat.not_le.mpr h (by
    have h1 := Rat.add_le_add_right (c := b).mpr hle
    rwa [Rat.zero_add, r_sub_add_cancel] at h1)

private theorem r_lt_of_sub_pos {a b : Rat} (h : 0 < a - b) : b < a :=
  Rat.not_le.mp fun hle => Rat.not_le.mpr h (by
    have h1 := r_sub_le hle (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1)

private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]

private theorem r_mul_one_div (a b : Rat) : a * (1 / b) = a / b := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul]

private theorem r_div_mul_assoc (a b c : Rat) : a / b * c = (a * c) / b := by
  rw [Rat.div_def, Rat.div_def]; ac_rfl

private theorem r_div_add_one {a b : Rat} (hb : b ≠ 0) : a / b + 1 = (a + b) / b := by
  rw [Rat.div_def, Rat.div_def, Rat.add_mul, Rat.mul_inv_cancel b hb]

private theorem r_bracket_of_abs {s x e v_lo v_hi : Rat}
    (habs : (s - x).abs ≤ e) (hlo : v_lo ≤ s - e) (hhi : s + e ≤ v_hi) :
    v_lo ≤ x ∧ x ≤ v_hi := by
  have ⟨h1, h2⟩ := rat_abs_le_iff.mp habs
  constructor
  · have h3 : s - e ≤ x := by
      have := r_sub_le (Rat.le_refl (a := s)) h2
      rw [Rat.sub_eq_add_neg s (s - x), r_neg_sub, Rat.sub_eq_add_neg x s,
        Rat.add_comm s (x + -s), Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at this
      exact this
    exact Rat.le_trans hlo h3
  · have h3 : x ≤ s + e := by
      have := Rat.add_le_add_left (c := s).mpr (Rat.neg_le_neg h1)
      rw [Rat.neg_neg, r_neg_sub, Rat.sub_eq_add_neg, Rat.add_comm s (x + -s),
        Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at this
      exact this
    exact Rat.le_trans h3 hhi

public section

/-! ## 1. Free `X`-Finiteness from Finite IEEE-754 Sum of Squares -/

/-- `b` is either a finite `binary64` with `0 ≤ f64ValRat b`, or `+Inf`, or `NaN`
(never negative finite and never `-Inf`). -/
@[expose] public def f64IsNonnegOrPosInfOrNaN (b : BitVec 64) : Prop :=
  (f64IsFinite b = true ∧ 0 ≤ f64ValRat b) ∨
  unpackFloat .d b = .infinity .positive ∨
  unpackFloat .d b = .notANumber

/-- Any finite RN-even rounding of a nonnegative rational is nonnegative. -/
public theorem isNearestF64_nonneg {y : Rat} {z : BitVec 64}
    (hy : 0 ≤ y) (hn : IsNearestF64 y z) : 0 ≤ f64ValRat z := by
  have hle := hn.2 0#64 f64IsFinite_zero
  rw [f64ValRat_zero, show (0 : Rat) - y = -y by rw [Rat.sub_eq_add_neg, Rat.zero_add],
    rat_abs_neg, rat_abs_eq y, ite_eq_left hy] at hle
  rw [rat_abs_eq] at hle
  split at hle
  · rename_i hnn
    have h1 := Rat.add_le_add_right (c := y).mpr hnn
    rw [Rat.zero_add, r_sub_add_cancel] at h1
    exact Rat.le_trans hy h1
  · rename_i hneg
    rw [r_neg_sub] at hle
    have h1 := Rat.add_le_add_right (c := f64ValRat z).mpr hle
    rw [r_sub_add_cancel] at h1
    have h2 := Rat.add_le_add_left (c := -y).mpr h1
    rwa [Rat.neg_add_cancel, ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add] at h2

private theorem f64ValRat_nonneg_of_sign_false {b : BitVec 64} (hs : f64Sign b = false) :
    0 ≤ f64ValRat b := by
  unfold f64ValRat; simp [hs, f64MagRat_nonneg]

private theorem unpackSign_packComponents_b64 (s : UnpackedFloat.Sign)
    (e : BitVec 11) (m : BitVec 52) :
    UnpackedFloat.unpackSign (spec := .binary64)
      (UnpackedFloat.packComponents .binary64 s e m) = s.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
  dsimp only [UnpackedFloat.unpackSign, UnpackedFloat.packComponents]
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_append]; simp

private theorem f64Sign_packComponents (s : UnpackedFloat.Sign) (e : BitVec 11) (m : BitVec 52) :
    f64Sign (UnpackedFloat.packComponents .binary64 s e m) = (s == .negative) := by
  have hs := unpackSign_eq_f64Sign (UnpackedFloat.packComponents .binary64 s e m)
  rw [unpackSign_packComponents_b64] at hs
  cases s <;> cases hb : f64Sign (UnpackedFloat.packComponents .binary64 _ e m) <;>
    simp [UnpackedFloat.Sign.toBitVec, UnpackedFloat.Sign.ofBitVec, hb] at hs ⊢

private theorem f64Exp_packComponents (s : UnpackedFloat.Sign) (e : BitVec 11) (m : BitVec 52) :
    f64Exp (UnpackedFloat.packComponents .binary64 s e m) = e.toNat := by
  rw [← unpackExponent_toNat_eq_f64Exp, UnpackedFloat.unpackExponent_packComponents]

private theorem unpack_pack_posInf :
    unpackFloat .d (packFloat .d (.infinity .positive)) = .infinity .positive := rfl

private theorem unpack_pack_nan :
    unpackFloat .d (packFloat .d .notANumber) = .notANumber := rfl

private theorem f64IsFinite_pack_posInf :
    f64IsFinite (packFloat .d (.infinity .positive)) = false := by
  rw [Bool.eq_false_iff]; intro h
  have hf : (unpackFloat .d (packFloat .d (.infinity .positive))).isFinite = true := by
    rwa [← f64IsFinite_iff_isFinite]
  rw [unpack_pack_posInf] at hf; cases hf

private theorem f64IsFinite_pack_nan :
    f64IsFinite (packFloat .d .notANumber) = false := by
  rw [Bool.eq_false_iff]; intro h
  have hf : (unpackFloat .d (packFloat .d .notANumber)).isFinite = true := by
    rwa [← f64IsFinite_iff_isFinite]
  rw [unpack_pack_nan] at hf; cases hf

private theorem pack_finite_pos_nonneg_or_posInf (m : Nat) (e : Int) (hm : 0 < m) :
    f64IsNonnegOrPosInfOrNaN (packFloat .d (.finite .positive m e hm)) := by
  change f64IsNonnegOrPosInfOrNaN (UnpackedFloat.pack .binary64 (.finite .positive m e hm))
  unfold UnpackedFloat.pack; dsimp only
  split
  · exact Or.inr (Or.inl unpack_pack_posInf)
  · rename_i hno
    split
    · left
      have hexp : f64Exp (UnpackedFloat.packComponents .binary64 .positive
          (BitVec.ofNat Format.binary64.exponentBits
            ((e + ↑Format.binary64.exponentBias +
              ↑Format.binary64.mantissaBitsWithoutImplicit).toNat))
          (BitVec.ofNat Format.binary64.mantissaBitsWithoutImplicit m)) < 2047 := by
        rw [f64Exp_packComponents, BitVec.toNat_ofNat]
        change ((e + 1023 + 52).toNat) % 2048 < 2047
        change ¬(2048 ≤ (e + 1023 + 52).toNat + 1) at hno
        have hlt2047 : (e + 1023 + 52).toNat < 2047 :=
          Nat.lt_of_succ_lt_succ (Nat.lt_of_not_ge hno)
        rw [Nat.mod_eq_of_lt (Nat.lt_trans hlt2047 (by decide))]
        exact hlt2047
      refine ⟨(f64IsFinite_iff_exp_lt _).mpr hexp, f64ValRat_nonneg_of_sign_false ?_⟩
      rw [f64Sign_packComponents]; rfl
    · left
      have hexp : f64Exp (UnpackedFloat.packComponents .binary64 .positive 0
          (BitVec.ofNat Format.binary64.mantissaBitsWithoutImplicit m)) < 2047 := by
        rw [f64Exp_packComponents]; decide
      refine ⟨(f64IsFinite_iff_exp_lt _).mpr hexp, f64ValRat_nonneg_of_sign_false ?_⟩
      rw [f64Sign_packComponents]; rfl

private theorem pack_roundWithAccuracy_pos_nonneg_or_posInf
    (m : Nat) (e : Int) (acc : UnpackedFloat.Accuracy) :
    f64IsNonnegOrPosInfOrNaN
      (packFloat .d (UnpackedFloat.roundWithAccuracy .binary64 .positive m e acc)) := by
  unfold UnpackedFloat.roundWithAccuracy; dsimp only
  split
  · left; exact ⟨(pack_zero_props .positive).1, by rw [(pack_zero_props .positive).2.1]; decide⟩
  · exact pack_finite_pos_nonneg_or_posInf _ _ _

private theorem pack_normalize_nonneg_or_posInf (m : Int) (e : Int) (hm : 0 ≤ m) :
    f64IsNonnegOrPosInfOrNaN (packFloat .d (UnpackedFloat.normalize .binary64 m e .positive)) := by
  unfold UnpackedFloat.normalize
  by_cases h0 : m = 0
  · subst h0; rw [show compare (0 : Int) 0 = .eq from rfl]
    left; exact ⟨(pack_zero_props .positive).1, by rw [(pack_zero_props .positive).2.1]; decide⟩
  · rw [show compare m 0 = .gt by
      simp [Ord.compare, compareOfLessAndEq, Int.not_lt.mpr hm, h0]]
    unfold UnpackedFloat.round; dsimp only
    exact pack_roundWithAccuracy_pos_nonneg_or_posInf _ _ _

private theorem unpack_nonneg_cases {b : BitVec 64} (hb : f64IsNonnegOrPosInfOrNaN b) :
    (∃ s, unpackFloat .d b = .zero s) ∨
    (∃ m e hm, unpackFloat .d b = .finite .positive m e hm) ∨
    unpackFloat .d b = .infinity .positive ∨
    unpackFloat .d b = .notANumber := by
  rcases hb with ⟨hfin, hnn⟩ | hinf | hnan
  · have hfb : (unpackFloat .d b).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
    have hvb := unpacked_finite_val_eq b (unpackFloat .d b) rfl hfb
    cases hu : unpackFloat .d b with
    | notANumber | infinity _ => rw [hu] at hfb; cases hfb
    | zero s => exact Or.inl ⟨s, rfl⟩
    | finite s m e hm =>
      cases s with
      | positive => exact Or.inr (Or.inl ⟨m, e, hm, rfl⟩)
      | negative =>
        rw [hu] at hvb; simp only [unpackedToRat?, Option.some.injEq] at hvb
        have hpos := rat_mul_pos (Rat.natCast_pos.mpr hm) (pow2Z_pos e)
        rw [← hvb] at hnn; unfold signRat at hnn
        rw [Rat.mul_assoc, Rat.neg_mul, Rat.one_mul] at hnn
        have hle := Rat.neg_le_neg hnn; rw [Rat.neg_neg, Rat.neg_zero] at hle
        exact False.elim (Rat.not_le.mpr hpos hle)
  · exact Or.inr (Or.inr (Or.inl hinf))
  · exact Or.inr (Or.inr (Or.inr hnan))

private theorem sign_mul_self (s : UnpackedFloat.Sign) : s * s = .positive := by
  cases s <;> rfl

/-- `0#64` satisfies `f64IsNonnegOrPosInfOrNaN`. -/
public theorem f64IsNonnegOrPosInfOrNaN_zero : f64IsNonnegOrPosInfOrNaN 0#64 :=
  Or.inl ⟨f64IsFinite_zero, by rw [f64ValRat_zero]; decide⟩

/-- For any `x : BitVec 64`, `f64Mul x x` is finite `≥ 0`, `+Inf`, or `NaN` (never `-Inf` or `< 0`),
and if `f64Mul x x` is finite then `x` is finite. -/
public theorem f64Mul_self_nonneg_or_posInf_or_nan (x : BitVec 64) :
    f64IsNonnegOrPosInfOrNaN (f64Mul x x) ∧
    (f64IsFinite (f64Mul x x) = true → f64IsFinite x = true ∧ 0 ≤ f64ValRat (f64Mul x x)) := by
  have hcl : f64IsNonnegOrPosInfOrNaN (f64Mul x x) := by
    unfold f64Mul
    cases hu : unpackFloat .d x with
    | notANumber =>
      rw [show UnpackedFloat.mul .binary64 .notANumber .notANumber = .notANumber from rfl]
      exact Or.inr (Or.inr unpack_pack_nan)
    | infinity s =>
      rw [show UnpackedFloat.mul .binary64 (.infinity s) (.infinity s) = .infinity (s * s) from rfl,
        sign_mul_self]
      exact Or.inr (Or.inl unpack_pack_posInf)
    | zero s =>
      rw [show UnpackedFloat.mul .binary64 (.zero s) (.zero s) = .zero (s * s) from rfl]
      exact Or.inl ⟨(pack_zero_props _).1, by rw [(pack_zero_props _).2.1]; decide⟩
    | finite s m e hm =>
      rw [show UnpackedFloat.mul .binary64 (.finite s m e hm) (.finite s m e hm) =
        UnpackedFloat.roundWithAccuracy .binary64 (s * s) (m * m) (e + e) .exact from rfl,
        sign_mul_self]
      exact pack_roundWithAccuracy_pos_nonneg_or_posInf _ _ _
  refine ⟨hcl, fun hfin => ?_⟩
  have hnn : 0 ≤ f64ValRat (f64Mul x x) := by
    rcases hcl with ⟨_, h⟩ | hinf | hnan
    · exact h
    · have hf : (unpackFloat .d (f64Mul x x)).isFinite = true := by
        rwa [← f64IsFinite_iff_isFinite]
      rw [hinf] at hf; cases hf
    · have hf : (unpackFloat .d (f64Mul x x)).isFinite = true := by
        rwa [← f64IsFinite_iff_isFinite]
      rw [hnan] at hf; cases hf
  refine ⟨?_, hnn⟩
  rw [f64IsFinite_iff_isFinite]
  unfold f64Mul at hfin
  cases hu : unpackFloat .d x with
  | notANumber =>
    rw [hu, show UnpackedFloat.mul .binary64 .notANumber .notANumber = .notANumber from rfl,
      f64IsFinite_pack_nan] at hfin; cases hfin
  | infinity s =>
    rw [hu, show UnpackedFloat.mul .binary64 (.infinity s) (.infinity s) =
      .infinity (s * s) from rfl, sign_mul_self, f64IsFinite_pack_posInf] at hfin; cases hfin
  | zero _ => rfl
  | finite _ _ _ _ => rfl

/-- Closure of `f64IsNonnegOrPosInfOrNaN` under IEEE-754 addition `f64Add`. -/
public theorem f64Add_nonneg_closed {a b : BitVec 64}
    (ha : f64IsNonnegOrPosInfOrNaN a) (hb : f64IsNonnegOrPosInfOrNaN b) :
    f64IsNonnegOrPosInfOrNaN (f64Add a b) := by
  unfold f64Add
  rcases unpack_nonneg_cases ha with ⟨sa, hua⟩ | ⟨ma, ea, hma, hua⟩ | hua | hua <;>
    rcases unpack_nonneg_cases hb with ⟨sb, hub⟩ | ⟨mb, eb, hmb, hub⟩ | hub | hub <;>
    rw [hua, hub]
  · rw [show UnpackedFloat.add .binary64 (.zero sa) (.zero sb) =
      .zero (if sa = sb then sa else .positive) by cases sa <;> cases sb <;> rfl]
    exact Or.inl ⟨(pack_zero_props _).1, by rw [(pack_zero_props _).2.1]; decide⟩
  · rw [show UnpackedFloat.add .binary64 (.zero sa) (.finite .positive mb eb hmb) =
      .finite .positive mb eb hmb from rfl]
    exact pack_finite_pos_nonneg_or_posInf mb eb hmb
  · rw [show UnpackedFloat.add .binary64 (.zero sa) (.infinity .positive) =
      .infinity .positive from rfl]
    exact Or.inr (Or.inl unpack_pack_posInf)
  · rw [show UnpackedFloat.add .binary64 (.zero sa) .notANumber = .notANumber from rfl]
    exact Or.inr (Or.inr unpack_pack_nan)
  · rw [show UnpackedFloat.add .binary64 (.finite .positive ma ea hma) (.zero sb) =
      .finite .positive ma ea hma from rfl]
    exact pack_finite_pos_nonneg_or_posInf ma ea hma
  · dsimp only [UnpackedFloat.add, UnpackedFloat.decreaseExponent]
    apply pack_normalize_nonneg_or_posInf
    exact Int.add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  · rw [show UnpackedFloat.add .binary64 (.finite .positive ma ea hma) (.infinity .positive) =
      .infinity .positive from rfl]
    exact Or.inr (Or.inl unpack_pack_posInf)
  · rw [show UnpackedFloat.add .binary64 (.finite .positive ma ea hma) .notANumber =
      .notANumber from rfl]
    exact Or.inr (Or.inr unpack_pack_nan)
  · rw [show UnpackedFloat.add .binary64 (.infinity .positive) (.zero sb) =
      .infinity .positive from rfl]
    exact Or.inr (Or.inl unpack_pack_posInf)
  · rw [show UnpackedFloat.add .binary64 (.infinity .positive) (.finite .positive mb eb hmb) =
      .infinity .positive from rfl]
    exact Or.inr (Or.inl unpack_pack_posInf)
  · rw [show UnpackedFloat.add .binary64 (.infinity .positive) (.infinity .positive) =
      .infinity .positive from rfl]
    exact Or.inr (Or.inl unpack_pack_posInf)
  · rw [show UnpackedFloat.add .binary64 (.infinity .positive) .notANumber = .notANumber from rfl]
    exact Or.inr (Or.inr unpack_pack_nan)
  · rw [show UnpackedFloat.add .binary64 .notANumber (.zero sb) = .notANumber from rfl]
    exact Or.inr (Or.inr unpack_pack_nan)
  · rw [show UnpackedFloat.add .binary64 .notANumber (.finite .positive mb eb hmb) =
      .notANumber from rfl]
    exact Or.inr (Or.inr unpack_pack_nan)
  · rw [show UnpackedFloat.add .binary64 .notANumber (.infinity .positive) = .notANumber from rfl]
    exact Or.inr (Or.inr unpack_pack_nan)
  · rw [show UnpackedFloat.add .binary64 .notANumber .notANumber = .notANumber from rfl]
    exact Or.inr (Or.inr unpack_pack_nan)

/-- If `a, b` are nonneg-finite / `+Inf` / `NaN`, then `f64Add a b` is finite iff it is finite `≥ 0`
and both `a, b` are finite `≥ 0` (so finiteness of the sum proves finiteness of both operands). -/
public theorem f64Add_nonneg_finite_iff {a b : BitVec 64}
    (ha : f64IsNonnegOrPosInfOrNaN a) (hb : f64IsNonnegOrPosInfOrNaN b) :
    f64IsFinite (f64Add a b) = true ↔
      (f64IsFinite a = true ∧ 0 ≤ f64ValRat a ∧
       f64IsFinite b = true ∧ 0 ≤ f64ValRat b ∧
       f64IsFinite (f64Add a b) = true ∧ 0 ≤ f64ValRat (f64Add a b)) := by
  constructor
  · intro hfin
    have hcl := f64Add_nonneg_closed ha hb
    have hnn_ab : 0 ≤ f64ValRat (f64Add a b) := by
      rcases hcl with ⟨_, h⟩ | hinf | hnan
      · exact h
      · have hf : (unpackFloat .d (f64Add a b)).isFinite = true := by
          rwa [← f64IsFinite_iff_isFinite]
        rw [hinf] at hf; cases hf
      · have hf : (unpackFloat .d (f64Add a b)).isFinite = true := by
          rwa [← f64IsFinite_iff_isFinite]
        rw [hnan] at hf; cases hf
    have ha_fin : f64IsFinite a = true ∧ 0 ≤ f64ValRat a := by
      rcases ha with h | hinf | hnan
      · exact h
      · exfalso; unfold f64Add at hfin
        rcases unpack_nonneg_cases hb with ⟨sb, hub⟩ | ⟨mb, eb, hmb, hub⟩ | hub | hub
        · rw [hinf, hub, show UnpackedFloat.add .binary64 (.infinity .positive) (.zero sb) =
            .infinity .positive from rfl, f64IsFinite_pack_posInf] at hfin; cases hfin
        · rw [hinf, hub, show UnpackedFloat.add .binary64 (.infinity .positive)
            (.finite .positive mb eb hmb) = .infinity .positive from rfl,
            f64IsFinite_pack_posInf] at hfin; cases hfin
        · rw [hinf, hub, show UnpackedFloat.add .binary64 (.infinity .positive)
            (.infinity .positive) = .infinity .positive from rfl,
            f64IsFinite_pack_posInf] at hfin; cases hfin
        · rw [hinf, hub, show UnpackedFloat.add .binary64 (.infinity .positive) .notANumber =
            .notANumber from rfl, f64IsFinite_pack_nan] at hfin; cases hfin
      · exfalso; unfold f64Add at hfin
        rw [hnan, show UnpackedFloat.add .binary64 .notANumber (unpackFloat .d b) =
          .notANumber from rfl, f64IsFinite_pack_nan] at hfin; cases hfin
    have hb_fin : f64IsFinite b = true ∧ 0 ≤ f64ValRat b := by
      rcases hb with h | hinf | hnan
      · exact h
      · exfalso; unfold f64Add at hfin
        rcases unpack_nonneg_cases ha with ⟨sa, hua⟩ | ⟨ma, ea, hma, hua⟩ | hua | hua
        · rw [hua, hinf, show UnpackedFloat.add .binary64 (.zero sa) (.infinity .positive) =
            .infinity .positive from rfl, f64IsFinite_pack_posInf] at hfin; cases hfin
        · rw [hua, hinf, show UnpackedFloat.add .binary64 (.finite .positive ma ea hma)
            (.infinity .positive) = .infinity .positive from rfl,
            f64IsFinite_pack_posInf] at hfin; cases hfin
        · rw [hua, hinf, show UnpackedFloat.add .binary64 (.infinity .positive)
            (.infinity .positive) = .infinity .positive from rfl,
            f64IsFinite_pack_posInf] at hfin; cases hfin
        · rw [hua, hinf, show UnpackedFloat.add .binary64 .notANumber (.infinity .positive) =
            .notANumber from rfl, f64IsFinite_pack_nan] at hfin; cases hfin
      · exfalso; unfold f64Add at hfin; rw [hnan] at hfin
        cases hua : unpackFloat .d a with
        | notANumber =>
          rw [hua, show UnpackedFloat.add .binary64 .notANumber .notANumber = .notANumber from rfl,
            f64IsFinite_pack_nan] at hfin; cases hfin
        | infinity sa =>
          rw [hua, show UnpackedFloat.add .binary64 (.infinity sa) .notANumber =
            .notANumber from rfl, f64IsFinite_pack_nan] at hfin; cases hfin
        | zero sa =>
          rw [hua, show UnpackedFloat.add .binary64 (.zero sa) .notANumber = .notANumber from rfl,
            f64IsFinite_pack_nan] at hfin; cases hfin
        | finite sa ma ea hma =>
          rw [hua, show UnpackedFloat.add .binary64 (.finite sa ma ea hma) .notANumber =
            .notANumber from rfl, f64IsFinite_pack_nan] at hfin; cases hfin
    exact ⟨ha_fin.1, ha_fin.2, hb_fin.1, hb_fin.2, hfin, hnn_ab⟩
  · intro ⟨_, _, _, _, hfin, _⟩; exact hfin

/-- Closure of `f64IsNonnegOrPosInfOrNaN` under IEEE-754 self-square FMA `f64Fma x x acc`. -/
public theorem f64Fma_self_nonneg_closed (x : BitVec 64) {acc : BitVec 64}
    (hacc : f64IsNonnegOrPosInfOrNaN acc) :
    f64IsNonnegOrPosInfOrNaN (f64Fma x x acc) := by
  unfold f64Fma
  rcases unpack_nonneg_cases hacc with ⟨sc, huc⟩ | ⟨mc, ec, hmc, huc⟩ | huc | huc
  · rw [huc]
    cases unpackFloat .d x with
    | notANumber =>
      rw [show UnpackedFloat.fma .binary64 .notANumber .notANumber (.zero sc) =
        .notANumber from rfl]
      exact Or.inr (Or.inr unpack_pack_nan)
    | infinity sx =>
      rw [show UnpackedFloat.fma .binary64 (.infinity sx) (.infinity sx) (.zero sc) =
        .infinity (sx * sx) from rfl, sign_mul_self]
      exact Or.inr (Or.inl unpack_pack_posInf)
    | zero sx =>
      rw [show UnpackedFloat.fma .binary64 (.zero sx) (.zero sx) (.zero sc) =
        .zero (if sx * sx == sc then sc else .positive) by cases sx <;> cases sc <;> rfl]
      exact Or.inl ⟨(pack_zero_props _).1, by rw [(pack_zero_props _).2.1]; decide⟩
    | finite sx mx ex hmx =>
      rw [show UnpackedFloat.fma .binary64 (.finite sx mx ex hmx) (.finite sx mx ex hmx)
        (.zero sc) = UnpackedFloat.roundWithAccuracy .binary64 (sx * sx) (mx * mx) (ex + ex)
        .exact from rfl, sign_mul_self]
      exact pack_roundWithAccuracy_pos_nonneg_or_posInf _ _ _
  · rw [huc]
    cases unpackFloat .d x with
    | notANumber =>
      rw [show UnpackedFloat.fma .binary64 .notANumber .notANumber (.finite .positive mc ec hmc) =
        .notANumber from rfl]
      exact Or.inr (Or.inr unpack_pack_nan)
    | infinity sx =>
      rw [show UnpackedFloat.fma .binary64 (.infinity sx) (.infinity sx)
        (.finite .positive mc ec hmc) = .infinity (sx * sx) from rfl, sign_mul_self]
      exact Or.inr (Or.inl unpack_pack_posInf)
    | zero sx =>
      rw [show UnpackedFloat.fma .binary64 (.zero sx) (.zero sx) (.finite .positive mc ec hmc) =
        .finite .positive mc ec hmc from rfl]
      exact pack_finite_pos_nonneg_or_posInf mc ec hmc
    | finite sx mx ex hmx =>
      dsimp only [UnpackedFloat.fma, UnpackedFloat.decreaseExponent]; rw [sign_mul_self]
      apply pack_normalize_nonneg_or_posInf
      exact Int.add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  · rw [huc]
    cases unpackFloat .d x with
    | notANumber =>
      rw [show UnpackedFloat.fma .binary64 .notANumber .notANumber (.infinity .positive) =
        .notANumber from rfl]
      exact Or.inr (Or.inr unpack_pack_nan)
    | infinity sx =>
      rw [show UnpackedFloat.fma .binary64 (.infinity sx) (.infinity sx) (.infinity .positive) =
        .infinity .positive by cases sx <;> rfl]
      exact Or.inr (Or.inl unpack_pack_posInf)
    | zero sx =>
      rw [show UnpackedFloat.fma .binary64 (.zero sx) (.zero sx) (.infinity .positive) =
        .infinity .positive from rfl]
      exact Or.inr (Or.inl unpack_pack_posInf)
    | finite sx mx ex hmx =>
      rw [show UnpackedFloat.fma .binary64 (.finite sx mx ex hmx) (.finite sx mx ex hmx)
        (.infinity .positive) = .infinity .positive from rfl]
      exact Or.inr (Or.inl unpack_pack_posInf)
  · rw [huc]
    cases unpackFloat .d x with
    | notANumber =>
      rw [show UnpackedFloat.fma .binary64 .notANumber .notANumber .notANumber =
        .notANumber from rfl]
      exact Or.inr (Or.inr unpack_pack_nan)
    | infinity sx =>
      rw [show UnpackedFloat.fma .binary64 (.infinity sx) (.infinity sx) .notANumber =
        .notANumber from rfl]
      exact Or.inr (Or.inr unpack_pack_nan)
    | zero sx =>
      rw [show UnpackedFloat.fma .binary64 (.zero sx) (.zero sx) .notANumber =
        .notANumber from rfl]
      exact Or.inr (Or.inr unpack_pack_nan)
    | finite sx mx ex hmx =>
      rw [show UnpackedFloat.fma .binary64 (.finite sx mx ex hmx) (.finite sx mx ex hmx)
        .notANumber = .notANumber from rfl]
      exact Or.inr (Or.inr unpack_pack_nan)

/-- If `acc` is nonneg-finite / `+Inf` / `NaN`, then `f64Fma x x acc` is finite iff it is finite
`≥ 0` and both `x` and `acc` are finite (`acc ≥ 0`). -/
public theorem f64Fma_self_nonneg_finite_iff (x : BitVec 64) {acc : BitVec 64}
    (hacc : f64IsNonnegOrPosInfOrNaN acc) :
    f64IsFinite (f64Fma x x acc) = true ↔
      (f64IsFinite x = true ∧ f64IsFinite acc = true ∧ 0 ≤ f64ValRat acc ∧
       f64IsFinite (f64Fma x x acc) = true ∧ 0 ≤ f64ValRat (f64Fma x x acc)) := by
  constructor
  · intro hfin
    have hcl := f64Fma_self_nonneg_closed x hacc
    have hnn_res : 0 ≤ f64ValRat (f64Fma x x acc) := by
      rcases hcl with ⟨_, h⟩ | hinf | hnan
      · exact h
      · have hf : (unpackFloat .d (f64Fma x x acc)).isFinite = true := by
          rwa [← f64IsFinite_iff_isFinite]
        rw [hinf] at hf; cases hf
      · have hf : (unpackFloat .d (f64Fma x x acc)).isFinite = true := by
          rwa [← f64IsFinite_iff_isFinite]
        rw [hnan] at hf; cases hf
    have hacc_fin : f64IsFinite acc = true ∧ 0 ≤ f64ValRat acc := by
      rcases hacc with h | hinf | hnan
      · exact h
      · exfalso; unfold f64Fma at hfin; rw [hinf] at hfin
        cases hux : unpackFloat .d x with
        | notANumber =>
          rw [hux, show UnpackedFloat.fma .binary64 .notANumber .notANumber (.infinity .positive) =
            .notANumber from rfl, f64IsFinite_pack_nan] at hfin; cases hfin
        | infinity sx =>
          rw [hux, show UnpackedFloat.fma .binary64 (.infinity sx) (.infinity sx)
            (.infinity .positive) = .infinity .positive by cases sx <;> rfl,
            f64IsFinite_pack_posInf] at hfin; cases hfin
        | zero sx =>
          rw [hux, show UnpackedFloat.fma .binary64 (.zero sx) (.zero sx) (.infinity .positive) =
            .infinity .positive from rfl, f64IsFinite_pack_posInf] at hfin; cases hfin
        | finite sx mx ex hmx =>
          rw [hux, show UnpackedFloat.fma .binary64 (.finite sx mx ex hmx) (.finite sx mx ex hmx)
            (.infinity .positive) = .infinity .positive from rfl,
            f64IsFinite_pack_posInf] at hfin; cases hfin
      · exfalso; unfold f64Fma at hfin; rw [hnan] at hfin
        cases hux : unpackFloat .d x with
        | notANumber =>
          rw [hux, show UnpackedFloat.fma .binary64 .notANumber .notANumber .notANumber =
            .notANumber from rfl, f64IsFinite_pack_nan] at hfin; cases hfin
        | infinity sx =>
          rw [hux, show UnpackedFloat.fma .binary64 (.infinity sx) (.infinity sx) .notANumber =
            .notANumber from rfl, f64IsFinite_pack_nan] at hfin; cases hfin
        | zero sx =>
          rw [hux, show UnpackedFloat.fma .binary64 (.zero sx) (.zero sx) .notANumber =
            .notANumber from rfl, f64IsFinite_pack_nan] at hfin; cases hfin
        | finite sx mx ex hmx =>
          rw [hux, show UnpackedFloat.fma .binary64 (.finite sx mx ex hmx) (.finite sx mx ex hmx)
            .notANumber = .notANumber from rfl, f64IsFinite_pack_nan] at hfin; cases hfin
    have hx_fin : f64IsFinite x = true := by
      rw [f64IsFinite_iff_isFinite]
      unfold f64Fma at hfin
      cases hux : unpackFloat .d x with
      | notANumber =>
        rw [hux, show UnpackedFloat.fma .binary64 .notANumber .notANumber (unpackFloat .d acc) =
          .notANumber from rfl, f64IsFinite_pack_nan] at hfin; cases hfin
      | infinity sx =>
        rcases unpack_nonneg_cases hacc with ⟨sc, huc⟩ | ⟨mc, ec, hmc, huc⟩ | huc | huc
        · rw [hux, huc, show UnpackedFloat.fma .binary64 (.infinity sx) (.infinity sx) (.zero sc) =
            .infinity (sx * sx) from rfl, sign_mul_self, f64IsFinite_pack_posInf] at hfin
          cases hfin
        · rw [hux, huc, show UnpackedFloat.fma .binary64 (.infinity sx) (.infinity sx)
            (.finite .positive mc ec hmc) = .infinity (sx * sx) from rfl, sign_mul_self,
            f64IsFinite_pack_posInf] at hfin; cases hfin
        · rw [hux, huc, show UnpackedFloat.fma .binary64 (.infinity sx) (.infinity sx)
            (.infinity .positive) = .infinity .positive by cases sx <;> rfl,
            f64IsFinite_pack_posInf] at hfin; cases hfin
        · rw [hux, huc, show UnpackedFloat.fma .binary64 (.infinity sx) (.infinity sx) .notANumber =
            .notANumber from rfl, f64IsFinite_pack_nan] at hfin; cases hfin
      | zero _ => rfl
      | finite _ _ _ _ => rfl
    exact ⟨hx_fin, hacc_fin.1, hacc_fin.2, hfin, hnn_res⟩
  · intro ⟨_, _, _, hfin, _⟩; exact hfin

/-- List fold invariant for `f64Add acc (f64Mul x x)`: if the final sum is finite, then `init`
and every element `x ∈ l` are finite, and the final sum is `≥ 0`. -/
public theorem f64_sq_sum_list_add_finite (l : List (BitVec 64)) :
    ∀ {init : BitVec 64}, f64IsNonnegOrPosInfOrNaN init →
      f64IsFinite (l.foldl (fun acc x => f64Add acc (f64Mul x x)) init) = true →
      f64IsFinite init = true ∧ (∀ x ∈ l, f64IsFinite x = true) ∧
      0 ≤ f64ValRat (l.foldl (fun acc x => f64Add acc (f64Mul x x)) init) := by
  induction l with
  | nil =>
    intro init hinit hfin
    simp only [List.foldl_nil] at hfin ⊢
    rcases hinit with ⟨_, hnn⟩ | hinf | hnan
    · exact ⟨hfin, (fun _ h => nomatch h), hnn⟩
    · have hf : (unpackFloat .d init).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
      rw [hinf] at hf; cases hf
    · have hf : (unpackFloat .d init).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
      rw [hnan] at hf; cases hf
  | cons a t ih =>
    intro init hinit hfin
    simp only [List.foldl_cons] at hfin ⊢
    have ha_cl := (f64Mul_self_nonneg_or_posInf_or_nan a).1
    have hstep_cl := f64Add_nonneg_closed hinit ha_cl
    have ⟨hstep_fin, ht_fin, hnn⟩ := ih hstep_cl hfin
    have ⟨hinit_fin, _, hmul_fin, _, _, _⟩ :=
      (f64Add_nonneg_finite_iff hinit ha_cl).mp hstep_fin
    have ⟨ha_fin, _⟩ := (f64Mul_self_nonneg_or_posInf_or_nan a).2 hmul_fin
    refine ⟨hinit_fin, fun x hx => ?_, hnn⟩
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact ha_fin
    · exact ht_fin x hxt

/-- List fold invariant for `f64Fma x x acc`: if the final sum is finite, then `init` and every
element `x ∈ l` are finite, and the final sum is `≥ 0`. -/
public theorem f64_sq_sum_list_fma_finite (l : List (BitVec 64)) :
    ∀ {init : BitVec 64}, f64IsNonnegOrPosInfOrNaN init →
      f64IsFinite (l.foldl (fun acc x => f64Fma x x acc) init) = true →
      f64IsFinite init = true ∧ (∀ x ∈ l, f64IsFinite x = true) ∧
      0 ≤ f64ValRat (l.foldl (fun acc x => f64Fma x x acc) init) := by
  induction l with
  | nil =>
    intro init hinit hfin
    simp only [List.foldl_nil] at hfin ⊢
    rcases hinit with ⟨_, hnn⟩ | hinf | hnan
    · exact ⟨hfin, (fun _ h => nomatch h), hnn⟩
    · have hf : (unpackFloat .d init).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
      rw [hinf] at hf; cases hf
    · have hf : (unpackFloat .d init).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
      rw [hnan] at hf; cases hf
  | cons a t ih =>
    intro init hinit hfin
    simp only [List.foldl_cons] at hfin ⊢
    have hstep_cl := f64Fma_self_nonneg_closed a hinit
    have ⟨hstep_fin, ht_fin, hnn⟩ := ih hstep_cl hfin
    have ⟨ha_fin, hinit_fin, _, _, _⟩ :=
      (f64Fma_self_nonneg_finite_iff a hinit).mp hstep_fin
    refine ⟨hinit_fin, fun x hx => ?_, hnn⟩
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact ha_fin
    · exact ht_fin x hxt

/-- **Free `X`-Finiteness (`f64Add` + `f64Mul`, `<= std3`):** if the IEEE-754 sum of squares of
`x : Fin n → BitVec 64` starting from `0#64` is finite, then EVERY `x i` is finite! -/
public theorem f64_sq_sum_finite_implies_all_finite {n : Nat} (x : Fin n → BitVec 64)
    (hfin : f64IsFinite
      ((List.finRange n).foldl (fun acc i => f64Add acc (f64Mul (x i) (x i))) 0#64) = true) :
    ∀ i : Fin n, f64IsFinite (x i) = true := by
  have hmap : ((List.finRange n).map x).foldl (fun acc v => f64Add acc (f64Mul v v)) 0#64 =
      (List.finRange n).foldl (fun acc i => f64Add acc (f64Mul (x i) (x i))) 0#64 := by
    rw [List.foldl_map]
  rw [← hmap] at hfin
  have ⟨_, hall, _⟩ := f64_sq_sum_list_add_finite ((List.finRange n).map x)
    f64IsNonnegOrPosInfOrNaN_zero hfin
  intro i
  exact hall (x i) (List.mem_map_of_mem (List.mem_finRange i))

/-- **Free `X`-Finiteness (`f64Fma`, `<= std3`):** if the IEEE-754 FMA sum of squares of
`x : Fin n → BitVec 64` starting from `0#64` is finite, then EVERY `x i` is finite! -/
public theorem f64_sq_sum_fma_finite_implies_all_finite {n : Nat} (x : Fin n → BitVec 64)
    (hfin : f64IsFinite
      ((List.finRange n).foldl (fun acc i => f64Fma (x i) (x i) acc) 0#64) = true) :
    ∀ i : Fin n, f64IsFinite (x i) = true := by
  have hmap : ((List.finRange n).map x).foldl (fun acc v => f64Fma v v acc) 0#64 =
      (List.finRange n).foldl (fun acc i => f64Fma (x i) (x i) acc) 0#64 := by
    rw [List.foldl_map]
  rw [← hmap] at hfin
  have ⟨_, hall, _⟩ := f64_sq_sum_list_fma_finite ((List.finRange n).map x)
    f64IsNonnegOrPosInfOrNaN_zero hfin
  intro i
  exact hall (x i) (List.mem_map_of_mem (List.mem_finRange i))

/-- Array fold variant of `f64_sq_sum_finite_implies_all_finite` (`f64Add` + `f64Mul`). -/
public theorem f64_sq_sum_array_finite_implies_all_finite (xs : Array (BitVec 64))
    (hfin : f64IsFinite (xs.foldl (fun acc v => f64Add acc (f64Mul v v)) 0#64) = true) :
    ∀ v ∈ xs.toList, f64IsFinite v = true := by
  rw [← Array.foldl_toList] at hfin
  exact (f64_sq_sum_list_add_finite xs.toList f64IsNonnegOrPosInfOrNaN_zero hfin).2.1

/-- Array fold variant of `f64_sq_sum_fma_finite_implies_all_finite` (`f64Fma`). -/
public theorem f64_sq_sum_array_fma_finite_implies_all_finite (xs : Array (BitVec 64))
    (hfin : f64IsFinite (xs.foldl (fun acc v => f64Fma v v acc) 0#64) = true) :
    ∀ v ∈ xs.toList, f64IsFinite v = true := by
  rw [← Array.foldl_toList] at hfin
  exact (f64_sq_sum_list_fma_finite xs.toList f64IsNonnegOrPosInfOrNaN_zero hfin).2.1

/-- 4-lane tree reduction finiteness helper (matches `iv_dot_and_norm_f64`'s 4 accumulators):
if `(s0 + s1) + (s2 + s3)` is finite and each lane is nonneg-finite / `+Inf` / `NaN`, then all
four lanes are finite `≥ 0`! -/
public theorem f64_sq_sum_4lane_finite_implies_all_finite {s0 s1 s2 s3 : BitVec 64}
    (h0 : f64IsNonnegOrPosInfOrNaN s0) (h1 : f64IsNonnegOrPosInfOrNaN s1)
    (h2 : f64IsNonnegOrPosInfOrNaN s2) (h3 : f64IsNonnegOrPosInfOrNaN s3)
    (hfin : f64IsFinite (f64Add (f64Add s0 s1) (f64Add s2 s3)) = true) :
    f64IsFinite s0 = true ∧ f64IsFinite s1 = true ∧
    f64IsFinite s2 = true ∧ f64IsFinite s3 = true := by
  have h01 := f64Add_nonneg_closed h0 h1
  have h23 := f64Add_nonneg_closed h2 h3
  have ⟨hf01, _, hf23, _, _, _⟩ := (f64Add_nonneg_finite_iff h01 h23).mp hfin
  have ⟨hf0, _, hf1, _, _, _⟩ := (f64Add_nonneg_finite_iff h0 h1).mp hf01
  have ⟨hf2, _, hf3, _, _, _⟩ := (f64Add_nonneg_finite_iff h2 h3).mp hf23
  exact ⟨hf0, hf1, hf2, hf3⟩

/-! ## 2. Theorem 1 — Zero-`abs_s` Cauchy–Schwarz Dot Enclosure (`iv_dot_norm_enclosure`) -/

/-- Cauchy–Schwarz bound on the absolute inner product `∑ |a_i b_i| ≤ c_a · c_b`. -/
public theorem finSum_abs_mul_le {n : Nat} {a b : RVec n} {c_a c_b : Rat}
    (hca0 : 0 ≤ c_a) (hcb0 : 0 ≤ c_b)
    (hca : normSq a ≤ ratSq c_a) (hcb : normSq b ≤ ratSq c_b) :
    finSum (fun i => (a i * b i).abs) ≤ c_a * c_b := by
  have hcs := cauchy_schwarz_sq (fun i => (a i).abs) (fun i => (b i).abs)
  have hdot : dot (fun i => (a i).abs) (fun i => (b i).abs) =
      finSum (fun i => (a i * b i).abs) :=
    finSum_congr fun i => (rat_abs_mul (a i) (b i)).symm
  have hna : normSq (fun i => (a i).abs) = normSq a :=
    finSum_congr fun i => rat_abs_sq (a i)
  have hnb : normSq (fun i => (b i).abs) = normSq b :=
    finSum_congr fun i => rat_abs_sq (b i)
  rw [hdot, hna, hnb] at hcs
  have hmul : normSq a * normSq b ≤ ratSq (c_a * c_b) := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hca (normSq_nonneg b)
    have h2 := Rat.mul_le_mul_of_nonneg_left hcb (ratSq_nonneg c_a)
    have heq : ratSq c_a * ratSq c_b = ratSq (c_a * c_b) := by unfold ratSq; ac_rfl
    rw [← heq]; exact Rat.le_trans h1 h2
  exact rat_le_of_sq_le (finSum_nonneg fun i => rat_abs_nonneg _)
    (Rat.mul_nonneg hca0 hcb0) (Rat.le_trans hcs hmul)

/-- Exact rational cancellation:
`γ_{n-1}(u)(1 + u) + u = n u / (1 - (n - 1) u) ≤ n u / (1 - n u)`. -/
public theorem gamma_mul_one_add_add_u {u : Rat} (hu : 0 ≤ u) {n : Nat} (hn1 : 1 ≤ n)
    (hnu : (n : Rat) * u < 1) :
    highamGamma u (n - 1) * (1 + u) + u ≤ ((n : Rat) * u) / (1 - (n : Rat) * u) := by
  unfold highamGamma
  have hnm1 : ((n - 1 : Nat) : Rat) + 1 = (n : Rat) := by
    rw [show (1 : Rat) = ((1 : Nat) : Rat) from rfl, ← Rat.natCast_add, Nat.sub_add_cancel hn1]
  have hnm1_le : ((n - 1 : Nat) : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr (Nat.sub_le n 1)
  have hnm1_u_le : ((n - 1 : Nat) : Rat) * u ≤ (n : Rat) * u :=
    Rat.mul_le_mul_of_nonneg_right hnm1_le hu
  have hden_n : 0 < 1 - (n : Rat) * u := r_sub_pos hnu
  have hden_nm1 : 0 < 1 - ((n - 1 : Nat) : Rat) * u := r_sub_pos (r_lt_of_le_of_lt hnm1_u_le hnu)
  have hcancel : (((n - 1 : Nat) : Rat) * u / (1 - ((n - 1 : Nat) : Rat) * u)) * (1 + u) + u =
      ((n : Rat) * u) / (1 - ((n - 1 : Nat) : Rat) * u) := by
    have hne : 1 - ((n - 1 : Nat) : Rat) * u ≠ 0 := r_ne_of_gt hden_nm1
    let a : Rat := ((n - 1 : Nat) : Rat) * u
    change a / (1 - a) * (1 + u) + u = ((n : Rat) * u) / (1 - a)
    have hnu_eq : (n : Rat) * u = a + u := by
      dsimp only [a]; rw [← hnm1, Rat.add_mul, Rat.one_mul]
    rw [hnu_eq, Rat.div_def, Rat.div_def]
    have h1 : a * (1 - a)⁻¹ * (1 + u) + u =
        (a * (1 + u) + u * (1 - a)) * (1 - a)⁻¹ := by
      rw [Rat.add_mul, Rat.mul_assoc u (1 - a), Rat.mul_inv_cancel _ hne, Rat.mul_one]
      congr 1; ac_rfl
    have h2 : a * (1 + u) + u * (1 - a) = a + u := by
      rw [Rat.mul_add, Rat.mul_one, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_one, Rat.mul_neg]
      calc a + a * u + (u + -(u * a))
          = a + u + (a * u + -(a * u)) := by rw [Rat.mul_comm u a]; ac_rfl
        _ = a + u := by rw [Rat.add_neg_cancel, Rat.add_zero]
    rw [h1, h2]
  rw [hcancel]
  have hinv := rat_one_div_le_one_div hden_n (r_sub_le Rat.le_refl hnm1_u_le)
  have hm := Rat.mul_le_mul_of_nonneg_left hinv
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hu)
  rwa [r_mul_one_div, r_mul_one_div] at hm

/-- **Theorem 1 (Pure `Rat`, Mul+Add Tree, `<= std3`):** Zero-`abs_s` Cauchy–Schwarz dot enclosure.
For any RN-even product sequence `p` and pure-relative-error summation tree of depth `≤ n - 1`,
`|s - ⟨a, b⟩| ≤ (n u / (1 - n u)) c_a c_b + n η / (1 - n u)`. -/
public theorem iv_dot_norm_enclosure_rat {u eta : Rat} (hu : 0 ≤ u) (heta : 0 ≤ eta)
    {n : Nat} (hn1 : 1 ≤ n) (hnu : (n : Rat) * u < 1)
    {a b p : RVec n} {c_a c_b s : Rat}
    (hca0 : 0 ≤ c_a) (hcb0 : 0 ≤ c_b)
    (hca : normSq a ≤ ratSq c_a) (hcb : normSq b ≤ ratSq c_b)
    (hp : ∀ i : Fin n, MixedRnErr u eta (a i * b i) (p i))
    (hsum : (s - finSum p).abs ≤
      (ratPow (1 + u) (n - 1) - 1) * finSum (fun i => (p i).abs)) :
    (s - dot a b).abs ≤
      (((n : Rat) * u) / (1 - (n : Rat) * u)) * (c_a * c_b) +
      ((n : Rat) * eta) / (1 - (n : Rat) * u) := by
  have hcs := finSum_abs_mul_le hca0 hcb0 hca hcb
  have hnm1_le : ((n - 1 : Nat) : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr (Nat.sub_le n 1)
  have hnm1_u_le : ((n - 1 : Nat) : Rat) * u ≤ (n : Rat) * u :=
    Rat.mul_le_mul_of_nonneg_right hnm1_le hu
  have hden_n : 0 < 1 - (n : Rat) * u := r_sub_pos hnu
  have hden_nm1 : 0 < 1 - ((n - 1 : Nat) : Rat) * u := r_sub_pos (r_lt_of_le_of_lt hnm1_u_le hnu)
  have hgam_le := one_add_pow_sub_one_le_gamma hu (n - 1) (r_lt_of_le_of_lt hnm1_u_le hnu)
  have hgam_nn : 0 ≤ highamGamma u (n - 1) := by
    unfold highamGamma
    exact rat_div_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hu) hden_nm1
  have hp_abs : ∀ i : Fin n, (p i).abs ≤ (1 + u) * (a i * b i).abs + eta := fun i => by
    have hmi := hp i; unfold MixedRnErr at hmi
    have htri := rat_abs_add_le (p i - a i * b i) (a i * b i)
    rw [r_sub_add_cancel] at htri
    have h2 := Rat.le_trans htri (Rat.add_le_add_right.mpr hmi)
    have heq : u * (a i * b i).abs + eta + (a i * b i).abs = (1 + u) * (a i * b i).abs + eta := by
      rw [Rat.add_mul, Rat.one_mul]; ac_rfl
    rwa [heq] at h2
  have hP_le : finSum (fun i => (p i).abs) ≤ (1 + u) * (c_a * c_b) + (n : Rat) * eta := by
    have h1 := finSum_le hp_abs
    rw [finSum_add, finSum_mul_left, finSum_const] at h1
    have h2 := Rat.mul_le_mul_of_nonneg_left hcs (r_add_nn (by decide : (0 : Rat) ≤ 1) hu)
    exact Rat.le_trans h1 (Rat.add_le_add_right.mpr h2)
  have hSp_err : (finSum p - dot a b).abs ≤ u * (c_a * c_b) + (n : Rat) * eta := by
    unfold dot; rw [← finSum_sub]
    have h1 := finSum_abs_le_l1 (fun i => p i - a i * b i)
    unfold l1Norm at h1
    have h2 : finSum (fun i => (p i - a i * b i).abs) ≤
        finSum (fun i => u * (a i * b i).abs + eta) := finSum_le fun i => hp i
    rw [finSum_add, finSum_mul_left, finSum_const] at h2
    have h3 := Rat.mul_le_mul_of_nonneg_left hcs hu
    exact Rat.le_trans h1 (Rat.le_trans h2 (Rat.add_le_add_right.mpr h3))
  have htri : (s - dot a b).abs ≤ (s - finSum p).abs + (finSum p - dot a b).abs := by
    have h := rat_abs_add_le (s - finSum p) (finSum p - dot a b)
    have heq : s - finSum p + (finSum p - dot a b) = s - dot a b := by
      simp only [Rat.sub_eq_add_neg]
      calc s + -finSum p + (finSum p + -dot a b)
          = s + -dot a b + (-finSum p + finSum p) := by ac_rfl
        _ = s + -dot a b := by rw [Rat.neg_add_cancel, Rat.add_zero]
    rwa [heq] at h
  have hsum_le : (s - finSum p).abs ≤
      highamGamma u (n - 1) * ((1 + u) * (c_a * c_b) + (n : Rat) * eta) := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hgam_le (finSum_nonneg fun i => rat_abs_nonneg (p i))
    have h2 := Rat.mul_le_mul_of_nonneg_left hP_le hgam_nn
    exact Rat.le_trans hsum (Rat.le_trans h1 h2)
  have hcoeff_ab := gamma_mul_one_add_add_u hu hn1 hnu
  have hcoeff_eta : highamGamma u (n - 1) + 1 ≤ 1 / (1 - (n : Rat) * u) := by
    unfold highamGamma
    have heq : ((n - 1 : Nat) : Rat) * u / (1 - ((n - 1 : Nat) : Rat) * u) + 1 =
        1 / (1 - ((n - 1 : Nat) : Rat) * u) := by
      rw [r_div_add_one (r_ne_of_gt hden_nm1), Rat.add_comm, r_sub_add_cancel]
    rw [heq]
    exact rat_one_div_le_one_div hden_n (r_sub_le Rat.le_refl hnm1_u_le)
  have hterm1 := Rat.mul_le_mul_of_nonneg_right hcoeff_ab (Rat.mul_nonneg hca0 hcb0)
  have hterm2 := Rat.mul_le_mul_of_nonneg_right hcoeff_eta
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) heta)
  rw [Rat.mul_comm (1 / _), r_mul_one_div] at hterm2
  have htot := Rat.le_trans htri (r_add_le hsum_le hSp_err)
  have hre : highamGamma u (n - 1) * ((1 + u) * (c_a * c_b) + (n : Rat) * eta) +
      (u * (c_a * c_b) + (n : Rat) * eta) =
      (highamGamma u (n - 1) * (1 + u) + u) * (c_a * c_b) +
      (highamGamma u (n - 1) + 1) * ((n : Rat) * eta) := by
    rw [Rat.mul_add, Rat.add_mul (highamGamma u (n - 1) * (1 + u)) u,
      Rat.add_mul (highamGamma u (n - 1)) 1, Rat.one_mul]; ac_rfl
  rw [hre] at htot
  exact Rat.le_trans htot (r_add_le hterm1 hterm2)

/-- **Theorem 1 (Pure `Rat`, Hardware FMA Chain/Tree, `<= std3`):** Zero-`abs_s` Cauchy–Schwarz
enclosure for an FMA accumulation of depth `d ≤ n` and `eta`-coeff `c_eta ≤ n (1 + u)^d`
(covers `fmaSeq_err` and 4-lane `fmaAdd_combine_err` directly!). -/
public theorem iv_dot_norm_fma_enclosure_rat {u eta : Rat} (hu : 0 ≤ u) (heta : 0 ≤ eta)
    {n d : Nat} (hd : d ≤ n) (hnu : (n : Rat) * u < 1)
    {a b : RVec n} {c_a c_b s c_eta : Rat}
    (hca0 : 0 ≤ c_a) (hcb0 : 0 ≤ c_b)
    (hca : normSq a ≤ ratSq c_a) (hcb : normSq b ≤ ratSq c_b)
    (hc : c_eta ≤ (n : Rat) * ratPow (1 + u) d)
    (hfma : (s - dot a b).abs ≤
      (ratPow (1 + u) d - 1) * finSum (fun i => (a i * b i).abs) + c_eta * eta) :
    (s - dot a b).abs ≤
      (((n : Rat) * u) / (1 - (n : Rat) * u)) * (c_a * c_b) +
      ((n : Rat) * eta) / (1 - (n : Rat) * u) := by
  have hcs := finSum_abs_mul_le hca0 hcb0 hca hcb
  have hden : 0 < 1 - (n : Rat) * u := r_sub_pos hnu
  have h1u_ge1 : (1 : Rat) ≤ 1 + u := by
    have := Rat.add_le_add_left (c := (1 : Rat)).mpr hu; rwa [Rat.add_zero] at this
  have hpow_d := ratPow_mono_of_ge_one h1u_ge1 hd
  have hgam := one_add_pow_sub_one_le_gamma hu n hnu
  unfold highamGamma at hgam
  have hpow_n : ratPow (1 + u) n ≤ 1 / (1 - (n : Rat) * u) := by
    have h1 := Rat.add_le_add_right (c := (1 : Rat)).mpr hgam
    rw [r_sub_add_cancel, r_div_add_one (r_ne_of_gt hden),
      Rat.add_comm ((n : Rat) * u) (1 - (n : Rat) * u), r_sub_add_cancel] at h1
    exact h1
  have hge1 : 1 ≤ ratPow (1 + u) d := by
    have := ratPow_mono_of_ge_one h1u_ge1 (Nat.zero_le d)
    rwa [ratPow_zero] at this
  have hterm1 : (ratPow (1 + u) d - 1) * finSum (fun i => (a i * b i).abs) ≤
      (((n : Rat) * u) / (1 - (n : Rat) * u)) * (c_a * c_b) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hcs (r_sub_nonneg hge1)
    have h2 := Rat.mul_le_mul_of_nonneg_right
      (Rat.le_trans (r_sub_le hpow_d Rat.le_refl) hgam) (Rat.mul_nonneg hca0 hcb0)
    exact Rat.le_trans h1 h2
  have hc_le : c_eta ≤ (n : Rat) / (1 - (n : Rat) * u) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hpow_d hpow_n)
      (Rat.natCast_nonneg (a := n))
    rw [r_mul_one_div] at h1
    exact Rat.le_trans hc h1
  have hterm2 := Rat.mul_le_mul_of_nonneg_right hc_le heta
  rw [r_div_mul_assoc] at hterm2
  exact Rat.le_trans hfma (r_add_le hterm1 hterm2)

/-- Precomputed `(coeff_hi, denom_lo)` bound for `iv_dot_norm_f64` (`<= std3`):
`n u64 < 1`, `n u64 / (1 - n u64) ≤ coeff_hi`, and `n eta64 / (1 - n u64) ≤ n eta64 / denom_lo`. -/
public theorem norm_coeff_hi_bound {n : Nat}
    {nu_hi denom_lo coeff_hi : BitVec 64}
    (hnu : (n : Rat) * u64 ≤ f64ValRat nu_hi)
    (hden : f64ValRat denom_lo ≤ 1 - f64ValRat nu_hi)
    (hden_pos : 0 < f64ValRat denom_lo)
    (hcoeff : f64ValRat nu_hi / f64ValRat denom_lo ≤ f64ValRat coeff_hi) :
    (n : Rat) * u64 < 1 ∧
    ((n : Rat) * u64) / (1 - (n : Rat) * u64) ≤ f64ValRat coeff_hi ∧
    ((n : Rat) * eta64) / (1 - (n : Rat) * u64) ≤ ((n : Rat) * eta64) / f64ValRat denom_lo := by
  have hden_le : f64ValRat denom_lo ≤ 1 - (n : Rat) * u64 :=
    Rat.le_trans hden (r_sub_le Rat.le_refl hnu)
  have hnu_lt1 : (n : Rat) * u64 < 1 := r_lt_of_sub_pos (r_lt_of_lt_of_le_aux hden_pos hden_le)
  have hnu_nn : 0 ≤ (n : Rat) * u64 := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)
  have heta_nn : 0 ≤ (n : Rat) * eta64 :=
    Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt eta64_pos)
  have hinv := rat_one_div_le_one_div hden_pos hden_le
  have h1 := Rat.mul_le_mul_of_nonneg_left hinv hnu_nn
  have h2 := Rat.mul_le_mul_of_nonneg_right hnu
    (rat_div_nonneg (a := (1 : Rat)) (by decide) hden_pos)
  have h3 := Rat.mul_le_mul_of_nonneg_left hinv heta_nn
  rw [r_mul_one_div, r_mul_one_div] at h1 h2 h3
  exact ⟨hnu_lt1, Rat.le_trans h1 (Rat.le_trans h2 hcoeff), h3⟩
where
  r_lt_of_lt_of_le_aux {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
    Rat.not_le.mp fun h => Rat.not_le.mpr h1 (Rat.le_trans h2 h)

/-- **Theorem 1 (Concrete `BitVec 64` Corollary, Mul+Add Tree, `<= std3`):**
Directly connects precomputed `(nu_hi, denom_lo, coeff_hi, eta_n)` and outward-rounded
`f64_mul_hi`/`f64_add_hi`/`f64_sub_lo` bounds of `iv_dot_norm_f64` to
`f64ValRat v_lo ≤ dot a b ∧ dot a b ≤ f64ValRat v_hi`. -/
public theorem iv_dot_norm_enclosure {n : Nat} (hn1 : 1 ≤ n)
    {a b p : RVec n}
    {s ca cb nu_hi denom_lo coeff_hi eta_n err_hi v_lo v_hi : BitVec 64}
    (hca0 : 0 ≤ f64ValRat ca) (hcb0 : 0 ≤ f64ValRat cb)
    (hca : normSq a ≤ ratSq (f64ValRat ca)) (hcb : normSq b ≤ ratSq (f64ValRat cb))
    (hp : ∀ i : Fin n, MixedRnErr u64 eta64 (a i * b i) (p i))
    (hsum : (f64ValRat s - finSum p).abs ≤
      (ratPow (1 + u64) (n - 1) - 1) * finSum (fun i => (p i).abs))
    (hnu : (n : Rat) * u64 ≤ f64ValRat nu_hi)
    (hden : f64ValRat denom_lo ≤ 1 - f64ValRat nu_hi)
    (hden_pos : 0 < f64ValRat denom_lo)
    (hcoeff : f64ValRat nu_hi / f64ValRat denom_lo ≤ f64ValRat coeff_hi)
    (heta_n : ((n : Rat) * eta64) / f64ValRat denom_lo ≤ f64ValRat eta_n)
    (herr : f64ValRat coeff_hi * (f64ValRat ca * f64ValRat cb) + f64ValRat eta_n ≤
      f64ValRat err_hi)
    (hlo : f64ValRat v_lo ≤ f64ValRat s - f64ValRat err_hi)
    (hhi : f64ValRat s + f64ValRat err_hi ≤ f64ValRat v_hi) :
    f64ValRat v_lo ≤ dot a b ∧ dot a b ≤ f64ValRat v_hi := by
  have ⟨hnu_lt1, hcf, heta_bd⟩ := norm_coeff_hi_bound hnu hden hden_pos hcoeff
  have hrat := iv_dot_norm_enclosure_rat (Rat.le_of_lt u64_pos) (Rat.le_of_lt eta64_pos)
    hn1 hnu_lt1 hca0 hcb0 hca hcb hp hsum
  have hmul := Rat.mul_le_mul_of_nonneg_right hcf (Rat.mul_nonneg hca0 hcb0)
  have herr_bd : (f64ValRat s - dot a b).abs ≤ f64ValRat err_hi :=
    Rat.le_trans hrat (Rat.le_trans (r_add_le hmul (Rat.le_trans heta_bd heta_n)) herr)
  exact r_bracket_of_abs herr_bd hlo hhi

/-- **Theorem 1 (Concrete `BitVec 64` Corollary, Hardware FMA Chain/Tree, `<= std3`):**
Directly connects precomputed `(nu_hi, denom_lo, coeff_hi, eta_n)` and FMA accumulation bounds
to `f64ValRat v_lo ≤ dot a b ∧ dot a b ≤ f64ValRat v_hi`. -/
public theorem iv_dot_norm_fma_enclosure {n d : Nat} (hd : d ≤ n)
    {a b : RVec n} {c_eta : Rat}
    {s ca cb nu_hi denom_lo coeff_hi eta_n err_hi v_lo v_hi : BitVec 64}
    (hca0 : 0 ≤ f64ValRat ca) (hcb0 : 0 ≤ f64ValRat cb)
    (hca : normSq a ≤ ratSq (f64ValRat ca)) (hcb : normSq b ≤ ratSq (f64ValRat cb))
    (hc : c_eta ≤ (n : Rat) * ratPow (1 + u64) d)
    (hfma : (f64ValRat s - dot a b).abs ≤
      (ratPow (1 + u64) d - 1) * finSum (fun i => (a i * b i).abs) + c_eta * eta64)
    (hnu : (n : Rat) * u64 ≤ f64ValRat nu_hi)
    (hden : f64ValRat denom_lo ≤ 1 - f64ValRat nu_hi)
    (hden_pos : 0 < f64ValRat denom_lo)
    (hcoeff : f64ValRat nu_hi / f64ValRat denom_lo ≤ f64ValRat coeff_hi)
    (heta_n : ((n : Rat) * eta64) / f64ValRat denom_lo ≤ f64ValRat eta_n)
    (herr : f64ValRat coeff_hi * (f64ValRat ca * f64ValRat cb) + f64ValRat eta_n ≤
      f64ValRat err_hi)
    (hlo : f64ValRat v_lo ≤ f64ValRat s - f64ValRat err_hi)
    (hhi : f64ValRat s + f64ValRat err_hi ≤ f64ValRat v_hi) :
    f64ValRat v_lo ≤ dot a b ∧ dot a b ≤ f64ValRat v_hi := by
  have ⟨hnu_lt1, hcf, heta_bd⟩ := norm_coeff_hi_bound hnu hden hden_pos hcoeff
  have hrat := iv_dot_norm_fma_enclosure_rat (Rat.le_of_lt u64_pos) (Rat.le_of_lt eta64_pos)
    hd hnu_lt1 hca0 hcb0 hca hcb hc hfma
  have hmul := Rat.mul_le_mul_of_nonneg_right hcf (Rat.mul_nonneg hca0 hcb0)
  have herr_bd : (f64ValRat s - dot a b).abs ≤ f64ValRat err_hi :=
    Rat.le_trans hrat (Rat.le_trans (r_add_le hmul (Rat.le_trans heta_bd heta_n)) herr)
  exact r_bracket_of_abs herr_bd hlo hhi

/-! ## 3. Theorem 2A — Certified Mixed-Precision `X_f32 + delta_j` Enclosure -/

/-- **Theorem 2A (Pure `Rat`, `<= std3`):** Certified mixed-precision `X_f32 + delta_j` enclosure.
Combines an `f64` dot-product enclosure `(s_hat - ⟨xt_j, theta⟩).abs ≤ err_dot` over the widened
column `xt_j` with the quantization-error Cauchy–Schwarz bound `‖x_j - xt_j‖₂ · ‖theta‖₂ ≤ err_q`
to certify `v_lo ≤ ⟨x_j, theta⟩ ≤ v_hi`. -/
public theorem iv_dot_f32_enclosure {n : Nat} {x_j xt_j theta : RVec n}
    {c_xt tau delta s_hat err_dot err_q err_tot v_lo v_hi : Rat}
    (_hc_xt : 0 ≤ c_xt) (_hxt : normSq xt_j ≤ ratSq c_xt)
    (htau0 : 0 ≤ tau) (htau : normSq theta ≤ ratSq tau)
    (hdelta0 : 0 ≤ delta) (hdelta : normSq (vecSub x_j xt_j) ≤ ratSq delta)
    (hdot : (s_hat - dot xt_j theta).abs ≤ err_dot)
    (herr_q : delta * tau ≤ err_q)
    (herr_tot : err_dot + err_q ≤ err_tot)
    (hlo : v_lo ≤ s_hat - err_tot)
    (hhi : s_hat + err_tot ≤ v_hi) :
    v_lo ≤ dot x_j theta ∧ dot x_j theta ≤ v_hi := by
  have hcs := cauchy_schwarz_sq (vecSub x_j xt_j) theta
  have hsq : ratSq (dot (vecSub x_j xt_j) theta) ≤ ratSq (delta * tau) := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hdelta (normSq_nonneg theta)
    have h2 := Rat.mul_le_mul_of_nonneg_left htau (ratSq_nonneg delta)
    have heq : ratSq delta * ratSq tau = ratSq (delta * tau) := by unfold ratSq; ac_rfl
    rw [← heq]; exact Rat.le_trans hcs (Rat.le_trans h1 h2)
  have hq : (dot (vecSub x_j xt_j) theta).abs ≤ delta * tau :=
    rat_abs_le_of_sq_le (Rat.mul_nonneg hdelta0 htau0) hsq
  have htri : (s_hat - dot x_j theta).abs ≤
      (s_hat - dot xt_j theta).abs + (dot (vecSub x_j xt_j) theta).abs := by
    have h1 := rat_abs_add_le (s_hat - dot xt_j theta) (-dot (vecSub x_j xt_j) theta)
    rw [rat_abs_neg] at h1
    have heq : s_hat - dot xt_j theta + -dot (vecSub x_j xt_j) theta = s_hat - dot x_j theta := by
      rw [dot_vecSub_left, r_neg_sub, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
      calc s_hat + -dot xt_j theta + (dot xt_j theta + -dot x_j theta)
          = s_hat + -dot x_j theta + (-dot xt_j theta + dot xt_j theta) := by ac_rfl
        _ = s_hat + -dot x_j theta := by rw [Rat.neg_add_cancel, Rat.add_zero]
    rwa [heq] at h1
  have herr_bd : (s_hat - dot x_j theta).abs ≤ err_tot :=
    Rat.le_trans htri (Rat.le_trans (r_add_le hdot (Rat.le_trans hq herr_q)) herr_tot)
  exact r_bracket_of_abs herr_bd hlo hhi

end

#assert_std3 isNearestF64_nonneg
#assert_std3 f64IsNonnegOrPosInfOrNaN_zero
#assert_std3 f64Mul_self_nonneg_or_posInf_or_nan
#assert_std3 f64Add_nonneg_closed
#assert_std3 f64Add_nonneg_finite_iff
#assert_std3 f64Fma_self_nonneg_closed
#assert_std3 f64Fma_self_nonneg_finite_iff
#assert_std3 f64_sq_sum_list_add_finite
#assert_std3 f64_sq_sum_list_fma_finite
#assert_std3 f64_sq_sum_finite_implies_all_finite
#assert_std3 f64_sq_sum_fma_finite_implies_all_finite
#assert_std3 f64_sq_sum_array_finite_implies_all_finite
#assert_std3 f64_sq_sum_array_fma_finite_implies_all_finite
#assert_std3 f64_sq_sum_4lane_finite_implies_all_finite
#assert_std3 rat_le_of_sq_le
#assert_std3 rat_abs_le_of_sq_le
#assert_std3 finSum_abs_mul_le
#assert_std3 gamma_mul_one_add_add_u
#assert_std3 iv_dot_norm_enclosure_rat
#assert_std3 iv_dot_norm_fma_enclosure_rat
#assert_std3 norm_coeff_hi_bound
#assert_std3 iv_dot_norm_enclosure
#assert_std3 iv_dot_norm_fma_enclosure
#assert_std3 dot_vecSub_left
#assert_std3 iv_dot_f32_enclosure

end LeanQbe.T.Examples.NumOpt.Spec
