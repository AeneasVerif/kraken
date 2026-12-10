/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.Float64ModelBridge1
public import Init.Data.Nat.Sqrt.Lemmas
import Init.Grind

/-!
# `NumOpt.Spec.Float64ModelBridge2`: IEEE-754 Op Corollaries, `sqrt`, & Rump Enclosures

Builds on `Float64ModelBridge1`:
1. `IsNearestF64` / `MixedRnErr` / exact-subnormal-addition corollaries for `add`, `sub`, `mul`,
   `div`, `uitofp`, `sitofp`, plus exact `(f64)k` for `k < 2^53` and zero-`Real` `sqrt_bracket_rat`.
2. Rump / Jeannerod-Rump dot-product and primal-residual enclosure theorems matching
   `iv64.h:315-341` and `bwen_checker.h:384-415` verbatim.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

open LeanQbe.T Float.Model

public section

/-! ### Operation Corollaries: `add`, `sub`, `mul`, `div`, `uitofp`, `sitofp`, `sqrt` -/

public abbrev f64Add (a b : BitVec 64) : BitVec 64 :=
  packFloat .d (UnpackedFloat.add .binary64 (unpackFloat .d a) (unpackFloat .d b))

public abbrev f64Sub (a b : BitVec 64) : BitVec 64 :=
  packFloat .d (UnpackedFloat.sub .binary64 (unpackFloat .d a) (unpackFloat .d b))

public abbrev f64Mul (a b : BitVec 64) : BitVec 64 :=
  packFloat .d (UnpackedFloat.mul .binary64 (unpackFloat .d a) (unpackFloat .d b))

public abbrev f64Fma (a b c : BitVec 64) : BitVec 64 :=
  packFloat .d (UnpackedFloat.fma .binary64
    (unpackFloat .d a) (unpackFloat .d b) (unpackFloat .d c))

public abbrev f64Div (a b : BitVec 64) : BitVec 64 :=
  packFloat .d (UnpackedFloat.div .binary64 (unpackFloat .d a) (unpackFloat .d b))

public abbrev f64Sqrt (a : BitVec 64) : BitVec 64 :=
  packFloat .d (UnpackedFloat.sqrt .binary64 (unpackFloat .d a))

public abbrev f64OfInt (z : Int) : BitVec 64 :=
  packFloat .d (UnpackedFloat.ofInt .binary64 z)

/-- **IEEE-754 Addition Properties (`<= std3`):** `IsNearestF64`, `MixedRnErr`, AND pure relative
error `|z - (a + b)| ≤ u64 * |a + b|` (zero subnormal `eta64` floor!). -/
public theorem fadd_props {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hfin : f64IsFinite (f64Add a b) = true) :
    IsNearestF64 (f64ValRat a + f64ValRat b) (f64Add a b) ∧
    MixedRnErr u64 eta64 (f64ValRat a + f64ValRat b) (f64ValRat (f64Add a b)) ∧
    (f64ValRat (f64Add a b) - (f64ValRat a + f64ValRat b)).abs ≤
      u64 * (f64ValRat a + f64ValRat b).abs := by
  have hfa : (unpackFloat .d a).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hfb : (unpackFloat .d b).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hva := unpacked_finite_val_eq a (unpackFloat .d a) rfl hfa
  have hvb := unpacked_finite_val_eq b (unpackFloat .d b) rfl hfb
  unfold f64Add at hfin ⊢
  cases hua : unpackFloat .d a with
  | notANumber | infinity _ => rw [hua] at hfa; cases hfa
  | zero sa =>
    rw [hua] at hva; simp only [unpackedToRat?, Option.some.injEq] at hva
    cases hub : unpackFloat .d b with
    | notANumber | infinity _ => rw [hub] at hfb; cases hfb
    | zero sb =>
      rw [hua, hub] at hfin; rw [hub] at hvb; simp only [unpackedToRat?, Option.some.injEq] at hvb
      have hadd : UnpackedFloat.add .binary64 (.zero sa) (.zero sb) =
          .zero (if sa = sb then sa else .positive) := by cases sa <;> cases sb <;> rfl
      rw [hadd] at hfin ⊢
      have hzval := (pack_zero_props (if sa = sb then sa else .positive)).2.1
      rw [show f64ValRat a + f64ValRat b = 0 by rw [← hva, ← hvb]; grind]
      refine ⟨hzval ▸ isNearestF64_exact hfin, hzval ▸ mixedRnErr_exact 0, ?_⟩
      rw [hzval, show (0 : Rat) - 0 = 0 by grind, rat_abs_eq]; simp
    | finite sb mb eb hmb =>
      rw [hua, hub] at hfin
      have hpack : packFloat .d (UnpackedFloat.add .binary64 (.zero sa) (.finite sb mb eb hmb)) =
          packFloat .d (unpackFloat .d b) := by rw [hub]; rfl
      rw [hpack] at hfin ⊢
      have hv : f64ValRat (packFloat .d (unpackFloat .d b)) = f64ValRat a + f64ValRat b := by
        rw [(pack_unpack_props hb).2, ← hva]; grind
      refine ⟨hv ▸ isNearestF64_exact hfin, hv ▸ mixedRnErr_exact _, ?_⟩
      rw [hv, show f64ValRat a + f64ValRat b - (f64ValRat a + f64ValRat b) = 0 by grind,
        rat_abs_eq]; simp; exact Rat.mul_nonneg (Rat.le_of_lt u64_pos) (rat_abs_nonneg _)
  | finite sa ma ea hma =>
    cases hub : unpackFloat .d b with
    | notANumber | infinity _ => rw [hub] at hfb; cases hfb
    | zero sb =>
      rw [hua, hub] at hfin; rw [hub] at hvb; simp only [unpackedToRat?, Option.some.injEq] at hvb
      have hpack : packFloat .d (UnpackedFloat.add .binary64 (.finite sa ma ea hma) (.zero sb)) =
          packFloat .d (unpackFloat .d a) := by rw [hua]; rfl
      rw [hpack] at hfin ⊢
      have hv : f64ValRat (packFloat .d (unpackFloat .d a)) = f64ValRat a + f64ValRat b := by
        rw [(pack_unpack_props ha).2, ← hvb]; grind
      refine ⟨hv ▸ isNearestF64_exact hfin, hv ▸ mixedRnErr_exact _, ?_⟩
      rw [hv, show f64ValRat a + f64ValRat b - (f64ValRat a + f64ValRat b) = 0 by grind,
        rat_abs_eq]; simp; exact Rat.mul_nonneg (Rat.le_of_lt u64_pos) (rat_abs_nonneg _)
    | finite sb mb eb hmb =>
      rw [hua, hub] at hfin; rw [hua] at hva; rw [hub] at hvb
      simp only [unpackedToRat?, Option.some.injEq] at hva hvb
      have hbda := unpacked_bounds_of_unpack a sa ma ea hma hua
      have hbdb := unpacked_bounds_of_unpack b sb mb eb hmb hub
      have hea_ge : -1074 ≤ ea := by rcases hbda with ⟨rfl, _⟩ | ⟨_, _, h, _⟩ <;> omega
      have heb_ge : -1074 ≤ eb := by rcases hbdb with ⟨rfl, _⟩ | ⟨_, _, h, _⟩ <;> omega
      unfold UnpackedFloat.add UnpackedFloat.decreaseExponent at hfin ⊢; dsimp only at hfin ⊢
      let se := min ea eb
      let mant : Int := sa.apply (ma <<< (ea - se).toNat) + sb.apply (mb <<< (eb - se).toNat)
      have hsum_eq : (mant : Rat) * pow2Z se = f64ValRat a + f64ValRat b := by
        dsimp only [mant]; rw [Rat.intCast_add, signRat_apply, signRat_apply, ← hva, ← hvb]
        have h1 := shiftLeft_pow2Z ma ea se (by omega)
        have h2 := shiftLeft_pow2Z mb eb se (by omega)
        calc (signRat sa * ((ma <<< (ea - se).toNat : Nat) : Rat) +
              signRat sb * ((mb <<< (eb - se).toNat : Nat) : Rat)) * pow2Z se
            = signRat sa * (((ma <<< (ea - se).toNat : Nat) : Rat) * pow2Z se) +
              signRat sb * (((mb <<< (eb - se).toNat : Nat) : Rat) * pow2Z se) := by grind
          _ = signRat sa * ((ma : Rat) * pow2Z ea) + signRat sb * ((mb : Rat) * pow2Z eb) := by
              rw [h1, h2]
          _ = _ := by grind
      have ⟨h1, h2, h3⟩ := normalize_props mant se .positive hfin
      rw [hsum_eq] at h1 h2 h3; exact ⟨h1, h2, h3 (by omega)⟩

public theorem fadd_isNearestF64 {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) (hfin : f64IsFinite (f64Add a b) = true) :
    IsNearestF64 (f64ValRat a + f64ValRat b) (f64Add a b) := (fadd_props ha hb hfin).1

public theorem fadd_mixedRnErr {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) (hfin : f64IsFinite (f64Add a b) = true) :
    MixedRnErr u64 eta64 (f64ValRat a + f64ValRat b) (f64ValRat (f64Add a b)) :=
  (fadd_props ha hb hfin).2.1

/-- **Sterbenz/Hauser Exact Subnormal Addition (`<= std3`):** zero `eta64` floor! -/
public theorem fadd_exact_subnormal_relErr {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) (hfin : f64IsFinite (f64Add a b) = true) :
    (f64ValRat (f64Add a b) - (f64ValRat a + f64ValRat b)).abs ≤
      u64 * (f64ValRat a + f64ValRat b).abs := (fadd_props ha hb hfin).2.2

public theorem fadd_zero_left_valRat {b : BitVec 64} (hb : f64IsFinite b = true) :
    f64IsFinite (f64Add 0#64 b) = true ∧ f64ValRat (f64Add 0#64 b) = f64ValRat b := by
  unfold f64Add; rw [show unpackFloat .d 0#64 = .zero .positive from rfl]
  have hfb : (unpackFloat .d b).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hvb := unpacked_finite_val_eq b (unpackFloat .d b) rfl hfb
  cases hub : unpackFloat .d b with
  | notANumber | infinity _ => rw [hub] at hfb; cases hfb
  | zero sb =>
    rw [hub] at hvb; simp only [unpackedToRat?, Option.some.injEq] at hvb
    have hadd : UnpackedFloat.add .binary64 (.zero .positive) (.zero sb) = .zero .positive := by
      cases sb <;> rfl
    rw [hadd, ← hvb]; exact ⟨(pack_zero_props .positive).1, (pack_zero_props .positive).2.1⟩
  | finite _ _ _ _ =>
    rw [show packFloat .d (UnpackedFloat.add .binary64 (.zero .positive) _) =
      packFloat .d (unpackFloat .d b) by rw [hub]; rfl]; exact pack_unpack_props hb

public theorem fadd_zero_right_valRat {a : BitVec 64} (ha : f64IsFinite a = true) :
    f64IsFinite (f64Add a 0#64) = true ∧ f64ValRat (f64Add a 0#64) = f64ValRat a := by
  unfold f64Add; rw [show unpackFloat .d 0#64 = .zero .positive from rfl]
  have hfa : (unpackFloat .d a).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hva := unpacked_finite_val_eq a (unpackFloat .d a) rfl hfa
  cases hua : unpackFloat .d a with
  | notANumber | infinity _ => rw [hua] at hfa; cases hfa
  | zero sa =>
    rw [hua] at hva; simp only [unpackedToRat?, Option.some.injEq] at hva
    have hadd : UnpackedFloat.add .binary64 (.zero sa) (.zero .positive) = .zero .positive := by
      cases sa <;> rfl
    rw [hadd, ← hva]; exact ⟨(pack_zero_props .positive).1, (pack_zero_props .positive).2.1⟩
  | finite _ _ _ _ =>
    rw [show packFloat .d (UnpackedFloat.add .binary64 _ (.zero .positive)) =
      packFloat .d (unpackFloat .d a) by rw [hua]; rfl]; exact pack_unpack_props ha

/-- **IEEE-754 Subtraction Properties (`<= std3`):** `IsNearestF64`, `MixedRnErr`, AND pure
relative error `|z - (a - b)| ≤ u64 * |a - b|`. -/
public theorem fsub_props {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hfin : f64IsFinite (f64Sub a b) = true) :
    IsNearestF64 (f64ValRat a - f64ValRat b) (f64Sub a b) ∧
    MixedRnErr u64 eta64 (f64ValRat a - f64ValRat b) (f64ValRat (f64Sub a b)) ∧
    (f64ValRat (f64Sub a b) - (f64ValRat a - f64ValRat b)).abs ≤
      u64 * (f64ValRat a - f64ValRat b).abs := by
  have hsub_eq : f64Sub a b = f64Add a (b ^^^ 0x8000000000000000#64) := by
    unfold f64Sub f64Add; congr 1
    have hnb : unpackFloat .d (b ^^^ 0x8000000000000000#64) =
        match unpackFloat .d b with
        | .notANumber => .notANumber
        | .infinity s => .infinity (-s)
        | .zero s => .zero (-s)
        | .finite s m e h => .finite (-s) m e h := by
      have hexp : UnpackedFloat.unpackExponent (spec := .binary64)
            (b ^^^ 0x8000000000000000#64) =
          UnpackedFloat.unpackExponent (spec := .binary64) b :=
        BitVec.eq_of_toNat_eq (by
          rw [unpackExponent_toNat_eq_f64Exp, unpackExponent_toNat_eq_f64Exp, f64Exp_fneg])
      have hman : UnpackedFloat.unpackMantissa (spec := .binary64)
            (b ^^^ 0x8000000000000000#64) =
          UnpackedFloat.unpackMantissa (spec := .binary64) b :=
        BitVec.eq_of_toNat_eq (by
          rw [unpackMantissa_toNat_eq_f64Mant, unpackMantissa_toNat_eq_f64Mant, f64Mant_fneg])
      have hsg : UnpackedFloat.Sign.ofBitVec
          (UnpackedFloat.unpackSign (spec := .binary64) (b ^^^ 0x8000000000000000#64)) =
          -(UnpackedFloat.Sign.ofBitVec (UnpackedFloat.unpackSign (spec := .binary64) b)) := by
        rw [unpackSign_eq_f64Sign, unpackSign_eq_f64Sign,
          show f64Sign (b ^^^ 0x8000000000000000#64) = !f64Sign b by unfold f64Sign; simp]
        cases f64Sign b <;> rfl
      change UnpackedFloat.unpack .binary64 (b ^^^ 0x8000000000000000#64) =
        match UnpackedFloat.unpack .binary64 b with
        | .notANumber => .notANumber | .infinity s => .infinity (-s)
        | .zero s => .zero (-s) | .finite s m e h => .finite (-s) m e h
      unfold UnpackedFloat.unpack
      by_cases h1 : UnpackedFloat.unpackExponent (spec := .binary64) b = -1#11
      · have h1' := hexp.trans h1
        by_cases hm : UnpackedFloat.unpackMantissa (spec := .binary64) b = 0#52
        · have hm' := hman.trans hm; simp only [h1, h1', hm, hm', ↓reduceIte, hsg]
        · have hm' : UnpackedFloat.unpackMantissa (spec := .binary64)
              (b ^^^ 0x8000000000000000#64) ≠ 0#52 := by rwa [hman]
          simp only [h1, h1', hm, hm', ↓reduceIte]
      · have h1' : UnpackedFloat.unpackExponent (spec := .binary64)
            (b ^^^ 0x8000000000000000#64) ≠ -1#11 := by rwa [hexp]
        simp only [h1, h1', ↓reduceIte]
        by_cases h0 : UnpackedFloat.unpackExponent (spec := .binary64) b = 0#11
        · have h0' := hexp.trans h0
          simp only [h0, h0', ↓reduceIte]
          by_cases hm : UnpackedFloat.unpackMantissa (spec := .binary64) b = 0#52
          · have hm' := hman.trans hm; simp only [hm, hm', ↓reduceDIte, hsg]
          · have hm' : UnpackedFloat.unpackMantissa (spec := .binary64)
                (b ^^^ 0x8000000000000000#64) ≠ 0#52 := by rwa [hman]
            simp only [hm, hm', ↓reduceDIte]
            rw [UnpackedFloat.finite.injEq]; exact ⟨hsg, by rw [hman], rfl⟩
        · have h0' : UnpackedFloat.unpackExponent (spec := .binary64)
              (b ^^^ 0x8000000000000000#64) ≠ 0#11 := by rwa [hexp]
          simp only [h0, h0', ↓reduceIte]
          rw [UnpackedFloat.finite.injEq]; exact ⟨hsg, by rw [hman], by rw [hexp]⟩
    rw [hnb]
    cases unpackFloat .d a <;> cases unpackFloat .d b <;> try rfl
    unfold UnpackedFloat.sub UnpackedFloat.add; dsimp only; congr 1
    have hneg_apply : ∀ (s : UnpackedFloat.Sign) (k : Int), -s.apply k = (-s).apply k := fun s k =>
      by cases s
         · change -(-k) = k; omega
         · change -k = -k; rfl
    rw [Int.sub_eq_add_neg, hneg_apply]
  have hnbFin : f64IsFinite (b ^^^ 0x8000000000000000#64) = true := by
    rw [f64IsFinite_fneg]; exact hb
  rw [hsub_eq] at hfin ⊢
  have hres := fadd_props ha hnbFin hfin
  rw [f64ValRat_neg, show f64ValRat a + -f64ValRat b = f64ValRat a - f64ValRat b by grind] at hres
  exact hres

public theorem fsub_isNearestF64 {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) (hfin : f64IsFinite (f64Sub a b) = true) :
    IsNearestF64 (f64ValRat a - f64ValRat b) (f64Sub a b) := (fsub_props ha hb hfin).1

public theorem fsub_mixedRnErr {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) (hfin : f64IsFinite (f64Sub a b) = true) :
    MixedRnErr u64 eta64 (f64ValRat a - f64ValRat b) (f64ValRat (f64Sub a b)) :=
  (fsub_props ha hb hfin).2.1

public theorem fsub_exact_subnormal_relErr {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) (hfin : f64IsFinite (f64Sub a b) = true) :
    (f64ValRat (f64Sub a b) - (f64ValRat a - f64ValRat b)).abs ≤
      u64 * (f64ValRat a - f64ValRat b).abs := (fsub_props ha hb hfin).2.2

/-- Exact zero-cancellation characterization for IEEE-754 subtraction (`<= std3`):
for finite `a, b` with finite `f64Sub a b`,
`f64ValRat (f64Sub a b) = 0 ↔ f64ValRat a = f64ValRat b`.
(Direct corollary of Sterbenz/Hauser exact subnormal subtraction.) -/
public theorem fsub_eq_zero_iff_valRat_eq {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hfin : f64IsFinite (f64Sub a b) = true) :
    f64ValRat (f64Sub a b) = 0 ↔ f64ValRat a = f64ValRat b := by
  have herr := fsub_exact_subnormal_relErr ha hb hfin
  have hu_lt : u64 < 1 := by
    have hle : u64 ≤ 1 / 2 := by
      unfold u64; rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)
    grind
  constructor
  · intro hz
    rw [hz] at herr
    have hneg : (0 - (f64ValRat a - f64ValRat b)).abs = (f64ValRat a - f64ValRat b).abs := by
      rw [show (0 : Rat) - (f64ValRat a - f64ValRat b) = -(f64ValRat a - f64ValRat b) by grind,
        rat_abs_neg]
    rw [hneg] at herr
    have hnn := rat_abs_nonneg (f64ValRat a - f64ValRat b)
    by_cases heq : f64ValRat a = f64ValRat b
    · exact heq
    · exfalso
      have hpos : 0 < (f64ValRat a - f64ValRat b).abs := by
        rw [rat_abs_eq]; split <;> grind
      have hmul := rat_mul_pos (by grind : 0 < 1 - u64) hpos
      grind
  · intro heq
    rw [heq, show f64ValRat b - f64ValRat b = 0 by grind,
      show f64ValRat (f64Sub a b) - 0 = f64ValRat (f64Sub a b) by grind,
      show (0 : Rat).abs = 0 by decide] at herr
    rw [rat_abs_eq] at herr
    split at herr <;> grind

/-- **IEEE-754 Multiplication Properties (`<= std3`):** -/
public theorem fmul_props {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hfin : f64IsFinite (f64Mul a b) = true) :
    IsNearestF64 (f64ValRat a * f64ValRat b) (f64Mul a b) ∧
    MixedRnErr u64 eta64 (f64ValRat a * f64ValRat b) (f64ValRat (f64Mul a b)) := by
  have hfa : (unpackFloat .d a).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hfb : (unpackFloat .d b).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hva := unpacked_finite_val_eq a (unpackFloat .d a) rfl hfa
  have hvb := unpacked_finite_val_eq b (unpackFloat .d b) rfl hfb
  unfold f64Mul at hfin ⊢
  cases hua : unpackFloat .d a with
  | notANumber | infinity _ => rw [hua] at hfa; cases hfa
  | zero sa =>
    rw [hua] at hva; simp only [unpackedToRat?, Option.some.injEq] at hva
    cases hub : unpackFloat .d b with
    | notANumber | infinity _ => rw [hub] at hfb; cases hfb
    | zero sb | finite sb _ _ _ =>
      rw [hua, hub] at hfin; rw [show f64ValRat a * f64ValRat b = 0 by rw [← hva]; grind]
      unfold UnpackedFloat.mul at hfin ⊢
      have hz := (pack_zero_props (sa * sb)).2.1
      exact ⟨hz ▸ isNearestF64_exact hfin, hz ▸ mixedRnErr_exact 0⟩
  | finite sa ma ea hma =>
    cases hub : unpackFloat .d b with
    | notANumber | infinity _ => rw [hub] at hfb; cases hfb
    | zero sb =>
      rw [hua, hub] at hfin; rw [hub] at hvb; simp only [unpackedToRat?, Option.some.injEq] at hvb
      rw [show f64ValRat a * f64ValRat b = 0 by rw [← hvb]; grind]
      unfold UnpackedFloat.mul at hfin ⊢
      have hz := (pack_zero_props (sa * sb)).2.1
      exact ⟨hz ▸ isNearestF64_exact hfin, hz ▸ mixedRnErr_exact 0⟩
    | finite sb mb eb hmb =>
      rw [hua, hub] at hfin; rw [hua] at hva; rw [hub] at hvb
      simp only [unpackedToRat?, Option.some.injEq] at hva hvb
      have hbda := unpacked_bounds_of_unpack a sa ma ea hma hua
      have hbdb := unpacked_bounds_of_unpack b sb mb eb hmb hub
      have hle : ea + eb ≤ Format.binary64.targetExponent (totalExponent (ma * mb) (ea + eb)) := by
        rw [targetExponent_b64]
        rcases hbda with ⟨rfl, _⟩ | ⟨hma52, _, _, _⟩
        · rcases hbdb with ⟨rfl, _⟩ | ⟨hmb52, _, _, _⟩
          · omega
          · have hge := Nat.le_trans hmb52 (Nat.le_mul_of_pos_left mb hma)
            have := (Nat.le_log2 (Nat.ne_of_gt (Nat.mul_pos hma hmb))).mpr hge; omega
        · have hge := Nat.le_trans hma52 (Nat.le_mul_of_pos_right ma hmb)
          have := (Nat.le_log2 (Nat.ne_of_gt (Nat.mul_pos hma hmb))).mpr hge; omega
      have hprod : signRat (sa * sb) * (((ma * mb : Nat) : Rat) * pow2Z (ea + eb)) =
          f64ValRat a * f64ValRat b := by
        rw [← hva, ← hvb, signRat_mul, Rat.natCast_mul, pow2Z_add]; grind
      unfold UnpackedFloat.mul at hfin ⊢; rw [← hprod]
      exact ⟨roundWithAccuracy_isNearestF64 hle rfl hfin,
        roundWithAccuracy_mixedRnErr hle rfl hfin⟩

public theorem fmul_isNearestF64 {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) (hfin : f64IsFinite (f64Mul a b) = true) :
    IsNearestF64 (f64ValRat a * f64ValRat b) (f64Mul a b) := (fmul_props ha hb hfin).1

public theorem fmul_mixedRnErr {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) (hfin : f64IsFinite (f64Mul a b) = true) :
    MixedRnErr u64 eta64 (f64ValRat a * f64ValRat b) (f64ValRat (f64Mul a b)) :=
  (fmul_props ha hb hfin).2

/-- **IEEE-754 Fused Multiply-Add (`fma`) Properties (`<= std3`):**
For finite `a, b, c` with finite `f64Fma a b c`, proves `IsNearestF64` and `MixedRnErr` against
the exact rational value `f64ValRat a * f64ValRat b + f64ValRat c`. -/
public theorem ffma_props {a b c : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true) (hc : f64IsFinite c = true)
    (hfin : f64IsFinite (f64Fma a b c) = true) :
    IsNearestF64 (f64ValRat a * f64ValRat b + f64ValRat c) (f64Fma a b c) ∧
    MixedRnErr u64 eta64 (f64ValRat a * f64ValRat b + f64ValRat c) (f64ValRat (f64Fma a b c)) := by
  have hfa : (unpackFloat .d a).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hfb : (unpackFloat .d b).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hfc : (unpackFloat .d c).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hva := unpacked_finite_val_eq a (unpackFloat .d a) rfl hfa
  have hvb := unpacked_finite_val_eq b (unpackFloat .d b) rfl hfb
  have hvc := unpacked_finite_val_eq c (unpackFloat .d c) rfl hfc
  unfold f64Fma at hfin ⊢
  cases hua : unpackFloat .d a with
  | notANumber | infinity _ => rw [hua] at hfa; cases hfa
  | zero sa =>
    rw [hua] at hva; simp only [unpackedToRat?, Option.some.injEq] at hva
    cases hub : unpackFloat .d b with
    | notANumber | infinity _ => rw [hub] at hfb; cases hfb
    | zero sb | finite sb _ _ _ =>
      cases huc : unpackFloat .d c with
      | notANumber | infinity _ => rw [huc] at hfc; cases hfc
      | zero sc =>
        rw [hua, hub, huc] at hfin; rw [huc] at hvc
        simp only [unpackedToRat?, Option.some.injEq] at hvc
        rw [show f64ValRat a * f64ValRat b + f64ValRat c = 0 by rw [← hva, ← hvc]; grind]
        unfold UnpackedFloat.fma at hfin ⊢
        have hz := (pack_zero_props (if sa * sb == sc then sc else .positive)).2.1
        have hzero : packFloat .d (if sa * sb == sc then .zero sc else .zero .positive) =
            packFloat .d (.zero (if sa * sb == sc then sc else .positive)) := by
          split <;> rfl
        rw [hzero] at hfin ⊢
        exact ⟨hz ▸ isNearestF64_exact hfin, hz ▸ mixedRnErr_exact 0⟩
      | finite sc mc ec hmc =>
        rw [hua, hub, huc] at hfin
        have hpack : packFloat .d (UnpackedFloat.fma .binary64
            (.zero sa) (unpackFloat .d b) (.finite sc mc ec hmc)) =
            packFloat .d (unpackFloat .d c) := by rw [hub, huc]; rfl
        rw [← hub] at hfin ⊢; rw [hpack] at hfin ⊢
        have hv : f64ValRat (packFloat .d (unpackFloat .d c)) =
            f64ValRat a * f64ValRat b + f64ValRat c := by
          rw [(pack_unpack_props hc).2, ← hva]; grind
        exact ⟨hv ▸ isNearestF64_exact hfin, hv ▸ mixedRnErr_exact _⟩
  | finite sa ma ea hma =>
    cases hub : unpackFloat .d b with
    | notANumber | infinity _ => rw [hub] at hfb; cases hfb
    | zero sb =>
      rw [hub] at hvb; simp only [unpackedToRat?, Option.some.injEq] at hvb
      cases huc : unpackFloat .d c with
      | notANumber | infinity _ => rw [huc] at hfc; cases hfc
      | zero sc =>
        rw [hua, hub, huc] at hfin; rw [huc] at hvc
        simp only [unpackedToRat?, Option.some.injEq] at hvc
        rw [show f64ValRat a * f64ValRat b + f64ValRat c = 0 by rw [← hvb, ← hvc]; grind]
        unfold UnpackedFloat.fma at hfin ⊢
        have hz := (pack_zero_props (if sa * sb == sc then sc else .positive)).2.1
        have hzero : packFloat .d (if sa * sb == sc then .zero sc else .zero .positive) =
            packFloat .d (.zero (if sa * sb == sc then sc else .positive)) := by
          split <;> rfl
        rw [hzero] at hfin ⊢
        exact ⟨hz ▸ isNearestF64_exact hfin, hz ▸ mixedRnErr_exact 0⟩
      | finite sc mc ec hmc =>
        rw [hua, hub, huc] at hfin
        have hpack : packFloat .d (UnpackedFloat.fma .binary64
            (.finite sa ma ea hma) (.zero sb) (.finite sc mc ec hmc)) =
            packFloat .d (unpackFloat .d c) := by rw [huc]; rfl
        rw [hpack] at hfin ⊢
        have hv : f64ValRat (packFloat .d (unpackFloat .d c)) =
            f64ValRat a * f64ValRat b + f64ValRat c := by
          rw [(pack_unpack_props hc).2, ← hvb]; grind
        exact ⟨hv ▸ isNearestF64_exact hfin, hv ▸ mixedRnErr_exact _⟩
    | finite sb mb eb hmb =>
      cases huc : unpackFloat .d c with
      | notANumber | infinity _ => rw [huc] at hfc; cases hfc
      | zero sc =>
        rw [hua, hub, huc] at hfin; rw [hua] at hva; rw [hub] at hvb; rw [huc] at hvc
        simp only [unpackedToRat?, Option.some.injEq] at hva hvb hvc
        have hbda := unpacked_bounds_of_unpack a sa ma ea hma hua
        have hbdb := unpacked_bounds_of_unpack b sb mb eb hmb hub
        have hle : ea + eb ≤
            Format.binary64.targetExponent (totalExponent (ma * mb) (ea + eb)) := by
          rw [targetExponent_b64]
          rcases hbda with ⟨rfl, _⟩ | ⟨hma52, _, _, _⟩
          · rcases hbdb with ⟨rfl, _⟩ | ⟨hmb52, _, _, _⟩
            · omega
            · have hge := Nat.le_trans hmb52 (Nat.le_mul_of_pos_left mb hma)
              have := (Nat.le_log2 (Nat.ne_of_gt (Nat.mul_pos hma hmb))).mpr hge; omega
          · have hge := Nat.le_trans hma52 (Nat.le_mul_of_pos_right ma hmb)
            have := (Nat.le_log2 (Nat.ne_of_gt (Nat.mul_pos hma hmb))).mpr hge; omega
        have hprod : signRat (sa * sb) * (((ma * mb : Nat) : Rat) * pow2Z (ea + eb)) =
            f64ValRat a * f64ValRat b + f64ValRat c := by
          rw [← hva, ← hvb, ← hvc, signRat_mul, Rat.natCast_mul, pow2Z_add]; grind
        unfold UnpackedFloat.fma at hfin ⊢; rw [← hprod]
        exact ⟨roundWithAccuracy_isNearestF64 hle rfl hfin,
          roundWithAccuracy_mixedRnErr hle rfl hfin⟩
      | finite sc mc ec hmc =>
        rw [hua, hub, huc] at hfin; rw [hua] at hva; rw [hub] at hvb; rw [huc] at hvc
        simp only [unpackedToRat?, Option.some.injEq] at hva hvb hvc
        unfold UnpackedFloat.fma UnpackedFloat.decreaseExponent at hfin ⊢; dsimp only at hfin ⊢
        let se := min (ea + eb) ec
        let mant : Int :=
          (sa * sb).apply ((ma * mb) <<< (ea + eb - se).toNat) +
          sc.apply (mc <<< (ec - se).toNat)
        have hsum_eq : (mant : Rat) * pow2Z se = f64ValRat a * f64ValRat b + f64ValRat c := by
          dsimp only [mant]
          rw [Rat.intCast_add, signRat_apply, signRat_apply, ← hva, ← hvb, ← hvc]
          have h1 := shiftLeft_pow2Z (ma * mb) (ea + eb) se (by omega)
          have h2 := shiftLeft_pow2Z mc ec se (by omega)
          calc (signRat (sa * sb) * ((((ma * mb) <<< (ea + eb - se).toNat : Nat) : Rat)) +
                signRat sc * ((mc <<< (ec - se).toNat : Nat) : Rat)) * pow2Z se
              = signRat (sa * sb) *
                  ((((ma * mb) <<< (ea + eb - se).toNat : Nat) : Rat) * pow2Z se) +
                signRat sc * (((mc <<< (ec - se).toNat : Nat) : Rat) * pow2Z se) := by grind
            _ = signRat (sa * sb) * (((ma * mb : Nat) : Rat) * pow2Z (ea + eb)) +
                signRat sc * ((mc : Rat) * pow2Z ec) := by rw [h1, h2]
            _ = _ := by rw [signRat_mul, Rat.natCast_mul, pow2Z_add]; grind
        have ⟨h1, h2, _⟩ := normalize_props mant se .positive hfin
        rw [hsum_eq] at h1 h2; exact ⟨h1, h2⟩

public theorem ffma_isNearestF64 {a b c : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true) (hc : f64IsFinite c = true)
    (hfin : f64IsFinite (f64Fma a b c) = true) :
    IsNearestF64 (f64ValRat a * f64ValRat b + f64ValRat c) (f64Fma a b c) :=
  (ffma_props ha hb hc hfin).1

public theorem ffma_mixedRnErr {a b c : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true) (hc : f64IsFinite c = true)
    (hfin : f64IsFinite (f64Fma a b c) = true) :
    MixedRnErr u64 eta64 (f64ValRat a * f64ValRat b + f64ValRat c) (f64ValRat (f64Fma a b c)) :=
  (ffma_props ha hb hc hfin).2

/-- **IEEE-754 Division Properties (`<= std3`):** -/
public theorem fdiv_props {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true) (hb0 : f64ValRat b ≠ 0)
    (hfin : f64IsFinite (f64Div a b) = true) :
    IsNearestF64 (f64ValRat a / f64ValRat b) (f64Div a b) ∧
    MixedRnErr u64 eta64 (f64ValRat a / f64ValRat b) (f64ValRat (f64Div a b)) := by
  have hfa : (unpackFloat .d a).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hfb : (unpackFloat .d b).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hva := unpacked_finite_val_eq a (unpackFloat .d a) rfl hfa
  have hvb := unpacked_finite_val_eq b (unpackFloat .d b) rfl hfb
  unfold f64Div at hfin ⊢
  cases hub : unpackFloat .d b with
  | notANumber | infinity _ => rw [hub] at hfb; cases hfb
  | zero sb =>
    rw [hub] at hvb; simp only [unpackedToRat?, Option.some.injEq] at hvb
    exact absurd hvb.symm hb0
  | finite sb mb eb hmb =>
    rw [hub] at hvb; simp only [unpackedToRat?, Option.some.injEq] at hvb
    cases hua : unpackFloat .d a with
    | notANumber | infinity _ => rw [hua] at hfa; cases hfa
    | zero sa =>
      rw [hua] at hva; rw [hua, hub] at hfin; simp only [unpackedToRat?, Option.some.injEq] at hva
      unfold UnpackedFloat.div at hfin ⊢
      have hz := (pack_zero_props (sa / sb)).2.1
      rw [show f64ValRat a / f64ValRat b = 0 by rw [← hva]; grind]
      exact ⟨hz ▸ isNearestF64_exact hfin, hz ▸ mixedRnErr_exact 0⟩
    | finite sa ma ea hma =>
      rw [hua] at hva; rw [hua, hub] at hfin; simp only [unpackedToRat?, Option.some.injEq] at hva
      unfold UnpackedFloat.div UnpackedFloat.divCore at hfin ⊢
      dsimp only at hfin ⊢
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
          have hte_le_min : te ≤ -1074 := by rw [← hte_min]; exact Int.min_le_right _ _
          exact Int.le_trans hte_le_min (Int.le_max_right _ _)
        · have hte_bnd : te ≤ (ma.log2 : Int) - (mb.log2 : Int) + ea - eb - 53 := by
            have h1 := Int.min_le_right (ea - eb)
              (Format.binary64.targetExponent (totalExponent ma ea - totalExponent mb eb))
            have hte_eq : Format.binary64.targetExponent
                (totalExponent ma ea - totalExponent mb eb) =
                (ma.log2 : Int) - (mb.log2 : Int) + ea - eb - 53 := by
              dsimp only [Format.targetExponent, totalExponent, Format.minExponent,
                Format.mantissaBits, Format.binary64] at hsub ⊢; omega
            exact Int.le_trans h1 (Int.le_of_eq hte_eq)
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
          have hq_pos := Nat.lt_of_lt_of_le (Nat.two_pow_pos 52) hq_ge
          have := (Nat.le_log2 (Nat.ne_of_gt hq_pos)).mpr hq_ge; omega
      let x : Rat := ((ma : Rat) * pow2Z ea) / ((mb : Rat) * pow2Z eb)
      have hmb_pos : (0 : Rat) < (mb : Rat) := Rat.natCast_pos.mpr hmb
      have hdiv_pow : pow2Z ea / pow2Z eb = pow2Z (ea - eb) := by
        have : pow2Z ea = pow2Z (ea - eb) * pow2Z eb := by rw [← pow2Z_add]; congr 1; omega
        have := pow2Z_pos eb; grind
      have hx_eq : x = ((m : Rat) / (mb : Rat)) * pow2Z te := by
        dsimp only [x, m]; rw [Nat.shiftLeft_eq, Rat.natCast_mul, ← pow2Z_ofNat_eq sh]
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
            have := (rat_div_le_iff hmb_pos).mpr (by rw [Rat.one_mul]; exact Rat.le_of_lt hlt_r)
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
        have : signRat sb ≠ 0 := by cases sb <;> decide
        have := rat_mul_pos hmb_pos (pow2Z_pos eb); grind
      rw [← hquot]
      exact ⟨roundWithAccuracy_isNearestF64 hte_le hbr hfin,
        roundWithAccuracy_mixedRnErr hte_le hbr hfin⟩

public theorem fdiv_isNearestF64 {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) (hb0 : f64ValRat b ≠ 0) (hfin : f64IsFinite (f64Div a b) = true) :
    IsNearestF64 (f64ValRat a / f64ValRat b) (f64Div a b) := (fdiv_props ha hb hb0 hfin).1

public theorem fdiv_mixedRnErr {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) (hb0 : f64ValRat b ≠ 0) (hfin : f64IsFinite (f64Div a b) = true) :
    MixedRnErr u64 eta64 (f64ValRat a / f64ValRat b) (f64ValRat (f64Div a b)) :=
  (fdiv_props ha hb hb0 hfin).2

/-- **IEEE-754 `uitofp` & `sitofp` Properties (`<= std3`):** -/
public theorem ofInt_props (z : Int) (hfin : f64IsFinite (f64OfInt z) = true) :
    IsNearestF64 (z : Rat) (f64OfInt z) ∧
    MixedRnErr u64 eta64 (z : Rat) (f64ValRat (f64OfInt z)) := by
  have ⟨h1, h2, _⟩ := normalize_props z 0 .positive hfin
  rw [pow2Z_zero, Rat.mul_one] at h1 h2; exact ⟨h1, h2⟩

public theorem uitofp_isNearestF64 {n : Nat} (a : BitVec n)
    (hfin : f64IsFinite (f64OfInt a.toNat) = true) :
    IsNearestF64 (a.toNat : Rat) (f64OfInt a.toNat) := (ofInt_props (a.toNat : Int) hfin).1

public theorem uitofp_mixedRnErr {n : Nat} (a : BitVec n)
    (hfin : f64IsFinite (f64OfInt a.toNat) = true) :
    MixedRnErr u64 eta64 (a.toNat : Rat) (f64ValRat (f64OfInt a.toNat)) :=
  (ofInt_props (a.toNat : Int) hfin).2

/-- Exactness of `(f64)k` for every `k < 2 ^ 53`. -/
public theorem uitofp64_exact_lt_2_53 (k : Nat) (hk : k < 2 ^ 53) :
    f64IsFinite (f64OfInt (k : Int)) = true ∧ f64ValRat (f64OfInt (k : Int)) = (k : Rat) := by
  unfold f64OfInt UnpackedFloat.ofInt UnpackedFloat.normalize
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · rw [show compare ((0 : Nat) : Int) 0 = .eq from rfl]
    exact ⟨(pack_zero_props .positive).1, (pack_zero_props .positive).2.1⟩
  · rw [show compare (k : Int) 0 = .gt by
      simp [Ord.compare, compareOfLessAndEq, show ¬((k : Int) < 0) by omega,
        show k ≠ 0 by omega]]
    have hlog : k.log2 ≤ 52 := by have := (Nat.log2_lt (Nat.ne_of_gt hpos)).mpr hk; omega
    let sh := 52 - k.log2; let m' := k * 2 ^ sh; let e' : Int := -(sh : Int)
    have hte0 : Format.binary64.targetExponent (totalExponent k 0) = e' := by
      rw [targetExponent_b64]; dsimp only [e', sh]; omega
    have hm'_pos : 0 < m' := Nat.mul_pos hpos (Nat.two_pow_pos sh)
    have hlog' : m'.log2 = 52 := by rw [log2_mul_two_pow hpos sh]; dsimp only [sh]; omega
    have hte' : Format.binary64.targetExponent (totalExponent m' e') = e' := by
      rw [targetExponent_b64, hlog']; dsimp only [e', sh]; omega
    have hround :
        UnpackedFloat.round .binary64 .positive k 0 = .finite .positive m' e' hm'_pos := by
      dsimp only [UnpackedFloat.round, UnpackedFloat.decreaseExponent]; rw [hte0]
      rw [show (0 - e').toNat = sh by dsimp only [e']; omega, Nat.shiftLeft_eq,
        show (0 : Int) - (sh : Int) = e' by dsimp only [e']; omega]
      unfold UnpackedFloat.roundWithAccuracy
      have hst : UnpackedFloat.shiftToTargetExponent .binary64 m' e' .exact =
          (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy m' .exact, e') := by
        dsimp only [UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent]
        rw [hte', Int.sub_self, Int.toNat_zero, Int.ofNat_zero, Int.add_zero]; rfl
      rw [hst]; dsimp only
      have hrm :
          (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy m' .exact).roundedMantissa =
          m' := rfl
      rw [hrm, hst]; dsimp only [UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy]
      simp only [Nat.ne_of_gt hm'_pos, ↓reduceDIte]
    have hto : (k : Int).toNat = k := rfl; rw [hto, hround]
    have hm'_ge : 2 ^ 52 ≤ m' := (Nat.le_log2 (Nat.ne_of_gt hm'_pos)).mp (by omega)
    have hm'_lt : m' < 2 ^ 53 := (Nat.log2_lt (Nat.ne_of_gt hm'_pos)).mp (by omega)
    have hfin := pack_canonical_isFinite .positive m' e' hm'_pos
      (Or.inr ⟨hm'_ge, hm'_lt, by dsimp only [e', sh]; omega, by dsimp only [e', sh]; omega⟩)
    have hval := (pack_canonical_fields .positive m' e' hm'_pos
      (Or.inr ⟨hm'_ge, hm'_lt, by dsimp only [e', sh]; omega⟩) hfin).1
    refine ⟨hfin, ?_⟩
    rw [hval]; dsimp only [signRat, m', e']; rw [Rat.natCast_mul, ← pow2Z_ofNat_eq sh]
    have h1 : pow2Z (sh : Int) * pow2Z (-(sh : Int)) = 1 := by
      rw [← pow2Z_add, Int.add_right_neg, pow2Z_zero]
    calc 1 * ((k : Rat) * pow2Z (sh : Int)) * pow2Z (-(sh : Int))
        = (k : Rat) * (pow2Z (sh : Int) * pow2Z (-(sh : Int))) := by grind
      _ = (k : Rat) := by rw [h1]; grind

/-! ### Zero-`Real` Exact Rational Square-Root Bracketing (`sqrt_bracket_rat`) -/

/-- Squared rational bracket predicate matching `UnpackedFloat.sqrtCore` (zero `Real`!). -/
@[expose] public def SqAccBracket (k : Nat) (e : Int)
    (acc : UnpackedFloat.Accuracy) (y : Rat) : Prop :=
  match acc with
  | .exact => y = ratSq ((k : Rat) * pow2Z e)
  | .inexact .lt =>
      ratSq ((k : Rat) * pow2Z e) < y ∧ y < ratSq (((k : Rat) + 1 / 2) * pow2Z e)
  | .inexact .eq => y = ratSq (((k : Rat) + 1 / 2) * pow2Z e)
  | .inexact .gt =>
      ratSq (((k : Rat) + 1 / 2) * pow2Z e) < y ∧ y < ratSq (((k : Rat) + 1) * pow2Z e)

private theorem ratSq_lt_of_nonneg_lt {a b : Rat} (ha : 0 ≤ a) (hab : a < b) :
    ratSq a < ratSq b := by
  unfold ratSq; have := rat_mul_pos (by grind : 0 < b - a) (by grind : 0 < b + a); grind

theorem SqAccBracket_bounds {k : Nat} {e : Int} {acc : UnpackedFloat.Accuracy} {y : Rat}
    (h : SqAccBracket k e acc y) :
    ratSq ((k : Rat) * pow2Z e) ≤ y ∧ y ≤ ratSq (((k : Rat) + 1) * pow2Z e) := by
  have hp := pow2Z_pos e; have hk := Rat.natCast_nonneg (a := k)
  have h1 := ratSq_lt_of_nonneg_lt (Rat.mul_nonneg hk (Rat.le_of_lt hp))
    (show (k : Rat) * pow2Z e < ((k : Rat) + 1 / 2) * pow2Z e by grind)
  have h2 := ratSq_lt_of_nonneg_lt (Rat.mul_nonneg (by grind) (Rat.le_of_lt hp))
    (show ((k : Rat) + 1 / 2) * pow2Z e < ((k : Rat) + 1) * pow2Z e by grind)
  cases acc with
  | exact => unfold SqAccBracket at h; grind
  | inexact o => cases o <;> unfold SqAccBracket at h <;> grind

theorem SqAccBracket_shiftRightOne (em : UnpackedFloat.ExtendedMantissa) (e : Int) (y : Rat)
    (h : SqAccBracket em.mantissa e em.accuracy y) :
    SqAccBracket em.shiftRightOne.mantissa (e + 1) em.shiftRightOne.accuracy y := by
  rcases em with ⟨m, rb, sb⟩
  let q : Rat := ((m / 2 : Nat) : Rat)
  have hp := pow2Z_pos e; have hq_nn : 0 ≤ q := Rat.natCast_nonneg
  have hq : (m : Rat) = 2 * q + ((m % 2 : Nat) : Rat) := by
    conv => lhs; rw [show m = 2 * (m / 2) + m % 2 by omega]
    rw [Rat.natCast_add, Rat.natCast_mul]; rfl
  unfold UnpackedFloat.ExtendedMantissa.shiftRightOne
  rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with hr0 | hr1
  · have hrb : (m % 2 != 0) = false := by simp [hr0]
    have hmq : (m : Rat) = 2 * q := by rw [hq, hr0]; grind
    have hlt1 := ratSq_lt_of_nonneg_lt (Rat.mul_nonneg (by grind) (Rat.le_of_lt hp))
      (show (2 * q) * pow2Z e < (2 * q + 1 / 2) * pow2Z e by grind)
    have hlt2 := ratSq_lt_of_nonneg_lt (Rat.mul_nonneg (by grind) (Rat.le_of_lt hp))
      (show (2 * q + 1 / 2) * pow2Z e < (2 * q + 1) * pow2Z e by grind)
    have he1 : q * (2 * pow2Z e) = (2 * q) * pow2Z e := by grind
    have he2 : (q + 1 / 2) * (2 * pow2Z e) = (2 * q + 1) * pow2Z e := by grind
    cases rb <;> cases sb <;>
      (simp [UnpackedFloat.ExtendedMantissa.accuracy, SqAccBracket, hrb, pow2Z_add_one] at h ⊢
       rw [hmq] at h; rw [show ((m / 2 : Nat) : Rat) = q from rfl]
       rw [he1]; (try rw [he2]); grind)
  · have hrb : (m % 2 != 0) = true := by simp [hr1]
    have hmq : (m : Rat) = 2 * q + 1 := by rw [hq, hr1]; grind
    have hlt1 := ratSq_lt_of_nonneg_lt (Rat.mul_nonneg (by grind) (Rat.le_of_lt hp))
      (show (2 * q + 1) * pow2Z e < (2 * q + 3 / 2) * pow2Z e by grind)
    have hlt2 := ratSq_lt_of_nonneg_lt (Rat.mul_nonneg (by grind) (Rat.le_of_lt hp))
      (show (2 * q + 3 / 2) * pow2Z e < (2 * q + 2) * pow2Z e by grind)
    have he1 : (q + 1 / 2) * (2 * pow2Z e) = (2 * q + 1) * pow2Z e := by grind
    have he2 : (q + 1) * (2 * pow2Z e) = (2 * q + 2) * pow2Z e := by grind
    have he3 : (2 * q + 1 + 1 / 2) = 2 * q + 3 / 2 := by grind
    have he4 : (2 * q + 1 + 1) = 2 * q + 2 := by grind
    cases rb <;> cases sb <;>
      (simp [UnpackedFloat.ExtendedMantissa.accuracy, SqAccBracket, hrb, pow2Z_add_one] at h ⊢
       rw [hmq] at h; (try rw [he3] at h); (try rw [he4] at h)
       rw [show ((m / 2 : Nat) : Rat) = q from rfl]; rw [he1]; (try rw [he2]); grind)

theorem SqAccBracket_shiftRight (em : UnpackedFloat.ExtendedMantissa) (e : Int) (y : Rat)
    (h : SqAccBracket em.mantissa e em.accuracy y) :
    ∀ k : Nat, SqAccBracket (em >>> k).mantissa (e + k) (em >>> k).accuracy y
  | 0 => by rw [Int.ofNat_zero, Int.add_zero]; exact h
  | k + 1 => by
    have hstep :=
      SqAccBracket_shiftRightOne (em >>> k) (e + k) y (SqAccBracket_shiftRight em e y h k)
    rwa [show (e + (k : Int)) + 1 = e + ((k + 1 : Nat) : Int) by omega] at hstep

/-- **Zero-`Real` Square-Root Outward Bracketing Theorem (`<= std3`):**
For ANY finite `x ≥ 0` and finite `r = f64Sqrt x`: `0 ≤ f64ValRat r`,
`ratSq (f64ValRat (f64NextDn r)) ≤ f64ValRat x` (when finite & `≥ 0`), and
`f64ValRat x ≤ ratSq (f64ValRat (f64NextUp r))` (when finite). -/
public theorem sqrt_bracket_rat {x : BitVec 64}
    (hxFin : f64IsFinite x = true) (hxNN : 0 ≤ f64ValRat x)
    (hrFin : f64IsFinite (f64Sqrt x) = true) :
    0 ≤ f64ValRat (f64Sqrt x) ∧
    (f64IsFinite (f64NextDn (f64Sqrt x)) = true → 0 ≤ f64ValRat (f64NextDn (f64Sqrt x)) →
      ratSq (f64ValRat (f64NextDn (f64Sqrt x))) ≤ f64ValRat x) ∧
    (f64IsFinite (f64NextUp (f64Sqrt x)) = true →
      f64ValRat x ≤ ratSq (f64ValRat (f64NextUp (f64Sqrt x)))) := by
  have hfx : (unpackFloat .d x).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hvx := unpacked_finite_val_eq x (unpackFloat .d x) rfl hfx
  unfold f64Sqrt at hrFin ⊢
  cases hux : unpackFloat .d x with
  | notANumber | infinity _ => rw [hux] at hfx; cases hfx
  | zero sx =>
    rw [hux] at hvx hrFin; simp only [unpackedToRat?, Option.some.injEq] at hvx
    unfold UnpackedFloat.sqrt at hrFin ⊢
    have hr0 := (pack_zero_props sx).2.1; rw [← hvx]
    refine ⟨by rw [hr0]; decide, fun hdnFin hdnNN => ?_, fun _ => ratSq_nonneg _⟩
    have hlt := f64NextDn_lt_valRat hrFin hdnFin; rw [hr0] at hlt; grind
  | finite sx m e hm =>
    rw [hux] at hvx hrFin; simp only [unpackedToRat?, Option.some.injEq] at hvx
    cases sx with
    | negative =>
      have := rat_mul_pos (Rat.natCast_pos.mpr hm) (pow2Z_pos e)
      rw [← hvx] at hxNN; unfold signRat at hxNN; grind
    | positive =>
      unfold UnpackedFloat.sqrt UnpackedFloat.sqrtCore at hrFin ⊢
      dsimp only at hrFin ⊢
      let te := min (e.ediv 2)
        (Format.binary64.targetExponent ((totalExponent m e + 1).ediv 2))
      let sh := (e - 2 * te).toNat; let m' := m <<< sh
      let root := Nat.sqrt m'; let rem := m' - root * root
      let acc : UnpackedFloat.Accuracy :=
        if rem = 0 then .exact else .inexact (if rem ≤ root then .lt else .gt)
      have h2te_le : 2 * te ≤ e := by
        have h1 : te ≤ e / 2 := Int.min_le_left _ _
        have h2 := Int.mul_ediv_add_emod e 2
        have h3 := Int.emod_nonneg e (by decide : (2 : Int) ≠ 0); omega
      have hte_le : te ≤ Format.binary64.targetExponent (totalExponent root te) := by
        rw [targetExponent_b64]
        by_cases hsub : (totalExponent m e + 1).ediv 2 - 53 < -1074
        · have hte_min :
              Format.binary64.targetExponent ((totalExponent m e + 1).ediv 2) = -1074 := by
            dsimp only [Format.targetExponent, Format.minExponent, Format.mantissaBits,
              Format.binary64]; omega
          have hte_le_min : te ≤ -1074 := by rw [← hte_min]; exact Int.min_le_right _ _
          exact Int.le_trans hte_le_min (Int.le_max_right _ _)
        · have hte_bnd : 2 * te ≤ (m.log2 : Int) + e - 104 := by
            have h1 : te ≤ (totalExponent m e + 1).ediv 2 - 53 := by
              have hle1 := Int.min_le_right (e.ediv 2)
                (Format.binary64.targetExponent ((totalExponent m e + 1).ediv 2))
              have hte_eq : Format.binary64.targetExponent ((totalExponent m e + 1).ediv 2) =
                  (totalExponent m e + 1).ediv 2 - 53 := by
                dsimp only [Format.targetExponent, Format.minExponent, Format.mantissaBits,
                  Format.binary64]; omega
              exact Int.le_trans hle1 (Int.le_of_eq hte_eq)
            have hdiv := Int.mul_ediv_add_emod (totalExponent m e + 1) 2
            have hmod := Int.emod_nonneg (totalExponent m e + 1) (by decide : (2 : Int) ≠ 0)
            dsimp only [totalExponent] at h1 hdiv hmod
            change te ≤ (↑m.log2 + 1 + e + 1) / 2 - 53 at h1; omega
          have hm'_ge : 2 ^ 104 ≤ m' := by
            have hp := Nat.pow_le_pow_right (n := 2) (by omega)
              (show 104 ≤ m.log2 + sh by dsimp only [sh]; omega)
            have hmul : 2 ^ (m.log2 + sh) ≤ m * 2 ^ sh := by
              rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ (Nat.log2_self_le (Nat.ne_of_gt hm))
            have hm'_eq : m' = m * 2 ^ sh := Nat.shiftLeft_eq _ _; omega
          have hroot_ge : 2 ^ 52 ≤ root := by
            by_cases hlt : root < 2 ^ 52
            · exfalso; have hsq : m' < (root + 1) * (root + 1) := Nat.lt_succ_sqrt m'
              have hmul := Nat.mul_le_mul
                (show root + 1 ≤ 2 ^ 52 by omega) (show root + 1 ≤ 2 ^ 52 by omega)
              have h104 : 2 ^ 52 * 2 ^ 52 = 2 ^ 104 := by rw [← Nat.pow_add]
              omega
            · omega
          have hr_pos := Nat.lt_of_lt_of_le (Nat.two_pow_pos 52) hroot_ge
          have := (Nat.le_log2 (Nat.ne_of_gt hr_pos)).mpr hroot_ge; omega
      have hx_eq : f64ValRat x = (m' : Rat) * ratSq (pow2Z te) := by
        rw [← hvx]; unfold signRat; dsimp only [m']
        rw [Nat.shiftLeft_eq, Rat.natCast_mul, ← pow2Z_ofNat_eq sh]
        have hpe : pow2Z e = pow2Z (sh : Int) * ratSq (pow2Z te) := by
          unfold ratSq; rw [← pow2Z_add, ← pow2Z_add]; congr 1; dsimp only [sh]; omega
        rw [hpe]; grind
      have hsqbr : SqAccBracket root te acc (f64ValRat x) := by
        rw [hx_eq]
        have hle_sq : root * root ≤ m' := Nat.sqrt_le m'
        have hlt_sq : m' < (root + 1) * (root + 1) := Nat.lt_succ_sqrt m'
        have hm'_eq : (m' : Rat) = (root : Rat) * (root : Rat) + (rem : Rat) := by
          conv => lhs; rw [show m' = root * root + rem by dsimp only [rem]; omega]
          rw [Rat.natCast_add, Rat.natCast_mul]
        have hp2 : 0 < ratSq (pow2Z te) := rat_mul_pos (pow2Z_pos te) (pow2Z_pos te)
        dsimp only [acc]; by_cases hr0 : rem = 0
        · simp only [hr0, ↓reduceIte, SqAccBracket]; unfold ratSq; rw [hm'_eq, hr0]; simp; grind
        · simp only [hr0, ↓reduceIte]; by_cases hle_r : rem ≤ root
          · simp only [hle_r, ↓reduceIte, SqAccBracket]; unfold ratSq
            have hrp : (0 : Rat) < (rem : Rat) := Rat.natCast_pos.mpr (by omega)
            have hrl := Rat.natCast_le_natCast.mpr hle_r
            have := rat_mul_pos hrp hp2
            have := rat_mul_pos (by grind : 0 < (root : Rat) + (1 : Rat) / 4 - (rem : Rat)) hp2
            rw [hm'_eq]; unfold ratSq at *; grind
          · simp only [hle_r, ↓reduceIte, SqAccBracket]; unfold ratSq
            have hge_r : (root : Rat) + 1 ≤ (rem : Rat) := by
              have := Rat.natCast_le_natCast.mpr (show root + 1 ≤ rem by omega)
              rwa [Rat.natCast_add] at this
            have hlt_r : (m' : Rat) < ((root : Rat) + 1) * ((root : Rat) + 1) := by
              have := Rat.natCast_lt_natCast.mpr hlt_sq
              rwa [Rat.natCast_mul, Rat.natCast_add] at this
            have := rat_mul_pos (by grind : 0 < (rem : Rat) - ((root : Rat) + (1 : Rat) / 4)) hp2
            have := rat_mul_pos
              (by grind : 0 < ((root : Rat) + 1) * ((root : Rat) + 1) - (m' : Rat)) hp2
            unfold ratSq at *; constructor
            · rw [hm'_eq]; grind
            · grind
      let p1 := UnpackedFloat.shiftToTargetExponent .binary64 root te acc
      let r := packFloat .d (UnpackedFloat.roundWithAccuracy .binary64 .positive root te acc)
      have ⟨_, hm_lt53, hm_ge52, hr_val, hr_sign, hulp_lt, hulp_carry⟩ :=
        roundWithAccuracy_spec .positive root te acc hte_le hrFin
      change p1.1.mantissa < 2 ^ 53 at hm_lt53
      change p1.2 > -1074 → 2 ^ 52 ≤ p1.1.mantissa at hm_ge52
      change p1.1.roundedMantissa < 2 ^ 53 → f64UlpRat r = pow2Z p1.2 at hulp_lt
      change p1.1.roundedMantissa = 2 ^ 53 →
        f64UlpRat r = pow2Z (p1.2 + 1) ∧ 1 < f64Exp r ∧ f64Mant r = 0 at hulp_carry
      have hsqbr1 : SqAccBracket p1.1.mantissa p1.2 p1.1.accuracy (f64ValRat x) := by
        dsimp only [p1, UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent]
        have h0 := SqAccBracket_shiftRight
          (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy root acc) te (f64ValRat x)
          (by rw [ofMantissaAndAccuracy_mant, ofMantissaAndAccuracy_acc]; exact hsqbr)
        exact h0 _
      have ⟨hlo_sq, hhi_sq⟩ := SqAccBracket_bounds hsqbr1
      have hr_sign_f : f64Sign r = false := hr_sign
      have hr_eq : f64ValRat r = (p1.1.roundedMantissa : Rat) * pow2Z p1.2 := by
        rw [hr_val]; unfold signRat; grind
      have hr_nn : 0 ≤ f64ValRat r := by
        rw [hr_eq]; exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (pow2Z_pos p1.2))
      have hrm_cases : p1.1.roundedMantissa = p1.1.mantissa ∨
          p1.1.roundedMantissa = p1.1.mantissa + 1 := by
        unfold UnpackedFloat.ExtendedMantissa.roundedMantissa
        cases p1.1.accuracy with
        | exact => left; rfl
        | inexact o =>
          cases o with
          | lt => left; rfl
          | gt => right; rfl
          | eq =>
            unfold UnpackedFloat.Accuracy.roundToNearestEven
            rcases (show p1.1.mantissa % 2 = 0 ∨ p1.1.mantissa % 2 = 1 by omega) with h0 | h1
            · left; rw [h0, Nat.add_zero]
            · right; rw [h1]
      refine ⟨hr_nn, fun hdnFin hdnNN => ?_, fun hupFin => ?_⟩
      · rcases hrm_cases with hsame | hinc
        · have hlt := f64NextDn_lt_valRat hrFin hdnFin; rw [hr_eq, hsame] at hlt
          have := ratSq_lt_of_nonneg_lt hdnNN hlt; grind
        · have hr_nz : r ≠ 0#64 := fun h0 => by
            rw [h0, f64ValRat_zero] at hr_eq
            have := rat_mul_pos (Rat.natCast_pos.mpr (show 0 < p1.1.roundedMantissa by omega))
              (pow2Z_pos p1.2); grind
          have hdn_eq := f64ValRat_nextDn_pos hr_sign_f hrFin hr_nz
          have hdn_le : f64ValRat (f64NextDn r) ≤ (p1.1.mantissa : Rat) * pow2Z p1.2 := by
            by_cases hcarry : p1.1.roundedMantissa = 2 ^ 53
            · obtain ⟨hulp, hexp1, hman0⟩ := hulp_carry hcarry
              rw [hdn_eq]; simp only [hexp1, hman0, and_self, ↓reduceIte, hulp, hr_eq, hinc,
                pow2Z_add_one, Rat.natCast_add]; grind
            · have hulp := hulp_lt (by omega)
              have hnot_pow2 : ¬(1 < f64Exp r ∧ f64Mant r = 0) := fun ⟨hexp1, hman0⟩ => by
                have hne0 : (f64Exp r == 0) = false := by simp [beq_eq_false_iff_ne]; omega
                have hup : pow2Z ((f64Exp r : Int) - 1075) = pow2Z p1.2 := by
                  unfold f64UlpRat at hulp; simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hulp
                  exact hulp
                have hp_gt : p1.2 > -1074 := by
                  by_cases hgt : p1.2 > -1074
                  · exact hgt
                  · exfalso
                    have h1 := pow2Z_le_of_le (show p1.2 ≤ -1074 by omega)
                    have h2 := pow2Z_le_of_le
                      (show (-1073 : Int) ≤ (f64Exp r : Int) - 1075 by omega)
                    have h3 : pow2Z (-1073) = 2 * pow2Z (-1074) := by
                      rw [show (-1073 : Int) = -1074 + 1 by omega, pow2Z_add_one]
                    have := pow2Z_pos (-1074); grind
                have hm52 := hm_ge52 hp_gt
                have hval_r : f64ValRat r = ((2 ^ 52 : Nat) : Rat) * pow2Z p1.2 := by
                  unfold f64ValRat f64MagRat
                  simp only [hr_sign_f, hne0, hman0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                  rw [hup]
                have hge52 : ((2 ^ 52 : Nat) : Rat) + 1 ≤ (p1.1.roundedMantissa : Rat) := by
                  have := Rat.natCast_le_natCast.mpr
                    (show 2 ^ 52 + 1 ≤ p1.1.roundedMantissa by omega)
                  rwa [Rat.natCast_add] at this
                have := pow2Z_pos p1.2; rw [hval_r] at hr_eq
                have := rat_mul_pos
                  (by grind : 0 < (p1.1.roundedMantissa : Rat) - ((2 ^ 52 : Nat) : Rat))
                  (pow2Z_pos p1.2); grind
              rw [hdn_eq, hulp, hr_eq, hinc, Rat.natCast_add]
              simp only [hnot_pow2, ↓reduceIte]; grind
          change 0 ≤ f64ValRat (f64NextDn r) at hdnNN
          have hsq : ratSq (f64ValRat (f64NextDn r)) ≤
              ratSq ((p1.1.mantissa : Rat) * pow2Z p1.2) := rat_sq_le_sq_of_abs_le (by
            rw [rat_abs_eq, rat_abs_eq]
            simp only [hdnNN, Rat.mul_nonneg (Rat.natCast_nonneg (a := p1.1.mantissa))
              (Rat.le_of_lt (pow2Z_pos p1.2)), ↓reduceIte]
            exact hdn_le)
          grind
      · rcases hrm_cases with hsame | hinc
        · rw [f64ValRat_nextUp_nonneg hr_sign_f hrFin hupFin, hulp_lt (by omega), hr_eq, hsame,
            show (p1.1.mantissa : Rat) * pow2Z p1.2 + pow2Z p1.2 =
              ((p1.1.mantissa : Rat) + 1) * pow2Z p1.2 by grind]
          exact hhi_sq
        · have hlt := f64ValRat_lt_nextUp hrFin hupFin; rw [hr_eq, hinc, Rat.natCast_add] at hlt
          have hnn : 0 ≤ ((p1.1.mantissa : Rat) + 1) * pow2Z p1.2 :=
            Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := p1.1.mantissa); grind)
              (Rat.le_of_lt (pow2Z_pos p1.2))
          have := ratSq_lt_of_nonneg_lt hnn hlt; grind

/-! ## 3. Rump / Jeannerod-Rump Dot-Product & Primal-Residual Enclosures -/

/-- Exact Bernoulli lower bound over `Rat`: for `0 ≤ u ≤ 1`, `1 - d * u ≤ (1 - u)^d`. -/
public theorem one_sub_mul_le_pow {u : Rat} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∀ d : Nat, 1 - (d : Rat) * u ≤ ratPow (1 - u) d
  | 0 => by rw [ratPow_zero]; change 1 - (0 : Rat) * u ≤ 1; grind
  | d + 1 => by
    rw [ratPow_succ, Rat.natCast_add]
    have ih := one_sub_mul_le_pow hu0 hu1 d
    have hm := Rat.mul_le_mul_of_nonneg_left ih (by grind : 0 ≤ 1 - u)
    have hsq : 0 ≤ (d : Rat) * ratSq u :=
      Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg u)
    unfold ratSq at hsq; grind

public theorem ratPow_mono_of_ge_one {q : Rat} (hq : 1 ≤ q) {a b : Nat} (hab : a ≤ b) :
    ratPow q a ≤ ratPow q b := by
  induction hab with
  | refl => exact Rat.le_refl
  | @step m _ ih =>
    rw [ratPow_succ]
    have hnn := ratPow_nonneg (by grind : 0 ≤ q) m
    have hm := Rat.mul_le_mul_of_nonneg_right hq hnn
    have h1 : 1 * ratPow q m = ratPow q m := by grind
    rw [h1] at hm; exact Rat.le_trans ih hm

public theorem ratPow_antitone_le {q : Rat} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {a b : Nat}
    (hab : a ≤ b) : ratPow q b ≤ ratPow q a := by
  induction hab with
  | refl => exact Rat.le_refl
  | @step m _ ih => exact Rat.le_trans (ratPow_antitone hq0 hq1 m) ih

/-- Binary addition-tree combination step for pure relative-error (`u`, zero `eta`) rounding:
combines two sub-accumulators of depths `dL`, `dR` into depth `max dL dR + 1`. -/
public theorem pureRelAdd_combine {u sL sR E_L E_R A_L A_R s : Rat} {dL dR : Nat}
    (hu : 0 ≤ u) (hAL : 0 ≤ A_L) (hAR : 0 ≤ A_R)
    (hEL : E_L.abs ≤ A_L) (hER : E_R.abs ≤ A_R)
    (hL : (sL - E_L).abs ≤ (ratPow (1 + u) dL - 1) * A_L)
    (hR : (sR - E_R).abs ≤ (ratPow (1 + u) dR - 1) * A_R)
    (hadd : (s - (sL + sR)).abs ≤ u * (sL + sR).abs) :
    (s - (E_L + E_R)).abs ≤ (ratPow (1 + u) (max dL dR + 1) - 1) * (A_L + A_R) := by
  let d := max dL dR
  have hpL := ratPow_mono_of_ge_one (by grind : 1 ≤ 1 + u) (Nat.le_max_left dL dR)
  have hpR := ratPow_mono_of_ge_one (by grind : 1 ≤ 1 + u) (Nat.le_max_right dL dR)
  have hL' : (sL - E_L).abs ≤ (ratPow (1 + u) d - 1) * A_L :=
    Rat.le_trans hL (Rat.mul_le_mul_of_nonneg_right (by grind) hAL)
  have hR' : (sR - E_R).abs ≤ (ratPow (1 + u) d - 1) * A_R :=
    Rat.le_trans hR (Rat.mul_le_mul_of_nonneg_right (by grind) hAR)
  have hsL : sL.abs ≤ ratPow (1 + u) d * A_L := by
    have h1 := rat_abs_add_le (sL - E_L) E_L; rw [show sL - E_L + E_L = sL by grind] at h1; grind
  have hsR : sR.abs ≤ ratPow (1 + u) d * A_R := by
    have h1 := rat_abs_add_le (sR - E_R) E_R; rw [show sR - E_R + E_R = sR by grind] at h1; grind
  have hsum : (sL + sR).abs ≤ ratPow (1 + u) d * (A_L + A_R) := by
    have h1 := rat_abs_add_le sL sR; grind
  have htri : (s - (E_L + E_R)).abs ≤ (s - (sL + sR)).abs + (sL - E_L).abs + (sR - E_R).abs := by
    have h1 := rat_abs_add_le (s - (sL + sR)) ((sL - E_L) + (sR - E_R))
    have h2 := rat_abs_add_le (sL - E_L) (sR - E_R)
    rw [show s - (sL + sR) + (sL - E_L + (sR - E_R)) = s - (E_L + E_R) by grind] at h1; grind
  have hu_sum := Rat.mul_le_mul_of_nonneg_left hsum hu
  rw [show max dL dR + 1 = d + 1 from rfl, ratPow_succ]; grind

/-- Binary addition-tree lower bound for nonnegative absolute-sum accumulators. -/
public theorem pureRelAbsAdd_combine {u aL aR A_L A_R a : Rat} {dL dR : Nat}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hAL : 0 ≤ A_L) (hAR : 0 ≤ A_R)
    (hL : ratPow (1 - u) dL * A_L ≤ aL) (hR : ratPow (1 - u) dR * A_R ≤ aR)
    (hadd : (a - (aL + aR)).abs ≤ u * (aL + aR).abs) :
    ratPow (1 - u) (max dL dR + 1) * (A_L + A_R) ≤ a := by
  let d := max dL dR
  have hpL := ratPow_antitone_le (by grind : 0 ≤ 1 - u) (by grind) (Nat.le_max_left dL dR)
  have hpR := ratPow_antitone_le (by grind : 0 ≤ 1 - u) (by grind) (Nat.le_max_right dL dR)
  have hL' : ratPow (1 - u) d * A_L ≤ aL :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hpL hAL) hL
  have hR' : ratPow (1 - u) d * A_R ≤ aR :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hpR hAR) hR
  have hnn_d := ratPow_nonneg (by grind : 0 ≤ 1 - u) d
  have hsum_nn : 0 ≤ aL + aR := by
    have := Rat.mul_nonneg hnn_d hAL; have := Rat.mul_nonneg hnn_d hAR; grind
  have habs_eq : (aL + aR).abs = aL + aR := by rw [rat_abs_eq]; simp [hsum_nn]
  rw [habs_eq] at hadd
  have hlo : (1 - u) * (aL + aR) ≤ a := by have := rat_neg_le_abs (a - (aL + aR)); grind
  have hm := Rat.mul_le_mul_of_nonneg_left (by grind : ratPow (1 - u) d * (A_L + A_R) ≤ aL + aR)
    (by grind : 0 ≤ 1 - u)
  rw [show max dL dR + 1 = d + 1 from rfl, ratPow_succ]; grind

private theorem foldl_range_succ (f : Nat → Rat) (k : Nat) :
    (List.range (k + 1)).foldl (fun acc i => acc + f i) 0 =
      (List.range k).foldl (fun acc i => acc + f i) 0 + f k := by
  rw [List.range_succ, List.foldl_append]; simp

private theorem foldl_range_shift (f : Nat → Rat) :
    ∀ k : Nat, (List.range (k + 1)).foldl (fun acc i => acc + f i) 0 =
      f 0 + (List.range k).foldl (fun acc i => acc + f (i + 1)) 0
  | 0 => by simp; grind
  | k + 1 => by
    rw [foldl_range_succ f (k + 1), foldl_range_succ (fun i => f (i + 1)) k,
      foldl_range_shift f k]; grind

/-- Sequential pure-relative-error accumulation bound from arbitrary `init` over `m` steps
(covers `bwen_primal_upper` starting from `y[i]` as well as tail loops). -/
public theorem pureRelSeqSum_err {u : Rat} (hu : 0 ≤ u) (term s : Nat → Rat)
    (hstep : ∀ k, (s (k + 1) - (s k + term k)).abs ≤ u * (s k + term k).abs) :
    ∀ m : Nat,
      let E := s 0 + (List.range m).foldl (fun acc i => acc + term i) 0
      let A := (s 0).abs + (List.range m).foldl (fun acc i => acc + (term i).abs) 0
      (s m - E).abs ≤ (ratPow (1 + u) m - 1) * A := by
  have hAnn : ∀ m, 0 ≤ (List.range m).foldl (fun acc i => acc + (term i).abs) 0 := fun m => by
    induction m with
    | zero => simp
    | succ k ih => rw [foldl_range_succ]; have := rat_abs_nonneg (term k); grind
  have hEabs : ∀ m, ((List.range m).foldl (fun acc i => acc + term i) 0).abs ≤
      (List.range m).foldl (fun acc i => acc + (term i).abs) 0 := fun m => by
    induction m with
    | zero => simp [rat_abs_eq]
    | succ k ih =>
      rw [foldl_range_succ, foldl_range_succ]
      have := rat_abs_add_le ((List.range k).foldl (fun acc i => acc + term i) 0) (term k); grind
  intro m; induction m with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, ratPow_zero]
    rw [show s 0 - (s 0 + 0) = 0 by grind, rat_abs_eq]; simp; grind
  | succ k ih =>
    dsimp only at ih ⊢; rw [foldl_range_succ term k, foldl_range_succ (fun i => (term i).abs) k]
    have hcomb := pureRelAdd_combine (dL := k) (dR := 0) hu
      (by have := rat_abs_nonneg (s 0); have := hAnn k; grind) (rat_abs_nonneg (term k))
      (by have := rat_abs_add_le (s 0) ((List.range k).foldl (fun acc i => acc + term i) 0)
          have := hEabs k; grind)
      Rat.le_refl ih
      (by rw [ratPow_zero, show term k - term k = 0 by grind, rat_abs_eq]; simp; grind) (hstep k)
    rw [show max k 0 = k by omega] at hcomb
    have he1 : s 0 + ((List.range k).foldl (fun acc i => acc + term i) 0 + term k) =
        (s 0 + (List.range k).foldl (fun acc i => acc + term i) 0) + term k := by grind
    have he2 : (s 0).abs +
        ((List.range k).foldl (fun acc i => acc + (term i).abs) 0 + (term k).abs) =
        ((s 0).abs + (List.range k).foldl (fun acc i => acc + (term i).abs) 0) + (term k).abs := by
      grind
    rw [he1, he2]; exact hcomb

/-- Sequential pure-relative-error lower bound for nonnegative absolute sums from `init ≥ 0`. -/
public theorem pureRelSeqAbsSum_ge {u : Rat} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (term a : Nat → Rat) (ha0 : 0 ≤ a 0) (htnn : ∀ k, 0 ≤ term k)
    (hstep : ∀ k, (a (k + 1) - (a k + term k)).abs ≤ u * (a k + term k).abs) :
    ∀ m : Nat,
      ratPow (1 - u) m * (a 0 + (List.range m).foldl (fun acc i => acc + term i) 0) ≤ a m := by
  have hAnn : ∀ m, 0 ≤ (List.range m).foldl (fun acc i => acc + term i) 0 := fun m => by
    induction m with | zero => simp | succ k ih => rw [foldl_range_succ]; have := htnn k; grind
  intro m; induction m with
  | zero => simp only [List.range_zero, List.foldl_nil, ratPow_zero]; grind
  | succ k ih =>
    rw [foldl_range_succ term k]
    have hcomb := pureRelAbsAdd_combine (dL := k) (dR := 0) hu0 hu1
      (by have := hAnn k; grind) (htnn k) ih (by rw [ratPow_zero]; grind) (hstep k)
    rw [show max k 0 = k by omega] at hcomb
    rw [show a 0 + ((List.range k).foldl (fun acc i => acc + term i) 0 + term k) =
        (a 0 + (List.range k).foldl (fun acc i => acc + term i) 0) + term k by grind]
    exact hcomb

/-- Exact-first-step zero-initialized sequential sum (`s 0 = 0`, `s 1 = term 0`): saves 1 depth! -/
public theorem pureRelSeqSum_zero_err {u : Rat} (hu : 0 ≤ u) (term s : Nat → Rat)
    (hs1 : s 1 = term 0)
    (hstep : ∀ k, (s (k + 1) - (s k + term k)).abs ≤ u * (s k + term k).abs)
    {m : Nat} (hm : 1 ≤ m) :
    let E := (List.range m).foldl (fun acc i => acc + term i) 0
    let A := (List.range m).foldl (fun acc i => acc + (term i).abs) 0
    (s m - E).abs ≤ (ratPow (1 + u) (m - 1) - 1) * A := by
  have h1 := pureRelSeqSum_err hu (fun j => term (j + 1)) (fun j => s (j + 1))
    (fun k => hstep (k + 1)) (m - 1)
  have hm1 : (m - 1) + 1 = m := by omega
  dsimp only at h1 ⊢; rw [hm1, hs1] at h1
  have hE := foldl_range_shift term (m - 1); rw [hm1] at hE
  have hA := foldl_range_shift (fun i => (term i).abs) (m - 1); rw [hm1] at hA
  rw [hE, hA]; exact h1

/-- Exact-first-step zero-init sequential abs-sum (`a 0 = 0`, `a 1 = term 0`): saves 1 depth! -/
public theorem pureRelSeqAbsSum_zero_ge {u : Rat} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (term a : Nat → Rat) (ha1 : a 1 = term 0) (htnn : ∀ k, 0 ≤ term k)
    (hstep : ∀ k, (a (k + 1) - (a k + term k)).abs ≤ u * (a k + term k).abs)
    {m : Nat} (hm : 1 ≤ m) :
    ratPow (1 - u) (m - 1) * (List.range m).foldl (fun acc i => acc + term i) 0 ≤ a m := by
  have h1 := pureRelSeqAbsSum_ge hu0 hu1 (fun j => term (j + 1)) (fun j => a (j + 1))
    (by rw [ha1]; exact htnn 0) (fun k => htnn (k + 1)) (fun k => hstep (k + 1)) (m - 1)
  have hm1 : (m - 1) + 1 = m := by omega
  rw [hm1, ha1] at h1
  have hE := foldl_range_shift term (m - 1); rw [hm1] at hE
  rw [hE]; exact h1

/-- Inverted mixed-error bound: expresses `|approx - exact|` in terms of `|approx|`! -/
public theorem mixedRnErr_inv_bound {u eta exact approx : Rat}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (h : MixedRnErr u eta exact approx) :
    (approx - exact).abs ≤ (u / (1 - u)) * approx.abs + (1 / (1 - u)) * eta := by
  unfold MixedRnErr at h; have hden : 0 < 1 - u := by grind
  have hex : exact.abs ≤ approx.abs + (approx - exact).abs := by
    have h1 := rat_abs_add_le approx (exact - approx)
    have h2 : (exact - approx).abs = (approx - exact).abs := by
      rw [show exact - approx = -(approx - exact) by grind, rat_abs_neg]
    rw [show approx + (exact - approx) = exact by grind, h2] at h1; grind
  have hmul : (1 - u) * (approx - exact).abs ≤ u * approx.abs + eta := by
    have := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hden)
    have := Rat.mul_le_mul_of_nonneg_left (show (1 - u) * exact.abs ≤ approx.abs + eta by grind) hu0
    grind
  have hdiv := (rat_div_le_iff hden).mpr (by rw [show ((u / (1 - u)) * approx.abs +
    (1 / (1 - u)) * eta) * (1 - u) = u * approx.abs + eta by grind]; exact hmul)
  rwa [show (1 - u) * (approx - exact).abs / (1 - u) = (approx - exact).abs by grind] at hdiv

/-- Sum of `m` inverted mixed-error bounds over `List.range m`. -/
public theorem sum_mixedRnErr_inv_bound {u eta : Rat} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (exact approx : Nat → Rat) (h : ∀ i, MixedRnErr u eta (exact i) (approx i)) :
    ∀ m : Nat,
      ((List.range m).foldl (fun acc i => acc + approx i) 0 -
       (List.range m).foldl (fun acc i => acc + exact i) 0).abs ≤
      (u / (1 - u)) * (List.range m).foldl (fun acc i => acc + (approx i).abs) 0 +
      ((m : Rat) / (1 - u)) * eta := by
  intro m; induction m with
  | zero =>
    simp only [List.range_zero, List.foldl_nil]
    rw [show (0 : Rat) - 0 = 0 by grind, rat_abs_eq]; simp; grind
  | succ k ih =>
    rw [foldl_range_succ approx k, foldl_range_succ exact k,
      foldl_range_succ (fun i => (approx i).abs) k, Rat.natCast_add]
    have hk := mixedRnErr_inv_bound hu0 hu1 (h k)
    have htri := rat_abs_add_le
      ((List.range k).foldl (fun acc i => acc + approx i) 0 -
       (List.range k).foldl (fun acc i => acc + exact i) 0) (approx k - exact k)
    rw [show ((List.range k).foldl (fun acc i => acc + approx i) 0 -
        (List.range k).foldl (fun acc i => acc + exact i) 0) + (approx k - exact k) =
        ((List.range k).foldl (fun acc i => acc + approx i) 0 + approx k) -
        ((List.range k).foldl (fun acc i => acc + exact i) 0 + exact k) by grind] at htri
    have : (1 - u) ≠ 0 := by grind
    grind

/-- **Master Rump / Jeannerod-Rump Enclosure Theorem (`<= std3`):**
Matches BOTH `iv_dot_f64` (`k = m_prod = n`, `iv64.h:321-334`) AND `bwen_primal_upper`
(`k = nnz + 1`, `m_prod = nnz`, `bwen_checker.h:384-411`) verbatim with zero slack! -/
public theorem rump_enclosure {u eta : Rat} (hu0 : 0 ≤ u) (hu_half : u ≤ 1 / 2) (heta : 0 ≤ eta)
    {k m_prod : Nat} (hk1 : 1 ≤ k) (h2ku : 2 * ((k : Rat) * u) < 1)
    {s abs_s S_p S_exact P : Rat} (hP : 0 ≤ P) (habs_nn : 0 ≤ abs_s)
    (hsum : (s - S_p).abs ≤ (ratPow (1 + u) (k - 1) - 1) * P)
    (habs : (1 - ((k - 1 : Nat) : Rat) * u) * P ≤ abs_s)
    (hprod : (S_p - S_exact).abs ≤ (u / (1 - u)) * P + ((m_prod : Rat) / (1 - u)) * eta) :
    (s - S_exact).abs ≤
      (((k : Rat) * u) / (1 - 2 * ((k : Rat) * u))) * abs_s + (m_prod : Rat) * (2 * eta) := by
  have htri : (s - S_exact).abs ≤ (s - S_p).abs + (S_p - S_exact).abs := by
    have h := rat_abs_add_le (s - S_p) (S_p - S_exact)
    rwa [show s - S_p + (S_p - S_exact) = s - S_exact by grind] at h
  have hden2 : 0 < 1 - 2 * ((k : Rat) * u) := by grind
  have hden1 : 0 < 1 - u := by grind
  have hkm1_cast : ((k - 1 : Nat) : Rat) + 1 = (k : Rat) := by
    rw [show (1 : Rat) = ((1 : Nat) : Rat) from rfl, ← Rat.natCast_add, show k - 1 + 1 = k by omega]
  have halpha_lt1 : ((k - 1 : Nat) : Rat) * u < 1 := by
    have := Rat.mul_le_mul_of_nonneg_right (show ((k - 1 : Nat) : Rat) ≤ (k : Rat) by grind) hu0
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) hu0; grind
  have hden_a : 0 < 1 - ((k - 1 : Nat) : Rat) * u := by grind
  have heta_bd : ((m_prod : Rat) / (1 - u)) * eta ≤ (m_prod : Rat) * (2 * eta) := by
    have hinv : 1 / (1 - u) ≤ 2 := (rat_div_le_iff hden1).mpr (by grind)
    have h2 := Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left hinv (Rat.natCast_nonneg (a := m_prod))) heta
    have he1 : (m_prod : Rat) * (1 / (1 - u)) * eta = ((m_prod : Rat) / (1 - u)) * eta := by grind
    have he2 : (m_prod : Rat) * 2 * eta = (m_prod : Rat) * (2 * eta) := by grind
    rwa [he1, he2] at h2
  have hP_bd : ((ratPow (1 + u) (k - 1) - 1) + u / (1 - u)) * P ≤
      (((k : Rat) * u) / (1 - 2 * ((k : Rat) * u))) * abs_s := by
    rcases Nat.eq_or_lt_of_le hk1 with rfl | hk2
    · rw [show 1 - 1 = 0 from rfl] at habs ⊢; rw [ratPow_zero]
      have hPa : P ≤ abs_s := by rw [show ((0 : Nat) : Rat) = 0 from rfl] at habs; grind
      have h1r : ((1 : Nat) : Rat) = 1 := rfl
      have hinv := rat_one_div_le_one_div hden2
        (by rw [h1r]; grind : 1 - 2 * (((1 : Nat) : Rat) * u) ≤ 1 - u)
      have hm := Rat.mul_le_mul_of_nonneg_left hinv hu0
      have hcoef : u / (1 - u) ≤ ((1 : Nat) : Rat) * u / (1 - 2 * (((1 : Nat) : Rat) * u)) := by
        rw [h1r] at hm ⊢
        have he1 : u * (1 / (1 - u)) = u / (1 - u) := by grind
        have he2 : u * (1 / (1 - 2 * (1 * u))) = 1 * u / (1 - 2 * (1 * u)) := by grind
        grind
      have := Rat.mul_le_mul_of_nonneg_right hcoef hP
      have := Rat.mul_le_mul_of_nonneg_left hPa
        (rat_div_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := 1)) hu0) hden2)
      grind
    · have hgam := one_add_pow_sub_one_le_gamma hu0 (k - 1) halpha_lt1
      unfold highamGamma at hgam
      have hden_le : 1 - ((k - 1 : Nat) : Rat) * u ≤ 1 - u := by
        have := Rat.mul_le_mul_of_nonneg_right
          (Rat.natCast_le_natCast.mpr (show 1 ≤ k - 1 by omega)) hu0; grind
      have hu_le : u / (1 - u) ≤ u / (1 - ((k - 1 : Nat) : Rat) * u) := by
        have hm := Rat.mul_le_mul_of_nonneg_left (rat_one_div_le_one_div hden_a hden_le) hu0
        have he1 : u * (1 / (1 - u)) = u / (1 - u) := by grind
        have he2 : u * (1 / (1 - ((k - 1 : Nat) : Rat) * u)) =
            u / (1 - ((k - 1 : Nat) : Rat) * u) := by grind
        grind
      have hsum_c : (ratPow (1 + u) (k - 1) - 1) + u / (1 - u) ≤
          ((k : Rat) * u) / (1 - ((k - 1 : Nat) : Rat) * u) := by
        have : ((k - 1 : Nat) : Rat) * u / (1 - ((k - 1 : Nat) : Rat) * u) +
            u / (1 - ((k - 1 : Nat) : Rat) * u) =
            ((k : Rat) * u) / (1 - ((k - 1 : Nat) : Rat) * u) := by
          have : 1 - ((k - 1 : Nat) : Rat) * u ≠ 0 := by grind
          grind
        grind
      have hP_le : P ≤ abs_s / (1 - ((k - 1 : Nat) : Rat) * u) :=
        (rat_le_div_iff hden_a).mpr (by grind)
      have h1 := Rat.mul_le_mul_of_nonneg_right hsum_c hP
      have h2 := Rat.mul_le_mul_of_nonneg_left hP_le
        (rat_div_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) hu0) hden_a)
      have hsq_ge : 1 - 2 * ((k : Rat) * u) ≤ ratSq (1 - ((k - 1 : Nat) : Rat) * u) := by
        have hsq_nn := ratSq_nonneg (((k - 1 : Nat) : Rat) * u)
        have hku_eq : (k : Rat) * u = ((k - 1 : Nat) : Rat) * u + u := by rw [← hkm1_cast]; grind
        rw [hku_eq]; unfold ratSq at hsq_nn ⊢; grind
      have h3 := Rat.mul_le_mul_of_nonneg_left (rat_one_div_le_one_div hden2 hsq_ge)
        (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) hu0) habs_nn)
      have hprod_eq : (((k : Rat) * u) / (1 - ((k - 1 : Nat) : Rat) * u)) *
          (abs_s / (1 - ((k - 1 : Nat) : Rat) * u)) =
          ((k : Rat) * u * abs_s) * (1 / ratSq (1 - ((k - 1 : Nat) : Rat) * u)) := by
        unfold ratSq; have : 1 - ((k - 1 : Nat) : Rat) * u ≠ 0 := by grind
        grind
      have hrhs_eq : ((k : Rat) * u * abs_s) * (1 / (1 - 2 * ((k : Rat) * u))) =
          (((k : Rat) * u) / (1 - 2 * ((k : Rat) * u))) * abs_s := by grind
      rw [hprod_eq] at h2; rw [hrhs_eq] at h3; grind
  grind

private theorem rump_coeff_hi_bound {k : Nat} (hk_max : k < 2 ^ 51)
    {ku_hi two_ku_hi denom_lo coeff_hi : BitVec 64}
    (hku : (k : Rat) * u64 ≤ f64ValRat ku_hi)
    (h2ku : 2 * f64ValRat ku_hi ≤ f64ValRat two_ku_hi)
    (hden : f64ValRat denom_lo ≤ 1 - f64ValRat two_ku_hi)
    (hden_pos : 0 < f64ValRat denom_lo)
    (hcoeff : f64ValRat ku_hi / f64ValRat denom_lo ≤ f64ValRat coeff_hi) :
    2 * ((k : Rat) * u64) < 1 ∧
    ((k : Rat) * u64) / (1 - 2 * ((k : Rat) * u64)) ≤ f64ValRat coeff_hi := by
  have h2ku_lt1 : 2 * ((k : Rat) * u64) < 1 := by
    have hlt51 := Rat.natCast_lt_natCast.mpr hk_max
    have hmul := rat_mul_pos (by grind : 0 < ((2 ^ 51 : Nat) : Rat) - (k : Rat)) u64_pos
    have hpow : ((2 ^ 51 : Nat) : Rat) * u64 = pow2Z (-2) := by
      unfold u64; rw [← pow2Z_ofNat_eq 51, ← pow2Z_add]; congr 1
    have hp2 : pow2Z (-2) = (1 : Rat) / 4 := by
      rw [show (-2 : Int) = -1 + -1 by omega, pow2Z_add, pow2Z_neg_one]; grind
    grind
  refine ⟨h2ku_lt1, Rat.le_trans ?_ hcoeff⟩
  have hden_le : f64ValRat denom_lo ≤ 1 - 2 * ((k : Rat) * u64) := by grind
  have hku_nn : 0 ≤ (k : Rat) * u64 := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)
  have h1 := rat_one_div_le_one_div hden_pos hden_le
  have h2 := Rat.mul_le_mul_of_nonneg_left h1 hku_nn
  have h3 := Rat.mul_le_mul_of_nonneg_right hku
    (rat_div_nonneg (a := (1 : Rat)) (by decide) hden_pos)
  have he1 : ((k : Rat) * u64) * (1 / (1 - 2 * ((k : Rat) * u64))) =
      ((k : Rat) * u64) / (1 - 2 * ((k : Rat) * u64)) := by grind
  have he2 : ((k : Rat) * u64) * (1 / f64ValRat denom_lo) =
      ((k : Rat) * u64) / f64ValRat denom_lo := by grind
  have he3 : f64ValRat ku_hi * (1 / f64ValRat denom_lo) =
      f64ValRat ku_hi / f64ValRat denom_lo := by grind
  grind

/-- **Verbatim `iv_dot_f64` (`iv64.h:321-341`) Enclosure Theorem (`<= std3`):**
Given finite outputs of `iv_dot_f64` for `1 ≤ n < 2 ^ 51`, concludes
`f64ValRat lo ≤ S_exact ∧ S_exact ≤ f64ValRat hi`! -/
public theorem iv_dot_rump_enclosure {n : Nat} (hn1 : 1 ≤ n) (hn_max : n < 2 ^ 51)
    {s abs_s nu_hi two_nu_hi denom_lo coeff_hi err_hi lo hi : BitVec 64}
    {S_p S_exact P : Rat} (hP : 0 ≤ P) (habs_nn : 0 ≤ f64ValRat abs_s)
    (hsum : (f64ValRat s - S_p).abs ≤ (ratPow (1 + u64) (n - 1) - 1) * P)
    (habs : (1 - ((n - 1 : Nat) : Rat) * u64) * P ≤ f64ValRat abs_s)
    (hprod : (S_p - S_exact).abs ≤ (u64 / (1 - u64)) * P + ((n : Rat) / (1 - u64)) * eta64)
    (hnu : (n : Rat) * u64 ≤ f64ValRat nu_hi)
    (h2nu : 2 * f64ValRat nu_hi ≤ f64ValRat two_nu_hi)
    (hden : f64ValRat denom_lo ≤ 1 - f64ValRat two_nu_hi)
    (hden_pos : 0 < f64ValRat denom_lo)
    (hcoeff : f64ValRat nu_hi / f64ValRat denom_lo ≤ f64ValRat coeff_hi)
    (herr : f64ValRat coeff_hi * f64ValRat abs_s + (n : Rat) * (2 * eta64) ≤ f64ValRat err_hi)
    (hlo : f64ValRat lo ≤ f64ValRat s - f64ValRat err_hi)
    (hhi : f64ValRat s + f64ValRat err_hi ≤ f64ValRat hi) :
    f64ValRat lo ≤ S_exact ∧ S_exact ≤ f64ValRat hi := by
  have hu_half : u64 ≤ 1 / 2 := by
    unfold u64; rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)
  have ⟨h2nu_lt1, hcf⟩ := rump_coeff_hi_bound hn_max hnu h2nu hden hden_pos hcoeff
  have hrump := rump_enclosure (Rat.le_of_lt u64_pos) hu_half (Rat.le_of_lt eta64_pos)
    hn1 h2nu_lt1 hP habs_nn hsum habs hprod
  have := Rat.mul_le_mul_of_nonneg_right hcf habs_nn
  have herr_bd : (f64ValRat s - S_exact).abs ≤ f64ValRat err_hi := by grind
  rw [rat_abs_le_iff] at herr_bd; grind

/-- **Verbatim `bwen_primal_upper` (`bwen_checker.h:384-415`) Residual Enclosure (`<= std3`):**
For `1 ≤ nnz` with `nnz + 1 < 2 ^ 51`, concludes `exact_r.abs ≤ f64ValRat r_abs_hi` and
`ratSq exact_r ≤ ratSq (f64ValRat r_abs_hi)`! -/
public theorem bwen_primal_res_rump_enclosure {nnz : Nat} (hnnz1 : 1 ≤ nnz)
    (hnnz_max : nnz + 1 < 2 ^ 51)
    {r_hat abs_hat ku_hi two_ku_hi denom_lo coeff_hi eta_term_hi err_i r_abs_hi : BitVec 64}
    {S_p exact_r P : Rat} (hP : 0 ≤ P) (habs_nn : 0 ≤ f64ValRat abs_hat)
    (hsum : (f64ValRat r_hat - S_p).abs ≤ (ratPow (1 + u64) nnz - 1) * P)
    (habs : (1 - (nnz : Rat) * u64) * P ≤ f64ValRat abs_hat)
    (hprod : (S_p - exact_r).abs ≤ (u64 / (1 - u64)) * P + ((nnz : Rat) / (1 - u64)) * eta64)
    (hku : ((nnz + 1 : Nat) : Rat) * u64 ≤ f64ValRat ku_hi)
    (h2ku : 2 * f64ValRat ku_hi ≤ f64ValRat two_ku_hi)
    (hden : f64ValRat denom_lo ≤ 1 - f64ValRat two_ku_hi)
    (hden_pos : 0 < f64ValRat denom_lo)
    (hcoeff : f64ValRat ku_hi / f64ValRat denom_lo ≤ f64ValRat coeff_hi)
    (heta_hi : (nnz : Rat) * (2 * eta64) ≤ f64ValRat eta_term_hi)
    (herr : f64ValRat coeff_hi * f64ValRat abs_hat + f64ValRat eta_term_hi ≤ f64ValRat err_i)
    (hrabs : (f64ValRat r_hat).abs + f64ValRat err_i ≤ f64ValRat r_abs_hi) :
    exact_r.abs ≤ f64ValRat r_abs_hi ∧ ratSq exact_r ≤ ratSq (f64ValRat r_abs_hi) := by
  have hu_half : u64 ≤ 1 / 2 := by
    unfold u64; rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)
  have ⟨h2ku_lt1, hcf⟩ := rump_coeff_hi_bound hnnz_max hku h2ku hden hden_pos hcoeff
  have hrump := rump_enclosure (k := nnz + 1) (m_prod := nnz)
    (Rat.le_of_lt u64_pos) hu_half (Rat.le_of_lt eta64_pos)
    (by omega) h2ku_lt1 hP habs_nn (by simpa using hsum) (by simpa using habs) hprod
  have := Rat.mul_le_mul_of_nonneg_right hcf habs_nn
  have herr_bd : (f64ValRat r_hat - exact_r).abs ≤ f64ValRat err_i := by grind
  have hex_le : exact_r.abs ≤ f64ValRat r_abs_hi := by
    have h1 := rat_abs_add_le (f64ValRat r_hat) (exact_r - f64ValRat r_hat)
    have h2 : (exact_r - f64ValRat r_hat).abs = (f64ValRat r_hat - exact_r).abs := by
      rw [show exact_r - f64ValRat r_hat = -(f64ValRat r_hat - exact_r) by grind, rat_abs_neg]
    rw [show f64ValRat r_hat + (exact_r - f64ValRat r_hat) = exact_r by grind, h2] at h1; grind
  refine ⟨hex_le, rat_sq_le_sq_of_abs_le ?_⟩
  rw [rat_abs_eq (f64ValRat r_abs_hi)]
  have hnn : 0 ≤ f64ValRat r_abs_hi := by have := rat_abs_nonneg exact_r; grind
  simp [hnn, hex_le]

/-- **Verbatim `bwen_primal_lower` (`bwen_checker.h`) Residual Lower Enclosure (`<= std3`):**
For `1 ≤ nnz` with `nnz + 1 < 2 ^ 51`, concludes `f64ValRat r_abs_lo ≤ exact_r.abs` and
`0 ≤ f64ValRat r_abs_lo → ratSq (f64ValRat r_abs_lo) ≤ ratSq exact_r`! -/
public theorem bwen_primal_res_rump_lower {nnz : Nat} (hnnz1 : 1 ≤ nnz)
    (hnnz_max : nnz + 1 < 2 ^ 51)
    {r_hat abs_hat ku_hi two_ku_hi denom_lo coeff_hi eta_term_hi err_i r_abs_lo : BitVec 64}
    {S_p exact_r P : Rat} (hP : 0 ≤ P) (habs_nn : 0 ≤ f64ValRat abs_hat)
    (hsum : (f64ValRat r_hat - S_p).abs ≤ (ratPow (1 + u64) nnz - 1) * P)
    (habs : (1 - (nnz : Rat) * u64) * P ≤ f64ValRat abs_hat)
    (hprod : (S_p - exact_r).abs ≤ (u64 / (1 - u64)) * P + ((nnz : Rat) / (1 - u64)) * eta64)
    (hku : ((nnz + 1 : Nat) : Rat) * u64 ≤ f64ValRat ku_hi)
    (h2ku : 2 * f64ValRat ku_hi ≤ f64ValRat two_ku_hi)
    (hden : f64ValRat denom_lo ≤ 1 - f64ValRat two_ku_hi)
    (hden_pos : 0 < f64ValRat denom_lo)
    (hcoeff : f64ValRat ku_hi / f64ValRat denom_lo ≤ f64ValRat coeff_hi)
    (heta_hi : (nnz : Rat) * (2 * eta64) ≤ f64ValRat eta_term_hi)
    (herr : f64ValRat coeff_hi * f64ValRat abs_hat + f64ValRat eta_term_hi ≤ f64ValRat err_i)
    (hrabs : f64ValRat r_abs_lo ≤ (f64ValRat r_hat).abs - f64ValRat err_i) :
    f64ValRat r_abs_lo ≤ exact_r.abs ∧
    (0 ≤ f64ValRat r_abs_lo → ratSq (f64ValRat r_abs_lo) ≤ ratSq exact_r) := by
  have hu_half : u64 ≤ 1 / 2 := by
    unfold u64; rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)
  have ⟨h2ku_lt1, hcf⟩ := rump_coeff_hi_bound hnnz_max hku h2ku hden hden_pos hcoeff
  have hrump := rump_enclosure (k := nnz + 1) (m_prod := nnz)
    (Rat.le_of_lt u64_pos) hu_half (Rat.le_of_lt eta64_pos)
    (by omega) h2ku_lt1 hP habs_nn (by simpa using hsum) (by simpa using habs) hprod
  have := Rat.mul_le_mul_of_nonneg_right hcf habs_nn
  have herr_bd : (f64ValRat r_hat - exact_r).abs ≤ f64ValRat err_i := by grind
  have hlo_le : f64ValRat r_abs_lo ≤ exact_r.abs := by
    have h1 := rat_abs_add_le exact_r (f64ValRat r_hat - exact_r)
    rw [show exact_r + (f64ValRat r_hat - exact_r) = f64ValRat r_hat by grind] at h1
    grind
  refine ⟨hlo_le, fun hnn => rat_sq_le_sq_of_abs_le ?_⟩
  rw [rat_abs_eq (f64ValRat r_abs_lo)]
  simp [hnn, hlo_le]

/-! ## 4. Sequential & Tree FMA Rounding Bounds (`bwen_fast_dot`, `bwen_refresh_residual`) -/

/-- Accumulation coefficient for subnormal `eta` across `k` sequential FMA steps:
`fmaEtaCoeff u 0 = 0`, `fmaEtaCoeff u (k + 1) = (1 + u) * fmaEtaCoeff u k + 1`. -/
@[expose] public def fmaEtaCoeff (u : Rat) : Nat → Rat
  | 0 => 0
  | k + 1 => (1 + u) * fmaEtaCoeff u k + 1

public theorem fmaEtaCoeff_nonneg {u : Rat} (hu : 0 ≤ u) : ∀ k : Nat, 0 ≤ fmaEtaCoeff u k
  | 0 => by unfold fmaEtaCoeff; decide
  | k + 1 => by
    unfold fmaEtaCoeff
    have ih := fmaEtaCoeff_nonneg hu k
    have hm := Rat.mul_nonneg (by grind : 0 ≤ 1 + u) ih
    grind

public theorem fmaEtaCoeff_le {u : Rat} (hu : 0 ≤ u) :
    ∀ k : Nat, fmaEtaCoeff u k ≤ (k : Rat) * ratPow (1 + u) k
  | 0 => by unfold fmaEtaCoeff; rw [ratPow_zero]; change (0 : Rat) ≤ (0 : Rat) * 1; grind
  | k + 1 => by
    unfold fmaEtaCoeff
    rw [ratPow_succ, Rat.natCast_add]
    have ih := fmaEtaCoeff_le hu k
    have hm := Rat.mul_le_mul_of_nonneg_left ih (by grind : 0 ≤ 1 + u)
    have hge1 : 1 ≤ ratPow (1 + u) (k + 1) := by
      have := ratPow_mono_of_ge_one (by grind : 1 ≤ 1 + u) (Nat.zero_le (k + 1))
      rwa [ratPow_zero] at this
    rw [ratPow_succ] at hge1; grind

/-- Single FMA step error propagation from an accumulator with depth `d0` and `eta`-coeff `c0`. -/
public theorem fmaStep_err {u eta s0 E0 A0 term s1 c0 : Rat} {d0 : Nat}
    (hu : 0 ≤ u) (_heta : 0 ≤ eta) (_hA0 : 0 ≤ A0) (hE0 : E0.abs ≤ A0)
    (h0 : (s0 - E0).abs ≤ (ratPow (1 + u) d0 - 1) * A0 + c0 * eta)
    (hf : MixedRnErr u eta (term + s0) s1) :
    (s1 - (E0 + term)).abs ≤
      (ratPow (1 + u) (d0 + 1) - 1) * (A0 + term.abs) + ((1 + u) * c0 + 1) * eta := by
  unfold MixedRnErr at hf
  have hge1 : 1 ≤ ratPow (1 + u) d0 := by
    have := ratPow_mono_of_ge_one (by grind : 1 ≤ 1 + u) (Nat.zero_le d0)
    rwa [ratPow_zero] at this
  have hs0 : s0.abs ≤ ratPow (1 + u) d0 * A0 + c0 * eta := by
    have h1 := rat_abs_add_le (s0 - E0) E0
    rw [show s0 - E0 + E0 = s0 by grind] at h1; grind
  have hts : (term + s0).abs ≤ ratPow (1 + u) d0 * (A0 + term.abs) + c0 * eta := by
    have h1 := rat_abs_add_le term s0
    have h2 := Rat.mul_le_mul_of_nonneg_right hge1 (rat_abs_nonneg term)
    grind
  have htri : (s1 - (E0 + term)).abs ≤ (s1 - (term + s0)).abs + (s0 - E0).abs := by
    have h1 := rat_abs_add_le (s1 - (term + s0)) (s0 - E0)
    rwa [show s1 - (term + s0) + (s0 - E0) = s1 - (E0 + term) by grind] at h1
  have hu_ts := Rat.mul_le_mul_of_nonneg_left hts hu
  have hterm_nn := Rat.mul_nonneg (by grind : 0 ≤ ratPow (1 + u) d0 - 1) (rat_abs_nonneg term)
  rw [ratPow_succ]; grind

/-- Sequential FMA accumulation bound from an arbitrary initial accumulator `(s 0, E0, A0)`
with depth `d0` and `eta`-coeff `c0` (handles the tail loop of `bwen_fast_dot` directly). -/
public theorem fmaSeq_from_err {u eta E0 A0 c0 : Rat} {d0 : Nat}
    (hu : 0 ≤ u) (heta : 0 ≤ eta) (hA0 : 0 ≤ A0) (hE0 : E0.abs ≤ A0)
    (term s : Nat → Rat)
    (h0 : (s 0 - E0).abs ≤ (ratPow (1 + u) d0 - 1) * A0 + c0 * eta)
    (hstep : ∀ k, MixedRnErr u eta (term k + s k) (s (k + 1))) :
    ∀ m : Nat,
      let E := E0 + (List.range m).foldl (fun acc i => acc + term i) 0
      let A := A0 + (List.range m).foldl (fun acc i => acc + (term i).abs) 0
      (s m - E).abs ≤
        (ratPow (1 + u) (d0 + m) - 1) * A +
        (ratPow (1 + u) m * c0 + fmaEtaCoeff u m) * eta := by
  have hAnn : ∀ m, 0 ≤ (List.range m).foldl (fun acc i => acc + (term i).abs) 0 := fun m => by
    induction m with
    | zero => simp
    | succ k ih => rw [foldl_range_succ]; have := rat_abs_nonneg (term k); grind
  have hEabs : ∀ m, ((List.range m).foldl (fun acc i => acc + term i) 0).abs ≤
      (List.range m).foldl (fun acc i => acc + (term i).abs) 0 := fun m => by
    induction m with
    | zero => simp [rat_abs_eq]
    | succ k ih =>
      rw [foldl_range_succ, foldl_range_succ]
      have := rat_abs_add_le ((List.range k).foldl (fun acc i => acc + term i) 0) (term k); grind
  intro m; induction m with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, Nat.add_zero, ratPow_zero, fmaEtaCoeff]
    grind
  | succ k ih =>
    dsimp only at ih ⊢
    rw [foldl_range_succ term k, foldl_range_succ (fun i => (term i).abs) k]
    have hst := fmaStep_err hu heta
      (by have := hAnn k; grind)
      (by have := rat_abs_add_le E0 ((List.range k).foldl (fun acc i => acc + term i) 0)
          have := hEabs k; grind)
      ih (hstep k)
    rw [show d0 + (k + 1) = (d0 + k) + 1 by omega, ratPow_succ (1 + u) k,
      show fmaEtaCoeff u (k + 1) = (1 + u) * fmaEtaCoeff u k + 1 from rfl]
    have he1 : E0 + ((List.range k).foldl (fun acc i => acc + term i) 0 + term k) =
        (E0 + (List.range k).foldl (fun acc i => acc + term i) 0) + term k := by grind
    have he2 : A0 + ((List.range k).foldl (fun acc i => acc + (term i).abs) 0 + (term k).abs) =
        (A0 + (List.range k).foldl (fun acc i => acc + (term i).abs) 0) + (term k).abs := by grind
    have he3 : (1 + u) * ratPow (1 + u) k * c0 + ((1 + u) * fmaEtaCoeff u k + 1) =
        (1 + u) * (ratPow (1 + u) k * c0 + fmaEtaCoeff u k) + 1 := by grind
    rw [he1, he2, he3]; exact hst

/-- Sequential FMA accumulation bound from exact initial `s 0` over `m` steps:
covers each lane of `bwen_fast_dot` (`s 0 = 0`) and `bwen_refresh_residual` (`s 0 = y[i]`). -/
public theorem fmaSeq_err {u eta : Rat} (hu : 0 ≤ u) (heta : 0 ≤ eta)
    (term s : Nat → Rat)
    (hstep : ∀ k, MixedRnErr u eta (term k + s k) (s (k + 1))) :
    ∀ m : Nat,
      let E := s 0 + (List.range m).foldl (fun acc i => acc + term i) 0
      let A := (s 0).abs + (List.range m).foldl (fun acc i => acc + (term i).abs) 0
      (s m - E).abs ≤ (ratPow (1 + u) m - 1) * A + fmaEtaCoeff u m * eta := by
  intro m
  have h := fmaSeq_from_err (d0 := 0) (c0 := 0) (E0 := s 0) (A0 := (s 0).abs)
    hu heta (rat_abs_nonneg (s 0)) Rat.le_refl term s
    (by rw [ratPow_zero, show s 0 - s 0 = 0 by grind, rat_abs_eq]; simp; grind) hstep m
  dsimp only at h ⊢
  rw [Nat.zero_add] at h
  have h0 : (ratPow (1 + u) m * 0 + fmaEtaCoeff u m) * eta = fmaEtaCoeff u m * eta := by grind
  rwa [h0] at h

/-- Binary pure-relative-error addition-tree combination step for accumulators carrying an
additive `eta` floor (combines the 4 FMA lanes of `bwen_fast_dot` via `f64Add`). -/
public theorem fmaAdd_combine_err {u eta sL sR E_L E_R A_L A_R cL cR s : Rat} {dL dR : Nat}
    (hu : 0 ≤ u) (_heta : 0 ≤ eta) (hAL : 0 ≤ A_L) (hAR : 0 ≤ A_R)
    (hEL : E_L.abs ≤ A_L) (hER : E_R.abs ≤ A_R)
    (hL : (sL - E_L).abs ≤ (ratPow (1 + u) dL - 1) * A_L + cL * eta)
    (hR : (sR - E_R).abs ≤ (ratPow (1 + u) dR - 1) * A_R + cR * eta)
    (hadd : (s - (sL + sR)).abs ≤ u * (sL + sR).abs) :
    (s - (E_L + E_R)).abs ≤
      (ratPow (1 + u) (max dL dR + 1) - 1) * (A_L + A_R) +
      (1 + u) * (cL + cR) * eta := by
  let d := max dL dR
  have hpL := ratPow_mono_of_ge_one (by grind : 1 ≤ 1 + u) (Nat.le_max_left dL dR)
  have hpR := ratPow_mono_of_ge_one (by grind : 1 ≤ 1 + u) (Nat.le_max_right dL dR)
  have hL' : (sL - E_L).abs ≤ (ratPow (1 + u) d - 1) * A_L + cL * eta := by
    have := Rat.mul_le_mul_of_nonneg_right (by grind : ratPow (1 + u) dL - 1 ≤ ratPow (1 + u) d - 1)
      hAL
    grind
  have hR' : (sR - E_R).abs ≤ (ratPow (1 + u) d - 1) * A_R + cR * eta := by
    have := Rat.mul_le_mul_of_nonneg_right (by grind : ratPow (1 + u) dR - 1 ≤ ratPow (1 + u) d - 1)
      hAR
    grind
  have hsL : sL.abs ≤ ratPow (1 + u) d * A_L + cL * eta := by
    have h1 := rat_abs_add_le (sL - E_L) E_L
    rw [show sL - E_L + E_L = sL by grind] at h1; grind
  have hsR : sR.abs ≤ ratPow (1 + u) d * A_R + cR * eta := by
    have h1 := rat_abs_add_le (sR - E_R) E_R
    rw [show sR - E_R + E_R = sR by grind] at h1; grind
  have hsum : (sL + sR).abs ≤ ratPow (1 + u) d * (A_L + A_R) + (cL + cR) * eta := by
    have h1 := rat_abs_add_le sL sR; grind
  have htri : (s - (E_L + E_R)).abs ≤ (s - (sL + sR)).abs + (sL - E_L).abs + (sR - E_R).abs := by
    have h1 := rat_abs_add_le (s - (sL + sR)) ((sL - E_L) + (sR - E_R))
    have h2 := rat_abs_add_le (sL - E_L) (sR - E_R)
    rw [show s - (sL + sR) + (sL - E_L + (sR - E_R)) = s - (E_L + E_R) by grind] at h1; grind
  have hu_sum := Rat.mul_le_mul_of_nonneg_left hsum hu
  rw [show max dL dR + 1 = d + 1 from rfl, ratPow_succ]; grind

end

end LeanQbe.T.Examples.NumOpt.Spec
