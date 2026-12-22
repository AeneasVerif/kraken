/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.NondetFloatCore
public import IEEEFloat.Core.Compare
public import IEEEFloat.C.Basic
public import IEEEFloat.CmpPred
public import IEEEFloat.Policy
public import IEEEFloat.Theory.Representable

public section

/-!
# Bit-Level & Format Bridge: `NondetFloatCore` ↔ `IEEEFloat`

Equivalence between `NondetFloatCore` and `IEEEFloat` primitives for full (`val`, `toRat?`,
`Representable`) and normal-or-zero (`normVal?`, `toNormalRat?`, `NormalRep`) decoders.
-/

namespace Soundness.Bridge

/-- Wrap `IEEEFloat.Bits f` into `NondetFloatCore.Bits f.toCore`. -/
abbrev ofIEEE {f : IEEEFloat.Format} [f.IsWF] (a : IEEEFloat.Bits f) :
    NondetFloatCore.Bits f.toCore := ⟨a⟩

/-- Translate `IEEEFloat.CmpPred` to standalone 4-bit `NondetFloatCore.CmpPred`. -/
@[expose] def cmpPredToCore : IEEEFloat.CmpPred → NondetFloatCore.CmpPred
  | .eq => .eq
  | .ne => .ne
  | .lt => .lt
  | .le => .le
  | .gt => .gt
  | .ge => .ge
  | .ult => .ult
  | .ule => .ule
  | .ugt => .ugt
  | .uge => .uge
  | .unordered => .unordered
  | .ordered => .ordered

theorem cmpPred_holds_eq (p : IEEEFloat.CmpPred) (c : IEEEFloat.Spec.Cmp) :
    (cmpPredToCore p).holds c.toOrdering = p.holds c := by
  cases p <;> cases c <;> rfl

/-! ## Standalone `NondetFloatCore` Helper Lemmas -/

section CoreHelpers
open NondetFloatCore

private theorem int_eq_floor_iff {q : Rat} {t : Int} :
    t = q.floor ↔ (t : Rat) ≤ q ∧ q < (t : Rat) + 1 := by
  have := @Rat.le_floor_iff t q; have := @Rat.floor_lt_iff q (t + 1); grind [Rat.intCast_add]

private theorem int_eq_ceil_iff {q : Rat} {t : Int} :
    t = q.ceil ↔ (t : Rat) - 1 < q ∧ q ≤ (t : Rat) := by
  have := @Rat.ceil_le_iff q t; have := @Rat.lt_ceil_iff q (t - 1); grind [Rat.intCast_sub]

theorem intRnd_dyn_iff_strict (q : Rat) (t : Int) :
    IntRnd.dyn q t ↔ (t : Rat) - 1 < q ∧ q < (t : Rat) + 1 := by
  rw [IntRnd.dyn, int_eq_floor_iff, int_eq_ceil_iff]; grind

theorem intRnd_trunc_iff_strict (q : Rat) (t : Int) :
    IntRnd.trunc q t ↔
      ((t : Rat) - 1 < q ∧ q < (t : Rat) + 1) ∧
      (0 ≤ q → (t : Rat) ≤ q) ∧ (q ≤ 0 → q ≤ (t : Rat)) := by
  unfold IntRnd.trunc ratTrunc; split
  · have : q = 0 → t = q.floor → 0 ≤ (t : Rat) := by rintro rfl rfl; decide
    have := int_eq_floor_iff (q := q) (t := t); grind
  · rw [int_eq_ceil_iff]; grind

@[simp] theorem val_mul_fin_fin (s t : Bool) (x y : Rat) :
    (Val.fin s x).mul (Val.fin t y) = .fin (s ^^ t) (x * y) := rfl

@[simp] theorem val_add_fin_fin (s t : Bool) (x y : Rat) :
    (Val.fin s x).add (Val.fin t y) = .fin (x + y) (if s = t then some s else none) := rfl

@[simp] theorem val_exact_fin (s : Bool) (q : Rat) : (Val.fin s q).exact = .fin q (some s) := rfl
@[simp] theorem val_exact_inf (s : Bool) : (Val.inf s).exact = .inf s := rfl
@[simp] theorem val_exact_nan : Val.nan.exact = .nan := rfl

section
variable {f : Format}

@[simp] theorem bits_flush_false (a : Bits f) : a.flush false = a := by simp [Bits.flush]

theorem bits_isNaN_iff_val_eq_nan (a : Bits f) : a.isNaN = true ↔ a.val = .nan := by
  unfold Bits.isNaN Bits.val; split <;> (try split) <;> grind

theorem bits_normVal?_eq_none_iff (hf : f.exponentBits ≠ 0) (a : Bits f) :
    a.normVal? = none ↔ a.isSubnormal = true := by
  unfold Bits.normVal? Bits.isSubnormal
  by_cases h1 : a.exp = -1#_ <;> by_cases h2 : a.exp = 0#_ <;> by_cases h3 : a.mant = 0#_ <;>
    simp [h1, h2, h3, hf]

section
variable {a : Bits f}

theorem bits_flush_of_not_subnormal (h : a.isSubnormal = false) (d : Bool) : a.flush d = a := by
  simp [Bits.flush, h]

theorem bits_val_of_isNaN (h : a.isNaN = true) : a.val = .nan :=
  (bits_isNaN_iff_val_eq_nan a).mp h

theorem bits_val_sign_eq {s : Bool} {q : Rat} (h : a.val = .fin s q) : a.sign = s := by
  unfold Bits.val at h; grind

theorem bits_val_inf_sign_eq {s : Bool} (h : a.val = .inf s) : a.sign = s := by
  unfold Bits.val at h; grind

theorem bits_toRat?_eq_some_iff {q : Rat} : a.toRat? = some q ↔ a.val = .fin a.sign q := by
  unfold Bits.toRat?; cases hv : a.val with
  | fin _ _ => rw [bits_val_sign_eq hv]; simp [eq_comm]
  | _ => simp

theorem bits_isNaN_false_of_toRat? {q : Rat} (h : a.toRat? = some q) : a.isNaN = false := by
  have := bits_toRat?_eq_some_iff.mp h; have := bits_isNaN_iff_val_eq_nan a; grind

private theorem bits_toRat?_sign_bound {q : Rat} (h : a.toRat? = some q) :
    if a.sign then q ≤ 0 else 0 ≤ q := by
  have hv := bits_toRat?_eq_some_iff.mp h
  unfold Bits.val at hv; split at hv
  · split at hv <;> cases hv
  · simp only [Val.fin.injEq, true_and] at hv; subst hv
    cases a.sign <;> simp only [Bool.false_eq_true, ↓reduceIte, Rat.neg_le_iff, Rat.neg_zero] <;>
      split <;> exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.zpow_pos (by decide)))

theorem bits_sign_of_toRat?_pos {q : Rat} (h : a.toRat? = some q) (hq : 0 < q) : a.sign = false :=
    by
  have := bits_toRat?_sign_bound h; grind

theorem bits_sign_of_toRat?_neg {q : Rat} (h : a.toRat? = some q) (hq : q < 0) : a.sign = true := by
  have := bits_toRat?_sign_bound h; grind

theorem bits_normVal?_eq_some_val (h : a.isSubnormal = false) : a.normVal? = some a.val := by
  unfold Bits.isSubnormal at h; unfold Bits.normVal? Bits.val
  by_cases h1 : a.exp = -1#_ <;> by_cases h2 : a.exp = 0#_ <;> simp_all

theorem bits_toNormalRat?_eq_toRat? (h : a.isSubnormal = false) : a.toNormalRat? = a.toRat? := by
  unfold Bits.toNormalRat? Bits.toRat?; rw [bits_normVal?_eq_some_val h]; cases a.val <;> rfl

end

theorem normalRep_imp_representable (hf : f.exponentBits ≠ 0) {q : Rat} (h : NormalRep f q) :
    Representable f q := by
  obtain ⟨a, ha⟩ := h
  cases hsub : a.isSubnormal
  · exact ⟨a, (bits_toNormalRat?_eq_toRat? hsub).symm.trans ha⟩
  · unfold Bits.toNormalRat? at ha; rw [(bits_normVal?_eq_none_iff hf a).mpr hsub] at ha; cases ha

end

theorem bracketsOn_mono {g₁ g₂ below above : Rat → Prop} {rv : Rat}
    (hsub : ∀ y, g₂ y → g₁ y) (h : BracketsOn g₁ below above rv) :
    BracketsOn g₂ below above rv :=
  fun y hy => h y (hsub y hy)

end CoreHelpers

/-! ## Format & Bit Bridges (`IEEEFloat.Format` ↔ `NondetFloatCore.Format`) -/

section FormatBridge
open IEEEFloat
open NondetFloatCore (emin emax minNormal maxFinite afterTinyBound NormalRep Val)
open NondetFloatCore renaming Bits → CoreBits, Representable → CoreRep

variable {f : Format} [hf : f.IsWF]

theorem toCore_emin : emin f.toCore = f.emin := rfl
theorem toCore_emax : emax f.toCore = f.emax := rfl
theorem toCore_minNormal : minNormal f.toCore = (2 : Rat) ^ f.emin := rfl

theorem toCore_mantissaBits : f.toCore.mantissaBits = f.p := by
  have := hf.wf.2
  simp only [Float.Model.Format.mantissaBits, Format.toCore_mantissaBitsWithoutImplicit,
    Format.fracBits]; lia

theorem toCore_maxFinite : maxFinite f.toCore = f.maxFiniteRat := by
  unfold maxFinite Format.maxFiniteRat Format.maxQuantumExp; rw [toCore_mantissaBits]; rfl

theorem toCore_minExponent : f.toCore.minExponent = f.minQuantumExp := by
  unfold Float.Model.Format.minExponent Format.minQuantumExp Format.emin Format.bias Format.fracBits
  rw [toCore_mantissaBits]; simp only [Format.toCore_exponentBits]
  have := hf.wf.1; have := hf.wf.2; have := Nat.one_le_two_pow (n := f.e - 1); lia

theorem toCore_afterTinyBound :
    afterTinyBound f.toCore = (2 : Rat) ^ f.emin - (2 : Rat) ^ (f.emin - f.fracBits - 1) := by
  unfold afterTinyBound; rw [toCore_minNormal, toCore_minExponent]; rfl

theorem toCore_exponentBits_ge2 : f.toCore.exponentBits ≥ 2 := hf.wf.1

theorem toCore_exponentBits_ne_zero : f.toCore.exponentBits ≠ 0 := by
  have := hf.wf.1; simp only [Format.toCore_exponentBits]; lia

theorem emin_nonpos : f.emin ≤ 0 := by
  unfold Format.emin Format.bias
  have : 2 ^ 1 ≤ 2 ^ (f.e - 1) := Nat.pow_le_pow_right (by decide) (by have := hf.wf.1; lia)
  lia

theorem signMask_toCore : (CoreBits.signMask f.toCore).raw = Bits.signMask f := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.intMin f.width).toNat = (BitVec.ofNat f.width (2 ^ (f.e + f.fracBits))).toNat
  simp [show f.width - 1 = f.e + f.fracBits by unfold Format.width; lia]

theorem zero_toCore (s : Bool) : CoreBits.zero f.toCore s = ofIEEE (Spec.zero f s) := by
  cases s
  · simp [CoreBits.zero, Spec.zero, encode_eq_encodeFields, encodeFields, Value.zero,
      Bits.ofFields]; rfl
  · exact congrArg CoreBits.mk <| by
      simpa [Spec.zero, encode_eq_encodeFields, encodeFields, Value.zero, Bits.ofFields,
        Bits.signMask, CoreBits.signMask] using signMask_toCore (f := f)

theorem inf_toCore (s : Bool) : CoreBits.inf f.toCore s = ofIEEE (Spec.inf f s) := by
  cases s <;> exact congrArg CoreBits.mk (Core.pack_infinity_eq _)

section ExplicitBits
variable (a : Bits f)

theorem sign_toCore : (ofIEEE a).sign = a.sign := by
  rw [Bits.sign_eq_getLsbD, CoreBits.sign, BitVec.msb_eq_getLsbD_last]
  congr 1; change 1 + f.e + f.fracBits - 1 = f.e + f.fracBits; lia

private theorem exp_allOnes_eq_iff : (ofIEEE a).exp = -1#_ ↔ a.bexp = f.maxBExp := by
  rw [CoreBits.exp, ← BitVec.toNat_inj, Core.toNat_unpackExponent,
    BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes]; rfl

private theorem exp_zero_eq_iff : (ofIEEE a).exp = 0#_ ↔ a.bexp = 0 := by
  simp [CoreBits.exp, ← BitVec.toNat_inj, Core.toNat_unpackExponent]

private theorem mant_zero_eq_iff : (ofIEEE a).mant = 0#_ ↔ a.frac = 0 := by
  simp [CoreBits.mant, ← BitVec.toNat_inj, Core.toNat_unpackMantissa]

private theorem mant_msb_eq :
    (ofIEEE a).mant.msb = decide (a.frac / Value.quietBit f % 2 = 1) := by
  rw [CoreBits.mant, BitVec.msb_eq_getLsbD_last, ← BitVec.testBit_toNat,
    Core.toNat_unpackMantissa, Nat.testBit_eq_decide_div_mod_eq]; rfl

theorem isNaN_toCore : (ofIEEE a).isNaN = a.isNaN :=
  Bool.eq_iff_iff.mpr <| by
    simp [CoreBits.isNaN, exp_allOnes_eq_iff, mant_zero_eq_iff, Bits.isNaN_iff]

theorem isQNaN_toCore : (ofIEEE a).isQNaN = a.isQNaN :=
  Bool.eq_iff_iff.mpr <| by
    simp [CoreBits.isQNaN, isNaN_toCore, mant_msb_eq, Bits.isNaN_iff, Bits.isQNaN_iff, and_assoc]

theorem isSNaN_toCore : (ofIEEE a).isSNaN = a.isSNaN :=
  Bool.eq_iff_iff.mpr <| by
    simp only [CoreBits.isSNaN, Bool.and_eq_true, Bool.not_eq_true', isNaN_toCore,
      mant_msb_eq, decide_eq_false_iff_not, Bits.isNaN_iff, Bits.isSNaN_iff]; omega

theorem isSubnormal_toCore : (ofIEEE a).isSubnormal = a.isSubnormal :=
  Bool.eq_iff_iff.mpr <| by
    have := hf.wf.1
    simp [CoreBits.isSubnormal, exp_zero_eq_iff, mant_zero_eq_iff, Bits.isSubnormal_iff a (by lia)]

theorem neg_toCore : (ofIEEE a).neg = ofIEEE (Spec.neg f a) := by
  unfold CoreBits.neg Spec.neg ofIEEE; rw [signMask_toCore]; rfl

theorem abs_toCore : (ofIEEE a).abs = ofIEEE (Spec.abs f a) := by
  unfold CoreBits.abs Spec.abs ofIEEE; rw [signMask_toCore]; rfl

theorem val_toCore_finite {s : Bool} {be m : Nat} (hd : decode a = .finite s be m) :
    (ofIEEE a).val = .fin s (Value.finite s be m : Value f).rat := by
  have hfin : a.isFinite = true := by simp [Bits.isFinite, hd, Value.isFinite]
  have hmax := (Bits.isFinite_iff a).mp hfin
  rcases Value.finite.inj (hd.symm.trans (Spec.decode_eq_of_isFinite hfin)) with ⟨rfl, rfl, rfl⟩
  have hE : (ofIEEE a).exp.toNat = a.bexp := Core.toNat_unpackExponent a
  have hM : (ofIEEE a).mant.toNat = a.frac := Core.toNat_unpackMantissa a
  unfold CoreBits.val
  simp only [beq_iff_eq, exp_allOnes_eq_iff, exp_zero_eq_iff, hmax, ↓reduceIte, sign_toCore,
    Val.fin.injEq, true_and, hE, hM]
  simp only [Value.rat, Value.toRat?_finite, Option.getD_some, Value.sig, Value.qexp,
    toCore_minExponent, Format.minQuantumExp, Format.toCore_mantissaBitsWithoutImplicit]
  by_cases h0 : a.bexp = 0 <;> cases a.sign <;>
    simp [h0, Value.signRat, Format.emin, Float.Model.Format.exponentBias,
      Format.bias, Format.toCore_exponentBits] <;> grind

theorem val_decode :
    (ofIEEE a).val = match decode a with
      | .nan _ _ => .nan
      | .inf s => .inf s
      | .finite s be m => .fin s (Value.finite s be m : Value f).rat := by
  cases hd : decode a with
  | nan _ _ => exact bits_val_of_isNaN ((isNaN_toCore a).trans (by simp [Bits.isNaN, hd,
      Value.isNaN]))
  | inf s =>
    have ⟨hmax, hfr⟩ := (Bits.isInf_iff a).mp (by simp [Bits.isInf, hd, Value.isInf])
    have hs : a.sign = s := by rw [← Ref.decode_sign, hd]; rfl
    simp [CoreBits.val, exp_allOnes_eq_iff, mant_zero_eq_iff, sign_toCore, hmax, hfr, hs]
  | finite _ _ _ => exact val_toCore_finite a hd

theorem toRat?_toCore : (ofIEEE a).toRat? = a.toRat? := by
  unfold CoreBits.toRat? Bits.toRat?; rw [val_decode]; cases decode a <;>
      simp [Value.rat, Value.toRat?]

theorem normVal?_none_iff : (ofIEEE a).normVal? = none ↔ a.isSubnormal = true := by
  rw [bits_normVal?_eq_none_iff toCore_exponentBits_ne_zero, isSubnormal_toCore]

theorem normVal?_getD_eq_val_flush_true :
    (ofIEEE a).normVal?.getD (.fin (ofIEEE a).sign 0) = ((ofIEEE a).flush true).val := by
  unfold CoreBits.flush
  rw [Bool.true_and, isSubnormal_toCore, sign_toCore, zero_toCore]
  cases hsub : a.isSubnormal
  · rw [bits_normVal?_eq_some_val ((isSubnormal_toCore a).trans hsub)]; rfl
  · simp [(normVal?_none_iff a).mpr hsub, val_toCore_finite _ (Spec.decode_zero hf.wf _),
      Value.rat, Value.toRat?_finite, Value.sig]

end ExplicitBits

theorem copysign_toCore (x y : Bits f) :
    (ofIEEE x).copysign (ofIEEE y) = ofIEEE (C.copysign x y) := by
  unfold CoreBits.copysign CoreBits.abs C.copysign ofIEEE; rw [signMask_toCore]; rfl

theorem val_inf {a : Bits f} {s : Bool} (hd : decode a = .inf s) : (ofIEEE a).val = .inf s := by
  simpa [hd] using val_decode a

theorem val_zero (s : Bool) : (ofIEEE (Spec.zero f s)).val = .fin s 0 := by
  rw [val_toCore_finite _ (Spec.decode_zero hf.wf s)]
  simp [Value.rat, Value.toRat?_finite, Value.sig]

theorem val_nan {a : Bits f} (h : a.isNaN = true) : (ofIEEE a).val = .nan :=
  bits_val_of_isNaN ((isNaN_toCore a).trans h)

theorem representable_toCore (q : Rat) : CoreRep f.toCore q ↔ Representable f q :=
  ⟨fun ⟨⟨a⟩, ha⟩ => ⟨decode a, decode_valid a, (toRat?_toCore a).symm.trans ha⟩,
   fun ⟨v, hv, htr⟩ => ⟨ofIEEE (encode v), by rwa [toRat?_toCore, Bits.toRat?, decode_encode hv]⟩⟩

theorem representable_abs_le_maxFinite {q : Rat} (h : CoreRep f.toCore q) :
    q.abs ≤ maxFinite f.toCore := by
  rw [toCore_maxFinite]
  have hrep := (representable_toCore q).mp h
  have := hrep.le_maxFiniteRat hf.wf
  have := (representable_neg.mpr hrep).le_maxFiniteRat hf.wf
  unfold Rat.abs; split <;> grind

theorem flush_true_eq_flushIn (fl : Flags) (a : Bits f) :
    (ofIEEE a).flush true = ofIEEE (flushIn fl a).1 := by
  unfold CoreBits.flush flushIn
  rw [Bool.true_and, isSubnormal_toCore, sign_toCore, zero_toCore]
  cases a.isSubnormal <;> rfl

theorem val_cmp_eq_cmp (a b : Bits f) :
    (ofIEEE a).val.cmp (ofIEEE b).val = (Spec.cmp f a b).toOrdering := by
  unfold Spec.cmp; rw [val_decode, val_decode]
  cases decode a <;> cases decode b <;>
    simp [Val.cmp, Value.isNaN] <;> grind [Spec.Cmp.toOrdering]

/-! ## Normal-or-Zero Decoder Bridges (`normVal?`, `toNormalRat?`, `NormalRep`) -/

theorem normVal?_zero (s : Bool) : (ofIEEE (Spec.zero f s)).normVal? = some (.fin s 0) := by
  rw [bits_normVal?_eq_some_val ((isSubnormal_toCore _).trans (by
    unfold Bits.isSubnormal; rw [Spec.decode_zero hf.wf s]; rfl)), val_zero]

section ImplicitBits
variable {a : Bits f}

theorem normVal?_of_not_subnormal (h : a.isSubnormal = false) :
    (ofIEEE a).normVal? = some (ofIEEE a).val :=
  bits_normVal?_eq_some_val ((isSubnormal_toCore a).trans h)

theorem normVal?_inf {s : Bool} (hd : decode a = .inf s) : (ofIEEE a).normVal? = some (.inf s) := by
  rw [normVal?_of_not_subnormal (by unfold Bits.isSubnormal; rw [hd]; rfl), val_inf hd]

theorem normVal?_nan (h : a.isNaN = true) : (ofIEEE a).normVal? = some .nan := by
  have hns : a.isSubnormal = false := by
    unfold Bits.isNaN at h; unfold Bits.isSubnormal
    cases hd : decode a <;> rw [hd] at h <;> simp_all [Value.isNaN, Value.isSubnormal, Value.cls]
    split <;> decide
  rw [normVal?_of_not_subnormal hns, val_nan h]

theorem normal_abs_ge_minNormal (hns : a.isSubnormal = false)
    {q : Rat} (htr : (ofIEEE a).toRat? = some q) (hq0 : q ≠ 0) :
    (2 : Rat) ^ f.emin ≤ q.abs := by
  rw [toRat?_toCore] at htr; unfold Bits.toRat? at htr
  cases hd : decode a with
  | nan _ _ | inf _ => rw [hd] at htr; cases htr
  | finite s be m =>
    rw [hd, Value.toRat?_finite] at htr; cases htr
    have hbe_ne : be ≠ 0 := by
      rintro rfl; by_cases hm0 : m = 0
      · subst hm0; simp [Value.sig] at hq0
      · simp [Bits.isSubnormal, hd, Value.isSubnormal, Value.cls, hm0] at hns
    simp only [Value.sig_finite_pos _ _ hbe_ne, Value.qexp_finite_pos _ _ hbe_ne, Rat.mul_assoc]
    let e : Int := (be : Int) - f.bias - f.fracBits
    let x : Rat := ((2 ^ f.fracBits + m : Nat) : Rat) * (2 : Rat) ^ e
    have h1 : (2 : Rat) ^ (e + (f.fracBits : Nat)) ≤ x :=
      (Grid.pow_le_natMul e).mpr (Nat.le_add_right _ m)
    have h2 : (2 : Rat) ^ f.emin ≤ (2 : Rat) ^ (e + (f.fracBits : Nat)) :=
      RatPow.two_zpow_le (by unfold Format.emin; lia)
    have hnn : 0 ≤ x := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (RatPow.two_zpow_pos _))
    have habs : (Value.signRat s * x).abs = x := by
      cases s <;> simp only [Value.signRat, ↓reduceIte, Bool.false_eq_true, Rat.one_mul]
      · exact Rat.abs_of_nonneg hnn
      · rw [show (-1 : Rat) * x = -x by grind, Rat.abs_neg]; exact Rat.abs_of_nonneg hnn
    exact Rat.le_trans (Rat.le_trans h2 h1) (by rw [habs]; exact Rat.le_refl)

theorem subnormal_val_bounds (hsub : a.isSubnormal = true) :
    ∃ q : Rat, (ofIEEE a).val = .fin a.sign q ∧
      (if a.sign then -((2 : Rat) ^ f.emin) < q ∧ q < 0 else 0 < q ∧ q < (2 : Rat) ^ f.emin) := by
  have hv := decode_valid a
  cases hd : decode a with
  | nan _ _ | inf _ =>
    simp only [Bits.isSubnormal, hd, Value.isSubnormal, Value.cls] at hsub
    (try split at hsub) <;> cases hsub
  | finite s be m =>
    rw [hd] at hv
    simp only [Bits.isSubnormal, hd, Value.isSubnormal, Value.cls] at hsub
    have hbe0 : be = 0 := by split at hsub <;> simp_all
    subst hbe0
    have hm0 : m ≠ 0 := by split at hsub <;> simp_all
    have hs : a.sign = s := by rw [← Ref.decode_sign, hd]; rfl
    refine ⟨(Value.finite s 0 m : Value f).rat, by rw [hs]; exact val_toCore_finite a hd, ?_⟩
    let x : Rat := (m : Rat) * (2 : Rat) ^ (f.emin - f.fracBits)
    have hq_eq : (Value.finite s 0 m : Value f).rat = Value.signRat s * x := by
      simp [x, Value.rat, Value.toRat?_finite, Value.sig, Value.qexp, Format.emin, Rat.mul_assoc]
    have hx_pos : (0 : Rat) < x :=
      Rat.mul_pos (Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hm0)) (RatPow.two_zpow_pos _)
    have hx_lt : x < (2 : Rat) ^ f.emin := by
      simpa [show f.emin - (f.fracBits : Int) + (f.fracBits : Nat) = f.emin by lia] using
        (Grid.natMul_lt_pow (f.emin - f.fracBits)).mpr hv.2
    rw [hs, hq_eq]; cases s <;> simp [Value.signRat] <;> grind

end ImplicitBits

theorem normalRep_zero_or_abs_ge_minNormal {q : Rat} (h : NormalRep f.toCore q) :
    q = 0 ∨ (2 : Rat) ^ f.emin ≤ q.abs := by
  obtain ⟨⟨a⟩, ha⟩ := h
  let b : Bits f := a
  change (ofIEEE b).toNormalRat? = some q at ha
  cases hsub : b.isSubnormal
  · rw [bits_toNormalRat?_eq_toRat? ((isSubnormal_toCore b).trans hsub)] at ha
    exact (Classical.em (q = 0)).imp_right (normal_abs_ge_minNormal hsub ha)
  · unfold CoreBits.toNormalRat? at ha
    rw [(normVal?_none_iff b).mpr hsub] at ha; cases ha

end FormatBridge

end Soundness.Bridge
