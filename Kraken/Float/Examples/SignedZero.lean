/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.RNEPortaFloat
public import Kraken.Float.ArchFloatCore
public import Kraken.Float.NondetExactBridge

/-!
# IEEE-754 Signed Zero Semantics, RDN Zero-Sign Flip, and Kahan's Complex `csqrt` Branch Cut

Verifies against `RNEPortaFloat` and `ArchFloatCore`:
1. Format-polymorphic IEEE-754 signed-zero rules (`neg_zero_add_neg_zero_all_modes`,
   `cancel_zero_sign_rne_vs_rdn`, `zero_sub_ne_neg_at_pos_zero`, `div_by_signed_zero`,
   `sqrt_signed_zero`).
2. Kahan's complex `csqrt` branch cut on the negative real axis (`kahanCsqrt_upper_branch`,
   `kahanCsqrt_lower_branch`, `kahanCsqrt_continuity_separation`).
-/

@[expose] public section

namespace Kraken.Float.Examples.SignedZero

open Float.Model (Format)
open NondetFloatCore (Bits Val Representable F32 F64)
open ArchFloatCore (Mode RoundsMode RoundsWithFlush realizeMode zeroSign SignExact OverflowsToInf)
open NondetExactBridge

/-! ## Section 1: Bit-Level Zero, Negation, and `copysign` Helpers -/

theorem zero_sign_eq (f : Format) (s : Bool) : (Bits.zero f s).sign = s :=
  (bits_zero_fields f s).1

theorem neg_zero_ne_pos_zero (f : Format) : Bits.zero f true ≠ Bits.zero f false := fun h => by
  have := congrArg Bits.sign h
  simp [zero_sign_eq] at this

theorem bits_neg_zero (f : Format) (s : Bool) : (Bits.zero f s).neg = Bits.zero f (!s) := by
  refine bits_ext_fields ?_ ?_ ?_ <;> simp [bits_neg_fields, bits_zero_fields]

theorem bits_neg_neg {f : Format} (a : Bits f) : a.neg.neg = a := by
  refine bits_ext_fields ?_ ?_ ?_ <;> simp [bits_neg_fields]

theorem bits_copysign_fields {f : Format} (x y : Bits f) :
    (x.copysign y).sign = y.sign ∧ (x.copysign y).exp = x.exp ∧ (x.copysign y).mant = x.mant := by
  have : f.numBits = 1 + f.exponentBits + f.mantissaBitsWithoutImplicit := rfl
  have ⟨hxs, hxe, hxm⟩ := bits_abs_fields x
  have hextr (start len : Nat) (h : start + len < f.numBits) :
      (x.copysign y).raw.extractLsb' start len = x.abs.raw.extractLsb' start len := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [Bits.copysign, Bits.signMask, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
      BitVec.getLsbD_and, BitVec.getLsbD_intMin]
    simp [hi, show start + i < f.numBits by omega, show start + i + 1 ≠ f.numBits by omega]
  refine ⟨?_, (hextr _ _ (by omega)).trans hxe, (hextr _ _ (by omega)).trans hxm⟩
  simp only [Bits.copysign, Bits.sign, Bits.signMask, BitVec.msb_or, BitVec.msb_and,
    BitVec.msb_intMin, show 0 < f.numBits by omega, decide_true, Bool.and_true]
  change (x.abs.sign || y.sign) = y.sign
  simp [hxs]

theorem bits_copysign_eq_self {f : Format} {x y : Bits f} (h : x.sign = y.sign) :
    x.copysign y = x := by
  refine bits_ext_fields ?_ ?_ ?_ <;> simp [bits_copysign_fields, h]

theorem bits_copysign_eq_neg {f : Format} {x y : Bits f} (h : x.sign = !y.sign) :
    x.copysign y = x.neg := by
  refine bits_ext_fields ?_ ?_ ?_ <;> simp [bits_copysign_fields, bits_neg_fields, h]

theorem bits_eq_zero_of_val_fin_zero {f : Format} {r : Bits f} {s : Bool}
    (h : r.val = .fin s 0) : r = Bits.zero f s := by
  have hsign := bits_val_sign_eq h
  unfold Bits.val at h
  split at h
  · split at h <;> cases h
  · cases he0 : (r.exp == 0#_)
    · simp only [he0, Bool.false_eq_true, ↓reduceIte, Val.fin.injEq] at h
      have := Rat.mul_pos (Rat.natCast_lt_natCast.mpr
          (Nat.add_pos_left (Nat.two_pow_pos f.mantissaBitsWithoutImplicit) r.mant.toNat))
        (rat_zpow_pos ((r.exp.toNat : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit))
      cases hs : r.sign <;> simp [hs] at h <;> grind
    · simp only [he0, ↓reduceIte, Val.fin.injEq] at h
      have hmul0 : (r.mant.toNat : Rat) * (2 : Rat) ^ f.minExponent = 0 := by
        cases hs : r.sign <;> simp [hs] at h <;> grind
      have hzp := Rat.ne_of_gt (rat_zpow_pos f.minExponent)
      have hm0 : r.mant = 0#_ := BitVec.eq_of_toNat_eq (Rat.natCast_inj.mp (by
        simpa [Rat.mul_assoc, Rat.mul_inv_cancel _ hzp] using
          congrArg (· * ((2 : Rat) ^ f.minExponent)⁻¹) hmul0))
      refine bits_ext_fields ?_ ?_ ?_ <;> simp [bits_zero_fields, hsign, beq_iff_eq.mp he0, hm0]

/-! ## Section 2: Zero-Rounding Uniqueness Across `RNEPortaFloat` and `ArchFloatCore` -/

private theorem abs_zero : (0 : Rat).abs = 0 := by decide

theorem representable_zero (f : Format) : Representable f 0 :=
  ⟨Bits.zero f false, bits_toRat?_zero f false⟩

theorem not_overflowsToInf_zero (f : Format) (rm : Mode) : ¬ OverflowsToInf f rm 0 := by
  have := one_lt_maxFinite f
  have := rat_zpow_pos (NondetFloatCore.emax f - f.mantissaBitsWithoutImplicit - 1)
  have := abs_zero
  cases rm <;> unfold OverflowsToInf ArchFloatCore.halfMaxUlp <;> grind

theorem not_overflows_zero (f : Format) : ¬ RNEPortaFloat.Overflows f 0 :=
  not_overflowsToInf_zero f .rne

private theorem eq_zero_of_abs_le {q : Rat} (h : q.abs ≤ 0) : q = 0 := by
  unfold Rat.abs at h
  split at h <;> grind

private theorem eq_zero_of_sub_abs_le {rv : Rat}
    (h : (rv - 0).abs ≤ ((0 : Rat) - 0).abs) : rv = 0 := by
  rw [show rv - 0 = rv by grind, show (0 : Rat) - 0 = 0 by grind, abs_zero] at h
  exact eq_zero_of_abs_le h

theorem rounds_zero_eq {f : Format} {zs : Option Bool} {r : Bits f}
    (hr : RNEPortaFloat.Rounds f 0 zs r) : r = Bits.zero f (zs.getD false) := by
  unfold RNEPortaFloat.Rounds at hr
  cases hv : r.val with
  | nan => simp [hv] at hr
  | inf _ =>
    simp only [hv] at hr
    exact (not_overflows_zero f hr.2).elim
  | fin s rv =>
    simp only [hv] at hr
    rw [eq_zero_of_sub_abs_le (hr.2.2 0 (representable_zero f)).1,
      show s = zs.getD false by simpa [RNEPortaFloat.signRNE] using hr.1] at hv
    exact bits_eq_zero_of_val_fin_zero hv

theorem roundsMode_zero_eq {f : Format} {rm : Mode} {zs : Option Bool} {r : Bits f}
    (hr : RoundsMode f rm 0 zs r) : r = Bits.zero f (zeroSign rm zs) := by
  unfold RoundsMode at hr
  cases hv : r.val with
  | nan => simp [hv] at hr
  | inf _ =>
    simp only [hv] at hr
    exact (not_overflowsToInf_zero f rm hr.2).elim
  | fin s rv =>
    simp only [hv] at hr
    obtain ⟨hs, _, hb⟩ := hr
    have hrv0 : rv = 0 := by
      cases rm with
      | rne | rna =>
        exact eq_zero_of_sub_abs_le (hb (Bits.zero f false) 0 (bits_toRat?_zero f false)).1
      | rup | rdn =>
        have := hb.1
        have := hb.2 0 (representable_zero f) (by decide)
        grind
      | rtz => exact eq_zero_of_abs_le (by simpa [abs_zero] using hb.1)
      | rto =>
        have ⟨h1, h2⟩ := hb.1 0 (representable_zero f)
        have := h1 (by decide)
        have := h2 (by decide)
        grind
    rw [hrv0, show s = zeroSign rm zs by simpa [SignExact] using hs] at hv
    exact bits_eq_zero_of_val_fin_zero hv

theorem isTinyBefore_zero (f : Format) : ArchFloatCore.isTinyBefore f 0 = false := by
  simp [ArchFloatCore.isTinyBefore]

theorem isTinyAfter_zero (f : Format) (rm : Mode) : ArchFloatCore.isTinyAfter f rm 0 = false := by
  simp [ArchFloatCore.isTinyAfter]

theorem roundsWithFlush_zero_eq {f : Format} {rm : Mode} {flushOut tininessBefore : Bool}
    {zs : Option Bool} {r : Bits f}
    (hr : RoundsWithFlush f rm flushOut tininessBefore 0 zs r) :
    r = Bits.zero f (zeroSign rm zs) := by
  unfold RoundsWithFlush at hr
  cases tininessBefore <;> simp [isTinyBefore_zero, isTinyAfter_zero] at hr <;>
    exact roundsMode_zero_eq hr

/-! ## Section 3: IEEE-754 Signed-Zero Rules (Format-Polymorphic) -/

/-- `(-0.0) + (-0.0) = -0.0` across `RNEPortaFloat` and every `ArchFloatCore.Mode`. -/
theorem neg_zero_add_neg_zero_all_modes (f : Format) :
    RNEPortaFloat.add (Bits.zero f true) (Bits.zero f true)
      (fun r => r = Bits.zero f true ∧ r.sign = true) ∧
    ∀ (rm : Mode) (flushOut tininessBefore : Bool) (defNaN : Bits f),
      realizeMode f rm flushOut tininessBefore defNaN
        ((Bits.zero f true).val.add (Bits.zero f true).val)
        (fun r => r = Bits.zero f true ∧ r.sign = true) := by
  have hadd : (Bits.zero f true).val.add (Bits.zero f true).val = .fin 0 (some true) := by
    simp [bits_val_zero, Val.add]; grind
  refine ⟨?_, fun _ _ _ _ => ?_⟩
  · unfold RNEPortaFloat.add RNEPortaFloat.realize
    rw [hadd]
    exact fun _ hr =>
      let h : _ = Bits.zero f true := by simpa using rounds_zero_eq hr
      ⟨h, h ▸ zero_sign_eq f true⟩
  · unfold realizeMode
    rw [hadd]
    exact fun _ hr =>
      let h : _ = Bits.zero f true := by simpa [zeroSign] using roundsWithFlush_zero_eq hr
      ⟨h, h ▸ zero_sign_eq f true⟩

/-- Cancellation `x + (-x)` yields `+0.0` under `RNEPortaFloat` and `rm ≠ .rdn`,
but `-0.0` under `rm = .rdn`. -/
theorem cancel_zero_sign_rne_vs_rdn {f : Format} {x : Bits f} {q : Rat}
    (hx : x.toRat? = some q) (_hq : q ≠ 0) :
    RNEPortaFloat.add x x.neg (fun r => r = Bits.zero f false) ∧
    (∀ (rm : Mode) (flushOut tininessBefore : Bool) (defNaN : Bits f),
      rm ≠ .rdn →
      realizeMode f rm flushOut tininessBefore defNaN (x.val.add x.neg.val)
        (fun r => r = Bits.zero f false)) ∧
    (∀ (flushOut tininessBefore : Bool) (defNaN : Bits f),
      realizeMode f .rdn flushOut tininessBefore defNaN (x.val.add x.neg.val)
        (fun r => r = Bits.zero f true)) := by
  have hvnx : x.neg.val = .fin (!x.sign) (-q) := by
    have h := bits_toRat?_eq_some_iff.mp (bits_neg_toRat? hx)
    rwa [(bits_neg_fields x).1] at h
  have hadd : x.val.add x.neg.val = .fin 0 none := by
    rw [bits_toRat?_eq_some_iff.mp hx, hvnx]
    simp [Val.add, show x.sign ≠ !x.sign by cases x.sign <;> decide, show q + -q = 0 by grind]
  refine ⟨?_, fun rm _ _ _ hrm => ?_, fun _ _ _ => ?_⟩
  · unfold RNEPortaFloat.add RNEPortaFloat.realize
    rw [hadd]
    exact fun _ => rounds_zero_eq
  · unfold realizeMode
    rw [hadd]
    exact fun _ hr => by
      simpa [zeroSign, beq_eq_false_iff_ne.mpr hrm] using roundsWithFlush_zero_eq hr
  · unfold realizeMode
    rw [hadd]
    exact fun _ hr => by simpa [zeroSign] using roundsWithFlush_zero_eq hr

/-- `(+0.0) - (+0.0) = +0.0 ≠ -0.0 = -(+0.0)` under `RNEPortaFloat`. -/
theorem zero_sub_ne_neg_at_pos_zero (f : Format) :
    RNEPortaFloat.sub (Bits.zero f false) (Bits.zero f false)
      (fun r => r = Bits.zero f false ∧ r ≠ (Bits.zero f false).neg) := by
  unfold RNEPortaFloat.sub RNEPortaFloat.add RNEPortaFloat.realize
  rw [bits_neg_zero, Bool.not_false,
    show (Bits.zero f false).val.add (Bits.zero f true).val = .fin 0 none by
      simp [bits_val_zero, Val.add]; grind]
  exact fun _ hr => let h := rounds_zero_eq hr; ⟨h, h ▸ (neg_zero_ne_pos_zero f).symm⟩

private theorem pack_pow2_toRat? (f : Format) (s : Bool) (k : Nat)
    (hlt : f.exponentBias + k < 2 ^ f.exponentBits - 1) :
    (packBits f s (BitVec.ofNat f.exponentBits (f.exponentBias + k)) 0#_).toRat? =
      some (if s then -((2 : Rat) ^ (k : Int)) else (2 : Rat) ^ (k : Int)) := by
  have := bias_pos f
  have hne0 : f.exponentBias + k ≠ 0 := by omega
  change (packBits f s (BitVec.ofNat f.exponentBits (f.exponentBias + k))
    (BitVec.ofNat f.mantissaBitsWithoutImplicit 0)).toRat? = _
  rw [packBits_ofNat_toRat? f s hlt (Nat.two_pow_pos _)]
  simp only [hne0, ↓reduceIte, Nat.add_zero]
  rw [rat_pow2_mul, show (f.mantissaBitsWithoutImplicit : Int) +
    (((f.exponentBias + k : Nat) : Int) - f.exponentBias -
      f.mantissaBitsWithoutImplicit) = k by omega]

/-- Canonical `+1.0` bit pattern in any IEEE-754 `Format`. -/
def bitsOne (f : Format) : Bits f :=
  packBits f false (BitVec.ofNat f.exponentBits f.exponentBias) 0#_

theorem bitsOne_toRat? (f : Format) : (bitsOne f).toRat? = some 1 := by
  have := bias_pos f; have := two_pow_expBits f
  exact pack_pow2_toRat? f false 0 (by omega)

/-- `1.0 / (+0.0) = +∞` and `1.0 / (-0.0) = -∞` across `RNEPortaFloat` and every `Mode`. -/
theorem div_by_signed_zero (f : Format) :
    RNEPortaFloat.div (bitsOne f) (Bits.zero f false) (fun r => r = Bits.inf f false) ∧
    RNEPortaFloat.div (bitsOne f) (Bits.zero f true) (fun r => r = Bits.inf f true) ∧
    ∀ (rm : Mode) (flushOut tininessBefore : Bool) (defNaN : Bits f) (s : Bool),
      realizeMode f rm flushOut tininessBefore defNaN
        ((bitsOne f).val.div (Bits.zero f s).val) (fun r => r = Bits.inf f s) := by
  have h1 := bitsOne_toRat? f
  have hv1 : (bitsOne f).val = .fin false 1 := by
    simpa [bits_sign_of_toRat?_pos h1 (by decide)] using bits_toRat?_eq_some_iff.mp h1
  have hdiv (s : Bool) : (bitsOne f).val.div (Bits.zero f s).val = .inf s := by
    simp [hv1, bits_val_zero, Val.div]
  exact ⟨by simp [RNEPortaFloat.div, RNEPortaFloat.realize, hdiv, Val.exact],
    by simp [RNEPortaFloat.div, RNEPortaFloat.realize, hdiv, Val.exact],
    fun _ _ _ _ s => by simp [realizeMode, hdiv, Val.exact]⟩

/-- `sqrt(±0.0) = ±0.0` across `RNEPortaFloat` and every `ArchFloatCore.Mode`. -/
theorem sqrt_signed_zero (f : Format) (s : Bool) :
    RNEPortaFloat.sqrt (Bits.zero f s) (fun r => r = Bits.zero f s) ∧
    ∀ (rm : Mode) (flushOut tininessBefore : Bool) (defNaN : Bits f),
      realizeMode f rm flushOut tininessBefore defNaN
        (Bits.zero f s).val.sqrt (fun r => r = Bits.zero f s) := by
  have hsq : (Bits.zero f s).val.sqrt = .fin 0 (some s) := by simp [bits_val_zero, Val.sqrt]
  refine ⟨?_, fun _ _ _ _ => ?_⟩
  · unfold RNEPortaFloat.sqrt RNEPortaFloat.realize; rw [hsq]; exact fun _ => rounds_zero_eq
  · unfold realizeMode; rw [hsq]
    exact fun _ hr => by simpa [zeroSign] using roundsWithFlush_zero_eq hr

/-! ## Section 4: Kahan's Complex `csqrt` Branch-Cut Continuity on the Negative Real Axis -/

/-- Kahan's complex square root on the negative real axis (`x < 0`, `y = ±0.0`). -/
def kahanCsqrtNegReal {f : Format} (x y : Bits f) (Q : Bits f × Bits f → Prop) : Prop :=
  RNEPortaFloat.sqrt x.neg (fun r => Q (Bits.zero f false, r.copysign y))

/-- Flushing `-0.0` to `+0.0`. -/
def flushNegZero {f : Format} (y : Bits f) : Bits f :=
  if y == Bits.zero f true then Bits.zero f false else y

private theorem neg_sqrt_of_neg {f : Format} {x : Bits f} {q : Rat}
    (hx : x.toRat? = some q) (hq : q < 0) : x.neg.val.sqrt = .sqrt (-q) := by
  have hnq := bits_neg_toRat? hx
  have hv : x.neg.val = .fin false (-q) := by
    simpa [bits_sign_of_toRat?_pos hnq (by grind)] using bits_toRat?_eq_some_iff.mp hnq
  simp [hv, Val.sqrt, show -q ≠ 0 by grind]

private theorem sqrt_sign_false {f : Format} {x : Rat} {r : Bits f}
    (hr : RNEPortaFloat.SqrtRounds f x r) : r.sign = false := by
  unfold RNEPortaFloat.SqrtRounds at hr
  cases hv : r.val with
  | fin s _ => cases s with
    | false => exact bits_val_sign_eq hv
    | true => simp [hv] at hr
  | _ => simp [hv] at hr

/-- Upper branch (`y = +0.0`) of Kahan's complex `csqrt` for `x < 0`. -/
theorem kahanCsqrt_upper_branch {f : Format} {x : Bits f} {q : Rat}
    (hx : x.toRat? = some q) (hq : q < 0) :
    kahanCsqrtNegReal x (Bits.zero f false)
      (fun res => res.1 = Bits.zero f false ∧ res.2.sign = false ∧
        RNEPortaFloat.SqrtRounds f (-q) res.2) := by
  unfold kahanCsqrtNegReal RNEPortaFloat.sqrt RNEPortaFloat.realize
  rw [neg_sqrt_of_neg hx hq]
  intro r hr; have hrs := sqrt_sign_false hr
  rw [bits_copysign_eq_self (by rw [hrs, zero_sign_eq])]; exact ⟨rfl, hrs, hr⟩

/-- Lower branch (`y = -0.0`) of Kahan's complex `csqrt` for `x < 0`. -/
theorem kahanCsqrt_lower_branch {f : Format} {x : Bits f} {q : Rat}
    (hx : x.toRat? = some q) (hq : q < 0) :
    kahanCsqrtNegReal x (Bits.zero f true)
      (fun res => res.1 = Bits.zero f false ∧ res.2.sign = true ∧
        RNEPortaFloat.SqrtRounds f (-q) res.2.neg) := by
  unfold kahanCsqrtNegReal RNEPortaFloat.sqrt RNEPortaFloat.realize
  rw [neg_sqrt_of_neg hx hq]
  intro r hr; have hrs := sqrt_sign_false hr
  rw [bits_copysign_eq_neg (by rw [hrs, zero_sign_eq]; rfl)]
  exact ⟨rfl, by simp [bits_neg_fields, hrs], by simpa [bits_neg_neg] using hr⟩

/-- Concrete `-4.0` in any format with `3 ≤ f.exponentBits`. -/
def negFour (f : Format) : Bits f :=
  packBits f true (BitVec.ofNat f.exponentBits (f.exponentBias + 2)) 0#_

/-- Concrete `+2.0` in any format with `3 ≤ f.exponentBits`. -/
def posTwo (f : Format) : Bits f :=
  packBits f false (BitVec.ofNat f.exponentBits (f.exponentBias + 1)) 0#_

/-- Concrete `-2.0` in any format with `3 ≤ f.exponentBits`. -/
def negTwo (f : Format) : Bits f :=
  (posTwo f).neg

private theorem bias_ge_three {f : Format} (he : 3 ≤ f.exponentBits) : 3 ≤ f.exponentBias := by
  unfold Format.exponentBias
  have : 4 ≤ 2 ^ (f.exponentBits - 1) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ f.exponentBits - 1)
  omega

theorem negFour_toRat? {f : Format} (he : 3 ≤ f.exponentBits) :
    (negFour f).toRat? = some (-4) := by
  have := bias_ge_three he; have := two_pow_expBits f
  exact pack_pow2_toRat? f true 2 (by omega)

theorem posTwo_toRat? {f : Format} (he : 3 ≤ f.exponentBits) :
    (posTwo f).toRat? = some 2 := by
  have := bias_ge_three he; have := two_pow_expBits f
  exact pack_pow2_toRat? f false 1 (by omega)

private theorem sqrt_four_eq_two {f : Format} (he : 3 ≤ f.exponentBits) {r : Bits f}
    (hr : RNEPortaFloat.SqrtRounds f 4 r) : r = posTwo f := by
  unfold RNEPortaFloat.SqrtRounds at hr
  cases hv : r.val with
  | fin s rv =>
    cases s with
    | true => simp [hv] at hr
    | false =>
      simp only [hv] at hr
      obtain ⟨hrv0, hcmp⟩ := hr
      have ⟨hlt, hgt, _⟩ := hcmp 2 ⟨posTwo f, posTwo_toRat? he⟩ (by decide)
      have hrv2 : rv = 2 := by
        by_cases h1 : 2 < rv
        · have := hlt h1
          have := Rat.mul_pos (show (0 : Rat) < rv - 2 by grind)
            (show (0 : Rat) < rv + 6 by grind)
          grind
        · by_cases h2 : rv < 2
          · have := hgt h2
            have := Rat.mul_pos (show (0 : Rat) < 2 - rv by grind)
              (show (0 : Rat) < rv + 6 by grind)
            grind
          · grind
      exact bits_toRat?_inj_of_ne_zero (by decide)
        (by simp [Bits.toRat?, hv, hrv2]) (posTwo_toRat? he)
  | _ => simp [hv] at hr

theorem kahanCsqrt_negFour_separation {f : Format} (he : 3 ≤ f.exponentBits) :
    kahanCsqrtNegReal (negFour f) (Bits.zero f false)
      (fun res => res = (Bits.zero f false, posTwo f)) ∧
    kahanCsqrtNegReal (negFour f) (Bits.zero f true)
      (fun res => res = (Bits.zero f false, negTwo f)) ∧
    kahanCsqrtNegReal (negFour f) (flushNegZero (Bits.zero f true))
      (fun res => res = (Bits.zero f false, posTwo f)) ∧
    (Bits.zero f false, posTwo f) ≠ (Bits.zero f false, negTwo f) := by
  have hsq4 : (negFour f).neg.val.sqrt = .sqrt 4 := by
    simpa using neg_sqrt_of_neg (negFour_toRat? he) (by decide)
  have hps2 := bits_sign_of_toRat?_pos (posTwo_toRat? he) (by decide)
  have hrun {s : Bool} {v : Bits f} (h : (posTwo f).copysign (Bits.zero f s) = v) :
      kahanCsqrtNegReal (negFour f) (Bits.zero f s) (fun res => res = (Bits.zero f false, v)) := by
    unfold kahanCsqrtNegReal RNEPortaFloat.sqrt RNEPortaFloat.realize; rw [hsq4]
    exact fun _ hr => by dsimp; rw [sqrt_four_eq_two he hr, h]
  have hup := hrun (bits_copysign_eq_self (by rw [hps2, zero_sign_eq]))
  exact ⟨hup, hrun (bits_copysign_eq_neg (by rw [hps2, zero_sign_eq]; rfl)),
    by simpa [flushNegZero] using hup, fun h => by
      have := congrArg (fun p => p.2.sign) h; simp [negTwo, bits_neg_fields, hps2] at this⟩

/-- Flushing `-0.0 → +0.0` collapses the lower branch onto the upper branch for every format,
with concrete separation witnesses on `F32` and `F64` at `x = -4.0`. -/
theorem kahanCsqrt_continuity_separation :
    (∀ (f : Format) (x : Bits f) (Q : Bits f × Bits f → Prop),
      kahanCsqrtNegReal x (flushNegZero (Bits.zero f true)) Q ↔
        kahanCsqrtNegReal x (Bits.zero f false) Q) ∧
    (kahanCsqrtNegReal (negFour Format.binary32) (Bits.zero Format.binary32 false)
      (fun res : F32 × F32 => res = (Bits.zero Format.binary32 false, posTwo Format.binary32)) ∧
     kahanCsqrtNegReal (negFour Format.binary32) (Bits.zero Format.binary32 true)
      (fun res : F32 × F32 => res = (Bits.zero Format.binary32 false, negTwo Format.binary32)) ∧
     (Bits.zero Format.binary32 false, posTwo Format.binary32) ≠
      (Bits.zero Format.binary32 false, negTwo Format.binary32)) ∧
    (kahanCsqrtNegReal (negFour Format.binary64) (Bits.zero Format.binary64 false)
      (fun res : F64 × F64 => res = (Bits.zero Format.binary64 false, posTwo Format.binary64)) ∧
     kahanCsqrtNegReal (negFour Format.binary64) (Bits.zero Format.binary64 true)
      (fun res : F64 × F64 => res = (Bits.zero Format.binary64 false, negTwo Format.binary64)) ∧
     (Bits.zero Format.binary64 false, posTwo Format.binary64) ≠
      (Bits.zero Format.binary64 false, negTwo Format.binary64)) := by
  let h32 := kahanCsqrt_negFour_separation (f := .binary32) (by decide)
  let h64 := kahanCsqrt_negFour_separation (f := .binary64) (by decide)
  exact ⟨fun _ _ _ => by simp [flushNegZero],
    ⟨h32.1, h32.2.1, h32.2.2.2⟩, ⟨h64.1, h64.2.1, h64.2.2.2⟩⟩

end Kraken.Float.Examples.SignedZero

end
