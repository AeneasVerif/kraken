/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Soundness.Bridge
public import Kraken.Float.NondetFloat
public import Kraken.Float.NondetMaybeFlushFloat
public import Kraken.Float.NondetFlushFloat
public import IEEEFloat.Spec.Generic
import IEEEFloat.Theory.Tininess
import IEEEFloat.Theory.SqrtNoTie
import IEEEFloat.Theory.ToInt
import IEEEFloat.Theory.Characterisation

public section

/-!
# Rounding, Square-Root, Tininess (`afterTinyBound`), and Integer-Conversion Soundness

Proves `roundBitsWith`, `isTinyWith`, `Spec.sqrtPosWith`, `Spec.roundInt`, and `Spec.truncate`
satisfy `NondetFloat`, `NondetMaybeFlushFloat`, `NondetFlushFloat` (`afterTinyBound`), and
`IntRnd` specifications across all 6 rounding modes and both tininess rules.
-/

namespace Soundness.Round

open IEEEFloat IEEEFloat.Grid IEEEFloat.RatPow Soundness.Bridge
open NondetFloatCore (afterTinyBound IntRnd ratTrunc SignOk)

private theorem sq_le_sq {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) : a * a ≤ b * b :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h ha)
    (Rat.mul_le_mul_of_nonneg_right h (Rat.le_trans ha h))

private theorem sq_lt_sq {a b : Rat} (ha : 0 ≤ a) (h : a < b) : a * a < b * b :=
  Std.lt_of_le_of_lt (Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt h) ha)
    (Rat.mul_lt_mul_of_pos_right h (by grind))

private theorem floor_toNat_cast {x : Rat} (hx : 0 ≤ x) :
    ((x.floor.toNat : Nat) : Rat) = (x.floor : Rat) := by
  rw [← Rat.intCast_natCast, Int.toNat_of_nonneg (Rat.le_floor_iff.mpr (by simpa using hx))]

private theorem floor_toNat_lt {x : Rat} {n : Nat} (hx : 0 ≤ x) (hlt : x < n) :
    x.floor.toNat < n :=
  Rat.natCast_lt_natCast.mp <| floor_toNat_cast hx ▸ Std.lt_of_le_of_lt (Rat.floor_le x) hlt

private theorem floor_toNat_eq_of_bounds {x : Rat} {k : Nat} (h1 : (k : Rat) ≤ x) (h2 : x < ((k +
    1 : Nat) : Rat)) :
    x.floor.toNat = k := by
  have := Rat.le_floor_iff.mpr (show ((k : Int) : Rat) ≤ x by rwa [Rat.intCast_natCast])
  have := Rat.floor_lt_iff.mpr (show x < (((k + 1 : Nat) : Int) : Rat) by rwa [Rat.intCast_natCast])
  lia

private theorem natCast_sub_one {n : Nat} (h : 1 ≤ n) : ((n - 1 : Nat) : Rat) = (n : Rat) - 1 := by
  have h1 : ((n - 1 + 1 : Nat) : Rat) = n := by rw [Nat.sub_add_cancel h]
  rw [Rat.natCast_add] at h1; grind

private theorem abs_signRat_mul (s : Bool) {x : Rat} (hx : 0 ≤ x) : (Value.signRat s * x).abs =
    x := by
  cases s <;> simp only [Value.signRat, ↓reduceIte, Bool.false_eq_true, Rat.one_mul]
  · exact Rat.abs_of_nonneg hx
  · rw [show (-1 : Rat) * x = -x by grind, Rat.abs_neg]; exact Rat.abs_of_nonneg hx

private theorem two_zpow_double (e : Int) : (2 : Rat) ^ (2 * e) = (2 : Rat) ^ e * (2 : Rat) ^ e :=
    by
  rw [← two_zpow_add]; congr 1; lia

private theorem roundToInt_natCast (rm : RoundingMode) (neg : Bool) (n : Nat) :
    roundToInt rm neg (n : Rat) = n := by
  have hfl : (n : Rat).floor.toNat = n := by rw [← Rat.intCast_natCast, Rat.floor_intCast]; rfl
  unfold roundToInt; simp only [hfl, Rat.sub_self, show (0 : Rat) < 1 / 2 by grind]
  cases rm <;> simp

private theorem roundToInt_bounds (rm : RoundingMode) (s : Bool) {x : Rat} (hx : 0 ≤ x) :
    ((roundToInt rm s x : Nat) : Rat) - 1 < x ∧ x < ((roundToInt rm s x : Nat) : Rat) + 1 := by
  have hfl := Rat.floor_le x; have hlt := Rat.lt_floor_add_one x; have hc := floor_toNat_cast hx
  rcases roundToInt_cases rm s x with heq | heq <;> rw [heq]
  · rw [hc]; grind
  · rw [Rat.natCast_add, hc]; simp only [Rat.natCast_ofNat]
    by_cases hint : x = x.floor
    · exfalso; unfold roundToInt at heq; dsimp only at heq
      rw [show x - (x.floor.toNat : Rat) = 0 by rw [hc, hint]; grind] at heq
      cases rm <;> simp at heq <;>
        all_goals first | lia | grind | (split at heq <;> first | lia | grind)
    · grind

private theorem sqrtCandidates_spec {x : Rat} (hx : 0 < x) (Q : Int) :
    let c := Spec.sqrtCandidates x Q
    0 ≤ c.1 ∧ c.1 * c.1 ≤ x ∧ x < c.2.1 * c.2.1 ∧
    c.1 = (c.2.2 : Rat) * (2 : Rat) ^ Q ∧
    c.2.1 = ((c.2.2 + 1 : Nat) : Rat) * (2 : Rat) ^ Q := by
  unfold Spec.sqrtCandidates; dsimp only
  have h2Qp := two_zpow_pos (2 * Q)
  have hxQ : 0 ≤ x / (2 : Rat) ^ (2 * Q) := div_nonneg' (Rat.le_of_lt hx) h2Qp
  let n := (x / (2 : Rat) ^ (2 * Q)).floor.toNat
  have hc := floor_toNat_cast hxQ
  have hle_n : (n : Rat) ≤ x / (2 : Rat) ^ (2 * Q) := hc ▸ Rat.floor_le _
  have hlt_n : x / (2 : Rat) ^ (2 * Q) < (n : Rat) + 1 := by
    rw [hc]; simpa [Rat.intCast_add] using Rat.lt_floor_add_one _
  let m := Nat.sqrt n
  have hsq : ∀ k : Nat, ((k : Rat) * 2 ^ Q) * ((k : Rat) * 2 ^ Q) =
      ((k * k : Nat) : Rat) * 2 ^ (2 * Q) := fun k => by
        rw [two_zpow_double, Rat.natCast_mul]; grind
  refine ⟨natMul_pow_nonneg m Q, ?_, ?_, rfl, by rw [Rat.natCast_add]; rfl⟩
  · rw [hsq]; conv => rhs; rw [← Rat.div_mul_cancel (a := x) (Rat.ne_of_gt h2Qp)]
    rw [mul_pow_le_iff]; exact Rat.le_trans (Rat.natCast_le_natCast.mpr (Nat.sqrt_le n)) hle_n
  · rw [show ((m : Rat) + 1) = ((m + 1 : Nat) : Rat) by rw [Rat.natCast_add]; rfl, hsq]
    conv => lhs; rw [← Rat.div_mul_cancel (a := x) (Rat.ne_of_gt h2Qp)]
    rw [mul_pow_lt_iff]
    have hlt' : ((n + 1 : Nat) : Rat) ≤ (((m + 1) * (m + 1) : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.lt_succ_sqrt n)
    rw [Rat.natCast_add] at hlt'; grind

private theorem two_zpow_E_le_sqrtLo {x : Rat} (hx : 0 < x) (k : Nat) :
    (2 : Rat) ^ Int.fdiv (floorLog2 x) 2 ≤
      (Spec.sqrtCandidates x (Int.fdiv (floorLog2 x) 2 - k)).1 := by
  let E := Int.fdiv (floorLog2 x) 2
  obtain ⟨_, _, hc2_sq, hc1_eq, hc2_eq⟩ := sqrtCandidates_spec hx (E - k)
  have h2E : (2 : Rat) ^ E = ((2 ^ k : Nat) : Rat) * 2 ^ (E - k) := by
    rw [← pow_add_nat]; congr 1; lia
  change (2 : Rat) ^ E ≤ (Spec.sqrtCandidates x (E - k)).1
  rw [hc1_eq, h2E, mul_pow_le_iff, Rat.natCast_le_natCast]
  false_or_by_contra; rename_i hlt
  have hc2_le : (Spec.sqrtCandidates x (E - k)).2.1 ≤ (2 : Rat) ^ E := by
    rw [hc2_eq, h2E, mul_pow_le_iff]; exact_mod_cast (show _ ≤ 2 ^ k by lia)
  have hsq := sq_le_sq (by rw [hc2_eq]; exact natMul_pow_nonneg _ _) hc2_le
  rw [← two_zpow_double] at hsq; have := (Spec.sqrtNoTie_E_bounds hx).1; grind

theorem rounds_gradual_to_maybeFlush {fm : NondetFloatCore.Format} {q : Rat} {zs : Option Bool}
    {r : NondetFloatCore.Bits fm} (h : NondetFloat.Rounds fm q zs r) :
    NondetMaybeFlushFloat.Rounds fm q zs r := by
  unfold NondetFloat.Rounds NondetMaybeFlushFloat.Rounds at *
  cases hv : r.val with
  | fin _ _ => rw [hv] at h; exact ⟨h.1, Or.inl h.2⟩
  | _ => rw [hv] at h; exact h

theorem sqrtRounds_gradual_to_maybeFlush {fm : NondetFloatCore.Format} {x : Rat}
    {r : NondetFloatCore.Bits fm} (h : NondetFloat.SqrtRounds fm x r) :
    NondetMaybeFlushFloat.SqrtRounds fm x r :=
  let ⟨rv, hrv, hbr⟩ := h; ⟨rv, hrv, Or.inl hbr⟩

section NoWF
variable {f : Format}

private theorem bits_sign_encode {v : Value f} (hv : v.Valid) : (encode v).sign = v.sign := by
  have := Ref.decode_sign (encode v); rw [decode_encode hv] at this; exact this.symm

private theorem bits_toRat?_encode {v : Value f} (hv : v.Valid) : (encode v).toRat? = v.toRat? := by
  unfold Bits.toRat?; rw [decode_encode hv]

private theorem overflowValue_cases (rm : RoundingMode) (s : Bool) :
    overflowValue f rm s = .inf s ∨ overflowValue f rm s = Value.maxFinite f s := by
  cases rm <;> cases s <;> simp [overflowValue]

private theorem rmag_ge_emin_of_ge (rm : RoundingMode) {q : Rat} (hq : q ≠ 0)
    (hge : (2 : Rat) ^ f.emin ≤ q.abs) :
    let Qu := floorLog2 q.abs - (f.fracBits : Int)
    (2 : Rat) ^ f.emin ≤
      (roundToInt rm (decide (q < 0)) (q.abs / (2 : Rat) ^ Qu) : Rat) * (2 : Rat) ^ Qu := by
  intro Qu
  have ha := abs_pos_of_ne hq
  have hE := le_floorLog2_of_pow_le ha hge
  have hfl : 2 ^ f.fracBits ≤ (q.abs / (2 : Rat) ^ Qu).floor.toNat := by
    have hcell : cellQ f q.abs = Qu := quantumExp_of_le hE
    rw [← hcell]; exact cellT_ge ha hE
  have hmu : 2 ^ f.fracBits ≤ roundToInt rm (decide (q < 0)) (q.abs / (2 : Rat) ^ Qu) := by
    have := roundToInt_cases rm (decide (q < 0)) (q.abs / (2 : Rat) ^ Qu); lia
  exact Rat.le_trans (two_zpow_le (show f.emin ≤ Qu + (f.fracBits : Nat) by lia))
    ((pow_le_natMul Qu).mpr hmu)

private theorem sqrtChoose_ge_emin_of_ge (rm : RoundingMode) {x : Rat} (hx : 0 < x)
    (hge : (2 : Rat) ^ (2 * f.emin) ≤ x) :
    let Qu := Int.fdiv (floorLog2 x) 2 - (f.fracBits : Int)
    (2 : Rat) ^ f.emin ≤ (Spec.sqrtChoose rm x Qu).1 := by
  intro Qu
  have hEm : f.emin ≤ Int.fdiv (floorLog2 x) 2 := by
    have := le_floorLog2_of_pow_le hx hge
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]; lia
  obtain ⟨_, _, _, hc1_eq, hc2_eq⟩ := sqrtCandidates_spec hx Qu
  have hc1_ge : (2 : Rat) ^ f.emin ≤ (Spec.sqrtCandidates x Qu).1 :=
    Rat.le_trans (two_zpow_le hEm) (two_zpow_E_le_sqrtLo hx f.fracBits)
  have hc1_le : (Spec.sqrtCandidates x Qu).1 ≤ (Spec.sqrtCandidates x Qu).2.1 := by
    rw [hc1_eq, hc2_eq, mul_pow_le_iff]; exact_mod_cast Nat.le_succ _
  rcases Spec.sqrt_nearest_choose_cases rm x Qu with h | h <;> rw [h] <;> grind

theorem isTinyWith_abs_lt_emin (t : Tininess) (rm : RoundingMode)
    {q : Rat} (hq : q ≠ 0) (h : isTinyWith t f rm q = true) : q.abs < (2 : Rat) ^ f.emin := by
  cases t with
  | beforeRounding => have := of_decide_eq_true h; unfold Rat.abs; split <;> grind
  | afterRounding =>
    unfold isTinyWith isTiny at h; dsimp only at h; rw [abs_eq_ite] at h
    have := of_decide_eq_true h; false_or_by_contra; rename_i hge
    have := rmag_ge_emin_of_ge (f := f) rm hq (Rat.not_lt.mp hge); grind

theorem sqrtTiny_lt_two_emin (t : Tininess) (rm : RoundingMode)
    {x : Rat} (hx : 0 < x) (h : Spec.sqrtTiny t f rm x = true) : x < (2 : Rat) ^ (2 * f.emin) := by
  cases t with
  | beforeRounding => exact of_decide_eq_true h
  | afterRounding =>
    have := of_decide_eq_true h; false_or_by_contra; rename_i hge
    have := sqrtChoose_ge_emin_of_ge (f := f) rm hx (Rat.not_lt.mp hge); grind

theorem isSubnormal_of_pos_lt_emin {a : Bits f} (ha : a.isFinite = true)
    (hpos : 0 < (decode a).rat) (hlt : (decode a).rat < (2 : Rat) ^ f.emin) :
    a.isSubnormal = true := by
  have hd := Spec.decode_eq_of_isFinite ha
  unfold Bits.isSubnormal; rw [hd] at hpos hlt ⊢; simp only [Value.isSubnormal, Value.cls]
  by_cases hbe : a.bexp = 0
  · by_cases hfr : a.frac = 0
    · simp [hbe, hfr, Value.rat, Value.toRat?, Value.sig] at hpos
    · simp [hbe, hfr]
  · exfalso
    have hs : a.sign = false := by
      cases hs' : a.sign
      · rfl
      · have := Spec.rat_nonpos_of_sign_true (f := f) (v :=
          Value.finite a.sign a.bexp a.frac) hs'; grind
    simp only [hs, Value.rat, Value.toRat?_finite, Option.getD_some, Value.sig_finite_pos _ _ hbe,
      Value.qexp_finite_pos _ _ hbe, Value.signRat, Bool.false_eq_true, ↓reduceIte,
          Rat.one_mul] at hlt
    have h1 := (pow_le_natMul ((a.bexp : Int) - f.bias - f.fracBits)).mpr (Nat.le_add_right (2 ^
        f.fracBits) a.frac)
    have h2 : (2 : Rat) ^ f.emin ≤ (2 : Rat) ^ (((a.bexp : Int) - f.bias - f.fracBits) +
        (f.fracBits : Nat)) :=
      two_zpow_le (by unfold Format.emin; lia)
    grind

/-! ## Float-to-Integer Approximation Soundness -/

theorem ratTrunc_eq_truncate (v : Value f) : ratTrunc v.rat = Spec.truncate f v := by
  unfold ratTrunc; split
  · exact (Spec.truncate_of_nonneg ‹_›).symm
  · rw [Spec.truncate_of_nonpos (by grind)]
    have h1 := Rat.floor_le (-v.rat); have h2 := Rat.lt_floor_add_one (-v.rat)
    have h3 : v.rat.ceil ≤ -(-v.rat).floor := Rat.ceil_le_iff.mpr (by rw [Rat.intCast_neg]; grind)
    have h4 : -(-v.rat).floor - 1 < v.rat.ceil :=
      Rat.lt_ceil_iff.mpr (by rw [Rat.intCast_sub, Rat.intCast_neg]; simp at h2; grind)
    lia

theorem intRnd_trunc_iff_truncate (v : Value f) (t : Int) :
    IntRnd.trunc v.rat t ↔ Spec.truncate f v = t := by
  rw [IntRnd.trunc, ← ratTrunc_eq_truncate, eq_comm]

theorem roundInt_intRnd_dyn (rm : RoundingMode) (v : Value f) :
    IntRnd.dyn v.rat (Spec.roundInt f rm v) := by
  rw [intRnd_dyn_iff_strict]
  by_cases hrm : rm = .towardZero
  · subst hrm; exact ((intRnd_trunc_iff_strict _ _).mp ((intRnd_trunc_iff_truncate v _).mpr rfl)).1
  · have hdef : Spec.roundInt f rm v =
        if v.sign then -((roundToInt rm true (-v.rat) : Nat) : Int)
        else (roundToInt rm false v.rat : Int) := by
      cases rm <;> first | exact absurd rfl hrm | rfl
    rw [hdef]
    cases hs : v.sign with
    | false =>
      simpa [Rat.intCast_natCast] using
        roundToInt_bounds rm false (Spec.rat_nonneg_of_sign_false hs)
    | true =>
      have ⟨_, _⟩ := roundToInt_bounds rm true (show 0 ≤ -v.rat by
        have := Spec.rat_nonpos_of_sign_true hs; grind)
      simp only [↓reduceIte, Rat.intCast_neg, Rat.intCast_natCast]; grind

private theorem two_zpow_emin_eq_frac :
    (2 : Rat) ^ f.emin = ((2 ^ f.fracBits : Nat) : Rat) * (2 : Rat) ^ (f.emin - f.fracBits) := by
  rw [← pow_add_nat]; congr 1; lia

end NoWF

section General
variable {f : Format} [hf : f.IsWF]

private theorem two_zpow_emin_eq_p :
    (2 : Rat) ^ f.emin = ((2 ^ f.p : Nat) : Rat) * (2 : Rat) ^ (f.emin - f.fracBits - 1) := by
  have := p_eq hf.wf; rw [← pow_add_nat]; congr 1; lia

private theorem two_pow_p_sub_one_odd : (2 ^ f.p - 1) % 2 = 1 := by
  have := p_eq hf.wf
  have : 2 ∣ 2 ^ f.p := by rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
  have : 0 < 2 ^ f.p := Nat.two_pow_pos _; lia

theorem zero_valid (s : Bool) : (Value.zero s : Value f).Valid :=
  ⟨by have := Bits.zero_ne_maxBExp (f := f) (by have := hf.wf.1; lia); lia, Nat.two_pow_pos _⟩

theorem zero_sign (s : Bool) : (Spec.zero f s).sign = s := by
  rw [Spec.zero, bits_sign_encode (zero_valid s)]; rfl

theorem zero_isZero (s : Bool) : (Spec.zero f s).isZero = true := Spec.zero_isZero hf.wf s

theorem isZero_iff_toRat?_eq_zero (r : Bits f) : r.isZero = true ↔ r.toRat? = some 0 := by
  have _ := hf.wf; constructor
  · intro hz
    have hfin := Bits.isFinite_of_isZero hz
    have hr0 := Spec.rat_eq_zero_of_isZero hz
    rw [Bits.toRat?, Spec.decode_eq_of_isFinite hfin] at *
    simpa [Value.rat, Value.toRat?_finite] using hr0
  · intro h; unfold Bits.toRat? at h
    cases hd : decode r with
    | inf _ | nan _ _ => simp [hd, Value.toRat?] at h
    | finite _ _ _ =>
      exact Spec.isZero_of_rat_eq_zero (by simp [Bits.isFinite, hd,
          Value.isFinite]) (by rw [Value.rat, h]; rfl)

/-! ## Gradual-Underflow (`NondetFloat`) & Maybe-Flush (`NondetMaybeFlushFloat`) Rounding -/

/-- Every rounding mode in `IEEEFloat.RoundingMode` satisfies gradual `NondetFloat.Rounds`. -/
theorem round_rounds_gradual (rm : RoundingMode) (q : Rat) (hq : q ≠ 0) (zs : Option Bool) :
    NondetFloat.Rounds f.toCore q zs (ofIEEE (roundBits f rm q).1) := by
  have hv := round_valid hf.wf rm q; have hsign := round_sign hf.wf rm hq; have ha :=
      abs_pos_of_ne hq
  rw [roundBits_def]
  have hsignOk : SignOk q zs (ofIEEE (encode (round f rm q).1)).sign :=
    ⟨fun h => by rw [sign_toCore, bits_sign_encode hv, hsign]; simp [h],
     fun _ => by rw [sign_toCore, bits_sign_encode hv, hsign]; simp [show ¬ q < 0 by grind],
     fun h0 => absurd h0 hq⟩
  have hfin_case : ∀ rv : Rat, (round f rm q).1.toRat? = some rv →
      NondetFloat.Brackets f.toCore (· ≤ q) (q ≤ ·) rv →
      NondetFloat.Rounds f.toCore q zs (ofIEEE (encode (round f rm q).1)) := fun rv hrat hbr => by
    have hval := bits_toRat?_eq_some_iff.mp
      (show (ofIEEE (encode (round f rm q).1)).toRat? = some rv by
        rw [toRat?_toCore, bits_toRat?_encode hv]; exact hrat)
    unfold NondetFloat.Rounds; rw [hval]; exact ⟨hsignOk, hbr⟩
  let s := decide (q < 0); let r := rmag f rm s q.abs
  rcases rat_lt_or_le f.maxFiniteRat r with hov | hfin
  · have hq_gt : f.maxFiniteRat < q.abs := by
      false_or_by_contra; rename_i hle; have hle' := Rat.not_lt.mp hle
      have hr_le : r ≤ f.maxFiniteRat := by
        rcases rat_lt_or_le q.abs f.maxFiniteRat with hlt | hge
        · rcases rmag_eq_lo_or_hi (f := f) rm s (x := q.abs) with h | h <;> rw [show r = _ from h]
          · exact Rat.le_trans (lo_le ha) hle'
          · exact hi_le hf.wf ha (maxFiniteRat_onGrid hf.wf) hlt
        · have heq := Rat.le_antisymm hle' hge
          rw [show r = q.abs from rmag_of_onGrid hf.wf ha (heq ▸ maxFiniteRat_onGrid hf.wf) rm s]
          exact hle'
      grind
    have hcases := (round_cases hf.wf rm hq).1 hov
    have hov_or : q < -f.maxFiniteRat ∨ f.maxFiniteRat < q := by
      unfold Rat.abs at hq_gt; split at hq_gt <;> grind
    rcases overflowValue_cases (f := f) rm s with hinf | hmax
    · have hdec : decode (encode (round f rm q).1) = .inf s := by
        rw [decode_encode hv, hcases, hinf]
      have hs : s = (ofIEEE (encode (round f rm q).1)).sign := by
        rw [sign_toCore, bits_sign_encode hv, hcases, hinf]; rfl
      unfold NondetFloat.Rounds; rw [val_inf hdec, hs];
          unfold NondetFloat.RoundsVal NondetFloatCore.RoundsFullVal
      rw [toCore_maxFinite]; exact ⟨hsignOk, hov_or⟩
    · refine hfin_case (Value.signRat s * f.maxFiniteRat)
        (by rw [hcases, hmax]; exact maxFinite_toRat? hf.wf s) (fun y hy => ?_)
      have hy_abs := representable_abs_le_maxFinite hy; rw [toCore_maxFinite] at hy_abs
      have hsq := signRat_mul_abs q; unfold Rat.abs at hy_abs hq_gt
      cases hs : s <;> simp [Value.signRat] at hsq ⊢ <;> split at hy_abs <;> grind
  · refine hfin_case (Value.signRat s * r) (round_toRat?_eq hf.wf rm hq hfin) (fun y hy => ?_)
    have hy' := (representable_toCore y).mp hy
    by_cases hog : OnGrid f q.abs
    · rw [show r = q.abs from rmag_of_onGrid hf.wf ha hog rm s, signRat_mul_abs]; exact ⟨id, id⟩
    · have hlo := lo_le (f := f) ha
      have hlo_lt : lo f q.abs < q.abs := by
        have : lo f q.abs ≠ q.abs := fun h => hog ((lo_eq_iff hf.wf ha).mp h); grind
      have hhi := lt_hi (f := f) ha; have hlo0 : 0 ≤ lo f q.abs := lo_nonneg; have hsq :=
          signRat_mul_abs q
      have hy_grid : y.abs ≤ lo f q.abs ∨ hi f q.abs ≤ y.abs := by
        by_cases hy0 : y = 0
        · left; rw [hy0, Rat.abs_zero]; exact hlo0
        · exact le_lo_or_hi_le hf.wf ha (onGrid_abs.mpr (hy'.onGrid hf.wf).1) (abs_pos_of_ne hy0)
      rcases rmag_eq_lo_or_hi (f := f) rm s (x := q.abs) with h | h <;> rw [show r = _ from h] <;>
        unfold Rat.abs at hy_grid <;> cases hs : s <;> simp [Value.signRat] at hsq ⊢ <;>
            split at hy_grid <;> grind

theorem roundWith_rounds_gradual (t : Tininess) (rm : RoundingMode) (q : Rat) (hq : q ≠ 0) (zs :
    Option Bool) :
    NondetFloat.Rounds f.toCore q zs (ofIEEE (roundBitsWith t f rm q).1) := by
  rw [roundBitsWith_eq]; exact round_rounds_gradual rm q hq zs

theorem rounds_zero_of_sign_gradual (zs : Option Bool) (s : Bool) (hs : ∀ t ∈ zs, s = t) :
    NondetFloat.Rounds f.toCore 0 zs (ofIEEE (Spec.zero f s)) := by
  unfold NondetFloat.Rounds; rw [val_zero]; exact ⟨⟨by grind, by grind, fun _ => hs⟩, fun _ _ =>
      ⟨id, id⟩⟩

theorem round_rounds (rm : RoundingMode) (q : Rat) (hq : q ≠ 0) (zs : Option Bool) :
    NondetMaybeFlushFloat.Rounds f.toCore q zs (ofIEEE (roundBits f rm q).1) :=
  rounds_gradual_to_maybeFlush (round_rounds_gradual rm q hq zs)

theorem roundWith_rounds (t : Tininess) (rm : RoundingMode) (q : Rat) (hq : q ≠ 0) (zs : Option
    Bool) :
    NondetMaybeFlushFloat.Rounds f.toCore q zs (ofIEEE (roundBitsWith t f rm q).1) :=
  rounds_gradual_to_maybeFlush (roundWith_rounds_gradual t rm q hq zs)

theorem rounds_zero_of_sign (zs : Option Bool) (s : Bool) (hs : ∀ t ∈ zs, s = t) :
    NondetMaybeFlushFloat.Rounds f.toCore 0 zs (ofIEEE (Spec.zero f s)) :=
  rounds_gradual_to_maybeFlush (rounds_zero_of_sign_gradual zs s hs)

theorem rounds_flush_zero {q : Rat} (hq : q ≠ 0) (zs : Option Bool) (htiny : q.abs < (2 : Rat) ^
    f.emin) :
    NondetMaybeFlushFloat.Rounds f.toCore q zs (ofIEEE (Spec.zero f (decide (q < 0)))) := by
  unfold NondetMaybeFlushFloat.Rounds; rw [val_zero]; unfold NondetMaybeFlushFloat.RoundsVal
  rw [toCore_minNormal]
  exact ⟨⟨fun h => by
    simp [h], fun _ => by
      simp [show ¬ q < 0 by grind], fun h0 => absurd h0 hq⟩, Or.inr ⟨rfl, htiny⟩⟩

/-! ## Square-Root Soundness (All 6 Modes × Both Tininess Rules × FTZ) -/

private theorem sqrtCandidates_brackets {a : Bits f} (hpos : 0 < (decode a).rat) :
    let x := (decode a).rat; let E := Int.fdiv (floorLog2 x) 2; let Q := f.quantumExp E
    let c := Spec.sqrtCandidates x Q
    Representable f c.1 ∧ Representable f c.2.1 ∧
    NondetFloat.Brackets f.toCore (fun y => y ≤ 0 ∨ y * y ≤ x) (fun y => 0 ≤ y ∧ x ≤ y * y) c.1 ∧
    (c.1 * c.1 ≠ x → NondetFloat.Brackets f.toCore (fun y => y ≤ 0 ∨ y * y ≤ x) (fun y =>
        0 ≤ y ∧ x ≤ y * y) c.2.1) := by
  intro x E Q c
  obtain ⟨hc1_0, hc1_sq, hc2_sq, hc1_eq, hc2_eq⟩ := sqrtCandidates_spec hpos Q
  have hc2_0 : 0 ≤ c.2.1 := by rw [hc2_eq]; exact natMul_pow_nonneg _ _
  have hc1_le_c2 : c.1 ≤ c.2.1 := by
    rw [hc1_eq, hc2_eq, mul_pow_le_iff]; exact_mod_cast Nat.le_succ _
  have hE := Spec.sqrtNoTie_E_bounds hpos
  have hx_rep : Representable f x := ⟨decode a, decode_valid a, by cases hd : decode a <;>
      simp [x, hd, Value.rat, Value.toRat?] at hpos ⊢⟩
  have hx_le := hx_rep.le_maxFiniteRat hf.wf; have hMlt := maxFiniteRat_lt hf.wf
  have hQ_min : f.minQuantumExp ≤ Q := minQuantumExp_le E
  have hfp := fracBits_add_one hf.wf; have hemin_le := emin_le_emax hf.wf
  have hm_lt : c.2.2 < 2 ^ f.p := (natMul_lt_pow Q).mp <| by
    rw [← hc1_eq]
    exact Std.lt_of_lt_of_le (Spec.sqrt_nearest_lo_lt hpos Q)
      (two_zpow_le (by unfold Q Format.quantumExp; lia))
  have hE_lt_emax : E < f.emax := by
    have := two_zpow_lt_iff.mp (show (2 : Rat) ^ (2 * E) < 2 ^ (f.emax + 1) by grind)
    unfold Format.emin Format.emax at hemin_le; unfold Format.emax at this ⊢; lia
  have hc2_le_max : c.2.1 ≤ f.maxFiniteRat := by
    rw [hc2_eq]
    have hQp_le : Q + (f.p : Nat) ≤ f.emax := by
      unfold Format.emin Format.emax at hemin_le; unfold Format.emax at hE_lt_emax ⊢
      unfold Q Format.quantumExp Format.emin; lia
    exact Rat.le_trans ((natMul_le_pow Q).mpr (by lia))
      (Rat.le_trans (two_zpow_le hQp_le) (pow_emax_le_maxFiniteRat hf.wf))
  have hc1_rep : Representable f c.1 :=
    representable_of_onGrid_nonneg hf.wf (hc1_eq ▸ onGrid_natMul_lt hf.wf hm_lt hQ_min) hc1_0
        (Rat.le_trans hc1_le_c2 hc2_le_max)
  have hc2_rep : Representable f c.2.1 :=
    representable_of_onGrid_nonneg hf.wf (hc2_eq ▸ onGrid_natMul hf.wf (by lia) hQ_min) hc2_0
        hc2_le_max
  have hgrid : ∀ y : Rat, Representable f y → 0 ≤ y → y ≤ c.1 ∨ c.2.1 ≤ y := by
    intro y hy hy0
    rcases rat_lt_or_le c.1 y with hgt | hle
    · right; have hy_pos : 0 < y := by grind
      have hQ_le_Qy : Q ≤ f.quantumExp (floorLog2 y) := by
        by_cases hEm : f.emin ≤ E
        · have h2E := two_zpow_E_le_sqrtLo hpos f.fracBits
          rw [← quantumExp_of_le hEm] at h2E
          exact quantumExp_mono (le_floorLog2_of_pow_le hy_pos (Rat.le_trans h2E (Rat.le_of_lt
              hgt)))
        · unfold Q; rw [quantumExp_of_lt (by lia)]; exact minQuantumExp_le _
      obtain ⟨k, hk⟩ := hy.onGrid_pos hf.wf; rw [abs_of_pos hy_pos] at hk
      obtain ⟨k', hk'⟩ : ∃ k' : Int, y = (k' : Rat) * 2 ^ Q :=
        ⟨k * ((2 ^ (f.quantumExp (floorLog2 y) - Q).toNat : Nat) : Int), by
          conv => lhs; rw [hk]
          rw [pow_shift Q _ hQ_le_Qy, Rat.intCast_mul, Rat.intCast_natCast, Rat.mul_assoc]⟩
      have hk_gt : (c.2.2 : Int) < k' := by
        rw [hc1_eq, hk', mul_pow_lt_iff] at hgt; exact_mod_cast hgt
      rw [hc2_eq, hk', mul_pow_le_iff]; exact_mod_cast (show (c.2.2 + 1 : Int) ≤ k' by lia)
    · exact Or.inl hle
  refine ⟨hc1_rep, hc2_rep, fun y hy => ⟨?_, ?_⟩, fun hne y hy => ⟨?_, ?_⟩⟩
  · rintro (hy0 | hysq)
    · grind
    · rcases rat_lt_or_le y 0 with hlt | hy0
      · grind
      · rcases hgrid y ((representable_toCore y).mp hy) hy0 with hle | hge
        · exact hle
        · have := sq_le_sq hc2_0 hge; grind
  · rintro ⟨hy0, hysq⟩; false_or_by_contra; rename_i hlt; have :=
      sq_lt_sq hy0 (Rat.not_le.mp hlt); grind
  · rintro (hy0 | hysq)
    · exact Rat.le_trans hy0 hc2_0
    · rcases rat_lt_or_le y 0 with hlt | hy0
      · exact Rat.le_trans (Rat.le_of_lt hlt) hc2_0
      · rcases hgrid y ((representable_toCore y).mp hy) hy0 with hle | hge
        · exact Rat.le_trans hle hc1_le_c2
        · have := sq_le_sq hc2_0 hge; grind
  · rintro ⟨hy0, hysq⟩
    rcases hgrid y ((representable_toCore y).mp hy) hy0 with hle | hge
    · have := sq_le_sq hy0 hle; grind
    · exact hge

/-- `sqrtPosWith` satisfies gradual `NondetFloat.SqrtRounds` in all 6 modes and both tininess rules.
-/
theorem sqrtPosWith_sqrtRounds_gradual (t : Tininess) (rm : RoundingMode)
    {a : Bits f} (hpos : 0 < (decode a).rat) :
    NondetFloat.SqrtRounds f.toCore (decode a).rat (ofIEEE (Spec.sqrtPosWith t f rm (decode
        a).rat).1) := by
  let x := (decode a).rat; let Q := f.quantumExp (Int.fdiv (floorLog2 x) 2)
  obtain ⟨hc1_rep, hc2_rep, hc1_br, hc2_br⟩ := sqrtCandidates_brackets hpos
  obtain ⟨hc1_0, _, _, _, hc2_eq⟩ := sqrtCandidates_spec hpos Q
  have hch := Spec.sqrt_nearest_choose_cases rm x Q
  unfold Spec.sqrtPosWith; simp only [roundBits_def]; let r := (Spec.sqrtChoose rm x Q).1
  have hr_rep : Representable f r := by
    rcases hch with h | h <;> rw [show r = _ from h] <;> first | exact hc1_rep | exact hc2_rep
  have hr_br : NondetFloat.Brackets f.toCore (fun y => y ≤ 0 ∨ y * y ≤ x) (fun y =>
      0 ≤ y ∧ x ≤ y * y) r := by
    rcases hch with h | h
    · rw [show r = _ from h]; exact hc1_br
    · by_cases hex : (Spec.sqrtCandidates x Q).1 * (Spec.sqrtCandidates x Q).1 = x
      · rw [show r = (Spec.sqrtCandidates x Q).1 by simp [r, Spec.sqrtChoose, hex]]; exact hc1_br
      · rw [show r = _ from h]; exact hc2_br hex
  have hr_nonneg : 0 ≤ r := by
    rcases hch with h | h <;> rw [show r = _ from h]
    · exact hc1_0
    · rw [hc2_eq]; exact natMul_pow_nonneg _ _
  have hv := round_valid hf.wf rm r
  have hsign : (ofIEEE (encode (round f rm r).1)).sign = false := by
    rw [sign_toCore, bits_sign_encode hv]
    by_cases hr0 : r = 0
    · rw [hr0, round_zero]; rfl
    · rw [round_sign hf.wf rm hr0]; simp [show ¬ r < 0 by grind]
  have hval := bits_toRat?_eq_some_iff.mp
    (show (ofIEEE (encode (round f rm r).1)).toRat? = some r by
      rw [toRat?_toCore, bits_toRat?_encode hv];
          exact round_toRat?_of_representable hf.wf rm hr_rep)
  rw [hsign] at hval; exact ⟨r, hval, hr_br⟩

theorem sqrtPosWith_sqrtRounds (t : Tininess) (rm : RoundingMode)
    {a : Bits f} (hpos : 0 < (decode a).rat) :
    NondetMaybeFlushFloat.SqrtRounds f.toCore (decode a).rat
      (ofIEEE (Spec.sqrtPosWith t f rm (decode a).rat).1) :=
  sqrtRounds_gradual_to_maybeFlush (sqrtPosWith_sqrtRounds_gradual t rm hpos)

theorem sqrtRounds_flush_zero {x : Rat} (hlt : x < (2 : Rat) ^ (2 * f.emin)) :
    NondetMaybeFlushFloat.SqrtRounds f.toCore x (ofIEEE (Spec.zero f false)) :=
  ⟨0, val_zero false, Or.inr ⟨rfl, by rwa [toCore_minNormal, ← two_zpow_double]⟩⟩

/-! ## Sharp `afterTinyBound` & Always-Flushing (`NondetFlushFloat`) Soundness -/

theorem afterTinyBound_eq_mul :
    afterTinyBound f.toCore = ((2 ^ f.p - 1 : Nat) : Rat) * (2 : Rat) ^ (f.emin - f.fracBits -
        1) := by
  rw [toCore_afterTinyBound, two_zpow_emin_eq_p, natCast_sub_one Nat.one_le_two_pow]; grind

theorem afterTinyBound_bounds :
    (2 : Rat) ^ (f.emin - 1) < afterTinyBound f.toCore ∧
        afterTinyBound f.toCore < (2 : Rat) ^ f.emin := by
  have h1 := one_le_fracBits hf.wf
  have hsub : (2 : Rat) ^ (f.emin - f.fracBits - 1) < (2 : Rat) ^ (f.emin - 1) :=
      two_zpow_lt_iff.mpr (by lia)
  have hpos := two_zpow_pos (f.emin - f.fracBits - 1)
  have h2 : (2 : Rat) ^ f.emin = (2 : Rat) ^ (f.emin - 1) + (2 : Rat) ^ (f.emin - 1) := by
    rw [show f.emin = (f.emin - 1) + 1 by lia, two_zpow_add (f.emin - 1) 1]; simp; grind
  rw [toCore_afterTinyBound]; grind

theorem afterTinyBound_pos : 0 < afterTinyBound f.toCore :=
  Std.lt_trans (two_zpow_pos (f.emin - 1)) afterTinyBound_bounds.1

/-- Whenever `0 < |q| ≤ afterTinyBound`, both tininess rules report `isTinyWith t f rm q = true`. -/
theorem isTinyWith_of_abs_le_afterTinyBound (t : Tininess) (rm : RoundingMode)
    {q : Rat} (hq : q ≠ 0) (hle : q.abs ≤ afterTinyBound f.toCore) :
    isTinyWith t f rm q = true := by
  have habs_lt : q.abs < (2 : Rat) ^ f.emin := Std.lt_of_le_of_lt hle afterTinyBound_bounds.2
  cases t with
  | beforeRounding =>
    dsimp only [isTinyWith, isTinyBefore]; apply decide_eq_true; unfold Rat.abs at habs_lt;
        split <;> grind
  | afterRounding =>
    unfold isTinyWith isTiny; dsimp only; rw [abs_eq_ite]; apply decide_eq_true
    have ha := abs_pos_of_ne hq; have hp := p_eq hf.wf
    let E := floorLog2 q.abs; let Qu := E - (f.fracBits : Int); let y := q.abs / (2 : Rat) ^ Qu
    have hy0 : 0 ≤ y := div_nonneg' (Rat.le_of_lt ha) (two_zpow_pos Qu)
    have hE_lt : E ≤ f.emin - 1 :=
      floorLog2_le_of_lt_pow ha (E := f.emin - 1) (by simpa [show f.emin - 1 + 1 = f.emin by lia]
          using habs_lt)
    rcases Int.lt_or_eq_of_le hE_lt with hlt | heq
    · have hdiv_lt : y < ((2 ^ f.p : Nat) : Rat) := by
        rw [← mul_pow_lt_iff Qu, Rat.div_mul_cancel (Rat.ne_of_gt (two_zpow_pos Qu)), ← pow_add_nat,
          show Qu + (f.p : Nat) = E + 1 by lia]
        exact (floorLog2_spec ha).2
      have hfl_lt := floor_toNat_lt hy0 hdiv_lt
      have hmu_le : roundToInt rm (decide (q < 0)) y ≤ 2 ^ f.p := by
        have := roundToInt_cases rm (decide (q < 0)) y; lia
      exact Std.lt_of_le_of_lt ((natMul_le_pow Qu).mpr hmu_le) (two_zpow_lt_iff.mpr (by lia))
    · have hQu : Qu = f.emin - f.fracBits - 1 := by unfold Qu; lia
      have hdiv_le : y ≤ ((2 ^ f.p - 1 : Nat) : Rat) := by
        rw [← mul_pow_le_iff Qu, Rat.div_mul_cancel (Rat.ne_of_gt (two_zpow_pos Qu)), hQu]
        rwa [← afterTinyBound_eq_mul]
      have hmu_le : roundToInt rm (decide (q < 0)) y ≤ 2 ^ f.p - 1 := by
        by_cases heq' : y = ((2 ^ f.p - 1 : Nat) : Rat)
        · rw [heq', roundToInt_natCast]; exact Nat.le_refl _
        · have := floor_toNat_lt hy0 (show y < ((2 ^ f.p - 1 : Nat) : Rat) by grind)
          have := roundToInt_cases rm (decide (q < 0)) y; lia
      have h1 : (roundToInt rm (decide (q < 0)) y : Rat) * (2 : Rat) ^ Qu ≤ afterTinyBound
          f.toCore := by
        rw [afterTinyBound_eq_mul, ← hQu, mul_pow_le_iff]; exact Rat.natCast_le_natCast.mpr hmu_le
      exact Std.lt_of_le_of_lt h1 afterTinyBound_bounds.2

private theorem afterTinyBound_lt_of_not_tiny (t : Tininess) (rm : RoundingMode)
    {q : Rat} (hq : q ≠ 0) (hnt : isTinyWith t f rm q = false) : afterTinyBound f.toCore < q.abs :=
        by
  false_or_by_contra; rename_i hle
  have := isTinyWith_of_abs_le_afterTinyBound t rm hq (Rat.not_lt.mp hle); rw [hnt] at this;
      cases this

/-- Whenever `q ≠ 0` and `isTinyWith t f rm q = false`, `(roundBitsWith t f rm q).1` is not
subnormal. -/
theorem roundWith_not_tiny_not_subnormal (t : Tininess) (rm : RoundingMode)
    {q : Rat} (hq : q ≠ 0) (hnt : isTinyWith t f rm q = false) :
    (roundBitsWith t f rm q).1.isSubnormal = false := by
  have ha := abs_pos_of_ne hq; have hgt_atb := afterTinyBound_lt_of_not_tiny t rm hq hnt
  have hrmag_ge : (2 : Rat) ^ f.emin ≤ rmag f rm (decide (q < 0)) q.abs := by
    rcases rat_lt_or_le q.abs ((2 : Rat) ^ f.emin) with hlt | hge
    · cases t with
      | beforeRounding =>
        exfalso; have h1 : isTinyWith .beforeRounding f rm q = true := by
          dsimp only [isTinyWith, isTinyBefore]; apply decide_eq_true; unfold Rat.abs at hlt;
              split <;> grind
        rw [hnt] at h1; cases h1
      | afterRounding =>
        unfold isTinyWith isTiny at hnt; dsimp only at hnt; rw [abs_eq_ite] at hnt
        have hmu_ge : (2 : Rat) ^ f.emin ≤
            (roundToInt rm (decide (q < 0)) (q.abs / (2 : Rat) ^ (floorLog2 q.abs - f.fracBits)) :
                Rat) *
              (2 : Rat) ^ (floorLog2 q.abs - f.fracBits) := Rat.not_lt.mp (of_decide_eq_false hnt)
        have hE : floorLog2 q.abs = f.emin - 1 := by
          have := le_floorLog2_of_pow_le ha (Rat.le_of_lt (Std.lt_trans afterTinyBound_bounds.1
              hgt_atb))
          have := floorLog2_le_of_lt_pow ha (E :=
              f.emin - 1) (by simpa [show f.emin - 1 + 1 = f.emin by lia] using hlt)
          lia
        let Q := f.emin - (f.fracBits : Int); let Qu := Q - 1
        let yQu := q.abs / (2 : Rat) ^ Qu; let yQ := q.abs / (2 : Rat) ^ Q
        have hQu_eq : floorLog2 q.abs - (f.fracBits : Int) = Qu := by unfold Qu Q; lia
        rw [hQu_eq] at hmu_ge
        have hmu_nat : 2 ^ f.p ≤ roundToInt rm (decide (q < 0)) yQu := by
          rw [two_zpow_emin_eq_p, mul_pow_le_iff, Rat.natCast_le_natCast] at hmu_ge; exact hmu_ge
        have hdivQu_gt : ((2 ^ f.p - 1 : Nat) : Rat) < yQu := by
          rw [← mul_pow_lt_iff Qu, Rat.div_mul_cancel (Rat.ne_of_gt (two_zpow_pos Qu))]
          simpa [Qu, Q, afterTinyBound_eq_mul] using hgt_atb
        have hdivQu_lt : yQu < ((2 ^ f.p : Nat) : Rat) := by
          rw [← mul_pow_lt_iff Qu, Rat.div_mul_cancel (Rat.ne_of_gt (two_zpow_pos Qu)),
              ← two_zpow_emin_eq_p]
          exact hlt
        have hflQu : yQu.floor.toNat = 2 ^ f.p - 1 :=
          floor_toNat_eq_of_bounds (Rat.le_of_lt hdivQu_gt) (by rwa [Nat.sub_add_cancel
              Nat.one_le_two_pow])
        have hdivQ_gt : ((2 ^ f.fracBits - 1 : Nat) : Rat) + 1 / 2 < yQ := by
          rw [← mul_pow_lt_iff Q, Rat.div_mul_cancel (Rat.ne_of_gt (two_zpow_pos Q))]
          have h1 : (((2 ^ f.fracBits - 1 : Nat) : Rat) + 1 / 2) * (2 : Rat) ^ Q = afterTinyBound
              f.toCore := by
            rw [toCore_afterTinyBound, two_zpow_emin_eq_frac, natCast_sub_one Nat.one_le_two_pow]
            have : (1 / 2 : Rat) * (2 : Rat) ^ Q = (2 : Rat) ^ (f.emin - f.fracBits - 1) := by
              rw [show Q = (f.emin - f.fracBits - 1) + 1 by unfold Q; lia, two_zpow_add _ 1]; simp;
                  grind
            grind
          rw [h1]; exact hgt_atb
        have hdivQ_lt : yQ < ((2 ^ f.fracBits : Nat) : Rat) := by
          rw [← mul_pow_lt_iff Q, Rat.div_mul_cancel (Rat.ne_of_gt (two_zpow_pos Q)),
              ← two_zpow_emin_eq_frac]
          exact hlt
        have hflQ : yQ.floor.toNat = 2 ^ f.fracBits - 1 :=
          floor_toNat_eq_of_bounds (by grind) (by rwa [Nat.sub_add_cancel Nat.one_le_two_pow])
        have hcellQ : cellQ f q.abs = Q := by
          unfold cellQ Format.quantumExp Q; rw [hE]; congr 1; lia
        have hmQ_ge : 2 ^ f.fracBits ≤ roundToInt rm (decide (q < 0)) yQ := by
          unfold roundToInt at hmu_nat ⊢; rw [hflQu] at hmu_nat; rw [hflQ]
          have := Nat.one_le_two_pow (n := f.fracBits); have := Nat.one_le_two_pow (n := f.p)
          have hrQ_gt : (1 / 2 : Rat) < yQ - ((2 ^ f.fracBits - 1 : Nat) : Rat) := by grind
          have hrQ_ne : yQ - ((2 ^ f.fracBits - 1 : Nat) : Rat) ≠ 0 := by grind
          cases rm with
          | nearestEven =>
            simp [show ¬ (yQ - ((2 ^ f.fracBits - 1 : Nat) : Rat) < 1 / 2) by grind, hrQ_gt]; lia
          | nearestAway =>
            simp [show ¬ (yQ - ((2 ^ f.fracBits - 1 : Nat) : Rat) < 1 / 2) by grind]; lia
          | towardZero => simp at hmu_nat; lia
          | odd => simp [two_pow_p_sub_one_odd (f := f)] at hmu_nat; lia
          | up => cases hs : decide (q < 0) <;> simp_all <;> lia
          | down => cases hs : decide (q < 0) <;> simp_all <;> lia
        unfold rmag; rw [hcellQ, two_zpow_emin_eq_frac, mul_pow_le_iff, Rat.natCast_le_natCast];
            exact hmQ_ge
    · unfold rmag cellQ; rw [quantumExp_of_le (le_floorLog2_of_pow_le ha hge)]
      exact rmag_ge_emin_of_ge rm hq hge
  rw [roundBitsWith_eq, roundBits_def]
  have hv := round_valid hf.wf rm q
  cases hsub : (encode (round f rm q).1).isSubnormal
  · rfl
  · exfalso
    obtain ⟨qv, hval, hbounds⟩ := subnormal_val_bounds hsub
    have hqv_abs : qv.abs < (2 : Rat) ^ f.emin := by
      split at hbounds <;> unfold Rat.abs <;> split <;> grind
    have htr : (ofIEEE (encode (round f rm q).1)).toRat? = some qv := by
      unfold NondetFloatCore.Bits.toRat?; rw [hval]
    rw [toRat?_toCore, bits_toRat?_encode hv] at htr
    rcases rat_lt_or_le f.maxFiniteRat (rmag f rm (decide (q < 0)) q.abs) with hov | hfin
    · have hcases := (round_cases hf.wf rm hq).1 hov
      rcases overflowValue_cases (f := f) rm (decide (q < 0)) with hinf | hmax
      · rw [hcases, hinf] at htr; simp [Value.toRat?] at htr
      · rw [hcases, hmax, maxFinite_toRat? hf.wf] at htr; injection htr with hqv
        have hle := Rat.le_trans (two_zpow_le (emin_le_emax hf.wf)) (pow_emax_le_maxFiniteRat hf.wf)
        have := abs_signRat_mul (decide (q < 0)) (Rat.le_trans (Rat.le_of_lt (two_zpow_pos _)) hle)
        rw [hqv] at this; grind
    · rw [round_toRat?_eq hf.wf rm hq hfin] at htr; injection htr with hqv
      have := abs_signRat_mul (decide (q < 0)) (Rat.le_trans (Rat.le_of_lt (two_zpow_pos _))
          hrmag_ge)
      rw [hqv] at this; grind

theorem roundWith_not_tiny_flushRounds (t : Tininess) (rm : RoundingMode)
    {q : Rat} (hq : q ≠ 0) (zs : Option Bool) (hnt : isTinyWith t f rm q = false) :
    NondetFlushFloat.Rounds f.toCore q zs (ofIEEE (roundBitsWith t f rm q).1) := by
  have hgt_atb := afterTinyBound_lt_of_not_tiny t rm hq hnt
  have hns := roundWith_not_tiny_not_subnormal t rm hq hnt
  have hgr := roundWith_rounds_gradual (f := f) t rm q hq zs
  unfold NondetFlushFloat.Rounds; rw [normVal?_of_not_subnormal hns]
  unfold NondetFloat.Rounds at hgr
  cases hv : (ofIEEE (roundBitsWith t f rm q).1).val with
  | fin _ _ =>
    rw [hv] at hgr
    exact ⟨hgr.1, Or.inl ⟨hgt_atb,
      bracketsOn_mono (fun _ => normalRep_imp_representable toCore_exponentBits_ne_zero) hgr.2⟩⟩
  | _ => rw [hv] at hgr; exact hgr

theorem flushRounds_zero_of_sign (zs : Option Bool) (s : Bool) (hs : ∀ t ∈ zs, s = t) :
    NondetFlushFloat.Rounds f.toCore 0 zs (ofIEEE (Spec.zero f s)) := by
  unfold NondetFlushFloat.Rounds; rw [normVal?_zero, toCore_minNormal]
  exact ⟨⟨by grind, by grind, fun _ => hs⟩, Or.inr ⟨rfl, by simpa using two_zpow_pos f.emin⟩⟩

theorem flushRounds_flush_zero {q : Rat} (hq : q ≠ 0) (zs : Option Bool)
    (htiny : q.abs < (2 : Rat) ^ f.emin) :
    NondetFlushFloat.Rounds f.toCore q zs (ofIEEE (Spec.zero f (decide (q < 0)))) := by
  unfold NondetFlushFloat.Rounds; rw [normVal?_zero, toCore_minNormal]
  exact ⟨⟨fun h => by
    simp [h], fun _ => by
      simp [show ¬ q < 0 by grind], fun h0 => absurd h0 hq⟩, Or.inr ⟨rfl, htiny⟩⟩

/-- Whenever `0 < x ≤ afterTinyBound^2`, both tininess rules report `Spec.sqrtTiny t f rm x = true`.
-/
theorem sqrtTiny_of_le_afterTinyBound_sq (t : Tininess) (rm : RoundingMode)
    {x : Rat} (hx : 0 < x) (hle : x ≤ afterTinyBound f.toCore * afterTinyBound f.toCore) :
    Spec.sqrtTiny t f rm x = true := by
  have hatb_pos := afterTinyBound_pos (f := f); have hatb_lt := afterTinyBound_bounds (f := f).2
  have hx_lt_2emin : x < (2 : Rat) ^ (2 * f.emin) := by
    have := sq_lt_sq (Rat.le_of_lt hatb_pos) hatb_lt; rw [← two_zpow_double] at this;
        exact Std.lt_of_le_of_lt hle this
  cases t with
  | beforeRounding => exact decide_eq_true hx_lt_2emin
  | afterRounding =>
    unfold Spec.sqrtTiny; apply decide_eq_true
    let E := Int.fdiv (floorLog2 x) 2; let Qu := E - (f.fracBits : Int); let c :=
        Spec.sqrtCandidates x Qu
    have hE_le : E ≤ f.emin - 1 := by
      have := two_zpow_lt_iff.mp (Std.lt_of_le_of_lt (Spec.sqrtNoTie_E_bounds hx).1 hx_lt_2emin);
          lia
    obtain ⟨_, hc1_sq, _, hc1_eq, hc2_eq⟩ := sqrtCandidates_spec hx Qu
    have hp := p_eq hf.wf
    rcases Int.lt_or_eq_of_le hE_le with hlt | heq
    · have hm_lt : c.2.2 < 2 ^ f.p := (natMul_lt_pow Qu).mp <| by
        rw [← hc1_eq, show Qu + (f.p : Nat) = E + 1 by unfold Qu; lia];
            exact Spec.sqrt_nearest_lo_lt hx Qu
      have hc2_le : c.2.1 ≤ (2 : Rat) ^ (E + 1) := by
        rw [hc2_eq, show E + 1 = Qu + (f.p : Nat) by unfold Qu; lia, natMul_le_pow Qu]; lia
      have hc1_le : c.1 ≤ c.2.1 := by
        rw [hc1_eq, hc2_eq, mul_pow_le_iff]; exact_mod_cast Nat.le_succ _
      have h2E1 : (2 : Rat) ^ (E + 1) < (2 : Rat) ^ f.emin := two_zpow_lt_iff.mpr (by lia)
      rcases Spec.sqrt_nearest_choose_cases rm x Qu with h | h <;> rw [h] <;> grind
    · have hQu : Qu = f.emin - f.fracBits - 1 := by unfold Qu; lia
      have hc1_le_atb : c.1 ≤ afterTinyBound f.toCore := by
        false_or_by_contra; rename_i hgt; have :=
            sq_lt_sq (Rat.le_of_lt hatb_pos) (Rat.not_le.mp hgt); grind
      by_cases heq' : c.1 = afterTinyBound f.toCore
      · have hex : c.1 * c.1 = x := by rw [heq'] at hc1_sq ⊢; exact Rat.le_antisymm hc1_sq hle
        rw [show (Spec.sqrtChoose rm x Qu).1 = c.1 by simp [Spec.sqrtChoose, c, hex], heq'];
            exact hatb_lt
      · have hm_lt : c.2.2 < 2 ^ f.p - 1 := by
          have hlt' : c.1 < afterTinyBound f.toCore := by grind
          rwa [hc1_eq, afterTinyBound_eq_mul, ← hQu, mul_pow_lt_iff, Rat.natCast_lt_natCast] at hlt'
        have hc2_le : c.2.1 ≤ afterTinyBound f.toCore := by
          rw [hc2_eq, afterTinyBound_eq_mul, ← hQu, mul_pow_le_iff, Rat.natCast_le_natCast]; lia
        rcases Spec.sqrt_nearest_choose_cases rm x Qu with h | h <;> rw [h] <;> grind

private theorem afterTinyBound_sq_lt_of_not_sqrtTiny (t : Tininess) (rm : RoundingMode)
    {x : Rat} (hpos : 0 < x) (hnt : Spec.sqrtTiny t f rm x = false) :
    afterTinyBound f.toCore * afterTinyBound f.toCore < x := by
  false_or_by_contra; rename_i hle
  have := sqrtTiny_of_le_afterTinyBound_sq t rm hpos (Rat.not_lt.mp hle); rw [hnt] at this;
      cases this

theorem sqrtPosWith_not_tiny_not_subnormal (t : Tininess) (rm : RoundingMode)
    {a : Bits f} (hpos : 0 < (decode a).rat) (hnt : Spec.sqrtTiny t f rm (decode a).rat = false) :
    (Spec.sqrtPosWith t f rm (decode a).rat).1.isSubnormal = false := by
  let x := (decode a).rat
  have hgt_atb_sq := afterTinyBound_sq_lt_of_not_sqrtTiny t rm hpos hnt
  have hge_emin : (2 : Rat) ^ f.emin ≤ (Spec.sqrtChoose rm x (f.quantumExp (Int.fdiv (floorLog2 x)
      2))).1 := by
    rcases rat_lt_or_le x ((2 : Rat) ^ (2 * f.emin)) with hlt | hge
    · cases t with
      | beforeRounding =>
        exfalso; have h1 : Spec.sqrtTiny .beforeRounding f rm x = true := decide_eq_true hlt
        rw [hnt] at h1; cases h1
      | afterRounding =>
        unfold Spec.sqrtTiny at hnt
        have hcho_ge : (2 : Rat) ^ f.emin ≤ (Spec.sqrtChoose rm x (Int.fdiv (floorLog2 x) 2 -
            f.fracBits)).1 :=
          Rat.not_lt.mp (of_decide_eq_false hnt)
        have hE_bounds := Spec.sqrtNoTie_E_bounds hpos
        have h2em1 : (2 : Rat) ^ (2 * (f.emin - 1)) < x := by
          have := sq_lt_sq (Rat.le_of_lt (two_zpow_pos (f.emin - 1))) afterTinyBound_bounds.1
          rw [← two_zpow_double] at this; exact Std.lt_trans this hgt_atb_sq
        have hE : Int.fdiv (floorLog2 x) 2 = f.emin - 1 := by
          have := two_zpow_lt_iff.mp (Std.lt_trans h2em1 hE_bounds.2)
          have := two_zpow_lt_iff.mp (Std.lt_of_le_of_lt hE_bounds.1 hlt); lia
        let Q := f.emin - (f.fracBits : Int); let Qu := Q - 1
        have hQ_eq : f.quantumExp (Int.fdiv (floorLog2 x) 2) = Q := by
          rw [hE]; unfold Format.quantumExp Q; congr 1; lia
        have hQu_eq : Int.fdiv (floorLog2 x) 2 - (f.fracBits : Int) = Qu := by unfold Qu Q; lia
        rw [hQu_eq] at hcho_ge; rw [hQ_eq]
        let cu := Spec.sqrtCandidates x Qu; let c := Spec.sqrtCandidates x Q
        obtain ⟨_, _, hc2u_sq, hc1u_eq, hc2u_eq⟩ := sqrtCandidates_spec hpos Qu
        obtain ⟨hc1_0, _, hc2_sq, hc1_eq, hc2_eq⟩ := sqrtCandidates_spec hpos Q
        have hm_lt_pow : ∀ {qE : Int} {k : Nat},
            (2 : Rat) ^ f.emin = ((2 ^ k : Nat) : Rat) * (2 : Rat) ^ qE →
            (Spec.sqrtCandidates x qE).2.2 < 2 ^ k := fun {qE k} heq => by
          obtain ⟨_, hc1s, _, hc1e, _⟩ := sqrtCandidates_spec hpos qE
          false_or_by_contra; rename_i hge'
          have hc1_ge : (2 : Rat) ^ f.emin ≤ (Spec.sqrtCandidates x qE).1 := by
            rw [hc1e, heq, mul_pow_le_iff, Rat.natCast_le_natCast]; lia
          have := sq_le_sq (Rat.le_of_lt (two_zpow_pos f.emin)) hc1_ge;
              rw [← two_zpow_double] at this; grind
        have hmu_eq : cu.2.2 = 2 ^ f.p - 1 := by
          have h1 : 2 ^ f.p - 1 ≤ cu.2.2 := by
            false_or_by_contra; rename_i hlt'
            have hc2_le : cu.2.1 ≤ afterTinyBound f.toCore := by
              rw [hc2u_eq, afterTinyBound_eq_mul, mul_pow_le_iff, Rat.natCast_le_natCast]; lia
            have := sq_le_sq (by rw [hc2u_eq]; exact natMul_pow_nonneg _ _) hc2_le; grind
          have := hm_lt_pow two_zpow_emin_eq_p; lia
        have hm_eq : c.2.2 = 2 ^ f.fracBits - 1 := by
          have h1 : 2 ^ f.fracBits - 1 ≤ c.2.2 := by
            false_or_by_contra; rename_i hlt'
            have hc2_le : c.2.1 ≤ afterTinyBound f.toCore := by
              have hle1 : c.2.1 ≤ ((2 ^ f.fracBits - 1 : Nat) : Rat) * (2 : Rat) ^ Q := by
                rw [hc2_eq, mul_pow_le_iff, Rat.natCast_le_natCast]; lia
              have hle2 : ((2 ^ f.fracBits - 1 : Nat) : Rat) * (2 : Rat) ^ Q ≤ afterTinyBound
                  f.toCore := by
                rw [toCore_afterTinyBound, two_zpow_emin_eq_frac,
                    natCast_sub_one Nat.one_le_two_pow]
                have := two_zpow_lt_iff.mpr
                  (show f.emin - (f.fracBits : Int) - 1 < Q by unfold Q; lia); grind
              exact Rat.le_trans hle1 hle2
            have := sq_le_sq (by rw [hc2_eq]; exact natMul_pow_nonneg _ _) hc2_le; grind
          have := hm_lt_pow two_zpow_emin_eq_frac; lia
        have hc1u_val : cu.1 = afterTinyBound f.toCore := by
          rw [hc1u_eq, hmu_eq, afterTinyBound_eq_mul]
        have hc2_val : c.2.1 = (2 : Rat) ^ f.emin := by
          rw [hc2_eq, hm_eq, two_zpow_emin_eq_frac, Nat.sub_add_cancel Nat.one_le_two_pow]
        have hc1_val : c.1 = (2 : Rat) ^ f.emin - (2 : Rat) ^ Q := by
          rw [hc1_eq, hm_eq, two_zpow_emin_eq_frac, natCast_sub_one Nat.one_le_two_pow]; grind
        have hmid : (c.1 + c.2.1) / 2 = afterTinyBound f.toCore := by
          rw [hc1_val, hc2_val, toCore_afterTinyBound]
          have : (2 : Rat) ^ Q = 2 * (2 : Rat) ^ (f.emin - f.fracBits - 1) := by
            rw [show Q = (f.emin - f.fracBits - 1) + 1 by unfold Q; lia, two_zpow_add _ 1]; simp;
                grind
          grind
        have hnot_ex_u : cu.1 * cu.1 ≠ x := by rw [hc1u_val]; grind
        have hnot_ex : c.1 * c.1 ≠ x := by
          have hlt1 : c.1 < afterTinyBound f.toCore := by
            rw [hc1_val, toCore_afterTinyBound]
            have := two_zpow_lt_iff.mpr
              (show f.emin - (f.fracBits : Int) - 1 < Q by unfold Q; lia); grind
          have := sq_lt_sq hc1_0 hlt1; grind
        change (2 : Rat) ^ f.emin ≤ (Spec.sqrtChoose rm x Q).1
        unfold Spec.sqrtChoose at hcho_ge ⊢
        simp only [show Spec.sqrtCandidates x Qu = cu from rfl,
            show Spec.sqrtCandidates x Q = c from rfl,
          hnot_ex_u, hnot_ex, ↓reduceIte] at hcho_ge ⊢
        cases rm with
        | nearestEven | nearestAway =>
          simp only [hmid, show ¬ (x < afterTinyBound f.toCore * afterTinyBound f.toCore) by grind,
              ↓reduceIte]
          rw [hc2_val]; exact Rat.le_refl
        | up => rw [hc2_val]; exact Rat.le_refl
        | towardZero | down => rw [hc1u_val] at hcho_ge; grind [afterTinyBound_bounds.2]
        | odd =>
          simp only [hmu_eq, two_pow_p_sub_one_odd, ↓reduceIte, hc1u_val] at hcho_ge
          grind [afterTinyBound_bounds.2]
    · have hEm : f.emin ≤ Int.fdiv (floorLog2 x) 2 := by
        have := le_floorLog2_of_pow_le hpos hge; rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]; lia
      rw [quantumExp_of_le hEm]; exact sqrtChoose_ge_emin_of_ge rm hpos hge
  obtain ⟨rv, hrv, _⟩ := sqrtPosWith_sqrtRounds_gradual t rm hpos
  have hrv_ge : (2 : Rat) ^ f.emin ≤ rv := by
    obtain ⟨hc1_rep, hc2_rep, _, _⟩ := sqrtCandidates_brackets hpos
    have hr_rep : Representable f (Spec.sqrtChoose rm x (f.quantumExp (Int.fdiv (floorLog2 x)
        2))).1 := by
      rcases Spec.sqrt_nearest_choose_cases rm x _ with h | h <;> rw [h] <;>
          first | exact hc1_rep | exact hc2_rep
    have htr : (ofIEEE (Spec.sqrtPosWith t f rm x).1).toRat? = some rv := by
      unfold NondetFloatCore.Bits.toRat?; rw [hrv]
    rw [toRat?_toCore] at htr; simp only [Spec.sqrtPosWith, roundBits_def] at htr
    rw [bits_toRat?_encode (round_valid hf.wf rm _),
        round_toRat?_of_representable hf.wf rm hr_rep] at htr
    injection htr with heq; exact heq ▸ hge_emin
  cases hsub : (Spec.sqrtPosWith t f rm x).1.isSubnormal
  · rfl
  · exfalso; obtain ⟨qv, hqv, hbounds⟩ := subnormal_val_bounds hsub
    rw [hrv] at hqv; injection hqv with hs hq
    rw [← hs] at hbounds; simp only [Bool.false_eq_true, ↓reduceIte] at hbounds; grind

theorem sqrtPosWith_not_tiny_flushSqrtRounds (t : Tininess) (rm : RoundingMode)
    {a : Bits f} (hpos : 0 < (decode a).rat) (hnt : Spec.sqrtTiny t f rm (decode a).rat = false) :
    NondetFlushFloat.SqrtRounds f.toCore (decode a).rat
      (ofIEEE (Spec.sqrtPosWith t f rm (decode a).rat).1) := by
  have hgt_atb_sq := afterTinyBound_sq_lt_of_not_sqrtTiny t rm hpos hnt
  have hns := sqrtPosWith_not_tiny_not_subnormal t rm hpos hnt
  obtain ⟨rv, hrv, hbr⟩ := sqrtPosWith_sqrtRounds_gradual t rm hpos
  unfold NondetFlushFloat.SqrtRounds; rw [normVal?_of_not_subnormal hns, hrv]
  exact Or.inl ⟨hgt_atb_sq, bracketsOn_mono (fun _ =>
      normalRep_imp_representable toCore_exponentBits_ne_zero) hbr⟩

theorem flushSqrtRounds_flush_zero {x : Rat} (hlt : x < (2 : Rat) ^ (2 * f.emin)) :
    NondetFlushFloat.SqrtRounds f.toCore x (ofIEEE (Spec.zero f false)) := by
  unfold NondetFlushFloat.SqrtRounds; rw [normVal?_zero]
  exact Or.inr ⟨rfl, by rwa [toCore_minNormal, ← two_zpow_double]⟩

end General

end Soundness.Round
