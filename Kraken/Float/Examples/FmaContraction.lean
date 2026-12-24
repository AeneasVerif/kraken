/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.RNEPortaFloat
public import Kraken.Float.NondetFloat
public import Kraken.Float.RNEPortaFloatLattice
public import Kraken.Float.NondetExactBridge

/-!
# FMA Contraction Hazards (`-ffp-contract=fast`) vs Uncontracted Non-Negativity & Kahan's `a*b-c*d`

Formally verifies against `Kraken.Float.RNEPortaFloat` and `Kraken.Float.NondetFloat`:
1. Uncontracted non-negativity & `sqrt` safety (`uncontracted_sq_sub_self_zero`,
   `uncontracted_diff_of_squares_nonneg`).
2. FMA contraction hazard (`fma_contraction_neg_of_round_up`,
   `nondet_fma_contraction_neg_of_round_up`, `fma_contraction_breaks_nonneg_f32`,
   `fma_contraction_sqrt_nan_f32`).
3. Kahan's compensated `a*b - c*d` (`kahanDiffOfProd`, `kahanDiffOfProd_zero_when_equal`,
   `kahanDiffOfProd_f32_witness_zero`).
-/

@[expose] public section

namespace Kraken.Float.Examples.FmaContraction

open Float.Model (Format)
open NondetFloatCore (Bits Val Ideal WP Representable F32 maxFinite qnan)
open RNEPortaFloat (Overflows Rounds signRNE halfMaxUlp SqrtRounds realize)
open NondetExactBridge RNEPortaFloatLattice

/-! ## Section 1: Core Rounding, Sign, Zero, and Monotonicity Helpers -/

private theorem bits_neg_val {f : Format} {a : Bits f} {q : Rat} (h : a.toRat? = some q) :
    a.neg.val = .fin (!a.sign) (-q) := by
  simpa [(bits_neg_fields a).1] using bits_toRat?_eq_some_iff.mp (bits_neg_toRat? h)

private theorem bits_eq_zero {f : Format} {r : Bits f} {s : Bool} (h : r.val = .fin s 0) :
    r = Bits.zero f s := by
  have hs := bits_val_sign_eq h
  unfold Bits.val at h
  split at h
  · split at h <;> cases h
  · split at h
    · rename_i he0
      have hm0 : r.mant.toNat = 0 := Classical.byContradiction fun hne => by
        have := Rat.mul_pos (Rat.natCast_lt_natCast.mpr (Nat.pos_of_ne_zero hne))
          (rat_zpow_pos f.minExponent)
        cases r.sign <;> simp at h <;> grind
      have ⟨hzs, hze, hzm⟩ := bits_zero_fields f s
      exact bits_ext_fields (hs.trans hzs.symm) ((beq_iff_eq.mp he0).trans hze.symm)
        ((BitVec.eq_of_toNat_eq (by simpa using hm0)).trans hzm.symm)
    · have := Rat.mul_pos
        (Rat.natCast_lt_natCast.mpr
          (Nat.add_pos_left (Nat.two_pow_pos f.mantissaBitsWithoutImplicit) r.mant.toNat))
        (rat_zpow_pos ((r.exp.toNat : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit))
      cases r.sign <;> simp at h <;> grind

private theorem not_ovf {f : Format} {q : Rat} (h : q.abs ≤ maxFinite f) : ¬ Overflows f q := by
  have : (0 : Rat) < halfMaxUlp f := rat_zpow_pos _
  unfold Overflows
  grind

private theorem rounds_fin {f : Format} {q : Rat} {zs : Option Bool} {r : Bits f}
    (hno : ¬ Overflows f q) (hr : Rounds f q zs r) :
    ∃ rv, r.val = .fin (signRNE q zs) rv ∧ r.toRat? = some rv := by
  unfold Rounds at hr
  cases hv : r.val with
  | nan => simp [hv] at hr
  | inf _ =>
    simp only [hv] at hr
    exact (hno hr.2).elim
  | fin _ rv =>
    simp only [hv] at hr
    exact ⟨rv, by rw [← hr.1], by simp [Bits.toRat?, hv]⟩

private theorem rounds_exact {f : Format} {q : Rat} {zs : Option Bool} {r : Bits f}
    (hrep : Representable f q) (hr : Rounds f q zs r) :
    r.toRat? = some q ∧ r.sign = signRNE q zs := by
  obtain ⟨rv, hv, hrv⟩ := rounds_fin (not_ovf (representable_abs_le_maxFinite hrep)) hr
  unfold Rounds at hr
  rw [hv] at hr
  have := (hr.2.2 q hrep).1
  exact ⟨by grind [Rat.abs], bits_val_sign_eq hv⟩

private theorem rounds_zero {f : Format} {zs : Option Bool} {r : Bits f}
    (hr : Rounds f 0 zs r) : r = Bits.zero f (zs.getD false) := by
  obtain ⟨hr0, hs⟩ := rounds_exact (representable_zero f) hr
  exact bits_eq_zero (by rw [bits_toRat?_eq_some_iff.mp hr0, hs]; rfl)

private theorem sqrt_pos_zero (f : Format) :
    RNEPortaFloat.sqrt (Bits.zero f false) (· = Bits.zero f false) := by
  simp only [RNEPortaFloat.sqrt, realize, bits_val_zero, Val.sqrt, ↓reduceIte]
  exact fun _ => rounds_zero

private theorem val_nonneg {f : Format} {a : Bits f} {q : Rat} (h : a.val = .fin false q) :
    0 ≤ q := by
  have := bits_toRat?_sign_bound (show a.toRat? = some q by simp [Bits.toRat?, h])
  rwa [bits_val_sign_eq h] at this

private theorem signRNE_nonneg {q : Rat} {zs : Option Bool} (hq : 0 ≤ q)
    (hz : zs.getD false = false) : signRNE q zs = false := by
  unfold signRNE
  grind

private theorem rounds_mono {f : Format} {q1 q2 : Rat} {zs1 zs2 : Option Bool}
    {r1 r2 : Bits f} {rv1 rv2 : Rat}
    (hr1 : Rounds f q1 zs1 r1) (hr2 : Rounds f q2 zs2 r2)
    (h1 : r1.toRat? = some rv1) (h2 : r2.toRat? = some rv2) (hq : q1 ≤ q2) : rv1 ≤ rv2 := by
  by_cases heq : q1 = q2
  · subst heq
    by_cases h0 : q1 = 0
    · subst h0
      rw [rounds_zero hr1, bits_toRat?_zero] at h1
      rw [rounds_zero hr2, bits_toRat?_zero] at h2
      grind
    · have hr2' : Rounds f q1 zs1 r2 := by
        unfold Rounds at hr2 ⊢
        rw [bits_toRat?_eq_some_iff.mp h2] at hr2 ⊢
        exact ⟨hr2.1.trans (by unfold signRNE; grind), hr2.2⟩
      have : r1 = r2 := ((rounds_iff_eval f q1 zs1 r1).mp hr1).trans
        ((rounds_iff_eval f q1 zs1 r2).mp hr2').symm
      grind
  · unfold Rounds at hr1 hr2
    rw [bits_toRat?_eq_some_iff.mp h1] at hr1
    rw [bits_toRat?_eq_some_iff.mp h2] at hr2
    have := (hr1.2.2 rv2 ⟨r2, h2⟩).1
    have := (hr2.2.2 rv1 ⟨r1, h1⟩).1
    grind [Rat.abs]

private theorem sq_nonneg (q : Rat) : (0 : Rat) ≤ q * q := by
  by_cases h : 0 ≤ q
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (show 0 ≤ -q by grind) (show 0 ≤ -q by grind)
    grind

private theorem sq_le_sq {x y : Rat} (h : y.abs ≤ x.abs) : y * y ≤ x * x := by
  have := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ y.abs by grind [Rat.abs])
  have := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ x.abs by grind [Rat.abs])
  have : x.abs * x.abs = x * x := by grind [Rat.abs]
  have : y.abs * y.abs = y * y := by grind [Rat.abs]
  grind

/-! ## Section 2: Uncontracted Non-Negativity & `sqrt` Safety (`RNEPortaFloat`) -/

/-- Uncontracted `fl(x * x) - fl(x * x)` in `RNEPortaFloat` always yields `+0.0` (and its `sqrt`
yields `+0.0`, never `NaN`) for any finite `x` whose square does not overflow. -/
theorem uncontracted_sq_sub_self_zero {f : Format} {x : Bits f} {qx : Rat}
    (hx : x.toRat? = some qx) (hno : ¬ Overflows f (qx * qx)) :
    RNEPortaFloat.mul x x fun p1 =>
    RNEPortaFloat.mul x x fun p2 =>
    RNEPortaFloat.sub p1 p2 fun d =>
      d = Bits.zero f false ∧
      RNEPortaFloat.sqrt d (· = Bits.zero f false) := by
  simp only [RNEPortaFloat.mul, realize, bits_toRat?_eq_some_iff.mp hx, Val.mul, Bool.xor_self]
  intro p1 hp1 p2 hp2
  have hpEq : p1 = p2 :=
    ((rounds_iff_eval f _ _ p1).mp hp1).trans ((rounds_iff_eval f _ _ p2).mp hp2).symm
  subst hpEq
  obtain ⟨qp, hpv, hpr⟩ := rounds_fin hno hp1
  simp only [RNEPortaFloat.sub, RNEPortaFloat.add, realize, bits_neg_val hpr,
    bits_val_sign_eq hpv, hpv, Val.add, Rat.add_neg_cancel, Bool.eq_not_self, ↓reduceIte]
  intro d hd
  have hd0 := rounds_zero hd
  exact ⟨hd0, hd0 ▸ sqrt_pos_zero f⟩

/-- Uncontracted `fl(x * x) - fl(y * y)` in `RNEPortaFloat` is always finite and non-negative
(with finite non-negative `sqrt`, never `NaN`) whenever `|qy| ≤ |qx|` and `x * x` does not
overflow. -/
theorem uncontracted_diff_of_squares_nonneg {f : Format} {x y : Bits f} {qx qy : Rat}
    (hx : x.toRat? = some qx) (hy : y.toRat? = some qy)
    (hle : qy.abs ≤ qx.abs) (hno : ¬ Overflows f (qx * qx)) :
    RNEPortaFloat.mul x x fun p1 =>
    RNEPortaFloat.mul y y fun p2 =>
    RNEPortaFloat.sub p1 p2 fun d =>
      (∃ qd : Rat, d.toRat? = some qd ∧ 0 ≤ qd) ∧
      RNEPortaFloat.sqrt d fun s => ∃ qs : Rat, s.toRat? = some qs ∧ 0 ≤ qs := by
  have hx_nn := sq_nonneg qx
  have hy_nn := sq_nonneg qy
  have hsq := sq_le_sq hle
  have hnoy : ¬ Overflows f (qy * qy) := by
    unfold Overflows at hno ⊢
    grind [Rat.abs]
  simp only [RNEPortaFloat.mul, realize, bits_toRat?_eq_some_iff.mp hx,
    bits_toRat?_eq_some_iff.mp hy, Val.mul, Bool.xor_self]
  intro p1 hp1 p2 hp2
  obtain ⟨qp1, hp1v, hp1r⟩ := rounds_fin hno hp1
  obtain ⟨qp2, hp2v, hp2r⟩ := rounds_fin hnoy hp2
  rw [signRNE_nonneg hx_nn rfl] at hp1v
  rw [signRNE_nonneg hy_nn rfl] at hp2v
  have := rounds_mono hp2 hp1 hp2r hp1r hsq
  have := val_nonneg hp2v
  have := representable_abs_le_maxFinite ⟨p1, hp1r⟩
  simp only [RNEPortaFloat.sub, RNEPortaFloat.add, realize, bits_neg_val hp2r,
    bits_val_sign_eq hp2v, hp1v, Val.add, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  intro d hd
  obtain ⟨qd, hdv, hdr⟩ := rounds_fin (not_ovf (by grind [Rat.abs])) hd
  rw [signRNE_nonneg (by grind) rfl] at hdv
  refine ⟨⟨qd, hdr, val_nonneg hdv⟩, ?_⟩
  simp only [RNEPortaFloat.sqrt, realize, hdv, Val.sqrt]
  by_cases hqd0 : qd = 0
  · simp only [hqd0, ↓reduceIte]
    exact fun s hs => ⟨0, by rw [rounds_zero hs]; exact bits_toRat?_zero f false, Rat.le_refl⟩
  · simp only [hqd0, Bool.false_eq_true, ↓reduceIte]
    intro s hs
    unfold SqrtRounds at hs
    cases hsv : s.val with
    | nan | inf _ => simp [hsv] at hs
    | fin sg rv =>
      cases sg
      · simp only [hsv] at hs
        exact ⟨rv, by simp [Bits.toRat?, hsv], hs.1⟩
      · simp [hsv] at hs

/-! ## Section 3: FMA Contraction Hazard (`fma(x, x, -fl(x * x)) < 0` → `sqrt = NaN`) -/

private theorem fma_sq_neg_val {f : Format} {x p : Bits f} {qx qp : Rat}
    (hx : x.toRat? = some qx) (hp : p.toRat? = some qp) :
    (x.val.mul x.val).add p.neg.val =
      .fin (qx * qx + -qp) (if false = !p.sign then some false else none) := by
  rw [bits_neg_val hp, bits_toRat?_eq_some_iff.mp hx]
  simp [Val.mul, Val.add]

/-- The same FMA contraction hazard holds across **all** IEEE 754 rounding modes in
`NondetFloat`: whenever `qx * qx < qp`, `NondetFloat.fma x x p.neg` forces `sign = true`, and
when `qp - qx * qx ≥ 2 ^ f.minExponent` it forces `qd < 0` and `NondetFloat.sqrt d Q ↔ qnan Q`. -/
theorem nondet_fma_contraction_neg_of_round_up {f : Format} {x p : Bits f} {qx qp : Rat}
    (hx : x.toRat? = some qx) (hp : p.toRat? = some qp) (hlt : qx * qx < qp) :
    NondetFloat.fma x x p.neg fun d =>
      d.sign = true ∧
      (∃ qd : Rat, d.toRat? = some qd ∧ qd ≤ 0 ∧
        ((2 : Rat) ^ f.minExponent ≤ qp - qx * qx →
          qd < 0 ∧ ∀ Q : Bits f → Prop, NondetFloat.sqrt d Q ↔ qnan Q)) := by
  have := sq_nonneg qx
  have := representable_abs_le_maxFinite ⟨p, hp⟩
  simp only [NondetFloat.fma, NondetFloat.realize, fma_sq_neg_val hx hp]
  intro d hd
  unfold NondetFloat.Rounds NondetFloat.RoundsVal NondetFloatCore.RoundsFullVal at hd
  cases hdv : d.val with
  | nan => simp [hdv] at hd
  | inf _ =>
    simp only [hdv] at hd
    grind [Rat.abs]
  | fin s qd =>
    simp only [hdv] at hd
    have hs : s = true := hd.1.1 (by grind)
    subst hs
    have hsign := bits_val_sign_eq hdv
    have hdr : d.toRat? = some qd := by simp [Bits.toRat?, hdv]
    refine ⟨hsign, qd, hdr, by have := bits_toRat?_sign_bound hdr; rw [hsign] at this; simpa,
      fun hge => ?_⟩
    have := (hd.2 (-(2 : Rat) ^ f.minExponent)
      ⟨(sub1 f).neg, bits_neg_toRat? (sub1_toRat? f)⟩).2 (by grind)
    have : (0 : Rat) < (2 : Rat) ^ f.minExponent := rat_zpow_pos _
    have hqd_lt : qd < 0 := by grind
    exact ⟨hqd_lt, fun Q => by
      simp [NondetFloat.sqrt, NondetFloat.realize, hdv, Val.sqrt, Rat.ne_of_lt hqd_lt]⟩

/-- Whenever `x * x` rounds up to a finite `p` (`qx * qx < qp`), contracting `x * x - p` into
`RNEPortaFloat.fma x x p.neg` always produces a finite result with `sign = true` (negative or
`-0.0`), and strictly `< 0` (forcing `sqrt = qnan`) whenever `qp - qx * qx ≥ 2 ^ f.minExponent`. -/
theorem fma_contraction_neg_of_round_up {f : Format} {x p : Bits f} {qx qp : Rat}
    (hx : x.toRat? = some qx) (hp : p.toRat? = some qp) (hlt : qx * qx < qp) :
    RNEPortaFloat.fma x x p.neg fun d =>
      d.sign = true ∧
      (∃ qd : Rat, d.toRat? = some qd ∧ qd ≤ 0 ∧
        ((2 : Rat) ^ f.minExponent ≤ qp - qx * qx →
          qd < 0 ∧ ∀ Q : Bits f → Prop, RNEPortaFloat.sqrt d Q ↔ qnan Q)) := by
  have hnd := nondetFloat_imp_rnePorta_realize _ _
    (nondet_fma_contraction_neg_of_round_up hx hp hlt)
  simp only [RNEPortaFloat.fma, realize, fma_sq_neg_val hx hp] at hnd ⊢
  intro d hd
  obtain ⟨hsign, qd, hdr, hle, hlt'⟩ := hnd d hd
  exact ⟨hsign, qd, hdr, hle, fun hge => ⟨(hlt' hge).1, fun Q => by
    simp [RNEPortaFloat.sqrt, realize, bits_toRat?_eq_some_iff.mp hdr, hsign, Val.sqrt,
      Rat.ne_of_lt (hlt' hge).1]⟩⟩

/-- Concrete `F32` contraction witness: `1.5 + 2^(-23)` (`0x3fc00001`). -/
abbrev f32ContractWitness : F32 := ⟨0x3fc00001#32⟩
/-- Rounded product `fl(x * x) = 2.25 + 2^(-21)` (`0x40100002`) in `F32` RNE. -/
abbrev f32ContractProd : F32 := ⟨0x40100002#32⟩
/-- Exact FMA residual `fma(x, x, -fl(x * x)) = -2^(-23) + 2^(-46)` (`0xb3fffffe`) in `F32`. -/
abbrev f32ContractDiff : F32 := ⟨0xb3fffffe#32⟩

private theorem f32_wit_rat : f32ContractWitness.toRat? = some (12582913 / 8388608) := by
  decide +kernel

private theorem f32_wit_no_ovf :
    ¬ Overflows Format.binary32 ((12582913 / 8388608) * (12582913 / 8388608)) := by
  unfold Overflows halfMaxUlp maxFinite
  decide +kernel

private theorem f32_mul_iff (Q : F32 → Prop) :
    RNEPortaFloat.mul f32ContractWitness f32ContractWitness Q ↔ Q f32ContractProd := by
  let q : Rat := (12582913 / 8388608) * (12582913 / 8388608)
  have h : f32ContractWitness.val.mul f32ContractWitness.val = .fin false q := by decide +kernel
  have hev : SpecEval.roundsModeEval Format.binary32 .rne q (some false) =
      f32ContractProd := by decide +kernel
  simp [RNEPortaFloat.mul, realize, Val.exact, h, rounds_iff_eval, hev]

private theorem f32_fma_iff (Q : F32 → Prop) :
    RNEPortaFloat.fma f32ContractWitness f32ContractWitness f32ContractProd.neg Q ↔
      Q f32ContractDiff := by
  let q : Rat := -8388607 / 70368744177664
  have h : (f32ContractWitness.val.mul f32ContractWitness.val).add f32ContractProd.neg.val =
      .fin q none := by decide +kernel
  have hev : SpecEval.roundsModeEval Format.binary32 .rne q none =
      f32ContractDiff := by decide +kernel
  simp [RNEPortaFloat.fma, realize, h, rounds_iff_eval, hev]

/-- Concrete `F32` witness (`x = 1.5 + 2^(-23)`) showing FMA contraction breaks non-negativity:
`fma(x, x, -fl(x * x))` produces a strictly negative finite `F32` (`-2^(-23) + 2^(-46)`). -/
theorem fma_contraction_breaks_nonneg_f32 :
    RNEPortaFloat.mul f32ContractWitness f32ContractWitness fun p =>
    RNEPortaFloat.fma f32ContractWitness f32ContractWitness p.neg fun d =>
      ∃ qd : Rat, d.toRat? = some qd ∧ qd < 0 := by
  rw [f32_mul_iff, f32_fma_iff]
  exact ⟨-8388607 / 70368744177664, by decide +kernel, by decide +kernel⟩

/-- Concrete `F32` separation: on `x = 1.5 + 2^(-23)`, `sqrt(fma(x, x, -fl(x * x)))` yields
`qnan` (`NaN`), whereas uncontracted `sqrt(fl(x * x) - fl(x * x))` yields `+0.0`. -/
theorem fma_contraction_sqrt_nan_f32 (Q : F32 → Prop) :
    ((RNEPortaFloat.mul f32ContractWitness f32ContractWitness fun p =>
      RNEPortaFloat.fma f32ContractWitness f32ContractWitness p.neg fun d =>
        RNEPortaFloat.sqrt d Q) ↔ qnan Q) ∧
    (RNEPortaFloat.mul f32ContractWitness f32ContractWitness fun p1 =>
      RNEPortaFloat.mul f32ContractWitness f32ContractWitness fun p2 =>
        RNEPortaFloat.sub p1 p2 fun d =>
          d = Bits.zero Format.binary32 false ∧
          RNEPortaFloat.sqrt d (· = Bits.zero Format.binary32 false)) := by
  refine ⟨?_, uncontracted_sq_sub_self_zero f32_wit_rat f32_wit_no_ovf⟩
  rw [f32_mul_iff, f32_fma_iff]
  have hdv : f32ContractDiff.val = .fin true (-8388607 / 70368744177664) := by decide +kernel
  have hne : (-8388607 / 70368744177664 : Rat) ≠ 0 := by decide +kernel
  simp [RNEPortaFloat.sqrt, realize, hdv, Val.sqrt, hne]

/-! ## Section 4: Kahan's Compensated `a*b - c*d` (`kahanDiffOfProd`) -/

/-- Kahan's FMA-compensated difference of products `a * b - c * d`:
`w = fl(c * d)`, `e = fma(-c, d, w)`, `u = fma(a, b, -w)`, `res = u + e`. -/
def kahanDiffOfProd {f : Format} (a b c d : Bits f) (Q : Bits f → Prop) : Prop :=
  RNEPortaFloat.mul c d fun w =>
  RNEPortaFloat.fma c.neg d w fun e =>
  RNEPortaFloat.fma a b w.neg fun u =>
  RNEPortaFloat.add u e Q

/-- **Kahan's Compensated `a*b - c*d` Zero Cancellation (`TwoProdFMA`):**
When `a = c`, `b = d`, `c * d` does not overflow, and `w - c * d` is representable,
`kahanDiffOfProd c d c d` always produces `+0.0` (`toRat? = some 0`, never negative, and
`sqrt` yields `+0.0`). -/
theorem kahanDiffOfProd_zero_when_equal {f : Format} {c d : Bits f} {qc qd : Rat}
    (hc : c.toRat? = some qc) (hd : d.toRat? = some qd)
    (hno : ¬ Overflows f (qc * qd))
    (hrep : ∀ w : Bits f, Rounds f (qc * qd) (some (c.sign ^^ d.sign)) w →
      ∀ qw : Rat, w.toRat? = some qw → Representable f (qw - qc * qd)) :
    kahanDiffOfProd c d c d fun res =>
      res = Bits.zero f false ∧
      res.toRat? = some 0 ∧
      RNEPortaFloat.sqrt res (· = Bits.zero f false) := by
  have hcb := bits_toRat?_sign_bound hc
  have hdb := bits_toRat?_sign_bound hd
  have hmul : c.val.mul d.val = .fin (c.sign ^^ d.sign) (qc * qd) := by
    simp [bits_toRat?_eq_some_iff.mp hc, bits_toRat?_eq_some_iff.mp hd, Val.mul]
  have hnmul : c.neg.val.mul d.val = .fin (!(c.sign ^^ d.sign)) (-(qc * qd)) := by
    simp [bits_neg_val hc, bits_toRat?_eq_some_iff.mp hd, Val.mul, Rat.neg_mul]
  have hsw : signRNE (qc * qd) (some (c.sign ^^ d.sign)) = (c.sign ^^ d.sign) := by
    unfold signRNE
    cases hcs : c.sign <;> cases hds : d.sign <;> simp [hcs, hds] at hcb hdb ⊢
    · have := Rat.mul_nonneg hcb hdb
      grind
    · have := Rat.mul_nonneg hcb (show 0 ≤ -qd by grind)
      grind
    · have := Rat.mul_nonneg (show 0 ≤ -qc by grind) hdb
      grind
    · have := Rat.mul_nonneg (show 0 ≤ -qc by grind) (show 0 ≤ -qd by grind)
      grind
  simp only [kahanDiffOfProd, RNEPortaFloat.mul, realize, hmul]
  intro w hw
  obtain ⟨qw, hwv, hwr⟩ := rounds_fin hno hw
  rw [hsw] at hwv
  have hre := hrep w hw qw hwr
  have hru : Representable f (qc * qd - qw) :=
    let ⟨b, hb⟩ := hre
    ⟨b.neg, by simpa [Rat.neg_sub] using bits_neg_toRat? hb⟩
  simp only [RNEPortaFloat.fma, realize, hnmul, hwv, Val.add, Bool.not_eq_self, ↓reduceIte,
    Rat.add_comm (-(qc * qd)), ← Rat.sub_eq_add_neg]
  intro e he
  obtain ⟨her, hes⟩ := rounds_exact hre he
  simp only [hmul, bits_neg_val hwr, bits_val_sign_eq hwv, Bool.eq_not_self, ↓reduceIte,
    ← Rat.sub_eq_add_neg]
  intro u hu
  obtain ⟨hur, hus⟩ := rounds_exact hru hu
  simp only [RNEPortaFloat.add, realize, bits_toRat?_eq_some_iff.mp hur,
    bits_toRat?_eq_some_iff.mp her, Val.add, show (qc * qd - qw) + (qw - qc * qd) = 0 by grind]
  intro res hres
  have hres0 : res = Bits.zero f false := by
    have := rounds_zero hres
    rwa [show (if u.sign = e.sign then some u.sign else none).getD false = false by
      rw [hus, hes]
      unfold signRNE
      grind] at this
  exact ⟨hres0, hres0 ▸ bits_toRat?_zero f false, hres0 ▸ sqrt_pos_zero f⟩

/-- On the concrete `F32` contraction witness `x = 1.5 + 2^(-23)`, Kahan's compensated
`kahanDiffOfProd x x x x` recovers `+0.0` (and `sqrt = +0.0`), avoiding the `NaN` from
naive FMA contraction. -/
theorem kahanDiffOfProd_f32_witness_zero :
    kahanDiffOfProd f32ContractWitness f32ContractWitness
      f32ContractWitness f32ContractWitness fun res =>
        res = Bits.zero Format.binary32 false ∧
        res.toRat? = some 0 ∧
        RNEPortaFloat.sqrt res (· = Bits.zero Format.binary32 false) := by
  refine kahanDiffOfProd_zero_when_equal f32_wit_rat f32_wit_rat f32_wit_no_ovf
    fun w hw qw hwr => ?_
  have hwEq : w = f32ContractProd :=
    ((rounds_iff_eval Format.binary32 _ _ w).mp hw).trans (by decide +kernel)
  subst hwEq
  rw [show f32ContractProd.toRat? = some (4718593 / 2097152) by decide +kernel] at hwr
  cases hwr
  exact ⟨f32ContractDiff.neg, by decide +kernel⟩

end Kraken.Float.Examples.FmaContraction

end
