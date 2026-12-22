/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.NondetFloat
public import Kraken.Float.NondetNormalFloat
public import Kraken.Float.NondetMaybeFlushFloat
public import Kraken.Float.NondetFlushFloat
public import Kraken.Float.NondetExactFloat
public import Kraken.Float.NondetExactNormalFloat
public import Kraken.Float.FloatModelLattice
public import Kraken.Float.ArchFloatCore
public import Kraken.Float.X64ParamFloat
public import Kraken.Float.X64DefaultFloat
public import Kraken.Float.AArch64ParamFloat
public import Kraken.Float.AArch64DefaultFloat
public import Kraken.Float.RV64GCParamFloat
public import Kraken.Float.RV64GCDefaultFloat

/-!
# ArchFloatLattice: Complete ArchFloat ↔ NondetFloat Lattice & Cross-Architecture Relationships

Machine-verified, zero-external-dependency (`Init` + `v3_models` + `arch_models` only) proof suite
connecting all 6 concrete architecture models (`X64ParamFloat`, `X64DefaultFloat`,
`AArch64ParamFloat`, `AArch64DefaultFloat`, `RV64GCParamFloat`, `RV64GCDefaultFloat`) with the
`Nondet*Float` lattice (`NondetNormalFloat`, `NondetMaybeFlushFloat`, `NondetFloat`,
`NondetFlushFloat`, `NondetExactFloat`, `NondetExactNormalFloat`):

1. **Core Rounding, Tininess, & NaN Refinements (`ArchFloatCore` → `Nondet*`):**
   - `defaultNaN_isQNaN`, `quiet_isQNaN`, `convertNaN_isQNaN`
   - `roundsMode_imp_nondetFloat`, `sqrtRoundsMode_imp_nondetFloat`
   - `roundsWithFlush_imp_maybeFlush`, `sqrtRoundsWithFlush_imp_maybeFlush`
   - `roundsWithFlush_true_imp_flush`, `sqrtRoundsWithFlush_true_imp_flush`
   - `intRoundMode_imp_dyn`
2. **Exact `*DefaultFloat ↔ *ParamFloat Cfg.default` Equivalences** across every operation of
   x86-64, AArch64, and RV64GC.
3. **Complete Lattice Refinement Arrows** from `NondetMaybeFlushFloat`, `NondetNormalFloat`,
   `NondetFloat`, `NondetFlushFloat`, `NondetExactNormalFloat`, and `NondetExactFloat` into all
   6 concrete architecture models, plus RV64GC 64-bit `F32` NaN-boxing round-trip theorems.
4. **3-Way Cross-Architecture Default Numerical Agreement** (`X64DefaultFloat ↔ AArch64DefaultFloat
   ↔ RV64GCDefaultFloat` on all non-NaN results) and **5 Sharp 3-Way Architectural Separation
   Witnesses** (default NaN sign, NaN payload propagation, `fma(0, ∞, qNaN)`, `min`/`max` on NaN
   and `±0`, and `toIntTrunc` on NaN).
-/

public section

namespace ArchFloatLattice

open Float.Model
open NondetFloatCore (Bits F16 BF16 F32 F64 F128 binary16 bfloat16 binary128
  Val Ideal WP Representable NormalRep BracketsOn SignOk
  emin emax minNormal maxFinite afterTinyBound ratTrunc IntRnd InRange CmpPred qnan)
open NondetExactBridge
open FloatModelLattice
open ArchFloatCore

/-! ## Section 1: Core Rounding, Tininess, & NaN Refinements -/

private theorem afterTiny_lt_halfTiny (f : Format) : afterTinyBound f < halfTinyBound f := by
  have : (2 : Rat) ^ (f.minExponent - 2) < (2 : Rat) ^ (f.minExponent - 1) :=
    rat_zpow_strictMono (by omega)
  grind [afterTinyBound, halfTinyBound]

private theorem halfTiny_lt_minNormal (f : Format) : halfTinyBound f < minNormal f := by
  have : (0 : Rat) < (2 : Rat) ^ (f.minExponent - 2) := rat_zpow_pos _
  grind [halfTinyBound]

private theorem maxSubnormal_add_minNormal (f : Format) :
    maxSubnormal f + minNormal f = 2 * afterTinyBound f := by
  have hmul := rat_pow2_mul 1 (f.minExponent - 1)
  rw [show ((1 : Nat) : Int) + (f.minExponent - 1) = f.minExponent by omega] at hmul
  have : (2 : Rat) ^ f.minExponent = 2 * (2 : Rat) ^ (f.minExponent - 1) := by simpa using hmul.symm
  grind [maxSubnormal, afterTinyBound, minNormal]

private theorem quietMask_fields (f : Format) :
    (⟨ArchFloatCore.Bits.quietMask f⟩ : Bits f).sign = false ∧
    (⟨ArchFloatCore.Bits.quietMask f⟩ : Bits f).exp = 0#_ ∧
    (⟨ArchFloatCore.Bits.quietMask f⟩ : Bits f).mant =
      (1#f.mantissaBitsWithoutImplicit) <<< (f.mantissaBitsWithoutImplicit - 1) := by
  have := f.hm; have := f.he
  have : f.numBits = 1 + f.exponentBits + f.mantissaBitsWithoutImplicit := by
    unfold Format.numBits; omega
  refine ⟨?_, ?_, ?_⟩
  · simp [Bits.sign, ArchFloatCore.Bits.quietMask, BitVec.msb_eq_getLsbD_last]; omega
  · ext i hi
    simp [Bits.exp, UnpackedFloat.unpackExponent, ArchFloatCore.Bits.quietMask]; omega
  · ext i hi
    simp [Bits.mant, UnpackedFloat.unpackMantissa, ArchFloatCore.Bits.quietMask,
      show i < f.numBits by omega]

private theorem unpack_or_fields {f : Format} (a b : Bits f) :
    (⟨a.raw ||| b.raw⟩ : Bits f).sign = (a.sign || b.sign) ∧
    (⟨a.raw ||| b.raw⟩ : Bits f).exp = (a.exp ||| b.exp) ∧
    (⟨a.raw ||| b.raw⟩ : Bits f).mant = (a.mant ||| b.mant) :=
  ⟨by simp [Bits.sign, BitVec.msb_or],
   by ext i hi; simp [Bits.exp, UnpackedFloat.unpackExponent],
   by ext i hi; simp [Bits.mant, UnpackedFloat.unpackMantissa]⟩

private theorem quietBit_msb (f : Format) :
    ((1#f.mantissaBitsWithoutImplicit) <<< (f.mantissaBitsWithoutImplicit - 1)).msb = true := by
  have := f.hm
  simp [BitVec.msb_eq_getLsbD_last,
    show f.mantissaBitsWithoutImplicit - 1 < f.mantissaBitsWithoutImplicit by omega]

private theorem isQNaN_of_exp_msb {f : Format} {a : Bits f}
    (he : a.exp = -1#_) (hm : a.mant.msb = true) : a.isQNaN = true := by
  have hne : (a.mant != 0#_) = true := by
    cases h : a.mant == 0#_
    · simp [bne, h]
    · rw [eq_of_beq h, BitVec.msb_zero] at hm; cases hm
  simp [Bits.isQNaN, Bits.isNaN, he, hne, hm]

theorem defaultNaN_fields (f : Format) (s : Bool) :
    (ArchFloatCore.Bits.defaultNaN f s).sign = s ∧
    (ArchFloatCore.Bits.defaultNaN f s).exp = -1#_ ∧
    (ArchFloatCore.Bits.defaultNaN f s).mant =
      (1#f.mantissaBitsWithoutImplicit) <<< (f.mantissaBitsWithoutImplicit - 1) := by
  have hi := bits_inf_fields f s
  have hq := quietMask_fields f
  have ho := unpack_or_fields (Bits.inf f s) ⟨ArchFloatCore.Bits.quietMask f⟩
  simp [ArchFloatCore.Bits.defaultNaN, ho.1, ho.2.1, ho.2.2, hi.1, hi.2.1, hi.2.2, hq.1, hq.2.1, hq.2.2]

theorem defaultNaN_isQNaN (f : Format) (s : Bool) :
    (ArchFloatCore.Bits.defaultNaN f s).isQNaN = true :=
  have hd := defaultNaN_fields f s
  isQNaN_of_exp_msb hd.2.1 (by rw [hd.2.2]; exact quietBit_msb f)

theorem quiet_fields {f : Format} (a : Bits f) :
    (ArchFloatCore.Bits.quiet a).sign = a.sign ∧
    (ArchFloatCore.Bits.quiet a).exp = a.exp ∧
    (ArchFloatCore.Bits.quiet a).mant =
      (a.mant ||| ((1#f.mantissaBitsWithoutImplicit) <<< (f.mantissaBitsWithoutImplicit - 1))) := by
  have hq := quietMask_fields f
  have ho := unpack_or_fields a ⟨ArchFloatCore.Bits.quietMask f⟩
  simp [ArchFloatCore.Bits.quiet, ho.1, ho.2.1, ho.2.2, hq.1, hq.2.1, hq.2.2]

theorem quiet_isQNaN {f : Format} {a : Bits f} (ha : a.isNaN = true) :
    (ArchFloatCore.Bits.quiet a).isQNaN = true := by
  have hq := quiet_fields a
  simp only [Bits.isNaN, Bool.and_eq_true, beq_iff_eq] at ha
  exact isQNaN_of_exp_msb (by rw [hq.2.1, ha.1]) (by rw [hq.2.2, BitVec.msb_or, quietBit_msb, Bool.or_true])

theorem convertNaN_isQNaN (src dst : Format) (a : Bits src) :
    (ArchFloatCore.Bits.convertNaN src dst a).isQNaN = true := by
  unfold ArchFloatCore.Bits.convertNaN; dsimp only
  let m := a.mant.toNat
  let m' := if src.mantissaBitsWithoutImplicit ≤ dst.mantissaBitsWithoutImplicit
    then m * 2 ^ (dst.mantissaBitsWithoutImplicit - src.mantissaBitsWithoutImplicit)
    else m / 2 ^ (src.mantissaBitsWithoutImplicit - dst.mantissaBitsWithoutImplicit)
  let qbit := 2 ^ (dst.mantissaBitsWithoutImplicit - 1)
  have hm'_lt : m' < 2 ^ dst.mantissaBitsWithoutImplicit := by
    dsimp only [m']; split
    · rename_i hle
      have h1 := Nat.mul_lt_mul_of_pos_right a.mant.isLt (Nat.two_pow_pos (dst.mantissaBitsWithoutImplicit - src.mantissaBitsWithoutImplicit))
      rwa [← Nat.pow_add, Nat.add_sub_cancel' hle] at h1
    · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      exact a.mant.isLt
  have := dst.hm; have : dst.numBits = 1 + dst.exponentBits + dst.mantissaBitsWithoutImplicit := by unfold Format.numBits; omega
  have hor_lt : (m' ||| qbit) < 2 ^ dst.mantissaBitsWithoutImplicit :=
    Nat.or_lt_two_pow hm'_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  let pay : Bits dst := ⟨BitVec.ofNat dst.numBits (m' ||| qbit)⟩
  have hpay_exp : pay.exp = 0#_ := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have ht : (m' ||| qbit).testBit (dst.mantissaBitsWithoutImplicit + i) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hor_lt (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [pay, Bits.exp, UnpackedFloat.unpackExponent, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_ofNat, hi, decide_true, show dst.mantissaBitsWithoutImplicit + i < dst.numBits by omega,
      Bool.true_and, ht, Nat.zero_testBit]
  have hpay_msb : pay.mant.msb = true := by
    rw [BitVec.msb_eq_getLsbD_last]
    simp only [pay, Bits.mant, UnpackedFloat.unpackMantissa, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat]
    simp [show dst.mantissaBitsWithoutImplicit - 1 < dst.mantissaBitsWithoutImplicit by omega,
      show dst.mantissaBitsWithoutImplicit - 1 < dst.numBits by omega, Nat.testBit_or, qbit, Nat.testBit_two_pow_self]
  have ho := unpack_or_fields (Bits.inf dst a.sign) pay
  exact isQNaN_of_exp_msb (by rw [ho.2.1, (bits_inf_fields dst a.sign).2.1, hpay_exp, BitVec.or_zero])
    (by rw [ho.2.2, BitVec.msb_or, hpay_msb, Bool.or_true])

theorem signExact_imp_signOk {rm : Mode} {q : Rat} {zs : Option Bool} {s : Bool}
    (h : SignExact rm q zs s) : SignOk q zs s := by
  unfold SignExact at h
  refine ⟨fun hlt => by simpa [hlt] using h,
    fun hgt => by simpa [show ¬q < 0 by grind, hgt] using h, fun h0 z hz => ?_⟩
  subst h0; rw [Option.mem_def.mp hz] at h; simpa [zeroSign] using h

theorem overflowsToInf_imp_gt_maxFinite {f : Format} {rm : Mode} {q : Rat}
    (h : OverflowsToInf f rm q) : q < -maxFinite f ∨ maxFinite f < q := by
  cases rm with
  | rne | rna =>
    have : (0 : Rat) < halfMaxUlp f := rat_zpow_pos _
    grind [OverflowsToInf, Rat.abs]
  | rup => exact .inr h
  | rdn => exact .inl h
  | rtz | rto => exact h.elim

theorem roundsMode_imp_nondetFloat {f : Format} {rm : Mode} {q : Rat} {zs : Option Bool}
    {r : Bits f} (h : RoundsMode f rm q zs r) : NondetFloat.Rounds f q zs r := by
  unfold NondetFloat.Rounds NondetFloat.RoundsVal NondetFloatCore.RoundsFullVal; unfold RoundsMode at h
  cases hv : r.val with
  | nan => simp [hv] at h
  | inf s => simp only [hv] at h; exact ⟨signExact_imp_signOk h.1, overflowsToInf_imp_gt_maxFinite h.2⟩
  | fin s rv =>
    simp only [hv] at h; obtain ⟨hsign, _, hmode⟩ := h; refine ⟨signExact_imp_signOk hsign, ?_⟩
    cases rm with
    | rne | rna => intro y ⟨b, hb⟩; have := (hmode b y hb).1; exact ⟨by grind [Rat.abs], by grind [Rat.abs]⟩
    | rup => intro y hy; exact ⟨fun hle => Rat.le_trans hle hmode.1, fun hge => hmode.2 y hy hge⟩
    | rdn => intro y hy; exact ⟨fun hle => hmode.2 y hy hle, fun hge => Rat.le_trans hmode.1 hge⟩
    | rtz =>
      have hsb := bits_toRat?_sign_bound (by simp [Bits.toRat?, hv] : r.toRat? = some rv)
      rw [bits_val_sign_eq hv] at hsb; have hsok := signExact_imp_signOk hsign
      have hneg : q < 0 → rv ≤ 0 := fun hlt => by simpa [hsok.1 hlt] using hsb
      have hpos : 0 < q → 0 ≤ rv := fun hgt => by simpa [hsok.2.1 hgt] using hsb
      intro y hy; have := hmode.1
      refine ⟨fun hle => ?_, fun hge => ?_⟩
      · by_cases hq : 0 < q
        · have := hpos hq; by_cases hy0 : 0 < y
          · have := hmode.2 y hy (by grind [Rat.abs]); grind [Rat.abs]
          · grind
        · have : rv ≤ 0 := if hlt : q < 0 then hneg hlt else (by grind [Rat.abs])
          grind [Rat.abs]
      · by_cases hq : q < 0
        · have := hneg hq; by_cases hy0 : y < 0
          · have := hmode.2 y hy (by grind [Rat.abs]); grind [Rat.abs]
          · grind
        · have : 0 ≤ rv := if hgt : 0 < q then hpos hgt else (by grind [Rat.abs])
          grind [Rat.abs]
    | rto => exact hmode.1

private theorem sq_lt_sq {a b : Rat} (ha : 0 ≤ a) (hb : a < b) : a * a < b * b := by
  have : a * a ≤ a * b := Rat.mul_le_mul_of_nonneg_left (by grind) ha
  have : a * b < b * b := Rat.mul_lt_mul_of_pos_right hb (by grind)
  grind

private theorem sq_le_imp_le {a b : Rat} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b :=
  if hle : a ≤ b then hle else by have := sq_lt_sq hb (by grind : b < a); grind

theorem sqrtRoundsMode_imp_nondetFloat {f : Format} {rm : Mode} {x : Rat} {r : Bits f}
    (h : SqrtRoundsMode f rm x r) : NondetFloat.SqrtRounds f x r := by
  unfold SqrtRoundsMode at h
  cases hv : r.val with
  | nan | inf _ => simp [hv] at h
  | fin s rv =>
    cases s with
    | true => simp [hv] at h
    | false =>
      simp only [hv] at h; obtain ⟨hrv, hmode⟩ := h; refine ⟨rv, hv, ?_⟩
      cases rm with
      | rne | rna =>
        intro y ⟨b, hb⟩
        refine ⟨fun hy => hy.elim (by grind) fun _ => if hle : y ≤ rv then hle else by
          have := (hmode b y hb (by grind)).2 (by grind)
          have := sq_lt_sq (by grind) (show rv + y < y + y by grind); grind,
          fun ⟨hy0, _⟩ => if hle : rv ≤ y then hle else by
          have := (hmode b y hb hy0).1 (by grind)
          have := sq_lt_sq (by grind) (show y + y < rv + y by grind); grind⟩
      | rup => intro y hy; exact ⟨fun hby => hby.elim (by grind) fun hy2 => sq_le_imp_le hrv (Rat.le_trans hy2 hmode.1), fun ⟨hy0, hxy⟩ => hmode.2 y hy hy0 hxy⟩
      | rdn | rtz => intro y hy; exact ⟨fun hby => hby.elim (by grind) fun hy2 => if hy0 : 0 ≤ y then hmode.2 y hy hy0 hy2 else by grind, fun ⟨hy0, hxy⟩ => sq_le_imp_le hy0 (Rat.le_trans hmode.1 hxy)⟩
      | rto => exact hmode.1

private theorem isTiny_bounds {f : Format} {rm : Mode} {tb : Bool} {q : Rat}
    (h : (if tb then isTinyBefore f q else isTinyAfter f rm q) = true) :
    0 < q.abs ∧ q.abs < minNormal f := by
  cases tb with
  | true => simpa [isTinyBefore] using h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, isTinyAfter, Bool.and_eq_true] at h
    have := afterTinyBound_lt_minNormal f; have := halfTiny_lt_minNormal f
    refine ⟨of_decide_eq_true h.1, ?_⟩
    have hr := h.2
    cases rm <;> simp only at hr <;> (try split at hr) <;> (have := of_decide_eq_true hr; grind)

private theorem isSqrtTiny_bounds {f : Format} {rm : Mode} {tb : Bool} {x : Rat}
    (h : (if tb then isSqrtTinyBefore f x else isSqrtTinyAfter f rm x) = true) :
    0 < x ∧ x < minNormal f * minNormal f := by
  cases tb with
  | true => simpa [isSqrtTinyBefore] using h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, isSqrtTinyAfter, Bool.and_eq_true] at h
    have := afterTinyBound_pos f; have := afterTiny_lt_halfTiny f
    have := sq_lt_sq (by grind) (afterTinyBound_lt_minNormal f)
    have := sq_lt_sq (by grind) (halfTiny_lt_minNormal f)
    refine ⟨of_decide_eq_true h.1, ?_⟩
    have hr := h.2
    cases rm <;> simp only at hr <;> (have := of_decide_eq_true hr; grind)

theorem roundsWithFlush_imp_maybeFlush {f : Format} {rm : Mode} {fl tb : Bool}
    {q : Rat} {zs : Option Bool} {r : Bits f}
    (h : RoundsWithFlush f rm fl tb q zs r) : NondetMaybeFlushFloat.Rounds f q zs r := by
  unfold RoundsWithFlush at h
  by_cases hfl : (fl && (if tb then isTinyBefore f q else isTinyAfter f rm q)) = true
  · simp only [hfl, ↓reduceIte] at h; subst h
    have ⟨_, hlt⟩ := isTiny_bounds (Bool.and_eq_true _ _ |>.mp hfl).2
    simp only [NondetMaybeFlushFloat.Rounds, NondetMaybeFlushFloat.RoundsVal, bits_val_zero]
    exact ⟨⟨fun h1 => by simp [h1], fun h2 => by simp [show ¬q < 0 by grind], fun h0 => by grind [Rat.abs]⟩,
      .inr ⟨trivial, hlt⟩⟩
  · simp only [hfl] at h
    exact float_rounds_imp_maybeFlush (roundsMode_imp_nondetFloat h)

theorem sqrtRoundsWithFlush_imp_maybeFlush {f : Format} {rm : Mode} {fl tb : Bool}
    {x : Rat} {r : Bits f}
    (h : SqrtRoundsWithFlush f rm fl tb x r) : NondetMaybeFlushFloat.SqrtRounds f x r := by
  unfold SqrtRoundsWithFlush at h
  by_cases hfl : (fl && (if tb then isSqrtTinyBefore f x else isSqrtTinyAfter f rm x)) = true
  · simp only [hfl, ↓reduceIte] at h; subst h
    exact ⟨0, bits_val_zero f false, .inr ⟨rfl, (isSqrtTiny_bounds (Bool.and_eq_true _ _ |>.mp hfl).2).2⟩⟩
  · simp only [hfl] at h
    exact float_sqrtRounds_imp_maybeFlush (sqrtRoundsMode_imp_nondetFloat h)

private theorem not_tiny_gt_afterTiny (f : Format) {rm : Mode} {tb : Bool} {q : Rat}
    (hpos : 0 < q.abs) (hnt : (if tb then isTinyBefore f q else isTinyAfter f rm q) = false) :
    afterTinyBound f < q.abs := by
  have := afterTinyBound_lt_minNormal f; have := afterTiny_lt_halfTiny f
  cases tb with
  | true => simp only [↓reduceIte, isTinyBefore] at hnt; have := of_decide_eq_false hnt; grind
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, isTinyAfter, decide_eq_true hpos, Bool.true_and] at hnt
    cases rm <;> simp only at hnt <;> (try split at hnt) <;> (have := of_decide_eq_false hnt; grind)

private theorem not_subnormal_of_roundsMode_not_tiny {f : Format} {rm : Mode} {tb : Bool}
    {q : Rat} {zs : Option Bool} {r : Bits f}
    (hnt : (if tb then isTinyBefore f q else isTinyAfter f rm q) = false)
    (hr : RoundsMode f rm q zs r) : r.isSubnormal = false := by
  cases hs : r.isSubnormal; rfl
  exfalso
  obtain ⟨rv, hv, hrv_ne, hrv_le, _⟩ := bits_subnormal_val_bounds hs
  have hnf := roundsMode_imp_nondetFloat hr
  simp only [NondetFloat.Rounds, NondetFloat.RoundsVal, NondetFloatCore.RoundsFullVal, hv] at hnf
  have hq_ne : q ≠ 0 := fun h0 => by
    subst h0; have ⟨h1, h2⟩ := hnf.2 0 (representable_zero f)
    have := h1 Rat.le_refl; have := h2 Rat.le_refl; grind
  have hq_pos : 0 < q.abs := by grind [Rat.abs]
  have := maxSubnormal_lt_afterTinyBound f; have := afterTinyBound_lt_minNormal f
  have hge_mn : minNormal f ≤ q.abs → False := fun _ => by
    by_cases hq0 : 0 < q
    · have := (hnf.2 (minNormal f) (by simpa using representable_minNormal f false)).1 (by grind [Rat.abs]); grind [Rat.abs]
    · have := (hnf.2 (-minNormal f) (by simpa using representable_minNormal f true)).2 (by grind [Rat.abs]); grind [Rat.abs]
  cases tb with
  | true => simp only [isTinyBefore] at hnt; have := of_decide_eq_false hnt; exact hge_mn (by grind)
  | false =>
    simp only [isTinyAfter, decide_eq_true hq_pos, Bool.true_and] at hnt
    unfold RoundsMode at hr; simp only [hv] at hr; obtain ⟨_, _, hmode⟩ := hr
    have := maxSubnormal_add_minNormal f; have := afterTiny_lt_halfTiny f
    cases rm with
    | rne | rna =>
      have := of_decide_eq_false hnt
      have hsb := bits_toRat?_sign_bound (by simp [Bits.toRat?, hv] : r.toRat? = some rv)
      by_cases hq0 : 0 < q
      · have := (hmode (minNormalBits f false) (minNormal f) (by simpa using minNormalBits_toRat? f false)).1
        have : 0 ≤ rv := by simpa [hnf.1.2.1 hq0] using hsb
        grind [Rat.abs]
      · have := (hmode (minNormalBits f true) (-minNormal f) (by simpa using minNormalBits_toRat? f true)).1
        have : rv ≤ 0 := by simpa [hnf.1.1 (by grind)] using hsb
        grind [Rat.abs]
    | rup => by_cases hq : 0 < q <;> simp only [hq, ↓reduceIte] at hnt <;> have := of_decide_eq_false hnt <;> first | (have := hmode.1; grind [Rat.abs]) | exact hge_mn (by grind)
    | rdn => by_cases hq : q < 0 <;> simp only [hq, ↓reduceIte] at hnt <;> have := of_decide_eq_false hnt <;> first | (have := hmode.1; grind [Rat.abs]) | exact hge_mn (by grind)
    | rtz | rto => have := of_decide_eq_false hnt; exact hge_mn (by grind)

theorem roundsWithFlush_true_imp_flush {f : Format} {rm : Mode} {tb : Bool}
    {q : Rat} {zs : Option Bool} {r : Bits f}
    (h : RoundsWithFlush f rm true tb q zs r) : NondetFlushFloat.Rounds f q zs r := by
  unfold RoundsWithFlush at h; simp only [Bool.true_and] at h
  cases hfl : (if tb then isTinyBefore f q else isTinyAfter f rm q) with
  | true =>
    simp only [hfl, ↓reduceIte] at h; subst h; have ⟨_, hlt⟩ := isTiny_bounds hfl
    simp only [NondetFlushFloat.Rounds, bits_normVal?_zero]
    exact ⟨⟨fun h1 => by simp [h1], fun h2 => by simp [show ¬q < 0 by grind], fun _ => by grind [Rat.abs]⟩, .inr ⟨trivial, hlt⟩⟩
  | false =>
    simp only [hfl, Bool.false_eq_true, ↓reduceIte] at h
    have hnf := roundsMode_imp_nondetFloat h
    unfold NondetFlushFloat.Rounds; rw [bits_normVal?_of_not_subnormal (not_subnormal_of_roundsMode_not_tiny hfl h)]
    unfold NondetFloat.Rounds NondetFloat.RoundsVal NondetFloatCore.RoundsFullVal at hnf
    cases hv : r.val with
    | nan => simp [hv] at hnf
    | inf _ => simpa [hv] using hnf
    | fin _ _ =>
      simp only [hv] at hnf; refine ⟨hnf.1, ?_⟩
      by_cases hq0 : q = 0
      · subst hq0; have ⟨h1, h2⟩ := hnf.2 0 (representable_zero f)
        have := h1 Rat.le_refl; have := h2 Rat.le_refl
        exact .inr ⟨by grind, by simpa [Rat.abs] using minNormal_pos f⟩
      · exact .inl ⟨not_tiny_gt_afterTiny f (by grind [Rat.abs]) hfl, fun y hy => hnf.2 y (normalRep_imp_representable hy)⟩

private theorem not_sqrtTiny_gt_sq_afterTiny (f : Format) {rm : Mode} {tb : Bool} {x : Rat}
    (hpos : 0 < x) (hnt : (if tb then isSqrtTinyBefore f x else isSqrtTinyAfter f rm x) = false) :
    afterTinyBound f * afterTinyBound f < x := by
  have := afterTinyBound_pos f
  have := sq_lt_sq (by grind) (afterTinyBound_lt_minNormal f)
  have := sq_lt_sq (by grind) (afterTiny_lt_halfTiny f)
  cases tb with
  | true => simp only [isSqrtTinyBefore] at hnt; have := of_decide_eq_false hnt; grind
  | false =>
    simp only [isSqrtTinyAfter, decide_eq_true hpos, Bool.true_and] at hnt
    cases rm <;> simp only at hnt <;> (have := of_decide_eq_false hnt; grind)

private theorem not_subnormal_of_sqrtRoundsMode_not_tiny {f : Format} {rm : Mode} {tb : Bool}
    {x : Rat} {r : Bits f}
    (hnt : (if tb then isSqrtTinyBefore f x else isSqrtTinyAfter f rm x) = false)
    (hr : SqrtRoundsMode f rm x r) : r.isSubnormal = false := by
  cases hs : r.isSubnormal; rfl
  exfalso
  obtain ⟨rv, hv, hrv_ne, hrv_le, _⟩ := bits_subnormal_val_bounds hs
  obtain ⟨rv', hv', hbr⟩ := sqrtRoundsMode_imp_nondetFloat hr
  rw [hv, Val.fin.injEq] at hv'; obtain ⟨hsign, rfl⟩ := hv'
  have hsb := bits_toRat?_sign_bound (by simp [Bits.toRat?, hv] : r.toRat? = some rv)
  rw [hsign] at hsb
  have := maxSubnormal_lt_afterTinyBound f; have := afterTinyBound_lt_minNormal f
  have hx_pos : 0 < x := if hgt : 0 < x then hgt else by
    have := (hbr 0 (representable_zero f)).2 ⟨Rat.le_refl, by grind⟩; grind
  have hge_mn : minNormal f * minNormal f ≤ x → False := fun hge => by
    have := (hbr (minNormal f) (by simpa using representable_minNormal f false)).1 (.inr hge); grind [Rat.abs]
  cases tb with
  | true => simp only [isSqrtTinyBefore] at hnt; have := of_decide_eq_false hnt; exact hge_mn (by grind)
  | false =>
    simp only [isSqrtTinyAfter, decide_eq_true hx_pos, Bool.true_and] at hnt
    unfold SqrtRoundsMode at hr; rw [hv, hsign] at hr; obtain ⟨_, hmode⟩ := hr
    have := maxSubnormal_add_minNormal f; have := afterTiny_lt_halfTiny f; have := afterTinyBound_pos f; have := minNormal_pos f
    cases rm with
    | rne | rna =>
      have := of_decide_eq_false hnt
      have := ((hmode (minNormalBits f false) (minNormal f) (by simpa using minNormalBits_toRat? f false) (by grind)).2 (by grind [Rat.abs])).1
      have := sq_lt_sq (by grind) (show rv + minNormal f < 2 * halfTinyBound f by grind [Rat.abs]); grind
    | rup =>
      have := of_decide_eq_false hnt; have := hmode.1
      have := sq_lt_sq (by grind) (show rv < afterTinyBound f by grind [Rat.abs]); grind
    | rdn | rtz | rto => have := of_decide_eq_false hnt; exact hge_mn (by grind)

theorem sqrtRoundsWithFlush_true_imp_flush {f : Format} {rm : Mode} {tb : Bool}
    {x : Rat} {r : Bits f}
    (h : SqrtRoundsWithFlush f rm true tb x r) : NondetFlushFloat.SqrtRounds f x r := by
  unfold SqrtRoundsWithFlush at h; simp only [Bool.true_and] at h
  cases hfl : (if tb then isSqrtTinyBefore f x else isSqrtTinyAfter f rm x) with
  | true =>
    simp only [hfl, ↓reduceIte] at h; subst h
    simp only [NondetFlushFloat.SqrtRounds, bits_normVal?_zero]; exact .inr ⟨trivial, (isSqrtTiny_bounds hfl).2⟩
  | false =>
    simp only [hfl, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rv, hv, hbr⟩ := sqrtRoundsMode_imp_nondetFloat h
    unfold NondetFlushFloat.SqrtRounds
    rw [bits_normVal?_of_not_subnormal (not_subnormal_of_sqrtRoundsMode_not_tiny hfl h), hv]
    by_cases hx : 0 < x
    · exact .inl ⟨not_sqrtTiny_gt_sq_afterTiny f hx hfl, fun y hy => hbr y (normalRep_imp_representable hy)⟩
    · have := (hbr 0 (representable_zero f)).1 (.inl Rat.le_refl)
      have := (hbr 0 (representable_zero f)).2 ⟨Rat.le_refl, by grind⟩
      have := Rat.mul_pos (minNormal_pos f) (minNormal_pos f); exact .inr ⟨by grind, by grind⟩

private theorem rat_intCast_lt {a b : Int} (h : a < b) : (a : Rat) < (b : Rat) := by
  have h1 : ((a + 1 : Int) : Rat) ≤ (b : Rat) := Rat.le_floor_iff.mp (by simpa using (by omega : a + 1 ≤ b))
  have h2 : ((a + 1 : Int) : Rat) = (a : Rat) + 1 := by simp [Rat.intCast_add]
  grind

theorem intRoundMode_imp_dyn {rm : Mode} {q : Rat} {t : Int}
    (h : IntRoundMode rm q t) : IntRnd.dyn q t := by
  cases rm with
  | rne | rna =>
    have := Rat.floor_le q; have : q ≤ (q.ceil : Rat) := Rat.le_ceil
    have hcf : q.ceil ≤ q.floor + 1 := Rat.ceil_le_iff.mpr (by have := Rat.lt_floor_add_one (a := q); grind)
    have := h.1 q.floor; have := h.1 q.ceil
    have : q.floor ≤ t := if hge : q.floor ≤ t then hge else by have := rat_intCast_lt (by omega : t < q.floor); grind [Rat.abs]
    have : t ≤ q.ceil := if hle : t ≤ q.ceil then hle else by have := rat_intCast_lt (by omega : q.ceil < t); grind [Rat.abs]
    show t = q.floor ∨ t = q.ceil; omega
  | rup => exact .inr h
  | rdn => exact .inl h
  | rtz => simp only [IntRoundMode, ratTrunc] at h; split at h <;> first | exact .inl h | exact .inr h
  | rto => exact h.1

/-! ## Section 2: Exact `*DefaultFloat ↔ *ParamFloat Cfg.default` Equivalences -/

private theorem roundsWithFlush_false_iff (f : Format) (rm : Mode) (tb : Bool)
    (q : Rat) (zs : Option Bool) (r : Bits f) :
    RoundsWithFlush f rm false tb q zs r ↔ RoundsMode f rm q zs r := by
  simp [RoundsWithFlush]

private theorem sqrtRoundsWithFlush_false_iff (f : Format) (rm : Mode) (tb : Bool)
    (x : Rat) (r : Bits f) :
    SqrtRoundsWithFlush f rm false tb x r ↔ SqrtRoundsMode f rm x r := by
  simp [SqrtRoundsWithFlush]

private theorem aarch64_flushes_default (f : Format) :
    AArch64ParamFloat.flushes AArch64ParamFloat.Cfg.default f = false := by
  simp [AArch64ParamFloat.flushes]

private theorem aarch64_selectNaN_default {f : Format} (ops : List (Bits f)) :
    AArch64ParamFloat.selectNaN false ops = AArch64DefaultFloat.selectNaN ops := by
  have hp : AArch64ParamFloat.processNaN (f := f) false = ArchFloatCore.Bits.quiet :=
    funext fun _ => rfl
  simp only [AArch64ParamFloat.selectNaN, AArch64DefaultFloat.selectNaN, hp]
  cases ops.find? Bits.isSNaN <;> rfl

section DefaultIff

private theorem realize_def_iff (f : Format) (tb : Bool) (defNaN : Bits f) (id : Ideal)
    (Q : Bits f → Prop) :
    (match id, Q with
      | .nan, Q => Q defNaN
      | .inf s, Q => Q (Bits.inf f s)
      | .fin q zs, Q => ∀ r, RoundsMode f .rne q zs r → Q r
      | .sqrt x, Q => ∀ r, SqrtRoundsMode f .rne x r → Q r) ↔
    realizeMode f .rne false tb defNaN id Q := by
  cases id <;> simp [realizeMode, roundsWithFlush_false_iff, sqrtRoundsWithFlush_false_iff]

theorem x64Default_iff_param_default_realize (f : Format) (id : Ideal) (Q : Bits f → Prop) :
    X64DefaultFloat.realize f id Q ↔ X64ParamFloat.realize f X64ParamFloat.Cfg.default id Q :=
  realize_def_iff f false _ id Q

theorem aarch64Default_iff_param_default_realize (f : Format) (id : Ideal) (Q : Bits f → Prop) :
    AArch64DefaultFloat.realize f id Q ↔
      AArch64ParamFloat.realize f AArch64ParamFloat.Cfg.default id Q := by
  simp only [AArch64DefaultFloat.realize, AArch64ParamFloat.realize, aarch64_flushes_default]
  exact realize_def_iff f true _ id Q

theorem rv64gcDefault_iff_param_default_realize (f : Format) (id : Ideal) (Q : Bits f → Prop) :
    RV64GCDefaultFloat.realize f id Q ↔
      RV64GCParamFloat.realize f RV64GCParamFloat.Cfg.default id Q :=
  realize_def_iff f false _ id Q

private theorem x64_withNaN_def {f : Format} (ops : List (Bits f)) (id : Ideal) (Q : Bits f → Prop) :
    X64DefaultFloat.withNaN ops (X64DefaultFloat.realize f id) Q ↔
      X64ParamFloat.withNaN ops (X64ParamFloat.realize f X64ParamFloat.Cfg.default id) Q := by
  unfold X64DefaultFloat.withNaN X64ParamFloat.withNaN X64DefaultFloat.propagateNaN X64ParamFloat.propagateNaN
  cases (ops.find? Bits.isNaN).map ArchFloatCore.Bits.quiet
  · exact x64Default_iff_param_default_realize f id Q
  · exact Iff.rfl

private theorem aarch64_withNaN_def {f : Format} (ops : List (Bits f)) (id : Ideal)
    (Q : Bits f → Prop) :
    AArch64DefaultFloat.withNaN ops (AArch64DefaultFloat.realize f id) Q ↔
      AArch64ParamFloat.withNaN AArch64ParamFloat.Cfg.default ops
        (AArch64ParamFloat.realize f AArch64ParamFloat.Cfg.default id) Q := by
  simp only [AArch64DefaultFloat.withNaN, AArch64ParamFloat.withNaN, aarch64_selectNaN_default]
  cases AArch64DefaultFloat.selectNaN ops
  · exact aarch64Default_iff_param_default_realize f id Q
  · exact Iff.rfl

local syntax "default_iff_tactic" ident ident ident ident
    ("[" ident,+ ":" bracketedBinder* "|" ident* "=>" tacticSeq "]")* : command
local macro_rules
  | `(default_iff_tactic $pfx $dNs $pNs $cfg $[[$ops,* : $bs* | $args* => $tacs]]*) => do
    let mut cmds := #[]
    for h : i in [:ops.size] do
      for op in ops[i].getElems do
        let opId := op.getId.eraseMacroScopes
        let n := Lean.mkIdent <| .mkSimple s!"{pfx.getId.eraseMacroScopes}Default_iff_param_default_{opId}"
        let d := Lean.mkIdent (dNs.getId.eraseMacroScopes ++ opId)
        let p := Lean.mkIdent (pNs.getId.eraseMacroScopes ++ opId)
        let b := bs[i]!; let a := args[i]!; let t := tacs[i]!
        cmds := cmds.push <| ← `(theorem $n $b:bracketedBinder* : $d $a:ident* ↔ $p $cfg $a:ident* := by
          unfold $d $p; first | $t:tacticSeq)
    return Lean.mkNullNode cmds

local syntax "default_iff_term" ident ident ident "[" term:max* "]"
    ("[" ident,+ ":" bracketedBinder* "|" ident* "=>" term "]")* : command
local macro_rules
  | `(default_iff_term $pfx $dNs $pNs [$cfg*] $[[$ops,* : $bs* | $args* => $pfs]]*) => do
    let mut cmds := #[]
    for h : i in [:ops.size] do
      for op in ops[i].getElems do
        let opId := op.getId.eraseMacroScopes
        let n := Lean.mkIdent <| .mkSimple s!"{pfx.getId.eraseMacroScopes}Default_iff_param_default_{opId}"
        let d := Lean.mkIdent (dNs.getId.eraseMacroScopes ++ opId)
        let p := Lean.mkIdent (pNs.getId.eraseMacroScopes ++ opId)
        let b := bs[i]!; let a := args[i]!; let pf := pfs[i]!
        cmds := cmds.push <| ← `(theorem $n $b:bracketedBinder* : $d $a:ident* ↔ $p $cfg* $a:ident* := $pf)
    return Lean.mkNullNode cmds

default_iff_tactic x64 X64DefaultFloat X64ParamFloat X64ParamFloat.Cfg.default
  [add, sub, mul, div : {f : Format} (a b : Bits f) (Q : Bits f → Prop) | a b Q =>
    simp only [bits_flush_false]; exact x64_withNaN_def _ _ Q]
  [sqrt : {f : Format} (a : Bits f) (Q : Bits f → Prop) | a Q =>
    simp only [bits_flush_false]; exact x64_withNaN_def _ _ Q]
  [fma : {f : Format} (x y z : Bits f) (Q : Bits f → Prop) | x y z Q =>
    simp only [bits_flush_false]; exact x64_withNaN_def _ _ Q]
  [convert : {src dst : Format} (a : Bits src) (Q : Bits dst → Prop) | a Q =>
    simp only [X64ParamFloat.convertWith, bits_flush_false]; split; exact Iff.rfl; exact x64Default_iff_param_default_realize dst _ Q]
  [min, max : {f : Format} (a b : Bits f) (Q : Bits f → Prop) | a b Q =>
    simp [X64DefaultFloat.minMax, X64ParamFloat.minMax, bits_flush_false]]
  [compare : {f : Format} (a b : Bits f) (Q : Option Ordering → Prop) | a b Q =>
    simp [bits_flush_false]]
  [toInt, toIntTrunc : {f : Format} (w : Nat) (a : Bits f) (Q : BitVec w → Prop) | w a Q =>
    simp [X64DefaultFloat.intIndefinite, X64ParamFloat.intIndefinite, bits_flush_false]]

default_iff_term x64 X64DefaultFloat X64ParamFloat [X64ParamFloat.Cfg.default]
  [ofRat : {f : Format} (q : Rat) (Q : Bits f → Prop) | q Q => x64Default_iff_param_default_realize f _ Q]
  [ofInt : {f : Format} (n : Int) (Q : Bits f → Prop) | n Q => x64Default_iff_param_default_ofRat n Q]
  [cmpPred : {f : Format} (p : CmpPred) (a b : Bits f) (Q : Bool → Prop) | p a b Q => x64Default_iff_param_default_compare a b _]

default_iff_tactic aarch64 AArch64DefaultFloat AArch64ParamFloat AArch64ParamFloat.Cfg.default
  [fadd, fsub, fmul, fdiv : {f : Format} (a b : Bits f) (Q : Bits f → Prop) | a b Q =>
    simp only [aarch64_flushes_default, bits_flush_false]; exact aarch64_withNaN_def _ _ Q]
  [fsqrt : {f : Format} (a : Bits f) (Q : Bits f → Prop) | a Q =>
    simp only [aarch64_flushes_default, bits_flush_false]; exact aarch64_withNaN_def _ _ Q]
  [fmadd : {f : Format} (x y z : Bits f) (Q : Bits f → Prop) | x y z Q =>
    simp only [aarch64_flushes_default, bits_flush_false, aarch64_selectNaN_default]
    cases AArch64DefaultFloat.selectNaN [z, x, y]; exact aarch64Default_iff_param_default_realize f _ Q; exact Iff.rfl]
  [fcvt : {src dst : Format} (a : Bits src) (Q : Bits dst → Prop) | a Q =>
    simp only [AArch64ParamFloat.convertNaN, Bool.false_eq_true, ↓reduceIte]
    rw [show AArch64ParamFloat.flushes { AArch64ParamFloat.Cfg.default with fz16 := false } src = false from aarch64_flushes_default src, bits_flush_false]
    split; exact Iff.rfl; exact aarch64Default_iff_param_default_realize dst _ Q]
  [bfcvt : (a : F32) (Q : BF16 → Prop) | a Q =>
    simp only [AArch64DefaultFloat.fcvt, AArch64ParamFloat.convertNaN, aarch64_flushes_default, bits_flush_false, Bool.false_eq_true, ↓reduceIte]
    split; exact Iff.rfl; exact aarch64Default_iff_param_default_realize bfloat16 _ Q]
  [minMax : {f : Format} (max : Bool) (a b : Bits f) (Q : Bits f → Prop) | max a b Q =>
    simp only [AArch64DefaultFloat.withNaN, AArch64ParamFloat.withNaN, aarch64_flushes_default, bits_flush_false, aarch64_selectNaN_default]; exact Iff.rfl]
  [compare : {f : Format} (a b : Bits f) (Q : Option Ordering → Prop) | a b Q =>
    simp [aarch64_flushes_default, bits_flush_false]]
  [toFixed : {f : Format} (irm : Mode) (signed : Bool) (w : Nat) (a : Bits f) (Q : BitVec w → Prop) | irm signed w a Q =>
    simp [show AArch64DefaultFloat.saturate (f := f) signed w = AArch64ParamFloat.saturate signed w from funext fun _ => rfl, aarch64_flushes_default, bits_flush_false]]

default_iff_term aarch64 AArch64DefaultFloat AArch64ParamFloat [AArch64ParamFloat.Cfg.default]
  [fnmul : {f : Format} (a b : Bits f) (Q : Bits f → Prop) | a b Q => aarch64Default_iff_param_default_fmul a b _]
  [fmsub : {f : Format} (x y z : Bits f) (Q : Bits f → Prop) | x y z Q => aarch64Default_iff_param_default_fmadd x.neg y z Q]
  [fnmadd : {f : Format} (x y z : Bits f) (Q : Bits f → Prop) | x y z Q => aarch64Default_iff_param_default_fmadd x.neg y z.neg Q]
  [fnmsub : {f : Format} (x y z : Bits f) (Q : Bits f → Prop) | x y z Q => aarch64Default_iff_param_default_fmadd x y z.neg Q]
  [ofRat : {f : Format} (q : Rat) (Q : Bits f → Prop) | q Q => aarch64Default_iff_param_default_realize f _ Q]
  [ofInt : {f : Format} (n : Int) (Q : Bits f → Prop) | n Q => aarch64Default_iff_param_default_ofRat n Q]
  [fmin : {f : Format} (a b : Bits f) (Q : Bits f → Prop) | a b Q => aarch64Default_iff_param_default_minMax false a b Q]
  [fmax : {f : Format} (a b : Bits f) (Q : Bits f → Prop) | a b Q => aarch64Default_iff_param_default_minMax true a b Q]
  [minMaxNum : {f : Format} (max : Bool) (a b : Bits f) (Q : Bits f → Prop) | max a b Q => aarch64Default_iff_param_default_minMax max _ _ Q]
  [fminnm : {f : Format} (a b : Bits f) (Q : Bits f → Prop) | a b Q => aarch64Default_iff_param_default_minMaxNum false a b Q]
  [fmaxnm : {f : Format} (a b : Bits f) (Q : Bits f → Prop) | a b Q => aarch64Default_iff_param_default_minMaxNum true a b Q]
  [cmpPred : {f : Format} (p : CmpPred) (a b : Bits f) (Q : Bool → Prop) | p a b Q => aarch64Default_iff_param_default_compare a b _]

default_iff_term rv64gc RV64GCDefaultFloat RV64GCParamFloat [RV64GCParamFloat.Cfg.default]
  [fadd, fsub, fmul, fdiv : {f : Format} (a b : Bits f) (Q : Bits f → Prop) | a b Q => rv64gcDefault_iff_param_default_realize f _ Q]
  [fsqrt : {f : Format} (a : Bits f) (Q : Bits f → Prop) | a Q => rv64gcDefault_iff_param_default_realize f _ Q]
  [fmadd, fmsub, fnmsub, fnmadd : {f : Format} (x y z : Bits f) (Q : Bits f → Prop) | x y z Q => rv64gcDefault_iff_param_default_realize f _ Q]
  [fcvt : {src dst : Format} (a : Bits src) (Q : Bits dst → Prop) | a Q => rv64gcDefault_iff_param_default_realize dst _ Q]
  [ofRat : {f : Format} (q : Rat) (Q : Bits f → Prop) | q Q => rv64gcDefault_iff_param_default_realize f _ Q]
  [ofInt : {f : Format} (n : Int) (Q : Bits f → Prop) | n Q => rv64gcDefault_iff_param_default_ofRat n Q]
  [toInt : {f : Format} (signed : Bool) (w : Nat) (a : Bits f) (Q : BitVec w → Prop) | signed w a Q => Iff.rfl]

default_iff_term rv64gc RV64GCDefaultFloat RV64GCParamFloat []
  [fmin, fmax : {f : Format} (a b : Bits f) (Q : Bits f → Prop) | a b Q => Iff.rfl]
  [compare : {f : Format} (a b : Bits f) (Q : Option Ordering → Prop) | a b Q => Iff.rfl]
  [cmpPred : {f : Format} (p : CmpPred) (a b : Bits f) (Q : Bool → Prop) | p a b Q => Iff.rfl]
  [toIntTrunc : {f : Format} (signed : Bool) (w : Nat) (a : Bits f) (Q : BitVec w → Prop) | signed w a Q => Iff.rfl]

end DefaultIff

/-! ## Section 3: Full Refinement Arrows from `Nondet*` Lattice into All 6 Arch Models -/

/-! ### 3.0 Shared Realization, Flushing, NaN-Selection, Sign, & `toInt` Bridges -/

theorem maybeFlush_realize_imp_realizeMode {f : Format} {rm : Mode} {fl tb : Bool}
    {defNaN : Bits f} (hdef : defNaN.isQNaN = true) (id : Ideal) (Q : Bits f → Prop)
    (h : NondetMaybeFlushFloat.realize f id Q) :
    realizeMode f rm fl tb defNaN id Q := by
  cases id with
  | nan => exact h defNaN hdef
  | inf s => exact h
  | fin q zs => exact fun r hr => h r (roundsWithFlush_imp_maybeFlush hr)
  | sqrt x => exact fun r hr => h r (sqrtRoundsWithFlush_imp_maybeFlush hr)

theorem float_realize_imp_realizeMode_false {f : Format} {rm : Mode} {tb : Bool}
    {defNaN : Bits f} (hdef : defNaN.isQNaN = true) (id : Ideal) (Q : Bits f → Prop)
    (h : NondetFloat.realize f id Q) :
    realizeMode f rm false tb defNaN id Q := by
  cases id with
  | nan => exact h defNaN hdef
  | inf s => exact h
  | fin q zs =>
    exact fun r hr => h r (roundsMode_imp_nondetFloat ((roundsWithFlush_false_iff f rm tb q zs r).mp hr))
  | sqrt x =>
    exact fun r hr => h r (sqrtRoundsMode_imp_nondetFloat ((sqrtRoundsWithFlush_false_iff f rm tb x r).mp hr))

theorem flush_realize_imp_realizeMode_true {f : Format} {rm : Mode} {tb : Bool}
    {defNaN : Bits f} (hdef : defNaN.isQNaN = true) (id : Ideal) (Q : Bits f → Prop)
    (h : NondetFlushFloat.realize f id Q) :
    realizeMode f rm true tb defNaN id Q := by
  cases id with
  | nan => exact h defNaN hdef
  | inf s => exact h
  | fin q zs => exact fun r hr => h r (roundsWithFlush_true_imp_flush hr)
  | sqrt x => exact fun r hr => h r (sqrtRoundsWithFlush_true_imp_flush hr)

private theorem bits_zero_neg (f : Format) (s : Bool) : (Bits.zero f s).neg = Bits.zero f (!s) := by
  apply bits_ext_fields <;> simp [bits_neg_fields, bits_zero_fields]

private theorem bits_inf_neg (f : Format) (s : Bool) : (Bits.inf f s).neg = Bits.inf f (!s) := by
  apply bits_ext_fields <;> simp [bits_neg_fields, bits_inf_fields]

private theorem bits_flush_neg {f : Format} (d : Bool) (a : Bits f) :
    (a.flush d).neg = a.neg.flush d := by
  unfold Bits.flush; rw [bits_neg_isSubnormal, (bits_neg_fields a).1]
  split; exact bits_zero_neg f a.sign; rfl

private theorem bits_zero_isNaN (f : Format) (s : Bool) : (Bits.zero f s).isNaN = false := by
  simp [Bits.isNaN, bits_zero_fields, zero_exp_ne_neg_one]

private theorem bits_isNaN_false_of_isSubnormal {f : Format} {a : Bits f}
    (hs : a.isSubnormal = true) : a.isNaN = false := by
  simp only [Bits.isSubnormal, Bool.and_eq_true, beq_iff_eq] at hs
  simp [Bits.isNaN, hs.1, zero_exp_ne_neg_one]

private theorem bits_flush_isQNaN {f : Format} (d : Bool) (a : Bits f) :
    (a.flush d).isQNaN = a.isQNaN := by
  unfold Bits.flush; split
  · rename_i h; simp [Bits.isQNaN, bits_zero_isNaN, bits_isNaN_false_of_isSubnormal (Bool.and_eq_true _ _ |>.mp h).2]
  · rfl

private theorem bits_flush_inf (f : Format) (d s : Bool) :
    (Bits.inf f s).flush d = Bits.inf f s :=
  bits_flush_of_not_subnormal (bits_isSubnormal_inf f s) d

private theorem bits_neg_isNaN {f : Format} (a : Bits f) : a.neg.isNaN = a.isNaN := by
  simp [Bits.isNaN, bits_neg_fields]

private theorem bits_neg_isQNaN {f : Format} (a : Bits f) : a.neg.isQNaN = a.isQNaN := by
  simp [Bits.isQNaN, bits_neg_isNaN, bits_neg_fields]

private def valNeg : Val → Val
  | .nan => .nan
  | .inf s => .inf (!s)
  | .fin s q => .fin (!s) (-q)

private theorem bits_val_neg {f : Format} (a : Bits f) : a.neg.val = valNeg a.val := by
  unfold Bits.val
  rw [(bits_neg_fields a).1, (bits_neg_fields a).2.1, (bits_neg_fields a).2.2]
  split
  · split <;> rfl
  · cases a.sign <;> simp [valNeg]

private theorem bits_normVal?_neg {f : Format} (a : Bits f) :
    a.neg.normVal? = a.normVal?.map valNeg := by
  unfold Bits.normVal?
  rw [(bits_neg_fields a).1, (bits_neg_fields a).2.1, (bits_neg_fields a).2.2]
  split
  · split <;> rfl
  · split
    · split <;> simp [valNeg]
    · cases a.sign <;> simp [valNeg]

private theorem val_mul_neg_left (v1 v2 : Val) :
    (valNeg v1).mul v2 = valNeg (v1.mul v2) := by
  cases v1 with
  | nan => rfl
  | inf s => cases v2 with | nan => rfl | inf t => cases s <;> cases t <;> rfl | fin t _ => simp only [valNeg, Val.mul]; split; rfl; cases s <;> cases t <;> rfl
  | fin s x => cases v2 with | nan => rfl | inf t => simp only [valNeg, Val.mul]; by_cases hx : x = 0 <;> simp [hx, show ¬x = 0 → ¬-x = 0 by grind] | fin t _ => simp only [valNeg, Val.mul, Rat.neg_mul]; cases s <;> cases t <;> rfl

private theorem signOk_neg {q : Rat} {zs : Option Bool} {s : Bool}
    (h : SignOk q zs s) : SignOk (-q) (zs.map (!·)) (!s) :=
  ⟨fun _ => by simp [h.2.1 (by grind)], fun _ => by simp [h.1 (by grind)], fun _ z hz => by
    cases zs with | none => simp at hz | some z0 => simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hz; subst hz; simp [h.2.2 (by grind) z0 (by simp)]⟩

private theorem bracketsOn_neg {g : Rat → Prop} (hneg : ∀ y, g y → g (-y)) {q rv : Rat}
    (h : BracketsOn g (· ≤ q) (q ≤ ·) rv) :
    BracketsOn g (· ≤ -q) (-q ≤ ·) (-rv) := fun y hy =>
  let ⟨h1, h2⟩ := h (-y) (hneg y hy)
  ⟨fun _ => by have := h2 (by grind); grind, fun _ => by have := h1 (by grind); grind⟩

private theorem nondetFloat_rounds_neg {f : Format} {q : Rat} {zs : Option Bool} {r : Bits f}
    (h : NondetFloat.Rounds f q zs r) : NondetFloat.Rounds f (-q) (zs.map (!·)) r.neg := by
  unfold NondetFloat.Rounds NondetFloat.RoundsVal NondetFloatCore.RoundsFullVal at h ⊢; rw [bits_val_neg]
  cases hv : r.val with
  | nan => simp [hv] at h
  | inf _ => simp only [hv, valNeg] at h ⊢; exact ⟨signOk_neg h.1, by grind⟩
  | fin _ _ => simp only [hv, valNeg] at h ⊢; exact ⟨signOk_neg h.1, bracketsOn_neg (fun _ ⟨b, hb⟩ => ⟨b.neg, bits_neg_toRat? hb⟩) h.2⟩

private theorem nondetMaybeFlush_rounds_neg {f : Format} {q : Rat} {zs : Option Bool} {r : Bits f}
    (h : NondetMaybeFlushFloat.Rounds f q zs r) :
    NondetMaybeFlushFloat.Rounds f (-q) (zs.map (!·)) r.neg := by
  unfold NondetMaybeFlushFloat.Rounds NondetMaybeFlushFloat.RoundsVal at h ⊢; rw [bits_val_neg]
  cases hv : r.val with
  | nan => simp [hv] at h
  | inf _ => simp only [hv, valNeg] at h ⊢; exact ⟨signOk_neg h.1, by grind⟩
  | fin _ _ =>
    simp only [hv, valNeg] at h ⊢
    exact ⟨signOk_neg h.1, h.2.imp (bracketsOn_neg fun _ ⟨b, hb⟩ => ⟨b.neg, bits_neg_toRat? hb⟩) fun ⟨_, _⟩ => ⟨by grind, by grind [Rat.abs]⟩⟩

private theorem nondetFlush_rounds_neg {f : Format} {q : Rat} {zs : Option Bool} {r : Bits f}
    (h : NondetFlushFloat.Rounds f q zs r) :
    NondetFlushFloat.Rounds f (-q) (zs.map (!·)) r.neg := by
  unfold NondetFlushFloat.Rounds at h ⊢; rw [bits_normVal?_neg]
  cases hv : r.normVal? with
  | none => simp [hv] at h
  | some v =>
    cases v with
    | nan => simp [hv] at h
    | inf _ => simp only [hv, Option.map_some, valNeg] at h ⊢; exact ⟨signOk_neg h.1, by grind⟩
    | fin _ _ =>
      simp only [hv, Option.map_some, valNeg] at h ⊢
      exact ⟨signOk_neg h.1, h.2.imp
        (fun ⟨_, hbr⟩ => ⟨by grind [Rat.abs], bracketsOn_neg (fun _ ⟨b, hb⟩ => ⟨b.neg, bits_neg_toNormalRat? hb⟩) hbr⟩)
        (fun ⟨_, _⟩ => ⟨by grind, by grind [Rat.abs]⟩)⟩

private theorem realize_valNeg {f : Format} {R : Rat → Option Bool → Bits f → Prop}
    {rl : Ideal → (Bits f → Prop) → Prop}
    (hrl : ∀ v Q, rl (Val.exact v) Q ↔ match v with
      | .nan => ∀ r : Bits f, r.isQNaN = true → Q r
      | .inf s => Q (Bits.inf f s)
      | .fin s q => ∀ r, R q (some s) r → Q r)
    (hR : ∀ {q zs r}, R q zs r → R (-q) (zs.map (!·)) r.neg) (v : Val) (Q : Bits f → Prop)
    (h : rl (Val.exact (valNeg v)) Q) : rl (Val.exact v) (fun r => Q r.neg) := by
  rw [hrl] at h ⊢
  cases v with
  | nan => exact fun r hr => h r.neg (by simpa [bits_neg_isQNaN] using hr)
  | inf s => simpa [valNeg, bits_inf_neg] using h
  | fin s q => exact fun r hr => h r.neg (by simpa [Option.map_some] using hR hr)

private theorem bits_zero_of_val_fin_zero {f : Format} {a : Bits f} {s : Bool}
    (h : a.val = .fin s 0) : a = Bits.zero f s := by
  have hns : a.isSubnormal = false := by
    cases hs : a.isSubnormal; rfl
    obtain ⟨_, hv, _, _, _⟩ := bits_subnormal_val_bounds hs; rw [h, Val.fin.injEq] at hv; grind [Rat.abs]
  have hexp0 : a.exp = 0#_ := by
    cases he : (a.exp == 0#_) with
    | true => exact eq_of_beq he
    | false =>
      exfalso; unfold Bits.val at h
      have hne_inf : (a.exp == -1#_) = false := by cases h1 : (a.exp == -1#_); rfl; simp [h1] at h; split at h <;> cases h
      simp only [hne_inf, Bool.false_eq_true, ↓reduceIte, he] at h
      have h1 : (0 : Rat) < ((2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat : Nat) : Rat) := by
        exact_mod_cast Nat.add_pos_left (Nat.two_pow_pos _) _
      have := Rat.mul_pos h1 (rat_zpow_pos ((a.exp.toNat : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit))
      rw [Val.fin.injEq] at h; cases a.sign <;> simp at h <;> grind
  exact bits_ext_fields (by rw [bits_val_sign_eq h, (bits_zero_fields f s).1])
    (by rw [hexp0, (bits_zero_fields f s).2.1])
    (by rw [show a.mant = 0#_ by simpa [Bits.isSubnormal, hexp0] using hns, (bits_zero_fields f s).2.2])

private theorem x64_propagateNaN_some {f : Format} {ops : List (Bits f)} {n : Bits f}
    (h : X64ParamFloat.propagateNaN ops = some n) :
    n.isQNaN = true ∧ ∃ a ∈ ops, a.isNaN = true := by
  unfold X64ParamFloat.propagateNaN at h
  cases hf : ops.find? Bits.isNaN with
  | none => simp [hf] at h
  | some a =>
    simp only [hf, Option.map_some, Option.some.injEq] at h; subst h
    exact ⟨quiet_isQNaN (List.find?_some hf), a, List.mem_of_find?_eq_some hf, List.find?_some hf⟩

private theorem aarch64_processNaN_isQNaN {f : Format} (dn : Bool) {a : Bits f}
    (ha : a.isNaN = true) : (AArch64ParamFloat.processNaN dn a).isQNaN = true := by
  unfold AArch64ParamFloat.processNaN; split; exact defaultNaN_isQNaN f false; exact quiet_isQNaN ha

private theorem aarch64_selectNaN_some {f : Format} {dn : Bool} {ops : List (Bits f)} {n : Bits f}
    (h : AArch64ParamFloat.selectNaN dn ops = some n) :
    n.isQNaN = true ∧ ∃ a ∈ ops, a.isNaN = true := by
  unfold AArch64ParamFloat.selectNaN at h
  cases hf1 : ops.find? Bits.isSNaN with
  | some a =>
    simp only [hf1, Option.some.injEq] at h; subst h
    have hn : a.isNaN = true := by have hs := List.find?_some hf1; simp only [Bits.isSNaN, Bool.and_eq_true] at hs; exact hs.1
    exact ⟨aarch64_processNaN_isQNaN dn hn, a, List.mem_of_find?_eq_some hf1, hn⟩
  | none =>
    simp only [hf1] at h
    cases hf2 : ops.find? Bits.isNaN with
    | none => simp [hf2] at h
    | some a =>
      simp only [hf2, Option.map_some, Option.some.injEq] at h; subst h
      exact ⟨aarch64_processNaN_isQNaN dn (List.find?_some hf2), a, List.mem_of_find?_eq_some hf2, List.find?_some hf2⟩

private theorem aarch64_convertNaN_isQNaN (dn : Bool) (src dst : Format) (a : Bits src) :
    (AArch64ParamFloat.convertNaN dn src dst a).isQNaN = true := by
  unfold AArch64ParamFloat.convertNaN; split; exact defaultNaN_isQNaN dst false; exact convertNaN_isQNaN src dst a

private theorem float_toIntBy_imp_toIntCore {f : Format} {rnd : IntRnd} {rm : Mode}
    (hrm : ∀ q t, IntRoundMode rm q t → rnd q t)
    (signed : Bool) (w : Nat) (onInvalid : Bits f → BitVec w) (a : Bits f) (Q : BitVec w → Prop)
    (h : NondetFloat.toIntBy rnd signed w a Q) :
    toIntCore rm signed w onInvalid a Q := by
  unfold toIntCore; unfold NondetFloat.toIntBy Bits.toRat? at h
  cases hv : a.val with
  | nan | inf _ => simp only [hv] at h; exact h (onInvalid a)
  | fin s q =>
    simp only [hv] at h; intro t ht; have h' := h t (hrm q t ht)
    split <;> (rename_i hr; simp only [hr, ↓reduceIte] at h'; first | exact h' | exact h' (onInvalid a))

private theorem maybeFlush_toIntBy_imp_toIntCore {f : Format} {rnd : IntRnd} {rm : Mode}
    (hrm : ∀ q t, IntRoundMode rm q t → rnd q t) (d : Bool)
    (signed : Bool) (w : Nat) (onInvalid : Bits f → BitVec w) (a : Bits f) (Q : BitVec w → Prop)
    (h : NondetMaybeFlushFloat.toIntBy rnd signed w a Q) :
    toIntCore rm signed w onInvalid (a.flush d) Q :=
  float_toIntBy_imp_toIntCore hrm signed w onInvalid (a.flush d) Q (h d)

private theorem flush_toIntBy_imp_toIntCore {f : Format} {rnd : IntRnd} {rm : Mode}
    (hrm : ∀ q t, IntRoundMode rm q t → rnd q t)
    (signed : Bool) (w : Nat) (onInvalid : Bits f → BitVec w) (a : Bits f) (Q : BitVec w → Prop)
    (h : NondetFlushFloat.toIntBy rnd signed w a Q) :
    toIntCore rm signed w onInvalid (a.flush true) Q := by
  apply float_toIntBy_imp_toIntCore hrm signed w onInvalid (a.flush true) Q
  unfold NondetFloat.toIntBy Bits.toRat?
  unfold NondetFlushFloat.toIntBy NondetFlushFloat.flushVal at h
  rw [bits_val_flush_true]
  cases hv : a.normVal?.getD (Val.fin a.sign 0) <;> simpa [hv] using h

private theorem convert_ite_of {src dst : Format} {a : Bits src} {convNaN : Bits dst}
    {rl : (Bits dst → Prop) → Prop} {Q : Bits dst → Prop} (hconv : convNaN.isQNaN = true)
    (hnan : a.val = .nan → ∀ n : Bits dst, n.isQNaN = true → Q n) (hreal : rl Q) :
    if a.isNaN then Q convNaN else rl Q := by
  split
  · rename_i hn; exact hnan ((bits_isNaN_iff_val_eq_nan _).mp hn) _ hconv
  · exact hreal

private theorem flush_convertWith_core {src dst : Format} (rm : Mode) (tb flushIn flushOut : Bool)
    (defNaN convNaN : Bits dst) (hconv : convNaN.isQNaN = true)
    (a : Bits src) (Q : Bits dst → Prop)
    (h : NondetFlushFloat.convertWith flushIn flushOut a Q) :
    (if (a.flush flushIn).isNaN then Q convNaN
     else realizeMode dst rm flushOut tb defNaN (a.flush flushIn).val Q) := by
  unfold NondetFlushFloat.convertWith at h
  have hv_eq : (if flushIn then NondetFlushFloat.flushVal a else a.val) = (a.flush flushIn).val := by
    cases flushIn <;> simp [bits_flush_false, bits_val_flush_true, NondetFlushFloat.flushVal]
  rw [hv_eq] at h
  split
  · rename_i hnan; rw [(bits_isNaN_iff_val_eq_nan _).mp hnan] at h; exact h _ hconv
  · cases hv : (a.flush flushIn).val with
    | nan => rename_i hnn; exact absurd ((bits_isNaN_iff_val_eq_nan _).mpr hv) hnn
    | inf s => simpa [hv, Val.exact, realizeMode] using h
    | fin s q =>
      simp only [hv] at h; simp only [Val.exact, realizeMode]
      cases flushOut with
      | true => exact fun r hr => h r (roundsWithFlush_true_imp_flush hr)
      | false =>
        exact fun r hr => h r (roundsMode_imp_nondetFloat
          ((roundsWithFlush_false_iff dst rm tb q (some s) r).mp hr))

private theorem val_nan_of_isNaN {f : Format} {a : Bits f} (h : a.isNaN = true) : a.val = .nan :=
  (bits_isNaN_iff_val_eq_nan a).mp h

private theorem ideal_add_nan_of_mem {f : Format} {a b : Bits f}
    (h : ∃ x ∈ [a, b], x.isNaN = true) : a.val.add b.val = .nan := by
  rcases h with ⟨_, hx, hn⟩; simp at hx; rcases hx with rfl | rfl <;> (rw [val_nan_of_isNaN hn]; try cases a.val) <;> rfl

private theorem ideal_sub_nan_of_mem {f : Format} {a b : Bits f}
    (h : ∃ x ∈ [a, b], x.isNaN = true) : a.val.add b.neg.val = .nan := by
  rcases h with ⟨_, hx, hn⟩; simp at hx; rcases hx with rfl | rfl
  · rw [val_nan_of_isNaN hn]; rfl
  · rw [← bits_neg_isNaN] at hn; rw [val_nan_of_isNaN hn]; cases a.val <;> rfl

private theorem ideal_mul_nan_of_mem {f : Format} {a b : Bits f}
    (h : ∃ x ∈ [a, b], x.isNaN = true) : Val.exact (a.val.mul b.val) = .nan := by
  rcases h with ⟨_, hx, hn⟩; simp at hx; rcases hx with rfl | rfl <;> (rw [val_nan_of_isNaN hn]; try cases a.val) <;> rfl

private theorem ideal_div_nan_of_mem {f : Format} {a b : Bits f}
    (h : ∃ x ∈ [a, b], x.isNaN = true) : Val.exact (a.val.div b.val) = .nan := by
  rcases h with ⟨_, hx, hn⟩; simp at hx; rcases hx with rfl | rfl <;> (rw [val_nan_of_isNaN hn]; try cases a.val) <;> rfl

private theorem ideal_sqrt_nan_of_mem {f : Format} {a : Bits f}
    (h : ∃ x ∈ [a], x.isNaN = true) : a.val.sqrt = .nan := by
  rcases h with ⟨_, hx, hn⟩; simp at hx; subst hx; rw [val_nan_of_isNaN hn]; rfl

private theorem ideal_fma_nan_of_mem {f : Format} {x y z : Bits f}
    (h : ∃ u ∈ [x, y, z], u.isNaN = true) : (x.val.mul y.val).add z.val = .nan := by
  rcases h with ⟨_, hu, hn⟩; simp at hu
  rcases hu with rfl | rfl | rfl <;> rw [val_nan_of_isNaN hn] <;> first | rfl | (cases x.val <;> rfl) | (cases x.val.mul y.val <;> rfl)

private theorem flushVal_eq_val_flush_true {f : Format} (a : Bits f) :
    NondetFlushFloat.flushVal a = (a.flush true).val :=
  (bits_val_flush_true a).symm

private theorem flushVal_flush_true {f : Format} (a : Bits f) :
    NondetFlushFloat.flushVal (a.flush true) = (a.flush true).val := by
  rw [flushVal_eq_val_flush_true, bits_flush_of_not_subnormal (bits_isSubnormal_flush_true a)]

/-! ### 3.1 x86-64 Refinements (`NondetMaybeFlushFloat` / `NondetNormalFloat` / `NondetFloat` / `NondetFlushFloat` → `X64*`) -/

private theorem x64_withNaN_realize {f : Format} {P rl : Ideal → (Bits f → Prop) → Prop}
    {ops : List (Bits f)} {id : Ideal} {Q : Bits f → Prop}
    (hnan : (∃ a ∈ ops, a.isNaN = true) → id = .nan)
    (hP : P .nan Q → ∀ n : Bits f, n.isQNaN = true → Q n)
    (hrl : P id Q → rl id Q) (h : P id Q) : X64ParamFloat.withNaN ops (rl id) Q := by
  unfold X64ParamFloat.withNaN
  cases hp : X64ParamFloat.propagateNaN ops with
  | some n => obtain ⟨hq, hex⟩ := x64_propagateNaN_some hp; exact hP (hnan hex ▸ h) n hq
  | none => exact hrl h

section X64Arrows

/-- Local macro generating the 15-operation refinement suite into `X64ParamFloat` or `X64DefaultFloat`. -/
local macro "x64_arrow_suite" pfx:ident srcNs:ident dstNs:ident
    "(" cfgB:bracketedBinder* ")" "[" cfgA:term:max* "]"
    hAdd:term:max hSub:term:max hMul:term:max hDiv:term:max hSqrt:term:max hFma:term:max
    hConv:term:max hOfRat:term:max hMin:term:max hMax:term:max hCmp:term:max
    hToInt:term:max hToIntT:term:max : command => do
  let mk (k : String) := Lean.mkIdent <| .mkSimple s!"{pfx.getId.eraseMacroScopes}_{k}"
  let s (k : String) := Lean.mkIdent (srcNs.getId.eraseMacroScopes ++ .mkSimple k)
  let d (k : String) := Lean.mkIdent (dstNs.getId.eraseMacroScopes ++ .mkSimple k)
  `(
    theorem $(mk "add") {f : Format} $cfgB* (a b : Bits f) (Q : Bits f → Prop) (h : $(s "add") a b Q) : $(d "add") $cfgA* a b Q := $hAdd h
    theorem $(mk "sub") {f : Format} $cfgB* (a b : Bits f) (Q : Bits f → Prop) (h : $(s "sub") a b Q) : $(d "sub") $cfgA* a b Q := $hSub h
    theorem $(mk "mul") {f : Format} $cfgB* (a b : Bits f) (Q : Bits f → Prop) (h : $(s "mul") a b Q) : $(d "mul") $cfgA* a b Q := $hMul h
    theorem $(mk "div") {f : Format} $cfgB* (a b : Bits f) (Q : Bits f → Prop) (h : $(s "div") a b Q) : $(d "div") $cfgA* a b Q := $hDiv h
    theorem $(mk "sqrt") {f : Format} $cfgB* (a : Bits f) (Q : Bits f → Prop) (h : $(s "sqrt") a Q) : $(d "sqrt") $cfgA* a Q := $hSqrt h
    theorem $(mk "fma") {f : Format} $cfgB* (x y z : Bits f) (Q : Bits f → Prop) (h : $(s "fma") x y z Q) : $(d "fma") $cfgA* x y z Q := $hFma h
    theorem $(mk "convert") {src dst : Format} $cfgB* (a : Bits src) (Q : Bits dst → Prop) (h : $(s "convert") a Q) : $(d "convert") $cfgA* a Q := $hConv h
    theorem $(mk "ofRat") {f : Format} $cfgB* (q : Rat) (Q : Bits f → Prop) (h : $(s "ofRat") q Q) : $(d "ofRat") $cfgA* q Q := $hOfRat h
    theorem $(mk "ofInt") {f : Format} $cfgB* (n : Int) (Q : Bits f → Prop) (h : $(s "ofInt") n Q) : $(d "ofInt") $cfgA* n Q := $hOfRat h
    theorem $(mk "min") {f : Format} $cfgB* (a b : Bits f) (Q : Bits f → Prop) (h : $(s "minMaxSSE") false a b Q) : $(d "min") $cfgA* a b Q := $hMin h
    theorem $(mk "max") {f : Format} $cfgB* (a b : Bits f) (Q : Bits f → Prop) (h : $(s "minMaxSSE") true a b Q) : $(d "max") $cfgA* a b Q := $hMax h
    theorem $(mk "compare") {f : Format} $cfgB* (a b : Bits f) (Q : Option Ordering → Prop) (h : $(s "compare") a b Q) : $(d "compare") $cfgA* a b Q := $hCmp h
    theorem $(mk "cmpPred") {f : Format} $cfgB* (p : CmpPred) (a b : Bits f) (Q : Bool → Prop) (h : $(s "cmpPred") p a b Q) : $(d "cmpPred") $cfgA* p a b Q := by unfold $(s "cmpPred") at h; unfold $(d "cmpPred"); exact $hCmp h
    theorem $(mk "toInt") {f : Format} $cfgB* (w : Nat) (a : Bits f) (Q : BitVec w → Prop) (h : $(s "toInt") true w a Q) : $(d "toInt") $cfgA* w a Q := $hToInt h
    theorem $(mk "toIntTrunc") {f : Format} $cfgB* (w : Nat) (a : Bits f) (Q : BitVec w → Prop) (h : $(s "toIntTrunc") true w a Q) : $(d "toIntTrunc") $cfgA* w a Q := $hToIntT h
  )

local macro "x64_direct_suite" pfx:ident srcNs:ident
    "(" cfgB:bracketedBinder* ")" "[" cfgA:term:max* "]"
    hReal:term:max "{" hPre:tacticSeq "}" "{" hSubPre:tacticSeq "}"
    hConv:term:max hMin:term:max hMax:term:max hCmp:term:max
    hToInt:term:max hToIntT:term:max : command => do
  let s (k : String) := Lean.mkIdent (srcNs.getId.eraseMacroScopes ++ .mkSimple k)
  let h := Lean.mkIdent `h
  `(x64_arrow_suite $pfx $srcNs X64ParamFloat ($cfgB*) [$cfgA*]
    (fun $h => by unfold X64ParamFloat.add; unfold $(s "add") at $h:ident; first | $hPre:tacticSeq; exact x64_withNaN_realize ideal_add_nan_of_mem id $hReal $h)
    (fun $h => by unfold X64ParamFloat.sub; unfold $(s "sub") $(s "add") at $h:ident; first | $hSubPre:tacticSeq; exact x64_withNaN_realize ideal_sub_nan_of_mem id $hReal $h)
    (fun $h => by unfold X64ParamFloat.mul; unfold $(s "mul") at $h:ident; first | $hPre:tacticSeq; exact x64_withNaN_realize ideal_mul_nan_of_mem id $hReal $h)
    (fun $h => by unfold X64ParamFloat.div; unfold $(s "div") at $h:ident; first | $hPre:tacticSeq; exact x64_withNaN_realize ideal_div_nan_of_mem id $hReal $h)
    (fun $h => by unfold X64ParamFloat.sqrt; unfold $(s "sqrt") at $h:ident; first | $hPre:tacticSeq; exact x64_withNaN_realize ideal_sqrt_nan_of_mem id $hReal $h)
    (fun $h => by unfold X64ParamFloat.fma; unfold $(s "fma") at $h:ident; first | $hPre:tacticSeq; exact x64_withNaN_realize ideal_fma_nan_of_mem id $hReal $h)
    $hConv $hReal $hMin $hMax $hCmp $hToInt $hToIntT)

/-- `NondetMaybeFlushFloat` refines `X64ParamFloat cfg` for EVERY MXCSR config `cfg`. -/
theorem maybeFlush_imp_x64_realize {f : Format} (cfg : X64ParamFloat.Cfg) (id : Ideal)
    (Q : Bits f → Prop) :
    NondetMaybeFlushFloat.realize f id Q → X64ParamFloat.realize f cfg id Q :=
  maybeFlush_realize_imp_realizeMode (defaultNaN_isQNaN f true) id Q

theorem maybeFlush_imp_x64_convertWith {src dst : Format} (cfg : X64ParamFloat.Cfg)
    (flushIn flushOut : Bool) (a : Bits src) (Q : Bits dst → Prop)
    (h : NondetMaybeFlushFloat.convert a Q) :
    X64ParamFloat.convertWith cfg flushIn flushOut a Q :=
  convert_ite_of (convertNaN_isQNaN src dst (a.flush flushIn))
    (fun hv => by have h' := h flushIn; dsimp only at h'; rwa [hv] at h')
    (maybeFlush_realize_imp_realizeMode (defaultNaN_isQNaN dst true) _ Q (h flushIn))

x64_direct_suite maybeFlush_imp_x64 NondetMaybeFlushFloat ((cfg : X64ParamFloat.Cfg)) [cfg]
  (maybeFlush_imp_x64_realize cfg _ _)
  { have h := h cfg.daz } { have h := h cfg.daz; rw [← bits_flush_neg] at h }
  (maybeFlush_imp_x64_convertWith cfg cfg.daz cfg.ftz _ _)
  (fun h => h cfg.daz) (fun h => h cfg.daz) (fun h => h cfg.daz)
  (maybeFlush_toIntBy_imp_toIntCore (fun _ _ => intRoundMode_imp_dyn) cfg.daz true _ _ _ _)
  (maybeFlush_toIntBy_imp_toIntCore (fun _ _ ht => ht) cfg.daz true _ _ _ _)

-- Transitive `NondetNormalFloat → X64ParamFloat cfg` for EVERY MXCSR config `cfg`.
x64_arrow_suite normal_imp_x64 NondetNormalFloat X64ParamFloat ((cfg : X64ParamFloat.Cfg)) [cfg]
  (fun h => maybeFlush_imp_x64_add cfg _ _ _ (normal_imp_maybeFlush_add _ _ _ h))
  (fun h => maybeFlush_imp_x64_sub cfg _ _ _ (normal_imp_maybeFlush_sub _ _ _ h))
  (fun h => maybeFlush_imp_x64_mul cfg _ _ _ (normal_imp_maybeFlush_mul _ _ _ h))
  (fun h => maybeFlush_imp_x64_div cfg _ _ _ (normal_imp_maybeFlush_div _ _ _ h))
  (fun h => maybeFlush_imp_x64_sqrt cfg _ _ (normal_imp_maybeFlush_sqrt _ _ h))
  (fun h => maybeFlush_imp_x64_fma cfg _ _ _ _ (normal_imp_maybeFlush_fma _ _ _ _ h))
  (fun h => maybeFlush_imp_x64_convert cfg _ _ (normal_imp_maybeFlush_convert _ _ h))
  (fun h => maybeFlush_imp_x64_ofRat cfg _ _ (normal_imp_maybeFlush_ofRat _ _ h))
  (fun h => maybeFlush_imp_x64_min cfg _ _ _ (normal_imp_maybeFlush_minMaxSSE false _ _ _ h))
  (fun h => maybeFlush_imp_x64_max cfg _ _ _ (normal_imp_maybeFlush_minMaxSSE true _ _ _ h))
  (fun h => maybeFlush_imp_x64_compare cfg _ _ _ (normal_imp_maybeFlush_compare _ _ _ h))
  (fun h => maybeFlush_imp_x64_toInt cfg _ _ _ (normal_imp_maybeFlush_toInt true _ _ _ h))
  (fun h => maybeFlush_imp_x64_toIntTrunc cfg _ _ _ (normal_imp_maybeFlush_toIntTrunc true _ _ _ h))

-- `NondetFloat` refines `X64ParamFloat { cfg with daz := false, ftz := false }` (all rounding modes).
x64_direct_suite float_imp_x64_noflush NondetFloat ((cfg : X64ParamFloat.Cfg)) [({ cfg with daz := false, ftz := false })]
  (float_realize_imp_realizeMode_false (defaultNaN_isQNaN _ true) _ _)
  { simp only [bits_flush_false] } { simp only [bits_flush_false] }
  (fun h => by simp only [X64ParamFloat.convert, X64ParamFloat.convertWith, bits_flush_false]; exact convert_ite_of (convertNaN_isQNaN _ _ _) (fun hv => by unfold NondetFloat.convert at h; rwa [hv] at h) (float_realize_imp_realizeMode_false (defaultNaN_isQNaN _ true) _ _ h))
  (fun h => by simpa [X64ParamFloat.min, X64ParamFloat.minMax, NondetFloat.minMaxSSE, NondetFloatCore.minMaxSSECore, NondetFloat.compare, bits_flush_false] using h)
  (fun h => by simpa [X64ParamFloat.max, X64ParamFloat.minMax, NondetFloat.minMaxSSE, NondetFloatCore.minMaxSSECore, NondetFloat.compare, bits_flush_false] using h)
  (fun h => by simpa [X64ParamFloat.compare, NondetFloat.compare, bits_flush_false] using h)
  (fun h => by simp only [X64ParamFloat.toInt, bits_flush_false]; exact float_toIntBy_imp_toIntCore (fun _ _ => intRoundMode_imp_dyn) true _ _ _ _ h)
  (fun h => by simp only [X64ParamFloat.toIntTrunc, bits_flush_false]; exact float_toIntBy_imp_toIntCore (fun _ _ ht => ht) true _ _ _ _ h)

-- `NondetFloat` refines `X64DefaultFloat` across all operations.
x64_arrow_suite float_imp_x64Default NondetFloat X64DefaultFloat () []
  (fun h => (x64Default_iff_param_default_add _ _ _).mpr (float_imp_x64_noflush_add .default _ _ _ h))
  (fun h => (x64Default_iff_param_default_sub _ _ _).mpr (float_imp_x64_noflush_sub .default _ _ _ h))
  (fun h => (x64Default_iff_param_default_mul _ _ _).mpr (float_imp_x64_noflush_mul .default _ _ _ h))
  (fun h => (x64Default_iff_param_default_div _ _ _).mpr (float_imp_x64_noflush_div .default _ _ _ h))
  (fun h => (x64Default_iff_param_default_sqrt _ _).mpr (float_imp_x64_noflush_sqrt .default _ _ h))
  (fun h => (x64Default_iff_param_default_fma _ _ _ _).mpr (float_imp_x64_noflush_fma .default _ _ _ _ h))
  (fun h => (x64Default_iff_param_default_convert _ _).mpr (float_imp_x64_noflush_convert .default _ _ h))
  (fun h => (x64Default_iff_param_default_ofRat _ _).mpr (float_imp_x64_noflush_ofRat .default _ _ h))
  (fun h => (x64Default_iff_param_default_min _ _ _).mpr (float_imp_x64_noflush_min .default _ _ _ h))
  (fun h => (x64Default_iff_param_default_max _ _ _).mpr (float_imp_x64_noflush_max .default _ _ _ h))
  (fun h => (x64Default_iff_param_default_compare _ _ _).mpr (float_imp_x64_noflush_compare .default _ _ _ h))
  (fun h => (x64Default_iff_param_default_toInt _ _ _).mpr (float_imp_x64_noflush_toInt .default _ _ _ h))
  (fun h => (x64Default_iff_param_default_toIntTrunc _ _ _).mpr (float_imp_x64_noflush_toIntTrunc .default _ _ _ h))

/-- `NondetFlushFloat` refines `X64ParamFloat { cfg with daz := true, ftz := true }` (all ops,
plus arbitrary `convertWith flushIn flushOut`). -/
theorem flush_imp_x64_convertWith {src dst : Format} (cfg : X64ParamFloat.Cfg)
    (flushIn flushOut : Bool) (a : Bits src) (Q : Bits dst → Prop)
    (h : NondetFlushFloat.convertWith flushIn flushOut a Q) :
    X64ParamFloat.convertWith cfg flushIn flushOut a Q :=
  flush_convertWith_core cfg.rm false flushIn flushOut _ _
    (convertNaN_isQNaN src dst (a.flush flushIn)) a Q h

x64_direct_suite flush_imp_x64_flush NondetFlushFloat ((cfg : X64ParamFloat.Cfg)) [({ cfg with daz := true, ftz := true })]
  (flush_realize_imp_realizeMode_true (defaultNaN_isQNaN _ true) _ _)
  { simp only [flushVal_eq_val_flush_true] at h }
  { rw [flushVal_eq_val_flush_true, flushVal_eq_val_flush_true, ← bits_flush_neg] at h }
  (flush_imp_x64_convertWith { cfg with daz := true, ftz := true } true true _ _)
  (fun h => by simpa [X64ParamFloat.min, X64ParamFloat.minMax, NondetFlushFloat.minMaxSSE, NondetFlushFloat.daz2, NondetFloatCore.minMaxSSECore, NondetFlushFloat.compare, flushVal_flush_true] using h)
  (fun h => by simpa [X64ParamFloat.max, X64ParamFloat.minMax, NondetFlushFloat.minMaxSSE, NondetFlushFloat.daz2, NondetFloatCore.minMaxSSECore, NondetFlushFloat.compare, flushVal_flush_true] using h)
  (fun h => by simpa [X64ParamFloat.compare, NondetFlushFloat.compare, flushVal_eq_val_flush_true] using h)
  (flush_toIntBy_imp_toIntCore (fun _ _ => intRoundMode_imp_dyn) true _ _ _ _)
  (flush_toIntBy_imp_toIntCore (fun _ _ ht => ht) true _ _ _ _)

end X64Arrows

/-! ### 3.2 AArch64 Refinements (`NondetMaybeFlushFloat` / `NondetNormalFloat` / `NondetFloat` / `NondetFlushFloat` → `AArch64*`) -/

private theorem aarch64_withNaN_realize {f : Format} {P rl : Ideal → (Bits f → Prop) → Prop}
    (cfg : AArch64ParamFloat.Cfg) {ops : List (Bits f)} {id : Ideal} {Q : Bits f → Prop}
    (hnan : (∃ a ∈ ops, a.isNaN = true) → id = .nan)
    (hP : P .nan Q → ∀ n : Bits f, n.isQNaN = true → Q n)
    (hrl : P id Q → rl id Q) (h : P id Q) : AArch64ParamFloat.withNaN cfg ops (rl id) Q := by
  unfold AArch64ParamFloat.withNaN
  cases hs : AArch64ParamFloat.selectNaN cfg.dn ops with
  | some n => obtain ⟨hq, hex⟩ := aarch64_selectNaN_some hs; exact hP (hnan hex ▸ h) n hq
  | none => exact hrl h

private theorem aarch64_flushes_noflush (cfg : AArch64ParamFloat.Cfg) (f : Format) :
    AArch64ParamFloat.flushes { cfg with fz := false, fz16 := false } f = false := by
  simp [AArch64ParamFloat.flushes]

theorem aarch64_flushes_eq_true (cfg : AArch64ParamFloat.Cfg) (f : Format)
    (hfz : cfg.fz = true) (h16 : f ≠ binary16 ∨ cfg.fz16 = true) :
    AArch64ParamFloat.flushes cfg f = true := by
  unfold AArch64ParamFloat.flushes; split
  · rename_i hc; rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hc
    rcases h16 with hne | hfz16
    · exfalso; apply hne; cases f; obtain ⟨rfl, rfl⟩ := hc; rfl
    · exact hfz16
  · exact hfz

private theorem ideal_fma_nan_of_mem_zxy {f : Format} {x y z : Bits f}
    (h : ∃ u ∈ [z, x, y], u.isNaN = true) : (x.val.mul y.val).add z.val = .nan := by
  rcases h with ⟨u, hu, hnan⟩; simp at hu
  exact ideal_fma_nan_of_mem ⟨u, by rcases hu with rfl | rfl | rfl <;> simp, hnan⟩

private theorem aarch64_fmadd_realize {f : Format} {P : Ideal → (Bits f → Prop) → Prop}
    (cfg : AArch64ParamFloat.Cfg) (cond : Bool) {x y z : Bits f} {Q : Bits f → Prop}
    (hP : P .nan Q → ∀ n : Bits f, n.isQNaN = true → Q n)
    (hrl : P ((x.val.mul y.val).add z.val) Q →
      AArch64ParamFloat.realize f cfg ((x.val.mul y.val).add z.val) Q)
    (h : P ((x.val.mul y.val).add z.val) Q) :
    match AArch64ParamFloat.selectNaN cfg.dn [z, x, y] with
    | some n => if cond then Q (AArch64ParamFloat.defaultNaN f) else Q n
    | none => AArch64ParamFloat.realize f cfg ((x.val.mul y.val).add z.val) Q := by
  cases hs : AArch64ParamFloat.selectNaN cfg.dn [z, x, y] with
  | some n =>
    obtain ⟨hq, hex⟩ := aarch64_selectNaN_some hs
    have hn := hP (ideal_fma_nan_of_mem_zxy hex ▸ h)
    cases cond
    · exact hn n hq
    · exact hn _ (defaultNaN_isQNaN f false)
  | none => exact hrl h

private theorem bits_eq_inf_of_val_inf {f : Format} {a : Bits f} {s : Bool}
    (h : a.val = .inf s) : a = Bits.inf f s := by
  unfold Bits.val at h; split at h
  · rename_i he; split at h
    · rename_i hm; injection h with hs
      exact bits_ext_fields (by rw [hs, (bits_inf_fields f s).1])
        (by rw [eq_of_beq he, (bits_inf_fields f s).2.1])
        (by rw [eq_of_beq hm, (bits_inf_fields f s).2.2])
    · cases h
  · cases h

private theorem val_cmp_zero_sign {f : Format} {a b : Bits f} {sa : Bool}
    (ha : a.val = .fin sa 0) :
    (a.val.cmp b.val = some .lt → b.sign = false) ∧
    (a.val.cmp b.val = some .gt → b.sign = true) := by
  rw [ha]; cases hb : b.val with
  | nan => simp [Val.cmp]
  | inf sb =>
    rw [bits_eq_inf_of_val_inf hb, (bits_inf_fields f sb).1]; cases sb <;> simp [Val.cmp]
  | fin sb qb =>
    have htr : b.toRat? = some qb := by simp [Bits.toRat?, hb]
    simp only [Val.cmp, Option.some.injEq]
    exact ⟨fun hc => bits_sign_of_toRat?_pos htr (by split at hc; assumption; split at hc <;> cases hc),
      fun hc => bits_sign_of_toRat?_neg htr (by split at hc; cases hc; split at hc; assumption; cases hc)⟩

private theorem val_cmp_symm (v1 v2 : Val) :
    (v1.cmp v2 = some .lt ↔ v2.cmp v1 = some .gt) ∧
    (v1.cmp v2 = some .eq ↔ v2.cmp v1 = some .eq) := by
  cases v1 with
  | nan => cases v2 <;> simp [Val.cmp]
  | inf s => cases v2 with | nan => simp [Val.cmp] | inf t => cases s <;> cases t <;> simp [Val.cmp] | fin _ _ => cases s <;> simp [Val.cmp]
  | fin _ _ => cases v2 with | nan => simp [Val.cmp] | inf t => cases t <;> simp [Val.cmp] | fin _ _ => simp only [Val.cmp]; exact ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩

private theorem val_cmp_eq_zero {v : Val} {s : Bool} (hc : (Val.fin s 0).cmp v = some .eq) :
    ∃ t, v = .fin t 0 := by
  cases v with
  | nan => cases hc
  | inf t => cases t <;> cases hc
  | fin t q =>
    simp only [Val.cmp, Option.some.injEq] at hc
    exact ⟨t, by congr; split at hc; cases hc; split at hc; cases hc; grind⟩

private theorem val_cmp_none_imp_nan {f : Format} {a b : Bits f}
    (ha : a.isNaN = false) (hb : b.isNaN = false) (hc : a.val.cmp b.val = none) : False := by
  have hav : a.val ≠ .nan := fun hv => by rw [(bits_isNaN_iff_val_eq_nan a).mpr hv] at ha; cases ha
  have hbv : b.val ≠ .nan := fun hv => by rw [(bits_isNaN_iff_val_eq_nan b).mpr hv] at hb; cases hb
  cases hva : a.val <;> cases hvb : b.val <;> simp [hva, hvb, Val.cmp] at hc hav hbv

private theorem minMax_zero_eq {f : Format} (max : Bool) {a b : Bits f} {sa sb : Bool}
    (ha : a.val = .fin sa 0) (hb : b.val = .fin sb 0) {Q : Bits f → Prop} (h : Q a ∧ Q b) :
    Q (Bits.zero f (if max then a.sign && b.sign else a.sign || b.sign)) := by
  rw [bits_val_sign_eq ha, bits_val_sign_eq hb]
  cases max <;> cases sa <;> cases sb <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or] <;>
    first | (rw [← bits_zero_of_val_fin_zero ha]; exact h.1)
          | (rw [← bits_zero_of_val_fin_zero hb]; exact h.2)

private theorem minMax_strict_case {f : Format} {r : Bits f} {s : Bool} {Q : Bits f → Prop}
    (hrn : r.isNaN = false) (hz : ∀ sr, r.val = .fin sr 0 → s = sr) (hq : Q r) :
    match r.val with
    | .inf _ => Q r
    | .fin _ q => if q == 0 then Q (Bits.zero f s) else Q r
    | .nan => Q (AArch64ParamFloat.defaultNaN f) := by
  cases hvr : r.val with
  | nan => rw [(bits_isNaN_iff_val_eq_nan r).mpr hvr] at hrn; cases hrn
  | inf _ => exact hq
  | fin sr qr =>
    by_cases hq0 : qr = 0
    · subst hq0; simp only [beq_self_eq_true, ↓reduceIte, hz sr hvr, ← bits_zero_of_val_fin_zero hvr]; exact hq
    · simp [hq0, hq]

private abbrev aarch64MinMaxBody {f : Format} (dn max : Bool) (a b : Bits f)
    (Q : Bits f → Prop) : Prop :=
  match AArch64ParamFloat.selectNaN dn [a, b] with
  | some n => Q n
  | none =>
    let c := a.val.cmp b.val
    let r := if c == some (if max then .gt else .lt) then a else b
    match r.val with
    | .inf _ => Q r
    | .fin _ q =>
        if q == 0 then Q (Bits.zero f (if max then a.sign && b.sign else a.sign || b.sign))
        else Q r
    | .nan => Q (AArch64ParamFloat.defaultNaN f)

private theorem minMaxCore_imp_aarch64_body {f : Format} (dn max : Bool) (a b : Bits f)
    (Q : Bits f → Prop)
    (h : NondetFloatCore.minMaxCore (fun x y P => P (x.val.cmp y.val)) max id a b Q) :
    aarch64MinMaxBody dn max a b Q := by
  unfold aarch64MinMaxBody; unfold NondetFloatCore.minMaxCore at h
  cases hs : AArch64ParamFloat.selectNaN dn [a, b] with
  | some n =>
    obtain ⟨hq, x, hx, hnan⟩ := aarch64_selectNaN_some hs; simp at hx
    have hor : (a.isNaN || b.isNaN) = true := by rcases hx with rfl | rfl <;> simp [hnan]
    simp only [hor, ↓reduceIte] at h; exact h n hq
  | none =>
    have hnn : ∀ x ∈ [a, b], x.isNaN = false := fun x hx => by
      cases hn : x.isNaN; rfl
      exfalso; unfold AArch64ParamFloat.selectNaN at hs
      cases h1 : [a, b].find? Bits.isSNaN
      · simp [h1] at hs; simp at hx; rcases hx with rfl | rfl <;> simp [hs] at hn
      · simp [h1] at hs
    have ha_nn := hnn a (by simp); have hb_nn := hnn b (by simp)
    simp only [ha_nn, hb_nn, Bool.or_self, Bool.false_eq_true, ↓reduceIte, id] at h
    dsimp only; cases hc : a.val.cmp b.val with
    | none => exact (val_cmp_none_imp_nan ha_nn hb_nn hc).elim
    | some o =>
      simp only [hc] at h
      cases o with
      | lt =>
        cases max with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at h ⊢
          exact minMax_strict_case ha_nn (fun sa hva => by
            rw [bits_val_sign_eq hva, (val_cmp_zero_sign hva).1 hc, Bool.or_false]) h
        | true =>
          simp only [↓reduceIte, show (some Ordering.lt == some Ordering.gt) = false from rfl, Bool.false_eq_true] at h ⊢
          exact minMax_strict_case hb_nn (fun sb hvb => by
            rw [bits_val_sign_eq hvb, (val_cmp_zero_sign hvb).2 ((val_cmp_symm _ _).1.mp hc), Bool.true_and]) h
      | gt =>
        cases max with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, show (some Ordering.gt == some Ordering.lt) = false from rfl] at h ⊢
          exact minMax_strict_case hb_nn (fun sb hvb => by
            rw [bits_val_sign_eq hvb, (val_cmp_zero_sign hvb).1 ((val_cmp_symm _ _).1.mpr hc), Bool.false_or]) h
        | true =>
          simp only [↓reduceIte, beq_self_eq_true] at h ⊢
          exact minMax_strict_case ha_nn (fun sa hva => by
            rw [bits_val_sign_eq hva, (val_cmp_zero_sign hva).2 hc, Bool.and_true]) h
      | eq =>
        simp only [show (some Ordering.eq == some (if max then Ordering.gt else Ordering.lt)) = false by cases max <;> rfl,
          Bool.false_eq_true, ↓reduceIte]
        cases hvb : b.val with
        | nan => rw [(bits_isNaN_iff_val_eq_nan b).mpr hvb] at hb_nn; cases hb_nn
        | inf _ => exact h.2
        | fin sb qb =>
          by_cases hq0 : qb = 0
          · subst hq0
            obtain ⟨sa, hva⟩ := val_cmp_eq_zero (v := a.val) (by rw [← hvb]; exact (val_cmp_symm _ _).2.mp hc)
            simpa using minMax_zero_eq max hva hvb h
          · simp [hq0, h.2]

private theorem minMaxCore_inf_other {f : Format} (max : Bool) {x : Bits f} {Q : Bits f → Prop}
    (hx : x.isNaN = false) (h : Q x) :
    NondetFloatCore.minMaxCore (fun u v P => P (u.val.cmp v.val)) max id (Bits.inf f max) x Q ∧
    NondetFloatCore.minMaxCore (fun u v P => P (u.val.cmp v.val)) max id x (Bits.inf f max) Q := by
  have hinf_nn : (Bits.inf f max).isNaN = false := by
    simp [Bits.isNaN, (bits_inf_fields f max).2.2]
  unfold NondetFloatCore.minMaxCore
  simp only [hinf_nn, hx, Bool.or_self, Bool.false_eq_true, ↓reduceIte, id, bits_val_inf]
  cases hv : x.val with
  | nan => rw [(bits_isNaN_iff_val_eq_nan x).mpr hv] at hx; cases hx
  | inf s =>
    cases max <;> cases s <;> simp only [Val.cmp, Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨by first | exact h | (rw [← bits_eq_inf_of_val_inf hv]; exact ⟨h, h⟩),
             by first | exact h | (rw [← bits_eq_inf_of_val_inf hv]; exact ⟨h, h⟩)⟩
  | fin _ _ => cases max <;> simp [Val.cmp, h]

private theorem isSNaN_of_isNaN_not_qnan {f : Format} {a : Bits f}
    (hn : a.isNaN = true) (hq : a.isQNaN = false) : a.isSNaN = true := by
  simp only [Bits.isQNaN, hn, Bool.true_and] at hq; simp [Bits.isSNaN, hn, hq]

private theorem minMaxNumCore_imp_aarch64_body {f : Format} (dn max : Bool) (a b : Bits f)
    (Q : Bits f → Prop)
    (h : NondetFloatCore.minMaxNumCore (fun x y P => P (x.val.cmp y.val)) max id a b Q) :
    aarch64MinMaxBody dn max
      (if a.isQNaN && !b.isQNaN then Bits.inf f max else a)
      (if !a.isQNaN && b.isQNaN then Bits.inf f max else b) Q := by
  unfold NondetFloatCore.minMaxNumCore at h
  have hinf_snan : (Bits.inf f max).isSNaN = false := by
    simp [Bits.isSNaN, Bits.isNaN, (bits_inf_fields f max).2.2]
  cases ha : a.isNaN <;> cases hb : b.isNaN <;>
    simp only [ha, hb, Bool.and_self, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  · have haq : a.isQNaN = false := by simp [Bits.isQNaN, ha]
    have hbq : b.isQNaN = false := by simp [Bits.isQNaN, hb]
    simp only [haq, hbq, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact minMaxCore_imp_aarch64_body dn max a b Q (by simpa [NondetFloatCore.minMaxCore, ha, hb] using h)
  · have haq : a.isQNaN = false := by simp [Bits.isQNaN, ha]
    have has : a.isSNaN = false := by simp [Bits.isSNaN, ha]
    cases hbq : b.isQNaN with
    | false =>
      have hbs := isSNaN_of_isNaN_not_qnan hb hbq
      simp only [aarch64MinMaxBody, haq, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        show AArch64ParamFloat.selectNaN dn [a, b] = some (AArch64ParamFloat.processNaN dn b) by
          simp [AArch64ParamFloat.selectNaN, has, hbs]]
      exact h.2 hbs _ (aarch64_processNaN_isQNaN dn hb)
    | true =>
      simp only [haq, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
      exact minMaxCore_imp_aarch64_body dn max a (Bits.inf f max) Q (minMaxCore_inf_other max ha h.1).2
  · have hbq : b.isQNaN = false := by simp [Bits.isQNaN, hb]
    cases haq : a.isQNaN with
    | false =>
      have has := isSNaN_of_isNaN_not_qnan ha haq
      simp only [aarch64MinMaxBody, hbq, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        show AArch64ParamFloat.selectNaN dn [a, b] = some (AArch64ParamFloat.processNaN dn a) by
          simp [AArch64ParamFloat.selectNaN, has]]
      exact h.2 has _ (aarch64_processNaN_isQNaN dn ha)
    | true =>
      simp only [hbq, Bool.not_false, Bool.and_self, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      exact minMaxCore_imp_aarch64_body dn max (Bits.inf f max) b Q (minMaxCore_inf_other max hb h.1).1
  · have hsel : ∃ n, AArch64ParamFloat.selectNaN dn
        [if a.isQNaN && !b.isQNaN then Bits.inf f max else a,
         if !a.isQNaN && b.isQNaN then Bits.inf f max else b] = some n := by
      cases haq : a.isQNaN <;> cases hbq : b.isQNaN
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, AArch64ParamFloat.selectNaN]
        cases h1 : [a, b].find? Bits.isSNaN <;> simp [h1, ha]
      · simp [AArch64ParamFloat.selectNaN, isSNaN_of_isNaN_not_qnan ha haq]
      · simp [AArch64ParamFloat.selectNaN, hinf_snan, isSNaN_of_isNaN_not_qnan hb hbq]
      · simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, AArch64ParamFloat.selectNaN]
        cases [a, b].find? Bits.isSNaN <;> simp [ha]
    obtain ⟨n, hn⟩ := hsel; unfold aarch64MinMaxBody; rw [hn]; exact h n (aarch64_selectNaN_some hn).1

private theorem aarch64_minMaxNum_flush_comm {f : Format} (cfg : AArch64ParamFloat.Cfg)
    (max : Bool) (a b : Bits f) (Q : Bits f → Prop) :
    AArch64ParamFloat.minMaxNum cfg max a b Q ↔
    let d := AArch64ParamFloat.flushes cfg f
    let af := a.flush d; let bf := b.flush d
    aarch64MinMaxBody cfg.dn max
      (if af.isQNaN && !bf.isQNaN then Bits.inf f max else af)
      (if !af.isQNaN && bf.isQNaN then Bits.inf f max else bf) Q := by
  unfold AArch64ParamFloat.minMaxNum AArch64ParamFloat.minMax AArch64ParamFloat.withNaN; dsimp only
  have hc : ∀ (p : Bool) (x : Bits f), (if p then Bits.inf f max else x).flush (AArch64ParamFloat.flushes cfg f) =
      if p then Bits.inf f max else x.flush (AArch64ParamFloat.flushes cfg f) := fun p x => by
    cases p <;> simp [bits_flush_inf]
  rw [hc, hc, ← bits_flush_isQNaN (AArch64ParamFloat.flushes cfg f) a,
    ← bits_flush_isQNaN (AArch64ParamFloat.flushes cfg f) b]; exact Iff.rfl

section AArch64Arrows

/-- Local macro generating the 17 format-polymorphic refinement theorems into `AArch64*`. -/
local macro "aarch64_arrow_suite" pfx:ident srcNs:ident dstNs:ident
    "(" cfgB:bracketedBinder* ")" "[" cfgA:term:max* "]"
    hAdd:term:max hSub:term:max hMul:term:max hNmul:term:max hDiv:term:max hSqrt:term:max
    hFma:term:max hOfRat:term:max hMin:term:max hMax:term:max hMinNm:term:max hMaxNm:term:max
    hCmp:term:max hToFix:term:max hToFixZ:term:max : command => do
  let mk (k : String) := Lean.mkIdent <| .mkSimple s!"{pfx.getId.eraseMacroScopes}_{k}"
  let s (k : String) := Lean.mkIdent (srcNs.getId.eraseMacroScopes ++ .mkSimple k)
  let d (k : String) := Lean.mkIdent (dstNs.getId.eraseMacroScopes ++ .mkSimple k)
  let f := Lean.mkIdent `f
  `(
    theorem $(mk "fadd") {$f : Format} $cfgB* (a b : Bits $f) (Q : Bits $f → Prop) (h : $(s "add") a b Q) : $(d "fadd") $cfgA* a b Q := $hAdd h
    theorem $(mk "fsub") {$f : Format} $cfgB* (a b : Bits $f) (Q : Bits $f → Prop) (h : $(s "sub") a b Q) : $(d "fsub") $cfgA* a b Q := $hSub h
    theorem $(mk "fmul") {$f : Format} $cfgB* (a b : Bits $f) (Q : Bits $f → Prop) (h : $(s "mul") a b Q) : $(d "fmul") $cfgA* a b Q := $hMul h
    theorem $(mk "fnmul") {$f : Format} $cfgB* (a b : Bits $f) (Q : Bits $f → Prop) (h : $(s "nmul") a b Q) : $(d "fnmul") $cfgA* a b Q := $hNmul h
    theorem $(mk "fdiv") {$f : Format} $cfgB* (a b : Bits $f) (Q : Bits $f → Prop) (h : $(s "div") a b Q) : $(d "fdiv") $cfgA* a b Q := $hDiv h
    theorem $(mk "fsqrt") {$f : Format} $cfgB* (a : Bits $f) (Q : Bits $f → Prop) (h : $(s "sqrt") a Q) : $(d "fsqrt") $cfgA* a Q := $hSqrt h
    theorem $(mk "fmadd") {$f : Format} $cfgB* (x y z : Bits $f) (Q : Bits $f → Prop) (h : $(s "fma") x y z Q) : $(d "fmadd") $cfgA* x y z Q := $hFma h
    theorem $(mk "ofRat") {$f : Format} $cfgB* (q : Rat) (Q : Bits $f → Prop) (h : $(s "ofRat") q Q) : $(d "ofRat") $cfgA* q Q := $hOfRat h
    theorem $(mk "ofInt") {$f : Format} $cfgB* (n : Int) (Q : Bits $f → Prop) (h : $(s "ofInt") n Q) : $(d "ofInt") $cfgA* n Q := $hOfRat h
    theorem $(mk "fmin") {$f : Format} $cfgB* (a b : Bits $f) (Q : Bits $f → Prop) (h : $(s "minMax") false id a b Q) : $(d "fmin") $cfgA* a b Q := $hMin h
    theorem $(mk "fmax") {$f : Format} $cfgB* (a b : Bits $f) (Q : Bits $f → Prop) (h : $(s "minMax") true id a b Q) : $(d "fmax") $cfgA* a b Q := $hMax h
    theorem $(mk "fminnm") {$f : Format} $cfgB* (a b : Bits $f) (Q : Bits $f → Prop) (h : $(s "minMaxNum") false id a b Q) : $(d "fminnm") $cfgA* a b Q := $hMinNm h
    theorem $(mk "fmaxnm") {$f : Format} $cfgB* (a b : Bits $f) (Q : Bits $f → Prop) (h : $(s "minMaxNum") true id a b Q) : $(d "fmaxnm") $cfgA* a b Q := $hMaxNm h
    theorem $(mk "compare") {$f : Format} $cfgB* (a b : Bits $f) (Q : Option Ordering → Prop) (h : $(s "compare") a b Q) : $(d "compare") $cfgA* a b Q := $hCmp h
    theorem $(mk "cmpPred") {$f : Format} $cfgB* (p : CmpPred) (a b : Bits $f) (Q : Bool → Prop) (h : $(s "cmpPred") p a b Q) : $(d "cmpPred") $cfgA* p a b Q := by unfold $(s "cmpPred") at h; unfold $(d "cmpPred"); exact $hCmp h
    theorem $(mk "toFixed") {$f : Format} $cfgB* (irm : Mode) (signed : Bool) (w : Nat) (a : Bits $f) (Q : BitVec w → Prop) (h : $(s "toInt") signed w a Q) : $(d "toFixed") $cfgA* irm signed w a Q := $hToFix irm h
    theorem $(mk "toFixed_rtz") {$f : Format} $cfgB* (signed : Bool) (w : Nat) (a : Bits $f) (Q : BitVec w → Prop) (h : $(s "toIntTrunc") signed w a Q) : $(d "toFixed") $cfgA* .rtz signed w a Q := $hToFixZ h
  )

local macro "aarch64_direct_suite" pfx:ident srcNs:ident
    "(" cfgB:bracketedBinder* ")" "[" cfgA:term:max* "]"
    hReal:term:max hNeg:term:max "{" hPre:tacticSeq "}" "{" hSubPre:tacticSeq "}" "{" hNmulPre:tacticSeq "}"
    "{" hMinMaxPre:tacticSeq "}" hCmp:term:max hToFix:term:max hToFixZ:term:max : command => do
  let s (k : String) := Lean.mkIdent (srcNs.getId.eraseMacroScopes ++ .mkSimple k)
  let f := Lean.mkIdent `f
  let h := Lean.mkIdent `h
  let cfg := Lean.mkIdent `cfg
  `(aarch64_arrow_suite $pfx $srcNs AArch64ParamFloat ($cfgB*) [$cfgA*]
    (fun $h => by unfold AArch64ParamFloat.fadd; unfold $(s "add") at $h:ident; first | $hPre:tacticSeq; exact aarch64_withNaN_realize $cfgA* ideal_add_nan_of_mem id $hReal $h)
    (fun $h => by unfold AArch64ParamFloat.fsub; unfold $(s "sub") $(s "add") at $h:ident; first | $hSubPre:tacticSeq; exact aarch64_withNaN_realize $cfgA* ideal_sub_nan_of_mem id $hReal $h)
    (fun $h => by unfold AArch64ParamFloat.fmul; unfold $(s "mul") at $h:ident; first | $hPre:tacticSeq; exact aarch64_withNaN_realize $cfgA* ideal_mul_nan_of_mem id $hReal $h)
    (fun $h => by unfold AArch64ParamFloat.fnmul AArch64ParamFloat.fmul; unfold $(s "nmul") $(s "mul") at $h:ident; first | $hNmulPre:tacticSeq; exact aarch64_withNaN_realize $cfgA* ideal_mul_nan_of_mem id $hReal (realize_valNeg (rl := $(s "realize") $f) (R := $(s "Rounds") $f) (fun v _ => by cases v <;> exact Iff.rfl) $hNeg _ _ $h))
    (fun $h => by unfold AArch64ParamFloat.fdiv; unfold $(s "div") at $h:ident; first | $hPre:tacticSeq; exact aarch64_withNaN_realize $cfgA* ideal_div_nan_of_mem id $hReal $h)
    (fun $h => by unfold AArch64ParamFloat.fsqrt; unfold $(s "sqrt") at $h:ident; first | $hPre:tacticSeq; exact aarch64_withNaN_realize $cfgA* ideal_sqrt_nan_of_mem id $hReal $h)
    (fun $h => by unfold AArch64ParamFloat.fmadd; unfold $(s "fma") at $h:ident; first | $hPre:tacticSeq; exact aarch64_fmadd_realize $cfgA* _ id $hReal $h)
    $hReal
    (fun $h => by unfold AArch64ParamFloat.fmin AArch64ParamFloat.minMax AArch64ParamFloat.withNaN; first | $hMinMaxPre:tacticSeq; exact minMaxCore_imp_aarch64_body ($cfg).dn false _ _ _ $h)
    (fun $h => by unfold AArch64ParamFloat.fmax AArch64ParamFloat.minMax AArch64ParamFloat.withNaN; first | $hMinMaxPre:tacticSeq; exact minMaxCore_imp_aarch64_body ($cfg).dn true _ _ _ $h)
    (fun $h => by unfold AArch64ParamFloat.fminnm; rw [aarch64_minMaxNum_flush_comm]; first | $hMinMaxPre:tacticSeq; exact minMaxNumCore_imp_aarch64_body ($cfg).dn false _ _ _ $h)
    (fun $h => by unfold AArch64ParamFloat.fmaxnm; rw [aarch64_minMaxNum_flush_comm]; first | $hMinMaxPre:tacticSeq; exact minMaxNumCore_imp_aarch64_body ($cfg).dn true _ _ _ $h)
    $hCmp $hToFix $hToFixZ)

/-- `NondetMaybeFlushFloat` refines `AArch64ParamFloat cfg` for EVERY FPCR config `cfg`. -/
theorem maybeFlush_imp_aarch64_realize {f : Format} (cfg : AArch64ParamFloat.Cfg) (id : Ideal)
    (Q : Bits f → Prop) :
    NondetMaybeFlushFloat.realize f id Q → AArch64ParamFloat.realize f cfg id Q :=
  maybeFlush_realize_imp_realizeMode (defaultNaN_isQNaN f false) id Q

aarch64_direct_suite maybeFlush_imp_aarch64 NondetMaybeFlushFloat ((cfg : AArch64ParamFloat.Cfg)) [cfg]
  (maybeFlush_imp_aarch64_realize cfg _ _) nondetMaybeFlush_rounds_neg
  { have h := h (AArch64ParamFloat.flushes cfg f) }
  { have h := h (AArch64ParamFloat.flushes cfg f); rw [← bits_flush_neg] at h }
  { have h := h (AArch64ParamFloat.flushes cfg f); dsimp only at h; rw [← bits_flush_neg, bits_val_neg, val_mul_neg_left] at h }
  { have h := h (AArch64ParamFloat.flushes cfg f) }
  (fun h => h _)
  (fun _ => maybeFlush_toIntBy_imp_toIntCore (fun _ _ => intRoundMode_imp_dyn) _ _ _ _ _ _)
  (maybeFlush_toIntBy_imp_toIntCore (fun _ _ ht => ht) _ _ _ _ _ _)

theorem maybeFlush_imp_aarch64_fcvt {src dst : Format} (cfg : AArch64ParamFloat.Cfg)
    (a : Bits src) (Q : Bits dst → Prop) (h : NondetMaybeFlushFloat.convert a Q) :
    AArch64ParamFloat.fcvt cfg a Q :=
  convert_ite_of (aarch64_convertNaN_isQNaN cfg.dn src dst _)
    (fun hv => by have h' := h (AArch64ParamFloat.flushes { cfg with fz16 := false } src); dsimp only at h'; rwa [hv] at h')
    (maybeFlush_imp_aarch64_realize { cfg with fz16 := false } _ Q (h _))

theorem maybeFlush_imp_aarch64_bfcvt (cfg : AArch64ParamFloat.Cfg) (a : F32) (Q : BF16 → Prop)
    (h : NondetMaybeFlushFloat.convert a Q) : AArch64ParamFloat.bfcvt cfg a Q :=
  convert_ite_of (aarch64_convertNaN_isQNaN cfg.dn Format.binary32 bfloat16 _)
    (fun hv => by have h' := h (AArch64ParamFloat.flushes cfg Format.binary32); dsimp only at h'; rwa [hv] at h')
    (maybeFlush_imp_aarch64_realize cfg _ Q (h _))

-- Transitive `NondetNormalFloat → AArch64ParamFloat cfg` for EVERY FPCR config `cfg`.
aarch64_arrow_suite normal_imp_aarch64 NondetNormalFloat AArch64ParamFloat ((cfg : AArch64ParamFloat.Cfg)) [cfg]
  (fun h => maybeFlush_imp_aarch64_fadd cfg _ _ _ (normal_imp_maybeFlush_add _ _ _ h))
  (fun h => maybeFlush_imp_aarch64_fsub cfg _ _ _ (normal_imp_maybeFlush_sub _ _ _ h))
  (fun h => maybeFlush_imp_aarch64_fmul cfg _ _ _ (normal_imp_maybeFlush_mul _ _ _ h))
  (fun h => maybeFlush_imp_aarch64_fnmul cfg _ _ _ (normal_imp_maybeFlush_nmul _ _ _ h))
  (fun h => maybeFlush_imp_aarch64_fdiv cfg _ _ _ (normal_imp_maybeFlush_div _ _ _ h))
  (fun h => maybeFlush_imp_aarch64_fsqrt cfg _ _ (normal_imp_maybeFlush_sqrt _ _ h))
  (fun h => maybeFlush_imp_aarch64_fmadd cfg _ _ _ _ (normal_imp_maybeFlush_fma _ _ _ _ h))
  (fun h => maybeFlush_imp_aarch64_ofRat cfg _ _ (normal_imp_maybeFlush_ofRat _ _ h))
  (fun h => maybeFlush_imp_aarch64_fmin cfg _ _ _ (normal_imp_maybeFlush_minMax false id _ _ _ h))
  (fun h => maybeFlush_imp_aarch64_fmax cfg _ _ _ (normal_imp_maybeFlush_minMax true id _ _ _ h))
  (fun h => maybeFlush_imp_aarch64_fminnm cfg _ _ _ (normal_imp_maybeFlush_minMaxNum false id _ _ _ h))
  (fun h => maybeFlush_imp_aarch64_fmaxnm cfg _ _ _ (normal_imp_maybeFlush_minMaxNum true id _ _ _ h))
  (fun h => maybeFlush_imp_aarch64_compare cfg _ _ _ (normal_imp_maybeFlush_compare _ _ _ h))
  (fun irm h => maybeFlush_imp_aarch64_toFixed cfg irm _ _ _ _ (normal_imp_maybeFlush_toInt _ _ _ _ h))
  (fun h => maybeFlush_imp_aarch64_toFixed_rtz cfg _ _ _ _ (normal_imp_maybeFlush_toIntTrunc _ _ _ _ h))

theorem normal_imp_aarch64_fcvt {src dst : Format} (cfg : AArch64ParamFloat.Cfg) (a : Bits src)
    (Q : Bits dst → Prop) (h : NondetNormalFloat.convert a Q) : AArch64ParamFloat.fcvt cfg a Q :=
  maybeFlush_imp_aarch64_fcvt cfg a Q (normal_imp_maybeFlush_convert a Q h)

theorem normal_imp_aarch64_bfcvt (cfg : AArch64ParamFloat.Cfg) (a : F32) (Q : BF16 → Prop)
    (h : NondetNormalFloat.convert a Q) : AArch64ParamFloat.bfcvt cfg a Q :=
  maybeFlush_imp_aarch64_bfcvt cfg a Q (normal_imp_maybeFlush_convert a Q h)

-- `NondetFloat` refines `AArch64ParamFloat { cfg with fz := false, fz16 := false }`.
private theorem float_imp_aarch64_noflush_realize {f : Format} (cfg : AArch64ParamFloat.Cfg)
    (id : Ideal) (Q : Bits f → Prop) (h : NondetFloat.realize f id Q) :
    AArch64ParamFloat.realize f { cfg with fz := false, fz16 := false } id Q := by
  simp only [AArch64ParamFloat.realize, aarch64_flushes_noflush]
  exact float_realize_imp_realizeMode_false (defaultNaN_isQNaN f false) id Q h

aarch64_direct_suite float_imp_aarch64_noflush NondetFloat
    ((cfg : AArch64ParamFloat.Cfg)) [({ cfg with fz := false, fz16 := false })]
  (float_imp_aarch64_noflush_realize cfg _ _) nondetFloat_rounds_neg
  { simp only [aarch64_flushes_noflush, bits_flush_false] }
  { simp only [aarch64_flushes_noflush, bits_flush_false] }
  { simp only [aarch64_flushes_noflush, bits_flush_false]; rw [bits_val_neg, val_mul_neg_left] at h }
  { simp only [aarch64_flushes_noflush, bits_flush_false] }
  (fun h => by simpa [AArch64ParamFloat.compare, NondetFloat.compare, aarch64_flushes_noflush, bits_flush_false] using h)
  (fun _ h => by simp only [AArch64ParamFloat.toFixed, aarch64_flushes_noflush, bits_flush_false]; exact float_toIntBy_imp_toIntCore (fun _ _ => intRoundMode_imp_dyn) _ _ _ _ _ h)
  (fun h => by simp only [AArch64ParamFloat.toFixed, aarch64_flushes_noflush, bits_flush_false]; exact float_toIntBy_imp_toIntCore (fun _ _ ht => ht) _ _ _ _ _ h)

theorem float_imp_aarch64_noflush_fcvt {src dst : Format} (cfg : AArch64ParamFloat.Cfg)
    (a : Bits src) (Q : Bits dst → Prop) (h : NondetFloat.convert a Q) :
    AArch64ParamFloat.fcvt { cfg with fz := false, fz16 := false } a Q := by
  unfold AArch64ParamFloat.fcvt; dsimp only
  rw [aarch64_flushes_noflush cfg src, bits_flush_false]
  exact convert_ite_of (aarch64_convertNaN_isQNaN cfg.dn src dst a)
    (fun hv => by unfold NondetFloat.convert at h; rwa [hv] at h)
    (float_imp_aarch64_noflush_realize cfg _ Q h)

theorem float_imp_aarch64_noflush_bfcvt (cfg : AArch64ParamFloat.Cfg) (a : F32) (Q : BF16 → Prop)
    (h : NondetFloat.convert a Q) :
    AArch64ParamFloat.bfcvt { cfg with fz := false, fz16 := false } a Q := by
  unfold AArch64ParamFloat.bfcvt; simp only [aarch64_flushes_noflush, bits_flush_false]
  exact convert_ite_of (aarch64_convertNaN_isQNaN cfg.dn Format.binary32 bfloat16 a)
    (fun hv => by unfold NondetFloat.convert at h; rwa [hv] at h)
    (float_imp_aarch64_noflush_realize cfg _ Q h)

-- `NondetFloat` refines `AArch64DefaultFloat` across all operations.
aarch64_arrow_suite float_imp_aarch64Default NondetFloat AArch64DefaultFloat () []
  (fun h => (aarch64Default_iff_param_default_fadd _ _ _).mpr (float_imp_aarch64_noflush_fadd .default _ _ _ h))
  (fun h => (aarch64Default_iff_param_default_fsub _ _ _).mpr (float_imp_aarch64_noflush_fsub .default _ _ _ h))
  (fun h => (aarch64Default_iff_param_default_fmul _ _ _).mpr (float_imp_aarch64_noflush_fmul .default _ _ _ h))
  (fun h => (aarch64Default_iff_param_default_fnmul _ _ _).mpr (float_imp_aarch64_noflush_fnmul .default _ _ _ h))
  (fun h => (aarch64Default_iff_param_default_fdiv _ _ _).mpr (float_imp_aarch64_noflush_fdiv .default _ _ _ h))
  (fun h => (aarch64Default_iff_param_default_fsqrt _ _).mpr (float_imp_aarch64_noflush_fsqrt .default _ _ h))
  (fun h => (aarch64Default_iff_param_default_fmadd _ _ _ _).mpr (float_imp_aarch64_noflush_fmadd .default _ _ _ _ h))
  (fun h => (aarch64Default_iff_param_default_ofRat _ _).mpr (float_imp_aarch64_noflush_ofRat .default _ _ h))
  (fun h => (aarch64Default_iff_param_default_fmin _ _ _).mpr (float_imp_aarch64_noflush_fmin .default _ _ _ h))
  (fun h => (aarch64Default_iff_param_default_fmax _ _ _).mpr (float_imp_aarch64_noflush_fmax .default _ _ _ h))
  (fun h => (aarch64Default_iff_param_default_fminnm _ _ _).mpr (float_imp_aarch64_noflush_fminnm .default _ _ _ h))
  (fun h => (aarch64Default_iff_param_default_fmaxnm _ _ _).mpr (float_imp_aarch64_noflush_fmaxnm .default _ _ _ h))
  (fun h => (aarch64Default_iff_param_default_compare _ _ _).mpr (float_imp_aarch64_noflush_compare .default _ _ _ h))
  (fun irm h => (aarch64Default_iff_param_default_toFixed irm _ _ _ _).mpr (float_imp_aarch64_noflush_toFixed .default irm _ _ _ _ h))
  (fun h => (aarch64Default_iff_param_default_toFixed .rtz _ _ _ _).mpr (float_imp_aarch64_noflush_toFixed_rtz .default _ _ _ _ h))

theorem float_imp_aarch64Default_fcvt {src dst : Format} (a : Bits src) (Q : Bits dst → Prop)
    (h : NondetFloat.convert a Q) : AArch64DefaultFloat.fcvt a Q :=
  (aarch64Default_iff_param_default_fcvt a Q).mpr (float_imp_aarch64_noflush_fcvt .default a Q h)

theorem float_imp_aarch64Default_bfcvt (a : F32) (Q : BF16 → Prop)
    (h : NondetFloat.convert a Q) : AArch64DefaultFloat.bfcvt a Q :=
  (aarch64Default_iff_param_default_bfcvt a Q).mpr (float_imp_aarch64_noflush_bfcvt .default a Q h)

-- `NondetFlushFloat` refines `AArch64ParamFloat cfg` whenever `cfg.fz = true ∧ (f ≠ binary16 ∨ cfg.fz16 = true)`
-- (plus `fcvt` via `convertWith` for arbitrary `cfg`!).
private theorem flush_imp_aarch64_realize {f : Format} (cfg : AArch64ParamFloat.Cfg)
    (hfl : AArch64ParamFloat.flushes cfg f = true) (id : Ideal) (Q : Bits f → Prop)
    (h : NondetFlushFloat.realize f id Q) : AArch64ParamFloat.realize f cfg id Q := by
  simp only [AArch64ParamFloat.realize, hfl]
  exact flush_realize_imp_realizeMode_true (defaultNaN_isQNaN f false) id Q h

aarch64_direct_suite flush_imp_aarch64 NondetFlushFloat
    ((cfg : AArch64ParamFloat.Cfg) (hfz : cfg.fz = true) (h16 : f ≠ binary16 ∨ cfg.fz16 = true)) [cfg]
  (flush_imp_aarch64_realize cfg (aarch64_flushes_eq_true cfg f hfz h16) _ _) nondetFlush_rounds_neg
  { simp only [aarch64_flushes_eq_true cfg f hfz h16]; simp only [flushVal_eq_val_flush_true] at h }
  { simp only [aarch64_flushes_eq_true cfg f hfz h16]; rw [flushVal_eq_val_flush_true, flushVal_eq_val_flush_true, ← bits_flush_neg] at h }
  { simp only [aarch64_flushes_eq_true cfg f hfz h16]; rw [flushVal_eq_val_flush_true, flushVal_eq_val_flush_true, ← bits_flush_neg, bits_val_neg, val_mul_neg_left] at h }
  { simp only [aarch64_flushes_eq_true cfg f hfz h16] }
  (fun h => by simpa [AArch64ParamFloat.compare, aarch64_flushes_eq_true cfg f hfz h16, NondetFlushFloat.compare, flushVal_eq_val_flush_true] using h)
  (fun _ h => by simp only [AArch64ParamFloat.toFixed, aarch64_flushes_eq_true cfg f hfz h16]; exact flush_toIntBy_imp_toIntCore (fun _ _ => intRoundMode_imp_dyn) _ _ _ _ _ h)
  (fun h => by simp only [AArch64ParamFloat.toFixed, aarch64_flushes_eq_true cfg f hfz h16]; exact flush_toIntBy_imp_toIntCore (fun _ _ ht => ht) _ _ _ _ _ h)

theorem flush_imp_aarch64_fcvt_convertWith {src dst : Format} (cfg : AArch64ParamFloat.Cfg)
    (a : Bits src) (Q : Bits dst → Prop)
    (h : NondetFlushFloat.convertWith
      (AArch64ParamFloat.flushes { cfg with fz16 := false } src)
      (AArch64ParamFloat.flushes { cfg with fz16 := false } dst) a Q) :
    AArch64ParamFloat.fcvt cfg a Q :=
  flush_convertWith_core cfg.rm true _ _ _ _ (aarch64_convertNaN_isQNaN cfg.dn src dst _) a Q h

theorem flush_imp_aarch64_bfcvt (cfg : AArch64ParamFloat.Cfg) (hfz : cfg.fz = true)
    (a : F32) (Q : BF16 → Prop) (h : NondetFlushFloat.convert a Q) :
    AArch64ParamFloat.bfcvt cfg a Q := by
  unfold AArch64ParamFloat.bfcvt AArch64ParamFloat.realize
  simp only [show AArch64ParamFloat.flushes cfg Format.binary32 = true by simp [AArch64ParamFloat.flushes, hfz],
    show AArch64ParamFloat.flushes cfg bfloat16 = true by simp [AArch64ParamFloat.flushes, hfz]]
  exact flush_convertWith_core cfg.rm true true true _ _
    (aarch64_convertNaN_isQNaN cfg.dn Format.binary32 bfloat16 _) a Q h

end AArch64Arrows

/-! ### 3.3 RV64GC Refinements (`NondetFloat` / `NondetMaybeFlushFloat` / `NondetNormalFloat` → `RV64GC*`) & NaN-Boxing -/

/-- `NondetFloat` refines `RV64GCParamFloat cfg` for EVERY RISC-V rounding mode `cfg.rm`. -/
theorem float_imp_rv64gc_realize {f : Format} (cfg : RV64GCParamFloat.Cfg) (id : Ideal)
    (Q : Bits f → Prop) :
    NondetFloat.realize f id Q → RV64GCParamFloat.realize f cfg id Q :=
  float_realize_imp_realizeMode_false (defaultNaN_isQNaN f false) id Q

theorem float_imp_rv64gc_minMax {f : Format} (max : Bool) (a b : Bits f) (Q : Bits f → Prop)
    (h : NondetFloat.minMaxNum max id a b Q) : RV64GCParamFloat.minMax max a b Q := by
  unfold RV64GCParamFloat.minMax
  unfold NondetFloat.minMaxNum NondetFloatCore.minMaxNumCore NondetFloat.compare at h
  cases ha : a.isNaN <;> cases hb : b.isNaN <;>
    simp only [ha, hb, Bool.and_self, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, id] at h ⊢
  · cases hc : a.val.cmp b.val with
    | none => exact (val_cmp_none_imp_nan ha hb hc).elim
    | some o =>
      simp only [hc] at h
      cases o with
      | lt | gt => exact h
      | eq =>
        cases hva : a.val with
        | nan | inf _ => exact h.1
        | fin sa qa =>
          by_cases hq0 : qa = 0
          · subst hq0
            obtain ⟨sb, hvb⟩ := val_cmp_eq_zero (v := b.val) (by rwa [← hva])
            simpa using minMax_zero_eq max hva hvb h
          · simp [hq0, h.1]
  · exact h.1
  · exact h.1
  · exact h _ (defaultNaN_isQNaN f false)

section RV64GCArrows

/-- Local macro generating the 9 realization-backed + 6 direct RV64GC refinement theorems. -/
local macro "rv64gc_float_suite" pfx:ident dstNs:ident
    "(" cfgB:bracketedBinder* ")" "[" cfgA:term:max* "]"
    hReal:term:max hMin:term:max hMax:term:max hToInt:term:max hToIntT:term:max : command => do
  let mk (k : String) := Lean.mkIdent <| .mkSimple s!"{pfx.getId.eraseMacroScopes}_{k}"
  let d (k : String) := Lean.mkIdent (dstNs.getId.eraseMacroScopes ++ .mkSimple k)
  `(
    theorem $(mk "fadd") {f : Format} $cfgB* (a b : Bits f) (Q : Bits f → Prop) (h : NondetFloat.add a b Q) : $(d "fadd") $cfgA* a b Q := $hReal h
    theorem $(mk "fsub") {f : Format} $cfgB* (a b : Bits f) (Q : Bits f → Prop) (h : NondetFloat.sub a b Q) : $(d "fsub") $cfgA* a b Q := $hReal h
    theorem $(mk "fmul") {f : Format} $cfgB* (a b : Bits f) (Q : Bits f → Prop) (h : NondetFloat.mul a b Q) : $(d "fmul") $cfgA* a b Q := $hReal h
    theorem $(mk "fdiv") {f : Format} $cfgB* (a b : Bits f) (Q : Bits f → Prop) (h : NondetFloat.div a b Q) : $(d "fdiv") $cfgA* a b Q := $hReal h
    theorem $(mk "fsqrt") {f : Format} $cfgB* (a : Bits f) (Q : Bits f → Prop) (h : NondetFloat.sqrt a Q) : $(d "fsqrt") $cfgA* a Q := $hReal h
    theorem $(mk "fmadd") {f : Format} $cfgB* (x y z : Bits f) (Q : Bits f → Prop) (h : NondetFloat.fma x y z Q) : $(d "fmadd") $cfgA* x y z Q := $hReal h
    theorem $(mk "fcvt") {src dst : Format} $cfgB* (a : Bits src) (Q : Bits dst → Prop) (h : NondetFloat.convert a Q) : $(d "fcvt") $cfgA* a Q := $hReal h
    theorem $(mk "ofRat") {f : Format} $cfgB* (q : Rat) (Q : Bits f → Prop) (h : NondetFloat.ofRat q Q) : $(d "ofRat") $cfgA* q Q := $hReal h
    theorem $(mk "ofInt") {f : Format} $cfgB* (n : Int) (Q : Bits f → Prop) (h : NondetFloat.ofInt n Q) : $(d "ofInt") $cfgA* n Q := $hReal h
    theorem $(mk "fmin") {f : Format} (a b : Bits f) (Q : Bits f → Prop) (h : NondetFloat.minMaxNum false id a b Q) : $(d "fmin") a b Q := $hMin h
    theorem $(mk "fmax") {f : Format} (a b : Bits f) (Q : Bits f → Prop) (h : NondetFloat.minMaxNum true id a b Q) : $(d "fmax") a b Q := $hMax h
    theorem $(mk "compare") {f : Format} (a b : Bits f) (Q : Option Ordering → Prop) (h : NondetFloat.compare a b Q) : $(d "compare") a b Q := h
    theorem $(mk "cmpPred") {f : Format} (p : CmpPred) (a b : Bits f) (Q : Bool → Prop) (h : NondetFloat.cmpPred p a b Q) : $(d "cmpPred") p a b Q := h
    theorem $(mk "toInt") {f : Format} $cfgB* (signed : Bool) (w : Nat) (a : Bits f) (Q : BitVec w → Prop) (h : NondetFloat.toInt signed w a Q) : $(d "toInt") $cfgA* signed w a Q := $hToInt h
    theorem $(mk "toIntTrunc") {f : Format} (signed : Bool) (w : Nat) (a : Bits f) (Q : BitVec w → Prop) (h : NondetFloat.toIntTrunc signed w a Q) : $(d "toIntTrunc") signed w a Q := $hToIntT h
  )

/-- Local macro generating the 13 transitive RV64GC refinement theorems. -/
local macro "rv64gc_compose_suite" pfx:ident midPfx:ident srcPfx:ident srcNs:ident : command => do
  let mk (k : String) := Lean.mkIdent <| .mkSimple s!"{pfx.getId.eraseMacroScopes}_{k}"
  let m (k : String) := Lean.mkIdent <| .mkSimple s!"{midPfx.getId.eraseMacroScopes}_{k}"
  let t (k : String) := Lean.mkIdent <| .mkSimple s!"{srcPfx.getId.eraseMacroScopes}_{k}"
  let s (k : String) := Lean.mkIdent (srcNs.getId.eraseMacroScopes ++ .mkSimple k)
  `(
    theorem $(mk "fadd") {f : Format} (cfg : RV64GCParamFloat.Cfg) (a b : Bits f) (Q : Bits f → Prop) (h : $(s "add") a b Q) : RV64GCParamFloat.fadd cfg a b Q := $(m "fadd") cfg a b Q ($(t "add") a b Q h)
    theorem $(mk "fsub") {f : Format} (cfg : RV64GCParamFloat.Cfg) (a b : Bits f) (Q : Bits f → Prop) (h : $(s "sub") a b Q) : RV64GCParamFloat.fsub cfg a b Q := $(m "fsub") cfg a b Q ($(t "sub") a b Q h)
    theorem $(mk "fmul") {f : Format} (cfg : RV64GCParamFloat.Cfg) (a b : Bits f) (Q : Bits f → Prop) (h : $(s "mul") a b Q) : RV64GCParamFloat.fmul cfg a b Q := $(m "fmul") cfg a b Q ($(t "mul") a b Q h)
    theorem $(mk "fdiv") {f : Format} (cfg : RV64GCParamFloat.Cfg) (a b : Bits f) (Q : Bits f → Prop) (h : $(s "div") a b Q) : RV64GCParamFloat.fdiv cfg a b Q := $(m "fdiv") cfg a b Q ($(t "div") a b Q h)
    theorem $(mk "fsqrt") {f : Format} (cfg : RV64GCParamFloat.Cfg) (a : Bits f) (Q : Bits f → Prop) (h : $(s "sqrt") a Q) : RV64GCParamFloat.fsqrt cfg a Q := $(m "fsqrt") cfg a Q ($(t "sqrt") a Q h)
    theorem $(mk "fmadd") {f : Format} (cfg : RV64GCParamFloat.Cfg) (x y z : Bits f) (Q : Bits f → Prop) (h : $(s "fma") x y z Q) : RV64GCParamFloat.fmadd cfg x y z Q := $(m "fmadd") cfg x y z Q ($(t "fma") x y z Q h)
    theorem $(mk "fcvt") {src dst : Format} (cfg : RV64GCParamFloat.Cfg) (a : Bits src) (Q : Bits dst → Prop) (h : $(s "convert") a Q) : RV64GCParamFloat.fcvt cfg a Q := $(m "fcvt") cfg a Q ($(t "convert") a Q h)
    theorem $(mk "ofRat") {f : Format} (cfg : RV64GCParamFloat.Cfg) (q : Rat) (Q : Bits f → Prop) (h : $(s "ofRat") q Q) : RV64GCParamFloat.ofRat cfg q Q := $(m "ofRat") cfg q Q ($(t "ofRat") q Q h)
    theorem $(mk "fmin") {f : Format} (a b : Bits f) (Q : Bits f → Prop) (h : $(s "minMaxNum") false id a b Q) : RV64GCParamFloat.fmin a b Q := $(m "fmin") a b Q ($(t "minMaxNum") false id a b Q h)
    theorem $(mk "fmax") {f : Format} (a b : Bits f) (Q : Bits f → Prop) (h : $(s "minMaxNum") true id a b Q) : RV64GCParamFloat.fmax a b Q := $(m "fmax") a b Q ($(t "minMaxNum") true id a b Q h)
    theorem $(mk "compare") {f : Format} (a b : Bits f) (Q : Option Ordering → Prop) (h : $(s "compare") a b Q) : RV64GCParamFloat.compare a b Q := $(m "compare") a b Q ($(t "compare") a b Q h)
    theorem $(mk "toInt") {f : Format} (cfg : RV64GCParamFloat.Cfg) (signed : Bool) (w : Nat) (a : Bits f) (Q : BitVec w → Prop) (h : $(s "toInt") signed w a Q) : RV64GCParamFloat.toInt cfg signed w a Q := $(m "toInt") cfg signed w a Q ($(t "toInt") signed w a Q h)
    theorem $(mk "toIntTrunc") {f : Format} (signed : Bool) (w : Nat) (a : Bits f) (Q : BitVec w → Prop) (h : $(s "toIntTrunc") signed w a Q) : RV64GCParamFloat.toIntTrunc signed w a Q := $(m "toIntTrunc") signed w a Q ($(t "toIntTrunc") signed w a Q h)
  )

rv64gc_float_suite float_imp_rv64gc RV64GCParamFloat ((cfg : RV64GCParamFloat.Cfg)) [cfg]
  (float_imp_rv64gc_realize cfg _ _)
  (float_imp_rv64gc_minMax false _ _ _) (float_imp_rv64gc_minMax true _ _ _)
  (float_toIntBy_imp_toIntCore (fun _ _ => intRoundMode_imp_dyn) _ _ _ _ _)
  (float_toIntBy_imp_toIntCore (fun _ _ ht => ht) _ _ _ _ _)

rv64gc_float_suite float_imp_rv64gcDefault RV64GCDefaultFloat () []
  (fun h => (rv64gcDefault_iff_param_default_realize _ _ _).mpr (float_imp_rv64gc_realize .default _ _ h))
  (float_imp_rv64gc_fmin _ _ _) (float_imp_rv64gc_fmax _ _ _)
  (float_imp_rv64gc_toInt .default _ _ _ _)
  (float_imp_rv64gc_toIntTrunc _ _ _ _)

rv64gc_compose_suite maybeFlush_imp_rv64gc float_imp_rv64gc maybeFlush_imp_float NondetMaybeFlushFloat
rv64gc_compose_suite normal_imp_rv64gc maybeFlush_imp_rv64gc normal_imp_maybeFlush NondetNormalFloat

end RV64GCArrows

/-- Transitive `NondetExactNormalFloat` / `NondetExactFloat` → all 3 architectures (representative core). -/
theorem exactNormal_imp_x64_add {f : Format} (cfg : X64ParamFloat.Cfg) (a b : Bits f)
    (Q : Bits f → Prop) (h : NondetExactNormalFloat.add a b Q) : X64ParamFloat.add cfg a b Q :=
  normal_imp_x64_add cfg a b Q (exactNormal_imp_normal_add a b Q h)

theorem exactNormal_imp_aarch64_fadd {f : Format} (cfg : AArch64ParamFloat.Cfg) (a b : Bits f)
    (Q : Bits f → Prop) (h : NondetExactNormalFloat.add a b Q) : AArch64ParamFloat.fadd cfg a b Q :=
  normal_imp_aarch64_fadd cfg a b Q (exactNormal_imp_normal_add a b Q h)

theorem exactNormal_imp_rv64gc_fadd {f : Format} (cfg : RV64GCParamFloat.Cfg) (a b : Bits f)
    (Q : Bits f → Prop) (h : NondetExactNormalFloat.add a b Q) : RV64GCParamFloat.fadd cfg a b Q :=
  normal_imp_rv64gc_fadd cfg a b Q (exactNormal_imp_normal_add a b Q h)

theorem exact_imp_x64Default_add {f : Format} (a b : Bits f) (Q : Bits f → Prop)
    (h : NondetExactFloat.add a b Q) : X64DefaultFloat.add a b Q :=
  float_imp_x64Default_add a b Q (exact_imp_float_add a b Q h)

theorem exact_imp_aarch64Default_fadd {f : Format} (a b : Bits f) (Q : Bits f → Prop)
    (h : NondetExactFloat.add a b Q) : AArch64DefaultFloat.fadd a b Q :=
  float_imp_aarch64Default_fadd a b Q (exact_imp_float_add a b Q h)

theorem exact_imp_rv64gcDefault_fadd {f : Format} (a b : Bits f) (Q : Bits f → Prop)
    (h : NondetExactFloat.add a b Q) : RV64GCDefaultFloat.fadd a b Q :=
  float_imp_rv64gcDefault_fadd a b Q (exact_imp_float_add a b Q h)

/-! ### 3.4 RV64GC 64-bit `F32` NaN-Boxing Round-Trip -/

theorem rv64gc_unboxF32_boxF32 (a : F32) :
    RV64GCParamFloat.unboxF32 (RV64GCParamFloat.boxF32 a) = a := by
  unfold RV64GCParamFloat.unboxF32 RV64GCParamFloat.boxF32
  have h32 : Format.binary32.numBits = 32 := rfl
  have hhi : ((BitVec.allOnes 32 ++ a.raw) >>> 32).truncate 32 = BitVec.allOnes 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.truncate, BitVec.getLsbD_append, h32, show ¬(32 + i < 32) by omega, hi]
  have hlo : (BitVec.allOnes 32 ++ a.raw).truncate 32 = a.raw := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.truncate, BitVec.getLsbD_append, h32, hi]
  rw [hhi, hlo]; simp

theorem rv64gc_unboxF32_nonboxed (reg : BitVec 64)
    (h : (reg >>> 32).truncate 32 ≠ BitVec.allOnes 32) :
    RV64GCParamFloat.unboxF32 reg = RV64GCParamFloat.canonicalQNaN Format.binary32 := by
  simp only [RV64GCParamFloat.unboxF32, beq_iff_eq, h, ↓reduceIte]

theorem rv64gcDefault_unboxF32_boxF32 (a : F32) :
    RV64GCDefaultFloat.unboxF32 (RV64GCDefaultFloat.boxF32 a) = a :=
  rv64gc_unboxF32_boxF32 a

theorem rv64gcDefault_unboxF32_nonboxed (reg : BitVec 64)
    (h : (reg >>> 32).truncate 32 ≠ BitVec.allOnes 32) :
    RV64GCDefaultFloat.unboxF32 reg = RV64GCDefaultFloat.canonicalQNaN Format.binary32 :=
  rv64gc_unboxF32_nonboxed reg h

/-! ## Section 4: Cross-Architecture 3-Way Default Numerical Agreement & 5 Sharp Separations -/

/-! ### 4.1 3-Way Default Numerical Agreement (`X64DefaultFloat ↔ AArch64DefaultFloat ↔ RV64GCDefaultFloat`) -/

private theorem x64Default_propagateNaN_none_of_all_nonNaN {f : Format} {ops : List (Bits f)}
    (h : ∀ a ∈ ops, a.isNaN = false) : X64DefaultFloat.propagateNaN ops = none := by
  simpa [X64DefaultFloat.propagateNaN] using h

private theorem aarch64Default_selectNaN_none_of_all_nonNaN {f : Format} {ops : List (Bits f)}
    (h : ∀ a ∈ ops, a.isNaN = false) : AArch64DefaultFloat.selectNaN ops = none := by
  have h1 : ops.find? Bits.isSNaN = none := List.find?_eq_none.mpr fun a ha => by simp [Bits.isSNaN, h a ha]
  simpa [AArch64DefaultFloat.selectNaN, h1] using h

/-- On every non-NaN `Ideal`, `X64DefaultFloat`, `AArch64DefaultFloat`, and `RV64GCDefaultFloat`
have identical `realize` semantics (all three use RNE with gradual underflow). -/
theorem default_realize_agree (f : Format) (id : Ideal) (hid : id ≠ .nan) (Q : Bits f → Prop) :
    (X64DefaultFloat.realize f id Q ↔ AArch64DefaultFloat.realize f id Q) ∧
    (AArch64DefaultFloat.realize f id Q ↔ RV64GCDefaultFloat.realize f id Q) := by
  cases id with
  | nan => exact absurd rfl hid
  | inf _ | fin _ _ | sqrt _ => exact ⟨Iff.rfl, Iff.rfl⟩

/-- `AArch64DefaultFloat.realize` and `RV64GCDefaultFloat.realize` agree unconditionally
(both use positive canonical default NaN `Bits.defaultNaN f false`). -/
theorem aarch64_rv64gc_default_realize_agree (f : Format) (id : Ideal) (Q : Bits f → Prop) :
    AArch64DefaultFloat.realize f id Q ↔ RV64GCDefaultFloat.realize f id Q := by
  cases id <;> exact Iff.rfl

private theorem default_withNaN_agree {f : Format} {ops1 ops2 : List (Bits f)} {id : Ideal}
    (h1 : ∀ a ∈ ops1, a.isNaN = false) (h2 : ∀ a ∈ ops2, a.isNaN = false) (hid : id ≠ .nan)
    (Q : Bits f → Prop) :
    (X64DefaultFloat.withNaN ops1 (X64DefaultFloat.realize f id) Q ↔
      AArch64DefaultFloat.withNaN ops2 (AArch64DefaultFloat.realize f id) Q) ∧
    (AArch64DefaultFloat.withNaN ops2 (AArch64DefaultFloat.realize f id) Q ↔
      RV64GCDefaultFloat.realize f id Q) := by
  unfold X64DefaultFloat.withNaN AArch64DefaultFloat.withNaN
  rw [x64Default_propagateNaN_none_of_all_nonNaN h1, aarch64Default_selectNaN_none_of_all_nonNaN h2]
  exact default_realize_agree f id hid Q

private theorem val_exact_ne_nan {v : Val} (h : v ≠ .nan) : (v : Ideal) ≠ .nan := by
  cases v <;> simp [Val.exact]; exact h rfl

theorem default_add_agree {f : Format} {a b : Bits f}
    (ha : a.isNaN = false) (hb : b.isNaN = false) (hres : a.val.add b.val ≠ .nan)
    (Q : Bits f → Prop) :
    (X64DefaultFloat.add a b Q ↔ AArch64DefaultFloat.fadd a b Q) ∧
    (AArch64DefaultFloat.fadd a b Q ↔ RV64GCDefaultFloat.fadd a b Q) :=
  default_withNaN_agree (by simp [ha, hb]) (by simp [ha, hb]) hres Q

theorem default_sub_agree {f : Format} {a b : Bits f}
    (ha : a.isNaN = false) (hb : b.isNaN = false) (hres : a.val.add b.neg.val ≠ .nan)
    (Q : Bits f → Prop) :
    (X64DefaultFloat.sub a b Q ↔ AArch64DefaultFloat.fsub a b Q) ∧
    (AArch64DefaultFloat.fsub a b Q ↔ RV64GCDefaultFloat.fsub a b Q) :=
  default_withNaN_agree (by simp [ha, hb]) (by simp [ha, hb]) hres Q

theorem default_mul_agree {f : Format} {a b : Bits f}
    (ha : a.isNaN = false) (hb : b.isNaN = false) (hres : a.val.mul b.val ≠ .nan)
    (Q : Bits f → Prop) :
    (X64DefaultFloat.mul a b Q ↔ AArch64DefaultFloat.fmul a b Q) ∧
    (AArch64DefaultFloat.fmul a b Q ↔ RV64GCDefaultFloat.fmul a b Q) :=
  default_withNaN_agree (by simp [ha, hb]) (by simp [ha, hb]) (val_exact_ne_nan hres) Q

theorem default_div_agree {f : Format} {a b : Bits f}
    (ha : a.isNaN = false) (hb : b.isNaN = false) (hres : a.val.div b.val ≠ .nan)
    (Q : Bits f → Prop) :
    (X64DefaultFloat.div a b Q ↔ AArch64DefaultFloat.fdiv a b Q) ∧
    (AArch64DefaultFloat.fdiv a b Q ↔ RV64GCDefaultFloat.fdiv a b Q) :=
  default_withNaN_agree (by simp [ha, hb]) (by simp [ha, hb]) (val_exact_ne_nan hres) Q

theorem default_sqrt_agree {f : Format} {a : Bits f}
    (ha : a.isNaN = false) (hres : a.val.sqrt ≠ .nan) (Q : Bits f → Prop) :
    (X64DefaultFloat.sqrt a Q ↔ AArch64DefaultFloat.fsqrt a Q) ∧
    (AArch64DefaultFloat.fsqrt a Q ↔ RV64GCDefaultFloat.fsqrt a Q) :=
  default_withNaN_agree (by simp [ha]) (by simp [ha]) hres Q

theorem default_fma_agree {f : Format} {x y z : Bits f}
    (hx : x.isNaN = false) (hy : y.isNaN = false) (hz : z.isNaN = false)
    (hres : (x.val.mul y.val).add z.val ≠ .nan) (Q : Bits f → Prop) :
    (X64DefaultFloat.fma x y z Q ↔ AArch64DefaultFloat.fmadd x y z Q) ∧
    (AArch64DefaultFloat.fmadd x y z Q ↔ RV64GCDefaultFloat.fmadd x y z Q) := by
  unfold X64DefaultFloat.fma X64DefaultFloat.withNaN AArch64DefaultFloat.fmadd RV64GCDefaultFloat.fmadd
  rw [x64Default_propagateNaN_none_of_all_nonNaN (by simp [hx, hy, hz]),
    aarch64Default_selectNaN_none_of_all_nonNaN (by simp [hx, hy, hz])]
  exact default_realize_agree f _ hres Q

theorem default_convert_agree {src dst : Format} {a : Bits src}
    (ha : a.isNaN = false) (Q : Bits dst → Prop) :
    (X64DefaultFloat.convert a Q ↔ AArch64DefaultFloat.fcvt a Q) ∧
    (AArch64DefaultFloat.fcvt a Q ↔ RV64GCDefaultFloat.fcvt a Q) := by
  have hid := val_exact_ne_nan (v := a.val) (fun hv => by rw [(bits_isNaN_iff_val_eq_nan a).mpr hv] at ha; cases ha)
  unfold X64DefaultFloat.convert AArch64DefaultFloat.fcvt RV64GCDefaultFloat.fcvt
  simp only [ha, Bool.false_eq_true, ↓reduceIte]
  exact default_realize_agree dst a.val hid Q

theorem default_ofRat_agree {f : Format} (q : Rat) (Q : Bits f → Prop) :
    (X64DefaultFloat.ofRat q Q ↔ AArch64DefaultFloat.ofRat q Q) ∧
    (AArch64DefaultFloat.ofRat q Q ↔ RV64GCDefaultFloat.ofRat q Q) := ⟨Iff.rfl, Iff.rfl⟩

theorem default_ofInt_agree {f : Format} (n : Int) (Q : Bits f → Prop) :
    (X64DefaultFloat.ofInt n Q ↔ AArch64DefaultFloat.ofInt n Q) ∧
    (AArch64DefaultFloat.ofInt n Q ↔ RV64GCDefaultFloat.ofInt n Q) := ⟨Iff.rfl, Iff.rfl⟩

theorem default_compare_agree {f : Format} (a b : Bits f) (Q : Option Ordering → Prop) :
    (X64DefaultFloat.compare a b Q ↔ AArch64DefaultFloat.compare a b Q) ∧
    (AArch64DefaultFloat.compare a b Q ↔ RV64GCDefaultFloat.compare a b Q) := ⟨Iff.rfl, Iff.rfl⟩

theorem default_cmpPred_agree {f : Format} (p : CmpPred) (a b : Bits f) (Q : Bool → Prop) :
    (X64DefaultFloat.cmpPred p a b Q ↔ AArch64DefaultFloat.cmpPred p a b Q) ∧
    (AArch64DefaultFloat.cmpPred p a b Q ↔ RV64GCDefaultFloat.cmpPred p a b Q) := ⟨Iff.rfl, Iff.rfl⟩

theorem default_toIntTrunc_agree_inRange {f : Format} {w : Nat} {a : Bits f} {s : Bool} {q : Rat}
    (hv : a.val = .fin s q) (hr : InRange true w (ratTrunc q)) (Q : BitVec w → Prop) :
    (X64DefaultFloat.toIntTrunc w a Q ↔ AArch64DefaultFloat.fcvtzs w a Q) ∧
    (AArch64DefaultFloat.fcvtzs w a Q ↔ RV64GCDefaultFloat.toIntTrunc true w a Q) := by
  unfold X64DefaultFloat.toIntTrunc AArch64DefaultFloat.fcvtzs AArch64DefaultFloat.toFixed
    RV64GCDefaultFloat.toIntTrunc toIntCore
  simp only [hv, IntRoundMode]
  have hiff : ∀ (v : BitVec w),
      (∀ t, t = ratTrunc q → Q (if InRange true w t then BitVec.ofInt w t else v)) ↔
      Q (BitVec.ofInt w (ratTrunc q)) := fun _ =>
    ⟨fun h => by simpa [hr] using h (ratTrunc q) rfl, fun h t ht => by subst ht; simpa [hr] using h⟩
  exact ⟨(hiff _).trans (hiff _).symm, (hiff _).trans (hiff _).symm⟩

/-! ### 4.2 Five Sharp 3-Way Cross-Architecture Separation Witnesses -/

/-- Concrete `F32` test operands witnessing all 5 sharp architectural divergences. -/
abbrev f32PosZero : F32 := ⟨0x00000000#32⟩
abbrev f32NegZero : F32 := ⟨0x80000000#32⟩
abbrev f32One : F32 := ⟨0x3f800000#32⟩
abbrev f32PosInf : F32 := ⟨0x7f800000#32⟩
abbrev f32QNaN1 : F32 := ⟨0x7fc00001#32⟩
abbrev f32SNaN2 : F32 := ⟨0x7f800002#32⟩

private theorem bits_ne_of_raw_ne {f : Format} {a b : Bits f} (h : a.raw ≠ b.raw) : a ≠ b :=
  fun heq => h (congrArg Bits.raw heq)

private theorem f32PosZero_val : f32PosZero.val = .fin false 0 :=
  bits_val_zero Format.binary32 false

private theorem f32NegZero_val : f32NegZero.val = .fin true 0 :=
  bits_val_zero Format.binary32 true

private theorem f32PosInf_val : f32PosInf.val = .inf false :=
  bits_val_inf Format.binary32 false

private theorem f32QNaN1_isNaN : f32QNaN1.isNaN = true := rfl
private theorem f32SNaN2_isNaN : f32SNaN2.isNaN = true := rfl
private theorem f32One_isNaN : f32One.isNaN = false := rfl

private theorem f32QNaN1_val : f32QNaN1.val = .nan :=
  (bits_isNaN_iff_val_eq_nan f32QNaN1).mp f32QNaN1_isNaN

private theorem f32SNaN2_val : f32SNaN2.val = .nan :=
  (bits_isNaN_iff_val_eq_nan f32SNaN2).mp f32SNaN2_isNaN

private theorem f32One_val : f32One.val = .fin false 1 := by
  unfold Bits.val
  rw [show f32One.exp = 127#8 from rfl, show f32One.mant = 0#23 from rfl, show f32One.sign = false from rfl]
  simp only [show ((127#8 : BitVec 8) == -1#8) = false from rfl,
    show ((127#8 : BitVec 8) == 0#8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    Format.binary32, Format.exponentBias, BitVec.toNat_ofNat]
  have hmul := rat_pow2_mul 23 (-23 : Int)
  rw [show ((23 : Nat) : Int) + (-23 : Int) = 0 by omega] at hmul
  simpa using congrArg (Val.fin false) (by simpa using hmul : ((2 ^ 23 : Nat) : Rat) * (2 : Rat) ^ (-23 : Int) = 1)

/-- **Separation 1 (Default NaN Sign):** On invalid `0.0 / 0.0` (and universally on `defaultNaN`),
x86-64 produces negative indefinite QNaN (`0xffc00000`, `sign = true`), whereas AArch64 and
RV64GC produce positive canonical QNaN (`0x7fc00000`, `sign = false`). -/
theorem sep1_defaultNaN_sign_all_formats (f : Format) :
    (X64DefaultFloat.defaultNaN f).sign = true ∧
    (AArch64DefaultFloat.defaultNaN f).sign = false ∧
    (RV64GCDefaultFloat.canonicalQNaN f).sign = false ∧
    X64DefaultFloat.defaultNaN f ≠ AArch64DefaultFloat.defaultNaN f := by
  have hx := (defaultNaN_fields f true).1; have ha := (defaultNaN_fields f false).1
  exact ⟨hx, ha, ha, fun heq => by have := congrArg Bits.sign heq; rw [hx, ha] at this; cases this⟩

theorem sep1_defaultNaN_div_zero_zero :
    X64DefaultFloat.div f32PosZero f32PosZero (· = ⟨0xffc00000#32⟩) ∧
    AArch64DefaultFloat.fdiv f32PosZero f32PosZero (· = ⟨0x7fc00000#32⟩) ∧
    RV64GCDefaultFloat.fdiv f32PosZero f32PosZero (· = ⟨0x7fc00000#32⟩) ∧
    ¬ X64DefaultFloat.div f32PosZero f32PosZero (· = ⟨0x7fc00000#32⟩) ∧
    ¬ AArch64DefaultFloat.fdiv f32PosZero f32PosZero (· = ⟨0xffc00000#32⟩) ∧
    ¬ RV64GCDefaultFloat.fdiv f32PosZero f32PosZero (· = ⟨0xffc00000#32⟩) := by
  have hdiv : f32PosZero.val.div f32PosZero.val = .nan := by rw [f32PosZero_val]; simp [Val.div]
  have hne : (⟨0xffc00000#32⟩ : F32) ≠ ⟨0x7fc00000#32⟩ := bits_ne_of_raw_ne (by decide)
  unfold X64DefaultFloat.div X64DefaultFloat.withNaN X64DefaultFloat.realize
    AArch64DefaultFloat.fdiv AArch64DefaultFloat.withNaN AArch64DefaultFloat.realize
    RV64GCDefaultFloat.fdiv RV64GCDefaultFloat.realize
  rw [show X64DefaultFloat.propagateNaN [f32PosZero, f32PosZero] = none from rfl,
    show AArch64DefaultFloat.selectNaN [f32PosZero, f32PosZero] = none from rfl, hdiv]
  simp only [show X64DefaultFloat.defaultNaN Format.binary32 = ⟨0xffc00000#32⟩ from rfl,
    show AArch64DefaultFloat.defaultNaN Format.binary32 = ⟨0x7fc00000#32⟩ from rfl]
  exact ⟨rfl, rfl, rfl, hne, hne.symm, hne.symm⟩

/-- **Separation 2 (3-Way NaN Propagation):** On `qNaN(1) + sNaN(2)`, all three architectures
produce pairwise distinct quiet NaNs:
- x86-64 (first-NaN): `0x7fc00001`
- AArch64 (sNaN-first, quieted): `0x7fc00002`
- RV64GC (canonical): `0x7fc00000`. -/
theorem sep2_nan_propagation_3way :
    X64DefaultFloat.add f32QNaN1 f32SNaN2 (· = ⟨0x7fc00001#32⟩) ∧
    AArch64DefaultFloat.fadd f32QNaN1 f32SNaN2 (· = ⟨0x7fc00002#32⟩) ∧
    RV64GCDefaultFloat.fadd f32QNaN1 f32SNaN2 (· = ⟨0x7fc00000#32⟩) ∧
    (⟨0x7fc00001#32⟩ : F32) ≠ ⟨0x7fc00002#32⟩ ∧
    (⟨0x7fc00001#32⟩ : F32) ≠ ⟨0x7fc00000#32⟩ ∧
    (⟨0x7fc00002#32⟩ : F32) ≠ ⟨0x7fc00000#32⟩ := by
  unfold X64DefaultFloat.add X64DefaultFloat.withNaN AArch64DefaultFloat.fadd
    AArch64DefaultFloat.withNaN RV64GCDefaultFloat.fadd RV64GCDefaultFloat.realize
  rw [show X64DefaultFloat.propagateNaN [f32QNaN1, f32SNaN2] = some ⟨0x7fc00001#32⟩ from rfl,
    show AArch64DefaultFloat.selectNaN [f32QNaN1, f32SNaN2] = some ⟨0x7fc00002#32⟩ from rfl,
    show f32QNaN1.val.add f32SNaN2.val = .nan by rw [f32QNaN1_val, f32SNaN2_val]; rfl]
  exact ⟨rfl, rfl, rfl, bits_ne_of_raw_ne (by decide), bits_ne_of_raw_ne (by decide), bits_ne_of_raw_ne (by decide)⟩

/-- **Separation 3 (`fma(0, ∞, qNaN)` + `fma(1, 1, qNaN)`):**
- On `fma(0.0, +∞, qNaN(1))`: x86-64 propagates `qNaN(1)` (`0x7fc00001`), whereas AArch64
  overrides the quiet NaN with positive default NaN (`0x7fc00000`) and RV64GC returns canonical
  NaN (`0x7fc00000`).
- On `fma(1.0, 1.0, qNaN(1))`: x86-64 and AArch64 both propagate `qNaN(1)` (`0x7fc00001`),
  whereas RV64GC returns canonical NaN (`0x7fc00000`). -/
theorem sep3_fma_zero_inf_qnan :
    X64DefaultFloat.fma f32PosZero f32PosInf f32QNaN1 (· = ⟨0x7fc00001#32⟩) ∧
    AArch64DefaultFloat.fmadd f32PosZero f32PosInf f32QNaN1 (· = ⟨0x7fc00000#32⟩) ∧
    RV64GCDefaultFloat.fmadd f32PosZero f32PosInf f32QNaN1 (· = ⟨0x7fc00000#32⟩) ∧
    ¬ X64DefaultFloat.fma f32PosZero f32PosInf f32QNaN1 (· = ⟨0x7fc00000#32⟩) ∧
    ¬ AArch64DefaultFloat.fmadd f32PosZero f32PosInf f32QNaN1 (· = ⟨0x7fc00001#32⟩) ∧
    ¬ RV64GCDefaultFloat.fmadd f32PosZero f32PosInf f32QNaN1 (· = ⟨0x7fc00001#32⟩) := by
  have hne : (⟨0x7fc00001#32⟩ : F32) ≠ ⟨0x7fc00000#32⟩ := bits_ne_of_raw_ne (by decide)
  unfold X64DefaultFloat.fma X64DefaultFloat.withNaN
    AArch64DefaultFloat.fmadd RV64GCDefaultFloat.fmadd RV64GCDefaultFloat.realize
  rw [show (f32PosZero.val.mul f32PosInf.val).add f32QNaN1.val = .nan by
    rw [f32QNaN1_val]; cases f32PosZero.val.mul f32PosInf.val <;> rfl]
  simp [show X64DefaultFloat.propagateNaN [f32PosZero, f32PosInf, f32QNaN1] = some ⟨0x7fc00001#32⟩ from rfl,
    show AArch64DefaultFloat.selectNaN [f32QNaN1, f32PosZero, f32PosInf] = some ⟨0x7fc00001#32⟩ from rfl,
    show AArch64DefaultFloat.defaultNaN Format.binary32 = ⟨0x7fc00000#32⟩ from rfl,
    f32PosZero_val, f32PosInf_val, show f32QNaN1.isQNaN = true from rfl,
    show f32PosZero.isNaN = false from rfl, show f32PosInf.isNaN = false from rfl, hne, hne.symm]

theorem sep3b_fma_one_one_qnan :
    X64DefaultFloat.fma f32One f32One f32QNaN1 (· = ⟨0x7fc00001#32⟩) ∧
    AArch64DefaultFloat.fmadd f32One f32One f32QNaN1 (· = ⟨0x7fc00001#32⟩) ∧
    RV64GCDefaultFloat.fmadd f32One f32One f32QNaN1 (· = ⟨0x7fc00000#32⟩) ∧
    (⟨0x7fc00001#32⟩ : F32) ≠ ⟨0x7fc00000#32⟩ := by
  unfold X64DefaultFloat.fma X64DefaultFloat.withNaN
    AArch64DefaultFloat.fmadd RV64GCDefaultFloat.fmadd RV64GCDefaultFloat.realize
  rw [show (f32One.val.mul f32One.val).add f32QNaN1.val = .nan by
    rw [f32QNaN1_val]; cases f32One.val.mul f32One.val <;> rfl]
  have hne : (⟨0x7fc00001#32⟩ : F32) ≠ ⟨0x7fc00000#32⟩ := bits_ne_of_raw_ne (by decide)
  simp [show X64DefaultFloat.propagateNaN [f32One, f32One, f32QNaN1] = some ⟨0x7fc00001#32⟩ from rfl,
    show AArch64DefaultFloat.selectNaN [f32QNaN1, f32One, f32One] = some ⟨0x7fc00001#32⟩ from rfl,
    show RV64GCDefaultFloat.canonicalQNaN Format.binary32 = ⟨0x7fc00000#32⟩ from rfl, f32One_val, hne]

/-- **Separation 4 (`min` 3-Way Divergence):**
- On `(qNaN(1), sNaN(2))`, all three return pairwise distinct results:
  x86-64 returns unquieted second operand `sNaN(2)` (`0x7f800002`),
  AArch64 returns quieted `sNaN(2)` (`0x7fc00002`),
  RV64GC returns canonical `qNaN` (`0x7fc00000`).
- On `(1.0, qNaN(1))`, x86-64 and AArch64 return `qNaN(1)` while RV64GC returns `1.0`.
- On `(qNaN(1), 1.0)`, x86-64 and RV64GC return `1.0` while AArch64 returns `qNaN(1)`.
- On `(-0.0, +0.0)`, x86-64 returns `+0.0` while AArch64 and RV64GC return `-0.0`. -/
theorem sep4_min_3way_two_nans :
    X64DefaultFloat.min f32QNaN1 f32SNaN2 (· = ⟨0x7f800002#32⟩) ∧
    AArch64DefaultFloat.fmin f32QNaN1 f32SNaN2 (· = ⟨0x7fc00002#32⟩) ∧
    RV64GCDefaultFloat.fmin f32QNaN1 f32SNaN2 (· = ⟨0x7fc00000#32⟩) ∧
    (⟨0x7f800002#32⟩ : F32) ≠ ⟨0x7fc00002#32⟩ ∧
    (⟨0x7f800002#32⟩ : F32) ≠ ⟨0x7fc00000#32⟩ ∧
    (⟨0x7fc00002#32⟩ : F32) ≠ ⟨0x7fc00000#32⟩ := by
  unfold X64DefaultFloat.min X64DefaultFloat.minMax
    AArch64DefaultFloat.fmin AArch64DefaultFloat.minMax AArch64DefaultFloat.withNaN
    RV64GCDefaultFloat.fmin RV64GCDefaultFloat.minMax
  simp only [show f32QNaN1.val.cmp f32SNaN2.val = none by rw [f32QNaN1_val, f32SNaN2_val]; rfl,
    show AArch64DefaultFloat.selectNaN [f32QNaN1, f32SNaN2] = some ⟨0x7fc00002#32⟩ from rfl,
    f32QNaN1_isNaN, f32SNaN2_isNaN,
    show RV64GCDefaultFloat.canonicalQNaN Format.binary32 = ⟨0x7fc00000#32⟩ from rfl]
  exact ⟨rfl, trivial, by simp, bits_ne_of_raw_ne (by decide), bits_ne_of_raw_ne (by decide), bits_ne_of_raw_ne (by decide)⟩

theorem sep4b_min_one_qnan_and_zeros :
    (X64DefaultFloat.min f32One f32QNaN1 (· = f32QNaN1) ∧
     AArch64DefaultFloat.fmin f32One f32QNaN1 (· = f32QNaN1) ∧
     RV64GCDefaultFloat.fmin f32One f32QNaN1 (· = f32One)) ∧
    (X64DefaultFloat.min f32QNaN1 f32One (· = f32One) ∧
     AArch64DefaultFloat.fmin f32QNaN1 f32One (· = f32QNaN1) ∧
     RV64GCDefaultFloat.fmin f32QNaN1 f32One (· = f32One)) ∧
    (X64DefaultFloat.min f32NegZero f32PosZero (· = f32PosZero) ∧
     AArch64DefaultFloat.fmin f32NegZero f32PosZero (· = f32NegZero) ∧
     RV64GCDefaultFloat.fmin f32NegZero f32PosZero (· = f32NegZero)) ∧
    f32One ≠ f32QNaN1 ∧ f32PosZero ≠ f32NegZero := by
  have hcmp1 : f32One.val.cmp f32QNaN1.val = none := by rw [f32One_val, f32QNaN1_val]; rfl
  have hcmp2 : f32QNaN1.val.cmp f32One.val = none := by rw [f32One_val, f32QNaN1_val]; rfl
  have hcmp0 : f32NegZero.val.cmp f32PosZero.val = some .eq := by
    rw [f32NegZero_val, f32PosZero_val]; simp [Val.cmp]
  unfold X64DefaultFloat.min X64DefaultFloat.minMax
    AArch64DefaultFloat.fmin AArch64DefaultFloat.minMax AArch64DefaultFloat.withNaN
    RV64GCDefaultFloat.fmin RV64GCDefaultFloat.minMax
  refine ⟨⟨by simp [hcmp1], by simp [show AArch64DefaultFloat.selectNaN [f32One, f32QNaN1] = some f32QNaN1 from rfl],
      by simp [f32One_isNaN, f32QNaN1_isNaN]⟩,
    ⟨by simp [hcmp2], by simp [show AArch64DefaultFloat.selectNaN [f32QNaN1, f32One] = some f32QNaN1 from rfl],
      by simp [f32One_isNaN, f32QNaN1_isNaN]⟩,
    ⟨by simp [hcmp0], ?_, ?_⟩,
    bits_ne_of_raw_ne (by decide), bits_ne_of_raw_ne (by decide)⟩
  · rw [show AArch64DefaultFloat.selectNaN [f32NegZero, f32PosZero] = none from rfl]; dsimp only
    rw [hcmp0]; simp only [Bool.false_eq_true, ↓reduceIte, show (some Ordering.eq == some Ordering.lt) = false from rfl,
      f32PosZero_val, beq_self_eq_true, show f32NegZero.sign = true from rfl, show f32PosZero.sign = false from rfl, Bool.true_or]; rfl
  · rw [show f32NegZero.isNaN = false from rfl, show f32PosZero.isNaN = false from rfl]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rw [hcmp0, f32NegZero_val]
    simp only [beq_self_eq_true, ↓reduceIte, show f32NegZero.sign = true from rfl, show f32PosZero.sign = false from rfl, Bool.true_or]; rfl

/-- **Separation 5 (3-Way `toIntTrunc` on NaN: `INT_MIN` vs `0` vs `INT_MAX`):**
On any NaN input (and specifically `f32QNaN1` converting to signed 32-bit `BitVec 32`):
- x86-64 (`CVTTSS2SI`) returns `INT32_MIN` (`0x80000000#32`),
- AArch64 (`FCVTZS`) returns `0` (`0x00000000#32`),
- RV64GC (`FCVT.W.S`) returns `INT32_MAX` (`0x7fffffff#32`). -/
theorem sep5_toIntTrunc_nan_all_formats {f : Format} {a : Bits f} (ha : a.isNaN = true) (w : Nat) :
    X64DefaultFloat.toIntTrunc w a (· = BitVec.ofNat w (2 ^ (w - 1))) ∧
    AArch64DefaultFloat.fcvtzs w a (· = 0) ∧
    RV64GCDefaultFloat.toIntTrunc true w a (· = BitVec.ofNat w (2 ^ (w - 1) - 1)) := by
  unfold X64DefaultFloat.toIntTrunc X64DefaultFloat.intIndefinite
    AArch64DefaultFloat.fcvtzs AArch64DefaultFloat.toFixed AArch64DefaultFloat.saturate
    RV64GCDefaultFloat.toIntTrunc RV64GCDefaultFloat.saturate toIntCore
  simp [(bits_isNaN_iff_val_eq_nan a).mp ha, ha]

theorem sep5_toIntTrunc_nan_3way_i32 :
    X64DefaultFloat.toIntTrunc 32 f32QNaN1 (· = 0x80000000#32) ∧
    AArch64DefaultFloat.fcvtzs 32 f32QNaN1 (· = 0x00000000#32) ∧
    RV64GCDefaultFloat.toIntTrunc true 32 f32QNaN1 (· = 0x7fffffff#32) ∧
    (0x80000000#32 : BitVec 32) ≠ 0x00000000#32 ∧
    (0x80000000#32 : BitVec 32) ≠ 0x7fffffff#32 ∧
    (0x00000000#32 : BitVec 32) ≠ 0x7fffffff#32 := by
  obtain ⟨hx, ha, hr⟩ := sep5_toIntTrunc_nan_all_formats f32QNaN1_isNaN 32
  exact ⟨hx, ha, hr, by decide, by decide, by decide⟩

end ArchFloatLattice

end
