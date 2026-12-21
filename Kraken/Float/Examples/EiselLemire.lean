/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.RNEPortaFloat
public import Kraken.Float.ArchFloatCore

/-!
# Eisel–Lemire 128-Bit Fast-Path Decimal-to-Binary RNE Rounding

Proves bracket monotonicity (`rounds_of_bracket`), the Eisel–Lemire 128-bit fast path
(`eiselLemireFast?`, `eiselLemireFast_sound`, with `F32` witness `0.1f` = `0x3dcccccd`),
and necessity of RNE via a concrete `.rup` counterexample (`eiselLemire_rup_counterexample`).
-/

@[expose] public section

namespace Kraken.Float.Examples.EiselLemire

open NondetFloatCore Float.Model.UnpackedFloat
open RNEPortaFloat (Rounds Overflows halfMaxUlp signRNE)
open ArchFloatCore (RoundsMode OverflowsToInf SignExact)

/-! ## `Rat` Power & IEEE 754 Packing Helpers -/

private theorem two_pow_pos (n : Nat) : (0 : Rat) < (2 : Rat) ^ n := by
  induction n with
  | zero => decide
  | succ _ ih => rw [Rat.pow_succ]; exact Rat.mul_pos ih (by decide)

private theorem two_zpow_pos (e : Int) : (0 : Rat) < (2 : Rat) ^ e := by
  cases e with
  | ofNat n => exact Rat.zpow_natCast 2 n ▸ two_pow_pos n
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : Nat) : Int) by omega, Rat.zpow_neg, Rat.zpow_natCast]
    exact Rat.inv_pos.mpr (two_pow_pos (n + 1))

private theorem two_zpow_mono {a b : Int} (h : a ≤ b) : (2 : Rat) ^ a ≤ (2 : Rat) ^ b := by
  obtain ⟨k, rfl⟩ : ∃ k : Nat, b = a + k := ⟨(b - a).toNat, by omega⟩
  rw [Rat.zpow_add (by decide : (2 : Rat) ≠ 0), Rat.zpow_natCast]
  have h1 : (1 : Rat) ≤ (2 : Rat) ^ k := by
    induction k with
    | zero => decide
    | succ n ih =>
      rw [Rat.pow_succ]
      have := Rat.mul_le_mul_of_nonneg_left (by decide : (1 : Rat) ≤ 2)
        (Rat.le_of_lt (two_pow_pos n))
      grind
  have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (two_zpow_pos a)); grind

private theorem nat_two_pow_rat (k : Nat) : ((2 ^ k : Nat) : Rat) = (2 : Rat) ^ (k : Int) := by
  rw [Rat.zpow_natCast]
  induction k with
  | zero => decide
  | succ _ ih => rw [Nat.pow_succ, Rat.natCast_mul, Rat.pow_succ, ih]; rfl

private theorem two_pow_mul_zpow (k : Nat) (s : Int) :
    ((2 ^ k : Nat) : Rat) * (2 : Rat) ^ s = (2 : Rat) ^ (s + k) := by
  rw [nat_two_pow_rat, ← Rat.zpow_add (by decide : (2 : Rat) ≠ 0), Int.add_comm]

private theorem two_zpow_cancel (k : Nat) :
    ((2 ^ k : Nat) : Rat) * (2 : Rat) ^ (-(k : Int)) = 1 := by
  rw [two_pow_mul_zpow, show -(k : Int) + k = 0 by omega]; decide

private theorem two_zpow_sub_one_add (e : Int) :
    (2 : Rat) ^ (e - 1) + (2 : Rat) ^ (e - 1) = (2 : Rat) ^ e := by
  have h := two_pow_mul_zpow 1 (e - 1)
  rw [show e - 1 + (1 : Nat) = e by omega] at h
  change (2 : Rat) * (2 : Rat) ^ (e - 1) = (2 : Rat) ^ e at h; grind

private theorem succ_mul_zpow (m : Nat) (e : Int) :
    ((m + 1 : Nat) : Rat) * (2 : Rat) ^ e = (m : Rat) * (2 : Rat) ^ e + (2 : Rat) ^ e := by
  rw [Rat.natCast_add, Rat.add_mul]; change _ + (1 : Rat) * _ = _; rw [Rat.one_mul]

private theorem signRNE_pos {q : Rat} (hq : 0 < q) (zs : Option Bool) : signRNE q zs = false := by
  unfold signRNE; have h : ¬ (q < 0) := by grind
  simp [h, hq]

private theorem mul_zpow_le_maxFinite {f : Format} {k : Nat} {e : Int}
    (hk : k ≤ 2 ^ f.mantissaBits - 1) (he : e ≤ emax f - f.mantissaBitsWithoutImplicit) :
    (k : Rat) * (2 : Rat) ^ e ≤ maxFinite f :=
  Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hk) (Rat.le_of_lt (two_zpow_pos _)))
    (Rat.mul_le_mul_of_nonneg_left (two_zpow_mono he) Rat.natCast_nonneg)

private theorem not_overflows_of_lt {f : Format} {q : Rat}
    (hq : 0 < q) (hlt : q < maxFinite f + halfMaxUlp f) : ¬ Overflows f q := by
  unfold Overflows; simp only [Rat.abs]; split <;> grind

/-- Pack a positive normal IEEE 754 float from biased exponent `be` and fraction `frac`. -/
def mkPosNormal (f : Format) (be frac : Nat) : Bits f :=
  ⟨BitVec.ofNat f.numBits (be * 2 ^ f.mantissaBitsWithoutImplicit + frac)⟩

private theorem mkPosNormal_fields {f : Format} {be frac : Nat}
    (hbe : be < 2 ^ f.exponentBits) (hfrac : frac < 2 ^ f.mantissaBitsWithoutImplicit) :
    let b := mkPosNormal f be frac
    b.sign = false ∧ b.exp.toNat = be ∧ b.mant.toNat = frac := by
  have hlt : be * 2 ^ f.mantissaBitsWithoutImplicit + frac <
      2 ^ (f.exponentBits + f.mantissaBitsWithoutImplicit) := by
    rw [Nat.pow_add]
    have h1 := Nat.mul_le_mul_right (2 ^ f.mantissaBitsWithoutImplicit) hbe
    rw [Nat.succ_mul] at h1; omega
  have hnum : f.numBits = f.exponentBits + f.mantissaBitsWithoutImplicit + 1 := by
    unfold Float.Model.Format.numBits; omega
  have hmod : (be * 2 ^ f.mantissaBitsWithoutImplicit + frac) % 2 ^ f.numBits =
      be * 2 ^ f.mantissaBitsWithoutImplicit + frac :=
    Nat.mod_eq_of_lt (by rw [hnum, Nat.pow_succ]; omega)
  refine ⟨?_, ?_, ?_⟩
  · unfold mkPosNormal Bits.sign
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, hmod, decide_eq_false_iff_not,
      show f.numBits - 1 = f.exponentBits + f.mantissaBitsWithoutImplicit by omega]; omega
  · unfold mkPosNormal Bits.exp unpackExponent
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, hmod, Nat.shiftRight_eq_div_pow,
      Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hfrac, Nat.add_zero,
      Nat.mod_eq_of_lt hbe]
  · unfold mkPosNormal Bits.mant unpackMantissa
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, hmod, Nat.shiftRight_zero,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hfrac]

private theorem minExponent_eq (f : Format) :
    f.minExponent = 1 - (f.exponentBias : Int) - f.mantissaBitsWithoutImplicit := by
  unfold Float.Model.Format.minExponent Float.Model.Format.exponentBias
    Float.Model.Format.mantissaBits
  rw [Int.ofNat_sub Nat.one_le_two_pow, Int.natCast_pow]
  change 3 - (2 : Int) ^ (f.exponentBits - 1) - ((1 + f.mantissaBitsWithoutImplicit : Nat) : Int) =
    1 - ((2 : Int) ^ (f.exponentBits - 1) - 1) - f.mantissaBitsWithoutImplicit; omega

private theorem exponentBits_pos {f : Format} {e : Int}
    (heLo : f.minExponent ≤ e) (heHi : e + f.mantissaBitsWithoutImplicit ≤ emax f) :
    0 < f.exponentBits := by
  have hmin := minExponent_eq f; have hemax : emax f = f.exponentBias := rfl
  cases hb : f.exponentBits with
  | zero => simp [Float.Model.Format.exponentBias, hb] at hmin hemax heLo heHi; omega
  | succ _ => omega

private theorem toNat_neg_one {w : Nat} (hw : 2 ≤ 2 ^ w) : (-1#w).toNat = 2 ^ w - 1 := by
  rw [BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ w),
    Nat.mod_eq_of_lt (by omega)]

private theorem mkPosNormal_val {f : Format} {m : Nat} {e : Int}
    (hmLo : 2 ^ f.mantissaBitsWithoutImplicit ≤ m) (hmHi : m < 2 ^ f.mantissaBits)
    (heLo : f.minExponent ≤ e) (heHi : e + f.mantissaBitsWithoutImplicit ≤ emax f) :
    let be := (e + f.exponentBias + f.mantissaBitsWithoutImplicit).toNat
    let frac := m - 2 ^ f.mantissaBitsWithoutImplicit
    (mkPosNormal f be frac).val = .fin false ((m : Rat) * (2 : Rat) ^ e) := by
  intro be frac
  have hmb : f.mantissaBits = f.mantissaBitsWithoutImplicit + 1 := Nat.add_comm _ _
  have hfrac : frac < 2 ^ f.mantissaBitsWithoutImplicit := by rw [hmb, Nat.pow_succ] at hmHi; omega
  have hmin := minExponent_eq f; have hemax : emax f = f.exponentBias := rfl
  have heb := exponentBits_pos heLo heHi
  have hbias : 2 * f.exponentBias + 2 = 2 ^ f.exponentBits := by
    unfold Float.Model.Format.exponentBias
    cases hb : f.exponentBits with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.pow_succ]
      have := Nat.one_le_two_pow (n := k)
      omega
  have ⟨hs, he, hm⟩ := mkPosNormal_fields (f := f) (be := be) (frac := frac) (by omega) hfrac
  unfold Bits.val
  have hne_max : ((mkPosNormal f be frac).exp == -1#_) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have := congrArg BitVec.toNat h; rw [he, toNat_neg_one (by omega)] at this; omega
  have hne_zero : ((mkPosNormal f be frac).exp == 0#_) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have := congrArg BitVec.toNat h; rw [he, BitVec.toNat_ofNat, Nat.zero_mod] at this; omega
  rw [hne_max, hne_zero, hs, he, hm]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [show 2 ^ f.mantissaBitsWithoutImplicit + frac = m by omega,
    show (be : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit = e by omega]

private theorem mkPosInf_val {f : Format} (heb : 0 < f.exponentBits) :
    (mkPosNormal f (2 ^ f.exponentBits - 1) 0).val = .inf false := by
  have h2 : 2 ≤ 2 ^ f.exponentBits := by
    cases hb : f.exponentBits with
    | zero => omega
    | succ k => rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := k); omega
  have ⟨hs, he, hm⟩ := mkPosNormal_fields (f := f) (be := 2 ^ f.exponentBits - 1) (frac := 0)
    (by omega) (Nat.two_pow_pos _)
  unfold Bits.val
  have hexp : ((mkPosNormal f (2 ^ f.exponentBits - 1) 0).exp == -1#_) = true := by
    rw [beq_iff_eq]; exact BitVec.eq_of_toNat_eq (by rw [he, toNat_neg_one h2])
  have hmant : ((mkPosNormal f (2 ^ f.exponentBits - 1) 0).mant == 0#_) = true := by
    rw [beq_iff_eq]; exact BitVec.eq_of_toNat_eq (by rw [hm, BitVec.toNat_ofNat, Nat.zero_mod])
  rw [hexp, hmant, hs]; rfl

/-! ## 1. Bracket Monotonicity (`rounds_of_bracket`) -/

/-- Bracket monotonicity for RNE: if `0 < L ≤ q < U` and `L`, `U` round to `r`, so does `q`. -/
theorem rounds_of_bracket (f : Format) (L q U : Rat) (r : Bits f)
    (hLpos : 0 < L) (hLq : L ≤ q) (hqU : q < U)
    (hL : Rounds f L (some false) r) (hU : Rounds f U (some false) r) :
    Rounds f q (some false) r := by
  have hsignL := signRNE_pos hLpos (some false)
  have hsignq := signRNE_pos (by grind : 0 < q) (some false)
  unfold Rounds at hL hU ⊢
  cases hval : r.val with
  | nan => rw [hval] at hL; exact hL
  | inf s =>
    rw [hval] at hL hU; refine ⟨by rw [hL.1, hsignL, hsignq], ?_⟩
    unfold Overflows at hL ⊢; simp only [Rat.abs] at hL ⊢; split at hL <;> split <;> grind
  | fin s rv =>
    rw [hval] at hL hU; rcases hL with ⟨hsL, _, hnearL⟩; rcases hU with ⟨_, hnoU, hnearU⟩
    refine ⟨by rw [hsL, hsignL, hsignq], ?_, fun y hy => ?_⟩
    · intro hov; apply hnoU
      unfold Overflows at hov ⊢; simp only [Rat.abs] at hov ⊢; split at hov <;> split <;> grind
    · have hL' := hnearL y hy; have hU' := hnearU y hy
      simp only [Rat.abs] at hL' hU' ⊢
      refine ⟨?_, fun heq hne => ?_⟩
      · split <;> split <;> split at hL' <;> split at hL' <;>
          split at hU' <;> split at hU' <;> grind
      · split at heq <;> split at heq <;> split at hL' <;> split at hL' <;>
          split at hU' <;> split at hU' <;> grind

/-! ## 2. Grid Gap Lemma & Eisel–Lemire 128-Bit Fast Path -/

/-- No representable float lies strictly between `m * 2^e` and `(m + 1) * 2^e`. -/
theorem no_rep_between_mul_two_pow (f : Format) (m : Nat) (e : Int) (y : Rat)
    (hmLo : 2 ^ f.mantissaBitsWithoutImplicit ≤ m) (heLo : f.minExponent ≤ e)
    (hy : Representable f y) (hlo : (m : Rat) * (2 : Rat) ^ e < y) :
    ((m + 1 : Nat) : Rat) * (2 : Rat) ^ e ≤ y := by
  rcases hy with ⟨a, ha⟩; unfold Bits.toRat? at ha
  cases hv : a.val with
  | nan | inf _ => rw [hv] at ha; cases ha
  | fin _ _ =>
    rw [hv] at ha; cases ha; unfold Bits.val at hv
    split at hv
    · split at hv <;> cases hv
    · have hpos : (0 : Rat) < y := by
        have := Rat.mul_pos (Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hmLo))
          (two_zpow_pos e); grind
      cases hs : a.sign
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, Val.fin.injEq] at hv
        rcases hv with ⟨_, hyEq⟩; subst hyEq
        by_cases hsub : (a.exp == 0#f.exponentBits) = true
        · simp only [hsub, ↓reduceIte] at hlo ⊢
          have := Rat.mul_lt_mul_of_pos_right
            (Rat.natCast_lt_natCast.mpr (Nat.lt_of_lt_of_le a.mant.isLt hmLo))
            (two_zpow_pos f.minExponent)
          have := Rat.mul_le_mul_of_nonneg_left (two_zpow_mono heLo) (Rat.natCast_nonneg (a := m))
          grind
        · simp only [hsub, Bool.false_eq_true, ↓reduceIte] at hlo ⊢
          let n := 2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat
          let e' : Int := (a.exp.toNat : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit
          change (m : Rat) * (2 : Rat) ^ e < (n : Rat) * (2 : Rat) ^ e' at hlo
          change ((m + 1 : Nat) : Rat) * (2 : Rat) ^ e ≤ (n : Rat) * (2 : Rat) ^ e'
          by_cases hle : e ≤ e'
          · obtain ⟨k, hk⟩ : ∃ k : Nat, e' = e + k := ⟨(e' - e).toNat, by omega⟩
            rw [hk, Rat.zpow_add (by decide : (2 : Rat) ≠ 0), ← nat_two_pow_rat,
              Rat.mul_comm ((2 : Rat) ^ e), ← Rat.mul_assoc, ← Rat.natCast_mul] at hlo ⊢
            exact Rat.mul_le_mul_of_nonneg_right
              (Rat.natCast_le_natCast.mpr (Rat.natCast_lt_natCast.mp
                (Rat.lt_of_mul_lt_mul_right hlo (Rat.le_of_lt (two_zpow_pos e)))))
              (Rat.le_of_lt (two_zpow_pos e))
          · have hn_lt : n < 2 ^ (f.mantissaBitsWithoutImplicit + 1) := by
              rw [Nat.pow_succ]; have := a.mant.isLt; omega
            have := Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr hn_lt) (two_zpow_pos e')
            have := Rat.mul_le_mul_of_nonneg_left (two_zpow_mono (by omega : e' ≤ e - 1))
              (Rat.natCast_nonneg (a := 2 ^ (f.mantissaBitsWithoutImplicit + 1)))
            have : ((2 ^ (f.mantissaBitsWithoutImplicit + 1) : Nat) : Rat) * (2 : Rat) ^ (e - 1) =
                ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Rat) * (2 : Rat) ^ e := by
              rw [two_pow_mul_zpow, two_pow_mul_zpow]; congr 1; omega
            have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hmLo)
              (Rat.le_of_lt (two_zpow_pos e))
            grind
      · simp only [hs, ↓reduceIte, Val.fin.injEq] at hv; rcases hv with ⟨_, hyEq⟩; subst hyEq
        split at hpos
        · have := Rat.mul_nonneg (Rat.natCast_nonneg (a := a.mant.toNat))
            (Rat.le_of_lt (two_zpow_pos f.minExponent)); grind
        · have := Rat.mul_nonneg
            (Rat.natCast_nonneg (a := 2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat))
            (Rat.le_of_lt (two_zpow_pos
              ((a.exp.toNat : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit))); grind

private theorem rounds_of_gap {f : Format} {m : Nat} {e : Int} {q rv : Rat} {r : Bits f}
    (hmLo : 2 ^ f.mantissaBitsWithoutImplicit ≤ m) (heLo : f.minExponent ≤ e)
    (hrVal : r.val = .fin false rv) (hqPos : 0 < q) (hNoOv : ¬ Overflows f q)
    (hrv : (rv = (m : Rat) * (2 : Rat) ^ e ∧ (m : Rat) * (2 : Rat) ^ e ≤ q ∧
              q < (m : Rat) * (2 : Rat) ^ e + (2 : Rat) ^ (e - 1)) ∨
           (rv = ((m + 1 : Nat) : Rat) * (2 : Rat) ^ e ∧
              (m : Rat) * (2 : Rat) ^ e + (2 : Rat) ^ (e - 1) < q ∧
              q < ((m + 1 : Nat) : Rat) * (2 : Rat) ^ e)) :
    Rounds f q (some false) r := by
  unfold Rounds; rw [hrVal]
  refine ⟨(signRNE_pos hqPos _).symm, hNoOv, fun y hy => ?_⟩
  have hgap : y ≤ (m : Rat) * (2 : Rat) ^ e ∨ ((m + 1 : Nat) : Rat) * (2 : Rat) ^ e ≤ y := by
    by_cases hgt : (m : Rat) * (2 : Rat) ^ e < y
    · exact Or.inr (no_rep_between_mul_two_pow f m e y hmLo heLo hy hgt)
    · exact Or.inl (by grind)
  have := two_zpow_sub_one_add e; have := succ_mul_zpow m e
  simp only [Rat.abs]; split <;> split <;> grind

private theorem div_mod_add_rat (P d sh : Nat) (s : Int) :
    ((P + d : Nat) : Rat) * (2 : Rat) ^ s =
      ((P / 2 ^ sh : Nat) : Rat) * (2 : Rat) ^ (s + sh) +
      ((P % 2 ^ sh + d : Nat) : Rat) * (2 : Rat) ^ s := by
  have hdm : P + d = (P / 2 ^ sh) * 2 ^ sh + (P % 2 ^ sh + d) := by
    have := Nat.div_add_mod P (2 ^ sh); rw [Nat.mul_comm] at this; omega
  calc ((P + d : Nat) : Rat) * (2 : Rat) ^ s
      = (((P / 2 ^ sh) * 2 ^ sh + (P % 2 ^ sh + d) : Nat) : Rat) * (2 : Rat) ^ s := by rw [← hdm]
    _ = ((P / 2 ^ sh : Nat) : Rat) * (2 : Rat) ^ (s + sh) +
        ((P % 2 ^ sh + d : Nat) : Rat) * (2 : Rat) ^ s := by
      rw [Rat.natCast_add, Rat.add_mul, Rat.natCast_mul, Rat.mul_assoc, two_pow_mul_zpow]

private theorem mantissaBits_sub_one (f : Format) :
    f.mantissaBits - 1 = f.mantissaBitsWithoutImplicit := by
  change 1 + f.mantissaBitsWithoutImplicit - 1 = _; omega

/-- Eisel–Lemire below-midpoint guard (`P_lo + d < 2^(sh - 1)`). -/
theorem eiselLemire_below_midpoint (f : Format) (d c128 : Nat) (s : Int) (sh : Nat) (q : Rat)
    (hsh : 2 ≤ sh)
    (hmLo : 2 ^ (f.mantissaBits - 1) ≤ (d * c128) / 2 ^ sh)
    (hmHi : (d * c128) / 2 ^ sh < 2 ^ f.mantissaBits)
    (heLo : f.minExponent ≤ s + sh)
    (heHi : s + sh + f.mantissaBitsWithoutImplicit ≤ emax f)
    (hguard : (d * c128) % 2 ^ sh + d < 2 ^ (sh - 1))
    (hqLo : ((d * c128 : Nat) : Rat) * (2 : Rat) ^ s ≤ q)
    (hqHi : q < ((d * c128 + d : Nat) : Rat) * (2 : Rat) ^ s) :
    let m := (d * c128) / 2 ^ sh
    let be := (s + sh + f.exponentBias + f.mantissaBitsWithoutImplicit).toNat
    let frac := m - 2 ^ f.mantissaBitsWithoutImplicit
    Rounds f q (some false) (mkPosNormal f be frac) := by
  let P := d * c128; let m := P / 2 ^ sh; let e : Int := s + sh
  have hmLo' : 2 ^ f.mantissaBitsWithoutImplicit ≤ m := mantissaBits_sub_one f ▸ hmLo
  have hmHi' : m < 2 ^ f.mantissaBits := hmHi
  have hP := div_mod_add_rat P 0 sh s; simp only [Nat.add_zero] at hP
  have hPd := div_mod_add_rat P d sh s
  have hlo' : (m : Rat) * (2 : Rat) ^ e ≤ q := by
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P % 2 ^ sh)) (Rat.le_of_lt (two_zpow_pos s))
    grind
  have hhi' : q < (m : Rat) * (2 : Rat) ^ e + (2 : Rat) ^ (e - 1) := by
    have h1 := Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr hguard) (two_zpow_pos s)
    rw [two_pow_mul_zpow, show s + (sh - 1 : Nat) = e - 1 by omega] at h1; grind
  have hqPos : 0 < q := by
    have := Rat.mul_pos (Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hmLo'))
      (two_zpow_pos e); grind
  have hNoOv : ¬ Overflows f q := by
    have := mul_zpow_le_maxFinite (f := f) (k := m) (e := e) (by omega) (by omega)
    have : (2 : Rat) ^ (e - 1) ≤ halfMaxUlp f := two_zpow_mono (by omega)
    exact not_overflows_of_lt hqPos (by grind)
  exact rounds_of_gap hmLo' heLo (mkPosNormal_val hmLo' hmHi' heLo heHi) hqPos hNoOv
    (Or.inl ⟨rfl, hlo', hhi'⟩)

/-- Encode `(m + 1) * 2^e` as `Bits f` (handling carry `m + 1 = 2^mantissaBits` and `+∞`). -/
def encodeSucc (f : Format) (m : Nat) (e : Int) : Bits f :=
  if m + 1 < 2 ^ f.mantissaBits then
    let be := (e + f.exponentBias + f.mantissaBitsWithoutImplicit).toNat
    let frac := (m + 1) - 2 ^ f.mantissaBitsWithoutImplicit
    mkPosNormal f be frac
  else if e + 1 + f.mantissaBitsWithoutImplicit ≤ emax f then
    let be := (e + 1 + f.exponentBias + f.mantissaBitsWithoutImplicit).toNat
    mkPosNormal f be 0
  else
    mkPosNormal f (2 ^ f.exponentBits - 1) 0

/-- Eisel–Lemire above-midpoint guard (`2^(sh - 1) < P_lo ∧ P_lo + d < 2^sh`), including carry. -/
theorem eiselLemire_above_midpoint (f : Format) (d c128 : Nat) (s : Int) (sh : Nat) (q : Rat)
    (hsh : 2 ≤ sh)
    (hmLo : 2 ^ (f.mantissaBits - 1) ≤ (d * c128) / 2 ^ sh)
    (hmHi : (d * c128) / 2 ^ sh < 2 ^ f.mantissaBits)
    (heLo : f.minExponent ≤ s + sh)
    (heHi : s + sh + f.mantissaBitsWithoutImplicit ≤ emax f)
    (hguardLo : 2 ^ (sh - 1) < (d * c128) % 2 ^ sh)
    (hguardHi : (d * c128) % 2 ^ sh + d < 2 ^ sh)
    (hqLo : ((d * c128 : Nat) : Rat) * (2 : Rat) ^ s ≤ q)
    (hqHi : q < ((d * c128 + d : Nat) : Rat) * (2 : Rat) ^ s) :
    Rounds f q (some false) (encodeSucc f ((d * c128) / 2 ^ sh) (s + sh)) := by
  let P := d * c128; let m := P / 2 ^ sh; let e : Int := s + sh
  have hmb : f.mantissaBits = f.mantissaBitsWithoutImplicit + 1 := Nat.add_comm _ _
  have hmLo' : 2 ^ f.mantissaBitsWithoutImplicit ≤ m := mantissaBits_sub_one f ▸ hmLo
  have hmHi' : m < 2 ^ f.mantissaBits := hmHi
  have heHi' : e + f.mantissaBitsWithoutImplicit ≤ emax f := heHi
  have hP := div_mod_add_rat P 0 sh s; simp only [Nat.add_zero] at hP
  have hPd := div_mod_add_rat P d sh s
  have hlo' : (m : Rat) * (2 : Rat) ^ e + (2 : Rat) ^ (e - 1) < q := by
    have h1 := Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr hguardLo) (two_zpow_pos s)
    rw [two_pow_mul_zpow, show s + (sh - 1 : Nat) = e - 1 by omega] at h1; grind
  have hhi' : q < ((m + 1 : Nat) : Rat) * (2 : Rat) ^ e := by
    have h1 := Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr hguardHi) (two_zpow_pos s)
    rw [two_pow_mul_zpow] at h1; have := succ_mul_zpow m e; grind
  have hqPos : 0 < q := by
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := m)) (Rat.le_of_lt (two_zpow_pos e))
    have := two_zpow_pos (e - 1); grind
  have hhalfPos : (0 : Rat) < halfMaxUlp f := two_zpow_pos _
  unfold encodeSucc; split
  · rename_i hm1; have hm1' : m + 1 < 2 ^ f.mantissaBits := hm1
    have := mul_zpow_le_maxFinite (f := f) (k := m + 1) (e := e) (by omega) (by omega)
    exact rounds_of_gap hmLo' heLo
      (mkPosNormal_val (Nat.le_trans hmLo' (Nat.le_succ m)) hm1' heLo heHi')
      hqPos (not_overflows_of_lt hqPos (by grind)) (Or.inr ⟨rfl, hlo', hhi'⟩)
  · rename_i hnot_lt
    have hmEq : m + 1 = 2 ^ f.mantissaBits := by
      have : ¬ (m + 1 < 2 ^ f.mantissaBits) := hnot_lt; omega
    split
    · rename_i he1; have he1' : e + 1 + f.mantissaBitsWithoutImplicit ≤ emax f := he1
      have hmb_lt : 2 ^ f.mantissaBitsWithoutImplicit < 2 ^ f.mantissaBits := by
        rw [hmb, Nat.pow_succ]; have := Nat.two_pow_pos f.mantissaBitsWithoutImplicit; omega
      have hval' := mkPosNormal_val (f := f) (m := 2 ^ f.mantissaBitsWithoutImplicit) (e := e + 1)
        (Nat.le_refl _) hmb_lt (by omega) he1'
      simp only [Nat.sub_self] at hval'
      have heq_val : ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Rat) * (2 : Rat) ^ (e + 1) =
          ((m + 1 : Nat) : Rat) * (2 : Rat) ^ e := by
        rw [hmEq, two_pow_mul_zpow, two_pow_mul_zpow]; congr 1; omega
      have := mul_zpow_le_maxFinite (f := f) (k := 2 ^ f.mantissaBitsWithoutImplicit)
        (e := e + 1) (by omega) (by omega)
      exact rounds_of_gap hmLo' heLo (heq_val ▸ hval') hqPos
        (not_overflows_of_lt hqPos (by grind)) (Or.inr ⟨rfl, hlo', hhi'⟩)
    · rename_i hnot_e1
      have heEq : e = emax f - f.mantissaBitsWithoutImplicit := by
        have : ¬ (e + 1 + f.mantissaBitsWithoutImplicit ≤ emax f) := hnot_e1; omega
      have hmVal : m = 2 ^ f.mantissaBits - 1 := by
        have := Nat.one_le_two_pow (n := f.mantissaBits); omega
      unfold Rounds; rw [mkPosInf_val (exponentBits_pos heLo heHi')]
      refine ⟨(signRNE_pos hqPos _).symm, ?_⟩
      unfold Overflows maxFinite halfMaxUlp
      simp only [Rat.abs]
      rw [← hmVal, ← heEq]
      split <;> grind

/-- Computable Eisel–Lemire 128-bit fast-path rounding function. -/
def eiselLemireFast? (f : Format) (d c128 : Nat) (s : Int) (sh : Nat) : Option (Bits f) :=
  let P := d * c128
  let m := P / 2 ^ sh
  let P_lo := P % 2 ^ sh
  let half := 2 ^ (sh - 1)
  let e := s + sh
  if decide (2 ≤ sh ∧ 2 ^ (f.mantissaBits - 1) ≤ m ∧ m < 2 ^ f.mantissaBits ∧
      f.minExponent ≤ e ∧ e + f.mantissaBitsWithoutImplicit ≤ emax f) then
    if decide (P_lo + d < half) then
      let be := (e + f.exponentBias + f.mantissaBitsWithoutImplicit).toNat
      let frac := m - 2 ^ f.mantissaBitsWithoutImplicit
      some (mkPosNormal f be frac)
    else if decide (half < P_lo ∧ P_lo + d < 2 ^ sh) then
      some (encodeSucc f m e)
    else
      none
  else
    none

/-- Soundness of `eiselLemireFast?` against `RNEPortaFloat.Rounds`. -/
theorem eiselLemireFast_sound (f : Format) (d c128 : Nat) (s : Int) (sh : Nat) (p10 : Rat)
    (r : Bits f) (hd : 0 < d) (hpLo : (c128 : Rat) * (2 : Rat) ^ s ≤ p10)
    (hpHi : p10 < ((c128 + 1 : Nat) : Rat) * (2 : Rat) ^ s)
    (hfast : eiselLemireFast? f d c128 s sh = some r) :
    Rounds f ((d : Rat) * p10) (some false) r := by
  have hdPos : (0 : Rat) < (d : Rat) := Rat.natCast_pos.mpr hd
  have hqLo : ((d * c128 : Nat) : Rat) * (2 : Rat) ^ s ≤ (d : Rat) * p10 := by
    rw [Rat.natCast_mul, Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_left hpLo (Rat.le_of_lt hdPos)
  have hqHi : (d : Rat) * p10 < ((d * c128 + d : Nat) : Rat) * (2 : Rat) ^ s := by
    have hmul : (d : Rat) * (((c128 + 1 : Nat) : Rat) * (2 : Rat) ^ s) =
        ((d * c128 + d : Nat) : Rat) * (2 : Rat) ^ s := by
      rw [← Rat.mul_assoc, ← Rat.natCast_mul, Nat.mul_add, Nat.mul_one]
    exact hmul ▸ Rat.mul_lt_mul_of_pos_left hpHi hdPos
  unfold eiselLemireFast? at hfast; simp only [] at hfast
  split at hfast
  · rename_i hcond; rw [decide_eq_true_eq] at hcond
    rcases hcond with ⟨hsh, hmLo, hmHi, heLo, heHi⟩
    split at hfast
    · rename_i hbelow; rw [decide_eq_true_eq] at hbelow; cases hfast
      exact eiselLemire_below_midpoint f d c128 s sh _ hsh hmLo hmHi heLo heHi hbelow hqLo hqHi
    · split at hfast
      · rename_i habove; rw [decide_eq_true_eq] at habove; cases hfast
        exact eiselLemire_above_midpoint f d c128 s sh _ hsh hmLo hmHi heLo heHi
          habove.1 habove.2 hqLo hqHi
      · cases hfast
  · cases hfast

/-- Concrete `F32` witness: `0.1f` (`1 * 10^(-1)`) via `c128 = ⌊2^131 / 10⌋` yields `0x3dcccccd`. -/
theorem eiselLemireFast_f32_point_one :
    eiselLemireFast? Float.Model.Format.binary32 1 0xcccccccccccccccccccccccccccccccc (-131) 104 =
      some ⟨0x3dcccccd#32⟩ := by
  decide

/-- Soundness instantiated on `0.1f`: `1 * (1 / 10)` rounds under RNE to `0x3dcccccd`. -/
theorem eiselLemire_f32_point_one_rounds :
    Rounds Float.Model.Format.binary32 ((1 : Rat) * (1 / 10 : Rat)) (some false)
      ⟨0x3dcccccd#32⟩ := by
  have hpPos := two_zpow_pos (-131)
  have h131 := two_zpow_cancel 131
  refine eiselLemireFast_sound _ 1 0xcccccccccccccccccccccccccccccccc (-131) 104 (1 / 10 : Rat) _
    (by decide) ?_ ?_ eiselLemireFast_f32_point_one
  · have h := Rat.natCast_le_natCast.mpr
      (by decide : 10 * 0xcccccccccccccccccccccccccccccccc ≤ 2 ^ 131)
    rw [Rat.natCast_mul] at h
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hpPos)
    grind
  · have h := Rat.natCast_lt_natCast.mpr
      (by decide : 2 ^ 131 < 10 * (0xcccccccccccccccccccccccccccccccc + 1))
    rw [Rat.natCast_mul] at h
    have := Rat.mul_lt_mul_of_pos_right h hpPos
    grind

/-! ## 3. Necessity of RNE: Concrete `.rup` Separation Counterexample -/

/-- Necessity of RNE: below-midpoint guard (`P_lo = 0`, `d = 1`, `half = 2`) fails under `.rup`. -/
theorem eiselLemire_rup_counterexample :
    let f := Float.Model.Format.binary32
    let d : Nat := 1
    let c128 : Nat := 2 ^ 25
    let s : Int := -25
    let sh : Nat := 2
    let P := d * c128
    let q0 : Rat := (P : Rat) * (2 : Rat) ^ s
    let q1 : Rat := ((P : Rat) + 1 / 2) * (2 : Rat) ^ s
    let r0 : F32 := mkPosNormal f 127 0
    let r1 : F32 := mkPosNormal f 127 1
    (P % 2 ^ sh + d < 2 ^ (sh - 1)) ∧
    (q0 < q1 ∧ q1 < ((P + d : Nat) : Rat) * (2 : Rat) ^ s) ∧
    RoundsMode f .rup q0 (some false) r0 ∧
    RoundsMode f .rup q1 (some false) r1 ∧
    ¬ RoundsMode f .rup q1 (some false) r0 ∧
    r0 ≠ r1 := by
  intro f d c128 s sh P q0 q1 r0 r1
  have hbe : ((-23 : Int) + f.exponentBias + f.mantissaBitsWithoutImplicit).toNat = 127 := by decide
  have hval : ∀ (m : Nat) fr, 2 ^ f.mantissaBitsWithoutImplicit ≤ m → m < 2 ^ f.mantissaBits →
      m - 2 ^ f.mantissaBitsWithoutImplicit = fr →
      (mkPosNormal f 127 fr).val = .fin false ((m : Rat) * (2 : Rat) ^ (-23 : Int)) := by
    intro m fr h1 h2 hfr
    have h := mkPosNormal_val (f := f) (m := m) (e := -23) h1 h2 (by decide) (by decide)
    simpa only [hbe, hfr] using h
  have hr0Val := hval (2 ^ 23) 0 (by decide) (by decide) (by decide)
  have hr1Val := hval (2 ^ 23 + 1) 1 (by decide) (by decide) (by decide)
  have hpow25 : ((2 ^ 25 : Nat) : Rat) * (2 : Rat) ^ (-25 : Int) = 1 := two_zpow_cancel 25
  have hpow23 : ((2 ^ 23 : Nat) : Rat) * (2 : Rat) ^ (-23 : Int) = 1 := two_zpow_cancel 23
  have hsPos := two_zpow_pos (-25)
  have hq0_eq : q0 = 1 := by simpa [q0, P, d, c128, s] using hpow25
  have hq1_eq : q1 = 1 + (1 / 2 : Rat) * (2 : Rat) ^ (-25 : Int) := by
    simp only [q1, P, d, c128, s, Nat.one_mul, Rat.add_mul, hpow25]
  have hhi : ((P + d : Nat) : Rat) * (2 : Rat) ^ s = 1 + (2 : Rat) ^ (-25 : Int) := by
    have h := succ_mul_zpow (2 ^ 25) (-25); rw [hpow25] at h; simpa [P, d, c128, s] using h
  have hsucc23 : ((2 ^ 23 + 1 : Nat) : Rat) * (2 : Rat) ^ (-23 : Int) =
      1 + (2 : Rat) ^ (-23 : Int) := by
    rw [succ_mul_zpow, hpow23]
  have hstep : (2 : Rat) ^ (-25 : Int) ≤ (2 : Rat) ^ (-23 : Int) := two_zpow_mono (by omega)
  have hle1 : (2 : Rat) ^ (-25 : Int) ≤ 1 :=
    (show (1 : Rat) = (2 : Rat) ^ (0 : Int) by decide) ▸ two_zpow_mono (by omega)
  have hmax : (2 : Rat) ≤ maxFinite f := by
    have h := mul_zpow_le_maxFinite (f := f) (k := 2) (e := 0) (by decide) (by decide)
    rw [show (2 : Rat) ^ (0 : Int) = 1 by decide] at h; grind
  have hsign : ∀ {q : Rat}, 0 < q → SignExact .rup q (some false) false := fun {q} hq => by
    unfold SignExact; have h1 : ¬ (q < 0) := by grind
    simp [h1, hq]
  refine ⟨by decide, ⟨by grind, by grind⟩, ?_, ?_, ?_, by decide⟩
  · unfold RoundsMode OverflowsToInf; rw [hr0Val, hpow23]
    exact ⟨hsign (by grind), by grind, by grind, fun _ _ hle => by grind⟩
  · unfold RoundsMode OverflowsToInf; rw [hr1Val]
    exact ⟨hsign (by grind), by grind, by grind, fun y hy hq1y =>
      no_rep_between_mul_two_pow f (2 ^ 23) (-23) y (by decide) (by decide) hy (by grind)⟩
  · intro h; unfold RoundsMode at h; rw [hr0Val, hpow23] at h; grind

end Kraken.Float.Examples.EiselLemire

end
