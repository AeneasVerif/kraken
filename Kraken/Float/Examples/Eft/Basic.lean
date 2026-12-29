/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.NondetFloat.Lemmas
public import Kraken.Float.NondetNormalFloat.Lemmas
public import Kraken.Float.WPTactic

@[expose] public section

/-!
# Eft.Basic: IEEE 754 Grid Theory, ULP Bracketing, `NearestRounds`, & Sterbenz's Lemma

Shared foundations for Error-Free Transformations (EFTs) and precision-extension primitives over
`NondetFloat` (all 6 rounding modes, gradual underflow) and `NondetNormalFloat` (all 6 rounding
modes, flush-oblivious).
-/

namespace Eft

open Float.Model UnpackedFloat
open NondetFloatCore hiding Format

/-! ## Format Constants & Power-of-Two Arithmetic -/

def eps (f : Format) : Rat := (2 : Rat) ^ (-(f.mantissaBitsWithoutImplicit : Int))
def u (f : Format) : Rat := (2 : Rat) ^ (-(f.mantissaBits : Int))
def eta (f : Format) : Rat := (2 : Rat) ^ f.minExponent
def maxUlp (f : Format) : Rat := (2 : Rat) ^ (emax f - (f.mantissaBitsWithoutImplicit : Int))

theorem zpow_pos (e : Int) : (0 : Rat) < (2 : Rat) ^ e := Rat.zpow_pos (by decide)
theorem zpow_nonneg (e : Int) : (0 : Rat) ≤ (2 : Rat) ^ e := Rat.le_of_lt (zpow_pos e)
theorem zpow_ne_zero (e : Int) : (2 : Rat) ^ e ≠ 0 := Rat.ne_of_gt (zpow_pos e)

theorem zpow_mono {e1 e2 : Int} (h : e1 ≤ e2) : (2 : Rat) ^ e1 ≤ (2 : Rat) ^ e2 := by
  let k := (e2 - e1).toNat
  rw [show e2 = e1 + k by omega, Rat.zpow_add (by decide)]
  simpa [Rat.zpow_natCast] using Rat.mul_le_mul_of_nonneg_left
    (Rat.natCast_le_natCast.mpr (Nat.one_le_two_pow (n := k))) (zpow_nonneg e1)

theorem zpow_strictMono {e1 e2 : Int} (h : e1 < e2) : (2 : Rat) ^ e1 < (2 : Rat) ^ e2 := by
  have := Rat.mul_lt_mul_of_pos_left (by decide : (1 : Rat) < 2) (zpow_pos e1)
  have := zpow_mono (show e1 + 1 ≤ e2 by omega)
  have : (2 : Rat) ^ e1 * 2 = (2 : Rat) ^ (e1 + 1) := by rw [Rat.zpow_add (by decide), Rat.zpow_one]
  grind

theorem zpow_le_zpow_iff {e1 e2 : Int} : (2 : Rat) ^ e1 ≤ (2 : Rat) ^ e2 ↔ e1 ≤ e2 :=
  ⟨fun h => Classical.byContradiction fun hlt => by
    have := zpow_strictMono (show e2 < e1 by omega); grind, zpow_mono⟩

theorem zpow_lt_zpow_iff {e1 e2 : Int} : (2 : Rat) ^ e1 < (2 : Rat) ^ e2 ↔ e1 < e2 :=
  ⟨fun h => Classical.byContradiction fun hle => by
    have := zpow_mono (show e2 ≤ e1 by omega); grind, zpow_strictMono⟩

theorem nat_two_pow_eq_zpow (n : Nat) : ((2 ^ n : Nat) : Rat) = (2 : Rat) ^ (n : Int) := by
  simp [Rat.zpow_natCast]

theorem zpow_add_two (e1 e2 : Int) : (2 : Rat) ^ (e1 + e2) = (2 : Rat) ^ e1 * (2 : Rat) ^ e2 :=
  Rat.zpow_add (by decide) e1 e2

theorem zpow_sub_two (e1 e2 : Int) : (2 : Rat) ^ (e1 - e2) = (2 : Rat) ^ e1 / (2 : Rat) ^ e2 := by
  rw [show e1 - e2 = e1 + -e2 by omega, zpow_add_two, Rat.zpow_neg, Rat.div_def]

theorem two_mul_zpow_sub_one (e : Int) : 2 * (2 : Rat) ^ (e - 1) = (2 : Rat) ^ e := by
  have h := zpow_add_two 1 (e - 1); rw [Rat.zpow_one, show 1 + (e - 1) = e by omega] at h; exact h.symm

private theorem two_pow_mantissaBits (f : Format) :
    2 ^ f.mantissaBits = 2 * 2 ^ f.mantissaBitsWithoutImplicit := by
  rw [Format.mantissaBits, Nat.pow_add, Nat.pow_one]

private theorem bias_gt_zero (f : Format) :
    1 ≤ f.exponentBias ∧ 2 ^ f.exponentBits = 2 * (f.exponentBias + 1) := by
  have := f.he; have := Nat.one_lt_two_pow (n := f.exponentBits - 1) (by omega)
  have : 2 ^ f.exponentBits = 2 * 2 ^ (f.exponentBits - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  unfold Format.exponentBias; omega

theorem minExponent_eq (f : Format) :
    f.minExponent = emin f - (f.mantissaBitsWithoutImplicit : Int) := by
  unfold Format.minExponent Format.mantissaBits emin Format.exponentBias
  have : (2 : Int) ^ (f.exponentBits - 1) = ((2 ^ (f.exponentBits - 1) : Nat) : Int) := by simp
  have := Nat.one_lt_two_pow (n := f.exponentBits - 1) (by have := f.he; omega)
  omega

theorem emin_le_emax (f : Format) : emin f ≤ emax f := by
  have := (bias_gt_zero f).1; unfold emin emax; omega

theorem minExponent_le_maxUlpExp (f : Format) :
    f.minExponent ≤ emax f - (f.mantissaBitsWithoutImplicit : Int) := by
  rw [minExponent_eq]; have := emin_le_emax f; omega

theorem eps_pos (f : Format) : 0 < eps f := zpow_pos _
theorem u_pos (f : Format) : 0 < u f := zpow_pos _
theorem eta_pos (f : Format) : 0 < eta f := zpow_pos _
theorem maxUlp_pos (f : Format) : 0 < maxUlp f := zpow_pos _
theorem minNormal_pos (f : Format) : 0 < minNormal f := zpow_pos _

theorem eps_eq_two_mul_u (f : Format) : eps f = 2 * u f := by
  rw [eps, u, show -(f.mantissaBitsWithoutImplicit : Int) = 1 + -(f.mantissaBits : Int) by
    unfold Format.mantissaBits; omega, zpow_add_two, Rat.zpow_one]

theorem eps_le_half (f : Format) : eps f ≤ (1 : Rat) / 2 := by
  have h1 := zpow_mono (e1 := -(f.mantissaBitsWithoutImplicit : Int)) (e2 := -1) (by have := f.hm; omega)
  rwa [show (2 : Rat) ^ (-1 : Int) = (1 : Rat) / 2 by
    rw [show (-1 : Int) = -(1 : Int) from rfl, Rat.zpow_neg, Rat.zpow_one, Rat.div_def, Rat.one_mul]] at h1

theorem u_le_quarter (f : Format) : u f ≤ (1 : Rat) / 4 := by
  have := eps_eq_two_mul_u f; have := eps_le_half f; grind

theorem eta_mul_two_pow_m (f : Format) :
    eta f * ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Rat) = minNormal f := by
  rw [eta, minNormal, nat_two_pow_eq_zpow, ← zpow_add_two, minExponent_eq]; congr 1; omega

theorem maxFinite_lt_zpow (f : Format) : maxFinite f < (2 : Rat) ^ (emax f + 1) := by
  have := Nat.one_le_two_pow (n := f.mantissaBits)
  have h1 := Rat.mul_lt_mul_of_pos_right
    (Rat.natCast_lt_natCast.mpr (show 2 ^ f.mantissaBits - 1 < 2 ^ f.mantissaBits by omega))
    (zpow_pos (emax f - f.mantissaBitsWithoutImplicit))
  rw [nat_two_pow_eq_zpow, ← zpow_add_two] at h1
  simpa [maxFinite, show (f.mantissaBits : Int) + (emax f - f.mantissaBitsWithoutImplicit) = emax f + 1 by
    unfold Format.mantissaBits; omega] using h1

theorem maxFinite_pos (f : Format) : 0 < maxFinite f := by
  have := Nat.one_lt_two_pow (n := f.mantissaBits) (by unfold Format.mantissaBits; have := f.hm; omega)
  exact Rat.mul_pos (by simpa using Rat.natCast_lt_natCast.mpr (show 0 < 2 ^ f.mantissaBits - 1 by omega)) (zpow_pos _)

theorem rat_abs_mul (x y : Rat) : (x * y).abs = x.abs * y.abs := by
  rcases Rat.le_total (a := 0) (b := x) with hx | hx <;>
  rcases Rat.le_total (a := 0) (b := y) with hy | hy
  · have := Rat.mul_nonneg hx hy; grind [Rat.abs]
  · have := Rat.mul_nonneg hx (show 0 ≤ -y by grind); grind [Rat.abs]
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) hy; grind [Rat.abs]
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -y by grind); grind [Rat.abs]

theorem rat_abs_intCast (k : Int) : (k : Rat).abs = (k.natAbs : Rat) := by
  rcases Int.le_total 0 k with hk | hk
  · rw [Rat.abs_of_nonneg (by simpa using Rat.intCast_le_intCast.mpr hk), ← Rat.intCast_natCast,
      Int.natAbs_of_nonneg hk]
  · rw [Rat.abs_of_nonpos (by simpa using Rat.intCast_le_intCast.mpr hk), ← Rat.intCast_natCast,
      Int.ofNat_natAbs_of_nonpos hk, Rat.intCast_neg]

private theorem rat_abs_scaled (k e : Int) :
    ((k : Rat) * (2 : Rat) ^ e).abs = (k.natAbs : Rat) * (2 : Rat) ^ e := by
  rw [rat_abs_mul, rat_abs_intCast, Rat.abs_of_nonneg (zpow_nonneg e)]

private theorem le_of_mul_zpow_le {a b : Rat} {e : Int}
    (h : a * (2 : Rat) ^ e ≤ b * (2 : Rat) ^ e) : a ≤ b :=
  Rat.le_of_mul_le_mul_right h (zpow_pos e)

/-! ## Compositional `WP` Combinators & `Allows` Witnesses -/

def wpPure {α : Type} (a : α) : WP α := fun Q => Q a
def wpBind {α β : Type} (w : WP α) (k : α → WP β) : WP β := fun Q => w (fun r_ => k r_ Q)

theorem wpPure_allows {α : Type} (a : α) : (wpPure a).Allows a := fun _ h => h

theorem wpBind_allows {α β : Type} {w : WP α} {k : α → WP β} {a : α} {b : β}
    (ha : w.Allows a) (hb : (k a).Allows b) : (wpBind w k).Allows b :=
  fun Q hQ => hb Q (ha (fun x => k x Q) hQ)

theorem wp_not_of_allows {α : Type} {w : WP α} {r : α} {Q : α → Prop}
    (ha : w.Allows r) (hn : ¬ Q r) : ¬ w Q := fun h => hn (ha Q h)

section FormatGeneric
variable {f : Format}

private theorem toVal {a : Bits f} {x : Rat} (h : a.toRat? = some x) : a.val = .fin a.sign x :=
  NondetFloat.Bits.toRat?_eq_some_iff.mp h

private theorem bits_neg_parts (a : Bits f) :
    a.neg.sign = !a.sign ∧ a.neg.exp = a.exp ∧ a.neg.mant = a.mant := by
  have hnb : f.numBits = 1 + f.exponentBits + f.mantissaBitsWithoutImplicit := rfl
  have hmsb : (Bits.signMask f).raw.msb = true := by
    have := f.he; simp [Bits.signMask, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_intMin, hnb]; omega
  have hlow {i : Nat} (hi : i < f.exponentBits + f.mantissaBitsWithoutImplicit) :
      (Bits.signMask f).raw.getLsbD i = false := by
    simp [Bits.signMask, BitVec.getLsbD_intMin, hnb]; omega
  refine ⟨by simp [Bits.sign, Bits.neg, hmsb], ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Bits.exp, unpackExponent, Bits.neg, hi, hlow (i := f.mantissaBitsWithoutImplicit + i) (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Bits.mant, unpackMantissa, Bits.neg, hi, hlow (i := i) (by omega)]

theorem bits_val_neg_fin {a : Bits f} {s : Bool} {q : Rat}
    (h : a.val = .fin s q) : a.neg.val = .fin (!s) (-q) := by
  have ⟨hs, he, hm⟩ := bits_neg_parts a; unfold Bits.val at h ⊢; rw [he, hm, hs]; grind

theorem bits_toRat?_neg {a : Bits f} {q : Rat} (h : a.toRat? = some q) :
    a.neg.toRat? = some (-q) := by simp [Bits.toRat?, bits_val_neg_fin (toVal h)]

theorem bits_normVal?_neg_fin {a : Bits f} {s : Bool} {q : Rat}
    (h : a.normVal? = some (.fin s q)) : a.neg.normVal? = some (.fin (!s) (-q)) := by
  have ⟨hs, he, hm⟩ := bits_neg_parts a; unfold Bits.normVal? at h ⊢; rw [he, hm, hs]; grind

theorem bits_toNormalRat?_neg {a : Bits f} {q : Rat} (h : a.toNormalRat? = some q) :
    a.neg.toNormalRat? = some (-q) := WPTactic.bits_neg_toNormalRat? h

theorem bits_toNormalRat?_toRat? {a : Bits f} {q : Rat} (h : a.toNormalRat? = some q) :
    a.toRat? = some q := by
  have hv := NondetNormalFloat.Bits.toNormalRat?_eq_some_iff.mp h
  have hmz : (a.mant == 0#_) = true → a.mant.toNat = 0 := fun hm => by
    simpa [← BitVec.toNat_inj] using hm
  unfold Bits.normVal? at hv; unfold Bits.toRat? Bits.val
  split at hv
  · split at hv <;> cases hv
  · rename_i he_ne; simp only [he_ne]; split at hv
    · rename_i he0; simp only [he0, ↓reduceIte]; split at hv
      · rename_i hm0; simp only [Option.some.injEq, Val.fin.injEq] at hv
        rcases hv with ⟨_, rfl⟩; cases a.sign <;> simp [hmz hm0]
      · cases hv
    · rename_i he0; simp only [he0]; simp only [Option.some.injEq, Val.fin.injEq] at hv
      rcases hv with ⟨_, rfl⟩; rfl

theorem nondet_add_allows {a b r : Bits f} {x y : Rat}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hr : NondetFloat.Rounds f (x + y) (if a.sign = b.sign then some a.sign else none) r) :
    (NondetFloat.add a b).Allows r := fun _ hQ => by
  unfold NondetFloat.add NondetFloat.realize at hQ; rw [toVal ha, toVal hb] at hQ; exact hQ r hr

theorem nondet_sub_allows {a b r : Bits f} {x y : Rat}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hr : NondetFloat.Rounds f (x - y) (if a.sign = !b.sign then some a.sign else none) r) :
    (NondetFloat.sub a b).Allows r := fun _ hQ => by
  unfold NondetFloat.sub NondetFloat.add NondetFloat.realize at hQ
  rw [toVal ha, bits_val_neg_fin (toVal hb)] at hQ
  exact hQ r (by simpa [Rat.sub_eq_add_neg] using hr)

theorem val_pos_of_toRat? {a : Bits f} {x : Rat} (ha : a.toRat? = some x) (hx : 0 < x) :
    a.val = .fin false x := by
  have hv := toVal ha
  have := Rat.mul_nonneg (Rat.natCast_nonneg (a := a.mant.toNat)) (zpow_nonneg f.minExponent)
  have := Rat.mul_nonneg (Rat.natCast_nonneg (a := 2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat))
    (zpow_nonneg ((a.exp.toNat : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit))
  have hsign : a.sign = false := by unfold Bits.val at hv; grind
  rwa [hsign] at hv

theorem nondet_sqrt_allows {a r : Bits f} {x : Rat}
    (ha : a.toRat? = some x) (hx : 0 < x) (hr : NondetFloat.SqrtRounds f x r) :
    (NondetFloat.sqrt a).Allows r := fun _ hQ => by
  unfold NondetFloat.sqrt NondetFloat.realize at hQ
  rw [val_pos_of_toRat? ha hx] at hQ
  simp only [Val.sqrt, Rat.ne_of_gt hx, ↓reduceIte, Bool.false_eq_true] at hQ
  exact hQ r hr

theorem nondet_fma_allows {a b c r : Bits f} {x y z : Rat}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y) (hc : c.toRat? = some z)
    (hr : NondetFloat.Rounds f (x * y + z)
      (if (a.sign ^^ b.sign) = c.sign then some (a.sign ^^ b.sign) else none) r) :
    (NondetFloat.fma a b c).Allows r := fun _ hQ => by
  unfold NondetFloat.fma NondetFloat.realize at hQ
  rw [toVal ha, toVal hb, toVal hc] at hQ; exact hQ r hr

/-! ## IEEE 754 Grid Characterization (`Representable` & `NormalRep`) -/

theorem representable_zero (f : Format) : Representable f 0 :=
  ⟨Bits.zero f false, NondetFloat.Bits.toRat?_zero f false⟩

theorem representable_neg {q : Rat} (h : Representable f q) : Representable f (-q) :=
  let ⟨a, ha⟩ := h; ⟨a.neg, bits_toRat?_neg ha⟩

theorem representable_abs_iff {q : Rat} : Representable f q.abs ↔ Representable f q := by
  rcases Rat.le_total (a := 0) (b := q) with h | h
  · rw [Rat.abs_of_nonneg h]
  · rw [Rat.abs_of_nonpos h]; exact ⟨fun hn => by simpa using representable_neg hn, representable_neg⟩

private theorem pack_sign_eq_pos (e : BitVec f.exponentBits)
    (m : BitVec f.mantissaBitsWithoutImplicit) :
    (Bits.mk (packComponents f .positive e m)).sign = false := by
  simp [Bits.sign, packComponents, BitVec.msb_append, Sign.toBitVec]

private theorem representable_of_nat_scaled {n : Nat} {e : Int}
    (he : f.minExponent ≤ e) (hn : n < 2 ^ f.mantissaBits)
    (hmax : (n : Rat) * (2 : Rat) ^ e ≤ maxFinite f) :
    Representable f ((n : Rat) * (2 : Rat) ^ e) := by
  by_cases hn0 : n = 0
  · subst hn0; simpa using representable_zero f
  let m := f.mantissaBitsWithoutImplicit
  have hm_eq : f.mantissaBitsWithoutImplicit = m := rfl
  have h2p := two_pow_mantissaBits f
  have ⟨hbias, h2e⟩ := bias_gt_zero f
  let k := n.log2
  have hk_le : k ≤ m := Classical.byContradiction fun hgt => by
    have := Nat.log2_self_le hn0
    have : 2 ^ f.mantissaBits ≤ 2 ^ n.log2 := Nat.pow_le_pow_right (by omega) (by unfold Format.mantissaBits; omega)
    omega
  have hlt_k : n < 2 ^ (k + 1) := (Nat.log2_lt hn0).mp (Nat.lt_succ_self k)
  let sh := m - k
  by_cases hsub : e - sh < f.minExponent
  · let d := (e - f.minExponent).toNat
    let n' := n * 2 ^ d
    have hn'_lt : n' < 2 ^ m := by
      have := Nat.mul_lt_mul_of_pos_right hlt_k (Nat.one_le_two_pow (n := d))
      rw [← Nat.pow_add] at this
      exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
    refine ⟨⟨packComponents f .positive 0#_ (.ofNat _ n')⟩, ?_⟩
    simp [Bits.toRat?, Bits.val, Bits.exp, Bits.mant, pack_sign_eq_pos,
      show ((0#f.exponentBits) == -1#_) = false by
        simp [BitVec.neg_one_eq_allOnes, ← BitVec.toNat_inj]; omega,
      Nat.mod_eq_of_lt (show n' < 2 ^ f.mantissaBitsWithoutImplicit from hn'_lt)]
    rw [show (n' : Rat) = (n : Rat) * (2 : Rat) ^ (d : Int) by simp [n', Rat.zpow_natCast],
      Rat.mul_assoc, ← zpow_add_two]; congr 2; omega
  · let n' := n * 2 ^ sh
    let e' := e - sh
    have hpow : 2 ^ k * 2 ^ sh = 2 ^ m := by rw [← Nat.pow_add]; congr 1; omega
    have hn'_lo : 2 ^ m ≤ n' := hpow ▸ Nat.mul_le_mul_right _ (Nat.log2_self_le hn0)
    have hn'_hi : n' < 2 * 2 ^ m := by
      have := Nat.mul_lt_mul_of_pos_right hlt_k (Nat.one_le_two_pow (n := sh))
      rw [Nat.pow_succ', Nat.mul_assoc, hpow] at this; exact this
    have hval : (n' : Rat) * (2 : Rat) ^ e' = (n : Rat) * (2 : Rat) ^ e := by
      rw [show (n' : Rat) = (n : Rat) * (2 : Rat) ^ (sh : Int) by simp [n', Rat.zpow_natCast],
        Rat.mul_assoc, ← zpow_add_two]; congr 2; omega
    have he'_le : e' ≤ emax f - m := Classical.byContradiction fun hgt => by
      have h1 := zpow_mono (show emax f + 1 ≤ e' + m by omega)
      have h2 : (2 : Rat) ^ (e' + m) ≤ (n' : Rat) * (2 : Rat) ^ e' := by
        rw [zpow_add_two, ← nat_two_pow_eq_zpow, Rat.mul_comm]
        exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hn'_lo) (zpow_nonneg e')
      have := maxFinite_lt_zpow f; grind
    have hmin := minExponent_eq f
    let expNat := (e' + f.exponentBias + m).toNat
    have hexp_pos : 1 ≤ e' + f.exponentBias + m := by unfold emin at hmin; omega
    have hexp_hi : e' + f.exponentBias + m ≤ 2 * f.exponentBias := by unfold emax at he'_le; omega
    refine ⟨⟨packComponents f .positive (.ofNat _ expNat) (.ofNat _ (n' - 2 ^ m))⟩, ?_⟩
    simp [Bits.toRat?, Bits.val, Bits.exp, Bits.mant, pack_sign_eq_pos, hm_eq,
      show ((BitVec.ofNat f.exponentBits expNat) == -1#_) = false by
        simp [BitVec.neg_one_eq_allOnes, ← BitVec.toNat_inj, Nat.mod_eq_of_lt (show expNat < 2 ^ f.exponentBits by omega)]; omega,
      show ((BitVec.ofNat f.exponentBits expNat) == 0#_) = false by
        simp [← BitVec.toNat_inj, Nat.mod_eq_of_lt (show expNat < 2 ^ f.exponentBits by omega)]; omega,
      Nat.mod_eq_of_lt (show expNat < 2 ^ f.exponentBits by omega),
      Nat.mod_eq_of_lt (show n' - 2 ^ m < 2 ^ m by omega),
      show (expNat : Int) - f.exponentBias - m = e' by omega]
    rw [show (2 : Rat) ^ m + ((n' - 2 ^ m : Nat) : Rat) = (n' : Rat) by
      simpa using congrArg (Nat.cast : Nat → Rat) (show 2 ^ m + (n' - 2 ^ m) = n' by omega), hval]

/-- Fundamental IEEE 754 grid characterization: any scaled integer `k * 2^e` with `e ≥ minExponent`,
`|k| < 2^p`, and `|k * 2^e| ≤ maxFinite` is representable. -/
theorem representable_of_scaled {k : Int} {e : Int}
    (he : f.minExponent ≤ e) (hk : k.natAbs < 2 ^ f.mantissaBits)
    (hmax : ((k : Rat) * (2 : Rat) ^ e).abs ≤ maxFinite f) :
    Representable f ((k : Rat) * (2 : Rat) ^ e) := by
  have hrep := representable_of_nat_scaled he hk (rat_abs_scaled k e ▸ hmax)
  rw [← representable_abs_iff, rat_abs_scaled]; exact hrep

/-- Binade-top variant: also allows `|k| = 2^p` (`= 2^m * 2^(e+1)`) as long as `|k * 2^e| ≤ maxFinite`. -/
theorem representable_of_scaled_le {k : Int} {e : Int}
    (he : f.minExponent ≤ e) (hk : k.natAbs ≤ 2 ^ f.mantissaBits)
    (hmax : ((k : Rat) * (2 : Rat) ^ e).abs ≤ maxFinite f) :
    Representable f ((k : Rat) * (2 : Rat) ^ e) := by
  by_cases hlt : k.natAbs < 2 ^ f.mantissaBits
  · exact representable_of_scaled he hlt hmax
  · have h2p := two_pow_mantissaBits f
    have := Nat.one_le_two_pow (n := f.mantissaBitsWithoutImplicit)
    rw [← representable_abs_iff, rat_abs_scaled]
    have hshift : (k.natAbs : Rat) * (2 : Rat) ^ e =
        (((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Int) : Rat) * (2 : Rat) ^ (e + 1) := by
      rw [show k.natAbs = 2 * 2 ^ f.mantissaBitsWithoutImplicit by omega, Rat.intCast_natCast,
        Rat.natCast_mul, Rat.natCast_ofNat, zpow_add_two, Rat.zpow_one]; grind
    rw [hshift]
    exact representable_of_scaled (by omega)
      (by simpa using (show 2 ^ f.mantissaBitsWithoutImplicit < 2 ^ f.mantissaBits by omega))
      (by rw [← hshift, ← rat_abs_scaled, Rat.abs_of_nonneg Rat.abs_nonneg]; exact hmax)

theorem representable_zpow {e : Int} (he_lo : f.minExponent ≤ e) (he_hi : e ≤ emax f) :
    Representable f ((2 : Rat) ^ e) := by
  have h1lt := Nat.one_lt_two_pow (n := f.mantissaBits) (by unfold Format.mantissaBits; have := f.hm; omega)
  have h2p := two_pow_mantissaBits f
  have := Nat.one_le_two_pow (n := f.mantissaBitsWithoutImplicit)
  simpa using representable_of_scaled (k := 1) he_lo (by simpa using h1lt) (by
    rw [Rat.intCast_one, Rat.one_mul, Rat.abs_of_nonneg (zpow_nonneg e), maxFinite,
      show (2 : Rat) ^ e = ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Rat) *
        (2 : Rat) ^ (e - f.mantissaBitsWithoutImplicit) by
        rw [nat_two_pow_eq_zpow, ← zpow_add_two]; congr 1; omega]
    exact Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) (zpow_nonneg _))
      (Rat.mul_le_mul_of_nonneg_left (zpow_mono (by omega)) Rat.natCast_nonneg))

theorem representable_one (f : Format) : Representable f 1 := by
  have := (bias_gt_zero f).1
  simpa using representable_zpow (f := f) (e := 0)
    (by rw [minExponent_eq]; unfold emin; omega) (by unfold emax; omega)

theorem normalRep_iff_representable {q : Rat} :
    NormalRep f q ↔ Representable f q ∧ (q = 0 ∨ minNormal f ≤ q.abs) := by
  refine ⟨fun ⟨a, ha⟩ => ⟨⟨a, bits_toNormalRat?_toRat? ha⟩, (NondetNormalFloat.NormalRep.bounds ⟨a, ha⟩).1⟩, ?_⟩
  rintro ⟨⟨a, ha⟩, hnz⟩
  refine ⟨a, ?_⟩
  have hv := toVal ha
  have hmz : (a.mant == 0#_) = true ↔ a.mant.toNat = 0 := by simp [← BitVec.toNat_inj]
  have hsub_lt : (a.mant.toNat : Rat) * (2 : Rat) ^ f.minExponent < minNormal f := by
    rw [← eta_mul_two_pow_m f, eta, Rat.mul_comm ((2 : Rat) ^ f.minExponent)]
    exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr a.mant.isLt) (zpow_pos _)
  have hsub_pos : a.mant.toNat ≠ 0 → 0 < (a.mant.toNat : Rat) * (2 : Rat) ^ f.minExponent := fun h =>
    Rat.mul_pos (by simpa using Rat.natCast_lt_natCast.mpr (by omega : 0 < a.mant.toNat)) (zpow_pos _)
  unfold Bits.toNormalRat? Bits.normVal?
  unfold Bits.val at hv
  split at hv
  · split at hv <;> cases hv
  · rename_i he_ne; simp only [he_ne]; simp only [Val.fin.injEq, true_and] at hv
    by_cases he0 : (a.exp == 0#_) = true
    · simp only [he0, ↓reduceIte] at hv ⊢
      by_cases hm0 : (a.mant == 0#_) = true
      · simp only [hm0, ↓reduceIte]; rw [← hv]; cases a.sign <;> simp [hmz.mp hm0]
      · have := hsub_pos (fun h => hm0 (hmz.mpr h)); cases a.sign <;> grind [Rat.abs]
    · simp only [he0, Bool.false_eq_true, ↓reduceIte] at hv ⊢; rw [hv]

private theorem signed_nat_cast (s : Bool) (n : Nat) (e : Int) :
    ∃ k : Int, k.natAbs = n ∧
      (if s = true then -((n : Rat) * (2 : Rat) ^ e) else (n : Rat) * (2 : Rat) ^ e) =
        (k : Rat) * (2 : Rat) ^ e :=
  ⟨if s then -(n : Int) else n, by cases s <;> simp, by cases s <;> simp [Rat.neg_mul, Rat.intCast_natCast]⟩

/-- Tight scaled-integer decomposition of any finite IEEE 754 float `a.toRat? = some q`. -/
theorem bits_toRat?_tight {a : Bits f} {q : Rat} (ha : a.toRat? = some q) :
    ∃ k e : Int,
      q = (k : Rat) * (2 : Rat) ^ e ∧
      f.minExponent ≤ e ∧
      e ≤ emax f - (f.mantissaBitsWithoutImplicit : Int) ∧
      k.natAbs < 2 ^ f.mantissaBits ∧
      (minNormal f ≤ q.abs → 2 ^ f.mantissaBitsWithoutImplicit ≤ k.natAbs) ∧
      (q.abs < minNormal f → e = f.minExponent ∧ k.natAbs < 2 ^ f.mantissaBitsWithoutImplicit) := by
  have hv := toVal ha
  unfold Bits.val at hv; split at hv
  · split at hv <;> cases hv
  · rename_i he_ne
    simp only [Val.fin.injEq, true_and] at hv; subst hv
    have hmant_lt := a.mant.isLt; have h2p := two_pow_mantissaBits f
    by_cases he0 : (a.exp == 0#_) = true
    · simp only [he0, ↓reduceIte]
      obtain ⟨k, hkn, hq⟩ := signed_nat_cast a.sign a.mant.toNat f.minExponent
      have hlt : ((k : Rat) * (2 : Rat) ^ f.minExponent).abs < minNormal f := by
        rw [rat_abs_scaled, hkn, ← eta_mul_two_pow_m f, eta, Rat.mul_comm ((2 : Rat) ^ f.minExponent)]
        exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr hmant_lt) (zpow_pos _)
      exact ⟨k, f.minExponent, hq, Int.le_refl _, minExponent_le_maxUlpExp f, by omega,
        fun _ => by grind, fun _ => ⟨rfl, by omega⟩⟩
    · simp only [he0, Bool.false_eq_true, ↓reduceIte]
      have he_pos : 1 ≤ a.exp.toNat := by
        have : a.exp.toNat ≠ 0 := by simpa [← BitVec.toNat_inj] using he0
        omega
      have ⟨_, h2e⟩ := bias_gt_zero f
      have hne_nat : a.exp.toNat ≠ 2 ^ f.exponentBits - 1 := by
        simpa [BitVec.neg_one_eq_allOnes, ← BitVec.toNat_inj] using he_ne
      have he_le_nat : a.exp.toNat ≤ 2 * f.exponentBias := by have := a.exp.isLt; omega
      let e : Int := (a.exp.toNat : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit
      obtain ⟨k, hkn, hq⟩ := signed_nat_cast a.sign (2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat) e
      have he_lo : f.minExponent ≤ e := by rw [minExponent_eq, emin]; omega
      have hge : minNormal f ≤ ((k : Rat) * (2 : Rat) ^ e).abs := by
        rw [rat_abs_scaled, hkn, ← eta_mul_two_pow_m f, eta, Rat.mul_comm ((2 : Rat) ^ f.minExponent)]
        exact Rat.le_trans
          (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) (zpow_nonneg _))
          (Rat.mul_le_mul_of_nonneg_left (zpow_mono he_lo) Rat.natCast_nonneg)
      exact ⟨k, e, hq, he_lo, by unfold emax; omega, by omega, fun _ => by omega, fun _ => by grind⟩

/-- Every representable float is an integer multiple of `2^e` whenever `e = minExponent` or
`|q| ≥ 2^(e + m)` (or `q = 0`). -/
theorem representable_mul_zpow_of_ge {q : Rat} {e : Int}
    (hrep : Representable f q) (he : f.minExponent ≤ e)
    (hge : q = 0 ∨ e = f.minExponent ∨ (2 : Rat) ^ (e + f.mantissaBitsWithoutImplicit) ≤ q.abs) :
    ∃ k : Int, q = (k : Rat) * (2 : Rat) ^ e := by
  obtain ⟨a, ha⟩ := hrep
  obtain ⟨k0, e0, hq0, he0_lo, _, hk0_lt, _, _⟩ := bits_toRat?_tight ha
  have hshift (hle : e ≤ e0) : ∃ k : Int, q = (k : Rat) * (2 : Rat) ^ e :=
    ⟨k0 * (2 ^ (e0 - e).toNat : Nat), by
      rw [hq0, Rat.intCast_mul, Rat.intCast_natCast, nat_two_pow_eq_zpow, Rat.mul_assoc, ← zpow_add_two]
      congr 2; omega⟩
  rcases hge with rfl | rfl | hmag
  · exact ⟨0, by simp⟩
  · exact hshift he0_lo
  · have hlt_q : q.abs < (2 : Rat) ^ (e0 + f.mantissaBits) := by
      rw [hq0, rat_abs_scaled]
      have h1 := Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr hk0_lt) (zpow_pos e0)
      rw [nat_two_pow_eq_zpow, ← zpow_add_two] at h1
      simpa [show (f.mantissaBits : Int) + e0 = e0 + f.mantissaBits by omega] using h1
    have hlt_exp : e + f.mantissaBitsWithoutImplicit < e0 + f.mantissaBits :=
      zpow_lt_zpow_iff.mp (by grind)
    exact hshift (by unfold Format.mantissaBits at hlt_exp; omega)

theorem representable_mul_eta {q : Rat} (hrep : Representable f q) :
    ∃ k : Int, q = (k : Rat) * eta f :=
  representable_mul_zpow_of_ge hrep (Int.le_refl _) (Or.inr (Or.inl rfl))

/-- Existence of the exact ULP exponent `e` for any rational `q` in `[-maxFinite f, maxFinite f]`. -/
theorem exists_ulpExp {q : Rat} (hmax : q.abs ≤ maxFinite f) :
    ∃ e : Int,
      f.minExponent ≤ e ∧
      e ≤ emax f - (f.mantissaBitsWithoutImplicit : Int) ∧
      q.abs ≤ (2 : Rat) ^ (e + f.mantissaBits) ∧
      (minNormal f ≤ q.abs →
        (2 : Rat) ^ (e + f.mantissaBitsWithoutImplicit) ≤ q.abs ∧
        q.abs < (2 : Rat) ^ (e + f.mantissaBits)) ∧
      (q.abs < minNormal f → e = f.minExponent) := by
  by_cases hsub : q.abs < minNormal f
  · have : minNormal f ≤ (2 : Rat) ^ (f.minExponent + f.mantissaBits) := by
      rw [minNormal, minExponent_eq, Format.mantissaBits]; exact zpow_mono (by omega)
    exact ⟨f.minExponent, Int.le_refl _, minExponent_le_maxUlpExp f, by grind, fun _ => by grind, fun _ => rfl⟩
  · suffices ∀ n : Nat, (2 : Rat) ^ emin f ≤ q.abs → q.abs < (2 : Rat) ^ (emin f + n) →
        ∃ d : Nat, d < n ∧ (2 : Rat) ^ (emin f + d) ≤ q.abs ∧ q.abs < (2 : Rat) ^ (emin f + d + 1) by
      have hmf := maxFinite_lt_zpow f
      have htop : q.abs < (2 : Rat) ^ (emin f + (2 * f.exponentBias : Nat)) := by
        have : emin f + ((2 * f.exponentBias : Nat) : Int) = emax f + 1 := by unfold emin emax; omega
        rw [this]; grind
      obtain ⟨d, hd, hlo, hhi⟩ := this (2 * f.exponentBias) (by unfold minNormal at hsub; grind) htop
      let e : Int := emin f + d - f.mantissaBitsWithoutImplicit
      have h1 : e + f.mantissaBitsWithoutImplicit = emin f + d := by omega
      have h2 : e + f.mantissaBits = emin f + d + 1 := by unfold Format.mantissaBits; omega
      exact ⟨e, by rw [minExponent_eq]; omega, by dsimp [e]; unfold emin emax; omega,
        by rw [h2]; exact Rat.le_of_lt hhi, fun _ => ⟨by rwa [h1], by rwa [h2]⟩, fun _ => by grind⟩
    intro n; induction n with
    | zero => intro hlo hhi; simp at hhi; grind
    | succ n ih =>
      intro hlo hhi
      by_cases hmid : (2 : Rat) ^ (emin f + n) ≤ q.abs
      · exact ⟨n, Nat.lt_succ_self n, hmid, by
          rwa [show emin f + ((n + 1 : Nat) : Int) = emin f + n + 1 by omega] at hhi⟩
      · obtain ⟨d, hd, h1, h2⟩ := ih hlo (by grind)
        exact ⟨d, Nat.lt_succ_of_lt hd, h1, h2⟩

/-! ## Binade Bracketing & Faithful Rounding Bounds (`NondetFloat`) -/

/-- For any rational `q` in range with `|q| ≤ 2^(e + p)` (`minExponent ≤ e ≤ emax - m`),
both `⌊q / 2^e⌋ * 2^e` and `⌈q / 2^e⌉ * 2^e` are representable IEEE 754 floats. -/
theorem floor_ceil_representable {q : Rat} {e : Int}
    (he_lo : f.minExponent ≤ e) (he_hi : e ≤ emax f - (f.mantissaBitsWithoutImplicit : Int))
    (hmax : q.abs ≤ maxFinite f) (hbin : q.abs ≤ (2 : Rat) ^ (e + f.mantissaBits)) :
    Representable f (((q / (2 : Rat) ^ e).floor : Rat) * (2 : Rat) ^ e) ∧
    Representable f (((q / (2 : Rat) ^ e).ceil : Rat) * (2 : Rat) ^ e) := by
  let t : Rat := q / (2 : Rat) ^ e
  have ht_mul : t.abs * (2 : Rat) ^ e = q.abs := by
    rw [← Rat.abs_of_nonneg (zpow_nonneg e), ← rat_abs_mul, Rat.div_mul_cancel (zpow_ne_zero e)]
  have hbound (N : Nat) (hN : t.abs ≤ (N : Rat)) : t.floor.natAbs ≤ N ∧ t.ceil.natAbs ≤ N := by
    have := Rat.floor_le t; have := Rat.le_ceil (x := t)
    have : -(N : Int) ≤ t.floor := Rat.le_floor_iff.mpr (by grind [Rat.abs])
    have : t.floor ≤ (N : Int) := Rat.intCast_le_intCast.mp (by grind [Rat.abs])
    have : t.ceil ≤ (N : Int) := Rat.ceil_le_iff.mpr (by grind [Rat.abs])
    have : -(N : Int) ≤ t.ceil := Rat.intCast_le_intCast.mp (by grind [Rat.abs])
    omega
  have ht_le : t.abs ≤ ((2 ^ f.mantissaBits : Nat) : Rat) := le_of_mul_zpow_le (e := e) (by
    rw [ht_mul, nat_two_pow_eq_zpow, ← zpow_add_two]; simpa [Int.add_comm e] using hbin)
  have ⟨hfl_abs, hcl_abs⟩ := hbound (2 ^ f.mantissaBits) ht_le
  have hrep {k : Int} (hka : k.natAbs ≤ 2 ^ f.mantissaBits)
      (hsub : t.abs ≤ ((2 ^ f.mantissaBits - 1 : Nat) : Rat) → k.natAbs ≤ 2 ^ f.mantissaBits - 1) :
      Representable f ((k : Rat) * (2 : Rat) ^ e) := by
    refine representable_of_scaled_le he_lo hka ?_
    rw [rat_abs_scaled]
    by_cases he_eq : e = emax f - f.mantissaBitsWithoutImplicit
    · have htm : t.abs ≤ ((2 ^ f.mantissaBits - 1 : Nat) : Rat) :=
        le_of_mul_zpow_le (e := e) (by rw [ht_mul, he_eq]; exact hmax)
      rw [maxFinite, he_eq]
      exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (hsub htm)) (zpow_nonneg _)
    · by_cases hlt : k.natAbs < 2 ^ f.mantissaBits
      · rw [maxFinite]
        exact Rat.le_trans
          (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) (zpow_nonneg e))
          (Rat.mul_le_mul_of_nonneg_left (zpow_mono he_hi) Rat.natCast_nonneg)
      · have h1 := NondetFloat.Representable.abs_le_maxFinite
          (representable_zpow (f := f) (e := emax f) (by rw [minExponent_eq]; have := emin_le_emax f; omega) (Int.le_refl _))
        rw [Rat.abs_of_nonneg (zpow_nonneg _)] at h1
        rw [show k.natAbs = 2 ^ f.mantissaBits by omega, nat_two_pow_eq_zpow, ← zpow_add_two]
        exact Rat.le_trans (zpow_mono (by unfold Format.mantissaBits; omega)) h1
  exact ⟨hrep hfl_abs fun h => (hbound _ h).1, hrep hcl_abs fun h => (hbound _ h).2⟩

private theorem rat_ceil_lt_add_one (a : Rat) : (a.ceil : Rat) < a + 1 := by
  have := Rat.lt_floor_add_one (-a)
  rw [Rat.ceil_eq_neg_floor_neg, Rat.intCast_neg]; rw [Rat.intCast_add, Rat.intCast_one] at this; grind

/-- Strict faithful rounding error bound: under `NondetFloat.Rounds`, `rv` lies in
`[⌊q/2^e⌋*2^e, ⌈q/2^e⌉*2^e]` and `|rv - q| < 2^e`. -/
theorem rounds_bracket_zpow {q : Rat} {zs : Option Bool} {r : Bits f} {e : Int}
    (he_lo : f.minExponent ≤ e) (he_hi : e ≤ emax f - (f.mantissaBitsWithoutImplicit : Int))
    (hmax : q.abs ≤ maxFinite f) (hbin : q.abs ≤ (2 : Rat) ^ (e + f.mantissaBits))
    (hr : NondetFloat.Rounds f q zs r) :
    ∃ rv : Rat, r.toRat? = some rv ∧
      ((q / (2 : Rat) ^ e).floor : Rat) * (2 : Rat) ^ e ≤ rv ∧
      rv ≤ ((q / (2 : Rat) ^ e).ceil : Rat) * (2 : Rat) ^ e ∧
      (rv - q).abs < (2 : Rat) ^ e := by
  have ⟨hfl_rep, hcl_rep⟩ := floor_ceil_representable he_lo he_hi hmax hbin
  have hmul : (q / (2 : Rat) ^ e) * (2 : Rat) ^ e = q := Rat.div_mul_cancel (zpow_ne_zero e)
  have hlo : ((q / (2 : Rat) ^ e).floor : Rat) * (2 : Rat) ^ e ≤ q := by
    simpa [hmul] using Rat.mul_le_mul_of_nonneg_right (Rat.floor_le (q / (2 : Rat) ^ e)) (zpow_nonneg e)
  have hhi : q ≤ ((q / (2 : Rat) ^ e).ceil : Rat) * (2 : Rat) ^ e := by
    simpa [hmul] using Rat.mul_le_mul_of_nonneg_right (Rat.le_ceil (x := q / (2 : Rat) ^ e)) (zpow_nonneg e)
  obtain ⟨rv, hrv, h1, h2⟩ := NondetFloat.Rounds.mem_Icc hfl_rep hcl_rep hlo hhi hr
  have hfl_lt := Rat.mul_lt_mul_of_pos_right (Rat.lt_floor_add_one (q / (2 : Rat) ^ e)) (zpow_pos e)
  have hcl_lt := Rat.mul_lt_mul_of_pos_right (rat_ceil_lt_add_one (q / (2 : Rat) ^ e)) (zpow_pos e)
  rw [Rat.intCast_add, Rat.intCast_one, Rat.add_mul, Rat.one_mul, hmul] at hfl_lt
  rw [Rat.add_mul, Rat.one_mul, hmul] at hcl_lt
  exact ⟨rv, hrv, h1, h2, by grind [Rat.abs]⟩

/-- Strict faithful relative error bound for normal-range inputs: `|rv - q| < eps f * |q|`. -/
theorem rounds_err_lt_eps_mul {q : Rat} {zs : Option Bool} {r : Bits f}
    (hlo : minNormal f ≤ q.abs) (hmax : q.abs ≤ maxFinite f)
    (hr : NondetFloat.Rounds f q zs r) :
    ∃ rv : Rat, r.toRat? = some rv ∧ (rv - q).abs < eps f * q.abs := by
  obtain ⟨e, he_lo, he_hi, hbin, hnorm, _⟩ := exists_ulpExp hmax
  obtain ⟨rv, hrv, _, _, herr⟩ := rounds_bracket_zpow he_lo he_hi hmax hbin hr
  have hle : (2 : Rat) ^ e ≤ eps f * q.abs := by
    rw [show (2 : Rat) ^ e = eps f * (2 : Rat) ^ (e + f.mantissaBitsWithoutImplicit) by
      rw [eps, ← zpow_add_two]; congr 1; omega]
    exact Rat.mul_le_mul_of_nonneg_left (hnorm hlo).1 (Rat.le_of_lt (eps_pos f))
  exact ⟨rv, hrv, by grind⟩

/-- Universal faithful error bound: `|rv - q| ≤ eps f * |q| + eta f` for all `|q| ≤ maxFinite f`. -/
theorem rounds_err_le_eps_add_eta {q : Rat} {zs : Option Bool} {r : Bits f}
    (hmax : q.abs ≤ maxFinite f) (hr : NondetFloat.Rounds f q zs r) :
    ∃ rv : Rat, r.toRat? = some rv ∧ (rv - q).abs ≤ eps f * q.abs + eta f := by
  by_cases hnorm : minNormal f ≤ q.abs
  · obtain ⟨rv, hrv, herr⟩ := rounds_err_lt_eps_mul hnorm hmax hr
    have := eta_pos f; exact ⟨rv, hrv, by grind⟩
  · obtain ⟨e, he_lo, he_hi, hbin, _, hsub⟩ := exists_ulpExp hmax
    obtain ⟨rv, hrv, _, _, herr⟩ := rounds_bracket_zpow he_lo he_hi hmax hbin hr
    rw [hsub (by grind)] at herr
    have := Rat.mul_nonneg (Rat.le_of_lt (eps_pos f)) (show 0 ≤ q.abs by grind [Rat.abs])
    exact ⟨rv, hrv, by rw [eta]; grind⟩

/-- Any integer multiple of `eta f` below `minNormal f` is representable (gradual underflow). -/
theorem representable_of_subnormal_quantum {k : Int}
    (hsub : ((k : Rat) * eta f).abs < minNormal f) :
    Representable f ((k : Rat) * eta f) := by
  have hk_lt : k.natAbs < 2 ^ f.mantissaBitsWithoutImplicit := by
    rw [eta, rat_abs_scaled, ← eta_mul_two_pow_m f, eta, Rat.mul_comm ((2 : Rat) ^ f.minExponent)] at hsub
    exact Classical.byContradiction fun hge => by
      have := Rat.mul_le_mul_of_nonneg_right
        (Rat.natCast_le_natCast.mpr (show 2 ^ f.mantissaBitsWithoutImplicit ≤ k.natAbs by omega))
        (zpow_nonneg f.minExponent)
      grind
  have h2p := two_pow_mantissaBits f
  have := Nat.one_le_two_pow (n := f.mantissaBitsWithoutImplicit)
  have hmn : minNormal f ≤ maxFinite f := by
    have h1 := NondetFloat.Representable.abs_le_maxFinite
      (representable_zpow (f := f) (e := emin f) (by rw [minExponent_eq]; omega) (emin_le_emax f))
    rwa [← minNormal, Rat.abs_of_nonneg (Rat.le_of_lt (minNormal_pos f))] at h1
  exact representable_of_scaled (Int.le_refl _) (by omega) (by rw [← eta]; grind)

/-- Under gradual underflow (`NondetFloat`), rounding any integer multiple of `eta f` (such as any
sum or difference of finite floats) has ZERO underflow error: `|rv - q| ≤ eps f * |q|`. -/
theorem rounds_err_le_eps_of_quantum {k : Int} {zs : Option Bool} {r : Bits f}
    (hmax : ((k : Rat) * eta f).abs ≤ maxFinite f)
    (hr : NondetFloat.Rounds f ((k : Rat) * eta f) zs r) :
    ∃ rv : Rat, r.toRat? = some rv ∧ (rv - (k : Rat) * eta f).abs ≤ eps f * ((k : Rat) * eta f).abs := by
  by_cases hnorm : minNormal f ≤ ((k : Rat) * eta f).abs
  · obtain ⟨rv, hrv, herr⟩ := rounds_err_lt_eps_mul hnorm hmax hr
    exact ⟨rv, hrv, Rat.le_of_lt herr⟩
  · have := Rat.mul_nonneg (Rat.le_of_lt (eps_pos f)) (show 0 ≤ ((k : Rat) * eta f).abs by grind [Rat.abs])
    exact ⟨_, NondetFloat.Rounds.exact (representable_of_subnormal_quantum (by grind)) hr, by grind [Rat.abs]⟩

/-! ## `NondetFloat` CPS Helpers (`sub`, `mul`, `div`, `sqrt`, `fma`) -/

theorem nondet_sub_intro {a b : Bits f} {x y : Rat} {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (k : ∀ r : Bits f, NondetFloat.Rounds f (x - y)
      (if a.sign = !b.sign then some a.sign else none) r → Q r) :
    NondetFloat.sub a b Q := by
  have := toVal ha; have := bits_val_neg_fin (toVal hb)
  dsimp only [NondetFloat.sub]; wp_step
  exact k r (by simpa [Rat.sub_eq_add_neg] using hr)

theorem nondet_sub_exact {a b : Bits f} {x y q : Rat} {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hq : x - y = q) (hrep : Representable f q)
    (k : ∀ r : Bits f, r.toRat? = some q → Q r) : NondetFloat.sub a b Q :=
  NondetFloat.add_exact ha (bits_toRat?_neg hb) (by grind) hrep k

theorem nondet_mul_exact {a b : Bits f} {x y q : Rat} {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hq : x * y = q) (hrep : Representable f q)
    (k : ∀ r : Bits f, r.toRat? = some q → Q r) : NondetFloat.mul a b Q := by
  have := toVal ha; have := toVal hb; wp_step
  exact k r (NondetFloat.Rounds.exact hrep (hq ▸ hr))

theorem nondet_fma_exact {a b c : Bits f} {x y z q : Rat} {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y) (hc : c.toRat? = some z)
    (hq : x * y + z = q) (hrep : Representable f q)
    (k : ∀ r : Bits f, r.toRat? = some q → Q r) : NondetFloat.fma a b c Q := by
  have := toVal ha; have := toVal hb; have := toVal hc; wp_step
  exact k r (NondetFloat.Rounds.exact hrep (hq ▸ hr))

end FormatGeneric

/-! ## 1-Line Round-to-Nearest Refinement (`NearestRounds` & `NearestSqrtRounds`) -/

/-- 1-line round-to-nearest refinement of `NondetFloat.Rounds` (simultaneously sound for RNE and RNA). -/
def NearestRounds (f : Format) (q : Rat) (zs : Option Bool) (r : Bits f) : Prop :=
  NondetFloat.Rounds f q zs r ∧
    ∀ rv : Rat, r.toRat? = some rv →
      ∀ y : Rat, Representable f y → (rv - q).abs ≤ (y - q).abs

/-- 1-line purely rational round-to-nearest refinement of `NondetFloat.SqrtRounds` (RNE & RNA). -/
def NearestSqrtRounds (f : Format) (x : Rat) (r : Bits f) : Prop :=
  NondetFloat.SqrtRounds f x r ∧
    ∀ rv : Rat, r.toRat? = some rv →
      ∀ y : Rat, Representable f y → 0 ≤ y →
        (y < rv → (rv + y) * (rv + y) ≤ 4 * x) ∧
        (rv < y → 4 * x ≤ (rv + y) * (rv + y))

namespace Nearest

def realize (f : Format) : Ideal → WP (Bits f)
  | .nan, Q => qnan Q
  | .inf s, Q => Q (Bits.inf f s)
  | .fin q zs, Q => ∀ r, NearestRounds f q zs r → Q r
  | .sqrt x, Q => ∀ r, NearestSqrtRounds f x r → Q r

section NearestRules
variable {f : Format}

theorem realize_mono {idl : Ideal} {Q Q' : Bits f → Prop}
    (h : ∀ r, Q r → Q' r) : realize f idl Q → realize f idl Q' := by
  cases idl with
  | nan => exact WPTactic.qnan_mono h
  | inf _ => exact h _
  | fin _ _ | sqrt _ => exact fun hq r hr => h r (hq r hr)

def add (a b : Bits f) : WP (Bits f) := realize f (a.val.add b.val)
abbrev sub (a b : Bits f) : WP (Bits f) := add a b.neg
def mul (a b : Bits f) : WP (Bits f) := realize f (a.val.mul b.val)
def div (a b : Bits f) : WP (Bits f) := realize f (a.val.div b.val)
def sqrt (a : Bits f) : WP (Bits f) := realize f a.val.sqrt
def fma (x y z : Bits f) : WP (Bits f) := realize f ((x.val.mul y.val).add z.val)

theorem realize_of_nondet {v : Ideal} {Q : Bits f → Prop}
    (h : NondetFloat.realize f v Q) : realize f v Q := by
  cases v with
  | nan | inf _ => exact h
  | fin _ _ | sqrt _ => exact fun r hr => h r hr.1

theorem add_of_nondet {a b : Bits f} {Q : Bits f → Prop} (h : NondetFloat.add a b Q) : add a b Q := realize_of_nondet h
theorem sub_of_nondet {a b : Bits f} {Q : Bits f → Prop} (h : NondetFloat.sub a b Q) : sub a b Q := realize_of_nondet h
theorem mul_of_nondet {a b : Bits f} {Q : Bits f → Prop} (h : NondetFloat.mul a b Q) : mul a b Q := realize_of_nondet h
theorem fma_of_nondet {a b c : Bits f} {Q : Bits f → Prop} (h : NondetFloat.fma a b c Q) : fma a b c Q := realize_of_nondet h

theorem add_intro {a b : Bits f} {x y : Rat} {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (k : ∀ r : Bits f, NearestRounds f (x + y)
      (if a.sign = b.sign then some a.sign else none) r → Q r) : add a b Q := by
  unfold add realize; rw [toVal ha, toVal hb]; exact k

theorem sub_intro {a b : Bits f} {x y : Rat} {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (k : ∀ r : Bits f, NearestRounds f (x - y)
      (if a.sign = !b.sign then some a.sign else none) r → Q r) : sub a b Q := by
  unfold sub add realize; rw [toVal ha, bits_val_neg_fin (toVal hb)]
  exact fun r hr => k r (by simpa [NearestRounds, Rat.sub_eq_add_neg] using hr)

theorem mul_intro {a b : Bits f} {x y : Rat} {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (k : ∀ r : Bits f, NearestRounds f (x * y) (some (a.sign ^^ b.sign)) r → Q r) : mul a b Q := by
  unfold mul realize; rw [toVal ha, toVal hb]; exact k

theorem fma_intro {a b c : Bits f} {x y z : Rat} {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y) (hc : c.toRat? = some z)
    (k : ∀ r : Bits f, NearestRounds f (x * y + z)
      (if (a.sign ^^ b.sign) = c.sign then some (a.sign ^^ b.sign) else none) r → Q r) :
    fma a b c Q := by
  unfold fma realize; rw [toVal ha, toVal hb, toVal hc]; exact k

theorem add_exact {a b : Bits f} {x y q : Rat} {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y) (hq : x + y = q) (hrep : Representable f q)
    (k : ∀ r : Bits f, r.toRat? = some q → Q r) : add a b Q :=
  add_of_nondet (NondetFloat.add_exact ha hb hq hrep k)

theorem sub_exact {a b : Bits f} {x y q : Rat} {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y) (hq : x - y = q) (hrep : Representable f q)
    (k : ∀ r : Bits f, r.toRat? = some q → Q r) : sub a b Q :=
  sub_of_nondet (nondet_sub_exact ha hb hq hrep k)

theorem mul_exact {a b : Bits f} {x y q : Rat} {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y) (hq : x * y = q) (hrep : Representable f q)
    (k : ∀ r : Bits f, r.toRat? = some q → Q r) : mul a b Q :=
  mul_of_nondet (nondet_mul_exact ha hb hq hrep k)

theorem fma_exact {a b c : Bits f} {x y z q : Rat} {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y) (hc : c.toRat? = some z)
    (hq : x * y + z = q) (hrep : Representable f q)
    (k : ∀ r : Bits f, r.toRat? = some q → Q r) : fma a b c Q :=
  fma_of_nondet (nondet_fma_exact ha hb hc hq hrep k)

/-- Half-ULP error bound for `NearestRounds`: `|rv - q| ≤ 2^(e - 1)`. -/
theorem rounds_err_le_half_zpow {q : Rat} {zs : Option Bool} {r : Bits f} {e : Int}
    (he_lo : f.minExponent ≤ e) (he_hi : e ≤ emax f - (f.mantissaBitsWithoutImplicit : Int))
    (hmax : q.abs ≤ maxFinite f) (hbin : q.abs ≤ (2 : Rat) ^ (e + f.mantissaBits))
    (hr : NearestRounds f q zs r) :
    ∃ rv : Rat, r.toRat? = some rv ∧
      ((q / (2 : Rat) ^ e).floor : Rat) * (2 : Rat) ^ e ≤ rv ∧
      rv ≤ ((q / (2 : Rat) ^ e).ceil : Rat) * (2 : Rat) ^ e ∧
      (rv - q).abs ≤ (2 : Rat) ^ (e - 1) := by
  have ⟨hfl_rep, hcl_rep⟩ := floor_ceil_representable he_lo he_hi hmax hbin
  obtain ⟨rv, hrv, h1, h2, _⟩ := rounds_bracket_zpow he_lo he_hi hmax hbin hr.1
  have := hr.2 rv hrv _ hfl_rep; have := hr.2 rv hrv _ hcl_rep
  have := two_mul_zpow_sub_one e
  have hce := Rat.intCast_le_intCast.mpr
    (Rat.ceil_le_iff.mpr (Rat.le_of_lt (Rat.lt_floor_add_one (q / (2 : Rat) ^ e))))
  rw [Rat.intCast_add, Rat.intCast_one] at hce
  have := Rat.mul_le_mul_of_nonneg_right hce (zpow_nonneg e)
  have hmul : (q / (2 : Rat) ^ e) * (2 : Rat) ^ e = q := Rat.div_mul_cancel (zpow_ne_zero e)
  have := Rat.mul_le_mul_of_nonneg_right (Rat.floor_le (q / (2 : Rat) ^ e)) (zpow_nonneg e)
  have := Rat.mul_le_mul_of_nonneg_right (Rat.le_ceil (x := q / (2 : Rat) ^ e)) (zpow_nonneg e)
  exact ⟨rv, hrv, h1, h2, by grind [Rat.abs]⟩

/-- Relative half-ULP error bound for `NearestRounds` on normal-range values: `|rv - q| ≤ u f * |q|`. -/
theorem rounds_err_le_u_mul {q : Rat} {zs : Option Bool} {r : Bits f}
    (hlo : minNormal f ≤ q.abs) (hmax : q.abs ≤ maxFinite f)
    (hr : NearestRounds f q zs r) :
    ∃ rv : Rat, r.toRat? = some rv ∧ (rv - q).abs ≤ u f * q.abs := by
  obtain ⟨e, he_lo, he_hi, hbin, hnorm, _⟩ := exists_ulpExp hmax
  obtain ⟨rv, hrv, _, _, herr⟩ := rounds_err_le_half_zpow he_lo he_hi hmax hbin hr
  have hle : (2 : Rat) ^ (e - 1) ≤ u f * q.abs := by
    rw [show (2 : Rat) ^ (e - 1) = u f * (2 : Rat) ^ (e + f.mantissaBitsWithoutImplicit) by
      rw [u, ← zpow_add_two, Format.mantissaBits]; congr 1; omega]
    exact Rat.mul_le_mul_of_nonneg_left (hnorm hlo).1 (Rat.le_of_lt (u_pos f))
  exact ⟨rv, hrv, Rat.le_trans herr hle⟩

theorem rounds_err_le_u_add_eta {q : Rat} {zs : Option Bool} {r : Bits f}
    (hmax : q.abs ≤ maxFinite f) (hr : NearestRounds f q zs r) :
    ∃ rv : Rat, r.toRat? = some rv ∧ (rv - q).abs ≤ u f * q.abs + eta f / 2 := by
  by_cases hnorm : minNormal f ≤ q.abs
  · obtain ⟨rv, hrv, herr⟩ := rounds_err_le_u_mul hnorm hmax hr
    have := eta_pos f; exact ⟨rv, hrv, by grind⟩
  · obtain ⟨e, he_lo, he_hi, hbin, _, hsub⟩ := exists_ulpExp hmax
    obtain ⟨rv, hrv, _, _, herr⟩ := rounds_err_le_half_zpow he_lo he_hi hmax hbin hr
    rw [hsub (by grind), show (2 : Rat) ^ (f.minExponent - 1) = eta f / 2 by
      rw [eta, zpow_sub_two, Rat.zpow_one]] at herr
    have := Rat.mul_nonneg (Rat.le_of_lt (u_pos f)) (show 0 ≤ q.abs by grind [Rat.abs])
    exact ⟨rv, hrv, by grind⟩

theorem rounds_err_le_u_of_quantum {k : Int} {zs : Option Bool} {r : Bits f}
    (hmax : ((k : Rat) * eta f).abs ≤ maxFinite f)
    (hr : NearestRounds f ((k : Rat) * eta f) zs r) :
    ∃ rv : Rat, r.toRat? = some rv ∧ (rv - (k : Rat) * eta f).abs ≤ u f * ((k : Rat) * eta f).abs := by
  by_cases hnorm : minNormal f ≤ ((k : Rat) * eta f).abs
  · exact rounds_err_le_u_mul hnorm hmax hr
  · have := Rat.mul_nonneg (Rat.le_of_lt (u_pos f)) (show 0 ≤ ((k : Rat) * eta f).abs by grind [Rat.abs])
    exact ⟨_, NondetFloat.Rounds.exact (representable_of_subnormal_quantum (by grind)) hr.1, by grind [Rat.abs]⟩

end NearestRules
end Nearest

/-! ## Sterbenz's Lemma (All 6 Rounding Modes: `NondetFloat` & `NondetNormalFloat`) -/

section Sterbenz
variable {f : Format}

/-- Pure grid form of Sterbenz's Lemma: for any two representable floats `x, y` with
`y / 2 ≤ x ≤ 2 * y`, `x - y` is exactly representable (including subnormals). -/
theorem sterbenz_representable {x y : Rat}
    (hx : Representable f x) (hy : Representable f y)
    (hlo : y / 2 ≤ x) (hhi : x ≤ 2 * y) :
    Representable f (x - y) := by
  suffices ∀ {u v : Rat}, Representable f u → Representable f v →
      0 ≤ v → v ≤ u → u ≤ 2 * v → Representable f (u - v) by
    rcases Rat.le_total (a := y) (b := x) with hle | hle
    · exact this hx hy (by grind) hle hhi
    · simpa [Rat.neg_sub] using representable_neg (this hy hx (by grind) hle (by grind))
  intro u v hu hv hv0 hvu hu2v
  by_cases hvz : v = 0
  · subst hvz; rw [show u - 0 = 0 by grind]; exact representable_zero f
  obtain ⟨bv, hbv⟩ := hv
  obtain ⟨kv, ev, hqv, hev_lo, _, hkv_lt, hkv_norm, hkv_sub⟩ := bits_toRat?_tight hbv
  obtain ⟨ku, hqu⟩ : ∃ ku : Int, u = (ku : Rat) * (2 : Rat) ^ ev := by
    apply representable_mul_zpow_of_ge hu hev_lo
    by_cases hsub : v.abs < minNormal f
    · exact Or.inr (Or.inl (hkv_sub hsub).1)
    · right; right
      have hv_ge : (2 : Rat) ^ (ev + f.mantissaBitsWithoutImplicit) ≤ v.abs := by
        rw [hqv, rat_abs_scaled, zpow_add_two, ← nat_two_pow_eq_zpow, Rat.mul_comm]
        exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (hkv_norm (by grind))) (zpow_nonneg ev)
      grind [Rat.abs]
  have hdiff : u - v = ((ku - kv : Int) : Rat) * (2 : Rat) ^ ev := by rw [hqu, hqv, Rat.intCast_sub]; grind
  have hdiff_le : (u - v).abs ≤ v.abs := by grind [Rat.abs]
  have hk_le : (ku - kv).natAbs ≤ kv.natAbs := by
    rw [hdiff, hqv, rat_abs_scaled, rat_abs_scaled] at hdiff_le
    exact Rat.natCast_le_natCast.mp (le_of_mul_zpow_le hdiff_le)
  rw [hdiff]
  exact representable_of_scaled hev_lo (by omega)
    (by rw [← hdiff]; exact Rat.le_trans hdiff_le (NondetFloat.Representable.abs_le_maxFinite ⟨bv, hbv⟩))

/-- **Sterbenz's Lemma (`NondetFloat`, all 6 rounding modes):**
If `y / 2 ≤ x ≤ 2 * y`, then `sub a b` is 100% exact (`r = x - y`) across all 6 rounding modes
(including subnormals). -/
theorem sterbenz_nondet {a b : Bits f} {x y : Rat}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hlo : y / 2 ≤ x) (hhi : x ≤ 2 * y) :
    NondetFloat.sub a b (fun r => r.toRat? = some (x - y)) :=
  nondet_sub_exact ha hb rfl (sterbenz_representable ⟨a, ha⟩ ⟨b, hb⟩ hlo hhi) (fun _ h => h)

/-- Signed Sterbenz's Lemma (`NondetFloat`, all 6 rounding modes): works for both positive and
negative same-sign floats `a, b` with `|y| / 2 ≤ |x| ≤ 2 * |y|` and `0 ≤ x * y`. -/
theorem sterbenz_signed_nondet {a b : Bits f} {x y : Rat}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hsame : 0 ≤ x * y) (hlo : y.abs / 2 ≤ x.abs) (hhi : x.abs ≤ 2 * y.abs) :
    NondetFloat.sub a b (fun r => r.toRat? = some (x - y)) := by
  have hsign : (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0) := Classical.byContradiction fun h => by
    have : 0 < (-x) * y ∨ 0 < x * (-y) := by
      rcases Rat.le_total (a := 0) (b := y) with hy0 | hy0
      · left; exact Rat.mul_pos (by grind) (by grind)
      · right; exact Rat.mul_pos (by grind) (by grind)
    grind
  have hrep : Representable f (x - y) := by
    rcases hsign with ⟨_, _⟩ | ⟨_, _⟩
    · exact sterbenz_representable ⟨a, ha⟩ ⟨b, hb⟩ (by grind [Rat.abs]) (by grind [Rat.abs])
    · simpa [show -((-x) - (-y)) = x - y by grind] using representable_neg
        (sterbenz_representable (representable_neg ⟨a, ha⟩) (representable_neg ⟨b, hb⟩)
          (by grind [Rat.abs]) (by grind [Rat.abs]))
  exact nondet_sub_exact ha hb rfl hrep (fun _ h => h)

/-- **Sterbenz's Lemma (`NondetNormalFloat`, all 6 rounding modes + all MXCSR/FPCR flush states):**
Whenever `y / 2 ≤ x ≤ 2 * y` and `x - y` is normal or zero, `NondetNormalFloat.sub a b` is 100%
exact (`r = x - y`) regardless of `DAZ`/`FTZ`. -/
theorem sterbenz_normal {a b : Bits f} {x y : Rat}
    (ha : a.toNormalRat? = some x) (hb : b.toNormalRat? = some y)
    (hlo : y / 2 ≤ x) (hhi : x ≤ 2 * y)
    (hnorm : x = y ∨ minNormal f ≤ (x - y).abs) :
    NondetNormalFloat.sub a b (fun r => r.toNormalRat? = some (x - y)) :=
  NondetNormalFloat.add_exact ha (bits_toNormalRat?_neg hb) (by grind)
    (normalRep_iff_representable.mpr
      ⟨sterbenz_representable ⟨a, bits_toNormalRat?_toRat? ha⟩ ⟨b, bits_toNormalRat?_toRat? hb⟩ hlo hhi, by grind⟩)
    (fun _ h => h)

end Sterbenz
end Eft
