/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.RNEPortaFloat
public import Kraken.Float.RNEPortaFloatLattice
public import Kraken.Float.ArchFloatCore
public import Kraken.Float.NondetFloat.Lemmas

@[expose] public section

/-!
# Veltkamp Splitting & Dekker's FMA-Free `TwoProd` under `RNEPortaFloat`

Machine-checked formalization of Veltkamp splitting (`veltkampSplitProg`, `veltkampSplit_exact`),
Dekker's FMA-free `TwoProd` (`dekker_partial_products_exact`, `dekkerTwoProdProg`,
`dekkerTwoProd_exact`), and a concrete `binary32` directed-rounding (`RUP`) counterexample
(`veltkampSplit_rup_counterexample_binary32`, `veltkampSplit_rup_counterexample_exists_binary32`).
-/

namespace DekkerSplit

open Float.Model UnpackedFloat
open NondetFloatCore hiding Format

/-! ## 1. Program Definitions (`RNEPortaFloat`, Native CPS) -/

/-- Veltkamp splitting shift `s = ⌈p / 2⌉ = (p + 1) / 2` (`27` for `F64`, `12` for `F32`). -/
def veltkampShift (f : Format) : Nat := (f.mantissaBits + 1) / 2

/-- Veltkamp splitting multiplier `2^s + 1` (`134217729` for `F64`, `4097` for `F32`). -/
def veltkampFactor (f : Format) : Rat := (2 : Rat) ^ (veltkampShift f : Int) + 1

/-- Veltkamp splitting in `RNEPortaFloat`:
`c := x * (2^s + 1)`, `t := c - x`, `x_hi := c - t`, `x_lo := x - x_hi`. -/
def veltkampSplitProg {f : Format} (x : Bits f) : WP (Bits f × Bits f) := fun Q =>
  RNEPortaFloat.ofRat (veltkampFactor f) fun factor =>
  RNEPortaFloat.mul x factor fun c =>
  RNEPortaFloat.sub c x fun t =>
  RNEPortaFloat.sub c t fun x_hi =>
  RNEPortaFloat.sub x x_hi fun x_lo =>
  Q (x_hi, x_lo)

/-- Dekker's FMA-free `TwoProd` in `RNEPortaFloat`: computes `(p, e)` with `p + e = x * y`. -/
def dekkerTwoProdProg {f : Format} (x y : Bits f) : WP (Bits f × Bits f) := fun Q =>
  RNEPortaFloat.mul x y fun p =>
  veltkampSplitProg x fun (x_hi, x_lo) =>
  veltkampSplitProg y fun (y_hi, y_lo) =>
  RNEPortaFloat.mul x_hi y_hi fun t1 =>
  RNEPortaFloat.sub t1 p fun t2 =>
  RNEPortaFloat.mul x_hi y_lo fun t3 =>
  RNEPortaFloat.add t2 t3 fun t4 =>
  RNEPortaFloat.mul x_lo y_hi fun t5 =>
  RNEPortaFloat.add t4 t5 fun t6 =>
  RNEPortaFloat.mul x_lo y_lo fun t7 =>
  RNEPortaFloat.add t6 t7 fun e =>
  Q (p, e)

/-! ## 2. Private Grid, ULP, & `RNEPortaFloat` Helpers -/

private abbrev p2 (e : Int) : Rat := (2 : Rat) ^ e
local notation:max "m(" f ")" => Format.mantissaBitsWithoutImplicit f
local notation:max "p(" f ")" => Format.mantissaBits f
local macro "p_omega" : tactic => `(tactic| (unfold Format.mantissaBits at *; omega))

section Helpers
variable {f : Format}

private theorem p2_0 : p2 0 = 1 := Rat.zpow_zero 2
private theorem p2_1 : p2 1 = 2 := Rat.zpow_one 2
private theorem p2_pos (e : Int) : 0 < p2 e := Rat.zpow_pos (by decide)
private theorem p2_nn (e : Int) : 0 ≤ p2 e := Rat.le_of_lt (p2_pos e)
private theorem p2_ne (e : Int) : p2 e ≠ 0 := Rat.ne_of_gt (p2_pos e)
private theorem p2_add (a b : Int) : p2 (a + b) = p2 a * p2 b := Rat.zpow_add (by decide) a b
private theorem nat_p2 (n : Nat) : ((2 ^ n : Nat) : Rat) = p2 n := by simp [Rat.zpow_natCast]
private theorem p2_mul_pow (n : Nat) (e : Int) : ((2 ^ n : Nat) : Rat) * p2 e = p2 (e + n) := by
  rw [nat_p2, ← p2_add]; congr 1; omega

private theorem mul_le_r {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc
private theorem mul_le_l {a b c : Rat} (h : b ≤ c) (ha : 0 ≤ a) : a * b ≤ a * c :=
  Rat.mul_le_mul_of_nonneg_left h ha
private theorem mul_p2_le {a b : Nat} {e : Int} (h : a ≤ b) : (a : Rat) * p2 e ≤ (b : Rat) * p2 e :=
  mul_le_r (Rat.natCast_le_natCast.mpr h) (p2_nn e)
private theorem mul_p2_lt {a b : Nat} {e : Int} (h : a < b) : (a : Rat) * p2 e < (b : Rat) * p2 e :=
  Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr h) (p2_pos e)

private theorem p2_mono {a b : Int} (h : a ≤ b) : p2 a ≤ p2 b := by
  let k := (b - a).toNat; rw [show b = a + k by omega, p2_add]
  simpa [Rat.zpow_natCast] using mul_le_l (Rat.natCast_le_natCast.mpr (Nat.one_le_two_pow (n := k)))
    (p2_nn a)

private theorem p2_strict {a b : Int} (h : a < b) : p2 a < p2 b := by
  have := Rat.mul_lt_mul_of_pos_left (by decide : (1 : Rat) < 2) (p2_pos a)
  have := p2_mono (show a + 1 ≤ b by omega)
  have := p2_add a 1; rw [p2_1] at this; grind

private theorem p2_lt_iff {a b : Int} : p2 a < p2 b ↔ a < b :=
  ⟨fun h => Classical.byContradiction fun _ => by have := p2_mono (show b ≤ a by omega); grind,
   p2_strict⟩

private theorem two_p2 (e : Int) : 2 * p2 (e - 1) = p2 e := by
  have h := p2_add 1 (e - 1); rw [p2_1, show 1 + (e - 1) = e by omega] at h; exact h.symm

private theorem p2_sum4_lt {a b c d : Rat} {E : Int}
    (ha : a ≤ p2 (E - 2)) (hb : b ≤ p2 (E - 1)) (hc : c ≤ p2 (E - 1)) (hd : d ≤ p2 (E - 2)) :
    a + b + c + d < p2 (E + 1) := by
  have h1 := two_p2 (E - 1); rw [show E - 1 - 1 = E - 2 by omega] at h1
  have := two_p2 E; have h3 := two_p2 (E + 1); rw [show E + 1 - 1 = E by omega] at h3
  have := p2_pos (E - 1); grind

private theorem p2_sum3_lt {a b c : Rat} {E : Int}
    (ha : a ≤ p2 (E - 2)) (hb : b ≤ p2 E) (hc : c ≤ p2 (E - 2)) : a + b + c < p2 (E + 1) := by
  have h1 := two_p2 (E - 1); rw [show E - 1 - 1 = E - 2 by omega] at h1
  have := two_p2 E; have h3 := two_p2 (E + 1); rw [show E + 1 - 1 = E by omega] at h3
  have := p2_pos (E - 1); grind

private theorem two_pow_p (f : Format) : 2 ^ p(f) = 2 * 2 ^ m(f) := by
  rw [Format.mantissaBits, Nat.pow_add, Nat.pow_one]

private theorem bias_pos (f : Format) :
    1 ≤ f.exponentBias ∧ 2 ^ f.exponentBits = 2 * (f.exponentBias + 1) := by
  have := f.he; have := Nat.one_lt_two_pow (n := f.exponentBits - 1) (by omega)
  have : 2 ^ f.exponentBits = 2 * 2 ^ (f.exponentBits - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  unfold Format.exponentBias; omega

private theorem minExp_eq (f : Format) : f.minExponent = emin f - (m(f) : Int) := by
  unfold Format.minExponent Format.mantissaBits emin Format.exponentBias
  have : (2 : Int) ^ (f.exponentBits - 1) = ((2 ^ (f.exponentBits - 1) : Nat) : Int) := by simp
  have := Nat.one_lt_two_pow (n := f.exponentBits - 1) (by have := f.he; omega); omega

private theorem emin_le_emax (f : Format) : emin f ≤ emax f := by
  have := (bias_pos f).1; unfold emin emax; omega

private theorem maxFinite_lt_p2 (f : Format) : maxFinite f < p2 (emax f + 1) := by
  have := Nat.one_le_two_pow (n := p(f))
  have h1 := mul_p2_lt (e := emax f - m(f)) (show 2 ^ p(f) - 1 < 2 ^ p(f) by omega)
  rw [p2_mul_pow] at h1
  simpa [maxFinite, show emax f - m(f) + p(f) = emax f + 1 by p_omega] using h1

private theorem abs_mul (x y : Rat) : (x * y).abs = x.abs * y.abs := by
  rcases Rat.le_total (a := 0) (b := x) with hx | hx <;>
  rcases Rat.le_total (a := 0) (b := y) with hy | hy <;>
  (first | have := Rat.mul_nonneg hx hy | have := Rat.mul_nonneg hx (show 0 ≤ -y by grind)
         | have := Rat.mul_nonneg (show 0 ≤ -x by grind) hy
         | have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -y by grind)) <;>
  grind [Rat.abs]

private theorem abs_int (k : Int) : (k : Rat).abs = (k.natAbs : Rat) := by
  rcases Int.le_total 0 k with hk | hk
  · rw [Rat.abs_of_nonneg (by simpa using Rat.intCast_le_intCast.mpr hk), ← Rat.intCast_natCast,
      Int.natAbs_of_nonneg hk]
  · rw [Rat.abs_of_nonpos (by simpa using Rat.intCast_le_intCast.mpr hk), ← Rat.intCast_natCast,
      Int.ofNat_natAbs_of_nonpos hk, Rat.intCast_neg]

private theorem abs_sc (k e : Int) : ((k : Rat) * p2 e).abs = (k.natAbs : Rat) * p2 e := by
  rw [abs_mul, abs_int, Rat.abs_of_nonneg (p2_nn e)]

private theorem sc_natAbs_lt {k e : Int} {B : Nat}
    (h : ((k : Rat) * p2 e).abs < (B : Rat) * p2 e) : k.natAbs < B := by
  rw [abs_sc] at h; exact Classical.byContradiction fun _ => by
    have := mul_p2_le (e := e) (by omega : B ≤ k.natAbs); grind

private theorem sc_natAbs_le {k e : Int} {B : Nat}
    (h : ((k : Rat) * p2 e).abs ≤ (B : Rat) * p2 e) : k.natAbs ≤ B := by
  rw [abs_sc] at h; exact Classical.byContradiction fun _ => by
    have := mul_p2_lt (e := e) (by omega : B < k.natAbs); grind

private theorem shift_exp {q : Rat} {e1 e2 : Int}
    (hq : ∃ k : Int, q = (k : Rat) * p2 e2) (hle : e1 ≤ e2) : ∃ k : Int, q = (k : Rat) * p2 e1 := by
  obtain ⟨k, rfl⟩ := hq
  exact ⟨k * (2 ^ (e2 - e1).toNat : Nat), by
    rw [Rat.intCast_mul, Rat.intCast_natCast, nat_p2, Rat.mul_assoc, ← p2_add]; congr 2; omega⟩

private theorem sc_abs_lt {q : Rat} {k e : Int} {n : Nat}
    (hq : q = (k : Rat) * p2 e) (hk : k.natAbs < 2 ^ n) : q.abs < p2 (e + n) := by
  rw [hq, abs_sc, ← p2_mul_pow]; exact mul_p2_lt hk

private theorem sc_abs_le {q : Rat} {k e : Int} {n : Nat}
    (hq : q = (k : Rat) * p2 e) (hk : k.natAbs ≤ 2 ^ n) : q.abs ≤ p2 (e + n) := by
  rw [hq, abs_sc, ← p2_mul_pow]; exact mul_p2_le hk

private theorem sc_abs_ge {q : Rat} {k e : Int} {n : Nat}
    (hq : q = (k : Rat) * p2 e) (hk : 2 ^ n ≤ k.natAbs) : p2 (e + n) ≤ q.abs := by
  rw [hq, abs_sc, ← p2_mul_pow]; exact mul_p2_le hk

private theorem toVal {a : Bits f} {x : Rat} (h : a.toRat? = some x) : a.val = .fin a.sign x :=
  NondetFloat.Bits.toRat?_eq_some_iff.mp h

private theorem val_neg_fin {a : Bits f} {s : Bool} {x : Rat}
    (hv : a.val = .fin s x) : a.neg.val = .fin (!s) (-x) := by
  have hnb : f.numBits = 1 + f.exponentBits + m(f) := rfl
  have hmsb : (Bits.signMask f).raw.msb = true := by
    have := f.he; simp [Bits.signMask, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_intMin, hnb]
    omega
  have hlow {i : Nat} (hi : i < f.exponentBits + m(f)) :
      (Bits.signMask f).raw.getLsbD i = false := by
    simp [Bits.signMask, BitVec.getLsbD_intMin, hnb]; omega
  have hs : a.neg.sign = !a.sign := by simp [Bits.sign, Bits.neg, hmsb]
  have he : a.neg.exp = a.exp := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Bits.exp, unpackExponent, Bits.neg, hi, hlow (i := m(f) + i) (by omega)]
  have hm : a.neg.mant = a.mant := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Bits.mant, unpackMantissa, Bits.neg, hi, hlow (i := i) (by omega)]
  unfold Bits.val at hv ⊢; rw [he, hm, hs]; grind

private theorem rep_neg {q : Rat} (h : Representable f q) : Representable f (-q) :=
  let ⟨a, ha⟩ := h; ⟨a.neg, by simp [Bits.toRat?, val_neg_fin (toVal ha)]⟩

private theorem rep_abs_iff {q : Rat} : Representable f q.abs ↔ Representable f q := by
  rcases Rat.le_total (a := 0) (b := q) with h | h
  · rw [Rat.abs_of_nonneg h]
  · rw [Rat.abs_of_nonpos h]; exact ⟨fun hn => by simpa using rep_neg hn, rep_neg⟩

private theorem pack_pos (e : BitVec f.exponentBits) (m : BitVec (m(f))) :
    (Bits.mk (packComponents f .positive e m)).sign = false := by
  simp [Bits.sign, packComponents, BitVec.msb_append, Sign.toBitVec]

private theorem rep_of_sc {k e : Int} (he : f.minExponent ≤ e) (hk : k.natAbs < 2 ^ p(f))
    (hmax : ((k : Rat) * p2 e).abs ≤ maxFinite f) : Representable f ((k : Rat) * p2 e) := by
  rw [← rep_abs_iff, abs_sc]; rw [abs_sc] at hmax
  generalize k.natAbs = n at hk hmax ⊢
  by_cases hn0 : n = 0
  · subst hn0
    have hz : Representable f 0 := ⟨Bits.zero f false, NondetFloat.Bits.toRat?_zero f false⟩
    simpa using hz
  have h2p := two_pow_p f; have ⟨hbias, h2e⟩ := bias_pos f
  have hlt_k : n < 2 ^ (n.log2 + 1) := (Nat.log2_lt hn0).mp (Nat.lt_succ_self _)
  have hk_le : n.log2 ≤ m(f) := Classical.byContradiction fun _ => by
    have := Nat.log2_self_le hn0
    have : 2 ^ p(f) ≤ 2 ^ n.log2 := Nat.pow_le_pow_right (by omega) (by p_omega)
    omega
  let sh := m(f) - n.log2
  by_cases hsub : e - sh < f.minExponent
  · let d := (e - f.minExponent).toNat
    have hn'_lt : n * 2 ^ d < 2 ^ m(f) := by
      have := Nat.mul_lt_mul_of_pos_right hlt_k (Nat.one_le_two_pow (n := d))
      rw [← Nat.pow_add] at this
      exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
    refine ⟨⟨packComponents f .positive 0#_ (.ofNat _ (n * 2 ^ d))⟩, ?_⟩
    simp [Bits.toRat?, Bits.val, Bits.exp, Bits.mant, pack_pos,
      show ((0#f.exponentBits) == -1#_) = false by
        simp [BitVec.neg_one_eq_allOnes, ← BitVec.toNat_inj]; omega,
      Nat.mod_eq_of_lt (show n * 2 ^ d < 2 ^ m(f) from hn'_lt)]
    rw [Rat.mul_assoc, ← Rat.zpow_natCast, ← p2_add]; congr 2; omega
  · let n' := n * 2 ^ sh; let e' := e - sh
    have hpow : 2 ^ n.log2 * 2 ^ sh = 2 ^ m(f) := by rw [← Nat.pow_add]; congr 1; omega
    have hn'_lo : 2 ^ m(f) ≤ n' := hpow ▸ Nat.mul_le_mul_right _ (Nat.log2_self_le hn0)
    have hn'_hi : n' < 2 * 2 ^ m(f) := by
      have := Nat.mul_lt_mul_of_pos_right hlt_k (Nat.one_le_two_pow (n := sh))
      rwa [Nat.pow_succ', Nat.mul_assoc, hpow] at this
    have hval : (n' : Rat) * p2 e' = (n : Rat) * p2 e := by
      rw [show (n' : Rat) = (n : Rat) * p2 sh by simp [n', Rat.zpow_natCast],
        Rat.mul_assoc, ← p2_add]; congr 2; omega
    have he'_le : e' ≤ emax f - m(f) := Classical.byContradiction fun _ => by
      have := p2_mono (show emax f + 1 ≤ e' + m(f) by omega)
      have : p2 (e' + m(f)) ≤ (n' : Rat) * p2 e' := by rw [← p2_mul_pow]; exact mul_p2_le hn'_lo
      have := maxFinite_lt_p2 f; grind
    have hmin := minExp_eq f; let expNat := (e' + f.exponentBias + m(f)).toNat
    have hexp_pos : 1 ≤ e' + f.exponentBias + m(f) := by unfold emin at hmin; omega
    have hexp_hi : e' + f.exponentBias + m(f) ≤ 2 * f.exponentBias := by
      unfold emax at he'_le; omega
    refine ⟨⟨packComponents f .positive (.ofNat _ expNat) (.ofNat _ (n' - 2 ^ m(f)))⟩, ?_⟩
    simp [Bits.toRat?, Bits.val, Bits.exp, Bits.mant, pack_pos,
      show ((BitVec.ofNat f.exponentBits expNat) == -1#_) = false by
        simp [BitVec.neg_one_eq_allOnes, ← BitVec.toNat_inj,
          Nat.mod_eq_of_lt (show expNat < 2 ^ f.exponentBits by omega)]; omega,
      show ((BitVec.ofNat f.exponentBits expNat) == 0#_) = false by
        simp [← BitVec.toNat_inj,
          Nat.mod_eq_of_lt (show expNat < 2 ^ f.exponentBits by omega)]; omega,
      Nat.mod_eq_of_lt (show expNat < 2 ^ f.exponentBits by omega),
      Nat.mod_eq_of_lt (show n' - 2 ^ m(f) < 2 ^ m(f) by omega),
      show (expNat : Int) - f.exponentBias - m(f) = e' by omega]
    rw [show (2 : Rat) ^ m(f) + ((n' - 2 ^ m(f) : Nat) : Rat) = (n' : Rat) by
      simpa using congrArg (Nat.cast : Nat → Rat) (show 2 ^ m(f) + (n' - 2 ^ m(f)) = n' by omega),
      hval]

private theorem rep_of_sc_le {k e : Int} (he : f.minExponent ≤ e) (hk : k.natAbs ≤ 2 ^ p(f))
    (hmax : ((k : Rat) * p2 e).abs ≤ maxFinite f) : Representable f ((k : Rat) * p2 e) := by
  by_cases hlt : k.natAbs < 2 ^ p(f)
  · exact rep_of_sc he hlt hmax
  · have h2p := two_pow_p f; have := Nat.one_le_two_pow (n := m(f))
    rw [← rep_abs_iff, abs_sc]
    have hsh : (k.natAbs : Rat) * p2 e = (((2 ^ m(f) : Nat) : Int) : Rat) * p2 (e + 1) := by
      rw [show k.natAbs = 2 * 2 ^ m(f) by omega, Rat.intCast_natCast, Rat.natCast_mul,
        Rat.natCast_ofNat, p2_add, p2_1]; grind
    rw [hsh]; exact rep_of_sc (by omega) (by simpa using (by omega : 2 ^ m(f) < 2 ^ p(f)))
      (by rw [← hsh, ← abs_sc, Rat.abs_of_nonneg Rat.abs_nonneg]; exact hmax)

private theorem rep_p2 {e : Int} (he_lo : f.minExponent ≤ e) (he_hi : e ≤ emax f) :
    Representable f (p2 e) := by
  have h1lt := Nat.one_lt_two_pow (n := p(f)) (by have := f.hm; p_omega)
  have h2p := two_pow_p f; have := Nat.one_le_two_pow (n := m(f))
  simpa using rep_of_sc (k := 1) he_lo (by simpa using h1lt) (by
    rw [Rat.intCast_one, Rat.one_mul, Rat.abs_of_nonneg (p2_nn e), maxFinite,
      show p2 e = ((2 ^ m(f) : Nat) : Rat) * p2 (e - m(f)) by rw [p2_mul_pow]; congr 1; omega]
    exact Rat.le_trans (mul_p2_le (by omega)) (mul_le_l (p2_mono (by omega)) Rat.natCast_nonneg))

private theorem p2_le_maxF {e : Int} (he_lo : f.minExponent ≤ e) (he_hi : e ≤ emax f) :
    p2 e ≤ maxFinite f := by
  have h1 := NondetFloat.Representable.abs_le_maxFinite (rep_p2 he_lo he_hi)
  rwa [Rat.abs_of_nonneg (p2_nn e)] at h1

private theorem rep_of_sc_lt {q : Rat} {k e : Int} (hq : q = (k : Rat) * p2 e)
    (he : f.minExponent ≤ e) (hlt : q.abs < p2 (e + p(f))) (hovf : e + p(f) ≤ emax f) :
    Representable f q :=
  hq ▸ rep_of_sc he (sc_natAbs_lt (hq ▸ p2_mul_pow p(f) e ▸ hlt)) (by
    rw [← hq]; exact Rat.le_trans (Rat.le_of_lt hlt) (p2_le_maxF (by p_omega) hovf))

private theorem rep_maxF (f : Format) : Representable f (maxFinite f) := by
  have h1 : maxFinite f = (((2 ^ p(f) - 1 : Nat) : Int) : Rat) * p2 (emax f - m(f)) := by
    rw [maxFinite, Rat.intCast_natCast]
  have := Nat.one_le_two_pow (n := p(f))
  have hmin : f.minExponent ≤ emax f - m(f) := by rw [minExp_eq]; have := emin_le_emax f; omega
  exact h1 ▸ rep_of_sc hmin (by simp; omega)
    (by rw [← h1, maxFinite, Rat.abs_of_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (p2_nn _))]
        exact Rat.le_refl)

private theorem rep_mul_p2_of_ge {q : Rat} {e : Int}
    (hrep : Representable f q) (hge : p2 (e + m(f)) ≤ q.abs) : ∃ k : Int, q = (k : Rat) * p2 e := by
  obtain ⟨a, ha⟩ := hrep; have hv := toVal ha; unfold Bits.val at hv
  have ⟨k0, e0, hq0, hk0_lt⟩ : ∃ k0 e0 : Int, q = (k0 : Rat) * p2 e0 ∧ k0.natAbs < 2 ^ p(f) := by
    split at hv
    · split at hv <;> cases hv
    · simp only [Val.fin.injEq, true_and] at hv; subst hv
      have hmant_lt := a.mant.isLt; have h2p := two_pow_p f
      by_cases he0 : (a.exp == 0#_) = true <;> simp only [he0, ↓reduceIte, Bool.false_eq_true]
      · exact ⟨if a.sign then -(a.mant.toNat : Int) else a.mant.toNat, f.minExponent,
          by cases a.sign <;> simp [Rat.neg_mul, Rat.intCast_natCast],
          by cases a.sign <;> simp <;> omega⟩
      · let m0 := 2 ^ m(f) + a.mant.toNat
        exact ⟨if a.sign then -(m0 : Int) else m0, (a.exp.toNat : Int) - f.exponentBias - m(f),
          by cases a.sign <;> simp [m0, Rat.neg_mul, Rat.intCast_natCast],
          by cases a.sign <;> simp <;> omega⟩
  have hlt := p2_lt_iff.mp (show p2 (e + m(f)) < p2 (e0 + p(f)) by
    have := sc_abs_lt hq0 hk0_lt; grind)
  exact shift_exp ⟨k0, hq0⟩ (by p_omega)

private theorem exists_ulpExp {q : Rat} (hmax : q.abs ≤ maxFinite f) (hnorm : minNormal f ≤ q.abs) :
    ∃ e : Int, f.minExponent ≤ e ∧ e ≤ emax f - m(f) ∧ p2 (e + m(f)) ≤ q.abs ∧
      q.abs < p2 (e + p(f)) := by
  suffices ∀ n : Nat, p2 (emin f) ≤ q.abs → q.abs < p2 (emin f + n) →
      ∃ d : Nat, d < n ∧ p2 (emin f + d) ≤ q.abs ∧ q.abs < p2 (emin f + d + 1) by
    have hmf := maxFinite_lt_p2 f
    have htop : q.abs < p2 (emin f + (2 * f.exponentBias : Nat)) := by
      have : emin f + ((2 * f.exponentBias : Nat) : Int) = emax f + 1 := by unfold emin emax; omega
      rw [this]; grind
    obtain ⟨d, hd, hlo, hhi⟩ := this (2 * f.exponentBias) hnorm htop
    refine ⟨emin f + d - m(f), by rw [minExp_eq]; omega, by unfold emin emax; omega, ?_, ?_⟩
    · rwa [show emin f + d - m(f) + m(f) = emin f + d by omega]
    · rwa [show emin f + d - m(f) + p(f) = emin f + d + 1 by p_omega]
  intro n; induction n with
  | zero => intro hlo hhi; simp at hhi; grind
  | succ n ih =>
    intro hlo hhi
    by_cases hmid : p2 (emin f + n) ≤ q.abs
    · exact ⟨n, Nat.lt_succ_self n, hmid, by
        rwa [show emin f + ((n + 1 : Nat) : Int) = emin f + n + 1 by omega] at hhi⟩
    · obtain ⟨d, hd, h1, h2⟩ := ih hlo (by grind); exact ⟨d, Nat.lt_succ_of_lt hd, h1, h2⟩

private theorem floor_ceil_rep {q : Rat} {e : Int}
    (he_lo : f.minExponent ≤ e) (he_hi : e ≤ emax f - m(f))
    (hmax : q.abs ≤ maxFinite f) (hbin : q.abs ≤ p2 (e + p(f))) :
    Representable f (((q / p2 e).floor : Rat) * p2 e) ∧
    Representable f (((q / p2 e).ceil : Rat) * p2 e) := by
  let t := q / p2 e
  have ht_mul : t.abs * p2 e = q.abs := by
    rw [← Rat.abs_of_nonneg (p2_nn e), ← abs_mul, Rat.div_mul_cancel (p2_ne e)]
  have hbound (N : Nat) (hN : t.abs ≤ (N : Rat)) : t.floor.natAbs ≤ N ∧ t.ceil.natAbs ≤ N := by
    have := Rat.floor_le t; have := Rat.le_ceil (x := t)
    have : -(N : Int) ≤ t.floor := Rat.le_floor_iff.mpr (by grind [Rat.abs])
    have : t.floor ≤ (N : Int) := Rat.intCast_le_intCast.mp (by grind [Rat.abs])
    have : t.ceil ≤ (N : Int) := Rat.ceil_le_iff.mpr (by grind [Rat.abs])
    have : -(N : Int) ≤ t.ceil := Rat.intCast_le_intCast.mp (by grind [Rat.abs]); omega
  have ⟨hfl, hcl⟩ := hbound (2 ^ p(f)) (Rat.le_of_mul_le_mul_right
    (by rw [ht_mul, p2_mul_pow]; exact hbin) (p2_pos e))
  have hrep {k : Int} (hka : k.natAbs ≤ 2 ^ p(f))
      (hsub : t.abs ≤ ((2 ^ p(f) - 1 : Nat) : Rat) → k.natAbs ≤ 2 ^ p(f) - 1) :
      Representable f ((k : Rat) * p2 e) := by
    refine rep_of_sc_le he_lo hka ?_; rw [abs_sc]
    by_cases he_eq : e = emax f - m(f)
    · rw [maxFinite, he_eq]
      exact mul_p2_le (hsub (Rat.le_of_mul_le_mul_right (by rw [ht_mul, he_eq]; exact hmax)
        (p2_pos e)))
    · by_cases hlt : k.natAbs < 2 ^ p(f)
      · rw [maxFinite]; exact Rat.le_trans (mul_p2_le (by omega))
          (mul_le_l (p2_mono he_hi) Rat.natCast_nonneg)
      · have h1 := p2_le_maxF (f := f) (e := emax f)
          (by rw [minExp_eq]; have := emin_le_emax f; omega) (Int.le_refl _)
        rw [show k.natAbs = 2 ^ p(f) by omega, p2_mul_pow]
        exact Rat.le_trans (p2_mono (by p_omega)) h1
  exact ⟨hrep hfl fun h => (hbound _ h).1, hrep hcl fun h => (hbound _ h).2⟩

private theorem rounds_abs_ge {q b : Rat} {zs : Option Bool} {r : Bits f}
    (hb : Representable f b) (hb0 : 0 ≤ b) (hle : b ≤ q.abs)
    (hmax : q.abs ≤ maxFinite f) (hr : RNEPortaFloat.Rounds f q zs r) :
    ∀ rv, r.toRat? = some rv → b ≤ rv.abs := fun rv hrv => by
  have hnd := RNEPortaFloatLattice.rnePorta_rounds_imp_nondetFloat hr
  rcases Rat.le_total (a := 0) (b := q) with hq0 | hq0
  · obtain ⟨_, hrv', _, _⟩ := NondetFloat.Rounds.mem_Icc hb (rep_maxF f)
      (by grind [Rat.abs]) (by grind [Rat.abs]) hnd
    rw [hrv] at hrv'; cases hrv'; grind [Rat.abs]
  · obtain ⟨_, hrv', _, _⟩ := NondetFloat.Rounds.mem_Icc (rep_neg (rep_maxF f)) (rep_neg hb)
      (by grind [Rat.abs]) (by grind [Rat.abs]) hnd
    rw [hrv] at hrv'; cases hrv'; grind [Rat.abs]

private theorem rne_exact {q : Rat} {zs : Option Bool} {r : Bits f}
    (hrep : Representable f q) (hr : RNEPortaFloat.Rounds f q zs r) : r.toRat? = some q :=
  NondetFloat.Rounds.exact hrep (RNEPortaFloatLattice.rnePorta_rounds_imp_nondetFloat hr)

private theorem rne_err_half {q : Rat} {zs : Option Bool} {r : Bits f} {e : Int}
    (he_lo : f.minExponent ≤ e) (he_hi : e ≤ emax f - m(f))
    (hmax : q.abs ≤ maxFinite f) (hbin : q.abs ≤ p2 (e + p(f)))
    (hr : RNEPortaFloat.Rounds f q zs r) :
    ∃ rv : Rat, r.toRat? = some rv ∧ (rv - q).abs ≤ p2 (e - 1) := by
  have ⟨hfl, hcl⟩ := floor_ceil_rep he_lo he_hi hmax hbin
  have hmul : (q / p2 e) * p2 e = q := Rat.div_mul_cancel (p2_ne e)
  have hlo : ((q / p2 e).floor : Rat) * p2 e ≤ q := by
    simpa [hmul] using mul_le_r (Rat.floor_le (q / p2 e)) (p2_nn e)
  have hhi : q ≤ ((q / p2 e).ceil : Rat) * p2 e := by
    simpa [hmul] using mul_le_r (Rat.le_ceil (x := q / p2 e)) (p2_nn e)
  obtain ⟨rv, hrv, _, _⟩ := NondetFloat.Rounds.mem_Icc hfl hcl hlo hhi
    (RNEPortaFloatLattice.rnePorta_rounds_imp_nondetFloat hr)
  have hr' : ∀ y, Representable f y → (rv - q).abs ≤ (y - q).abs := fun y hy => by
    unfold RNEPortaFloat.Rounds at hr; rw [toVal hrv] at hr; exact (hr.2.2 y hy).1
  have := hr' _ hfl; have := hr' _ hcl; have := two_p2 e
  have hce := Rat.intCast_le_intCast.mpr
    (Rat.ceil_le_iff.mpr (Rat.le_of_lt (Rat.lt_floor_add_one (q / p2 e))))
  rw [Rat.intCast_add, Rat.intCast_one] at hce
  have := mul_le_r hce (p2_nn e); exact ⟨rv, hrv, by grind [Rat.abs]⟩

private theorem rne_ofRat_exact {q : Rat} {Q : Bits f → Prop}
    (hrep : Representable f q) (k : ∀ r : Bits f, r.toRat? = some q → Q r) :
    RNEPortaFloat.ofRat q Q := fun r hr => k r (rne_exact hrep hr)

private theorem rne_mul_intro {a b : Bits f} {x y : Rat} {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (k : ∀ r : Bits f, RNEPortaFloat.Rounds f (x * y) (some (a.sign ^^ b.sign)) r → Q r) :
    RNEPortaFloat.mul a b Q := by
  unfold RNEPortaFloat.mul RNEPortaFloat.realize; rw [toVal ha, toVal hb]; exact k

private theorem rne_sub_intro {a b : Bits f} {x y : Rat} {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (k : ∀ r : Bits f, RNEPortaFloat.Rounds f (x - y)
      (if a.sign = !b.sign then some a.sign else none) r → Q r) :
    RNEPortaFloat.sub a b Q := by
  unfold RNEPortaFloat.sub RNEPortaFloat.add RNEPortaFloat.realize
  rw [toVal ha, val_neg_fin (toVal hb)]
  exact fun r hr => k r (by simpa [Rat.sub_eq_add_neg] using hr)

private theorem rne_add_exact {a b : Bits f} {x y q : Rat} {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y) (hq : x + y = q)
    (hrep : Representable f q) (k : ∀ r : Bits f, r.toRat? = some q → Q r) :
    RNEPortaFloat.add a b Q := by
  unfold RNEPortaFloat.add RNEPortaFloat.realize; rw [toVal ha, toVal hb]
  exact fun r hr => k r (rne_exact hrep (hq ▸ hr))

private theorem rne_sub_exact {a b : Bits f} {x y q : Rat} {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y) (hq : x - y = q)
    (hrep : Representable f q) (k : ∀ r : Bits f, r.toRat? = some q → Q r) :
    RNEPortaFloat.sub a b Q := rne_sub_intro ha hb fun r hr => k r (rne_exact hrep (hq ▸ hr))

private theorem rne_mul_exact {a b : Bits f} {x y q : Rat} {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y) (hq : x * y = q)
    (hrep : Representable f q) (k : ∀ r : Bits f, r.toRat? = some q → Q r) :
    RNEPortaFloat.mul a b Q := rne_mul_intro ha hb fun r hr => k r (rne_exact hrep (hq ▸ hr))

private theorem rne_mono {idl : Ideal} {Q Q' : Bits f → Prop}
    (h : ∀ r, Q r → Q' r) : RNEPortaFloat.realize f idl Q → RNEPortaFloat.realize f idl Q' := by
  cases idl <;> first | exact h _ | exact fun hq r hr => h r (hq r hr)

private theorem veltkampSplitProg_mono {x : Bits f} {P Q : Bits f × Bits f → Prop}
    (h : ∀ r, P r → Q r) : veltkampSplitProg x P → veltkampSplitProg x Q := fun hp => by
  unfold veltkampSplitProg RNEPortaFloat.ofRat RNEPortaFloat.mul RNEPortaFloat.sub
    RNEPortaFloat.add at hp ⊢
  exact rne_mono (fun _ h1 => rne_mono (fun _ h2 =>
    rne_mono (fun _ h3 => rne_mono (fun _ h4 => rne_mono (fun _ h5 => h _ h5) h4) h3) h2) h1) hp

end Helpers

/-! ## 3. Veltkamp Splitting under `RNEPortaFloat` -/

section Veltkamp
variable {f : Format}

/-- The Veltkamp splitting constant `2^s + 1` is exact (representable) in `f` whenever
`4 ≤ f.mantissaBits` and `s ≤ emax f`. -/
theorem veltkampFactor_representable
    (hp4 : 4 ≤ f.mantissaBits) (hs_emax : (veltkampShift f : Int) ≤ emax f) :
    Representable f (veltkampFactor f) := by
  let s := veltkampShift f
  have h2p := two_pow_p f
  have h2s1 : 2 ^ s + 1 < 2 ^ p(f) := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2)
      (show s ≤ m(f) by dsimp [s, veltkampShift]; p_omega)
    have := Nat.one_lt_two_pow (n := m(f)) (by p_omega); omega
  have hval : veltkampFactor f = (((2 ^ s + 1 : Nat) : Int) : Rat) * p2 0 := by
    rw [veltkampFactor, p2_0, Rat.mul_one, Rat.intCast_natCast, Rat.natCast_add, nat_p2]; rfl
  have hmax : (veltkampFactor f).abs ≤ maxFinite f := by
    rw [Rat.abs_of_nonneg (by rw [veltkampFactor]; have := p2_pos s; grind)]
    have h1m := Nat.one_le_two_pow (n := m(f))
    have hle1 : (1 : Rat) ≤ p2 ((s : Int) - 1) := by
      simpa using p2_mono (show (0 : Int) ≤ (s : Int) - 1 by dsimp [s, veltkampShift]; omega)
    have hcast : ((2 ^ p(f) - 1 : Nat) : Rat) = 2 * p2 m(f) - 1 := by
      have := congrArg (Nat.cast : Nat → Rat)
        (show (2 ^ p(f) - 1 : Nat) + 1 = 2 * 2 ^ m(f) by omega)
      rw [Rat.natCast_add, Rat.natCast_mul, nat_p2] at this
      have : ((1 : Nat) : Rat) = 1 := rfl; have : ((2 : Nat) : Rat) = 2 := rfl; grind
    have htop : veltkampFactor f ≤ ((2 ^ p(f) - 1 : Nat) : Rat) * p2 ((s : Int) - m(f)) := by
      have hmul : (2 * p2 m(f) - 1) * p2 ((s : Int) - m(f)) =
          2 * (p2 m(f) * p2 ((s : Int) - m(f))) - p2 ((s : Int) - m(f)) := by grind
      rw [hcast, hmul, ← p2_add, show (m(f) : Int) + ((s : Int) - m(f)) = s by omega,
        veltkampFactor]
      have := p2_mono (show (s : Int) - m(f) ≤ (s : Int) - 1 by p_omega)
      have := two_p2 s; grind
    exact Rat.le_trans htop
      (by rw [maxFinite]; exact mul_le_l (p2_mono (by omega)) Rat.natCast_nonneg)
  exact hval ▸ rep_of_sc (by rw [minExp_eq]; unfold emin; have := (bias_pos f).1; omega)
    (by rw [Int.natAbs_natCast]; exact h2s1) (by rwa [← hval])

/-- **Veltkamp Splitting (`RNEPortaFloat`):**
For any format `f` (`4 ≤ f.mantissaBits`, `s = (p + 1) / 2 ≤ emax f`) and normal float
`a = kx * 2^ex` with no overflow in `(2^s + 1) * a` (`ex + m + s + 1 ≤ emax f`),
`veltkampSplitProg a` produces `(a_hi, a_lo)` with `x_hi + x_lo = x` **exact**,
`x_hi = k_hi * 2^(ex + s)` (`|k_hi| ≤ 2^(p - s)`), and `x_lo = k_lo * 2^ex`
(`|k_lo| ≤ 2^(s - 1)`). -/
theorem veltkampSplit_exact {a : Bits f} {x : Rat} {kx ex : Int}
    (hp4 : 4 ≤ f.mantissaBits)
    (hs_emax : (veltkampShift f : Int) ≤ emax f)
    (ha : a.toRat? = some x)
    (hx : x = (kx : Rat) * (2 : Rat) ^ ex)
    (hex_lo : f.minExponent ≤ ex)
    (hkx_ge : 2 ^ f.mantissaBitsWithoutImplicit ≤ kx.natAbs)
    (hkx_lt : kx.natAbs < 2 ^ f.mantissaBits)
    (hno_ovf : ex + (f.mantissaBitsWithoutImplicit : Int) + (veltkampShift f : Int) + 1 ≤ emax f) :
    veltkampSplitProg a fun (a_hi, a_lo) =>
      ∃ (x_hi x_lo : Rat) (k_hi k_lo : Int),
        a_hi.toRat? = some x_hi ∧ a_lo.toRat? = some x_lo ∧
        x_hi + x_lo = x ∧
        x_hi = (k_hi : Rat) * (2 : Rat) ^ (ex + veltkampShift f) ∧
        k_hi.natAbs ≤ 2 ^ (f.mantissaBits - veltkampShift f) ∧
        x_lo = (k_lo : Rat) * (2 : Rat) ^ ex ∧
        k_lo.natAbs ≤ 2 ^ (veltkampShift f - 1) ∧
        x_lo.abs ≤ (2 : Rat) ^ (ex + veltkampShift f - 1) := by
  let s := veltkampShift f
  have hs_ge1 : 1 ≤ s := by dsimp [s, veltkampShift]; p_omega
  have hs_le_m : s ≤ m(f) := by dsimp [s, veltkampShift]; p_omega
  have hps_lt : 2 ^ (p(f) - s) < 2 ^ p(f) := Nat.pow_lt_pow_right (by omega) (by p_omega)
  have hsm1_lt : 2 ^ (s - 1) < 2 ^ p(f) := Nat.pow_lt_pow_right (by omega) (by p_omega)
  have hx_ge := sc_abs_ge hx hkx_ge; have hx_lt := sc_abs_lt hx hkx_lt
  have hx_top : x.abs ≤ ((2 ^ p(f) - 1 : Nat) : Rat) * p2 ex := by
    rw [hx, abs_sc]; exact mul_p2_le (by omega)
  have hCx_eq : x * veltkampFactor f = p2 s * x + x := by
    rw [veltkampFactor, Rat.mul_add, Rat.mul_one, Rat.mul_comm]
  have hC_nn : 0 ≤ veltkampFactor f := by rw [veltkampFactor]; have := p2_nn s; grind
  have hCx_ge : p2 ((ex + s) + m(f)) ≤ (x * veltkampFactor f).abs := by
    rw [abs_mul, Rat.abs_of_nonneg hC_nn, Rat.mul_comm x.abs,
      show p2 ((ex + s) + m(f)) = p2 s * p2 (ex + m(f)) by rw [← p2_add]; congr 1; omega]
    exact Rat.le_trans (mul_le_l hx_ge (p2_nn _))
      (mul_le_r (by rw [veltkampFactor]; grind) (by grind [Rat.abs]))
  have hC_le : veltkampFactor f ≤ p2 (s + 1 : Nat) := by
    rw [veltkampFactor, ← nat_p2 (s + 1), show (2 : Rat) ^ (s : Int) = ((2 ^ s : Nat) : Rat) from
      (nat_p2 s).symm, show (1 : Rat) = ((1 : Nat) : Rat) from rfl, ← Rat.natCast_add]
    apply Rat.natCast_le_natCast.mpr
    dsimp [s]; rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := veltkampShift f); omega
  have hCx_lt : (x * veltkampFactor f).abs < p2 ((ex + s + 1) + p(f)) := by
    rw [abs_mul, Rat.abs_of_nonneg hC_nn, Rat.mul_comm x.abs]
    have := mul_le_r hC_le (show 0 ≤ x.abs by grind [Rat.abs])
    have h3 := Rat.mul_lt_mul_of_pos_left hx_lt (p2_pos (s + 1 : Nat))
    rw [← p2_add, show ((s + 1 : Nat) : Int) + (ex + p(f)) = (ex + s + 1) + p(f) by omega] at h3
    grind
  have hCx_max : (x * veltkampFactor f).abs ≤ maxFinite f := by
    rw [abs_mul, Rat.abs_of_nonneg hC_nn, Rat.mul_comm x.abs, maxFinite]
    have h4 : p2 (s + 1 : Nat) * (((2 ^ p(f) - 1 : Nat) : Rat) * p2 ex) =
        ((2 ^ p(f) - 1 : Nat) : Rat) * p2 (ex + s + 1) := by
      rw [← Rat.mul_assoc, Rat.mul_comm (p2 (s + 1 : Nat)), Rat.mul_assoc, ← p2_add]; congr 2; omega
    exact Rat.le_trans (mul_le_r hC_le (by grind [Rat.abs]))
      (Rat.le_trans (mul_le_l hx_top (p2_nn (s + 1 : Nat)))
        (by rw [h4]; exact mul_le_l (p2_mono (by omega)) Rat.natCast_nonneg))
  unfold veltkampSplitProg
  refine rne_ofRat_exact (veltkampFactor_representable hp4 hs_emax) fun factor hf =>
    rne_mul_intro ha hf fun c hc_rnd => ?_
  obtain ⟨cv, hcv, herr_c⟩ := rne_err_half (e := ex + s + 1) (by omega) (by omega) hCx_max
    (Rat.le_of_lt hCx_lt) hc_rnd
  have herr_c' : (cv - x * veltkampFactor f).abs ≤ p2 (ex + s) := by
    simpa [show (ex + s + 1) - 1 = ex + s by omega] using herr_c
  have hpow_rep : Representable f (p2 ((ex + s) + m(f))) := rep_p2 (by omega) (by omega)
  obtain ⟨kcv, hqcv⟩ := rep_mul_p2_of_ge ⟨c, hcv⟩
    (rounds_abs_ge hpow_rep (p2_nn _) hCx_ge hCx_max hc_rnd cv hcv)
  have h2sx_sc : p2 s * p2 ex = p2 (ex + s) := by rw [← p2_add]; congr 1; omega
  have hcx_le : (cv - x).abs ≤ p2 ((ex + s) + p(f)) := by
    have h2sx : (p2 s * x).abs ≤ ((2 ^ p(f) - 1 : Nat) : Rat) * p2 (ex + s) := by
      rw [abs_mul, Rat.abs_of_nonneg (p2_nn _)]
      have h1 := mul_le_l hx_top (p2_nn s)
      rwa [show p2 s * (((2 ^ p(f) - 1 : Nat) : Rat) * p2 ex) =
        ((2 ^ p(f) - 1 : Nat) : Rat) * p2 (ex + s) by
        rw [← Rat.mul_assoc, Rat.mul_comm (p2 s), Rat.mul_assoc, h2sx_sc]] at h1
    have htop1 : ((2 ^ p(f) - 1 : Nat) : Rat) * p2 (ex + s) + p2 (ex + s) =
        p2 ((ex + s) + p(f)) := by
      have := Nat.one_le_two_pow (n := p(f))
      have h2 : ((2 ^ p(f) - 1 : Nat) : Rat) + 1 = ((2 ^ p(f) : Nat) : Rat) := by
        rw [show (1 : Rat) = ((1 : Nat) : Rat) from rfl, ← Rat.natCast_add]; congr 1; omega
      rw [← p2_mul_pow p(f) (ex + s), ← h2, Rat.add_mul, Rat.one_mul]
    rw [show cv - x = p2 s * x + (cv - x * veltkampFactor f) by grind]; grind [Rat.abs]
  have hcx_ge : p2 ((ex + s) + m(f)) ≤ (cv - x).abs := by
    by_cases hx_pow : kx.natAbs = 2 ^ m(f)
    · have hCx_rep : Representable f (x * veltkampFactor f) := by
        have h2s1 : 2 ^ s + 1 < 2 ^ p(f) := by
          have := Nat.pow_le_pow_right (by omega : 0 < 2) hs_le_m; have := two_pow_p f
          have := Nat.one_lt_two_pow (n := m(f)) (by p_omega); omega
        have hCf : veltkampFactor f = ((2 ^ s + 1 : Nat) : Rat) := by
          rw [veltkampFactor, Rat.natCast_add, nat_p2]; rfl
        rw [← rep_abs_iff, abs_mul, Rat.abs_of_nonneg hC_nn, Rat.mul_comm x.abs,
          hx, abs_sc, hx_pow, p2_mul_pow, hCf]
        have h1 : ((2 ^ s + 1 : Nat) : Rat) * p2 (ex + m(f)) =
            (((2 ^ s + 1 : Nat) : Int) : Rat) * p2 (ex + m(f)) := by rw [Rat.intCast_natCast]
        exact h1 ▸ rep_of_sc (k := ((2 ^ s + 1 : Nat) : Int)) (by omega)
          (by rw [Int.natAbs_natCast]; exact h2s1)
          (by rw [← h1, Rat.abs_of_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (p2_nn _))]
              rwa [abs_mul, Rat.abs_of_nonneg hC_nn, Rat.mul_comm x.abs, hx, abs_sc,
                hx_pow, p2_mul_pow, hCf] at hCx_max)
      have hEq := rne_exact hCx_rep hc_rnd; rw [hcv] at hEq; cases hEq
      rw [show x * veltkampFactor f - x = p2 s * x by grind, abs_mul, Rat.abs_of_nonneg (p2_nn _),
        show p2 ((ex + s) + m(f)) = p2 s * p2 (ex + m(f)) by rw [← p2_add]; congr 1; omega]
      exact mul_le_l hx_ge (p2_nn _)
    · have h2sx_ge : p2 ((ex + s) + m(f)) + p2 (ex + s) ≤ (p2 s * x).abs := by
        rw [abs_mul, Rat.abs_of_nonneg (p2_nn _), hx, abs_sc, ← Rat.mul_assoc,
          Rat.mul_comm (p2 s), Rat.mul_assoc, h2sx_sc]
        have h2 := mul_p2_le (e := ex + s) (by omega : 2 ^ m(f) + 1 ≤ kx.natAbs)
        rwa [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul,
          p2_mul_pow] at h2
      rw [show cv - x = p2 s * x + (cv - x * veltkampFactor f) by grind]; grind [Rat.abs]
  have hcx_max : (cv - x).abs ≤ maxFinite f :=
    Rat.le_trans hcx_le (p2_le_maxF (by p_omega) (by p_omega))
  refine rne_sub_intro hcv ha fun t ht => ?_
  obtain ⟨tv, htv, herr_t⟩ := rne_err_half (e := ex + s) (by omega) (by omega) hcx_max hcx_le ht
  obtain ⟨ktv, hqtv⟩ := rep_mul_p2_of_ge ⟨t, htv⟩
    (rounds_abs_ge hpow_rep (p2_nn _) hcx_ge hcx_max ht tv htv)
  have hhi_sc : cv - tv = ((kcv - ktv : Int) : Rat) * p2 (ex + s) := by
    rw [hqcv, hqtv, Rat.intCast_sub]; grind
  have hhi_err : ((cv - tv) - x).abs ≤ p2 (ex + s - 1) := by
    simpa [show (cv - tv) - x = -(tv - (cv - x)) by grind, Rat.abs_neg] using herr_t
  have hk_hi : (kcv - ktv).natAbs ≤ 2 ^ (p(f) - s) := by
    have hlt_p : (cv - tv).abs < ((2 ^ (p(f) - s) + 1 : Nat) : Rat) * p2 (ex + s) := by
      rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul,
        p2_mul_pow, show (ex + s) + ((p(f) - s : Nat) : Int) = ex + p(f) by p_omega]
      have := p2_mono (show ex + s - 1 ≤ ex + s by omega); grind [Rat.abs]
    have := sc_natAbs_lt (hhi_sc ▸ hlt_p); omega
  have hrep_hi : Representable f (cv - tv) :=
    hhi_sc ▸ rep_of_sc (by omega) (by omega) (by
      rw [← hhi_sc]
      exact Rat.le_trans (sc_abs_le hhi_sc hk_hi) (p2_le_maxF (by p_omega) (by p_omega)))
  obtain ⟨k_hi_ex, hhi_ex⟩ := shift_exp (e1 := ex) ⟨kcv - ktv, hhi_sc⟩ (by omega)
  have hlo_sc : x - (cv - tv) = ((kx - k_hi_ex : Int) : Rat) * p2 ex := by
    rw [hx, hhi_ex, Rat.intCast_sub]; grind
  have hlo_err : (x - (cv - tv)).abs ≤ p2 (ex + s - 1) := by
    simpa [show x - (cv - tv) = -((cv - tv) - x) by grind, Rat.abs_neg] using hhi_err
  have hk_lo : (kx - k_hi_ex).natAbs ≤ 2 ^ (s - 1) := sc_natAbs_le (by
    rw [← hlo_sc, p2_mul_pow, show ex + ((s - 1 : Nat) : Int) = ex + s - 1 by omega]; exact hlo_err)
  have hrep_lo : Representable f (x - (cv - tv)) :=
    hlo_sc ▸ rep_of_sc hex_lo (by omega) (by
      rw [← hlo_sc]; exact Rat.le_trans hlo_err (p2_le_maxF (by omega) (by omega)))
  exact rne_sub_exact hcv htv rfl hrep_hi fun _ ha_hi =>
    rne_sub_exact ha ha_hi rfl hrep_lo fun _ ha_lo =>
      ⟨cv - tv, x - (cv - tv), kcv - ktv, kx - k_hi_ex,
        ha_hi, ha_lo, by grind, hhi_sc, hk_hi, hlo_sc, hk_lo, hlo_err⟩

end Veltkamp

/-! ## 4. Dekker's FMA-Free `TwoProd` under `RNEPortaFloat` -/

section Dekker
variable {f : Format}

private theorem sc_prod_rep {u v : Rat} {k l eu ev : Int} {B : Nat}
    (hu : u = (k : Rat) * p2 eu) (hv : v = (l : Rat) * p2 ev)
    (hkl : (k * l).natAbs ≤ 2 ^ B) (hBp : B ≤ p(f))
    (he_lo : f.minExponent ≤ eu + ev) (he_hi : eu + ev + B ≤ emax f) :
    u * v = ((k * l : Int) : Rat) * p2 (eu + ev) ∧ (u * v).abs ≤ p2 (eu + ev + B) ∧
    Representable f (u * v) := by
  have hsc : u * v = ((k * l : Int) : Rat) * p2 (eu + ev) := by
    rw [hu, hv, Rat.intCast_mul, p2_add]; grind
  have habs := sc_abs_le hsc hkl
  exact ⟨hsc, habs, hsc ▸ rep_of_sc_le he_lo
    (Nat.le_trans hkl (Nat.pow_le_pow_right (by omega) hBp))
    (by rw [← hsc]; exact Rat.le_trans habs (p2_le_maxF (by omega) he_hi))⟩

private theorem mul_natAbs_pow {k l : Int} {a b : Nat}
    (hk : k.natAbs ≤ 2 ^ a) (hl : l.natAbs ≤ 2 ^ b) : (k * l).natAbs ≤ 2 ^ (a + b) := by
  rw [Int.natAbs_mul, Nat.pow_add]; exact Nat.mul_le_mul hk hl

private theorem dekker_partial_core {x_hi x_lo y_hi y_lo : Rat} {ex ey k1 k2 l1 l2 : Int}
    (hp4 : 4 ≤ p(f))
    (hx_hi : x_hi = (k1 : Rat) * p2 (ex + veltkampShift f))
    (hk1 : k1.natAbs ≤ 2 ^ (p(f) - veltkampShift f))
    (hx_lo : x_lo = (k2 : Rat) * p2 ex) (hk2 : k2.natAbs ≤ 2 ^ (veltkampShift f - 1))
    (hy_hi : y_hi = (l1 : Rat) * p2 (ey + veltkampShift f))
    (hl1 : l1.natAbs ≤ 2 ^ (p(f) - veltkampShift f))
    (hy_lo : y_lo = (l2 : Rat) * p2 ey) (hl2 : l2.natAbs ≤ 2 ^ (veltkampShift f - 1))
    (he_sum : f.minExponent ≤ ex + ey) (hovf : ex + ey + 2 * (p(f) : Int) ≤ emax f) :
    (x_hi * y_hi = ((k1 * l1 : Int) : Rat) * p2 (ex + ey + 2 * (veltkampShift f : Int)) ∧
      Representable f (x_hi * y_hi)) ∧
    (x_hi * y_lo = ((k1 * l2 : Int) : Rat) * p2 (ex + ey + veltkampShift f) ∧
      (x_hi * y_lo).abs ≤ p2 (ex + ey + veltkampShift f + m(f)) ∧
      Representable f (x_hi * y_lo)) ∧
    (x_lo * y_hi = ((k2 * l1 : Int) : Rat) * p2 (ex + ey + veltkampShift f) ∧
      (x_lo * y_hi).abs ≤ p2 (ex + ey + veltkampShift f + m(f)) ∧
      Representable f (x_lo * y_hi)) ∧
    ((x_lo * y_lo).abs ≤ p2 (ex + ey + 2 * (veltkampShift f : Int) - 2) ∧
      Representable f (x_lo * y_lo)) := by
  let s := veltkampShift f
  have h1 := sc_prod_rep (f := f) hx_hi hy_hi (mul_natAbs_pow hk1 hl1)
    (by dsimp [s, veltkampShift]; omega) (by omega) (by dsimp [s, veltkampShift]; omega)
  have h3 := sc_prod_rep (f := f) hx_hi hy_lo (mul_natAbs_pow hk1 hl2)
    (by dsimp [s, veltkampShift]; omega) (by omega) (by dsimp [s, veltkampShift]; omega)
  have h5 := sc_prod_rep (f := f) hx_lo hy_hi (mul_natAbs_pow hk2 hl1)
    (by dsimp [s, veltkampShift]; omega) (by omega) (by dsimp [s, veltkampShift]; omega)
  have h7 := sc_prod_rep (f := f) hx_lo hy_lo (mul_natAbs_pow hk2 hl2)
    (by dsimp [s, veltkampShift]; omega) he_sum (by dsimp [s, veltkampShift]; omega)
  rw [show (ex + (s : Int)) + (ey + (s : Int)) = ex + ey + 2 * (s : Int) by omega] at h1
  rw [show (ex + (s : Int)) + ey = ex + ey + (s : Int) by omega,
    show ((p(f) - s + (s - 1) : Nat) : Int) = m(f) by dsimp [s, veltkampShift]; p_omega] at h3
  rw [show ex + (ey + (s : Int)) = ex + ey + (s : Int) by omega,
    show ((s - 1 + (p(f) - s) : Nat) : Int) = m(f) by dsimp [s, veltkampShift]; p_omega] at h5
  rw [show ex + ey + ((s - 1 + (s - 1) : Nat) : Int) = ex + ey + 2 * (s : Int) - 2 by
    dsimp [s, veltkampShift]; omega] at h7
  exact ⟨⟨h1.1, h1.2.2⟩, h3, h5, ⟨h7.2.1, h7.2.2⟩⟩

/-- **Exactness of all four Dekker partial products:**
Given Veltkamp splits `x = x_hi + x_lo` and `y = y_hi + y_lo` (in any format `f` with
`4 ≤ f.mantissaBits`, no underflow `f.minExponent ≤ ex + ey`, and no overflow
`ex + ey + 2 * p ≤ emax f`), all four partial products `x_hi * y_hi`, `x_hi * y_lo`,
`x_lo * y_hi`, `x_lo * y_lo` are **representable** in `f` and computed with **zero rounding error**
by `RNEPortaFloat.mul`. -/
theorem dekker_partial_products_exact {a_hi a_lo b_hi b_lo : Bits f}
    {x_hi x_lo y_hi y_lo : Rat} {ex ey k1 k2 l1 l2 : Int}
    (hp4 : 4 ≤ f.mantissaBits)
    (ha_hi : a_hi.toRat? = some x_hi) (ha_lo : a_lo.toRat? = some x_lo)
    (hb_hi : b_hi.toRat? = some y_hi) (hb_lo : b_lo.toRat? = some y_lo)
    (hx_hi : x_hi = (k1 : Rat) * (2 : Rat) ^ (ex + veltkampShift f))
    (hk1_le : k1.natAbs ≤ 2 ^ (f.mantissaBits - veltkampShift f))
    (hx_lo : x_lo = (k2 : Rat) * (2 : Rat) ^ ex)
    (hk2_le : k2.natAbs ≤ 2 ^ (veltkampShift f - 1))
    (hy_hi : y_hi = (l1 : Rat) * (2 : Rat) ^ (ey + veltkampShift f))
    (hl1_le : l1.natAbs ≤ 2 ^ (f.mantissaBits - veltkampShift f))
    (hy_lo : y_lo = (l2 : Rat) * (2 : Rat) ^ ey)
    (hl2_le : l2.natAbs ≤ 2 ^ (veltkampShift f - 1))
    (he_sum : f.minExponent ≤ ex + ey)
    (hno_ovf_prod : ex + ey + 2 * (f.mantissaBits : Int) ≤ emax f) :
    Representable f (x_hi * y_hi) ∧ Representable f (x_hi * y_lo) ∧
    Representable f (x_lo * y_hi) ∧ Representable f (x_lo * y_lo) ∧
    RNEPortaFloat.mul a_hi b_hi (fun r => r.toRat? = some (x_hi * y_hi)) ∧
    RNEPortaFloat.mul a_hi b_lo (fun r => r.toRat? = some (x_hi * y_lo)) ∧
    RNEPortaFloat.mul a_lo b_hi (fun r => r.toRat? = some (x_lo * y_hi)) ∧
    RNEPortaFloat.mul a_lo b_lo (fun r => r.toRat? = some (x_lo * y_lo)) := by
  have ⟨⟨_, h1⟩, ⟨_, _, h3⟩, ⟨_, _, h5⟩, ⟨_, h7⟩⟩ :=
    dekker_partial_core hp4 hx_hi hk1_le hx_lo hk2_le hy_hi hl1_le hy_lo hl2_le he_sum hno_ovf_prod
  exact ⟨h1, h3, h5, h7,
    rne_mul_exact ha_hi hb_hi rfl h1 fun _ h => h, rne_mul_exact ha_hi hb_lo rfl h3 fun _ h => h,
    rne_mul_exact ha_lo hb_hi rfl h5 fun _ h => h, rne_mul_exact ha_lo hb_lo rfl h7 fun _ h => h⟩

/-- **Dekker's FMA-Free `TwoProd` (`RNEPortaFloat`):**
For any format `f` (`4 ≤ f.mantissaBits`, `s = (p + 1) / 2 ≤ emax f`) and normal floats `a, b`
with no overflow in Veltkamp splitting or `a * b` and `ex + ey ≥ f.minExponent`,
`dekkerTwoProdProg a b` computes `(p, e)` with **`p + e = x * y` exact** without FMA! -/
theorem dekkerTwoProd_exact {a b : Bits f} {x y : Rat} {kx ky ex ey : Int}
    (hp4 : 4 ≤ f.mantissaBits)
    (hs_emax : (veltkampShift f : Int) ≤ emax f)
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hx : x = (kx : Rat) * (2 : Rat) ^ ex) (hy : y = (ky : Rat) * (2 : Rat) ^ ey)
    (hex_lo : f.minExponent ≤ ex) (hey_lo : f.minExponent ≤ ey)
    (hkx_ge : 2 ^ f.mantissaBitsWithoutImplicit ≤ kx.natAbs)
    (hkx_lt : kx.natAbs < 2 ^ f.mantissaBits)
    (hky_ge : 2 ^ f.mantissaBitsWithoutImplicit ≤ ky.natAbs)
    (hky_lt : ky.natAbs < 2 ^ f.mantissaBits)
    (he_sum : f.minExponent ≤ ex + ey)
    (hno_ovf_a : ex + (f.mantissaBitsWithoutImplicit : Int) + (veltkampShift f : Int) + 1 ≤ emax f)
    (hno_ovf_b : ey + (f.mantissaBitsWithoutImplicit : Int) + (veltkampShift f : Int) + 1 ≤ emax f)
    (hno_ovf_prod : ex + ey + 2 * (f.mantissaBits : Int) ≤ emax f) :
    dekkerTwoProdProg a b fun (p, e) =>
      ∃ pv ev : Rat, p.toRat? = some pv ∧ e.toRat? = some ev ∧ pv + ev = x * y := by
  let s := veltkampShift f
  have hm3 : 3 ≤ m(f) := by p_omega
  have hs_le_m1 : s + 1 ≤ m(f) := by dsimp [s, veltkampShift]; p_omega
  have h2s_ge_p : p(f) ≤ 2 * s := by dsimp [s, veltkampShift]; omega
  have hxy_ge : p2 (ex + ey + 2 * (m(f) : Int)) ≤ (x * y).abs := by
    rw [abs_mul, show ex + ey + 2 * (m(f) : Int) = (ex + m(f)) + (ey + m(f)) by omega, p2_add]
    exact Rat.le_trans (mul_le_r (sc_abs_ge hx hkx_ge) (p2_nn _))
      (mul_le_l (sc_abs_ge hy hky_ge) (by grind [Rat.abs]))
  have hxy_lt : (x * y).abs < p2 (ex + ey + 2 * (p(f) : Int)) := by
    rw [abs_mul, show ex + ey + 2 * (p(f) : Int) = (ex + p(f)) + (ey + p(f)) by omega, p2_add]
    have := Rat.mul_lt_mul_of_pos_right (sc_abs_lt hx hkx_lt) (p2_pos (ey + p(f)))
    have := mul_le_l (Rat.le_of_lt (sc_abs_lt hy hky_lt)) (show 0 ≤ x.abs by grind [Rat.abs]); grind
  have hxy_max : (x * y).abs ≤ maxFinite f :=
    Rat.le_trans (Rat.le_of_lt hxy_lt) (p2_le_maxF (by omega) hno_ovf_prod)
  have hxy_norm : minNormal f ≤ (x * y).abs := by
    rw [minNormal]; have := p2_mono (show emin f ≤ ex + ey + 2 * (m(f) : Int) by
      rw [minExp_eq] at he_sum; omega); grind
  unfold dekkerTwoProdProg
  refine rne_mul_intro ha hb fun p hp => ?_
  obtain ⟨ep, hep_lo, hep_hi, hep_ge, hep_lt⟩ := exists_ulpExp hxy_max hxy_norm
  obtain ⟨pv, hpv, herr⟩ := rne_err_half hep_lo hep_hi hxy_max (Rat.le_of_lt hep_lt) hp
  obtain ⟨kpv, hqpv⟩ := rep_mul_p2_of_ge ⟨p, hpv⟩
    (rounds_abs_ge (rep_p2 (by omega) (by omega)) (p2_nn _) hep_ge hxy_max hp pv hpv)
  have hep_ge_m : ex + ey + m(f) ≤ ep := by
    have := p2_lt_iff.mp (show p2 (ex + ey + 2 * (m(f) : Int)) < p2 (ep + p(f)) by grind); p_omega
  have hep_le_p : ep ≤ ex + ey + p(f) := by
    have := p2_lt_iff.mp (show p2 (ep + m(f)) < p2 (ex + ey + 2 * (p(f) : Int)) by grind); p_omega
  obtain ⟨kpv_ex, hqpv_ex⟩ := shift_exp (e1 := ex + ey) ⟨kpv, hqpv⟩ (by omega)
  have hrep_res : Representable f (x * y - pv) :=
    rep_of_sc_lt (show x * y - pv = ((kx * ky - kpv_ex : Int) : Rat) * p2 (ex + ey) by
      rw [hx, hy, hqpv_ex, Rat.intCast_sub, Rat.intCast_mul, p2_add]; grind) he_sum (by
      have := p2_strict (show ep - 1 < ep by omega); have := p2_mono hep_le_p; grind [Rat.abs])
      (by omega)
  refine veltkampSplitProg_mono
    (fun (_, _) ⟨x_hi, x_lo, k1, k2, ha_hi, ha_lo, hx_sp, hx_hi, hk1, hx_lo, hk2, _⟩ => ?_)
    (veltkampSplit_exact hp4 hs_emax ha hx hex_lo hkx_ge hkx_lt hno_ovf_a)
  refine veltkampSplitProg_mono
    (fun (_, _) ⟨y_hi, y_lo, l1, l2, hb_hi, hb_lo, hy_sp, hy_hi, hl1, hy_lo, hl2, _⟩ => ?_)
    (veltkampSplit_exact hp4 hs_emax hb hy hey_lo hky_ge hky_lt hno_ovf_b)
  have ⟨⟨ht1_sc, hrep_t1⟩, ⟨ht3_sc, ht3_le, hrep_t3⟩,
        ⟨ht5_sc, ht5_le, hrep_t5⟩, ⟨ht7_le, hrep_t7⟩⟩ :=
    dekker_partial_core hp4 hx_hi hk1 hx_lo hk2 hy_hi hl1 hy_lo hl2 he_sum hno_ovf_prod
  have hxy : x * y = x_hi * y_hi + x_hi * y_lo + x_lo * y_hi + x_lo * y_lo := by
    rw [← hx_sp, ← hy_sp]; grind
  have hres : (x * y - pv).abs ≤ p2 (ep - 1) := by
    simpa [show x * y - pv = -(pv - x * y) by grind, Rat.abs_neg] using herr
  obtain ⟨kt1, hqt1⟩ := shift_exp (e1 := ep) ⟨k1 * l1, ht1_sc⟩ (by omega)
  have ht2_sc : x_hi * y_hi - pv = ((kt1 - kpv : Int) : Rat) * p2 ep := by
    rw [hqt1, hqpv, Rat.intCast_sub]; grind
  have hrep_t2 : Representable f (x_hi * y_hi - pv) :=
    rep_of_sc_lt ht2_sc hep_lo (by
      have hsum := p2_sum4_lt (E := ep + m(f))
        (Rat.le_trans hres (p2_mono (by omega))) (Rat.le_trans ht3_le (p2_mono (by omega)))
        (Rat.le_trans ht5_le (p2_mono (by omega))) (Rat.le_trans ht7_le (p2_mono (by omega)))
      rw [show ep + (p(f) : Int) = ep + m(f) + 1 by p_omega]
      rw [show x_hi * y_hi - pv = (x * y - pv) - (x_hi * y_lo + x_lo * y_hi + x_lo * y_lo) by grind]
      grind [Rat.abs]) (by omega)
  obtain ⟨kt2, hqt2⟩ := shift_exp (e1 := ex + ey + s) ⟨kt1 - kpv, ht2_sc⟩ (by omega)
  have ht4_sc : (x_hi * y_hi - pv) + x_hi * y_lo =
      ((kt2 + k1 * l2 : Int) : Rat) * p2 (ex + ey + s) := by
    rw [hqt2, ht3_sc, Rat.intCast_add]; grind
  have hrep_t4 : Representable f ((x_hi * y_hi - pv) + x_hi * y_lo) :=
    rep_of_sc_lt ht4_sc (by omega) (by
      have hsum := p2_sum3_lt (E := ex + ey + s + m(f))
        (Rat.le_trans hres (p2_mono (by p_omega))) ht5_le (Rat.le_trans ht7_le (p2_mono (by omega)))
      rw [show ex + ey + (s : Int) + (p(f) : Int) = ex + ey + s + m(f) + 1 by p_omega]
      rw [show (x_hi * y_hi - pv) + x_hi * y_lo =
        (x * y - pv) - (x_lo * y_hi + x_lo * y_lo) by grind]
      grind [Rat.abs]) (by p_omega)
  have ht6_sc : ((x_hi * y_hi - pv) + x_hi * y_lo) + x_lo * y_hi =
      ((kt2 + k1 * l2 + k2 * l1 : Int) : Rat) * p2 (ex + ey + s) := by
    rw [ht4_sc, ht5_sc, Rat.intCast_add]; grind
  have hrep_t6 : Representable f (((x_hi * y_hi - pv) + x_hi * y_lo) + x_lo * y_hi) :=
    rep_of_sc_lt ht6_sc (by omega) (by
      have := p2_mono (show ep - 1 ≤ ex + ey + s + m(f) - 1 by p_omega)
      have := p2_mono (show ex + ey + 2 * (s : Int) - 2 ≤ ex + ey + s + m(f) - 1 by omega)
      have := two_p2 (ex + ey + s + m(f))
      have := p2_strict (show ex + ey + s + m(f) < ex + ey + (s : Int) + p(f) by p_omega)
      rw [show ((x_hi * y_hi - pv) + x_hi * y_lo) + x_lo * y_hi =
        (x * y - pv) - x_lo * y_lo by grind]
      grind [Rat.abs]) (by p_omega)
  exact rne_mul_exact ha_hi hb_hi rfl hrep_t1 fun _ ht1 =>
    rne_sub_exact ht1 hpv rfl hrep_t2 fun _ ht2 =>
    rne_mul_exact ha_hi hb_lo rfl hrep_t3 fun _ ht3 =>
    rne_add_exact ht2 ht3 rfl hrep_t4 fun _ ht4 =>
    rne_mul_exact ha_lo hb_hi rfl hrep_t5 fun _ ht5 =>
    rne_add_exact ht4 ht5 rfl hrep_t6 fun _ ht6 =>
    rne_mul_exact ha_lo hb_lo rfl hrep_t7 fun _ ht7 =>
    rne_add_exact ht6 ht7
      (show (((x_hi * y_hi - pv) + x_hi * y_lo) + x_lo * y_hi) + x_lo * y_lo = x * y - pv by grind)
      hrep_res fun e he => ⟨pv, x * y - pv, hpv, he, by grind⟩

/-- Concrete `binary64` (`F64`, `s = 27`) instantiation of `veltkampSplit_exact`. -/
theorem veltkampSplit_exact_binary64 {a : F64} {x : Rat} {kx ex : Int}
    (ha : a.toRat? = some x) (hx : x = (kx : Rat) * (2 : Rat) ^ ex)
    (hex_lo : Format.binary64.minExponent ≤ ex)
    (hkx_ge : 2 ^ 52 ≤ kx.natAbs) (hkx_lt : kx.natAbs < 2 ^ 53)
    (hno_ovf : ex + 80 ≤ 1023) :
    veltkampSplitProg a fun (a_hi, a_lo) =>
      ∃ (x_hi x_lo : Rat) (k_hi k_lo : Int),
        a_hi.toRat? = some x_hi ∧ a_lo.toRat? = some x_lo ∧
        x_hi + x_lo = x ∧
        x_hi = (k_hi : Rat) * (2 : Rat) ^ (ex + 27) ∧ k_hi.natAbs ≤ 2 ^ 26 ∧
        x_lo = (k_lo : Rat) * (2 : Rat) ^ ex ∧ k_lo.natAbs ≤ 2 ^ 26 ∧
        x_lo.abs ≤ (2 : Rat) ^ (ex + 26) :=
  veltkampSplitProg_mono (fun _ ⟨x_hi, x_lo, k_hi, k_lo, h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
    ⟨x_hi, x_lo, k_hi, k_lo, h1, h2, h3, h4, h5, h6, h7, by
      rwa [show ex + (veltkampShift Format.binary64 : Int) - 1 = ex + 26 by
        dsimp [veltkampShift, Format.mantissaBits]; omega] at h8⟩)
    (veltkampSplit_exact (f := Format.binary64) (by decide) (by decide) ha hx hex_lo hkx_ge hkx_lt
      (by dsimp [veltkampShift, emax, Format.mantissaBits, Format.exponentBias] at *; omega))

/-- Concrete `binary32` (`F32`, `s = 12`) instantiation of `veltkampSplit_exact`. -/
theorem veltkampSplit_exact_binary32 {a : F32} {x : Rat} {kx ex : Int}
    (ha : a.toRat? = some x) (hx : x = (kx : Rat) * (2 : Rat) ^ ex)
    (hex_lo : Format.binary32.minExponent ≤ ex)
    (hkx_ge : 2 ^ 23 ≤ kx.natAbs) (hkx_lt : kx.natAbs < 2 ^ 24)
    (hno_ovf : ex + 36 ≤ 127) :
    veltkampSplitProg a fun (a_hi, a_lo) =>
      ∃ (x_hi x_lo : Rat) (k_hi k_lo : Int),
        a_hi.toRat? = some x_hi ∧ a_lo.toRat? = some x_lo ∧
        x_hi + x_lo = x ∧
        x_hi = (k_hi : Rat) * (2 : Rat) ^ (ex + 12) ∧ k_hi.natAbs ≤ 2 ^ 12 ∧
        x_lo = (k_lo : Rat) * (2 : Rat) ^ ex ∧ k_lo.natAbs ≤ 2 ^ 11 ∧
        x_lo.abs ≤ (2 : Rat) ^ (ex + 11) :=
  veltkampSplitProg_mono (fun _ ⟨x_hi, x_lo, k_hi, k_lo, h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
    ⟨x_hi, x_lo, k_hi, k_lo, h1, h2, h3, h4, h5, h6, h7, by
      rwa [show ex + (veltkampShift Format.binary32 : Int) - 1 = ex + 11 by
        dsimp [veltkampShift, Format.mantissaBits]; omega] at h8⟩)
    (veltkampSplit_exact (f := Format.binary32) (by decide) (by decide) ha hx hex_lo hkx_ge hkx_lt
      (by dsimp [veltkampShift, emax, Format.mantissaBits, Format.exponentBias] at *; omega))

/-- Concrete `binary64` (`F64`) instantiation of `dekkerTwoProd_exact`. -/
theorem dekkerTwoProd_exact_binary64 {a b : F64} {x y : Rat} {kx ky ex ey : Int}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hx : x = (kx : Rat) * (2 : Rat) ^ ex) (hy : y = (ky : Rat) * (2 : Rat) ^ ey)
    (hex_lo : Format.binary64.minExponent ≤ ex) (hey_lo : Format.binary64.minExponent ≤ ey)
    (hkx_ge : 2 ^ 52 ≤ kx.natAbs) (hkx_lt : kx.natAbs < 2 ^ 53)
    (hky_ge : 2 ^ 52 ≤ ky.natAbs) (hky_lt : ky.natAbs < 2 ^ 53)
    (he_sum : Format.binary64.minExponent ≤ ex + ey)
    (hno_ovf_a : ex + 80 ≤ 1023) (hno_ovf_b : ey + 80 ≤ 1023)
    (hno_ovf_prod : ex + ey + 106 ≤ 1023) :
    dekkerTwoProdProg a b fun (p, e) =>
      ∃ pv ev : Rat, p.toRat? = some pv ∧ e.toRat? = some ev ∧ pv + ev = x * y :=
  dekkerTwoProd_exact (f := Format.binary64) (by decide) (by decide) ha hb hx hy hex_lo hey_lo
    hkx_ge hkx_lt hky_ge hky_lt he_sum
    (by dsimp [veltkampShift, emax, Format.mantissaBits, Format.exponentBias] at *; omega)
    (by dsimp [veltkampShift, emax, Format.mantissaBits, Format.exponentBias] at *; omega)
    (by dsimp [emax, Format.mantissaBits, Format.exponentBias] at *; omega)

/-- Concrete `binary32` (`F32`) instantiation of `dekkerTwoProd_exact`. -/
theorem dekkerTwoProd_exact_binary32 {a b : F32} {x y : Rat} {kx ky ex ey : Int}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hx : x = (kx : Rat) * (2 : Rat) ^ ex) (hy : y = (ky : Rat) * (2 : Rat) ^ ey)
    (hex_lo : Format.binary32.minExponent ≤ ex) (hey_lo : Format.binary32.minExponent ≤ ey)
    (hkx_ge : 2 ^ 23 ≤ kx.natAbs) (hkx_lt : kx.natAbs < 2 ^ 24)
    (hky_ge : 2 ^ 23 ≤ ky.natAbs) (hky_lt : ky.natAbs < 2 ^ 24)
    (he_sum : Format.binary32.minExponent ≤ ex + ey)
    (hno_ovf_a : ex + 36 ≤ 127) (hno_ovf_b : ey + 36 ≤ 127)
    (hno_ovf_prod : ex + ey + 48 ≤ 127) :
    dekkerTwoProdProg a b fun (p, e) =>
      ∃ pv ev : Rat, p.toRat? = some pv ∧ e.toRat? = some ev ∧ pv + ev = x * y :=
  dekkerTwoProd_exact (f := Format.binary32) (by decide) (by decide) ha hb hx hy hex_lo hey_lo
    hkx_ge hkx_lt hky_ge hky_lt he_sum
    (by dsimp [veltkampShift, emax, Format.mantissaBits, Format.exponentBias] at *; omega)
    (by dsimp [veltkampShift, emax, Format.mantissaBits, Format.exponentBias] at *; omega)
    (by dsimp [emax, Format.mantissaBits, Format.exponentBias] at *; omega)

end Dekker

/-! ## 5. Necessity of RNE: Concrete `binary32` Directed-Rounding (`RUP`) Counterexample -/

section Counterexample
open ArchFloatCore

private abbrev f32 := Format.binary32

private theorem f32_maxF_ge40 : ((2 ^ 40 : Nat) : Rat) ≤ maxFinite f32 :=
  (nat_p2 40).symm ▸ p2_le_maxF (f := f32) (by decide) (by decide)

private theorem f32_factor_val : veltkampFactor f32 = 4097 := by
  rw [veltkampFactor]; change p2 (12 : Nat) + 1 = 4097; rw [← nat_p2]; grind

private theorem f32_rep_sc {n e : Nat} (hn : n < 2 ^ 24)
    (hle : (n : Rat) * ((2 ^ e : Nat) : Rat) ≤ (2 ^ 40 : Nat)) :
    Representable f32 (((n : Int) : Rat) * p2 e) := by
  refine rep_of_sc (f := f32)
    (by dsimp [Format.minExponent, f32, Format.binary32, Format.mantissaBits,
          Format.exponentBias]; omega)
    (by simpa [f32, Format.binary32, Format.mantissaBits] using hn) ?_
  rw [abs_sc, Int.natAbs_natCast, ← nat_p2]; exact Rat.le_trans hle f32_maxF_ge40

private theorem f32_rep_nat {n : Nat} (hn : n < 2 ^ 24) : Representable f32 (n : Rat) := by
  have h := f32_rep_sc (n := n) (e := 0) hn (by
    have := Rat.natCast_le_natCast.mpr (show n ≤ 2 ^ 40 by omega); grind)
  simpa [← nat_p2, Rat.intCast_natCast] using h

private theorem sign_false_of_pos {r : F32} {q : Rat} (hr : r.toRat? = some q) (hq : 0 < q) :
    r.sign = false := by
  have hv := toVal hr; unfold Bits.val at hv
  split at hv
  · split at hv <;> cases hv
  · simp only [Val.fin.injEq, true_and] at hv
    cases hs : r.sign
    · rfl
    · simp only [hs, ↓reduceIte] at hv
      have : 0 ≤ (if (r.exp == 0#_) = true then (r.mant.toNat : Rat) * p2 f32.minExponent
        else ((2 ^ m(f32) + r.mant.toNat : Nat) : Rat) *
          p2 ((r.exp.toNat : Int) - f32.exponentBias - m(f32))) := by
        split <;> exact Rat.mul_nonneg Rat.natCast_nonneg (p2_nn _)
      grind

private theorem rup_grid_step {q : Rat} {zs : Option Bool} {k e : Int}
    (hk_rep : Representable f32 ((k : Rat) * p2 e))
    (hq_hi : q ≤ (k : Rat) * p2 e) (hq_lo : ((k - 1 : Int) : Rat) * p2 e < q)
    (hq_bin : p2 (e + 23) ≤ q) (hq_max : q ≤ maxFinite f32) :
    (∀ r : F32, RoundsMode f32 .rup q zs r → r.toRat? = some ((k : Rat) * p2 e)) ∧
    (∃ r : F32, r.toRat? = some ((k : Rat) * p2 e) ∧ RoundsMode f32 .rup q zs r) := by
  have hge {y : Rat} (hy : Representable f32 y) (hqy : q ≤ y) : (k : Rat) * p2 e ≤ y := by
    obtain ⟨m, hm⟩ := rep_mul_p2_of_ge (f := f32) (e := e) hy
      (by change p2 (e + 23) ≤ y.abs; have := p2_pos (e + 23); grind [Rat.abs])
    have h1 : ((k - 1 : Int) : Rat) * p2 e < (m : Rat) * p2 e := by rw [← hm]; grind
    have := Rat.intCast_lt_intCast.mp (Rat.lt_of_mul_lt_mul_right h1 (p2_nn e))
    rw [hm]; exact mul_le_r (Rat.intCast_le_intCast.mpr (by omega)) (p2_nn e)
  refine ⟨fun r hr => ?_, ?_⟩
  · unfold RoundsMode at hr; cases hv : r.val with
    | nan => rw [hv] at hr; exact hr.elim
    | inf _ => rw [hv] at hr; unfold OverflowsToInf at hr; grind
    | fin _ rv =>
      rw [hv] at hr; have hrv : r.toRat? = some rv := by simp [Bits.toRat?, hv]
      have := hge ⟨r, hrv⟩ hr.2.2.1; have := hr.2.2.2 _ hk_rep hq_hi
      rw [hrv, show rv = (k : Rat) * p2 e by grind]
  · obtain ⟨r, hr⟩ := hk_rep; have hpos : 0 < q := by have := p2_pos (e + 23); grind
    refine ⟨r, hr, ?_⟩; unfold RoundsMode; rw [toVal hr]
    exact ⟨by unfold SignExact; rw [sign_false_of_pos hr (by grind)]; grind,
      by unfold OverflowsToInf; grind, hq_hi, fun _ hy hqy => hge hy hqy⟩

private theorem rup_exact_step {q : Rat} {zs : Option Bool}
    (hq_pos : 0 < q) (hrep : Representable f32 q) :
    (∀ r : F32, RoundsMode f32 .rup q zs r → r.toRat? = some q) ∧
    (∃ r : F32, r.toRat? = some q ∧ RoundsMode f32 .rup q zs r) := by
  have hmax := NondetFloat.Representable.abs_le_maxFinite hrep
  refine ⟨fun r hr => ?_, ?_⟩
  · unfold RoundsMode at hr; cases hv : r.val with
    | nan => rw [hv] at hr; exact hr.elim
    | inf _ => rw [hv] at hr; unfold OverflowsToInf at hr; grind [Rat.abs]
    | fin _ rv =>
      rw [hv] at hr; have := hr.2.2.2 q hrep Rat.le_refl
      simp [Bits.toRat?, hv, show rv = q by grind]
  · obtain ⟨r, hr⟩ := hrep; refine ⟨r, hr, ?_⟩
    unfold RoundsMode; rw [toVal hr]
    exact ⟨by unfold SignExact; rw [sign_false_of_pos hr hq_pos]; grind,
      by unfold OverflowsToInf; grind [Rat.abs], Rat.le_refl, fun _ _ h => h⟩

private theorem not_rep_8191_sq : ¬ Representable f32 ((8191 : Rat) * 8191) := by
  intro hrep
  have hge : p2 ((2 : Int) + 23) ≤ ((8191 : Rat) * 8191).abs := by
    change p2 (25 : Nat) ≤ _; rw [← nat_p2]; grind [Rat.abs]
  obtain ⟨m, hm⟩ := rep_mul_p2_of_ge (f := f32) hrep hge
  have h22 : p2 2 = 4 := by change p2 (2 : Nat) = 4; rw [← nat_p2]; grind
  have : (67092481 : Int) = m * 4 := Rat.intCast_inj.mp (by
    rw [h22] at hm; rw [Rat.intCast_mul]; simp only [Rat.intCast_ofNat] at *; grind)
  omega

private theorem p2_13 : p2 13 = 8192 := by change p2 (13 : Nat) = 8192; rw [← nat_p2]; grind
private theorem p2_36 : p2 ((13 : Int) + 23) = ((2 ^ 36 : Nat) : Rat) := (nat_p2 36).symm

private theorem f32_rup_c_step (zs : Option Bool) :
    (∀ r : F32, RoundsMode f32 .rup ((16777215 : Rat) * veltkampFactor f32) zs r →
      r.toRat? = some (((8390656 : Int) : Rat) * p2 13)) ∧
    (∃ r : F32, r.toRat? = some (((8390656 : Int) : Rat) * p2 13) ∧
      RoundsMode f32 .rup ((16777215 : Rat) * veltkampFactor f32) zs r) :=
  rup_grid_step (f32_rep_sc (n := 8390656) (e := 13) (by decide) (by grind))
    (by rw [f32_factor_val, p2_13]; grind) (by rw [f32_factor_val, p2_13]; grind)
    (by rw [f32_factor_val, p2_36]; grind)
    (Rat.le_trans (by rw [f32_factor_val]; grind) f32_maxF_ge40)

private theorem f32_rup_t_step (zs : Option Bool) :
    (∀ r : F32, RoundsMode f32 .rup (((8390656 : Int) : Rat) * p2 13 - 16777215) zs r →
      r.toRat? = some (((8388609 : Int) : Rat) * p2 13)) ∧
    (∃ r : F32, r.toRat? = some (((8388609 : Int) : Rat) * p2 13) ∧
      RoundsMode f32 .rup (((8390656 : Int) : Rat) * p2 13 - 16777215) zs r) :=
  rup_grid_step (f32_rep_sc (n := 8388609) (e := 13) (by decide) (by grind))
    (by rw [p2_13]; grind) (by rw [p2_13]; grind) (by rw [p2_13, p2_36]; grind)
    (Rat.le_trans (by rw [p2_13]; grind) f32_maxF_ge40)

/-- **Necessity of RNE (Concrete `binary32` Directed-Rounding Separation Counterexample):**
On `x = 2^24 - 1 = 16777215` with factor `2^12 + 1 = 4097`, **every** execution of the 4 Veltkamp
splitting steps under `ArchFloatCore.RoundsMode .binary32 .rup` yields `x_hi = 16769024` and
`x_lo = 8191`, violating both `x_lo ≤ 2^(s - 1)` (`2048 < 8191`) and exactness of `x_lo * x_lo`. -/
theorem veltkampSplit_rup_counterexample_binary32 {c t x_hi x_lo : F32}
    {zs1 zs2 zs3 zs4 : Option Bool}
    (hc : ArchFloatCore.RoundsMode Format.binary32 .rup
      ((16777215 : Rat) * veltkampFactor Format.binary32) zs1 c)
    (ht : ∀ cv, c.toRat? = some cv →
      ArchFloatCore.RoundsMode Format.binary32 .rup (cv - 16777215) zs2 t)
    (hhi : ∀ cv tv, c.toRat? = some cv → t.toRat? = some tv →
      ArchFloatCore.RoundsMode Format.binary32 .rup (cv - tv) zs3 x_hi)
    (hlo : ∀ hv, x_hi.toRat? = some hv →
      ArchFloatCore.RoundsMode Format.binary32 .rup (16777215 - hv) zs4 x_lo) :
    x_hi.toRat? = some 16769024 ∧
    x_lo.toRat? = some 8191 ∧
    (2 : Rat) ^ (veltkampShift Format.binary32 - 1) < (8191 : Rat) ∧
    ¬ Representable Format.binary32 ((8191 : Rat) * 8191) := by
  have hcv := (f32_rup_c_step zs1).1 c hc
  have htv := (f32_rup_t_step zs2).1 t (ht _ hcv)
  have hxhi := (rup_exact_step (by grind) (f32_rep_nat (n := 16769024) (by decide))).1 x_hi
    ((by rw [p2_13]; grind : ((8390656 : Int) : Rat) * p2 13 -
      ((8388609 : Int) : Rat) * p2 13 = 16769024) ▸ hhi _ _ hcv htv)
  have hxlo := (rup_exact_step (by grind) (f32_rep_nat (n := 8191) (by decide))).1 x_lo
    ((by grind : (16777215 : Rat) - 16769024 = 8191) ▸ hlo _ hxhi)
  exact ⟨hxhi, hxlo, by change (2 : Rat) ^ (11 : Nat) < 8191; grind, not_rep_8191_sq⟩

/-- Non-vacuity witness for `veltkampSplit_rup_counterexample_binary32`: concrete `F32` bit
patterns `x, factor, c, t, x_hi, x_lo` exist and satisfy every `RUP` rounding step, yielding
`x_lo = 8191 > 2^(s - 1)` and `¬ Representable .binary32 (x_lo * x_lo)`. -/
theorem veltkampSplit_rup_counterexample_exists_binary32 :
    ∃ (xBit fBit c t x_hi x_lo : F32),
      xBit.toRat? = some 16777215 ∧
      fBit.toRat? = some (veltkampFactor Format.binary32) ∧
      ArchFloatCore.RoundsMode Format.binary32 .rup
        ((16777215 : Rat) * veltkampFactor Format.binary32) (some false) c ∧
      (∃ cv, c.toRat? = some cv ∧
        ArchFloatCore.RoundsMode Format.binary32 .rup (cv - 16777215) none t ∧
        ∃ tv, t.toRat? = some tv ∧
          ArchFloatCore.RoundsMode Format.binary32 .rup (cv - tv) none x_hi ∧
          x_hi.toRat? = some 16769024 ∧
          ArchFloatCore.RoundsMode Format.binary32 .rup (16777215 - 16769024) none x_lo ∧
          x_lo.toRat? = some 8191 ∧
          (2 : Rat) ^ (veltkampShift Format.binary32 - 1) < (8191 : Rat) ∧
          ¬ Representable Format.binary32 ((8191 : Rat) * 8191)) := by
  obtain ⟨xBit, hxBit⟩ := f32_rep_nat (n := 16777215) (by decide)
  obtain ⟨fBit, hfBit⟩ := veltkampFactor_representable (f := f32) (by decide) (by decide)
  obtain ⟨c, hcv, hc⟩ := (f32_rup_c_step (some false)).2
  obtain ⟨t, htv, ht⟩ := (f32_rup_t_step none).2
  obtain ⟨x_hi, hxhi, hhi⟩ := (rup_exact_step (zs := none) (by grind)
    (f32_rep_nat (n := 16769024) (by decide))).2
  obtain ⟨x_lo, hxlo, hlo⟩ := (rup_exact_step (zs := none) (by grind)
    (f32_rep_nat (n := 8191) (by decide))).2
  exact ⟨xBit, fBit, c, t, x_hi, x_lo, hxBit, hfBit, hc, _, hcv, ht, _, htv,
    (by rw [p2_13]; grind : ((8390656 : Int) : Rat) * p2 13 -
      ((8388609 : Int) : Rat) * p2 13 = 16769024).symm ▸ hhi,
    hxhi, (by grind : (16777215 : Rat) - 16769024 = 8191).symm ▸ hlo, hxlo,
    by change (2 : Rat) ^ (11 : Nat) < 8191; grind, not_rep_8191_sq⟩

end Counterexample

end DekkerSplit
