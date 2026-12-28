/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.NondetFloat

namespace NondetFloat

open Float.Model
open UnpackedFloat hiding zero
open NondetFloatCore hiding Format
open NondetFloatCore.Bits (toRat? val zero signMask sign exp mant)

public section

namespace WP

@[expose] def Mono {α : Type} (w : WP α) : Prop :=
  ∀ ⦃Q Q' : α → Prop⦄, (∀ r, Q r → Q' r) → w Q → w Q'

@[expose] def Demonic {α : Type} (w : WP α) : Prop :=
  ∀ Q, (∀ r, w.Allows r → Q r) → w Q

variable {α : Type} {w : WP α}

theorem mono_of_demonic (hd : Demonic w) : Mono w :=
  fun _ _ h hQ => hd _ fun _ hr => h _ (hr _ hQ)

theorem not_vacuous_of_total : w.Total → ¬ w (fun _ => False)
  | ⟨_, _, hr⟩, h => hr _ h

theorem self (hd : Demonic w) {P : α → Prop} (h : w P) :
    w (fun r => P r ∧ ∀ Q, w Q → Q r) :=
  hd _ fun _ hr => ⟨hr _ h, hr⟩

end WP

theorem realize_demonic (f : Format) (v : Ideal) : WP.Demonic (realize f v) := by
  intro Q h
  cases v <;> first | exact fun r hr => h r fun _ g => g r hr | exact h _ fun _ g => g

private theorem zpow_pos (e : Int) : (0 : Rat) < 2 ^ e :=
  Rat.zpow_pos (by decide)

private theorem zpow_mono {a b : Int} (h : a ≤ b) : (2 : Rat) ^ a ≤ 2 ^ b := by
  let k := (b - a).toNat
  rw [show b = a + k by omega, Rat.zpow_add (by decide), Rat.zpow_natCast]
  simpa using Rat.mul_le_mul_of_nonneg_left
    (Rat.natCast_le_natCast.mpr (Nat.one_le_two_pow (n := k))) (Rat.le_of_lt (zpow_pos a))

private theorem exp_zero_ne (f : Format) : ((0#f.exponentBits) == -1#_) = false := by
  have := Nat.one_lt_two_pow (n := f.exponentBits) (by have := f.he; omega)
  rw [beq_eq_false_iff_ne, BitVec.neg_one_eq_allOnes, ne_eq, ← BitVec.toNat_inj]
  simp; omega

private theorem sm_ext {f : Format} {i n : Nat} (h : i + n < f.numBits) :
    (signMask f).raw.extractLsb' i n = 0#_ := by
  ext j hj; simp [signMask, BitVec.getLsbD_intMin]; omega

private theorem val_neg_fin {f : Format} {a : Bits f} {s : Bool} {q : Rat}
    (h : a.val = .fin s q) : a.neg.val = .fin (!s) (-q) := by
  have hx (i n) (hl : i + n < f.numBits) : a.neg.raw.extractLsb' i n = a.raw.extractLsb' i n := by
    simp [Bits.neg, BitVec.extractLsb'_xor, sm_ext hl]
  have hm0 : (signMask f).raw.msb = true := by
    have := f.he; simp [signMask, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_intMin, Format.numBits]; omega
  have he : a.neg.exp = a.exp := hx _ _ (by unfold Format.numBits; omega)
  have hm : a.neg.mant = a.mant := hx _ _ (by unfold Format.numBits; omega)
  have hs : a.neg.sign = !a.sign := by simp [sign, Bits.neg, hm0]
  unfold val at h ⊢; rw [he, hm, hs]; split at h
  · split at h <;> cases h
  · rename_i hn; simp only [hn, Val.fin.injEq] at h ⊢; rcases h with ⟨rfl, rfl⟩; cases a.sign <;> simp

private theorem rep_quantum (f : Format) (s : Bool) :
    Representable f (if s then -((2 : Rat) ^ f.minExponent) else 2 ^ f.minExponent) := by
  let b : Bits f := ⟨packComponents f (if s then .negative else .positive) 0#_ (BitVec.ofNat _ 1)⟩
  have h1 : (BitVec.ofNat f.mantissaBitsWithoutImplicit 1).toNat = 1 := by
    have := Nat.one_lt_two_pow (n := f.mantissaBitsWithoutImplicit) (by have := f.hm; omega)
    simp [Nat.mod_eq_of_lt this]
  have hs : b.sign = s := by
    have : f.numBits = 1 + f.exponentBits + f.mantissaBitsWithoutImplicit := rfl
    simp only [b, sign, packComponents, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_append,
      show ¬(f.numBits - 1 < f.mantissaBitsWithoutImplicit) by omega,
      show ¬(f.numBits - 1 - f.mantissaBitsWithoutImplicit < f.exponentBits) by omega,
      show f.numBits - 1 - f.mantissaBitsWithoutImplicit - f.exponentBits = 0 by omega, ↓reduceIte]
    cases s <;> decide
  exact ⟨b, by simp [toRat?, val, exp, mant, b, exp_zero_ne, h1, hs]⟩

theorem Bits.toRat?_zero (f : Format) (s : Bool) : (zero f s).toRat? = some 0 := by
  have hz (i n) (hl : i + n < f.numBits) : (zero f s).raw.extractLsb' i n = 0#_ := by
    cases s <;> simp [zero, sm_ext hl]
  have h1 : (zero f s).exp = 0#_ := hz _ _ (by unfold Format.numBits; omega)
  have h2 : (zero f s).mant = 0#_ := hz _ _ (by unfold Format.numBits; omega)
  simp [toRat?, val, h1, h2, exp_zero_ne]

section
variable {f : Format}

theorem Bits.toRat?_eq_some_iff {a : Bits f} {q : Rat} :
    a.toRat? = some q ↔ a.val = .fin a.sign q := by
  unfold toRat?; cases hv : a.val with
  | fin s x =>
    have : a.sign = s := by unfold val at hv; split at hv <;> (try split at hv) <;> simp_all
    simp [this, eq_comm]
  | _ => simp

private theorem quantum_mul {a : Bits f} {q : Rat}
    (ha : a.toRat? = some q) : ∃ k : Int, q = k * (2 : Rat) ^ f.minExponent := by
  have hv := Bits.toRat?_eq_some_iff.mp ha
  unfold val at hv; split at hv
  · split at hv <;> cases hv
  · simp only [Val.fin.injEq, true_and] at hv; subst hv
    suffices ∃ n : Nat, (if (a.exp == 0#_) = true then _ else _) = n * (2 : Rat) ^ f.minExponent by
      obtain ⟨n, hn⟩ := this; rw [hn]
      refine ⟨if a.sign then -n else n, ?_⟩; cases a.sign <;> simp [Rat.neg_mul, Rat.intCast_natCast]
    split
    · exact ⟨a.mant.toNat, rfl⟩
    · rename_i he0
      have : a.exp.toNat ≠ 0 := by simpa [← BitVec.toNat_inj] using he0
      have hexp : (a.exp.toNat : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit =
          ((a.exp.toNat - 1 : Nat) : Int) + f.minExponent := by
        unfold Format.minExponent Format.mantissaBits Format.exponentBias
        have := Nat.one_lt_two_pow (n := f.exponentBits - 1) (by have := f.he; omega)
        have : (2 : Int) ^ (f.exponentBits - 1) = ((2 ^ (f.exponentBits - 1) : Nat) : Int) := by simp
        omega
      refine ⟨(2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat) * 2 ^ (a.exp.toNat - 1), ?_⟩
      rw [hexp, Rat.zpow_add (by decide), ← Rat.mul_assoc, Rat.zpow_natCast]
      simp [Rat.natCast_mul, Rat.natCast_pow]

theorem Representable.abs_le_maxFinite {q : Rat}
    (h : Representable f q) : q.abs ≤ maxFinite f := by
  obtain ⟨a, ha⟩ := h
  have hv := Bits.toRat?_eq_some_iff.mp ha
  unfold val at hv; split at hv
  · split at hv <;> cases hv
  · rename_i hn
    simp only [Val.fin.injEq, true_and] at hv; subst hv
    have := f.he; have := a.mant.isLt; have := a.exp.isLt
    have : a.exp.toNat ≠ 2 ^ f.exponentBits - 1 := by
      simpa [BitVec.neg_one_eq_allOnes, ← BitVec.toNat_inj] using hn
    have : 2 ^ f.exponentBits = 2 * 2 ^ (f.exponentBits - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    have : 1 < 2 ^ (f.exponentBits - 1) := Nat.one_lt_two_pow (by omega)
    have : 2 ^ f.mantissaBits = 2 * 2 ^ f.mantissaBitsWithoutImplicit := by
      rw [Format.mantissaBits, Nat.pow_add, Nat.pow_one]
    have hbd {k : Nat} {e : Int} (hs : k ≤ 2 ^ f.mantissaBits - 1)
        (he : e ≤ emax f - f.mantissaBitsWithoutImplicit) :
        ((k : Rat) * 2 ^ e).abs ≤ maxFinite f := by
      have hp := Rat.le_of_lt (zpow_pos e)
      rw [Rat.abs_of_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hp)]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hs) hp)
        (Rat.mul_le_mul_of_nonneg_left (zpow_mono he) Rat.natCast_nonneg)
    have ha' {x : Rat} : (if a.sign then -x else x).abs = x.abs := by cases a.sign <;> simp
    rw [ha']; split
    · exact hbd (by omega) (by
        unfold Format.minExponent Format.mantissaBits emax Format.exponentBias
        have : (2 : Int) ^ (f.exponentBits - 1) = ((2 ^ (f.exponentBits - 1) : Nat) : Int) := by simp
        omega)
    · exact hbd (by omega) (by unfold emax Format.exponentBias; omega)

theorem Rounds.mem_Icc {q lo hi : Rat} {zs : Option Bool} {r : Bits f}
    (hlo : Representable f lo) (hhi : Representable f hi)
    (h1 : lo ≤ q) (h2 : q ≤ hi) (hr : Rounds f q zs r) :
    ∃ rv : Rat, r.toRat? = some rv ∧ lo ≤ rv ∧ rv ≤ hi := by
  have := Representable.abs_le_maxFinite hlo
  have := Representable.abs_le_maxFinite hhi
  unfold Rounds at hr
  cases hv : r.val <;> rw [hv] at hr
  · exact hr.elim
  · grind [Rat.abs, hr.2]
  · exact ⟨_, by simp [toRat?, hv], (hr.2 lo hlo).1 h1, (hr.2 hi hhi).2 h2⟩

theorem Rounds.exact {q : Rat} {zs : Option Bool} {r : Bits f}
    (hrep : Representable f q) (hr : Rounds f q zs r) : r.toRat? = some q := by
  obtain ⟨rv, hrv, _, _⟩ := Rounds.mem_Icc hrep hrep Rat.le_refl Rat.le_refl hr
  grind

theorem SqrtRounds.exact {x y : Rat} {r : Bits f}
    (hrep : Representable f y) (hy : 0 ≤ y) (hsq : y * y = x)
    (hr : SqrtRounds f x r) : r.toRat? = some y := by
  obtain ⟨rv, hrv, h⟩ := hr
  have ⟨a, b⟩ := h y hrep
  have : rv = y := by grind [a (Or.inr (hsq ▸ Rat.le_refl)), b ⟨hy, hsq ▸ Rat.le_refl⟩]
  simp [toRat?, hrv, this]

theorem add_exact {a b : Bits f} {x y q : Rat} {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hq : x + y = q) (hrep : Representable f q)
    (k : ∀ r : Bits f, r.toRat? = some q → Q r) :
    add a b Q := by
  unfold add realize
  rw [Bits.toRat?_eq_some_iff.mp ha, Bits.toRat?_eq_some_iff.mp hb]
  exact fun _ hr => k _ (Rounds.exact hrep (hq ▸ hr))

theorem add_mem_Icc {a b : Bits f} {x y lo hi : Rat} {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hlo : Representable f lo) (hhi : Representable f hi)
    (h1 : lo ≤ x + y) (h2 : x + y ≤ hi)
    (k : ∀ r : Bits f, (∃ rv : Rat, r.toRat? = some rv ∧ lo ≤ rv ∧ rv ≤ hi) → Q r) :
    add a b Q := by
  unfold add realize
  rw [Bits.toRat?_eq_some_iff.mp ha, Bits.toRat?_eq_some_iff.mp hb]
  exact fun _ hr => k _ (Rounds.mem_Icc hlo hhi h1 h2 hr)

theorem ofRat_exact {q : Rat} {Q : Bits f → Prop}
    (hrep : Representable f q) (k : ∀ r : Bits f, r.toRat? = some q → Q r) :
    ofRat (f := f) q Q :=
  fun _ hr => k _ (Rounds.exact hrep hr)

theorem toInt_exact {signed : Bool} {w : Nat} {a : Bits f} {n : Int} {Q : BitVec w → Prop}
    (ha : a.toRat? = some (n : Rat)) (hin : InRange signed w n) (hQ : Q (BitVec.ofInt w n)) :
    toInt signed w a Q := by
  simp [toInt, toIntBy, ha, IntRnd.dyn, hin, hQ]

theorem toIntTrunc_exact {signed : Bool} {w : Nat} {a : Bits f} {n : Int} {Q : BitVec w → Prop}
    (ha : a.toRat? = some (n : Rat)) (hin : InRange signed w n) (hQ : Q (BitVec.ofInt w n)) :
    toIntTrunc signed w a Q := by
  simp [toIntTrunc, toIntBy, ha, IntRnd.trunc, ratTrunc, hin, hQ]

theorem sub_eq_zero_iff {a b : Bits f} {x y : Rat}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y) :
    sub a b (fun r => r.toRat? = some 0 ↔ x = y) := by
  unfold sub add realize
  rw [Bits.toRat?_eq_some_iff.mp ha, val_neg_fin (Bits.toRat?_eq_some_iff.mp hb)]
  intro r hr
  constructor
  · intro hr0
    exact Classical.byContradiction fun hne => by
      obtain ⟨kx, rfl⟩ := quantum_mul ha
      obtain ⟨ky, rfl⟩ := quantum_mul hb
      have hq := zpow_pos f.minExponent
      unfold Rounds at hr; rw [Bits.toRat?_eq_some_iff.mp hr0] at hr
      rcases Int.lt_or_gt_of_ne (show kx ≠ ky from fun h => hne (h ▸ rfl)) with h | h
      · have := Rat.mul_le_mul_of_nonneg_right
          (Rat.intCast_le_intCast.mpr (show kx - ky ≤ -1 by omega)) (Rat.le_of_lt hq)
        have := (hr.2 _ (by simpa using rep_quantum f true)).2 (by grind [Rat.intCast_sub]); grind
      · have := Rat.mul_le_mul_of_nonneg_right
          (Rat.intCast_le_intCast.mpr (show (1 : Int) ≤ kx - ky by omega)) (Rat.le_of_lt hq)
        have := (hr.2 _ (by simpa using rep_quantum f false)).1 (by grind [Rat.intCast_sub]); grind
  · rintro rfl
    exact Rounds.exact ⟨_, Bits.toRat?_zero f false⟩ (by simpa [show x + -x = 0 by grind] using hr)

end
end

end NondetFloat
