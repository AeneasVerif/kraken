/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.NondetNormalFloat

namespace NondetNormalFloat

open Float.Model
open UnpackedFloat hiding zero
open NondetFloatCore hiding Format
open NondetFloatCore.Bits (toNormalRat? normVal? zero sign exp mant isSubnormal)

public section

namespace WP

@[expose] def Mono {α : Type} (w : WP α) : Prop :=
  ∀ ⦃Q Q' : α → Prop⦄, (∀ r, Q r → Q' r) → w Q → w Q'

@[expose] def Demonic {α : Type} (w : WP α) : Prop :=
  ∀ Q, (∀ r, w.Allows r → Q r) → w Q

variable {α : Type} {w : WP α}

theorem mono_of_demonic (hd : Demonic w) : Mono w :=
  fun _ _ h hQ => hd _ fun _ hr => h _ (hr _ hQ)

theorem not_vacuous_of_total (ht : w.Total) : ¬ w (fun _ => False) :=
  fun h => let ⟨_, _, hr⟩ := ht; hr _ h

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

private theorem minNormal_eq (f : Format) :
    minNormal f = ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Rat) *
      2 ^ (emin f - f.mantissaBitsWithoutImplicit) := by
  rw [minNormal, Rat.natCast_pow, Rat.natCast_ofNat, ← Rat.zpow_natCast, ← Rat.zpow_add (by decide)]
  congr 1; omega

private theorem normalRep_zero (f : Format) : NormalRep f 0 :=
  ⟨zero f false, by
    simp [toNormalRat?, normVal?, exp, mant, unpackExponent, unpackMantissa, zero, exp_zero_ne]⟩

private theorem normalRep_minNormal (f : Format) (s : Bool) :
    NormalRep f (if s then -minNormal f else minNormal f) := by
  let b : Bits f := ⟨packComponents f (if s then .negative else .positive) (BitVec.ofNat _ 1) 0#_⟩
  have he4 : 3 < 2 ^ f.exponentBits := by
    have := Nat.pow_le_pow_right (n := 2) (by omega) f.he; omega
  have h1 : (BitVec.ofNat f.exponentBits 1).toNat = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < 2 ^ f.exponentBits)]
  have hne_all : ((BitVec.ofNat f.exponentBits 1) == -1#_) = false := by
    rw [beq_eq_false_iff_ne, BitVec.neg_one_eq_allOnes, ne_eq, ← BitVec.toNat_inj]
    simp only [h1, BitVec.toNat_allOnes]; omega
  have hne_zero : ((BitVec.ofNat f.exponentBits 1) == 0#_) = false := by
    rw [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj]; simp [h1]
  have hs : b.sign = s := by
    have : f.numBits = 1 + f.exponentBits + f.mantissaBitsWithoutImplicit := rfl
    simp only [b, sign, packComponents, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_append,
      show ¬(f.numBits - 1 < f.mantissaBitsWithoutImplicit) by omega,
      show ¬(f.numBits - 1 - f.mantissaBitsWithoutImplicit < f.exponentBits) by omega,
      show f.numBits - 1 - f.mantissaBitsWithoutImplicit - f.exponentBits = 0 by omega, ↓reduceIte]
    cases s <;> decide
  exact ⟨b, by simp [toNormalRat?, normVal?, exp, mant, b, hne_all, hne_zero, h1, hs,
    minNormal_eq, emin, Rat.natCast_pow]⟩

section
variable {f : Format}

private theorem normVal?_sign_eq {a : Bits f} {s : Bool} {q : Rat}
    (h : a.normVal? = some (.fin s q)) : a.sign = s := by
  unfold normVal? at h; split at h
  · split at h <;> cases h
  · split at h
    · split at h <;> simp_all
    · simp_all

theorem Bits.toNormalRat?_eq_some_iff {a : Bits f} {q : Rat} :
    a.toNormalRat? = some q ↔ a.normVal? = some (.fin a.sign q) := by
  unfold toNormalRat?; cases hv : a.normVal? with
  | none => simp
  | some v => cases v with
    | fin s x => rw [normVal?_sign_eq hv]; simp [eq_comm]
    | _ => simp

theorem inVal_of_normVal? {a : Bits f} {u : Val}
    (h : a.normVal? = some u) {v : Val} : InVal a v ↔ v = u := by
  simp [InVal, h]

theorem inVal_of_toNormalRat? {a : Bits f} {q : Rat}
    (h : a.toNormalRat? = some q) {v : Val} : InVal a v ↔ v = .fin a.sign q :=
  inVal_of_normVal? (Bits.toNormalRat?_eq_some_iff.mp h)

theorem inVal_subnormal_bound {a : Bits f} (hs : a.isSubnormal = true)
    {v : Val} (hv : InVal a v) :
    ∃ q : Rat, v = .fin a.sign q ∧ q.abs < minNormal f := by
  have ⟨he0, hm0⟩ := Bool.and_eq_true_iff.mp hs
  have hnone : a.normVal? = none := by
    simp [normVal?, beq_iff_eq.mp he0, exp_zero_ne, show (a.mant == 0#_) = false by simpa [bne] using hm0]
  rw [InVal, hnone] at hv; obtain ⟨q, rfl, hq⟩ := hv
  have := zpow_pos (emin f)
  exact ⟨q, rfl, by cases hs' : a.sign <;> simp [hs'] at hq <;> grind [Rat.abs, minNormal]⟩

theorem inVal_finite_bound {a : Bits f} (hfin : a.exp ≠ -1#_)
    {v : Val} (hv : InVal a v) :
    ∃ q : Rat, v = .fin a.sign q ∧ (a.isSubnormal = true → q.abs < minNormal f) := by
  cases hs : a.isSubnormal
  · have hne : (a.exp == -1#_) = false := beq_eq_false_iff_ne.mpr hfin
    by_cases he : (a.exp == 0#_) = true
    · have hm : (a.mant == 0#_) = true := by simpa [isSubnormal, bne, he] using hs
      exact ⟨0, by simpa [InVal, normVal?, hne, he, hm] using hv, by simp⟩
    · exact ⟨_, by simpa [InVal, normVal?, hne, he] using hv, by simp⟩
  · obtain ⟨q, rfl, h⟩ := inVal_subnormal_bound hs hv
    exact ⟨q, rfl, fun _ => h⟩

theorem NormalRep.bounds {q : Rat} (h : NormalRep f q) :
    (q = 0 ∨ minNormal f ≤ q.abs) ∧ q.abs ≤ maxFinite f := by
  obtain ⟨a, ha⟩ := h
  have hv := Bits.toNormalRat?_eq_some_iff.mp ha
  unfold normVal? at hv; split at hv
  · split at hv <;> cases hv
  · split at hv
    · split at hv
      · simp only [Option.some.injEq, Val.fin.injEq, true_and] at hv; subst hv
        exact ⟨Or.inl rfl, by
          simpa [Rat.abs, maxFinite] using
            Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (zpow_pos _))⟩
      · cases hv
    · rename_i hn he0
      simp only [Option.some.injEq, Val.fin.injEq, true_and] at hv; subst hv
      have := f.he; have := a.mant.isLt; have := a.exp.isLt
      have : a.exp.toNat ≠ 2 ^ f.exponentBits - 1 := by
        simpa [BitVec.neg_one_eq_allOnes, ← BitVec.toNat_inj] using hn
      have : a.exp.toNat ≠ 0 := by simpa [← BitVec.toNat_inj] using he0
      have : 2 ^ f.exponentBits = 2 * 2 ^ (f.exponentBits - 1) := by
        rw [← Nat.pow_succ']; congr 1; omega
      have : 1 < 2 ^ (f.exponentBits - 1) := Nat.one_lt_two_pow (by omega)
      have : 2 ^ f.mantissaBits = 2 * 2 ^ f.mantissaBitsWithoutImplicit := by
        rw [Format.mantissaBits, Nat.pow_add, Nat.pow_one]
      have ha' {x : Rat} : (if a.sign then -x else x).abs = x.abs := by cases a.sign <;> simp
      rw [ha', Rat.abs_of_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (zpow_pos _)))]
      have hmul {x y : Nat} {e1 e2 : Int} (h1 : x ≤ y) (h2 : e1 ≤ e2) :
          (x : Rat) * 2 ^ e1 ≤ (y : Rat) * 2 ^ e2 :=
        Rat.le_trans
          (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h1) (Rat.le_of_lt (zpow_pos _)))
          (Rat.mul_le_mul_of_nonneg_left (zpow_mono h2) Rat.natCast_nonneg)
      exact ⟨Or.inr (minNormal_eq f ▸ hmul (by omega) (by unfold emin; omega)),
        hmul (by omega) (by unfold emax Format.exponentBias; omega)⟩

theorem Rounds.exact_normal {q : Rat} {zs : Option Bool} {r : Bits f}
    (hrep : NormalRep f q) (hr : Rounds f q zs r) : r.toNormalRat? = some q := by
  have ⟨hnorm, hmax⟩ := NormalRep.bounds hrep
  unfold Rounds at hr
  cases hv : r.normVal? <;> rw [hv] at hr
  · cases r.sign <;> simp at hr <;> grind [Rat.abs]
  · rename_i v; cases v with
    | nan => exact hr.elim
    | inf _ => grind [Rat.abs, hr.2]
    | fin _ rv =>
      have ⟨h1, h2⟩ := hr.2 q hrep
      simp [toNormalRat?, hv, show rv = q by grind [h1 Rat.le_refl, h2 Rat.le_refl]]

theorem SqrtRounds.exact_normal {x y : Rat} {r : Bits f}
    (hrep : NormalRep f y) (hy : 0 ≤ y) (hsq : y * y = x)
    (hr : SqrtRounds f x r) : r.toNormalRat? = some y := by
  have ⟨hnorm, _⟩ := NormalRep.bounds hrep
  unfold SqrtRounds at hr
  cases hv : r.normVal? <;> rw [hv] at hr
  · rcases hnorm with rfl | hge
    · grind
    · have hmn : 0 < minNormal f := zpow_pos (emin f)
      have hge' : minNormal f ≤ y := by grind [Rat.abs]
      have := Rat.le_trans
        (Rat.mul_le_mul_of_nonneg_left hge' (Rat.le_of_lt hmn))
        (Rat.mul_le_mul_of_nonneg_right hge' hy)
      grind
  · rename_i v; cases v with
    | nan | inf _ => exact hr.elim
    | fin s rv => cases s with
      | true => exact hr.elim
      | false =>
        have ⟨h1, h2⟩ := hr y hrep
        have : rv = y := by grind [h1 (Or.inr (hsq ▸ Rat.le_refl)), h2 ⟨hy, hsq ▸ Rat.le_refl⟩]
        simp [toNormalRat?, hv, this]

theorem Rounds.mem_Icc {q lo hi : Rat} {zs : Option Bool} {r : Bits f}
    (hlo : NormalRep f lo) (hhi : NormalRep f hi)
    (h1 : lo ≤ q) (h2 : q ≤ hi) (hr : Rounds f q zs r) :
    ∀ v, InVal r v → ∃ rv : Rat, v = .fin r.sign rv ∧ lo ≤ rv ∧ rv ≤ hi := by
  have ⟨_, _⟩ := NormalRep.bounds hlo
  have ⟨_, _⟩ := NormalRep.bounds hhi
  intro v hv
  unfold Rounds at hr; unfold InVal at hv
  cases hn : r.normVal? <;> rw [hn] at hr hv
  · obtain ⟨rv, rfl, hrv⟩ := hv
    cases hs : r.sign <;> simp [hs] at hr hrv <;> exact ⟨rv, rfl, by grind [Rat.abs], by grind [Rat.abs]⟩
  · subst hv; cases v with
    | nan => exact hr.elim
    | inf _ => grind [Rat.abs, hr.2]
    | fin _ rv =>
      rw [← normVal?_sign_eq hn]
      exact ⟨rv, rfl, (hr.2 lo hlo).1 h1, (hr.2 hi hhi).2 h2⟩

theorem Rounds.subnormal_width {q : Rat} {zs : Option Bool} {r : Bits f}
    (hq : q.abs < minNormal f) (hr : Rounds f q zs r) :
    ∀ v, InVal r v → ∃ rv : Rat, v = .fin r.sign rv ∧ (rv - q).abs ≤ minNormal f := by
  intro v hv
  rcases Rat.le_total (a := 0) (b := q) with hq0 | hq0
  · obtain ⟨rv, rfl, _, _⟩ := Rounds.mem_Icc (normalRep_zero f)
      (by simpa using normalRep_minNormal f false) hq0 (by grind [Rat.abs]) hr v hv
    exact ⟨rv, rfl, by grind [Rat.abs]⟩
  · obtain ⟨rv, rfl, _, _⟩ := Rounds.mem_Icc (by simpa using normalRep_minNormal f true)
      (normalRep_zero f) (by grind [Rat.abs]) hq0 hr v hv
    exact ⟨rv, rfl, by grind [Rat.abs]⟩

theorem add_exact {a b : Bits f} {x y q : Rat} {Q : Bits f → Prop}
    (ha : a.toNormalRat? = some x) (hb : b.toNormalRat? = some y)
    (hq : x + y = q) (hrep : NormalRep f q)
    (k : ∀ r : Bits f, r.toNormalRat? = some q → Q r) :
    add a b Q := by
  intro _ _ ha' hb'
  rw [(inVal_of_toNormalRat? ha).mp ha', (inVal_of_toNormalRat? hb).mp hb']
  exact fun _ hr => k _ (Rounds.exact_normal hrep (hq ▸ hr))

theorem ofRat_exact {q : Rat} {Q : Bits f → Prop}
    (hrep : NormalRep f q) (k : ∀ r : Bits f, r.toNormalRat? = some q → Q r) :
    ofRat (f := f) q Q :=
  fun _ hr => k _ (Rounds.exact_normal hrep hr)

theorem toInt_exact {signed : Bool} {w : Nat} {a : Bits f} {n : Int} {Q : BitVec w → Prop}
    (ha : a.toNormalRat? = some (n : Rat)) (hin : InRange signed w n)
    (hQ : Q (BitVec.ofInt w n)) :
    toInt signed w a Q := by
  intro _ h; rw [(inVal_of_toNormalRat? ha).mp h]; simp [IntRnd.dyn, hin, hQ]

theorem toIntTrunc_exact {signed : Bool} {w : Nat} {a : Bits f} {n : Int} {Q : BitVec w → Prop}
    (ha : a.toNormalRat? = some (n : Rat)) (hin : InRange signed w n)
    (hQ : Q (BitVec.ofInt w n)) :
    toIntTrunc signed w a Q := by
  intro _ h; rw [(inVal_of_toNormalRat? ha).mp h]; simp [IntRnd.trunc, ratTrunc, hin, hQ]

end
end

end NondetNormalFloat
