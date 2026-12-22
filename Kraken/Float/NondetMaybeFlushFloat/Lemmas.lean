/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.NondetMaybeFlushFloat.Extras

namespace NondetMaybeFlushFloat

open Float.Model
open NondetFloatCore hiding Format
open NondetFloatCore.Bits (toRat? val zero signMask sign exp mant isSubnormal flush)

public section

private theorem zpow_pos (e : Int) : (0 : Rat) < 2 ^ e :=
  Rat.zpow_pos (by decide)

private theorem zpow_mono {a b : Int} (h : a ≤ b) : (2 : Rat) ^ a ≤ 2 ^ b := by
  let k := (b - a).toNat
  rw [show b = a + k by omega, Rat.zpow_add (by decide), Rat.zpow_natCast]
  simpa using Rat.mul_le_mul_of_nonneg_left
    (Rat.natCast_le_natCast.mpr (Nat.one_le_two_pow (n := k))) (Rat.le_of_lt (zpow_pos a))

@[simp] theorem ratTrunc_intCast (n : Int) : ratTrunc (n : Rat) = n := by
  unfold ratTrunc; split <;> simp

@[simp] theorem IntRnd.dyn_intCast (n t : Int) : IntRnd.dyn (n : Rat) t ↔ t = n := by
  simp [IntRnd.dyn]

@[simp] theorem IntRnd.trunc_intCast (n t : Int) : IntRnd.trunc (n : Rat) t ↔ t = n := by
  simp [IntRnd.trunc]

@[simp] theorem IntRnd.floor_intCast (n t : Int) : IntRnd.floor (n : Rat) t ↔ t = n := by
  simp [IntRnd.floor]

@[simp] theorem IntRnd.ceil_intCast (n t : Int) : IntRnd.ceil (n : Rat) t ↔ t = n := by
  simp [IntRnd.ceil]

private theorem eq_floor_iff {q : Rat} {t : Int} :
    t = q.floor ↔ (t : Rat) ≤ q ∧ q < (t : Rat) + 1 := by
  have := @Rat.le_floor_iff t q; have := @Rat.floor_lt_iff q (t + 1); grind [Rat.intCast_add]

private theorem eq_ceil_iff {q : Rat} {t : Int} :
    t = q.ceil ↔ (t : Rat) - 1 < q ∧ q ≤ (t : Rat) := by
  have := @Rat.ceil_le_iff q t; have := @Rat.lt_ceil_iff q (t - 1); grind [Rat.intCast_sub]

theorem IntRnd.dyn_iff_strict (q : Rat) (t : Int) :
    IntRnd.dyn q t ↔ (t : Rat) - 1 < q ∧ q < (t : Rat) + 1 := by
  rw [IntRnd.dyn, eq_floor_iff, eq_ceil_iff]; grind

theorem IntRnd.trunc_iff_strict (q : Rat) (t : Int) :
    IntRnd.trunc q t ↔
      ((t : Rat) - 1 < q ∧ q < (t : Rat) + 1) ∧
      (0 ≤ q → (t : Rat) ≤ q) ∧ (q ≤ 0 → q ≤ (t : Rat)) := by
  unfold IntRnd.trunc ratTrunc; split
  · have : q = 0 → t = q.floor → 0 ≤ (t : Rat) := by rintro rfl rfl; decide
    have := eq_floor_iff (q := q) (t := t); grind
  · rw [eq_ceil_iff]; grind

namespace WP

@[expose] def Mono {α : Type} (w : WP α) : Prop :=
  ∀ ⦃Q Q' : α → Prop⦄, (∀ r, Q r → Q' r) → w Q → w Q'

theorem not_vacuous_of_total {α : Type} {w : WP α} (ht : w.Total) : ¬ w (fun _ => False) :=
  fun h => let ⟨_, _, hr⟩ := ht; hr _ h

end WP

namespace Val

@[simp] theorem mul_fin_fin (s t : Bool) (x y : Rat) :
    (Val.fin s x).mul (Val.fin t y) = .fin (s ^^ t) (x * y) := rfl

@[simp] theorem add_fin_fin (s t : Bool) (x y : Rat) :
    (Val.fin s x).add (Val.fin t y) = .fin (x + y) (if s = t then some s else none) := rfl

@[simp] theorem div_fin_fin {s t : Bool} {x y : Rat} (hy : y ≠ 0) :
    (Val.fin s x).div (Val.fin t y) = .fin (s ^^ t) (x / y) := by
  simp [Val.div, hy]

@[simp] theorem exact_fin (s : Bool) (q : Rat) : (Val.fin s q).exact = .fin q (some s) := rfl
@[simp] theorem exact_inf (s : Bool) : (Val.inf s).exact = .inf s := rfl
@[simp] theorem exact_nan : Val.nan.exact = .nan := rfl

end Val

namespace Bits
variable {f : Format}

@[simp] theorem flush_false (a : Bits f) : a.flush false = a := by simp [flush]

theorem flush_of_not_subnormal {a : Bits f} (h : a.isSubnormal = false) (d : Bool) :
    a.flush d = a := by simp [flush, h]

theorem isNaN_iff_val_eq_nan (a : Bits f) : a.isNaN = true ↔ a.val = .nan := by
  unfold NondetFloatCore.Bits.isNaN val; split <;> (try split) <;> grind

theorem val_of_isNaN {a : Bits f} (h : a.isNaN = true) : a.val = .nan :=
  (isNaN_iff_val_eq_nan a).mp h

theorem val_sign_eq {a : Bits f} {s : Bool} {q : Rat} (h : a.val = .fin s q) : a.sign = s := by
  unfold val at h; split at h <;> (try split at h) <;> simp_all

theorem val_inf_sign_eq {a : Bits f} {s : Bool} (h : a.val = .inf s) : a.sign = s := by
  unfold val at h; split at h <;> (try split at h) <;> simp_all

theorem toRat?_eq_some_iff {a : Bits f} {q : Rat} :
    a.toRat? = some q ↔ a.val = .fin a.sign q := by
  unfold toRat?; cases hv : a.val with
  | fin s x => rw [val_sign_eq hv]; simp [eq_comm]
  | _ => simp

theorem isNaN_false_of_toRat? {a : Bits f} {q : Rat} (h : a.toRat? = some q) :
    a.isNaN = false := by
  have := toRat?_eq_some_iff.mp h
  rw [Bool.eq_false_iff, ne_eq, isNaN_iff_val_eq_nan]; simp [this]

private theorem toRat?_sign_bound {a : Bits f} {q : Rat} (h : a.toRat? = some q) :
    if a.sign then q ≤ 0 else 0 ≤ q := by
  have hv := toRat?_eq_some_iff.mp h
  unfold val at hv; split at hv
  · split at hv <;> cases hv
  · simp only [Val.fin.injEq, true_and] at hv; subst hv
    cases a.sign <;> simp only [Bool.false_eq_true, ↓reduceIte, Rat.neg_le_iff, Rat.neg_zero] <;>
      split <;> exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (zpow_pos _))

theorem toRat?_sign_nonneg {a : Bits f} {q : Rat}
    (h : a.toRat? = some q) (hs : a.sign = false) : 0 ≤ q := by
  simpa [hs] using toRat?_sign_bound h

theorem toRat?_sign_nonpos {a : Bits f} {q : Rat}
    (h : a.toRat? = some q) (hs : a.sign = true) : q ≤ 0 := by
  simpa [hs] using toRat?_sign_bound h

theorem sign_of_toRat?_pos {a : Bits f} {q : Rat} (h : a.toRat? = some q) (hq : 0 < q) :
    a.sign = false := by
  have := toRat?_sign_bound h; cases hs : a.sign <;> simp [hs] at this <;> grind

theorem sign_of_toRat?_neg {a : Bits f} {q : Rat} (h : a.toRat? = some q) (hq : q < 0) :
    a.sign = true := by
  have := toRat?_sign_bound h; cases hs : a.sign <;> simp [hs] at this <;> grind

theorem toRat?_zero (f : Format) (s : Bool) : (zero f s).toRat? = some 0 := by
  have hz (i n) (h : i + n < f.numBits) : (zero f s).raw.extractLsb' i n = 0#_ := by
    ext j hj; cases s <;> simp [zero, signMask, BitVec.getLsbD_intMin]; omega
  have h1 : (zero f s).exp = 0#_ := hz _ _ (by unfold Format.numBits; omega)
  have h2 : (zero f s).mant = 0#_ := hz _ _ (by unfold Format.numBits; omega)
  have hne : ((0#f.exponentBits) == -1#_) = false := by
    have := Nat.one_lt_two_pow (n := f.exponentBits) (by have := f.he; omega)
    rw [beq_eq_false_iff_ne, BitVec.neg_one_eq_allOnes, ne_eq, ← BitVec.toNat_inj]; simp; omega
  simp [toRat?, val, h1, h2, hne]

theorem flush_mem_Icc {a : Bits f} {x lo hi : Rat}
    (ha : a.toRat? = some x) (hlo0 : lo ≤ 0) (hhi0 : 0 ≤ hi)
    (h1 : lo ≤ x) (h2 : x ≤ hi) (d : Bool) :
    ∃ x', (a.flush d).toRat? = some x' ∧ lo ≤ x' ∧ x' ≤ hi := by
  unfold flush; split
  · exact ⟨0, toRat?_zero f a.sign, hlo0, hhi0⟩
  · exact ⟨x, ha, h1, h2⟩

end Bits

section
variable {f : Format}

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

theorem Representable.le_maxFinite {q : Rat} (h : Representable f q) : q ≤ maxFinite f := by
  have := Representable.abs_le_maxFinite h; grind [Rat.abs]

theorem Representable.neg_maxFinite_le {q : Rat} (h : Representable f q) : -maxFinite f ≤ q := by
  have := Representable.abs_le_maxFinite h; grind [Rat.abs]

theorem Brackets.exact {below above : Rat → Prop} {q rv : Rat}
    (hrep : Representable f q) (hb : below q) (ha : above q)
    (h : Brackets f below above rv) : rv = q := by
  have ⟨h1, h2⟩ := h q hrep; grind [h1 hb, h2 ha]

theorem Brackets.mem_Icc {below above : Rat → Prop} {lo hi rv : Rat}
    (hlo : Representable f lo) (hhi : Representable f hi)
    (hblo : below lo) (hahi : above hi)
    (h : Brackets f below above rv) : lo ≤ rv ∧ rv ≤ hi :=
  ⟨(h lo hlo).1 hblo, (h hi hhi).2 hahi⟩

private theorem Rounds.cases_Icc {q lo hi : Rat} {zs : Option Bool} {r : Bits f}
    (hlo : Representable f lo) (hhi : Representable f hi)
    (h1 : lo ≤ q) (h2 : q ≤ hi) (hr : Rounds f q zs r) :
    ∃ rv : Rat, r.toRat? = some rv ∧ ((lo ≤ rv ∧ rv ≤ hi) ∨ (rv = 0 ∧ q.abs < minNormal f)) := by
  have := Representable.abs_le_maxFinite hlo
  have := Representable.abs_le_maxFinite hhi
  unfold Rounds at hr
  cases hv : r.val <;> rw [hv] at hr
  · exact hr.elim
  · grind [Rat.abs, hr.2]
  · exact ⟨_, by simp [toRat?, hv], hr.2.imp (Brackets.mem_Icc hlo hhi h1 h2) id⟩

theorem Rounds.mem_Icc {q lo hi : Rat} {zs : Option Bool} {r : Bits f}
    (hlo : Representable f lo) (hhi : Representable f hi)
    (hlo0 : lo ≤ 0) (hhi0 : 0 ≤ hi)
    (h1 : lo ≤ q) (h2 : q ≤ hi) (hr : Rounds f q zs r) :
    ∃ rv : Rat, r.toRat? = some rv ∧ lo ≤ rv ∧ rv ≤ hi := by
  obtain ⟨rv, hrv, h | ⟨rfl, _⟩⟩ := Rounds.cases_Icc hlo hhi h1 h2 hr
  · exact ⟨rv, hrv, h⟩
  · exact ⟨0, hrv, hlo0, hhi0⟩

theorem Rounds.mem_Icc_normal {q lo hi : Rat} {zs : Option Bool} {r : Bits f}
    (hlo : Representable f lo) (hhi : Representable f hi)
    (hnorm : minNormal f ≤ q.abs)
    (h1 : lo ≤ q) (h2 : q ≤ hi) (hr : Rounds f q zs r) :
    ∃ rv : Rat, r.toRat? = some rv ∧ lo ≤ rv ∧ rv ≤ hi := by
  obtain ⟨rv, hrv, h | ⟨_, _⟩⟩ := Rounds.cases_Icc hlo hhi h1 h2 hr
  · exact ⟨rv, hrv, h⟩
  · grind

theorem Rounds.exact {q : Rat} {zs : Option Bool} {r : Bits f}
    (hrep : Representable f q) (hnorm : q = 0 ∨ minNormal f ≤ q.abs)
    (hr : Rounds f q zs r) : r.toRat? = some q := by
  rcases hnorm with rfl | hn
  · obtain ⟨_, hrv, _, _⟩ := Rounds.mem_Icc hrep hrep Rat.le_refl Rat.le_refl Rat.le_refl Rat.le_refl hr
    grind
  · obtain ⟨_, hrv, _, _⟩ := Rounds.mem_Icc_normal hrep hrep hn Rat.le_refl Rat.le_refl hr
    grind

theorem Rounds.not_isNaN {q : Rat} {zs : Option Bool} {r : Bits f}
    (hr : Rounds f q zs r) : r.isNaN = false := by
  rw [Bool.eq_false_iff, ne_eq, Bits.isNaN_iff_val_eq_nan]
  intro h; unfold Rounds at hr; rw [h] at hr; exact hr

theorem Rounds.signOk {q : Rat} {zs : Option Bool} {r : Bits f}
    (hr : Rounds f q zs r) : SignOk q zs r.sign := by
  unfold Rounds at hr
  cases hv : r.val <;> rw [hv] at hr
  · exact hr.elim
  · rw [Bits.val_inf_sign_eq hv]; exact hr.1
  · rw [Bits.val_sign_eq hv]; exact hr.1

theorem Rounds.weaken_zs {q : Rat} {zs : Option Bool} {r : Bits f}
    (hr : Rounds f q zs r) : Rounds f q none r := by
  cases hv : r.val <;> simp_all [Rounds, RoundsVal, SignOk]

theorem SqrtRounds.exact {x y : Rat} {r : Bits f}
    (hrep : Representable f y) (hy : 0 ≤ y) (hsq : y * y = x)
    (hnorm : y = 0 ∨ minNormal f ≤ y) (hr : SqrtRounds f x r) : r.toRat? = some y := by
  obtain ⟨rv, hrv, hbr | ⟨rfl, _⟩⟩ := hr
  · simp [toRat?, hrv, Brackets.exact hrep (Or.inr (hsq ▸ Rat.le_refl)) ⟨hy, hsq ▸ Rat.le_refl⟩ hbr]
  · rcases hnorm with rfl | hge
    · simp [toRat?, hrv]
    · have hmn : 0 < minNormal f := zpow_pos (emin f)
      have := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hge (Rat.le_of_lt hmn))
        (Rat.mul_le_mul_of_nonneg_right hge hy)
      grind

theorem add_exact {a b : Bits f} {x y q : Rat} {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (ha_ns : a.isSubnormal = false) (hb_ns : b.isSubnormal = false)
    (hq : x + y = q) (hrep : Representable f q)
    (hnorm : q = 0 ∨ minNormal f ≤ q.abs)
    (k : ∀ r : Bits f, r.toRat? = some q → Q r) :
    add a b Q := by
  intro d
  rw [Bits.flush_of_not_subnormal ha_ns, Bits.flush_of_not_subnormal hb_ns,
    Bits.toRat?_eq_some_iff.mp ha, Bits.toRat?_eq_some_iff.mp hb, Val.add_fin_fin, hq]
  exact fun _ hr => k _ (Rounds.exact hrep hnorm hr)

theorem add_mem_Icc {a b : Bits f} {x y lo hi : Rat} {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hlo : Representable f lo) (hhi : Representable f hi)
    (hlo0 : lo ≤ 0) (hhi0 : 0 ≤ hi)
    (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi)
    (hsum : lo ≤ x + y ∧ x + y ≤ hi)
    (k : ∀ r : Bits f, (∃ rv : Rat, r.toRat? = some rv ∧ lo ≤ rv ∧ rv ≤ hi) → Q r) :
    add a b Q := by
  intro d
  have hfl {c : Bits f} {z : Rat} (hc : c.toRat? = some z) :
      ∃ z', (c.flush d).toRat? = some z' ∧ (z' = 0 ∨ z' = z) := by
    unfold flush; split
    · exact ⟨0, Bits.toRat?_zero f c.sign, Or.inl rfl⟩
    · exact ⟨z, hc, Or.inr rfl⟩
  obtain ⟨_, hx', _⟩ := hfl ha; obtain ⟨_, hy', _⟩ := hfl hb
  rw [Bits.toRat?_eq_some_iff.mp hx', Bits.toRat?_eq_some_iff.mp hy', Val.add_fin_fin]
  exact fun _ hr => k _ (Rounds.mem_Icc hlo hhi hlo0 hhi0 (by grind) (by grind) hr)

theorem ofRat_exact {q : Rat} {Q : Bits f → Prop}
    (hrep : Representable f q) (hnorm : q = 0 ∨ minNormal f ≤ q.abs)
    (k : ∀ r : Bits f, r.toRat? = some q → Q r) :
    ofRat (f := f) q Q :=
  fun _ hr => k _ (Rounds.exact hrep hnorm hr)

theorem toInt_exact {signed : Bool} {w : Nat} {a : Bits f} {n : Int} {Q : BitVec w → Prop}
    (ha : a.toRat? = some (n : Rat)) (ha_ns : a.isSubnormal = false)
    (hin : InRange signed w n) (hQ : Q (BitVec.ofInt w n)) :
    toInt signed w a Q := by
  intro d; rw [Bits.flush_of_not_subnormal ha_ns, ha]; simp [hin, hQ]

theorem toIntTrunc_exact {signed : Bool} {w : Nat} {a : Bits f} {n : Int} {Q : BitVec w → Prop}
    (ha : a.toRat? = some (n : Rat)) (ha_ns : a.isSubnormal = false)
    (hin : InRange signed w n) (hQ : Q (BitVec.ofInt w n)) :
    toIntTrunc signed w a Q := by
  intro d; rw [Bits.flush_of_not_subnormal ha_ns, ha]; simp [hin, hQ]

end

theorem orderedReduce_inv_cps {α : Type} {op : α → α → WP α} {P R : α → Prop}
    (hstep : ∀ a x Q, P a → R x → (∀ r, P r → Q r) → op a x Q) :
    ∀ {init : α} {xs : List α} {Q : α → Prop},
      P init → (∀ x ∈ xs, R x) → (∀ r, P r → Q r) → orderedReduce op init xs Q
  | _, [], _, hP, _, hQ => hQ _ hP
  | _, x :: _, _, hP, hR, hQ =>
      hstep _ x _ hP (hR x List.mem_cons_self) fun _ h =>
        orderedReduce_inv_cps hstep h (fun y hy => hR y (List.mem_cons_of_mem x hy)) hQ

theorem Tree.wp_inv_cps {α : Type} {op : α → α → WP α} {P : α → Prop}
    (hstep : ∀ a b Q, P a → P b → (∀ r, P r → Q r) → op a b Q) :
    ∀ (t : Tree α) {Q : α → Prop},
      (∀ x ∈ t.leaves, P x) → (∀ r, P r → Q r) → t.wp op Q
  | .leaf x, _, hall, hQ => hQ x (hall x List.mem_cons_self)
  | .node l r, _, hall, hQ =>
      l.wp_inv_cps hstep (fun x hx => hall x (List.mem_append_left _ hx)) fun a ha =>
        r.wp_inv_cps hstep (fun x hx => hall x (List.mem_append_right _ hx)) fun b hb =>
          hstep a b _ ha hb hQ

theorem treeReduce_inv_cps {α : Type} {op : α → α → WP α} {P : α → Prop}
    (hstep : ∀ a b Q, P a → P b → (∀ r, P r → Q r) → op a b Q)
    {xs : List α} {Q : α → Prop}
    (hne : xs ≠ []) (hall : ∀ x ∈ xs, P x) (hQ : ∀ r, P r → Q r) :
    treeReduce op xs Q :=
  ⟨hne, fun t hp => t.wp_inv_cps hstep (fun x hx => hall x (hp.subset hx)) hQ⟩

section
variable {f : Format}

theorem neg_total (a : Bits f) : (neg a).Total := ⟨trivial, a.neg, fun _ h => h⟩
theorem abs_total (a : Bits f) : (abs a).Total := ⟨trivial, a.abs, fun _ h => h⟩
theorem negAFP_total (a : Bits f) : (negAFP a).Total := ⟨⟨trivial, fun _ => trivial⟩, a.neg, fun _ h => h.1⟩
theorem absAFP_total (a : Bits f) : (absAFP a).Total := ⟨⟨trivial, fun _ => trivial⟩, a.abs, fun _ h => h.1⟩
theorem toIntMod_total (w : Nat) (a : Bits f) : (toIntMod w a).Total := ⟨trivial, _, fun _ h => h⟩
theorem toIntOpt_total (lo hi : Int) (a : Bits f) : (toIntOpt lo hi a).Total :=
  ⟨fun _ => trivial, _, fun _ h => h false⟩
theorem compare_total (a b : Bits f) : (compare a b).Total :=
  ⟨fun _ => trivial, a.val.cmp b.val, fun _ h => h false⟩
theorem cmpPred_total (p : CmpPred) (a b : Bits f) : (cmpPred p a b).Total :=
  ⟨fun _ => trivial, p.holds (a.val.cmp b.val), fun _ h => h false⟩
theorem minMaxSSE_total (max : Bool) (a b : Bits f) : (minMaxSSE max a b).Total :=
  ⟨fun _ => trivial, _, fun _ h => h false⟩

theorem recipEst_total (err : Rat) (herr : 0 ≤ err) (a : Bits f)
    (hreal : ∀ v : Val, (realize f v).Total)
    (hround : ∀ q s, ∃ r, Rounds f q (some s) r) :
    (recipEst err a).Total := by
  refine ⟨⟨herr, fun d => ?_⟩, ?_⟩
  · cases (Val.fin false 1).div (a.flush d).val with
    | fin _ _ => exact fun _ _ _ _ _ => trivial
    | nan | inf _ => simp [realize, qnan]
  · generalize hv : (Val.fin false 1).div a.val = v
    cases v with
    | fin s q =>
      obtain ⟨r, hr⟩ := hround q s
      refine ⟨r, fun Q hQ => ?_⟩
      have h0 := hQ.2 false; simp only [Bits.flush_false, hv] at h0
      have hsq : 0 ≤ q * q := by
        rcases Rat.le_total (a := 0) (b := q) with h | h
        · exact Rat.mul_nonneg h h
        · have := Rat.mul_nonneg (a := -q) (b := -q) (by grind) (by grind); grind
      exact h0 q hsq (by simpa [Rat.sub_self] using Rat.mul_nonneg herr Rat.abs_nonneg) r hr
    | nan | inf _ =>
      obtain ⟨_, r, hr⟩ := hreal _
      exact ⟨r, fun Q hQ => by
        have h0 := hQ.2 false; simp only [Bits.flush_false, hv] at h0; exact hr Q h0⟩

theorem recipEst_neg_not_vacuous {err : Rat} (herr : err < 0) (a : Bits f) :
    ¬ recipEst err a (fun _ => False) :=
  fun h => by have := h.1; grind

theorem rsqrtEst_neg_not_vacuous {err : Rat} (herr : err < 0) (a : Bits f) :
    ¬ rsqrtEst err a (fun _ => False) :=
  fun h => by have := h.1; grind

theorem rsqrtEst_zero_total (a : Bits f)
    (hqnan : (qnan (f := f)).Total)
    (hsqrt : ∀ x : Rat, 0 < x → (realize f (.sqrt x)).Total) :
    (rsqrtEst 0 a).Total := by
  refine ⟨⟨Rat.le_refl, fun d => ?_⟩, ?_⟩
  · cases (a.flush d).val with
    | nan => exact fun _ _ => trivial
    | inf s => cases s <;> simp [qnan]
    | fin s q => split <;> (try split) <;> simp [qnan, realize]
  · obtain ⟨_, rn, hrn⟩ := hqnan
    generalize hv : a.val = v
    cases v with
    | nan => exact ⟨rn, fun Q hQ => hrn Q (by simpa [hv] using hQ.2 false)⟩
    | inf s => cases s with
      | false => exact ⟨zero f false, fun Q hQ => by simpa [hv] using hQ.2 false⟩
      | true => exact ⟨rn, fun Q hQ => hrn Q (by simpa [hv] using hQ.2 false)⟩
    | fin s q =>
      by_cases hq0 : q = 0
      · exact ⟨Bits.inf f s, fun Q hQ => by simpa [hv, hq0] using hQ.2 false⟩
      · cases s with
        | true => exact ⟨rn, fun Q hQ => hrn Q (by simpa [hv, hq0] using hQ.2 false)⟩
        | false =>
          have hqpos : 0 < q := by
            have := Bits.toRat?_sign_nonneg
              (Bits.toRat?_eq_some_iff.mpr (by rw [hv, Bits.val_sign_eq hv])) (Bits.val_sign_eq hv)
            grind
          obtain ⟨_, r, hr⟩ := hsqrt (1 / q) (by rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr hqpos)
          exact ⟨r, fun Q hQ => hr Q (by
            have h0 := hQ.2 false
            simp only [Bits.flush_false, hv, hq0, Bool.false_eq_true, ↓reduceIte] at h0
            exact h0.1)⟩

end

private theorem eq_true_pred {α : Type} {P : α → Prop} (h : ∀ x, P x) : P = (fun _ => True) :=
  funext fun x => propext ⟨fun _ => trivial, fun _ => h x⟩

theorem orderedReduce_total {α : Type} {op : α → α → WP α}
    (ht : ∀ a b, (op a b).Total) : ∀ (init : α) (xs : List α), (orderedReduce op init xs).Total
  | init, [] => ⟨trivial, init, fun _ h => h⟩
  | init, x :: xs => by
    have hdef : (orderedReduce op init (x :: xs)).Defined := by
      change op init x fun a => (orderedReduce op a xs).Defined
      rw [eq_true_pred fun a => (orderedReduce_total ht a xs).1]
      exact (ht init x).1
    obtain ⟨_, a, ha⟩ := ht init x
    obtain ⟨_, r, hr⟩ := orderedReduce_total ht a xs
    exact ⟨hdef, r, fun Q hQ => hr Q (ha _ hQ)⟩

private theorem tree_wp_defined {α : Type} {op : α → α → WP α}
    (hd : ∀ a b, (op a b).Defined) : ∀ t : Tree α, (t.wp op).Defined
  | .leaf _ => trivial
  | .node l r => by
    change l.wp op fun a => r.wp op fun b => (op a b).Defined
    have hr : ∀ a, r.wp op fun b => (op a b).Defined := fun a => by
      rw [eq_true_pred (hd a)]; exact tree_wp_defined hd r
    rw [eq_true_pred hr]; exact tree_wp_defined hd l

theorem treeReduce_total {α : Type} {op : α → α → WP α}
    (ht : ∀ a b, (op a b).Total) : ∀ {xs : List α}, xs ≠ [] → (treeReduce op xs).Total
  | [], h => absurd rfl h
  | x :: xs, _ => by
    refine ⟨⟨by simp, fun t _ => tree_wp_defined (fun a b => (ht a b).1) t⟩, ?_⟩
    cases xs with
    | nil => exact ⟨x, fun _ h => h.2 (.leaf x) (List.Perm.refl [x])⟩
    | cons y rest =>
      obtain ⟨_, r₁, hr₁⟩ := treeReduce_total ht (xs := y :: rest) (by simp)
      obtain ⟨_, r, hr⟩ := ht x r₁
      exact ⟨r, fun Q hQ => hr Q (hr₁ _ ⟨by simp, fun t hp =>
        hQ.2 (.node (.leaf x) t) (by simpa [Tree.leaves] using hp.cons x)⟩)⟩

end

end NondetMaybeFlushFloat
