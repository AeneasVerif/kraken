/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.Examples.Eft.TwoSum
public import Kraken.Float.Examples.Eft.TwoProd
public import Kraken.Float.WPTactic

@[expose] public section

/-!
# Eft.Compensated: Compensated Summation (`Sum2`), Double-Double (`DD`), & `Dot2`

Machine-checked precision-extension algorithms built directly on `TwoSum` and `TwoProdFMA`,
proved simultaneously on **all-6-modes `NondetFloat`** (faithful rounding, NO RNE needed!) and
sharpened on **`NearestRounds`** (RNE & RNA).
-/

namespace Eft

open Float.Model UnpackedFloat
open NondetFloatCore hiding Format

/-! ## Program Definitions -/

/-- One step of Ogita–Rump–Oishi `Sum2` compensated summation (`NondetFloat`, all 6 modes). -/
def sum2StepNondet {f : Format} (acc : Bits f × Bits f) (x : Bits f) : WP (Bits f × Bits f) :=
  wpBind (twoSumNondet acc.1 x) fun (s', e) =>
  wpBind (NondetFloat.add acc.2 e) fun c' =>
  wpPure (s', c')

/-- Multi-step `Sum2` compensated summation over a list (`NondetFloat`, all 6 modes). -/
def sum2ListNondet {f : Format} : (Bits f × Bits f) → List (Bits f) → WP (Bits f × Bits f)
  | acc, [] => wpPure acc
  | acc, x :: xs => wpBind (sum2StepNondet acc x) fun acc' => sum2ListNondet acc' xs

/-- One step of `Sum2` compensated summation (`NearestRounds`, RNE & RNA). -/
def sum2StepNearest {f : Format} (acc : Bits f × Bits f) (x : Bits f) : WP (Bits f × Bits f) :=
  wpBind (twoSumNearest acc.1 x) fun (s', e) =>
  wpBind (Nearest.add acc.2 e) fun c' =>
  wpPure (s', c')

/-- Multi-step `Sum2` compensated summation over a list (`NearestRounds`, RNE & RNA). -/
def sum2ListNearest {f : Format} : (Bits f × Bits f) → List (Bits f) → WP (Bits f × Bits f)
  | acc, [] => wpPure acc
  | acc, x :: xs => wpBind (sum2StepNearest acc x) fun acc' => sum2ListNearest acc' xs

/-- Double-double number `(hi, lo)` representing `hi + lo`. -/
structure DD (f : Format) where
  hi : Bits f
  lo : Bits f

/-- Double-double addition (`NondetFloat`, all 6 modes). -/
def ddAddNondet {f : Format} (a b : DD f) : WP (DD f) :=
  wpBind (twoSumNondet a.hi b.hi) fun (s, e) =>
  wpBind (NondetFloat.add a.lo b.lo) fun t =>
  wpBind (NondetFloat.add e t) fun c =>
  wpBind (twoSumNondet s c) fun (rh, rl) =>
  wpPure ⟨rh, rl⟩

/-- Double-double addition (`NearestRounds`, RNE & RNA). -/
def ddAddNearest {f : Format} (a b : DD f) : WP (DD f) :=
  wpBind (twoSumNearest a.hi b.hi) fun (s, e) =>
  wpBind (Nearest.add a.lo b.lo) fun t =>
  wpBind (Nearest.add e t) fun c =>
  wpBind (twoSumNearest s c) fun (rh, rl) =>
  wpPure ⟨rh, rl⟩

/-- Double-double multiplication using `TwoProdFMA` (`NondetFloat`, all 6 modes). -/
def ddMulNondet {f : Format} (a b : DD f) : WP (DD f) :=
  wpBind (twoProdFMANondet a.hi b.hi) fun (p, e) =>
  wpBind (NondetFloat.fma a.hi b.lo e) fun t1 =>
  wpBind (NondetFloat.fma a.lo b.hi t1) fun t2 =>
  wpBind (twoSumNondet p t2) fun (rh, rl) =>
  wpPure ⟨rh, rl⟩

/-- Double-double multiplication using `TwoProdFMA` (`NearestRounds`, RNE & RNA). -/
def ddMulNearest {f : Format} (a b : DD f) : WP (DD f) :=
  wpBind (twoProdFMANearest a.hi b.hi) fun (p, e) =>
  wpBind (Nearest.fma a.hi b.lo e) fun t1 =>
  wpBind (Nearest.fma a.lo b.hi t1) fun t2 =>
  wpBind (twoSumNearest p t2) fun (rh, rl) =>
  wpPure ⟨rh, rl⟩

/-- One step of Ogita–Rump–Oishi `Dot2` FMA compensated dot product (`NondetFloat`, all 6 modes). -/
def dot2StepNondet {f : Format} (acc : Bits f × Bits f) (ab : Bits f × Bits f) : WP (Bits f × Bits f) :=
  wpBind (twoProdFMANondet ab.1 ab.2) fun (p, q) =>
  wpBind (twoSumNondet acc.1 p) fun (s', r) =>
  wpBind (NondetFloat.add q r) fun t =>
  wpBind (NondetFloat.add acc.2 t) fun c' =>
  wpPure (s', c')

/-- Multi-step `Dot2` FMA compensated dot product (`NondetFloat`, all 6 modes). -/
def dot2ListNondet {f : Format} : (Bits f × Bits f) → List (Bits f × Bits f) → WP (Bits f × Bits f)
  | acc, [] => wpPure acc
  | acc, ab :: rest => wpBind (dot2StepNondet acc ab) fun acc' => dot2ListNondet acc' rest

/-- One step of `Dot2` FMA compensated dot product (`NearestRounds`, RNE & RNA). -/
def dot2StepNearest {f : Format} (acc : Bits f × Bits f) (ab : Bits f × Bits f) : WP (Bits f × Bits f) :=
  wpBind (twoProdFMANearest ab.1 ab.2) fun (p, q) =>
  wpBind (twoSumNearest acc.1 p) fun (s', r) =>
  wpBind (Nearest.add q r) fun t =>
  wpBind (Nearest.add acc.2 t) fun c' =>
  wpPure (s', c')

/-- Multi-step `Dot2` FMA compensated dot product (`NearestRounds`, RNE & RNA). -/
def dot2ListNearest {f : Format} : (Bits f × Bits f) → List (Bits f × Bits f) → WP (Bits f × Bits f)
  | acc, [] => wpPure acc
  | acc, ab :: rest => wpBind (dot2StepNearest acc ab) fun acc' => dot2ListNearest acc' rest

/-! ## Private Monotonicity, Rounding, & Inductive-Step Helpers -/

section Helpers
variable {f : Format}

private theorem twoSumNondet_mono {a b : Bits f} {P Q : Bits f × Bits f → Prop}
    (himp : ∀ r, P r → Q r) : twoSumNondet a b P → twoSumNondet a b Q := by
  dsimp only [twoSumNondet, wpBind, wpPure]; wp_mono

private theorem twoSumNearest_mono {a b : Bits f} {P Q : Bits f × Bits f → Prop}
    (himp : ∀ r, P r → Q r) : twoSumNearest a b P → twoSumNearest a b Q := by
  dsimp only [twoSumNearest, wpBind, wpPure]; wp_mono

private theorem twoProdFMANondet_mono {a b : Bits f} {P Q : Bits f × Bits f → Prop}
    (himp : ∀ r, P r → Q r) : twoProdFMANondet a b P → twoProdFMANondet a b Q := by
  dsimp only [twoProdFMANondet, wpBind, wpPure]; wp_mono

private theorem twoProdFMANearest_mono {a b : Bits f} {P Q : Bits f × Bits f → Prop}
    (himp : ∀ r, P r → Q r) : twoProdFMANearest a b P → twoProdFMANearest a b Q := by
  dsimp only [twoProdFMANearest, wpBind, wpPure]; wp_mono

private theorem sum2StepNondet_mono {acc : Bits f × Bits f} {x : Bits f}
    {P Q : Bits f × Bits f → Prop} (himp : ∀ r, P r → Q r) :
    sum2StepNondet acc x P → sum2StepNondet acc x Q := by
  dsimp only [sum2StepNondet, wpBind, wpPure]; exact twoSumNondet_mono fun (_, _) => by wp_mono

private theorem sum2StepNearest_mono {acc : Bits f × Bits f} {x : Bits f}
    {P Q : Bits f × Bits f → Prop} (himp : ∀ r, P r → Q r) :
    sum2StepNearest acc x P → sum2StepNearest acc x Q := by
  dsimp only [sum2StepNearest, wpBind, wpPure]; exact twoSumNearest_mono fun (_, _) => by wp_mono

private theorem dot2StepNondet_mono {acc ab : Bits f × Bits f}
    {P Q : Bits f × Bits f → Prop} (himp : ∀ r, P r → Q r) :
    dot2StepNondet acc ab P → dot2StepNondet acc ab Q := by
  dsimp only [dot2StepNondet, wpBind, wpPure]
  exact twoProdFMANondet_mono fun (_, _) => twoSumNondet_mono fun (_, _) => by wp_mono

private theorem dot2StepNearest_mono {acc ab : Bits f × Bits f}
    {P Q : Bits f × Bits f → Prop} (himp : ∀ r, P r → Q r) :
    dot2StepNearest acc ab P → dot2StepNearest acc ab Q := by
  dsimp only [dot2StepNearest, wpBind, wpPure]
  exact twoProdFMANearest_mono fun (_, _) => twoSumNearest_mono fun (_, _) => by wp_mono

private theorem nondet_add_err {a b : Bits f} {x y : Rat} {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y) (hmax : (x + y).abs ≤ maxFinite f)
    (k : ∀ r : Bits f, ∀ rv : Rat, r.toRat? = some rv → (rv - (x + y)).abs ≤ eps f * (x + y).abs → Q r) :
    NondetFloat.add a b Q := by
  have := NondetFloat.Bits.toRat?_eq_some_iff.mp ha
  have := NondetFloat.Bits.toRat?_eq_some_iff.mp hb
  wp_step
  obtain ⟨kx, hkx⟩ := representable_mul_eta ⟨a, ha⟩; obtain ⟨ky, hky⟩ := representable_mul_eta ⟨b, hb⟩
  have hq : x + y = ((kx + ky : Int) : Rat) * eta f := by rw [hkx, hky, Rat.intCast_add, Rat.add_mul]
  obtain ⟨rv, hrv, herr⟩ := rounds_err_le_eps_of_quantum (hq ▸ hmax) (hq ▸ hr)
  exact k r rv hrv (hq ▸ herr)

private theorem nearest_add_err {a b : Bits f} {x y : Rat} {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y) (hmax : (x + y).abs ≤ maxFinite f)
    (k : ∀ r : Bits f, ∀ rv : Rat, r.toRat? = some rv → (rv - (x + y)).abs ≤ u f * (x + y).abs → Q r) :
    Nearest.add a b Q := by
  wp_step using Nearest.add_intro ha hb; intro r hr
  obtain ⟨kx, hkx⟩ := representable_mul_eta ⟨a, ha⟩; obtain ⟨ky, hky⟩ := representable_mul_eta ⟨b, hb⟩
  have hq : x + y = ((kx + ky : Int) : Rat) * eta f := by rw [hkx, hky, Rat.intCast_add, Rat.add_mul]
  obtain ⟨rv, hrv, herr⟩ := Nearest.rounds_err_le_u_of_quantum (hq ▸ hmax) (hq ▸ hr)
  exact k r rv hrv (hq ▸ herr)

private theorem nondet_fma_err {a b c : Bits f} {x y z : Rat} {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y) (hc : c.toRat? = some z)
    (hmax : (x * y + z).abs ≤ maxFinite f)
    (k : ∀ r : Bits f, ∀ rv : Rat, r.toRat? = some rv → (rv - (x * y + z)).abs ≤ eps f * (x * y + z).abs + eta f → Q r) :
    NondetFloat.fma a b c Q := by
  have := NondetFloat.Bits.toRat?_eq_some_iff.mp ha
  have := NondetFloat.Bits.toRat?_eq_some_iff.mp hb
  have := NondetFloat.Bits.toRat?_eq_some_iff.mp hc
  wp_step
  obtain ⟨rv, hrv, herr⟩ := rounds_err_le_eps_add_eta hmax hr
  exact k r rv hrv herr

private theorem nearest_fma_err {a b c : Bits f} {x y z : Rat} {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y) (hc : c.toRat? = some z)
    (hmax : (x * y + z).abs ≤ maxFinite f)
    (k : ∀ r : Bits f, ∀ rv : Rat, r.toRat? = some rv → (rv - (x * y + z)).abs ≤ u f * (x * y + z).abs + eta f / 2 → Q r) :
    Nearest.fma a b c Q := by
  wp_step using Nearest.fma_intro ha hb hc; intro r hr
  obtain ⟨rv, hrv, herr⟩ := Nearest.rounds_err_le_u_add_eta hmax hr
  exact k r rv hrv herr

private theorem maxFinite_div2_le_sub_maxUlp (f : Format) :
    maxFinite f / 2 ≤ maxFinite f - maxUlp f := by
  have h1 : 2 * maxUlp f ≤ maxFinite f := by
    rw [maxFinite, maxUlp]
    have := Nat.one_lt_two_pow (n := f.mantissaBitsWithoutImplicit) (by have := f.hm; omega)
    have : 2 ^ f.mantissaBits = 2 * 2 ^ f.mantissaBitsWithoutImplicit := by rw [Format.mantissaBits, Nat.pow_add, Nat.pow_one]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega : 2 ≤ 2 ^ f.mantissaBits - 1)) (zpow_nonneg _)
  grind

private theorem comp_add_step_bounds {r cv ev cv' M : Rat}
    (hr : 0 < r) (hev : ev.abs ≤ M) (herr : (cv' - (cv + ev)).abs ≤ r * (cv + ev).abs) :
    cv'.abs ≤ (1 + r) * (cv.abs + M) ∧ (cv' - (cv + ev)).abs ≤ r * cv.abs + r * M := by
  have hce : (cv + ev).abs ≤ cv.abs + M := by grind [Rat.abs]
  have h1 : cv'.abs ≤ (1 + r) * (cv + ev).abs := by grind [Rat.abs]
  have h2 := Rat.mul_le_mul_of_nonneg_left hce (show 0 ≤ 1 + r by grind)
  have h3 := Rat.mul_le_mul_of_nonneg_left hce (Rat.le_of_lt hr)
  exact ⟨Rat.le_trans h1 h2, by grind⟩

private theorem rat_abs_nonneg (x : Rat) : 0 ≤ x.abs := by grind [Rat.abs]

private theorem rat_abs_add (x y : Rat) : (x + y).abs ≤ x.abs + y.abs := by grind [Rat.abs]

/-- Unified algebraic induction step shared by ALL FOUR compensated list theorems
(`sum2List_nondet`, `sum2List_nearest`, `dot2List_nondet`, `dot2List_nearest`). -/
private theorem comp_list_step_inv {r B S_k xv sv cv sv' cv' Cc Ce Cn cs es : Rat} {k : Nat}
    (hr : 0 < r) (hB : 0 ≤ B)
    (hn : Cn * ((k + 1 : Nat) : Rat) * r ≤ 1)
    (hsv : sv.abs ≤ 2 * B)
    (hcv : cv.abs ≤ Cc * (k : Rat) * r * B)
    (herr : ((sv + cv) - S_k).abs ≤ Ce * ((k : Rat) * (k : Rat)) * (r * r) * B)
    (hcv' : cv'.abs ≤ (1 + r) * (cv.abs + cs * r * (sv.abs + xv.abs)))
    (hstep : ((sv' + cv') - ((sv + cv) + xv)).abs ≤ r * cv.abs + es * (r * r) * (sv.abs + xv.abs))
    (hxv : xv.abs ≤ B) (hSx : (S_k + xv).abs ≤ B)
    (h1 : 3 * cs + 1 ≤ Cc := by grind) (h2 : Cc ≤ Cn := by grind)
    (h4 : Cc ≤ 2 * Ce := by grind) (h5 : 3 * es ≤ Ce := by grind)
    (h6 : 2 * Cc ≤ Cn := by grind) (h7 : 2 * Ce ≤ Cn * Cn := by grind)
    (hcs : 0 ≤ cs := by grind) (hes : 0 ≤ es := by grind) (hCn : 0 < Cn := by grind) :
    sv'.abs ≤ 2 * B ∧
    cv'.abs ≤ Cc * ((k + 1 : Nat) : Rat) * r * B ∧
    ((sv' + cv') - (S_k + xv)).abs ≤ Ce * (((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat)) * (r * r) * B := by
  have hk_nn : (0 : Rat) ≤ (k : Rat) := Rat.natCast_nonneg
  have hr2 : 0 ≤ r * r := Rat.mul_nonneg (Rat.le_of_lt hr) (Rat.le_of_lt hr)
  have hk1_cast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
  have hcv'_inv : cv'.abs ≤ Cc * ((k + 1 : Nat) : Rat) * r * B := by
    have hcs_m := Rat.mul_le_mul_of_nonneg_left (show sv.abs + xv.abs ≤ 3 * B by grind) (Rat.mul_nonneg hcs (Rat.le_of_lt hr))
    have hbase : cv.abs + cs * r * (sv.abs + xv.abs) ≤ (Cc * (k : Rat) + 3 * cs) * r * B := by grind
    have h1' := Rat.le_trans hcv' (Rat.mul_le_mul_of_nonneg_left hbase (show 0 ≤ 1 + r by grind))
    have hcoef_r : (Cc * (k : Rat) + 3 * cs) * r ≤ 1 := by
      have := Rat.mul_le_mul_of_nonneg_right h2 hk_nn
      have := Rat.mul_le_mul_of_nonneg_right (show Cc * (k : Rat) + 3 * cs ≤ Cn * ((k + 1 : Nat) : Rat) by rw [hk1_cast]; grind) (Rat.le_of_lt hr)
      grind
    have hcoef : (1 + r) * (Cc * (k : Rat) + 3 * cs) ≤ Cc * ((k + 1 : Nat) : Rat) := by rw [hk1_cast]; grind
    have := Rat.mul_le_mul_of_nonneg_right hcoef (Rat.mul_nonneg (Rat.le_of_lt hr) hB)
    grind
  have herr_inv : ((sv' + cv') - (S_k + xv)).abs ≤ Ce * (((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat)) * (r * r) * B := by
    have := Rat.mul_le_mul_of_nonneg_left hcv (Rat.le_of_lt hr)
    have := Rat.mul_le_mul_of_nonneg_left (show sv.abs + xv.abs ≤ 3 * B by grind) (Rat.mul_nonneg hes hr2)
    have := Rat.mul_le_mul_of_nonneg_right h4 hk_nn
    have hcoef : Ce * ((k : Rat) * (k : Rat)) + Cc * (k : Rat) + 3 * es ≤ Ce * (((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat)) := by
      rw [hk1_cast]; grind
    have := Rat.mul_le_mul_of_nonneg_right hcoef (Rat.mul_nonneg hr2 hB)
    grind [Rat.abs]
  have hsv'_inv : sv'.abs ≤ 2 * B := by
    have hk1r_nn : 0 ≤ ((k + 1 : Nat) : Rat) * r := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt hr)
    have hc_half : cv'.abs ≤ B / 2 := by
      have := Rat.mul_le_mul_of_nonneg_right h6 hk1r_nn
      have := Rat.mul_le_mul_of_nonneg_right (show Cc * ((k + 1 : Nat) : Rat) * r ≤ 1 / 2 by grind) hB
      grind
    have he_half : ((sv' + cv') - (S_k + xv)).abs ≤ B / 2 := by
      have hsq : (Cn * ((k + 1 : Nat) : Rat) * r) * (Cn * ((k + 1 : Nat) : Rat) * r) ≤ 1 := by
        have := Rat.mul_le_mul_of_nonneg_left hn (Rat.mul_nonneg (Rat.le_of_lt hCn) hk1r_nn); grind
      have hmul7 := Rat.mul_le_mul_of_nonneg_right h7 (Rat.mul_nonneg hk1r_nn hk1r_nn)
      have := Rat.mul_le_mul_of_nonneg_right (show Ce * (((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat)) * (r * r) ≤ 1 / 2 by grind) hB
      grind
    grind [Rat.abs]
  exact ⟨hsv'_inv, hcv'_inv, herr_inv⟩

private theorem comp_hc_safe (f : Format) (cs xv : Rat) {r B sv cv Cc Cn : Rat} {k : Nat}
    (hr : 0 < r) (hB : 0 ≤ B)
    (hn : Cn * ((k + 1 : Nat) : Rat) * r ≤ 1)
    (hsv : sv.abs ≤ 2 * B) (hcv : cv.abs ≤ Cc * (k : Rat) * r * B)
    (hxv : xv.abs ≤ B) (hB_max : B ≤ maxFinite f)
    (h2 : Cc ≤ Cn := by grind) (h3 : 3 * cs ≤ Cn := by grind) (hcs : 0 ≤ cs := by grind) :
    cv.abs + cs * r * (sv.abs + xv.abs) ≤ maxFinite f := by
  have hk_nn : (0 : Rat) ≤ (k : Rat) := Rat.natCast_nonneg
  have := Rat.mul_le_mul_of_nonneg_left (show sv.abs + xv.abs ≤ 3 * B by grind) (Rat.mul_nonneg hcs (Rat.le_of_lt hr))
  have := Rat.mul_le_mul_of_nonneg_right h2 hk_nn
  have hsum : (Cc * (k : Rat) + 3 * cs) * r ≤ 1 := by
    have := Rat.mul_le_mul_of_nonneg_right (show Cc * (k : Rat) + 3 * cs ≤ Cn * ((k + 1 : Nat) : Rat) by
      rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]; grind) (Rat.le_of_lt hr)
    grind
  have := Rat.mul_le_mul_of_nonneg_right hsum hB
  grind

private theorem dd_prod_terms {r ah al bh bl : Rat}
    (hr : 0 < r) (ha : al.abs ≤ r * ah.abs) (hb : bl.abs ≤ r * bh.abs) :
    (al * bh).abs ≤ r * (ah * bh).abs ∧
    (ah * bl).abs ≤ r * (ah * bh).abs ∧
    (al * bl).abs ≤ (r * r) * (ah * bh).abs := by
  have h1 := Rat.mul_le_mul_of_nonneg_right ha (show 0 ≤ bh.abs by grind [Rat.abs])
  have h2 := Rat.mul_le_mul_of_nonneg_left hb (show 0 ≤ ah.abs by grind [Rat.abs])
  have h3 := Rat.mul_le_mul_of_nonneg_right ha (show 0 ≤ bl.abs by grind [Rat.abs])
  have h4 := Rat.mul_le_mul_of_nonneg_left hb (Rat.mul_nonneg (Rat.le_of_lt hr) (show 0 ≤ ah.abs by grind [Rat.abs]))
  rw [rat_abs_mul, rat_abs_mul, rat_abs_mul, rat_abs_mul]; exact ⟨by grind, by grind, by grind⟩

end Helpers

/-! ## 1. Compensated Summation (`Sum2`: Step & Multi-Step List Theorems) -/

section Sum2
variable {f : Format}

/-- **`Sum2` step invariant (`NondetFloat`, all 6 rounding modes):**
Each compensated summation step adds only `O(eps^2)` error (zero underflow floor!). -/
theorem sum2Step_nondet {s c x : Bits f} {sv cv xv : Rat}
    (hs : s.toRat? = some sv) (hc : c.toRat? = some cv) (hx : x.toRat? = some xv)
    (hs_safe : sv.abs ≤ maxFinite f - maxUlp f)
    (hx_safe : xv.abs ≤ maxFinite f - maxUlp f)
    (hsum_safe : (sv + xv).abs ≤ maxFinite f)
    (hc_safe : cv.abs + 3 * eps f * (sv.abs + xv.abs) ≤ maxFinite f) :
    sum2StepNondet (s, c) x fun (s', c') =>
      ∃ sv' cv' : Rat, s'.toRat? = some sv' ∧ c'.toRat? = some cv' ∧
        cv'.abs ≤ (1 + eps f) * (cv.abs + 3 * eps f * (sv.abs + xv.abs)) ∧
        ((sv' + cv') - ((sv + cv) + xv)).abs ≤
          eps f * cv.abs + 6 * (eps f * eps f) * (sv.abs + xv.abs) := by
  dsimp only [sum2StepNondet, wpBind, wpPure]
  refine twoSumNondet_mono (fun (_, e) ⟨sv', ev, hs', he, _, hev_le, hts_err⟩ => ?_)
    (twoSum_approx_nondet hs hx hs_safe hx_safe hsum_safe)
  refine nondet_add_err hc he (by grind [Rat.abs]) fun _ cv' hc' herr_c => ?_
  have ⟨hcv', hce⟩ := comp_add_step_bounds (eps_pos f) hev_le herr_c
  exact ⟨sv', cv', hs', hc', hcv', by grind [Rat.abs]⟩

/-- **`Sum2` step invariant (`NearestRounds`, RNE & RNA):**
With exact `TwoSum`, each step loses only `u * |c| + u^2 * |s + x|`! -/
theorem sum2Step_nearest {s c x : Bits f} {sv cv xv : Rat}
    (hs : s.toRat? = some sv) (hc : c.toRat? = some cv) (hx : x.toRat? = some xv)
    (hs_safe : sv.abs ≤ maxFinite f - maxUlp f)
    (hx_safe : xv.abs ≤ maxFinite f - maxUlp f)
    (hsum_safe : (sv + xv).abs ≤ maxFinite f)
    (hc_safe : cv.abs + u f * (sv + xv).abs ≤ maxFinite f) :
    sum2StepNearest (s, c) x fun (s', c') =>
      ∃ sv' cv' : Rat, s'.toRat? = some sv' ∧ c'.toRat? = some cv' ∧
        cv'.abs ≤ (1 + u f) * (cv.abs + u f * (sv + xv).abs) ∧
        ((sv' + cv') - ((sv + cv) + xv)).abs ≤
          u f * cv.abs + (u f * u f) * (sv + xv).abs := by
  dsimp only [sum2StepNearest, wpBind, wpPure]
  refine twoSumNearest_mono (fun (_, e) ⟨sv', ev, hs', he, hexact, herr_s⟩ => ?_)
    (twoSum_exact_nearest hs hx hs_safe hx_safe hsum_safe)
  have hev_le : ev.abs ≤ u f * (sv + xv).abs := by simpa [show ev = -(sv' - (sv + xv)) by grind, Rat.abs_neg] using herr_s
  refine nearest_add_err hc he (by grind [Rat.abs]) fun _ cv' hc' herr_c => ?_
  have ⟨hcv', hce⟩ := comp_add_step_bounds (u_pos f) hev_le herr_c
  exact ⟨sv', cv', hs', hc', hcv', by grind [Rat.abs]⟩

/-- Exact rational sum of a list of finite floats. -/
def listRatSum : List (Bits f) → Rat
  | [] => 0
  | x :: xs => (x.toRat?.getD 0) + listRatSum xs

/-- Exact sum of absolute values of a list of finite floats. -/
def listAbsSum : List (Bits f) → Rat
  | [] => 0
  | x :: xs => (x.toRat?.getD 0).abs + listAbsSum xs

/-- All elements of a list are finite IEEE 754 floats. -/
def AllFinite : List (Bits f) → Prop
  | [] => True
  | x :: xs => (∃ xv : Rat, x.toRat? = some xv) ∧ AllFinite xs

private theorem listAbsSum_nonneg (xs : List (Bits f)) : 0 ≤ listAbsSum xs := by
  induction xs with
  | nil => simp [listAbsSum]
  | cons _ _ ih => simp only [listAbsSum]; grind [Rat.abs]

/-- **Multi-step `Sum2` compensated summation error bound (`NondetFloat`, ALL 6 rounding modes!):**
Starting from `(0, 0)`, summing any `n` finite floats with `Σ |x_i| ≤ B ≤ maxFinite / 8` and
`20 * n * eps f ≤ 1`, **across all 6 rounding modes** (even without RNE!):
$$|(s_n + c_n) - \sum_{i=1}^n x_i| \le 20 n^2 \varepsilon^2 B$$
with ZERO underflow floor! -/
theorem sum2List_nondet (xs : List (Bits f)) {B : Rat}
    (hfin : AllFinite xs) (hB_nn : 0 ≤ B) (hB_sum : listAbsSum xs ≤ B)
    (hB_safe : 8 * B ≤ maxFinite f) (hn : 20 * (xs.length : Rat) * eps f ≤ 1) :
    sum2ListNondet (Bits.zero f false, Bits.zero f false) xs fun (s, c) =>
      ∃ sv cv : Rat, s.toRat? = some sv ∧ c.toRat? = some cv ∧
        ((sv + cv) - listRatSum xs).abs ≤
          20 * ((xs.length : Rat) * (xs.length : Rat)) * (eps f * eps f) * B := by
  suffices ∀ (ys : List (Bits f)) (k : Nat) (s c : Bits f) (sv cv S_k : Rat),
      AllFinite ys → s.toRat? = some sv → c.toRat? = some cv →
      S_k.abs + listAbsSum ys ≤ B → 20 * ((k + ys.length : Nat) : Rat) * eps f ≤ 1 →
      sv.abs ≤ 2 * B → cv.abs ≤ 10 * (k : Rat) * eps f * B →
      ((sv + cv) - S_k).abs ≤ 20 * ((k : Rat) * (k : Rat)) * (eps f * eps f) * B →
      sum2ListNondet (s, c) ys fun (s', c') =>
        ∃ sv' cv' : Rat, s'.toRat? = some sv' ∧ c'.toRat? = some cv' ∧
          ((sv' + cv') - (S_k + listRatSum ys)).abs ≤
            20 * (((k + ys.length : Nat) : Rat) * ((k + ys.length : Nat) : Rat)) * (eps f * eps f) * B by
    simpa [Rat.zero_add] using this xs 0 _ _ 0 0 0 hfin (NondetFloat.Bits.toRat?_zero f false)
      (NondetFloat.Bits.toRat?_zero f false) (by grind [Rat.abs]) (by simpa using hn)
      (by grind [Rat.abs]) (by grind [Rat.abs]) (by grind [Rat.abs])
  intro ys; induction ys with
  | nil => intro _ _ _ sv cv _ _ hs hc _ _ _ _ herr; exact ⟨sv, cv, hs, hc, by simpa [listRatSum, Rat.add_zero] using herr⟩
  | cons x rest ih =>
    intro k s c sv cv S_k ⟨⟨xv, hx⟩, hfin_rest⟩ hs hc hB_cur hn_cur hsv_le hcv_le herr_k
    have hx_get : x.toRat?.getD 0 = xv := by simp [hx]
    have hrest_nn := listAbsSum_nonneg rest
    simp only [listAbsSum, hx_get] at hB_cur
    have hmax_half := maxFinite_div2_le_sub_maxUlp f
    have h20k1 : 20 * ((k + 1 : Nat) : Rat) * eps f ≤ 1 := by
      have := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left
        (Rat.natCast_le_natCast.mpr (show k + 1 ≤ k + (x :: rest).length by simp)) (by decide : (0 : Rat) ≤ 20)) (Rat.le_of_lt (eps_pos f)); grind
    have hxv_le : xv.abs ≤ B := by have := rat_abs_nonneg S_k; grind
    have hSx_le : (S_k + xv).abs ≤ B := by have := rat_abs_add S_k xv; grind
    have hc_safe := comp_hc_safe f 3 xv (eps_pos f) hB_nn h20k1 hsv_le hcv_le hxv_le (by grind)
    dsimp only [sum2ListNondet, wpBind]
    refine sum2StepNondet_mono (fun (s', c') ⟨sv', cv', hs', hc', hcv'_le, hstep_err⟩ => ?_)
      (sum2Step_nondet hs hc hx (by grind) (by grind) (by have := rat_abs_add sv xv; grind) hc_safe)
    have ⟨hsv'_inv, hcv'_inv, herr_inv⟩ := comp_list_step_inv (eps_pos f) hB_nn
      h20k1 hsv_le hcv_le herr_k hcv'_le hstep_err hxv_le hSx_le
    have hk1_eq : k + (x :: rest).length = (k + 1) + rest.length := by simp; omega
    have hrec := ih (k + 1) s' c' sv' cv' (S_k + xv) hfin_rest hs' hc' (by have := rat_abs_add S_k xv; grind) (by rwa [← hk1_eq]) hsv'_inv hcv'_inv herr_inv
    rw [hk1_eq, show S_k + listRatSum (x :: rest) = (S_k + xv) + listRatSum rest by simp [listRatSum, hx_get]; grind]; exact hrec

/-- **Multi-step `Sum2` compensated summation error bound (`NearestRounds`, RNE & RNA):**
Under round-to-nearest, summing `n` finite floats with `Σ |x_i| ≤ B ≤ maxFinite / 8` and
`8 * n * u f ≤ 1` achieves the sharper `4 n^2 u^2 B` bound (zero underflow floor!). -/
theorem sum2List_nearest (xs : List (Bits f)) {B : Rat}
    (hfin : AllFinite xs) (hB_nn : 0 ≤ B) (hB_sum : listAbsSum xs ≤ B)
    (hB_safe : 8 * B ≤ maxFinite f) (hn : 8 * (xs.length : Rat) * u f ≤ 1) :
    sum2ListNearest (Bits.zero f false, Bits.zero f false) xs fun (s, c) =>
      ∃ sv cv : Rat, s.toRat? = some sv ∧ c.toRat? = some cv ∧
        ((sv + cv) - listRatSum xs).abs ≤
          4 * ((xs.length : Rat) * (xs.length : Rat)) * (u f * u f) * B := by
  suffices ∀ (ys : List (Bits f)) (k : Nat) (s c : Bits f) (sv cv S_k : Rat),
      AllFinite ys → s.toRat? = some sv → c.toRat? = some cv →
      S_k.abs + listAbsSum ys ≤ B → 8 * ((k + ys.length : Nat) : Rat) * u f ≤ 1 →
      sv.abs ≤ 2 * B → cv.abs ≤ 4 * (k : Rat) * u f * B →
      ((sv + cv) - S_k).abs ≤ 4 * ((k : Rat) * (k : Rat)) * (u f * u f) * B →
      sum2ListNearest (s, c) ys fun (s', c') =>
        ∃ sv' cv' : Rat, s'.toRat? = some sv' ∧ c'.toRat? = some cv' ∧
          ((sv' + cv') - (S_k + listRatSum ys)).abs ≤
            4 * (((k + ys.length : Nat) : Rat) * ((k + ys.length : Nat) : Rat)) * (u f * u f) * B by
    simpa [Rat.zero_add] using this xs 0 _ _ 0 0 0 hfin (NondetFloat.Bits.toRat?_zero f false)
      (NondetFloat.Bits.toRat?_zero f false) (by grind [Rat.abs]) (by simpa using hn)
      (by grind [Rat.abs]) (by grind [Rat.abs]) (by grind [Rat.abs])
  intro ys; induction ys with
  | nil => intro _ _ _ sv cv _ _ hs hc _ _ _ _ herr; exact ⟨sv, cv, hs, hc, by simpa [listRatSum, Rat.add_zero] using herr⟩
  | cons x rest ih =>
    intro k s c sv cv S_k ⟨⟨xv, hx⟩, hfin_rest⟩ hs hc hB_cur hn_cur hsv_le hcv_le herr_k
    have hx_get : x.toRat?.getD 0 = xv := by simp [hx]
    have hrest_nn := listAbsSum_nonneg rest
    simp only [listAbsSum, hx_get] at hB_cur
    have hmax_half := maxFinite_div2_le_sub_maxUlp f
    have h8k1 : 8 * ((k + 1 : Nat) : Rat) * u f ≤ 1 := by
      have := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left
        (Rat.natCast_le_natCast.mpr (show k + 1 ≤ k + (x :: rest).length by simp)) (by decide : (0 : Rat) ≤ 8)) (Rat.le_of_lt (u_pos f)); grind
    have hxv_le : xv.abs ≤ B := by have := rat_abs_nonneg S_k; grind
    have hSx_le : (S_k + xv).abs ≤ B := by have := rat_abs_add S_k xv; grind
    have hc_safe_raw := comp_hc_safe f 1 xv (u_pos f) hB_nn h8k1 hsv_le hcv_le hxv_le (by grind)
    have htri_u := Rat.mul_le_mul_of_nonneg_left (rat_abs_add sv xv) (Rat.le_of_lt (u_pos f))
    dsimp only [sum2ListNearest, wpBind]
    refine sum2StepNearest_mono (fun (s', c') ⟨sv', cv', hs', hc', hcv'_le, hstep_err⟩ => ?_)
      (sum2Step_nearest hs hc hx (by grind) (by grind) (by have := rat_abs_add sv xv; grind) (by grind))
    have hcv'_le' : cv'.abs ≤ (1 + u f) * (cv.abs + 1 * u f * (sv.abs + xv.abs)) := by
      have := Rat.mul_le_mul_of_nonneg_left (show cv.abs + u f * (sv + xv).abs ≤ cv.abs + 1 * u f * (sv.abs + xv.abs) by grind) (show 0 ≤ 1 + u f by have := u_pos f; grind)
      grind
    have hstep_err' : ((sv' + cv') - ((sv + cv) + xv)).abs ≤ u f * cv.abs + 1 * (u f * u f) * (sv.abs + xv.abs) := by
      have := Rat.mul_le_mul_of_nonneg_left (rat_abs_add sv xv) (Rat.mul_nonneg (Rat.le_of_lt (u_pos f)) (Rat.le_of_lt (u_pos f)))
      grind
    have ⟨hsv'_inv, hcv'_inv, herr_inv⟩ := comp_list_step_inv (u_pos f) hB_nn
      h8k1 hsv_le hcv_le herr_k hcv'_le' hstep_err' hxv_le hSx_le
    have hk1_eq : k + (x :: rest).length = (k + 1) + rest.length := by simp; omega
    have hrec := ih (k + 1) s' c' sv' cv' (S_k + xv) hfin_rest hs' hc' (by have := rat_abs_add S_k xv; grind) (by rwa [← hk1_eq]) hsv'_inv hcv'_inv herr_inv
    rw [hk1_eq, show S_k + listRatSum (x :: rest) = (S_k + xv) + listRatSum rest by simp [listRatSum, hx_get]; grind]; exact hrec

end Sum2

/-! ## 2. Double-Double (`DD`) Arithmetic Primitives (`ddAdd`, `ddMul`) -/

section DoubleDouble
variable {f : Format}

/-- **Double-double addition (`NondetFloat`, ALL 6 rounding modes!):**
For any two non-overlapping double-doubles (`|lo| ≤ eps * |hi|`) with `|a.hi| + |b.hi| ≤ maxFinite / 16`,
`ddAddNondet a b` achieves quadratic `24 * (eps f)^2 * (|a.hi| + |b.hi|)` accuracy with zero underflow floor! -/
theorem ddAdd_nondet {a b : DD f} {ah al bh bl : Rat}
    (hah : a.hi.toRat? = some ah) (hal : a.lo.toRat? = some al)
    (hbh : b.hi.toRat? = some bh) (hbl : b.lo.toRat? = some bl)
    (ha_lo : al.abs ≤ eps f * ah.abs) (hb_lo : bl.abs ≤ eps f * bh.abs)
    (hsafe : 16 * (ah.abs + bh.abs) ≤ maxFinite f) :
    ddAddNondet a b fun r =>
      ∃ rh rl : Rat, r.hi.toRat? = some rh ∧ r.lo.toRat? = some rl ∧
        ((rh + rl) - ((ah + al) + (bh + bl))).abs ≤
          24 * (eps f * eps f) * (ah.abs + bh.abs) := by
  have heps_pos := eps_pos f; have heps_half := eps_le_half f
  have heps2_nn := Rat.mul_nonneg (Rat.le_of_lt heps_pos) (Rat.le_of_lt heps_pos)
  let H := ah.abs + bh.abs
  have hH_nn : 0 ≤ H := by dsimp [H]; grind [Rat.abs]
  have hmax_half := maxFinite_div2_le_sub_maxUlp f
  have heH_le : eps f * H ≤ H / 2 := by have := Rat.mul_le_mul_of_nonneg_right heps_half hH_nn; grind
  have he2H_le : (eps f * eps f) * H ≤ (1 / 2 : Rat) * eps f * H := by
    have := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left heps_half (Rat.le_of_lt heps_pos)) hH_nn; grind
  dsimp only [ddAddNondet, wpBind, wpPure]
  refine twoSumNondet_mono (fun (s, e) ⟨sv, ev, hs, he, hs_err, hev_le, hts1_err⟩ => ?_)
    (twoSum_approx_nondet hah hbh (by grind [Rat.abs]) (by grind [Rat.abs]) (by grind [Rat.abs]))
  have halbl_le : (al + bl).abs ≤ eps f * H := by dsimp [H]; grind [Rat.abs]
  refine nondet_add_err hal hbl (by grind) fun t tv ht herr_t => ?_
  have herr_t_le : (tv - (al + bl)).abs ≤ (eps f * eps f) * H := by
    have := Rat.mul_le_mul_of_nonneg_left halbl_le (Rat.le_of_lt heps_pos); grind
  have htv_le : tv.abs ≤ (3 / 2 : Rat) * eps f * H := by grind [Rat.abs]
  have het_le : (ev + tv).abs ≤ (9 / 2 : Rat) * eps f * H := by grind [Rat.abs]
  refine nondet_add_err he ht (by grind) fun c cv hc herr_c => ?_
  have herr_c_le : (cv - (ev + tv)).abs ≤ (9 / 2 : Rat) * (eps f * eps f) * H := by
    have := Rat.mul_le_mul_of_nonneg_left het_le (Rat.le_of_lt heps_pos); grind
  have hcv_le : cv.abs ≤ (27 / 4 : Rat) * eps f * H := by grind [Rat.abs]
  have hsv_le : sv.abs ≤ (3 / 2 : Rat) * H := by
    have := Rat.mul_le_mul_of_nonneg_left (show (ah + bh).abs ≤ H by dsimp [H]; grind [Rat.abs]) (Rat.le_of_lt heps_pos)
    grind [Rat.abs]
  have hsc_sum_le : sv.abs + cv.abs ≤ 5 * H := by grind
  refine twoSumNondet_mono (fun (_, _) ⟨rhv, rlv, hrh, hrl, _, _, hts2_err⟩ => ?_)
    (twoSum_approx_nondet hs hc (by grind) (by grind) (by have := rat_abs_add sv cv; grind))
  have hts2_le : ((rhv + rlv) - (sv + cv)).abs ≤ 15 * (eps f * eps f) * H := by
    have := Rat.mul_le_mul_of_nonneg_left hsc_sum_le (show 0 ≤ 3 * (eps f * eps f) by grind); grind
  have := Rat.mul_nonneg heps2_nn hH_nn
  have htri : ((rhv + rlv) - ((ah + al) + (bh + bl))).abs ≤
      ((rhv + rlv) - (sv + cv)).abs + (cv - (ev + tv)).abs + (tv - (al + bl)).abs + ((sv + ev) - (ah + bh)).abs := by
    grind [Rat.abs]
  exact ⟨rhv, rlv, hrh, hrl, by dsimp [H] at hts2_le herr_c_le herr_t_le this; grind⟩

/-- **Double-double addition (`NearestRounds`, RNE & RNA):**
With exact `TwoSum`s, `ddAddNearest a b` achieves `4 * (u f)^2 * (|a.hi| + |b.hi|)` accuracy! -/
theorem ddAdd_nearest {a b : DD f} {ah al bh bl : Rat}
    (hah : a.hi.toRat? = some ah) (hal : a.lo.toRat? = some al)
    (hbh : b.hi.toRat? = some bh) (hbl : b.lo.toRat? = some bl)
    (ha_lo : al.abs ≤ u f * ah.abs) (hb_lo : bl.abs ≤ u f * bh.abs)
    (hsafe : 8 * (ah.abs + bh.abs) ≤ maxFinite f) :
    ddAddNearest a b fun r =>
      ∃ rh rl : Rat, r.hi.toRat? = some rh ∧ r.lo.toRat? = some rl ∧
        ((rh + rl) - ((ah + al) + (bh + bl))).abs ≤
          4 * (u f * u f) * (ah.abs + bh.abs) := by
  have hu_pos := u_pos f; have hu_q := u_le_quarter f
  have hu2_nn := Rat.mul_nonneg (Rat.le_of_lt hu_pos) (Rat.le_of_lt hu_pos)
  let H := ah.abs + bh.abs
  have hH_nn : 0 ≤ H := by dsimp [H]; grind [Rat.abs]
  have hmax_half := maxFinite_div2_le_sub_maxUlp f
  have huH_le : u f * H ≤ H / 4 := by have := Rat.mul_le_mul_of_nonneg_right hu_q hH_nn; grind
  have hu2H_le : (u f * u f) * H ≤ (1 / 4 : Rat) * u f * H := by
    have := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left hu_q (Rat.le_of_lt hu_pos)) hH_nn; grind
  dsimp only [ddAddNearest, wpBind, wpPure]
  refine twoSumNearest_mono (fun (s, e) ⟨sv, ev, hs, he, hex1, hs_err⟩ => ?_)
    (twoSum_exact_nearest hah hbh (by grind [Rat.abs]) (by grind [Rat.abs]) (by grind [Rat.abs]))
  have hev_le : ev.abs ≤ u f * H := by
    have := Rat.mul_le_mul_of_nonneg_left (show (ah + bh).abs ≤ H by dsimp [H]; grind [Rat.abs]) (Rat.le_of_lt hu_pos)
    grind [Rat.abs]
  have halbl_le : (al + bl).abs ≤ u f * H := by dsimp [H]; grind [Rat.abs]
  refine nearest_add_err hal hbl (by grind) fun t tv ht herr_t => ?_
  have herr_t_le : (tv - (al + bl)).abs ≤ (u f * u f) * H := by
    have := Rat.mul_le_mul_of_nonneg_left halbl_le (Rat.le_of_lt hu_pos); grind
  have het_le : (ev + tv).abs ≤ 3 * u f * H := by have := Rat.mul_nonneg (Rat.le_of_lt hu_pos) hH_nn; grind [Rat.abs]
  refine nearest_add_err he ht (by grind) fun c cv hc herr_c => ?_
  have herr_c_le : (cv - (ev + tv)).abs ≤ 3 * (u f * u f) * H := by
    have := Rat.mul_le_mul_of_nonneg_left het_le (Rat.le_of_lt hu_pos); grind
  have hcv_le : cv.abs ≤ 2 * H := by grind [Rat.abs]
  have hsv_le : sv.abs ≤ 2 * H := by
    have := Rat.mul_le_mul_of_nonneg_left (show (ah + bh).abs ≤ H by dsimp [H]; grind [Rat.abs]) (Rat.le_of_lt hu_pos)
    grind [Rat.abs]
  refine twoSumNearest_mono (fun (_, _) ⟨rhv, rlv, hrh, hrl, hex2, _⟩ => ?_)
    (twoSum_exact_nearest hs hc (by grind) (by grind) (by grind [Rat.abs]))
  exact ⟨rhv, rlv, hrh, hrl, by grind [Rat.abs]⟩

/-- **Double-double multiplication via `TwoProdFMA` (`NondetFloat`, ALL 6 rounding modes!):**
Since `TwoProdFMA` is 100% exact across all 6 rounding modes, `ddMulNondet a b` achieves
`25 * (eps f)^2 * |a.hi * b.hi|` accuracy (zero underflow floor!) whenever `2^(emin + p) ≤ |a.hi * b.hi| ≤ maxFinite / 16`! -/
theorem ddMul_nondet {a b : DD f} {ah al bh bl : Rat}
    (hah : a.hi.toRat? = some ah) (hal : a.lo.toRat? = some al)
    (hbh : b.hi.toRat? = some bh) (hbl : b.lo.toRat? = some bl)
    (ha_lo : al.abs ≤ eps f * ah.abs) (hb_lo : bl.abs ≤ eps f * bh.abs)
    (hlo : (2 : Rat) ^ (emin f + f.mantissaBits) ≤ (ah * bh).abs)
    (hhi : 16 * (ah * bh).abs ≤ maxFinite f) :
    ddMulNondet a b fun r =>
      ∃ rh rl : Rat, r.hi.toRat? = some rh ∧ r.lo.toRat? = some rl ∧
        ((rh + rl) - (ah + al) * (bh + bl)).abs ≤
          25 * (eps f * eps f) * (ah * bh).abs := by
  have heps_pos := eps_pos f; have heps_half := eps_le_half f
  have heps2_nn := Rat.mul_nonneg (Rat.le_of_lt heps_pos) (Rat.le_of_lt heps_pos)
  let P := (ah * bh).abs
  have hP_nn : 0 ≤ P := by dsimp [P]; grind [Rat.abs]
  have heta_le : eta f ≤ (eps f * eps f) * P / 2 := by
    have h1 : 2 * eta f = (eps f * eps f) * (2 : Rat) ^ (emin f + f.mantissaBits) := by
      rw [eta, eps, minExponent_eq, Format.mantissaBits, ← zpow_add_two, ← zpow_add_two]
      have h2 := two_mul_zpow_sub_one (emin f - f.mantissaBitsWithoutImplicit + 1)
      rw [show emin f - f.mantissaBitsWithoutImplicit + 1 - 1 = emin f - f.mantissaBitsWithoutImplicit by omega] at h2
      rw [h2]; congr 1; omega
    have := Rat.mul_le_mul_of_nonneg_left hlo heps2_nn; grind
  have ⟨hal_bh, hah_bl, hal_bl⟩ := dd_prod_terms heps_pos ha_lo hb_lo
  have hmax_half := maxFinite_div2_le_sub_maxUlp f
  have heP_le : eps f * P ≤ P / 2 := by have := Rat.mul_le_mul_of_nonneg_right heps_half hP_nn; grind
  have he2P_le : (eps f * eps f) * P ≤ (1 / 2 : Rat) * eps f * P := by
    have := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left heps_half (Rat.le_of_lt heps_pos)) hP_nn; grind
  dsimp only [ddMulNondet, wpBind, wpPure]
  refine twoProdFMANondet_mono (fun (p, e) ⟨pv, ev, hp, he, hpe_exact, hev_le⟩ => ?_)
    (twoProdFMA_exact_nondet_of_ge hah hbh (by grind) (Or.inr hlo))
  have ht1_arg_le : (ah * bl + ev).abs ≤ 2 * eps f * P := by grind [Rat.abs]
  refine nondet_fma_err hah hbl he (by grind) fun t1 t1v ht1 herr_t1 => ?_
  have herr_t1_le : (t1v - (ah * bl + ev)).abs ≤ (5 / 2 : Rat) * (eps f * eps f) * P := by
    have := Rat.mul_le_mul_of_nonneg_left ht1_arg_le (Rat.le_of_lt heps_pos); grind
  have ht2_arg_le : (al * bh + t1v).abs ≤ (17 / 4 : Rat) * eps f * P := by grind [Rat.abs]
  refine nondet_fma_err hal hbh ht1 (by grind) fun t2 t2v ht2 herr_t2 => ?_
  have herr_t2_le : (t2v - (al * bh + t1v)).abs ≤ (19 / 4 : Rat) * (eps f * eps f) * P := by
    have := Rat.mul_le_mul_of_nonneg_left ht2_arg_le (Rat.le_of_lt heps_pos); grind
  have hpv_le : pv.abs ≤ (3 / 2 : Rat) * P := by grind [Rat.abs]
  have hpt2_sum_le : pv.abs + t2v.abs ≤ 5 * P := by grind [Rat.abs]
  refine twoSumNondet_mono (fun (_, _) ⟨rhv, rlv, hrh, hrl, _, _, hts_err⟩ => ?_)
    (twoSum_approx_nondet hp ht2 (by grind [Rat.abs]) (by grind [Rat.abs]) (by grind [Rat.abs]))
  have hts_le : ((rhv + rlv) - (pv + t2v)).abs ≤ 15 * (eps f * eps f) * P := by
    have := Rat.mul_le_mul_of_nonneg_left hpt2_sum_le (show 0 ≤ 3 * (eps f * eps f) by grind); grind
  have := Rat.mul_nonneg heps2_nn hP_nn
  exact ⟨rhv, rlv, hrh, hrl, by grind [Rat.abs]⟩

/-- **Double-double multiplication via `TwoProdFMA` (`NearestRounds`, RNE & RNA):**
With exact `TwoProdFMA` and exact `TwoSum`, `ddMulNearest a b` achieves `9 * (u f)^2 * |a.hi * b.hi|`! -/
theorem ddMul_nearest {a b : DD f} {ah al bh bl : Rat}
    (hah : a.hi.toRat? = some ah) (hal : a.lo.toRat? = some al)
    (hbh : b.hi.toRat? = some bh) (hbl : b.lo.toRat? = some bl)
    (ha_lo : al.abs ≤ u f * ah.abs) (hb_lo : bl.abs ≤ u f * bh.abs)
    (hlo : (2 : Rat) ^ (emin f + f.mantissaBits) ≤ (ah * bh).abs)
    (hhi : 8 * (ah * bh).abs ≤ maxFinite f) :
    ddMulNearest a b fun r =>
      ∃ rh rl : Rat, r.hi.toRat? = some rh ∧ r.lo.toRat? = some rl ∧
        ((rh + rl) - (ah + al) * (bh + bl)).abs ≤
          9 * (u f * u f) * (ah * bh).abs := by
  have hu_pos := u_pos f; have hu_q := u_le_quarter f
  have hu2_nn := Rat.mul_nonneg (Rat.le_of_lt hu_pos) (Rat.le_of_lt hu_pos)
  let P := (ah * bh).abs
  have hP_nn : 0 ≤ P := by dsimp [P]; grind [Rat.abs]
  have heta_half_le : eta f / 2 ≤ (u f * u f) * P := by
    have h1 : eta f / 2 = (u f * u f) * (2 : Rat) ^ (emin f + f.mantissaBits) := by
      rw [eta, u, minExponent_eq, Format.mantissaBits,
        show (2 : Rat) ^ (emin f - f.mantissaBitsWithoutImplicit) / 2 = (2 : Rat) ^ (emin f - f.mantissaBitsWithoutImplicit - 1) by
          rw [zpow_sub_two (emin f - f.mantissaBitsWithoutImplicit) 1, Rat.zpow_one], ← zpow_add_two, ← zpow_add_two]
      congr 1; omega
    rw [h1]; exact Rat.mul_le_mul_of_nonneg_left hlo hu2_nn
  have ⟨hal_bh, hah_bl, hal_bl⟩ := dd_prod_terms hu_pos ha_lo hb_lo
  have hmax_half := maxFinite_div2_le_sub_maxUlp f
  have huP_le : u f * P ≤ P / 4 := by have := Rat.mul_le_mul_of_nonneg_right hu_q hP_nn; grind
  have hu2P_le : (u f * u f) * P ≤ (1 / 4 : Rat) * u f * P := by
    have := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left hu_q (Rat.le_of_lt hu_pos)) hP_nn; grind
  dsimp only [ddMulNearest, wpBind, wpPure]
  refine twoProdFMANearest_mono (fun (p, e) ⟨pv, ev, hp, he, hpe_exact, hev_le⟩ => ?_)
    (twoProdFMA_exact_nearest_of_ge hah hbh (by grind) (Or.inr hlo))
  have ht1_arg_le : (ah * bl + ev).abs ≤ 2 * u f * P := by grind [Rat.abs]
  refine nearest_fma_err hah hbl he (by grind) fun t1 t1v ht1 herr_t1 => ?_
  have herr_t1_le : (t1v - (ah * bl + ev)).abs ≤ 3 * (u f * u f) * P := by
    have := Rat.mul_le_mul_of_nonneg_left ht1_arg_le (Rat.le_of_lt hu_pos); grind
  have ht2_arg_le : (al * bh + t1v).abs ≤ (15 / 4 : Rat) * u f * P := by grind [Rat.abs]
  refine nearest_fma_err hal hbh ht1 (by grind) fun t2 t2v ht2 herr_t2 => ?_
  have herr_t2_le : (t2v - (al * bh + t1v)).abs ≤ (19 / 4 : Rat) * (u f * u f) * P := by
    have := Rat.mul_le_mul_of_nonneg_left ht2_arg_le (Rat.le_of_lt hu_pos); grind
  have ht2v_le : t2v.abs ≤ 2 * P := by grind [Rat.abs]
  have hpv_le : pv.abs ≤ 2 * P := by grind [Rat.abs]
  refine twoSumNearest_mono (fun (_, _) ⟨rhv, rlv, hrh, hrl, hex2, _⟩ => ?_)
    (twoSum_exact_nearest hp ht2 (by grind) (by grind) (by grind [Rat.abs]))
  have := Rat.mul_nonneg hu2_nn hP_nn
  exact ⟨rhv, rlv, hrh, hrl, by grind [Rat.abs]⟩

end DoubleDouble

/-! ## 3. High-Precision FMA Dot Product (`Dot2`: Step & Multi-Step List Theorems) -/

section Dot2
variable {f : Format}

/-- Exact rational dot product of a list of float pairs. -/
def listDotSum : List (Bits f × Bits f) → Rat
  | [] => 0
  | (a, b) :: rest => (a.toRat?.getD 0) * (b.toRat?.getD 0) + listDotSum rest

/-- Exact sum of absolute products of a list of float pairs. -/
def listDotAbsSum : List (Bits f × Bits f) → Rat
  | [] => 0
  | (a, b) :: rest => ((a.toRat?.getD 0) * (b.toRat?.getD 0)).abs + listDotAbsSum rest

/-- All pairs in a list are finite and satisfy the `TwoProdFMA` non-underflow threshold. -/
def AllDotSafe : List (Bits f × Bits f) → Prop
  | [] => True
  | (a, b) :: rest =>
    (∃ xv yv : Rat, a.toRat? = some xv ∧ b.toRat? = some yv ∧
      (xv * yv = 0 ∨ (2 : Rat) ^ (emin f + f.mantissaBits) ≤ (xv * yv).abs)) ∧
    AllDotSafe rest

private theorem listDotAbsSum_nonneg (xys : List (Bits f × Bits f)) : 0 ≤ listDotAbsSum xys := by
  induction xys with
  | nil => simp [listDotAbsSum]
  | cons p _ ih => rcases p with ⟨_, _⟩; simp only [listDotAbsSum]; grind [Rat.abs]

/-- **`Dot2` step invariant (`NondetFloat`, ALL 6 rounding modes!):**
Combines exact all-6-modes `TwoProdFMA` with faithful `TwoSum` to lose only `O(eps^2)` per step! -/
theorem dot2Step_nondet {s c a b : Bits f} {sv cv xv yv : Rat}
    (hs : s.toRat? = some sv) (hc : c.toRat? = some cv)
    (ha : a.toRat? = some xv) (hb : b.toRat? = some yv)
    (hprod_lo : xv * yv = 0 ∨ (2 : Rat) ^ (emin f + f.mantissaBits) ≤ (xv * yv).abs)
    (hs_safe : sv.abs ≤ maxFinite f - maxUlp f)
    (hp_safe : (3 / 2 : Rat) * (xv * yv).abs ≤ maxFinite f - maxUlp f)
    (hsum_safe : sv.abs + (3 / 2 : Rat) * (xv * yv).abs ≤ maxFinite f)
    (hc_safe : cv.abs + 9 * eps f * (sv.abs + (xv * yv).abs) ≤ maxFinite f) :
    dot2StepNondet (s, c) (a, b) fun (s', c') =>
      ∃ sv' cv' : Rat, s'.toRat? = some sv' ∧ c'.toRat? = some cv' ∧
        cv'.abs ≤ (1 + eps f) * (cv.abs + 9 * eps f * (sv.abs + (xv * yv).abs)) ∧
        ((sv' + cv') - ((sv + cv) + xv * yv)).abs ≤
          eps f * cv.abs + 19 * (eps f * eps f) * (sv.abs + (xv * yv).abs) := by
  have heps_pos := eps_pos f; have heps_half := eps_le_half f
  let M := sv.abs + (xv * yv).abs
  have hM_nn : 0 ≤ M := by dsimp [M]; grind [Rat.abs]
  have heM_nn := Rat.mul_nonneg (Rat.le_of_lt heps_pos) hM_nn
  have he2M_nn := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt heps_pos) (Rat.le_of_lt heps_pos)) hM_nn
  dsimp only [dot2StepNondet, wpBind, wpPure]
  refine twoProdFMANondet_mono (fun (p, q) ⟨pv, qv, hp, hq, hpq_exact, hqv_le⟩ => ?_)
    (twoProdFMA_exact_nondet_of_ge ha hb (by have := maxUlp_pos f; grind [Rat.abs]) hprod_lo)
  have hpv_le : pv.abs ≤ (3 / 2 : Rat) * (xv * yv).abs := by
    have := Rat.mul_le_mul_of_nonneg_right heps_half (show 0 ≤ (xv * yv).abs by grind [Rat.abs]); grind [Rat.abs]
  refine twoSumNondet_mono (fun (_, r) ⟨sv', rv, hs', hr, _, hrv_le, hts_err⟩ => ?_)
    (twoSum_approx_nondet hs hp hs_safe (by grind) (by grind [Rat.abs]))
  have hsp_sum_le : sv.abs + pv.abs ≤ (3 / 2 : Rat) * M := by dsimp [M]; grind [Rat.abs]
  have hts_err_le : ((sv' + rv) - (sv + pv)).abs ≤ (9 / 2 : Rat) * (eps f * eps f) * M := by
    have := Rat.mul_le_mul_of_nonneg_left hsp_sum_le (show 0 ≤ 3 * (eps f * eps f) by have := Rat.mul_nonneg (Rat.le_of_lt heps_pos) (Rat.le_of_lt heps_pos); grind); grind
  have hqr_le : (qv + rv).abs ≤ (11 / 2 : Rat) * eps f * M := by
    have := Rat.mul_le_mul_of_nonneg_left hsp_sum_le (show 0 ≤ 3 * eps f by grind)
    have := Rat.mul_le_mul_of_nonneg_left (show (xv * yv).abs ≤ M by dsimp [M]; grind [Rat.abs]) (Rat.le_of_lt heps_pos)
    grind [Rat.abs]
  refine nondet_add_err hq hr (by grind [Rat.abs]) fun t tv ht herr_t => ?_
  have herr_t_le : (tv - (qv + rv)).abs ≤ (11 / 2 : Rat) * (eps f * eps f) * M := by
    have := Rat.mul_le_mul_of_nonneg_left hqr_le (Rat.le_of_lt heps_pos); grind
  have htv_le : tv.abs ≤ 9 * eps f * M := by
    have := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left heps_half (Rat.le_of_lt heps_pos)) hM_nn; grind [Rat.abs]
  refine nondet_add_err hc ht (by grind [Rat.abs]) fun _ cv' hc' herr_c => ?_
  have ⟨hcv', hce⟩ := comp_add_step_bounds heps_pos htv_le herr_c
  exact ⟨sv', cv', hs', hc', hcv', by grind [Rat.abs]⟩

/-- **`Dot2` step invariant (`NearestRounds`, RNE & RNA):**
Combines exact `TwoProdFMA` and exact `TwoSum` to lose only `u * |c| + 8 * u^2 * (|s| + |x * y|)`! -/
theorem dot2Step_nearest {s c a b : Bits f} {sv cv xv yv : Rat}
    (hs : s.toRat? = some sv) (hc : c.toRat? = some cv)
    (ha : a.toRat? = some xv) (hb : b.toRat? = some yv)
    (hprod_lo : xv * yv = 0 ∨ (2 : Rat) ^ (emin f + f.mantissaBits) ≤ (xv * yv).abs)
    (hs_safe : sv.abs ≤ maxFinite f - maxUlp f)
    (hp_safe : (5 / 4 : Rat) * (xv * yv).abs ≤ maxFinite f - maxUlp f)
    (hsum_safe : sv.abs + (5 / 4 : Rat) * (xv * yv).abs ≤ maxFinite f)
    (hc_safe : cv.abs + 4 * u f * (sv.abs + (xv * yv).abs) ≤ maxFinite f) :
    dot2StepNearest (s, c) (a, b) fun (s', c') =>
      ∃ sv' cv' : Rat, s'.toRat? = some sv' ∧ c'.toRat? = some cv' ∧
        cv'.abs ≤ (1 + u f) * (cv.abs + 4 * u f * (sv.abs + (xv * yv).abs)) ∧
        ((sv' + cv') - ((sv + cv) + xv * yv)).abs ≤
          u f * cv.abs + 7 * (u f * u f) * (sv.abs + (xv * yv).abs) := by
  have hu_pos := u_pos f; have hu_q := u_le_quarter f
  let M := sv.abs + (xv * yv).abs
  have hM_nn : 0 ≤ M := by dsimp [M]; grind [Rat.abs]
  have huM_nn := Rat.mul_nonneg (Rat.le_of_lt hu_pos) hM_nn
  have hu2M_nn := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hu_pos) (Rat.le_of_lt hu_pos)) hM_nn
  dsimp only [dot2StepNearest, wpBind, wpPure]
  refine twoProdFMANearest_mono (fun (p, q) ⟨pv, qv, hp, hq, hpq_exact, hqv_le⟩ => ?_)
    (twoProdFMA_exact_nearest_of_ge ha hb (by have := maxUlp_pos f; grind [Rat.abs]) hprod_lo)
  have hpv_le : pv.abs ≤ (5 / 4 : Rat) * (xv * yv).abs := by
    have := Rat.mul_le_mul_of_nonneg_right hu_q (show 0 ≤ (xv * yv).abs by grind [Rat.abs]); grind [Rat.abs]
  refine twoSumNearest_mono (fun (_, r) ⟨sv', rv, hs', hr, hsr_exact, hs'_err⟩ => ?_)
    (twoSum_exact_nearest hs hp hs_safe (by grind) (by grind [Rat.abs]))
  have hrv_le : rv.abs ≤ (5 / 4 : Rat) * u f * M := by
    have := Rat.mul_le_mul_of_nonneg_left (show (sv + pv).abs ≤ (5 / 4 : Rat) * M by dsimp [M]; grind [Rat.abs]) (Rat.le_of_lt hu_pos)
    grind [Rat.abs]
  have hqr_le : (qv + rv).abs ≤ (9 / 4 : Rat) * u f * M := by
    have := Rat.mul_le_mul_of_nonneg_left (show (xv * yv).abs ≤ M by dsimp [M]; grind [Rat.abs]) (Rat.le_of_lt hu_pos)
    grind [Rat.abs]
  refine nearest_add_err hq hr (by grind [Rat.abs]) fun t tv ht herr_t => ?_
  have herr_t_le : (tv - (qv + rv)).abs ≤ (9 / 4 : Rat) * (u f * u f) * M := by
    have := Rat.mul_le_mul_of_nonneg_left hqr_le (Rat.le_of_lt hu_pos); grind
  have htv_le : tv.abs ≤ 4 * u f * M := by
    have := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left hu_q (Rat.le_of_lt hu_pos)) hM_nn; grind [Rat.abs]
  refine nearest_add_err hc ht (by grind [Rat.abs]) fun _ cv' hc' herr_c => ?_
  have ⟨hcv', hce⟩ := comp_add_step_bounds hu_pos htv_le herr_c
  exact ⟨sv', cv', hs', hc', hcv', by grind [Rat.abs]⟩

/-- **Multi-step `Dot2` FMA compensated dot product error bound (`NondetFloat`, ALL 6 rounding modes!):**
Starting from `(0, 0)`, for any `n` pairs `(a_i, b_i)` satisfying the `TwoProdFMA` non-underflow
threshold with `Σ |a_i * b_i| ≤ B ≤ maxFinite / 16` and `60 * n * eps f ≤ 1`, **across ALL 6 rounding modes**:
$$|(s_n + c_n) - \sum_{i=1}^n a_i b_i| \le 60 n^2 \varepsilon^2 B$$
with ZERO underflow floor! -/
theorem dot2List_nondet (xys : List (Bits f × Bits f)) {B : Rat}
    (hsafe_list : AllDotSafe xys) (hB_nn : 0 ≤ B) (hB_sum : listDotAbsSum xys ≤ B)
    (hB_safe : 16 * B ≤ maxFinite f) (hn : 60 * (xys.length : Rat) * eps f ≤ 1) :
    dot2ListNondet (Bits.zero f false, Bits.zero f false) xys fun (s, c) =>
      ∃ sv cv : Rat, s.toRat? = some sv ∧ c.toRat? = some cv ∧
        ((sv + cv) - listDotSum xys).abs ≤
          60 * ((xys.length : Rat) * (xys.length : Rat)) * (eps f * eps f) * B := by
  suffices ∀ (ys : List (Bits f × Bits f)) (k : Nat) (s c : Bits f) (sv cv S_k : Rat),
      AllDotSafe ys → s.toRat? = some sv → c.toRat? = some cv →
      S_k.abs + listDotAbsSum ys ≤ B → 60 * ((k + ys.length : Nat) : Rat) * eps f ≤ 1 →
      sv.abs ≤ 2 * B → cv.abs ≤ 28 * (k : Rat) * eps f * B →
      ((sv + cv) - S_k).abs ≤ 60 * ((k : Rat) * (k : Rat)) * (eps f * eps f) * B →
      dot2ListNondet (s, c) ys fun (s', c') =>
        ∃ sv' cv' : Rat, s'.toRat? = some sv' ∧ c'.toRat? = some cv' ∧
          ((sv' + cv') - (S_k + listDotSum ys)).abs ≤
            60 * (((k + ys.length : Nat) : Rat) * ((k + ys.length : Nat) : Rat)) * (eps f * eps f) * B by
    simpa [Rat.zero_add] using this xys 0 _ _ 0 0 0 hsafe_list (NondetFloat.Bits.toRat?_zero f false)
      (NondetFloat.Bits.toRat?_zero f false) (by grind [Rat.abs]) (by simpa using hn)
      (by grind [Rat.abs]) (by grind [Rat.abs]) (by grind [Rat.abs])
  intro ys; induction ys with
  | nil => intro _ _ _ sv cv _ _ hs hc _ _ _ _ herr; exact ⟨sv, cv, hs, hc, by simpa [listDotSum, Rat.add_zero] using herr⟩
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    intro k s c sv cv S_k ⟨⟨xv, yv, ha, hb, hprod_lo⟩, hsafe_rest⟩ hs hc hB_cur hn_cur hsv_le hcv_le herr_k
    have ha_get : a.toRat?.getD 0 = xv := by simp [ha]
    have hb_get : b.toRat?.getD 0 = yv := by simp [hb]
    have hrest_nn := listDotAbsSum_nonneg rest
    simp only [listDotAbsSum, ha_get, hb_get] at hB_cur
    have hmax_half := maxFinite_div2_le_sub_maxUlp f
    have h60k1 : 60 * ((k + 1 : Nat) : Rat) * eps f ≤ 1 := by
      have := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left
        (Rat.natCast_le_natCast.mpr (show k + 1 ≤ k + ((a, b) :: rest).length by simp)) (by decide : (0 : Rat) ≤ 60)) (Rat.le_of_lt (eps_pos f)); grind
    have hxy_le : (xv * yv).abs ≤ B := by have := rat_abs_nonneg S_k; grind
    have hSx_le : (S_k + xv * yv).abs ≤ B := by have := rat_abs_add S_k (xv * yv); grind
    have hc_safe := comp_hc_safe f 9 (xv * yv) (eps_pos f) hB_nn h60k1 hsv_le hcv_le hxy_le (by grind)
    dsimp only [dot2ListNondet, wpBind]
    refine dot2StepNondet_mono (fun (s', c') ⟨sv', cv', hs', hc', hcv'_le, hstep_err⟩ => ?_)
      (dot2Step_nondet hs hc ha hb hprod_lo (by grind) (by grind) (by grind) hc_safe)
    have ⟨hsv'_inv, hcv'_inv, herr_inv⟩ := comp_list_step_inv (eps_pos f) hB_nn
      h60k1 hsv_le hcv_le herr_k hcv'_le hstep_err hxy_le hSx_le
    have hk1_eq : k + ((a, b) :: rest).length = (k + 1) + rest.length := by simp; omega
    have hrec := ih (k + 1) s' c' sv' cv' (S_k + xv * yv) hsafe_rest hs' hc' (by have := rat_abs_add S_k (xv * yv); grind) (by rwa [← hk1_eq]) hsv'_inv hcv'_inv herr_inv
    rw [hk1_eq, show S_k + listDotSum ((a, b) :: rest) = (S_k + xv * yv) + listDotSum rest by simp [listDotSum, ha_get, hb_get]; grind]; exact hrec

/-- **Multi-step `Dot2` FMA compensated dot product error bound (`NearestRounds`, RNE & RNA):**
Under round-to-nearest, `dot2ListNearest` achieves the sharper `24 * n^2 * u^2 * B` bound! -/
theorem dot2List_nearest (xys : List (Bits f × Bits f)) {B : Rat}
    (hsafe_list : AllDotSafe xys) (hB_nn : 0 ≤ B) (hB_sum : listDotAbsSum xys ≤ B)
    (hB_safe : 16 * B ≤ maxFinite f) (hn : 30 * (xys.length : Rat) * u f ≤ 1) :
    dot2ListNearest (Bits.zero f false, Bits.zero f false) xys fun (s, c) =>
      ∃ sv cv : Rat, s.toRat? = some sv ∧ c.toRat? = some cv ∧
        ((sv + cv) - listDotSum xys).abs ≤
          24 * ((xys.length : Rat) * (xys.length : Rat)) * (u f * u f) * B := by
  suffices ∀ (ys : List (Bits f × Bits f)) (k : Nat) (s c : Bits f) (sv cv S_k : Rat),
      AllDotSafe ys → s.toRat? = some sv → c.toRat? = some cv →
      S_k.abs + listDotAbsSum ys ≤ B → 30 * ((k + ys.length : Nat) : Rat) * u f ≤ 1 →
      sv.abs ≤ 2 * B → cv.abs ≤ 13 * (k : Rat) * u f * B →
      ((sv + cv) - S_k).abs ≤ 24 * ((k : Rat) * (k : Rat)) * (u f * u f) * B →
      dot2ListNearest (s, c) ys fun (s', c') =>
        ∃ sv' cv' : Rat, s'.toRat? = some sv' ∧ c'.toRat? = some cv' ∧
          ((sv' + cv') - (S_k + listDotSum ys)).abs ≤
            24 * (((k + ys.length : Nat) : Rat) * ((k + ys.length : Nat) : Rat)) * (u f * u f) * B by
    simpa [Rat.zero_add] using this xys 0 _ _ 0 0 0 hsafe_list (NondetFloat.Bits.toRat?_zero f false)
      (NondetFloat.Bits.toRat?_zero f false) (by grind [Rat.abs]) (by simpa using hn)
      (by grind [Rat.abs]) (by grind [Rat.abs]) (by grind [Rat.abs])
  intro ys; induction ys with
  | nil => intro _ _ _ sv cv _ _ hs hc _ _ _ _ herr; exact ⟨sv, cv, hs, hc, by simpa [listDotSum, Rat.add_zero] using herr⟩
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    intro k s c sv cv S_k ⟨⟨xv, yv, ha, hb, hprod_lo⟩, hsafe_rest⟩ hs hc hB_cur hn_cur hsv_le hcv_le herr_k
    have ha_get : a.toRat?.getD 0 = xv := by simp [ha]
    have hb_get : b.toRat?.getD 0 = yv := by simp [hb]
    have hrest_nn := listDotAbsSum_nonneg rest
    simp only [listDotAbsSum, ha_get, hb_get] at hB_cur
    have hmax_half := maxFinite_div2_le_sub_maxUlp f
    have h30k1 : 30 * ((k + 1 : Nat) : Rat) * u f ≤ 1 := by
      have := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left
        (Rat.natCast_le_natCast.mpr (show k + 1 ≤ k + ((a, b) :: rest).length by simp)) (by decide : (0 : Rat) ≤ 30)) (Rat.le_of_lt (u_pos f)); grind
    have hxy_le : (xv * yv).abs ≤ B := by have := rat_abs_nonneg S_k; grind
    have hSx_le : (S_k + xv * yv).abs ≤ B := by have := rat_abs_add S_k (xv * yv); grind
    have hc_safe := comp_hc_safe f 4 (xv * yv) (u_pos f) hB_nn h30k1 hsv_le hcv_le hxy_le (by grind)
    dsimp only [dot2ListNearest, wpBind]
    refine dot2StepNearest_mono (fun (s', c') ⟨sv', cv', hs', hc', hcv'_le, hstep_err⟩ => ?_)
      (dot2Step_nearest hs hc ha hb hprod_lo (by grind) (by grind) (by grind) hc_safe)
    have ⟨hsv'_inv, hcv'_inv, herr_inv⟩ := comp_list_step_inv (u_pos f) hB_nn
      h30k1 hsv_le hcv_le herr_k hcv'_le hstep_err hxy_le hSx_le
    have hk1_eq : k + ((a, b) :: rest).length = (k + 1) + rest.length := by simp; omega
    have hrec := ih (k + 1) s' c' sv' cv' (S_k + xv * yv) hsafe_rest hs' hc' (by have := rat_abs_add S_k (xv * yv); grind) (by rwa [← hk1_eq]) hsv'_inv hcv'_inv herr_inv
    rw [hk1_eq, show S_k + listDotSum ((a, b) :: rest) = (S_k + xv * yv) + listDotSum rest by simp [listDotSum, ha_get, hb_get]; grind]; exact hrec

end Dot2

/-! ## Concrete `binary32` & `binary64` Instantiations -/

theorem sum2List_binary64 (xs : List F64) {B : Rat}
    (hfin : AllFinite xs) (hB_nn : 0 ≤ B) (hB_sum : listAbsSum xs ≤ B)
    (hB_safe : 8 * B ≤ maxFinite Format.binary64)
    (hn : 20 * (xs.length : Rat) * eps Format.binary64 ≤ 1) :
    sum2ListNondet (Bits.zero Format.binary64 false, Bits.zero Format.binary64 false) xs fun (s, c) =>
      ∃ sv cv : Rat, s.toRat? = some sv ∧ c.toRat? = some cv ∧
        ((sv + cv) - listRatSum xs).abs ≤
          20 * ((xs.length : Rat) * (xs.length : Rat)) * (eps Format.binary64 * eps Format.binary64) * B :=
  sum2List_nondet xs hfin hB_nn hB_sum hB_safe hn

theorem ddAdd_binary64 {a b : DD Format.binary64} {ah al bh bl : Rat}
    (hah : a.hi.toRat? = some ah) (hal : a.lo.toRat? = some al)
    (hbh : b.hi.toRat? = some bh) (hbl : b.lo.toRat? = some bl)
    (ha_lo : al.abs ≤ eps Format.binary64 * ah.abs) (hb_lo : bl.abs ≤ eps Format.binary64 * bh.abs)
    (hsafe : 16 * (ah.abs + bh.abs) ≤ maxFinite Format.binary64) :
    ddAddNondet a b fun r =>
      ∃ rh rl : Rat, r.hi.toRat? = some rh ∧ r.lo.toRat? = some rl ∧
        ((rh + rl) - ((ah + al) + (bh + bl))).abs ≤
          24 * (eps Format.binary64 * eps Format.binary64) * (ah.abs + bh.abs) :=
  ddAdd_nondet hah hal hbh hbl ha_lo hb_lo hsafe

theorem ddMul_binary64 {a b : DD Format.binary64} {ah al bh bl : Rat}
    (hah : a.hi.toRat? = some ah) (hal : a.lo.toRat? = some al)
    (hbh : b.hi.toRat? = some bh) (hbl : b.lo.toRat? = some bl)
    (ha_lo : al.abs ≤ eps Format.binary64 * ah.abs) (hb_lo : bl.abs ≤ eps Format.binary64 * bh.abs)
    (hlo : (2 : Rat) ^ (-969 : Int) ≤ (ah * bh).abs)
    (hhi : 16 * (ah * bh).abs ≤ maxFinite Format.binary64) :
    ddMulNondet a b fun r =>
      ∃ rh rl : Rat, r.hi.toRat? = some rh ∧ r.lo.toRat? = some rl ∧
        ((rh + rl) - (ah + al) * (bh + bl)).abs ≤
          25 * (eps Format.binary64 * eps Format.binary64) * (ah * bh).abs :=
  ddMul_nondet hah hal hbh hbl ha_lo hb_lo hlo hhi

theorem dot2List_binary64 (xys : List (F64 × F64)) {B : Rat}
    (hsafe_list : AllDotSafe xys) (hB_nn : 0 ≤ B) (hB_sum : listDotAbsSum xys ≤ B)
    (hB_safe : 16 * B ≤ maxFinite Format.binary64)
    (hn : 60 * (xys.length : Rat) * eps Format.binary64 ≤ 1) :
    dot2ListNondet (Bits.zero Format.binary64 false, Bits.zero Format.binary64 false) xys fun (s, c) =>
      ∃ sv cv : Rat, s.toRat? = some sv ∧ c.toRat? = some cv ∧
        ((sv + cv) - listDotSum xys).abs ≤
          60 * ((xys.length : Rat) * (xys.length : Rat)) * (eps Format.binary64 * eps Format.binary64) * B :=
  dot2List_nondet xys hsafe_list hB_nn hB_sum hB_safe hn

theorem dot2List_binary32 (xys : List (F32 × F32)) {B : Rat}
    (hsafe_list : AllDotSafe xys) (hB_nn : 0 ≤ B) (hB_sum : listDotAbsSum xys ≤ B)
    (hB_safe : 16 * B ≤ maxFinite Format.binary32)
    (hn : 60 * (xys.length : Rat) * eps Format.binary32 ≤ 1) :
    dot2ListNondet (Bits.zero Format.binary32 false, Bits.zero Format.binary32 false) xys fun (s, c) =>
      ∃ sv cv : Rat, s.toRat? = some sv ∧ c.toRat? = some cv ∧
        ((sv + cv) - listDotSum xys).abs ≤
          60 * ((xys.length : Rat) * (xys.length : Rat)) * (eps Format.binary32 * eps Format.binary32) * B :=
  dot2List_nondet xys hsafe_list hB_nn hB_sum hB_safe hn

end Eft
