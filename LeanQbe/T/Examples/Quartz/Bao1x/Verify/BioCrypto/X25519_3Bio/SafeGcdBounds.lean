/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SafeGcdConvergence

/-!
# Intermediate Signed-Limb Fit Bounds for 3-Core SafeGCD (`X25519_3Bio.SafeGcdBounds`)

Proves that along `divstep2Iter k 1 p25519 (z % p25519)` for any nonzero `z % p25519`, the
intermediate values `(f_k, g_k)` at every 3-core SafeGCD round `k = 30 * (i + 1)` (`i < 19`)
strictly fit in `n + 1` signed 32-bit limbs where `n = min ((19 - i) / 2 + 2) 8` (matching
`x25519_3core_c0`'s shrinking-limb `sg_update_fg_n` schedule).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

public section

theorem divstep2Iter_add3 (m n : Nat) (d f g : Int) :
    let (d1, f1, g1, M1) := divstep2Iter m d f g
    let (d2, f2, g2, M2) := divstep2Iter n d1 f1 g1
    divstep2Iter (m + n) d f g = (d2, f2, g2, M2.mul M1) := by
  induction n with
  | zero =>
    rcases h1 : divstep2Iter m d f g with ⟨d1, f1, g1, M1⟩
    simp only [divstep2Iter, DivstepMat.mul, DivstepMat.id]
    grind
  | succ k ih =>
    rcases h1 : divstep2Iter m d f g with ⟨d1, f1, g1, M1⟩
    rcases h2 : divstep2Iter k d1 f1 g1 with ⟨d2, f2, g2, M2⟩
    simp only [h1, h2] at ih
    rw [show m + (k + 1) = (m + k) + 1 by omega]
    dsimp only [divstep2Iter]
    rw [ih, h2]
    dsimp only
    rcases divstep2Spec d2 f2 g2 with ⟨d3, f3, g3⟩
    simp only [Prod.mk.injEq, true_and]
    rcases divstep2MatStep d2 f2 g2 with ⟨au, av, aq, ar⟩
    rcases M2 with ⟨bu, bv, bq, br⟩
    rcases M1 with ⟨cu, cv, cq, cr⟩
    simp only [DivstepMat.mul, DivstepMat.mk.injEq]
    grind

theorem divstep2Iter_bounds3 (k : Nat) (d f g : Int) (hf : f % 2 = 1)
    (hfb : -2 ^ 255 < f ∧ f < 2 ^ 255) (hgb : -2 ^ 255 < g ∧ g < 2 ^ 255) :
    let (d', f', g', _) := divstep2Iter k d f g
    f' % 2 = 1 ∧ (-2 ^ 255 < f' ∧ f' < 2 ^ 255) ∧
      (-2 ^ 255 < g' ∧ g' < 2 ^ 255) ∧
      (-(d.natAbs : Int) - 2 * (k : Int) ≤ d' ∧ d' ≤ (d.natAbs : Int) + 2 * (k : Int)) := by
  induction k with
  | zero => exact ⟨hf, hfb, hgb, by omega⟩
  | succ k ih =>
    rcases h : divstep2Iter k d f g with ⟨d1, f1, g1, M1⟩
    rw [h] at ih
    rcases ih with ⟨hf1, hfb1, hgb1, hd1⟩
    simp only [divstep2Iter, h, divstep2Spec]
    by_cases h1 : 0 < d1 ∧ g1 % 2 = 1
    · simp only [h1.1, h1.2, and_self, ↓reduceIte]
      exact ⟨trivial, hgb1, ⟨by omega, by omega⟩, by omega, by omega⟩
    · simp only [h1, ↓reduceIte]
      by_cases hg1 : g1 % 2 = 1
      · simp only [hg1, Int.one_mul]
        exact ⟨hf1, hfb1, ⟨by omega, by omega⟩, by omega, by omega⟩
      · have hg0 : g1 % 2 = 0 := by omega
        simp only [hg0, Int.zero_mul, Int.add_zero]
        exact ⟨hf1, hfb1, ⟨by omega, by omega⟩, by omega, by omega⟩

end

private def rP : Int := 20
private def rQ : Int := 27

private def facets : List (Int × Int) :=
  [(106, -923), (244, -991), (332, -1000), (418, -955), (465, -902),
   (569, -724), (621, -589), (658, -432), (681, -245), (605, 156),
   (582, 247), (507, 396), (407, 539), (266, 678), (166, 754)]

private def iabs (x : Int) : Int := if x < 0 then -x else x

private theorem mulL {a b c : Int} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Int.mul_le_mul_of_nonneg_left h hc

private theorem mulR {a b c : Int} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Int.mul_le_mul_of_nonneg_right h hc

private theorem pow_pos {a : Int} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => by simp
  | n + 1 => Int.pow_succ .. ▸ Int.mul_pos (pow_pos ha n) ha

private theorem pow_nonneg {a : Int} (ha : 0 ≤ a) : ∀ n : Nat, 0 ≤ a ^ n
  | 0 => by simp
  | n + 1 => Int.pow_succ .. ▸ Int.mul_nonneg (pow_nonneg ha n) ha

private theorem pow_le {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Int.pow_succ, Int.pow_succ]
    exact Int.mul_le_mul (pow_le ha hab n) hab ha (pow_nonneg (by omega) n)

private theorem le_of_pow13_le {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 13 ≤ b ^ 13) : a ≤
    b :=
  Classical.byContradiction fun hlt => by
    have hltStep : ∀ n : Nat, b ^ (n + 1) < a ^ (n + 1) := by
      intro n
      induction n with
      | zero => rw [Int.pow_one, Int.pow_one]; omega
      | succ k ih =>
        rw [Int.pow_succ b, Int.pow_succ a]
        have h1 := mulR (Int.le_of_lt ih) hb
        have h2 := Int.mul_lt_mul_of_pos_left (by omega : b < a)
          (pow_pos (by omega : 0 < a) (k + 1))
        exact Int.lt_of_le_of_lt h1 h2
    have h13 : b ^ 13 < a ^ 13 := hltStep 12
    omega

private theorem rQ_nn (n : Nat) : 0 ≤ rQ ^ n := pow_nonneg (by decide) n
private theorem rP_nn (n : Nat) : 0 ≤ rP ^ n := pow_nonneg (by decide) n
private theorem two_pos (n : Nat) : (0 : Int) < 2 ^ n := pow_pos (by omega) n
private theorem two_nn (n : Nat) : (0 : Int) ≤ 2 ^ n := pow_nonneg (by omega) n

private theorem iabs_mul_nn {c : Int} (hc : 0 ≤ c) (x : Int) : iabs (c * x) = c * iabs x := by
  unfold iabs
  by_cases hx : x < 0
  · by_cases hc0 : c = 0
    · subst hc0; simp
    · have := Int.mul_neg_of_pos_of_neg (by omega : 0 < c) hx; grind
  · have := Int.mul_nonneg hc (by omega : 0 ≤ x); grind

private def phi1Aux : List (Int × Int) → Int → Int → Int
  | [], _, _ => 0
  | (a, b) :: rest, x, y => max (iabs (a * x + b * y)) (phi1Aux rest x y)

private def phi1 (x y : Int) : Int := phi1Aux facets x y

private theorem phi1Aux_nn : ∀ (fs : List (Int × Int)) (x y : Int), 0 ≤ phi1Aux fs x y
  | [], _, _ => Int.le_refl 0
  | (_, _) :: _, _, _ => Int.le_trans (by grind [iabs]) (Int.le_max_left _ _)

private theorem phi1_nn (x y : Int) : 0 ≤ phi1 x y := phi1Aux_nn facets x y

private theorem phi1Aux_le_iff : ∀ (fs : List (Int × Int)) (x y B : Int),
    phi1Aux fs x y ≤ B ↔ 0 ≤ B ∧ ∀ ab ∈ fs, iabs (ab.1 * x + ab.2 * y) ≤ B
  | [], _, _, B => by simp [phi1Aux]
  | (a, b) :: rest, x, y, B => by
    simp only [phi1Aux, List.mem_cons, forall_eq_or_imp, Int.max_le, phi1Aux_le_iff rest x y B]
    grind

private theorem mem_le_phi1Aux {fs : List (Int × Int)} {ab : Int × Int}
    (h : ab ∈ fs) (x y : Int) : iabs (ab.1 * x + ab.2 * y) ≤ phi1Aux fs x y :=
  ((phi1Aux_le_iff fs x y _).mp (Int.le_refl _)).2 ab h

private theorem phi1_add (x1 y1 x2 y2 : Int) :
    phi1 (x1 + x2) (y1 + y2) ≤ phi1 x1 y1 + phi1 x2 y2 := by
  unfold phi1; rw [phi1Aux_le_iff]
  refine ⟨Int.add_nonneg (phi1Aux_nn _ _ _) (phi1Aux_nn _ _ _), fun ab hab => ?_⟩
  have := mem_le_phi1Aux hab x1 y1; have := mem_le_phi1Aux hab x2 y2; grind [iabs]

private theorem phi1Aux_scale {c : Int} (hc : 0 ≤ c) :
    ∀ (fs : List (Int × Int)) (x y : Int), phi1Aux fs (c * x) (c * y) = c * phi1Aux fs x y
  | [], _, _ => by simp [phi1Aux]
  | (a, b) :: rest, x, y => by
    simp only [phi1Aux, phi1Aux_scale hc rest x y,
      show a * (c * x) + b * (c * y) = c * (a * x + b * y) by grind, iabs_mul_nn hc]
    by_cases hle : iabs (a * x + b * y) ≤ phi1Aux rest x y
    · simp [Int.max_eq_right hle, Int.max_eq_right (mulL hle hc)]
    · have hge : phi1Aux rest x y ≤ iabs (a * x + b * y) := by omega
      simp [Int.max_eq_left hge, Int.max_eq_left (mulL hge hc)]

private theorem phi1_scale {c : Int} (hc : 0 ≤ c) (x y : Int) :
    phi1 (c * x) (c * y) = c * phi1 x y :=
  phi1Aux_scale hc facets x y

private theorem phi1_convex_max {u v : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) (hpos : 0 < u + v)
    {x1 y1 x2 y2 x y B : Int}
    (hx : (u + v) * x = u * x1 + v * x2) (hy : (u + v) * y = u * y1 + v * y2)
    (h1 : phi1 x1 y1 ≤ B) (h2 : phi1 x2 y2 ≤ B) : phi1 x y ≤ B := by
  refine Int.le_of_mul_le_mul_left ?_ hpos
  have := phi1_add (u * x1) (u * y1) (v * x2) (v * y2)
  have := mulL h1 hu; have := mulL h2 hv
  rw [← phi1_scale (by omega), hx, hy]
  rw [phi1_scale hu, phi1_scale hv] at *; grind

private def getSF (i : Nat) : Int × Int :=
  let p := facets.getD (i % 15) (0, 0)
  if i < 15 then p else (-p.1, -p.2)

private theorem getSF_le (i : Nat) (x y : Int) :
    iabs ((getSF i).1 * x + (getSF i).2 * y) ≤ phi1 x y := by
  have hlt : i % 15 < facets.length := Nat.mod_lt i (by decide)
  have hmem : facets.getD (i % 15) (0, 0) ∈ facets := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  have hm := mem_le_phi1Aux hmem x y
  unfold getSF phi1; dsimp only; split
  · exact hm
  · grind [iabs]

private def checkVecAt (idx : Nat) (u v S : Int) : Bool :=
  let (a1, b1) := getSF idx
  let (a2, b2) := getSF ((idx + 1) % 30)
  let det := a1 * b2 - a2 * b1
  let w1 := u * b2 - a2 * v
  let w2 := a1 * v - u * b1
  decide (0 < det) && decide (0 ≤ w1) && decide (0 ≤ w2) && decide (w1 + w2 ≤ det * S)

private def checkMatAux (D S m00 m01 m10 m11 : Int) : List (Int × Int) → List Nat → Bool
  | [], [] => true
  | (a, b) :: fs, i :: is =>
    checkVecAt i (D * (a * m00 + b * m10)) (D * (a * m01 + b * m11)) S &&
    checkMatAux D S m00 m01 m10 m11 fs is
  | _, _ => false

private theorem checkVecAt_sound {idx : Nat} {u v S : Int} (h : checkVecAt idx u v S = true)
    (x y : Int) : iabs (u * x + v * y) ≤ S * phi1 x y := by
  unfold checkVecAt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hdet, hw1⟩, hw2⟩, hsum⟩
  let a1 := (getSF idx).1; let b1 := (getSF idx).2
  let a2 := (getSF ((idx + 1) % 30)).1; let b2 := (getSF ((idx + 1) % 30)).2
  let det := a1 * b2 - a2 * b1
  let w1 := u * b2 - a2 * v; let w2 := a1 * v - u * b1
  refine Int.le_of_mul_le_mul_left ?_ hdet
  have hcomb : det * iabs (u * x + v * y) =
      iabs (w1 * (a1 * x + b1 * y) + w2 * (a2 * x + b2 * y)) := by
    rw [← iabs_mul_nn (Int.le_of_lt hdet)]; congr 1; grind
  have h1 := iabs_mul_nn hw1 (a1 * x + b1 * y)
  have h2 := iabs_mul_nn hw2 (a2 * x + b2 * y)
  have := mulL (getSF_le idx x y) hw1
  have := mulL (getSF_le ((idx + 1) % 30) x y) hw2
  have := mulR hsum (phi1_nn x y); grind [iabs]

private theorem checkMatAux_sound {D S m00 m01 m10 m11 : Int} :
    ∀ {fs : List (Int × Int)} {idxs : List Nat},
      checkMatAux D S m00 m01 m10 m11 fs idxs = true →
      ∀ ab ∈ fs, ∀ x y : Int,
        iabs (D * (ab.1 * m00 + ab.2 * m10) * x + D * (ab.1 * m01 + ab.2 * m11) * y) ≤
          S * phi1 x y
  | [], [], _, _, h, _, _ => nomatch h
  | [], _ :: _, h, _, _, _, _ => by simp [checkMatAux] at h
  | _ :: _, [], h, _, _, _, _ => by simp [checkMatAux] at h
  | (a, b) :: fs, i :: is, h, ab, hab, x, y => by
    simp only [checkMatAux, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hab with rfl | hmem
    · exact checkVecAt_sound h.1 x y
    · exact checkMatAux_sound h.2 ab hmem x y

private theorem matBound (idxs : List Nat) {D S : Int} (m00 m01 m10 m11 : Int)
    (hD : 0 ≤ D := by decide) (h : checkMatAux D S m00 m01 m10 m11 facets idxs = true := by rfl)
    {x y x' y' : Int} (hx : x' = m00 * x + m01 * y := by omega)
    (hy : y' = m10 * x + m11 * y := by omega) :
    D * phi1 x' y' ≤ S * phi1 x y := by
  rw [hx, hy, ← phi1_scale hD]
  have hall := checkMatAux_sound h
  unfold phi1; rw [phi1Aux_le_iff]
  refine ⟨Int.le_trans (by grind [iabs]) (hall (106, -923) (by simp [facets]) x y),
    fun ⟨a, b⟩ hab => ?_⟩
  rw [show a * (D * (m00 * x + m01 * y)) + b * (D * (m10 * x + m11 * y)) =
    D * (a * m00 + b * m10) * x + D * (a * m01 + b * m11) * y by grind]
  exact hall (a, b) hab x y

private theorem lb_x (x y : Int) : 634 * iabs x ≤ phi1 x y := by
  have h := checkVecAt_sound (idx := 8) (u := 634) (v := 0) (S := 1) rfl x y
  rwa [Int.zero_mul, Int.add_zero, Int.one_mul, iabs_mul_nn (by omega)] at h

private theorem lb_y (x y : Int) : 857 * iabs y ≤ phi1 x y := by
  have h := checkVecAt_sound (idx := 14) (u := 0) (v := 857) (S := 1) rfl x y
  rwa [Int.zero_mul, Int.zero_add, Int.one_mul, iabs_mul_nn (by omega)] at h

private theorem swap_contract (m : Nat) (hm : 1 ≤ m) (c : Int)
    (hc : c = 1 ∨ c = (2 : Int) ^ (m + 1) - 1) (X Y : Int) :
    rQ ^ (2 * m + 1) * phi1 ((2 : Int) ^ (m + 1) * Y) (c * Y - (2 : Int) ^ m * X) ≤
      (2 : Int) ^ (2 * m + 1) * rP ^ (2 * m + 1) * phi1 X Y := by
  match m with
  | 0 => omega
  | 1 =>
    rcases hc with rfl | rfl
    · exact matBound [8, 8, 8, 9, 10, 11, 12, 12, 14, 15, 15, 16, 18, 19, 21] 0 4 (-2) 1
    · exact matBound [5, 5, 6, 7, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 18] 0 4 (-2) 3
  | 2 =>
    rcases hc with rfl | rfl
    · exact matBound [8, 8, 9, 10, 10, 11, 12, 13, 14, 15, 15, 17, 19, 20, 21] 0 8 (-4) 1
    · exact matBound [4, 5, 5, 6, 6, 8, 9, 11, 13, 14, 15, 15, 16, 17, 18] 0 8 (-4) 7
  | 3 =>
    rcases hc with rfl | rfl
    · exact matBound [8, 9, 10, 10, 11, 12, 12, 13, 14, 15, 15, 17, 19, 21, 22] 0 16 (-8) 1
    · exact matBound [4, 4, 5, 5, 6, 8, 8, 11, 13, 14, 15, 15, 16, 17, 17] 0 16 (-8) 15
  | k + 4 =>
    have hpow2 : (2 : Int) ^ (k + 4 + 1) = 2 * (2 : Int) ^ (k + 4) := by grind [Int.pow_succ]
    have h2m := two_pos (k + 4)
    have hc0 : 0 ≤ c := by rcases hc with rfl | rfl <;> omega
    have hc1 : c ≤ (2 : Int) ^ (k + 4 + 1) := by rcases hc with rfl | rfl <;> omega
    have hconv : phi1 ((2 : Int) ^ (k + 4 + 1) * Y) (c * Y - (2 : Int) ^ (k + 4) * X) ≤
        (2 : Int) ^ (k + 4) * max (phi1 (2 * Y) (-X)) (phi1 (2 * Y) (2 * Y - X)) := by
      refine phi1_convex_max (u := (2 : Int) ^ (k + 4 + 1) - c) (v := c)
        (by omega) hc0 (by omega)
        (x1 := (2 : Int) ^ (k + 4) * (2 * Y)) (y1 := (2 : Int) ^ (k + 4) * (-X))
        (x2 := (2 : Int) ^ (k + 4) * (2 * Y)) (y2 := (2 : Int) ^ (k + 4) * (2 * Y - X))
        (by grind) (by grind) ?_ ?_ <;> rw [phi1_scale (by omega)]
      · exact mulL (Int.le_max_left _ _) (by omega)
      · exact mulL (Int.le_max_right _ _) (by omega)
    have hmax : rQ ^ 9 * max (phi1 (2 * Y) (-X)) (phi1 (2 * Y) (2 * Y - X)) ≤
        2 ^ 5 * rP ^ 9 * phi1 X Y := by
      have : rQ ^ 9 * phi1 (2 * Y) (-X) ≤ 2 ^ 5 * rP ^ 9 * phi1 X Y :=
        matBound [8, 10, 10, 11, 11, 12, 12, 13, 14, 15, 15, 17, 19, 21, 22] 0 2 (-1) 0
      have : rQ ^ 9 * phi1 (2 * Y) (2 * Y - X) ≤ 2 ^ 5 * rP ^ 9 * phi1 X Y :=
        matBound [4, 4, 4, 5, 5, 7, 8, 11, 13, 14, 15, 15, 16, 17, 17] 0 2 (-1) 2
      grind
    have hQk : (0 : Int) ≤ (rQ ^ 2) ^ k := pow_nonneg (by decide) k
    have hQsplit : rQ ^ (2 * (k + 4) + 1) = (rQ ^ 2) ^ k * rQ ^ 9 := by
      rw [show 2 * (k + 4) + 1 = 2 * k + 9 by omega, Int.pow_add, Int.pow_mul]
    have hPsplit : (2 : Int) ^ (2 * (k + 4) + 1) * rP ^ (2 * (k + 4) + 1) =
        (2 : Int) ^ (k + 4) * (2 * rP ^ 2) ^ k * (2 ^ 5 * rP ^ 9) := by
      rw [show 2 * (k + 4) + 1 = (k + 4) + k + 5 by omega, Int.pow_add 2, Int.pow_add 2,
        show (k + 4) + k + 5 = 2 * k + 9 by omega, Int.pow_add rP, Int.pow_mul, Int.mul_pow]
      grind
    have := mulL hconv (Int.mul_nonneg hQk (rQ_nn 9))
    have := mulL hmax (Int.mul_nonneg (two_nn (k + 4)) hQk)
    have := mulR (pow_le (a := rQ ^ 2) (b := 2 * rP ^ 2) (by decide) (by decide) k)
      (Int.mul_nonneg (two_nn (k + 4)) (Int.mul_nonneg (by decide : (0 : Int) ≤ 2 ^ 5 * rP ^ 9)
        (phi1_nn X Y)))
    rw [hQsplit, hPsplit]; grind

private def DivstepBound (k : Nat) (B0 d f g : Int) : Prop :=
  (∃ m : Nat, m ≤ k ∧ d = 2 * m + 1 ∧
    rQ ^ (k - m) * phi1 f ((2 : Int) ^ m * g) ≤ rP ^ (k - m) * B0) ∨
  (∃ n : Nat, 1 ≤ n ∧ d = 1 - 2 * n ∧
    rQ ^ (k + n) * phi1 ((2 : Int) ^ n * f) g ≤ (2 : Int) ^ n * rP ^ (k + n) * B0 ∧
    rQ ^ (k + n) * phi1 ((2 : Int) ^ n * f) (g + ((2 : Int) ^ n - 1) * f) ≤
      (2 : Int) ^ n * rP ^ (k + n) * B0)

private theorem swap_succ_branch {k m : Nat} {B0 f g y' c : Int}
    (hm : 1 ≤ m) (hle : m ≤ k) (hc : c = 1 ∨ c = (2 : Int) ^ (m + 1) - 1)
    (hy : (2 : Int) ^ (m + 1) * y' = c * ((2 : Int) ^ m * g) - (2 : Int) ^ m * f)
    (hphi : rQ ^ (k - m) * phi1 f ((2 : Int) ^ m * g) ≤ rP ^ (k - m) * B0) :
    rQ ^ (k + 1 + m) * phi1 ((2 : Int) ^ m * g) y' ≤ (2 : Int) ^ m * rP ^ (k + 1 + m) * B0 := by
  have hcon := swap_contract m hm c hc f ((2 : Int) ^ m * g)
  refine Int.le_of_mul_le_mul_left ?_ (two_pos (m + 1))
  rw [show k + 1 + m = (k - m) + (2 * m + 1) by omega, Int.pow_add rQ, Int.pow_add rP]
  have hsc := phi1_scale (two_nn (m + 1)) ((2 : Int) ^ m * g) y'
  rw [hy] at hsc
  have h1 := mulL hcon (rQ_nn (k - m))
  have h2 := mulL hphi (Int.mul_nonneg (two_nn (2 * m + 1)) (rP_nn (2 * m + 1)))
  have hpow : (2 : Int) ^ (2 * m + 1) = (2 : Int) ^ (m + 1) * (2 : Int) ^ m := by
    rw [show 2 * m + 1 = (m + 1) + m by omega, Int.pow_add]
  rw [hsc, hpow] at h1; rw [hpow] at h2; grind

private theorem neg_convex_branch {A B X X' g f y v N : Int}
    (hA : 0 ≤ A) (hN : 2 ≤ N) (hv0 : 0 ≤ v) (hv1 : v ≤ N - 1)
    (hX : 2 * X' = X) (hy : 2 * y = g + v * f)
    (h0 : A * phi1 X g ≤ B) (h1 : A * phi1 X (g + (N - 1) * f) ≤ B) :
    2 * (A * phi1 X' y) ≤ B := by
  have hle : phi1 X (g + v * f) ≤ max (phi1 X g) (phi1 X (g + (N - 1) * f)) :=
    phi1_convex_max (u := N - 1 - v) (v := v) (by omega) hv0 (by omega)
      (by grind) (by grind) (Int.le_max_left _ _) (Int.le_max_right _ _)
  have hsc := phi1_scale (c := 2) (by omega) X' y
  rw [hX, hy] at hsc
  have hA1 := mulL hle hA
  rw [hsc] at hA1
  grind

private theorem divstep2_step_bound {k : Nat} {B0 d f g : Int} (hf : f % 2 = 1)
    (hb : DivstepBound k B0 d f g) :
    let (d', f', g') := divstep2Spec d f g
    DivstepBound (k + 1) B0 d' f' g' := by
  unfold divstep2Spec
  rcases hb with ⟨m, hm, hd, hphi⟩ | ⟨n, hn, hd, hphi0, hphi1⟩
  · by_cases hg : g % 2 = 1
    · have hpos : 0 < d ∧ g % 2 = 1 := ⟨by omega, hg⟩
      simp only [hpos, and_self, ↓reduceIte]
      have h2g : 2 * ((g - f) / 2) = g - f := by omega
      match m with
      | 0 =>
        left
        refine ⟨0, Nat.zero_le _, by omega, ?_⟩
        simp only [Nat.sub_zero, Int.pow_zero, Int.one_mul] at hphi ⊢
        have hlin : rQ * phi1 (2 * g) (g - f) ≤ 2 * rP * phi1 f g :=
          matBound [6, 7, 8, 8, 8, 10, 11, 12, 14, 14, 15, 16, 17, 19, 19] 0 2 (-1) 1
        refine Int.le_of_mul_le_mul_left ?_ (by omega : (0 : Int) < 2)
        have hsc := phi1_scale (c := 2) (by omega) g ((g - f) / 2)
        rw [h2g] at hsc
        have h1 := mulL hlin (rQ_nn k)
        rw [hsc] at h1
        have := mulL hphi (by decide : (0 : Int) ≤ 2 * rP)
        rw [Int.pow_succ, Int.pow_succ]
        grind
      | m1 + 1 =>
        have hpow : (2 : Int) ^ (m1 + 2) = 2 * (2 : Int) ^ (m1 + 1) := by grind [Int.pow_succ]
        have hmul := congrArg ((2 : Int) ^ (m1 + 1) * ·) h2g
        exact Or.inr ⟨m1 + 1, by omega, by omega,
          swap_succ_branch (by omega) hm (Or.inl rfl) (by grind) hphi,
          swap_succ_branch (by omega) hm (Or.inr rfl) (by grind) hphi⟩
    · have hg0 : g % 2 = 0 := by omega
      have hnot : ¬(0 < d ∧ g % 2 = 1) := fun h => hg h.2
      rw [ite_eq_right_iff.mpr fun h => absurd h hnot]
      simp only [hg0, Int.zero_mul, Int.add_zero]
      refine Or.inl ⟨m + 1, by omega, by omega, ?_⟩
      have h2g : 2 * (g / 2) = g := by omega
      have hpow : (2 : Int) ^ (m + 1) * (g / 2) = (2 : Int) ^ m * g := by
        rw [Int.pow_succ, Int.mul_assoc, h2g]
      simpa only [show k + 1 - (m + 1) = k - m by omega, hpow] using hphi
  · have hd0 : ¬(0 < d) := by omega
    simp only [hd0, false_and, ↓reduceIte]
    have h2g : 2 * ((g + g % 2 * f) / 2) = g + g % 2 * f := by
      by_cases hg1 : g % 2 = 1
      · simp only [hg1, Int.one_mul]; omega
      · have hg0 : g % 2 = 0 := by omega
        simp only [hg0, Int.zero_mul, Int.add_zero]; omega
    match n with
    | 0 => omega
    | 1 =>
      left
      refine ⟨0, Nat.zero_le _, by omega, ?_⟩
      simp only [Nat.sub_zero, Int.pow_zero, Int.one_mul]
      refine Int.le_of_mul_le_mul_left ?_ (by omega : (0 : Int) < 2)
      have hstep := neg_convex_branch (N := 2) (v := g % 2)
        (rQ_nn (k + 1)) (by omega) (by omega) (by omega) rfl h2g hphi0 hphi1
      rw [Int.pow_one] at hstep
      grind
    | n1 + 2 =>
      let N : Int := (2 : Int) ^ (n1 + 2)
      have hN : 2 ≤ N := by
        dsimp only [N]
        rw [show n1 + 2 = (n1 + 1) + 1 by omega, Int.pow_succ]
        have := two_pos (n1 + 1); omega
      have hN2 : N = 2 * (2 : Int) ^ (n1 + 1) := by dsimp only [N]; rw [Int.pow_succ]; grind
      have hstep : ∀ y v, 0 ≤ v → v ≤ N - 1 → 2 * y = g + v * f →
          rQ ^ (k + 1 + (n1 + 1)) * phi1 ((2 : Int) ^ (n1 + 1) * f) y ≤
            (2 : Int) ^ (n1 + 1) * rP ^ (k + 1 + (n1 + 1)) * B0 := by
        intro y v hv0 hv1 hy
        rw [show k + 1 + (n1 + 1) = k + (n1 + 2) by omega]
        refine Int.le_of_mul_le_mul_left (a := 2) ?_ (by omega)
        rw [show 2 * ((2 : Int) ^ (n1 + 1) * rP ^ (k + (n1 + 2)) * B0) =
          N * rP ^ (k + (n1 + 2)) * B0 by grind]
        exact neg_convex_branch (rQ_nn (k + (n1 + 2))) hN hv0 hv1 (by grind) hy hphi0 hphi1
      exact Or.inr ⟨n1 + 1, by omega, by omega,
        hstep _ (g % 2) (by omega) (by omega) h2g,
        hstep _ (N - 2 + g % 2) (by omega) (by omega) (by grind)⟩

private theorem divstep2_iter_bound (k : Nat) (B0 d0 f0 g0 : Int)
    (hf0 : f0 % 2 = 1) (hb0 : DivstepBound 0 B0 d0 f0 g0) :
    let (dk, fk, gk, _) := divstep2Iter k d0 f0 g0
    DivstepBound k B0 dk fk gk := by
  induction k with
  | zero => exact hb0
  | succ k ih =>
    have hinv := divstep2_iter_invariant k d0 f0 g0 hf0
    rcases hiter : divstep2Iter k d0 f0 g0 with ⟨dk, fk, gk, _⟩
    rw [hiter] at ih hinv
    simp only [divstep2Iter, hiter]
    exact divstep2_step_bound hinv.1 ih

private theorem p25519_pos' : 0 < p25519 := by
  have : 19 < 2 ^ 255 :=
    Nat.lt_of_lt_of_le (by decide : 19 < 2 ^ 5)
      (Nat.pow_le_pow_right (by decide) (by decide : 5 ≤ 255))
  unfold p25519; omega

private theorem p25519_lt_pow255' : (p25519 : Int) < (2 : Int) ^ 255 := by
  have : (p25519 : Int) = (2 : Int) ^ 255 - 19 := by
    have := p25519_pos'; unfold p25519 at this ⊢; omega
  omega

private theorem init_divstepBound (z : Nat) :
    DivstepBound 0 (946 * (2 : Int) ^ 255) 1 (p25519 : Int) ((z % p25519 : Nat) : Int) := by
  have hg_lt : z % p25519 < p25519 := Nat.mod_lt z p25519_pos'
  have hp_pos : (0 : Int) < (p25519 : Int) := Int.natCast_pos.mpr p25519_pos'
  have hp0 : (0 : Int) ≤ (p25519 : Int) := Int.natCast_nonneg p25519
  have hinit : phi1 (p25519 : Int) ((z % p25519 : Nat) : Int) ≤ 946 * (p25519 : Int) := by
    have hscale (y : Int) (hy : phi1 1 y ≤ 946) :
        phi1 (p25519 : Int) (p25519 * y) ≤ 946 * p25519 := by
      have h := phi1_scale hp0 1 y
      rw [Int.mul_one] at h; rw [h, Int.mul_comm 946]; exact mulL hy hp0
    refine phi1_convex_max (u := (p25519 : Int) - ((z % p25519 : Nat) : Int))
      (v := ((z % p25519 : Nat) : Int)) (by omega) (by omega) (by omega)
      (x1 := (p25519 : Int)) (y1 := 0) (x2 := (p25519 : Int)) (y2 := (p25519 : Int))
      (by grind) (by grind) (by simpa using hscale 0 (by decide))
      (by simpa using hscale 1 (by decide))
  refine Or.inl ⟨0, Nat.le_refl 0, rfl, ?_⟩
  have := mulL (Int.le_of_lt p25519_lt_pow255') (by omega : (0 : Int) ≤ 946)
  simpa using Int.le_trans hinit this

private theorem gcd_p25519_nz (z : Nat) (hz : z % p25519 ≠ 0) :
    Int.gcd (p25519 : Int) ((z % p25519 : Nat) : Int) = 1 := by
  have hconv := divstep2_590_converges z hz
  generalize hN : safeGcdSteps590 = N at hconv
  rcases h : divstep2Iter N 1 (p25519 : Int) ((z % p25519 : Nat) : Int) with ⟨d, f, g, m⟩
  have ⟨hf590, hg590⟩ := hconv d f g m h
  have hgcd := divstep2_iter_gcd N 1 (p25519 : Int) ((z % p25519 : Nat) : Int) rfl
  rw [h] at hgcd; dsimp only at hgcd
  rw [← hgcd, hg590]
  rcases hf590 with rfl | rfl <;> decide

private theorem pow_ratio_34_27 (k : Nat) (hk : k ≤ 570) :
    (34 : Int) ^ k ≤ (2 : Int) ^ 190 * (27 : Int) ^ k := by
  have h30 : (34 : Int) ^ 30 ≤ (2 : Int) ^ 10 * (27 : Int) ^ 30 := by decide
  have h570 : (34 : Int) ^ 570 ≤ (2 : Int) ^ 190 * (27 : Int) ^ 570 := by
    have h := pow_le (pow_nonneg (by decide) 30) h30 19
    rwa [Int.mul_pow, ← Int.pow_mul, ← Int.pow_mul, ← Int.pow_mul] at h
  have hpad := pow_le (a := (27 : Int)) (b := 34) (by decide) (by decide) (570 - k)
  have h1 : (34 : Int) ^ k * (27 : Int) ^ (570 - k) ≤ (34 : Int) ^ 570 := by
    have := mulL hpad (pow_nonneg (by decide : (0 : Int) ≤ 34) k)
    rwa [← Int.pow_add, Nat.add_sub_of_le hk] at this
  have h2 := Int.le_trans h1 h570
  rw [show (27 : Int) ^ 570 = (27 : Int) ^ k * (27 : Int) ^ (570 - k) by
    rw [← Int.pow_add, Nat.add_sub_of_le hk], ← Int.mul_assoc] at h2
  exact Int.le_of_mul_le_mul_right h2 (pow_pos (by decide : (0 : Int) < 27) (570 - k))

private theorem linear_to_17_10 {k : Nat} {x : Int} (hk : k ≤ 570) (_hx : 0 ≤ x)
    (h : 634 * rQ ^ k * x ≤ 946 * rP ^ k * (2 : Int) ^ 255) :
    17 * (17 : Int) ^ k * x ≤ 3 * (15 * (10 : Int) ^ k * (2 : Int) ^ 448) := by
  have h1 := mulL h (pow_nonneg (by decide : (0 : Int) ≤ 17) (k + 1))
  have h2 : (17 : Int) ^ (k + 1) * (946 * rP ^ k * (2 : Int) ^ 255) =
      17 * 946 * ((10 : Int) ^ k * (34 : Int) ^ k) * (2 : Int) ^ 255 := by
    rw [Int.pow_succ, show (10 : Int) ^ k * (34 : Int) ^ k = (17 : Int) ^ k * rP ^ k by
      rw [← Int.mul_pow, ← Int.mul_pow]; rfl]
    grind
  have hratio := pow_ratio_34_27 k hk
  have hconst : (17 : Int) * 946 * (2 : Int) ^ 190 * (2 : Int) ^ 255 ≤
      634 * 45 * (2 : Int) ^ 448 := by
    have hsplit : (2 : Int) ^ 448 = (2 : Int) ^ 3 * ((2 : Int) ^ 190 * (2 : Int) ^ 255) := by
      rw [← Int.pow_add, ← Int.pow_add]
    rw [hsplit]
    have hsmall : (17 : Int) * 946 ≤ 634 * 45 * (2 : Int) ^ 3 := by decide
    have := mulR hsmall (Int.mul_nonneg (two_nn 190) (two_nn 255))
    grind
  have h4 := mulR (mulL (mulL hratio (pow_nonneg (by decide : (0 : Int) ≤ 10) k))
    (by decide : (0 : Int) ≤ 17 * 946)) (two_nn 255)
  have h5 := mulL hconst (Int.mul_nonneg (pow_nonneg (by decide : (0 : Int) ≤ 10) k) (rQ_nn k))
  have hLHS : 634 * rQ ^ k * (17 * (17 : Int) ^ k * x) =
      (17 : Int) ^ (k + 1) * (634 * rQ ^ k * x) := by
    rw [Int.pow_succ]; grind
  have hRHS : 634 * rQ ^ k * (3 * (15 * (10 : Int) ^ k * (2 : Int) ^ 448)) =
      (10 : Int) ^ k * rQ ^ k * (634 * 45 * (2 : Int) ^ 448) := by grind
  refine Int.le_of_mul_le_mul_left ?_
    (Int.mul_pos (by decide : (0 : Int) < 634) (pow_pos (by decide : (0 : Int) < rQ) k))
  rw [hLHS, hRHS]
  have hQeq : (27 : Int) ^ k = rQ ^ k := rfl
  rw [hQeq] at h4
  calc (17 : Int) ^ (k + 1) * (634 * rQ ^ k * x)
      ≤ (17 : Int) ^ (k + 1) * (946 * rP ^ k * (2 : Int) ^ 255) := h1
    _ = 17 * 946 * ((10 : Int) ^ k * (34 : Int) ^ k) * (2 : Int) ^ 255 := h2
    _ ≤ 17 * 946 * ((10 : Int) ^ k * ((2 : Int) ^ 190 * rQ ^ k)) * (2 : Int) ^ 255 := h4
    _ = (10 : Int) ^ k * rQ ^ k * (17 * 946 * (2 : Int) ^ 190 * (2 : Int) ^ 255) := by grind
    _ ≤ (10 : Int) ^ k * rQ ^ k * (634 * 45 * (2 : Int) ^ 448) := h5

private theorem inl_bounds {k m : Nat} {f g : Int} (hm : m ≤ k) (hk : k ≤ 570)
    (hgcd : Int.gcd f g = 1)
    (hphi : rQ ^ (k - m) * phi1 f ((2 : Int) ^ m * g) ≤ rP ^ (k - m) * (946 * (2 : Int) ^ 255)) :
    (17 : Int) ^ k * iabs f ≤ 15 * (10 : Int) ^ k * (2 : Int) ^ 448 ∧
    (17 : Int) ^ k * iabs g ≤ 15 * (10 : Int) ^ k * (2 : Int) ^ 448 := by
  have hge0f : 0 ≤ iabs f := by grind [iabs]
  have hge0g : 0 ≤ iabs g := by grind [iabs]
  by_cases hg0 : g = 0
  · subst hg0
    have hf1 : iabs f = 1 := by
      have : f.natAbs = 1 := by simpa [Int.gcd] using hgcd
      grind [iabs]
    have h1710 : (17 : Int) ^ k ≤ 15 * (10 : Int) ^ k * (2 : Int) ^ 448 := by
      have h1 := linear_to_17_10 hk (by omega : (0 : Int) ≤ 1) (by
        have hstep : (634 : Int) * rQ ^ k ≤ 946 * rP ^ k * (2 : Int) ^ 255 := by
          have h570 : rQ ^ 570 ≤ rP ^ 570 * (2 : Int) ^ 255 := by
            have h114 : rQ ^ 114 ≤ rP ^ 114 * (2 : Int) ^ 51 := by unfold rQ rP; decide
            have h5 := pow_le (pow_nonneg (by decide) 114) h114 5
            rwa [Int.mul_pow, ← Int.pow_mul, ← Int.pow_mul, ← Int.pow_mul] at h5
          have hpad := pow_le (a := rP) (b := rQ) (by decide) (by decide) (570 - k)
          have ha := mulL hpad (rQ_nn k)
          rw [← Int.pow_add, Nat.add_sub_of_le hk] at ha
          have hb := Int.le_trans ha h570
          rw [show rP ^ 570 = rP ^ k * rP ^ (570 - k) by
            rw [← Int.pow_add, Nat.add_sub_of_le hk]] at hb
          have hc : rQ ^ k ≤ rP ^ k * (2 : Int) ^ 255 :=
            Int.le_of_mul_le_mul_right (by grind) (pow_pos (by decide : (0 : Int) < rP) (570 - k))
          have hd := mulL hc (by decide : (0 : Int) ≤ 634)
          have he := mulR (by decide : (634 : Int) ≤ 946) (Int.mul_nonneg (rP_nn k) (two_nn 255))
          grind
        grind)
      have hpos : 0 ≤ (17 : Int) ^ k := pow_nonneg (by decide) k
      omega
    rw [hf1, show iabs 0 = 0 from rfl, Int.mul_one, Int.mul_zero]
    exact ⟨h1710,
      Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg (by decide) k)) (two_nn 448)⟩
  · have hg1 : 1 ≤ iabs g := by grind [iabs]
    have hlbG := lb_y f ((2 : Int) ^ m * g)
    rw [iabs_mul_nn (two_nn m)] at hlbG
    have hG_lin : 634 * rQ ^ k * iabs g ≤ 946 * rP ^ k * (2 : Int) ^ 255 := by
      have h1 := mulL hlbG (rQ_nn (k - m))
      have h2 := Int.le_trans h1 hphi
      have hQP := pow_le (a := rQ) (b := 2 * rP) (by decide) (by decide) m
      rw [Int.mul_pow] at hQP
      have h3 := mulL hQP (Int.mul_nonneg (by decide : (0 : Int) ≤
        857) (Int.mul_nonneg (rQ_nn (k - m)) hge0g))
      have h4 := mulL h2 (rP_nn m)
      rw [show rQ ^ k = rQ ^ (k - m) * rQ ^ m by rw [← Int.pow_add, Nat.sub_add_cancel hm],
        show rP ^ k = rP ^ (k - m) * rP ^ m by rw [← Int.pow_add, Nat.sub_add_cancel hm]]
      have h5 : 857 * (rQ ^ (k - m) * rQ ^ m) * iabs g ≤
          946 * (rP ^ (k - m) * rP ^ m) * (2 : Int) ^ 255 := by grind
      have h6 := mulR (by decide : (634 : Int) ≤ 857)
        (Int.mul_nonneg (Int.mul_nonneg (rQ_nn (k - m)) (rQ_nn m)) hge0g)
      grind
    have hgBound : (17 : Int) ^ k * iabs g ≤ 15 * (10 : Int) ^ k * (2 : Int) ^ 448 := by
      have h := linear_to_17_10 hk hge0g hG_lin
      have hnn := Int.mul_nonneg (pow_nonneg (by decide : (0 : Int) ≤ 17) k) hge0g
      have h17q : 17 * (17 : Int) ^ k * iabs g = 17 * ((17 : Int) ^ k * iabs g) := Int.mul_assoc ..
      rw [h17q] at h; omega
    have hmBound : 857 * (40 : Int) ^ m * rQ ^ (k - m) ≤ 946 * rP ^ k * (2 : Int) ^ 255 := by
      have h1 := mulL (Int.le_trans (mulL hg1 (Int.mul_nonneg (by decide : (0 : Int) ≤
        857) (two_nn m)))
        (by grind : 857 * (2 : Int) ^ m * iabs g ≤ phi1 f ((2 : Int) ^ m * g))) (rQ_nn (k - m))
      have h2 := mulL (Int.le_trans h1 hphi) (rP_nn m)
      rw [show (40 : Int) ^ m = (2 : Int) ^ m * rP ^ m by rw [← Int.mul_pow]; rfl,
        show rP ^ k = rP ^ (k - m) * rP ^ m by rw [← Int.pow_add, Nat.sub_add_cancel hm]]
      grind
    have hFbase : 634 * rQ ^ (k - m) * iabs f ≤ 946 * rP ^ (k - m) * (2 : Int) ^ 255 := by
      have h1 := mulL (lb_x f ((2 : Int) ^ m * g)) (rQ_nn (k - m))
      have h2 := Int.le_trans h1 hphi
      grind
    have hfPow13 : ((17 : Int) ^ k * iabs f) ^ 13 ≤ (15 * (10 : Int) ^ k * (2 : Int) ^ 448) ^ 13 :=
      by
      have hA :=
        pow_le (Int.mul_nonneg (Int.mul_nonneg (by decide) (rQ_nn (k - m))) hge0f) hFbase 13
      have hB :=
        pow_le (Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg (by decide) m)) (rQ_nn (k -
        m)))
        hmBound 10
      have hAB := Int.mul_le_mul hA hB
        (pow_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg (by decide) m)) (rQ_nn
          (k - m))) 10)
        (pow_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) (rP_nn (k - m))) (two_nn 255)) 13)
      have hM : (rQ ^ 23) ^ m ≤ ((40 : Int) ^ 10 * rP ^ 13) ^ m :=
        pow_le (pow_nonneg (by decide) 23) (by unfold rQ rP; decide) m
      have hK : ((17 : Int) ^ 13 * rP ^ 23) ^ k ≤ ((10 : Int) ^ 13 * rQ ^ 23) ^ k :=
        pow_le (Int.mul_nonneg (by decide) (rP_nn 23)) (by unfold rP rQ; decide) k
      have hC : (946 : Int) ^ 23 * (2 : Int) ^ 41 ≤ (15 : Int) ^ 13 * (634 : Int) ^ 13 *
        (857 : Int) ^ 10 := by
        decide
      have hQsplit : rQ ^ (23 * k) = (rQ ^ (k - m)) ^ 23 * (rQ ^ 23) ^ m := by
        rw [← Int.pow_mul, ← Int.pow_mul, ← Int.pow_add]; congr 1; omega
      have hPsplit : rP ^ (23 * k) = (rP ^ (k - m)) ^ 13 * rP ^ (10 * k) * (rP ^ 13) ^ m := by
        rw [← Int.pow_mul, ← Int.pow_mul, ← Int.pow_add, ← Int.pow_add]; congr 1; omega
      have h17k : ((17 : Int) ^ k * iabs f) ^ 13 = ((17 : Int) ^ 13) ^ k * (iabs f) ^ 13 := by
        rw [Int.mul_pow, ← Int.pow_mul, ← Int.pow_mul, Nat.mul_comm]
      have h2_split : ((2 : Int) ^ 255) ^ 23 = (2 : Int) ^ 41 * ((2 : Int) ^ 448) ^ 13 := by
        rw [← Int.pow_mul, ← Int.pow_mul, ← Int.pow_add]
      have h10k : (15 * (10 : Int) ^ k * (2 : Int) ^ 448) ^ 13 =
          (15 : Int) ^ 13 * ((10 : Int) ^ 13) ^ k * ((2 : Int) ^ 448) ^ 13 := by
        rw [Int.mul_pow, Int.mul_pow, ← Int.pow_mul, Nat.mul_comm k 13, Int.pow_mul]
      refine Int.le_of_mul_le_mul_left ?_
        (Int.mul_pos (by decide : (0 : Int) < (634 : Int) ^ 13 * (857 : Int) ^ 10)
          (Int.mul_pos (pow_pos (by decide : (0 : Int) < rQ) (23 * k))
            (pow_pos (by decide : (0 : Int) < rP) (13 * m))))
      have hStep1 : (634 : Int) ^ 13 * (857 : Int) ^ 10 * rQ ^ (23 * k) * (iabs f) ^ 13 ≤
          (946 : Int) ^ 23 * rP ^ (23 * k) * ((2 : Int) ^ 255) ^ 23 := by
        rw [hQsplit, hPsplit]
        have hM' := mulL hM (Int.mul_nonneg (by decide : (0 : Int) ≤ (634 : Int) ^ 13 *
          (857 : Int) ^ 10)
          (Int.mul_nonneg (pow_nonneg (rQ_nn (k - m)) 23) (pow_nonneg hge0f 13)))
        have hLHS_eq : (634 * rQ ^ (k - m) * iabs f) ^ 13 * (857 * (40 : Int) ^ m *
          rQ ^ (k - m)) ^ 10 =
            (634 : Int) ^ 13 * (857 : Int) ^ 10 * (rQ ^ (k - m)) ^ 23 * ((40 : Int) ^ 10) ^ m *
              (iabs f) ^ 13 := by
          simp only [Int.mul_pow]
          rw [show (rQ ^ (k - m)) ^ 23 = (rQ ^ (k - m)) ^ 13 * (rQ ^ (k - m)) ^ 10 by
            rw [← Int.pow_add],
            show ((40 : Int) ^ 10) ^ m = ((40 : Int) ^ m) ^ 10 by
              rw [← Int.pow_mul, ← Int.pow_mul, Nat.mul_comm]]
          grind
        have hRHS_eq : (946 * rP ^ (k - m) * (2 : Int) ^ 255) ^ 13 * (946 * rP ^ k *
          (2 : Int) ^ 255) ^ 10 =
            (946 : Int) ^ 23 * ((rP ^ (k - m)) ^ 13 * rP ^ (10 * k)) * ((2 : Int) ^ 255) ^ 23 := by
          simp only [Int.mul_pow]
          rw [show (946 : Int) ^ 23 = (946 : Int) ^ 13 * (946 : Int) ^ 10 by decide,
            show ((2 : Int) ^ 255) ^ 23 = ((2 : Int) ^ 255) ^ 13 * ((2 : Int) ^ 255) ^ 10 by
              rw [← Int.pow_add],
            show rP ^ (10 * k) = (rP ^ k) ^ 10 by rw [← Int.pow_mul, Nat.mul_comm]]
          grind
        rw [hLHS_eq, hRHS_eq] at hAB
        have hAB' := mulR hAB (pow_nonneg (rP_nn 13) m)
        rw [Int.mul_pow] at hM'
        grind
      have hStep2 := mulL hStep1 (pow_nonneg (by decide : (0 : Int) ≤ (17 : Int) ^ 13) k)
      have hStep3 := mulL hK (Int.mul_nonneg (by decide : (0 : Int) ≤ (946 : Int) ^ 23)
        (pow_nonneg (two_nn 255) 23))
      have hStep4 := mulR hC (Int.mul_nonneg (pow_nonneg (by decide : (0 : Int) ≤ (10 : Int) ^ 13 *
        rQ ^ 23) k)
        (pow_nonneg (two_nn 448) 13))
      rw [h17k, h10k]
      rw [Int.mul_pow, Int.mul_pow, ← @Int.pow_mul rP 23 k, ← @Int.pow_mul rQ 23 k] at hStep3
      rw [Int.mul_pow, ← @Int.pow_mul rQ 23 k] at hStep4
      have hComb : ((17 : Int) ^ 13) ^ k * ((634 : Int) ^ 13 * (857 : Int) ^ 10 * rQ ^ (23 * k) *
        (iabs f) ^ 13) ≤
          (634 : Int) ^ 13 * (857 : Int) ^ 10 * rQ ^ (23 * k) *
            ((15 : Int) ^ 13 * ((10 : Int) ^ 13) ^ k * ((2 : Int) ^ 448) ^ 13) := by
        have h3a : (946 : Int) ^ 23 * ((2 : Int) ^ 255) ^ 23 * (((17 : Int) ^ 13) ^ k * rP ^ (23 *
          k)) =
            ((17 : Int) ^ 13) ^ k * ((946 : Int) ^ 23 * rP ^ (23 * k) * ((2 : Int) ^ 255) ^ 23) :=
              by grind
        have h3b : (946 : Int) ^ 23 * ((2 : Int) ^ 255) ^ 23 * (((10 : Int) ^ 13) ^ k * rQ ^ (23 *
          k)) =
            (946 : Int) ^ 23 * (2 : Int) ^ 41 * (((10 : Int) ^ 13) ^ k * rQ ^ (23 * k) *
              ((2 : Int) ^ 448) ^ 13) := by
          rw [h2_split]; grind
        rw [h3a, h3b] at hStep3
        have h4a : (15 : Int) ^ 13 * (634 : Int) ^ 13 * (857 : Int) ^ 10 *
              (((10 : Int) ^ 13) ^ k * rQ ^ (23 * k) * ((2 : Int) ^ 448) ^ 13) =
            (634 : Int) ^ 13 * (857 : Int) ^ 10 * rQ ^ (23 * k) *
              ((15 : Int) ^ 13 * ((10 : Int) ^ 13) ^ k * ((2 : Int) ^ 448) ^ 13) := by grind
        rw [h4a] at hStep4
        exact Int.le_trans hStep2 (Int.le_trans hStep3 hStep4)
      have hR := mulR hComb (pow_nonneg (by decide : (0 : Int) ≤ rP) (13 * m))
      grind
    exact ⟨le_of_pow13_le (Int.mul_nonneg (pow_nonneg (by decide) k) hge0f)
      (Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg (by decide) k)) (two_nn 448)) hfPow13,
      hgBound⟩

private theorem divstep2_iter_17_10_bound (z : Nat) (hz : z % p25519 ≠ 0) :
    ∀ k, k ≤ 570 →
      let (_, fk, gk, _) := divstep2Iter k 1 (p25519 : Int) ((z % p25519 : Nat) : Int)
      (17 : Int) ^ k * iabs fk ≤ 15 * (10 : Int) ^ k * (2 : Int) ^ 448 ∧
      (17 : Int) ^ k * iabs gk ≤ 15 * (10 : Int) ^ k * (2 : Int) ^ 448 := by
  have hgcd0 := gcd_p25519_nz z hz
  intro k
  induction k with
  | zero =>
    intro _
    simp only [divstep2Iter, Int.pow_zero, Int.one_mul, Int.mul_one]
    have hg_lt : z % p25519 < p25519 := Nat.mod_lt z p25519_pos'
    have hp := p25519_lt_pow255'
    have hp0 := p25519_pos'
    have h448 : (2 : Int) ^ 255 ≤ (2 : Int) ^ 448 := by
      have h1 : (1 : Int) ≤ (2 : Int) ^ 193 := by decide
      have h2 := mulL h1 (two_nn 255)
      rw [← Int.pow_add] at h2; omega
    grind [iabs]
  | succ k ih =>
    intro hk
    have hdb := divstep2_iter_bound (k + 1) (946 * (2 : Int) ^ 255) 1 (p25519 : Int)
      ((z % p25519 : Nat) : Int) rfl (init_divstepBound z)
    have hgcd := divstep2_iter_gcd (k + 1) 1 (p25519 : Int) ((z % p25519 : Nat) : Int) rfl
    have hinvk := divstep2_iter_invariant k 1 (p25519 : Int) ((z % p25519 : Nat) : Int) rfl
    rcases hprev : divstep2Iter k 1 (p25519 : Int) ((z % p25519 : Nat) : Int) with ⟨dk, fk, gk, mk⟩
    rcases hcur : divstep2Iter (k + 1) 1 (p25519 : Int) ((z % p25519 : Nat) : Int) with
      ⟨d1, f1, g1, m1⟩
    rw [hprev] at ih hinvk
    rw [hcur] at hdb hgcd
    dsimp only at ih hinvk hdb hgcd ⊢
    rcases ih (by omega) with ⟨hfPrev, hgPrev⟩
    rcases hdb with ⟨m, hm, _, hphi⟩ | ⟨n, hn, hd1, hphi0, _⟩
    · exact inl_bounds hm hk (hgcd.trans hgcd0) hphi
    · have hFl : 634 * rQ ^ (k + 1) * iabs f1 ≤ 946 * rP ^ (k + 1) * (2 : Int) ^ 255 := by
        have h1 := mulL (lb_x ((2 : Int) ^ n * f1) g1) (rQ_nn (k + 1 + n))
        rw [iabs_mul_nn (two_nn n)] at h1
        have h2 := Int.le_trans h1 hphi0
        rw [Int.pow_add rQ, Int.pow_add rP] at h2
        have hPQ := pow_le (a := rP) (b := rQ) (by decide) (by decide) n
        have h3 := mulL hPQ (Int.mul_nonneg (two_nn n)
          (Int.mul_nonneg (rP_nn (k + 1)) (by decide : (0 : Int) ≤ 946 * (2 : Int) ^ 255)))
        have h2a : (2 : Int) ^ n * rQ ^ n * (634 * rQ ^ (k + 1) * iabs f1) ≤
            (2 : Int) ^ n * (rP ^ (k + 1) * rP ^ n) * (946 * (2 : Int) ^ 255) := by
          have hL : (2 : Int) ^ n * rQ ^ n * (634 * rQ ^ (k + 1) * iabs f1) =
              rQ ^ (k + 1) * rQ ^ n * (634 * ((2 : Int) ^ n * iabs f1)) := by grind
          rw [hL]; exact h2
        have h2b : (2 : Int) ^ n * (rP ^ (k + 1) * rP ^ n) * (946 * (2 : Int) ^ 255) ≤
            (2 : Int) ^ n * rQ ^ n * (946 * rP ^ (k + 1) * (2 : Int) ^ 255) := by
          have hL : (2 : Int) ^ n * (rP ^ (k + 1) * rP ^ n) * (946 * (2 : Int) ^ 255) =
              (2 : Int) ^ n * (rP ^ (k + 1) * (946 * (2 : Int) ^ 255)) * rP ^ n := by grind
          have hR : (2 : Int) ^ n * rQ ^ n * (946 * rP ^ (k + 1) * (2 : Int) ^ 255) =
              (2 : Int) ^ n * (rP ^ (k + 1) * (946 * (2 : Int) ^ 255)) * rQ ^ n := by grind
          rw [hL, hR]; exact h3
        exact Int.le_of_mul_le_mul_left (Int.le_trans h2a h2b)
          (Int.mul_pos (two_pos n) (pow_pos (by decide : (0 : Int) < rQ) n))
      have hf17 := linear_to_17_10 hk (by grind [iabs]) hFl
      have hf1 : (17 : Int) ^ (k + 1) * iabs f1 ≤ 15 * (10 : Int) ^ (k + 1) * (2 : Int) ^ 448 := by
        have hnn : 0 ≤ (17 : Int) ^ (k + 1) * iabs f1 :=
          Int.mul_nonneg (pow_nonneg (by decide : (0 : Int) ≤ 17) (k + 1)) (by grind [iabs])
        have h17q : 17 * (17 : Int) ^ (k + 1) * iabs f1 = 17 * ((17 : Int) ^ (k + 1) * iabs f1) :=
          Int.mul_assoc ..
        rw [h17q] at hf17; omega
      have hStepEq : (d1, f1, g1) = divstep2Spec dk fk gk := by
        simp only [divstep2Iter, hprev] at hcur
        rcases hs : divstep2Spec dk fk gk with ⟨ds, fs, gs⟩
        rw [hs] at hcur; cases hcur; rfl
      have hStepG : 2 * iabs g1 ≤ iabs gk + iabs fk := by
        have hfkOdd : fk % 2 = 1 := hinvk.1
        unfold divstep2Spec at hStepEq
        split at hStepEq
        · rename_i hcond
          cases hStepEq
          have h2e : 2 * ((gk - fk) / 2) = gk - fk := by omega
          grind [iabs]
        · cases hStepEq
          by_cases hgm : gk % 2 = 1
          · simp only [hgm, Int.one_mul]
            have h2e : 2 * ((gk + fk) / 2) = gk + fk := by omega
            grind [iabs]
          · have hg0 : gk % 2 = 0 := by omega
            simp only [hg0, Int.zero_mul, Int.add_zero]
            have h2e : 2 * (gk / 2) = gk := by omega
            grind [iabs]
      have hg1 : (17 : Int) ^ (k + 1) * iabs g1 ≤ 15 * (10 : Int) ^ (k + 1) * (2 : Int) ^ 448 := by
        have hSmall : 17 * (17 : Int) ^ k * iabs f1 ≤ 3 * (15 * (10 : Int) ^ k *
          (2 : Int) ^ 448) := by
          have h10 : 10 * (3 * (15 * (10 : Int) ^ k * (2 : Int) ^ 448)) =
              3 * (15 * (10 : Int) ^ (k + 1) * (2 : Int) ^ 448) := by rw [Int.pow_succ]; grind
          have h17 : 17 * (17 : Int) ^ k = (17 : Int) ^ (k + 1) := by rw [Int.pow_succ]; grind
          have hle1017 : 10 * (17 * (17 : Int) ^ k * iabs f1) ≤ 17 * (17 : Int) ^ (k + 1) *
            iabs f1 := by
            have h0 : 0 ≤ (17 : Int) ^ (k + 1) * iabs f1 :=
              Int.mul_nonneg (pow_nonneg (by decide : (0 : Int) ≤ 17) (k + 1)) (by grind [iabs])
            have := mulR (by decide : (10 : Int) ≤ 17) h0
            rw [h17]
            have hA : 17 * (17 : Int) ^ (k + 1) * iabs f1 = 17 * ((17 : Int) ^ (k + 1) * iabs f1) :=
              Int.mul_assoc ..
            rw [hA]; exact this
          refine Int.le_of_mul_le_mul_left (a := 10) ?_ (by omega)
          rw [h10]; exact Int.le_trans hle1017 hf17
        have hEither : f1 = gk ∨ f1 = fk := by
          unfold divstep2Spec at hStepEq
          split at hStepEq <;> (cases hStepEq; simp)
        have hSum : 17 * (17 : Int) ^ k * (iabs gk + iabs fk) ≤
            20 * (15 * (10 : Int) ^ k * (2 : Int) ^ 448) := by
          rcases hEither with rfl | rfl <;> grind
        have h17s : (17 : Int) ^ (k + 1) = 17 * (17 : Int) ^ k := by rw [Int.pow_succ]; grind
        have h10s : (10 : Int) ^ (k + 1) = 10 * (10 : Int) ^ k := by rw [Int.pow_succ]; grind
        rw [h17s, h10s]
        have hmul := mulL hStepG
          (Int.mul_nonneg (by decide : (0 : Int) ≤ 17) (pow_nonneg (by decide : (0 : Int) ≤ 17) k))
        have hmul2 : 2 * (17 * (17 : Int) ^ k * iabs g1) = 17 * (17 : Int) ^ k * (2 * iabs g1) :=
          by grind
        have h20 : 20 * (15 * (10 : Int) ^ k * (2 : Int) ^ 448) =
            2 * (15 * (10 * (10 : Int) ^ k) * (2 : Int) ^ 448) := by grind
        omega
      exact ⟨hf1, hg1⟩

private theorem two_pow_le_two_pow {a b : Nat} (h : a ≤ b) : (2 : Int) ^ a ≤ (2 : Int) ^ b := by
  have hpos : (1 : Int) ≤ (2 : Int) ^ (b - a) := two_pos (b - a)
  have hmul := mulR hpos (two_nn a)
  rw [Int.one_mul, ← Int.pow_add, Nat.sub_add_cancel h] at hmul
  exact hmul

private theorem two_pow_lt_two_pow {a b : Nat} (h : a < b) : (2 : Int) ^ a < (2 : Int) ^ b := by
  have h1 : (2 : Int) ^ (a + 1) ≤ (2 : Int) ^ b := two_pow_le_two_pow h
  rw [Int.pow_succ] at h1
  have := two_pos a
  omega

private theorem two_pow_add_eq (a b c : Nat) (h : a + b = c) :
    (2 : Int) ^ c = (2 : Int) ^ a * (2 : Int) ^ b := by
  subst h; exact Int.pow_add 2 a b

private theorem pow_10_17_300 : (10 : Int) ^ 300 * (2 : Int) ^ 229 < (17 : Int) ^ 300 := by
  have h200 : (10 : Int) ^ 200 * (2 : Int) ^ 153 < (17 : Int) ^ 200 := by decide
  have h100 : (10 : Int) ^ 100 * (2 : Int) ^ 76 < (17 : Int) ^ 100 := by decide
  have hmul := Int.mul_lt_mul_of_pos_right h200 (pow_pos (by decide : (0 : Int) < 17) 100)
  have hmul2 := Int.mul_lt_mul_of_pos_left h100
    (Int.mul_pos (pow_pos (by decide : (0 : Int) < 10) 200) (two_pos 153))
  have h1 := Int.lt_trans hmul2 hmul
  rw [show (10 : Int) ^ 300 = (10 : Int) ^ 200 * (10 : Int) ^ 100 by rw [← Int.pow_add],
    show (2 : Int) ^ 229 = (2 : Int) ^ 153 * (2 : Int) ^ 76 by rw [← Int.pow_add],
    show (17 : Int) ^ 300 = (17 : Int) ^ 200 * (17 : Int) ^ 100 by rw [← Int.pow_add]]
  grind

public section

/-- **3-Core SafeGCD Uniform Limb-Fit Theorem (Pre- and Post-Round):**
For every nonzero `z % p25519`, round `i < 19`, and step index `m` with `i ≤ m ≤ 19`, both
`f_{30m}` and `g_{30m}` fit strictly in `min ((19 - i) / 2 + 2) 8 + 1` signed 32-bit limbs. -/
theorem divstep2Iter_3core_fits_at (z : Nat) (hz : z % p25519 ≠ 0) (i m : Nat)
    (hi : i < 19) (hlo : i ≤ m) (hhi : m ≤ 19) :
    let rem := 19 - i
    let n := min (rem / 2 + 2) 8
    let (_, fk, gk, _) := divstep2Iter (30 * m) 1 (p25519 : Int) ((z % p25519 : Nat) : Int)
    (-(2 ^ (32 * n + 31) : Int) ≤ fk ∧ fk < (2 ^ (32 * n + 31) : Int)) ∧
    (-(2 ^ (32 * n + 31) : Int) ≤ gk ∧ gk < (2 ^ (32 * n + 31) : Int)) := by
  dsimp only
  generalize hKeq : 30 * m = K
  rcases h : divstep2Iter K 1 (p25519 : Int) ((z % p25519 : Nat) : Int) with ⟨dk, fk, gk, mk⟩
  dsimp only
  let B : Nat := 32 * min ((19 - i) / 2 + 2) 8 + 31
  change (-(2 ^ B : Int) ≤ fk ∧ fk < (2 ^ B : Int)) ∧ (-(2 ^ B : Int) ≤ gk ∧ gk < (2 ^ B : Int))
  by_cases hi10 : i < 10
  · have hB : 255 ≤ B := by dsimp only [B]; omega
    have hbd := divstep2Iter_bounds3 K 1 (p25519 : Int) ((z % p25519 : Nat) : Int) rfl
      ⟨by have := p25519_pos'; omega, p25519_lt_pow255'⟩
      ⟨by omega, Int.lt_trans (Int.ofNat_lt.mpr (Nat.mod_lt z p25519_pos')) p25519_lt_pow255'⟩
    rw [h] at hbd
    have hpow : (2 : Int) ^ 255 ≤ (2 : Int) ^ B := two_pow_le_two_pow hB
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · have hm10 : 10 ≤ m := by omega
    have h17 := divstep2_iter_17_10_bound z hz K (by omega)
    rw [h] at h17; dsimp only at h17
    rw [← hKeq] at h17
    have h30 : (10 : Int) ^ 30 * (2 : Int) ^ 22 < (17 : Int) ^ 30 := by decide
    have hRest : (10 : Int) ^ (30 * (m - 10)) * (2 : Int) ^ (22 * (m - 10)) ≤
        (17 : Int) ^ (30 * (m - 10)) := by
      have hp := pow_le (Int.mul_nonneg (pow_nonneg (by decide) 30) (two_nn 22))
        (Int.le_of_lt h30) (m - 10)
      rwa [Int.mul_pow, ← Int.pow_mul, ← Int.pow_mul, ← Int.pow_mul] at hp
    have hmPow : (10 : Int) ^ (30 * m) * (2 : Int) ^ (229 + 22 * (m - 10)) ≤ (17 : Int) ^ (30 *
      m) := by
      have h10s : (10 : Int) ^ (30 * m) = (10 : Int) ^ 300 * (10 : Int) ^ (30 * (m - 10)) := by
        rw [← Int.pow_add]; congr 1; omega
      have h17s : (17 : Int) ^ (30 * m) = (17 : Int) ^ 300 * (17 : Int) ^ (30 * (m - 10)) := by
        rw [← Int.pow_add]; congr 1; omega
      have h2s : (2 : Int) ^ (229 + 22 * (m - 10)) = (2 : Int) ^ 229 * (2 : Int) ^ (22 *
        (m - 10)) :=
        Int.pow_add ..
      rw [h10s, h17s, h2s]
      have ha := Int.mul_le_mul (Int.le_of_lt pow_10_17_300) hRest
        (Int.mul_nonneg (pow_nonneg (by decide) _) (two_nn _))
        (pow_nonneg (by decide) 300)
      grind
    have hexp : 452 - (229 + 22 * (m - 10)) ≤ B := by dsimp only [B]; omega
    have hlim : 15 * (10 : Int) ^ (30 * m) * (2 : Int) ^ 448 <
        (17 : Int) ^ (30 * m) * (2 : Int) ^ B := by
      have h15_16 : (15 : Int) * (10 : Int) ^ (30 * m) * (2 : Int) ^ 448 <
          (2 : Int) ^ 4 * (10 : Int) ^ (30 * m) * (2 : Int) ^ 448 := by
        have hpos : 0 < (10 : Int) ^ (30 * m) * (2 : Int) ^ 448 :=
          Int.mul_pos (pow_pos (by decide) _) (two_pos 448)
        have : (15 : Int) < (2 : Int) ^ 4 := by decide
        have := Int.mul_lt_mul_of_pos_right this hpos
        grind
      have h452 : (2 : Int) ^ 4 * (2 : Int) ^ 448 = (2 : Int) ^ 452 :=
        (two_pow_add_eq 4 448 452 rfl).symm
      have hsplit : (2 : Int) ^ 452 =
          (2 : Int) ^ (229 + 22 * (m - 10)) * (2 : Int) ^ (452 - (229 + 22 * (m - 10))) :=
        two_pow_add_eq (229 + 22 * (m - 10)) (452 - (229 + 22 * (m - 10))) 452 (by omega)
      have hle2 : (2 : Int) ^ (452 - (229 + 22 * (m - 10))) ≤ (2 : Int) ^ B :=
        two_pow_le_two_pow hexp
      have h1 := mulR hmPow (two_nn (452 - (229 + 22 * (m - 10))))
      have h2 := mulL hle2 (pow_nonneg (by decide : (0 : Int) ≤ 17) (30 * m))
      have hL : (2 : Int) ^ 4 * (10 : Int) ^ (30 * m) * (2 : Int) ^ 448 =
          ((10 : Int) ^ (30 * m) * (2 : Int) ^ (229 + 22 * (m - 10))) *
            (2 : Int) ^ (452 - (229 + 22 * (m - 10))) := by
        rw [show (2 : Int) ^ 4 * (10 : Int) ^ (30 * m) * (2 : Int) ^ 448 =
          (10 : Int) ^ (30 * m) * ((2 : Int) ^ 4 * (2 : Int) ^ 448) by grind, h452, hsplit]
        exact (Int.mul_assoc ..).symm
      exact Int.lt_of_lt_of_le h15_16 (by rw [hL]; exact Int.le_trans h1 h2)
    have hFlt : iabs fk < (2 : Int) ^ B :=
      Int.lt_of_mul_lt_mul_left (Int.lt_of_le_of_lt h17.1 hlim)
        (pow_nonneg (by decide : (0 : Int) ≤ 17) (30 * m))
    have hGlt : iabs gk < (2 : Int) ^ B :=
      Int.lt_of_mul_lt_mul_left (Int.lt_of_le_of_lt h17.2 hlim)
        (pow_nonneg (by decide : (0 : Int) ≤ 17) (30 * m))
    exact ⟨by grind [iabs], by grind [iabs]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
