/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SafeGcdConvergence

/-!
# Progressive Limb-Shrinking Bounds for 4-Core SafeGCD (`X25519_4Bio.SafeGcdBounds`)

Proves that at every round `r ∈ 0..19` of Core 1's progressive limb-shrinking SafeGCD
(`n_u(r) = min 8 ((19 - r) / 2 + 2)`), when `z % p25519 ≠ 0`, both the input and output
`(f, g)` strictly fit in `n_u(r) + 1` signed 32-bit limbs (`|f|, |g| < 2^(32 * n_u(r) + 31)`),
and when `z % p25519 = 0`, `g_k = 0` and the matrix entry `v_k = 0` for all `k` (hence `d_k = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

/-! ## 1. Unconditional `2^255` Bound & Zero-Input Degenerate Case -/

@[expose] public section

/-- Core 1's progressive limb count `n_u` for SafeGCD round `r ∈ 0..19` (`rem = 19 - r`). -/
def sgNu (r : Nat) : Nat :=
  if r = 19 then 2 else min 8 ((19 - r) / 2 + 2)

/-- Step count completed before SafeGCD round `r ∈ 0..20`
    (`30 * r` for `r ≤ 19`, `590` for `r = 20`). -/
def sgRoundSteps (r : Nat) : Nat :=
  if r ≤ 19 then 30 * r else 590

/-- Single `divstep2Spec` step preserves `|f| < B ∧ |g| < B` for any `B > 0`. -/
theorem divstep2Spec_abs_lt {B d f g : Int} (hf : -B < f ∧ f < B) (hg : -B < g ∧ g < B) :
    let (_, f', g') := divstep2Spec d f g
    (-B < f' ∧ f' < B) ∧ (-B < g' ∧ g' < B) := by
  unfold divstep2Spec
  by_cases h : 0 < d ∧ g % 2 = 1
  · simp only [h, and_self, ↓reduceIte]
    exact ⟨hg, by omega, by omega⟩
  · simp only [h, ↓reduceIte]
    rcases (by omega : g % 2 = 0 ∨ g % 2 = 1) with h0 | h1
    · rw [h0, Int.zero_mul, Int.add_zero]; exact ⟨hf, by omega, by omega⟩
    · rw [h1, Int.one_mul]; exact ⟨hf, by omega, by omega⟩

/-- For all `k`, `(f_k, g_k)` strictly satisfy `-2^255 < f_k, g_k < 2^255`. -/
theorem divstep2Iter_abs_lt_255 (k : Nat) (z : Nat) :
    let (_, fk, gk, _) := divstep2Iter k 1 (p25519 : Int) ((z % p25519 : Nat) : Int)
    (-(2 : Int) ^ 255 < fk ∧ fk < (2 : Int) ^ 255) ∧
    (-(2 : Int) ^ 255 < gk ∧ gk < (2 : Int) ^ 255) := by
  have hp : (p25519 : Int) < (2 : Int) ^ 255 := by
    have hlt : p25519 < 2 ^ 255 := by unfold p25519; omega
    exact_mod_cast hlt
  have hpPos : 0 < p25519 := by unfold p25519; omega
  have hzLt : ((z % p25519 : Nat) : Int) < (p25519 : Int) :=
    Int.ofNat_lt.mpr (Nat.mod_lt z hpPos)
  induction k with
  | zero =>
    simp only [divstep2Iter]
    exact ⟨⟨by omega, hp⟩, ⟨by omega, by omega⟩⟩
  | succ k ih =>
    rcases h : divstep2Iter k 1 (p25519 : Int) ((z % p25519 : Nat) : Int) with ⟨dk, fk, gk, mk⟩
    rw [h] at ih
    simp only [divstep2Iter, h]
    exact divstep2Spec_abs_lt ih.1 ih.2

/-- When `g_0 = 0` (`z % p25519 = 0`), `g_k = 0` and `mat.v = 0, mat.q = 0` for all `k`. -/
theorem divstep2Iter_zero_g (k : Nat) (d0 f0 : Int) :
    let (_, fk, gk, mat) := divstep2Iter k d0 f0 0
    fk = f0 ∧ gk = 0 ∧ mat.v = 0 ∧ mat.q = 0 := by
  induction k with
  | zero => simp [divstep2Iter, DivstepMat.id]
  | succ k ih =>
    rcases h : divstep2Iter k d0 f0 0 with ⟨dk, fk, gk, ⟨u, v, q, r⟩⟩
    rw [h] at ih
    rcases ih with ⟨rfl, rfl, rfl, rfl⟩
    simp only [divstep2Iter, h, divstep2Spec, divstep2MatStep, DivstepMat.mul]
    simp

end

/-! ## 2. Self-Contained 15-Facet Convex Polygon Norm with Branch-2 `n`-Cap -/

private def rP' : Int := 20
private def rQ' : Int := 27

private def facets' : List (Int × Int) :=
  [(106, -923), (244, -991), (332, -1000), (418, -955), (465, -902),
   (569, -724), (621, -589), (658, -432), (681, -245), (605, 156),
   (582, 247), (507, 396), (407, 539), (266, 678), (166, 754)]

private def iabs' (x : Int) : Int := if x < 0 then -x else x

private theorem mulL' {a b c : Int} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Int.mul_le_mul_of_nonneg_left h hc

private theorem mulR' {a b c : Int} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Int.mul_le_mul_of_nonneg_right h hc

private theorem pow_pos' {a : Int} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => by simp
  | n + 1 => Int.pow_succ .. ▸ Int.mul_pos (pow_pos' ha n) ha

private theorem pow_nonneg' {a : Int} (ha : 0 ≤ a) : ∀ n : Nat, 0 ≤ a ^ n
  | 0 => by simp
  | n + 1 => Int.pow_succ .. ▸ Int.mul_nonneg (pow_nonneg' ha n) ha

private theorem pow_le' {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Int.pow_succ, Int.pow_succ]
    exact Int.mul_le_mul (pow_le' ha hab n) hab ha (pow_nonneg' (by omega) n)

private theorem rQ'_nn (n : Nat) : 0 ≤ rQ' ^ n := pow_nonneg' (by decide) n
private theorem rP'_nn (n : Nat) : 0 ≤ rP' ^ n := pow_nonneg' (by decide) n
private theorem two_pos' (n : Nat) : (0 : Int) < 2 ^ n := pow_pos' (by omega) n
private theorem two_nn' (n : Nat) : (0 : Int) ≤ 2 ^ n := pow_nonneg' (by omega) n

private theorem iabs'_mul_nn {c : Int} (hc : 0 ≤ c) (x : Int) : iabs' (c * x) = c * iabs' x := by
  unfold iabs'
  by_cases hx : x < 0
  · by_cases hc0 : c = 0
    · subst hc0; simp
    · have := Int.mul_neg_of_pos_of_neg (by omega : 0 < c) hx; grind
  · have := Int.mul_nonneg hc (by omega : 0 ≤ x); grind

private def phi1Aux' : List (Int × Int) → Int → Int → Int
  | [], _, _ => 0
  | (a, b) :: rest, x, y => max (iabs' (a * x + b * y)) (phi1Aux' rest x y)

private def phi1' (x y : Int) : Int := phi1Aux' facets' x y

private theorem phi1Aux'_nn : ∀ (fs : List (Int × Int)) (x y : Int), 0 ≤ phi1Aux' fs x y
  | [], _, _ => Int.le_refl 0
  | (_, _) :: _, _, _ => Int.le_trans (by grind [iabs']) (Int.le_max_left _ _)

private theorem phi1'_nn (x y : Int) : 0 ≤ phi1' x y := phi1Aux'_nn facets' x y

private theorem phi1Aux'_le_iff : ∀ (fs : List (Int × Int)) (x y B : Int),
    phi1Aux' fs x y ≤ B ↔ 0 ≤ B ∧ ∀ ab ∈ fs, iabs' (ab.1 * x + ab.2 * y) ≤ B
  | [], _, _, B => by simp [phi1Aux']
  | (a, b) :: rest, x, y, B => by
    simp only [phi1Aux', List.mem_cons, forall_eq_or_imp, Int.max_le, phi1Aux'_le_iff rest x y B]
    grind

private theorem mem_le_phi1Aux' {fs : List (Int × Int)} {ab : Int × Int}
    (h : ab ∈ fs) (x y : Int) : iabs' (ab.1 * x + ab.2 * y) ≤ phi1Aux' fs x y :=
  ((phi1Aux'_le_iff fs x y _).mp (Int.le_refl _)).2 ab h

private theorem phi1'_add (x1 y1 x2 y2 : Int) :
    phi1' (x1 + x2) (y1 + y2) ≤ phi1' x1 y1 + phi1' x2 y2 := by
  unfold phi1'; rw [phi1Aux'_le_iff]
  refine ⟨Int.add_nonneg (phi1Aux'_nn _ _ _) (phi1Aux'_nn _ _ _), fun ab hab => ?_⟩
  have := mem_le_phi1Aux' hab x1 y1; have := mem_le_phi1Aux' hab x2 y2; grind [iabs']

private theorem phi1Aux'_scale {c : Int} (hc : 0 ≤ c) :
    ∀ (fs : List (Int × Int)) (x y : Int), phi1Aux' fs (c * x) (c * y) = c * phi1Aux' fs x y
  | [], _, _ => by simp [phi1Aux']
  | (a, b) :: rest, x, y => by
    simp only [phi1Aux', phi1Aux'_scale hc rest x y,
      show a * (c * x) + b * (c * y) = c * (a * x + b * y) by grind, iabs'_mul_nn hc]
    by_cases hle : iabs' (a * x + b * y) ≤ phi1Aux' rest x y
    · simp [Int.max_eq_right hle, Int.max_eq_right (mulL' hle hc)]
    · have hge : phi1Aux' rest x y ≤ iabs' (a * x + b * y) := by omega
      simp [Int.max_eq_left hge, Int.max_eq_left (mulL' hge hc)]

private theorem phi1'_scale {c : Int} (hc : 0 ≤ c) (x y : Int) :
    phi1' (c * x) (c * y) = c * phi1' x y := phi1Aux'_scale hc facets' x y

private theorem phi1'_convex_max {u v : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) (hpos : 0 < u + v)
    {x1 y1 x2 y2 x y B : Int}
    (hx : (u + v) * x = u * x1 + v * x2) (hy : (u + v) * y = u * y1 + v * y2)
    (h1 : phi1' x1 y1 ≤ B) (h2 : phi1' x2 y2 ≤ B) : phi1' x y ≤ B := by
  refine Int.le_of_mul_le_mul_left ?_ hpos
  have := phi1'_add (u * x1) (u * y1) (v * x2) (v * y2)
  have := mulL' h1 hu; have := mulL' h2 hv
  rw [← phi1'_scale (by omega), hx, hy]
  rw [phi1'_scale hu, phi1'_scale hv] at *; grind

private def getSF' (i : Nat) : Int × Int :=
  let p := facets'.getD (i % 15) (0, 0)
  if i < 15 then p else (-p.1, -p.2)

private theorem getSF'_le (i : Nat) (x y : Int) :
    iabs' ((getSF' i).1 * x + (getSF' i).2 * y) ≤ phi1' x y := by
  have hlt : i % 15 < facets'.length := Nat.mod_lt i (by decide)
  have hmem : facets'.getD (i % 15) (0, 0) ∈ facets' := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  have hm := mem_le_phi1Aux' hmem x y
  unfold getSF' phi1'; dsimp only; split; exact hm; grind [iabs']

private def checkVecAt' (idx : Nat) (u v S : Int) : Bool :=
  let (a1, b1) := getSF' idx
  let (a2, b2) := getSF' ((idx + 1) % 30)
  let det := a1 * b2 - a2 * b1
  let w1 := u * b2 - a2 * v
  let w2 := a1 * v - u * b1
  decide (0 < det) && decide (0 ≤ w1) && decide (0 ≤ w2) && decide (w1 + w2 ≤ det * S)

private def checkMatAux' (D S m00 m01 m10 m11 : Int) : List (Int × Int) → List Nat → Bool
  | [], [] => true
  | (a, b) :: fs, i :: is =>
    checkVecAt' i (D * (a * m00 + b * m10)) (D * (a * m01 + b * m11)) S &&
    checkMatAux' D S m00 m01 m10 m11 fs is
  | _, _ => false

private theorem checkVecAt'_sound {idx : Nat} {u v S : Int} (h : checkVecAt' idx u v S = true)
    (x y : Int) : iabs' (u * x + v * y) ≤ S * phi1' x y := by
  unfold checkVecAt' at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hdet, hw1⟩, hw2⟩, hsum⟩
  let a1 := (getSF' idx).1; let b1 := (getSF' idx).2
  let a2 := (getSF' ((idx + 1) % 30)).1; let b2 := (getSF' ((idx + 1) % 30)).2
  let det := a1 * b2 - a2 * b1; let w1 := u * b2 - a2 * v; let w2 := a1 * v - u * b1
  refine Int.le_of_mul_le_mul_left ?_ hdet
  have hcomb : det * iabs' (u * x + v * y) =
      iabs' (w1 * (a1 * x + b1 * y) + w2 * (a2 * x + b2 * y)) := by
    rw [← iabs'_mul_nn (Int.le_of_lt hdet)]; congr 1; grind
  have h1 := iabs'_mul_nn hw1 (a1 * x + b1 * y); have h2 := iabs'_mul_nn hw2 (a2 * x + b2 * y)
  have := mulL' (getSF'_le idx x y) hw1; have := mulL' (getSF'_le ((idx + 1) % 30) x y) hw2
  have := mulR' hsum (phi1'_nn x y); grind [iabs']

private theorem checkMatAux'_sound {D S m00 m01 m10 m11 : Int} :
    ∀ {fs : List (Int × Int)} {idxs : List Nat},
      checkMatAux' D S m00 m01 m10 m11 fs idxs = true →
      ∀ ab ∈ fs, ∀ x y : Int,
        iabs' (D * (ab.1 * m00 + ab.2 * m10) * x + D * (ab.1 * m01 + ab.2 * m11) * y) ≤
          S * phi1' x y
  | [], [], _, _, h, _, _ => nomatch h
  | [], _ :: _, h, _, _, _, _ => by simp [checkMatAux'] at h
  | _ :: _, [], h, _, _, _, _ => by simp [checkMatAux'] at h
  | (a, b) :: fs, i :: is, h, ab, hab, x, y => by
    simp only [checkMatAux', Bool.and_eq_true] at h
    rcases List.mem_cons.mp hab with rfl | hmem
    · exact checkVecAt'_sound h.1 x y
    · exact checkMatAux'_sound h.2 ab hmem x y

private theorem matBound' (idxs : List Nat) {D S : Int} (m00 m01 m10 m11 : Int)
    (hD : 0 ≤ D := by decide) (h : checkMatAux' D S m00 m01 m10 m11 facets' idxs = true := by rfl)
    {x y x' y' : Int} (hx : x' = m00 * x + m01 * y := by omega)
    (hy : y' = m10 * x + m11 * y := by omega) :
    D * phi1' x' y' ≤ S * phi1' x y := by
  rw [hx, hy, ← phi1'_scale hD]; have hall := checkMatAux'_sound h
  unfold phi1'; rw [phi1Aux'_le_iff]
  refine ⟨Int.le_trans (by grind [iabs']) (hall (106, -923) (by simp [facets']) x y),
    fun ⟨a, b⟩ hab => ?_⟩
  rw [show a * (D * (m00 * x + m01 * y)) + b * (D * (m10 * x + m11 * y)) =
    D * (a * m00 + b * m10) * x + D * (a * m01 + b * m11) * y by grind]
  exact hall (a, b) hab x y

private theorem lb_x' (x y : Int) : 634 * iabs' x ≤ phi1' x y := by
  have h := checkVecAt'_sound (idx := 8) (u := 634) (v := 0) (S := 1) rfl x y
  rwa [Int.zero_mul, Int.add_zero, Int.one_mul, iabs'_mul_nn (by omega)] at h

private theorem lb_y' (x y : Int) : 857 * iabs' y ≤ phi1' x y := by
  have h := checkVecAt'_sound (idx := 14) (u := 0) (v := 857) (S := 1) rfl x y
  rwa [Int.zero_mul, Int.zero_add, Int.one_mul, iabs'_mul_nn (by omega)] at h

private theorem swap_contract' (m : Nat) (hm : 1 ≤ m) (c : Int)
    (hc : c = 1 ∨ c = (2 : Int) ^ (m + 1) - 1) (X Y : Int) :
    rQ' ^ (2 * m + 1) * phi1' ((2 : Int) ^ (m + 1) * Y) (c * Y - (2 : Int) ^ m * X) ≤
      (2 : Int) ^ (2 * m + 1) * rP' ^ (2 * m + 1) * phi1' X Y := by
  match m with
  | 0 => omega
  | 1 =>
    rcases hc with rfl | rfl
    · exact matBound' [8, 8, 8, 9, 10, 11, 12, 12, 14, 15, 15, 16, 18, 19, 21] 0 4 (-2) 1
    · exact matBound' [5, 5, 6, 7, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 18] 0 4 (-2) 3
  | 2 =>
    rcases hc with rfl | rfl
    · exact matBound' [8, 8, 9, 10, 10, 11, 12, 13, 14, 15, 15, 17, 19, 20, 21] 0 8 (-4) 1
    · exact matBound' [4, 5, 5, 6, 6, 8, 9, 11, 13, 14, 15, 15, 16, 17, 18] 0 8 (-4) 7
  | 3 =>
    rcases hc with rfl | rfl
    · exact matBound' [8, 9, 10, 10, 11, 12, 12, 13, 14, 15, 15, 17, 19, 21, 22] 0 16 (-8) 1
    · exact matBound' [4, 4, 5, 5, 6, 8, 8, 11, 13, 14, 15, 15, 16, 17, 17] 0 16 (-8) 15
  | k + 4 =>
    have hpow2 : (2 : Int) ^ (k + 4 + 1) = 2 * (2 : Int) ^ (k + 4) := by grind [Int.pow_succ]
    have h2m := two_pos' (k + 4)
    have hc0 : 0 ≤ c := by rcases hc with rfl | rfl <;> omega
    have hc1 : c ≤ (2 : Int) ^ (k + 4 + 1) := by rcases hc with rfl | rfl <;> omega
    have hconv : phi1' ((2 : Int) ^ (k + 4 + 1) * Y) (c * Y - (2 : Int) ^ (k + 4) * X) ≤
        (2 : Int) ^ (k + 4) * max (phi1' (2 * Y) (-X)) (phi1' (2 * Y) (2 * Y - X)) := by
      refine phi1'_convex_max (u := (2 : Int) ^ (k + 4 + 1) - c) (v := c) (by omega) hc0 (by omega)
        (x1 := (2 : Int) ^ (k + 4) * (2 * Y)) (y1 := (2 : Int) ^ (k + 4) * (-X))
        (x2 := (2 : Int) ^ (k + 4) * (2 * Y)) (y2 := (2 : Int) ^ (k + 4) * (2 * Y - X))
        (by grind) (by grind) ?_ ?_ <;> rw [phi1'_scale (by omega)]
      · exact mulL' (Int.le_max_left _ _) (by omega)
      · exact mulL' (Int.le_max_right _ _) (by omega)
    have hmax : rQ' ^ 9 * max (phi1' (2 * Y) (-X)) (phi1' (2 * Y) (2 * Y - X)) ≤
        2 ^ 5 * rP' ^ 9 * phi1' X Y := by
      have : rQ' ^ 9 * phi1' (2 * Y) (-X) ≤ 2 ^ 5 * rP' ^ 9 * phi1' X Y :=
        matBound' [8, 10, 10, 11, 11, 12, 12, 13, 14, 15, 15, 17, 19, 21, 22] 0 2 (-1) 0
      have : rQ' ^ 9 * phi1' (2 * Y) (2 * Y - X) ≤ 2 ^ 5 * rP' ^ 9 * phi1' X Y :=
        matBound' [4, 4, 4, 5, 5, 7, 8, 11, 13, 14, 15, 15, 16, 17, 17] 0 2 (-1) 2
      grind
    have hQk : (0 : Int) ≤ (rQ' ^ 2) ^ k := pow_nonneg' (by decide) k
    have hQsplit : rQ' ^ (2 * (k + 4) + 1) = (rQ' ^ 2) ^ k * rQ' ^ 9 := by
      rw [show 2 * (k + 4) + 1 = 2 * k + 9 by omega, Int.pow_add, Int.pow_mul]
    have hPsplit : (2 : Int) ^ (2 * (k + 4) + 1) * rP' ^ (2 * (k + 4) + 1) =
        (2 : Int) ^ (k + 4) * (2 * rP' ^ 2) ^ k * (2 ^ 5 * rP' ^ 9) := by
      rw [show 2 * (k + 4) + 1 = (k + 4) + k + 5 by omega, Int.pow_add 2, Int.pow_add 2,
        show (k + 4) + k + 5 = 2 * k + 9 by omega, Int.pow_add rP', Int.pow_mul, Int.mul_pow]; grind
    have := mulL' hconv (Int.mul_nonneg hQk (rQ'_nn 9))
    have := mulL' hmax (Int.mul_nonneg (two_nn' (k + 4)) hQk)
    have := mulR' (pow_le' (a := rQ' ^ 2) (b := 2 * rP' ^ 2) (by decide) (by decide) k)
      (Int.mul_nonneg (two_nn' (k + 4)) (Int.mul_nonneg (by decide : (0 : Int) ≤ 2 ^ 5 * rP' ^ 9)
        (phi1'_nn X Y)))
    rw [hQsplit, hPsplit]; grind

/-- Strengthened `DivstepBound`: includes Branch-2 `n`-cap and `(iabs' g - iabs' f)` bound! -/
private def DivstepBoundExt (k : Nat) (B0 d f g : Int) : Prop :=
  (∃ m : Nat, m ≤ k ∧ d = 2 * m + 1 ∧
    rQ' ^ (k - m) * phi1' f ((2 : Int) ^ m * g) ≤ rP' ^ (k - m) * B0) ∨
  (∃ n : Nat, 1 ≤ n ∧ n ≤ k ∧ d = 1 - 2 * n ∧
    857 * rP' * (2 : Int) ^ n * rQ' ^ (k - n) ≤ rQ' * rP' ^ (k - n) * B0 ∧
    634 * (2 * rP') * (iabs' g - iabs' f) * rQ' ^ (k - n) ≤ rQ' * rP' ^ (k - n) * B0 ∧
    rQ' ^ (k + n) * phi1' ((2 : Int) ^ n * f) g ≤ (2 : Int) ^ n * rP' ^ (k + n) * B0 ∧
    rQ' ^ (k + n) * phi1' ((2 : Int) ^ n * f) (g + ((2 : Int) ^ n - 1) * f) ≤
      (2 : Int) ^ n * rP' ^ (k + n) * B0)

private theorem swap_succ_branch' {k m : Nat} {B0 f g y' c : Int}
    (hm : 1 ≤ m) (hle : m ≤ k) (hc : c = 1 ∨ c = (2 : Int) ^ (m + 1) - 1)
    (hy : (2 : Int) ^ (m + 1) * y' = c * ((2 : Int) ^ m * g) - (2 : Int) ^ m * f)
    (hphi : rQ' ^ (k - m) * phi1' f ((2 : Int) ^ m * g) ≤ rP' ^ (k - m) * B0) :
    rQ' ^ (k + 1 + m) * phi1' ((2 : Int) ^ m * g) y' ≤ (2 : Int) ^ m * rP' ^ (k + 1 + m) * B0 := by
  have hcon := swap_contract' m hm c hc f ((2 : Int) ^ m * g)
  refine Int.le_of_mul_le_mul_left ?_ (two_pos' (m + 1))
  rw [show k + 1 + m = (k - m) + (2 * m + 1) by omega, Int.pow_add rQ', Int.pow_add rP']
  have hsc := phi1'_scale (two_nn' (m + 1)) ((2 : Int) ^ m * g) y'
  rw [hy] at hsc
  have h1 := mulL' hcon (rQ'_nn (k - m))
  have h2 := mulL' hphi (Int.mul_nonneg (two_nn' (2 * m + 1)) (rP'_nn (2 * m + 1)))
  have hpow : (2 : Int) ^ (2 * m + 1) = (2 : Int) ^ (m + 1) * (2 : Int) ^ m := by
    rw [show 2 * m + 1 = (m + 1) + m by omega, Int.pow_add]
  rw [hsc, hpow] at h1; rw [hpow] at h2; grind

private theorem neg_convex_branch' {A B X X' g f y v N : Int}
    (hA : 0 ≤ A) (hN : 2 ≤ N) (hv0 : 0 ≤ v) (hv1 : v ≤ N - 1)
    (hX : 2 * X' = X) (hy : 2 * y = g + v * f)
    (h0 : A * phi1' X g ≤ B) (h1 : A * phi1' X (g + (N - 1) * f) ≤ B) :
    2 * (A * phi1' X' y) ≤ B := by
  have hle : phi1' X (g + v * f) ≤ max (phi1' X g) (phi1' X (g + (N - 1) * f)) :=
    phi1'_convex_max (u := N - 1 - v) (v := v) (by omega) hv0 (by omega)
      (by grind) (by grind) (Int.le_max_left _ _) (Int.le_max_right _ _)
  have hsc := phi1'_scale (c := 2) (by omega) X' y
  rw [hX, hy] at hsc; have hA1 := mulL' hle hA; rw [hsc] at hA1; grind

private theorem divstep2_step_bound_ext {k : Nat} {B0 d f g : Int} (hB0 : 0 ≤ B0) (hf : f % 2 = 1)
    (hb : DivstepBoundExt k B0 d f g) :
    let (d', f', g') := divstep2Spec d f g
    DivstepBoundExt (k + 1) B0 d' f' g' := by
  unfold divstep2Spec
  rcases hb with ⟨m, hm, hd, hphi⟩ | ⟨n, hn, hnk, hd, hcap, hgf, hphi0, hphi1⟩
  · have hpos : 0 < d := by omega
    by_cases hg : g % 2 = 1
    · simp only [hpos, hg, and_self, ↓reduceIte]
      have h2g : 2 * ((g - f) / 2) = g - f := by omega
      cases m with
      | zero =>
        left; refine ⟨0, Nat.zero_le _, by omega, ?_⟩
        simp only [Nat.sub_zero, Int.pow_zero, Int.one_mul] at hphi ⊢
        have hlin : rQ' * phi1' (2 * g) (g - f) ≤ 2 * rP' * phi1' f g :=
          matBound' [6, 7, 8, 8, 8, 10, 11, 12, 14, 14, 15, 16, 17, 19, 19] 0 2 (-1) 1
        refine Int.le_of_mul_le_mul_left ?_ (by omega : (0 : Int) < 2)
        have hsc := phi1'_scale (c := 2) (by omega) g ((g - f) / 2)
        rw [h2g] at hsc; have h1 := mulL' hlin (rQ'_nn k); rw [hsc] at h1
        have := mulL' hphi (by decide : (0 : Int) ≤ 2 * rP')
        rw [Int.pow_succ, Int.pow_succ]; grind
      | succ m' =>
        right
        have hg1 : 1 ≤ iabs' g := by unfold iabs'; omega
        have hlb : 857 * (2 : Int) ^ (m' + 1) ≤ phi1' f ((2 : Int) ^ (m' + 1) * g) := by
          have h1 := lb_y' f ((2 : Int) ^ (m' + 1) * g)
          rw [iabs'_mul_nn (two_nn' (m' + 1))] at h1
          have h2 := mulL' hg1 (two_nn' (m' + 1))
          rw [Int.mul_one] at h2
          exact Int.le_trans (mulL' h2 (by omega)) h1
        have hcap0 :
            857 * (2 : Int) ^ (m' + 1) * rQ' ^ (k - (m' + 1)) ≤ rP' ^ (k - (m' + 1)) * B0 := by
          have := mulL' hlb (rQ'_nn (k - (m' + 1))); grind
        have hcap1 : 857 * rP' * (2 : Int) ^ (m' + 1) * rQ' ^ (k + 1 - (m' + 1)) ≤
            rQ' * rP' ^ (k + 1 - (m' + 1)) * B0 := by
          rw [show k + 1 - (m' + 1) = (k - (m' + 1)) + 1 by omega,
            Int.pow_succ rQ', Int.pow_succ rP']
          have := mulL' hcap0 (by decide : (0 : Int) ≤ rP' * rQ')
          grind
        have hgf1 : 634 * (2 * rP') * (iabs' ((g - f) / 2) - iabs' g) * rQ' ^ (k + 1 - (m' + 1)) ≤
            rQ' * rP' ^ (k + 1 - (m' + 1)) * B0 := by
          have htri : 2 * (iabs' ((g - f) / 2) - iabs' g) ≤ iabs' f := by
            unfold iabs'; omega
          have hfx : 634 * iabs' f * rQ' ^ (k - (m' + 1)) ≤ rP' ^ (k - (m' + 1)) * B0 := by
            have := mulL' (lb_x' f ((2 : Int) ^ (m' + 1) * g)) (rQ'_nn (k - (m' + 1))); grind
          have h0 := mulL' htri
            (Int.mul_nonneg (by omega : (0 : Int) ≤ 634) (rQ'_nn (k - (m' + 1))))
          have h0' : 634 * 2 * (iabs' ((g - f) / 2) - iabs' g) * rQ' ^ (k - (m' + 1)) ≤
              rP' ^ (k - (m' + 1)) * B0 := by grind
          rw [show k + 1 - (m' + 1) = (k - (m' + 1)) + 1 by omega,
            Int.pow_succ rQ', Int.pow_succ rP']
          have := mulL' h0' (by decide : (0 : Int) ≤ rP' * rQ')
          grind
        exact ⟨m' + 1, by omega, by omega, by omega, hcap1, hgf1,
          swap_succ_branch' (by omega) hm (Or.inl rfl) (by grind [Int.pow_succ]) hphi,
          swap_succ_branch' (by omega) hm (Or.inr rfl) (by grind [Int.pow_succ]) hphi⟩
    · simp only [hg, and_false, ↓reduceIte]
      rw [show g % 2 = 0 by omega, Int.zero_mul, Int.add_zero]
      left; refine ⟨m + 1, by omega, by omega, ?_⟩
      rw [show k + 1 - (m + 1) = k - m by omega,
        show (2 : Int) ^ (m + 1) * (g / 2) = (2 : Int) ^ m * g by
          have h2 : 2 * (g / 2) = g := by omega
          rw [Int.pow_succ]; grind]
      exact hphi
  · rw [ite_eq_right (show ¬ (0 < d ∧ g % 2 = 1) by omega)]
    have h2g : 2 * ((g + g % 2 * f) / 2) = g + g % 2 * f := by
      rcases (by omega : g % 2 = 0 ∨ g % 2 = 1) with h | h <;> rw [h] <;> omega
    match n with
    | 0 => omega
    | 1 =>
      left; refine ⟨0, Nat.zero_le _, by omega, ?_⟩
      simp only [Nat.sub_zero, Int.pow_zero, Int.one_mul]
      refine Int.le_of_mul_le_mul_left ?_ (by omega : (0 : Int) < 2)
      have hstep := neg_convex_branch' (N := 2) (v := g % 2)
        (rQ'_nn (k + 1)) (by omega) (by omega) (by omega) rfl h2g hphi0 hphi1
      rw [Int.pow_one] at hstep; grind
    | n1 + 2 =>
      let N : Int := (2 : Int) ^ (n1 + 2)
      have hpow2 : N = 2 * (2 : Int) ^ (n1 + 1) := by grind [Int.pow_succ]
      have hN : (2 : Int) ≤ N := by have := two_pos' (n1 + 1); omega
      have hstep (y v : Int) (hv0 : 0 ≤ v) (hv1 : v ≤ N - 1) (hy : 2 * y = g + v * f) :
          rQ' ^ (k + 1 + (n1 + 1)) * phi1' ((2 : Int) ^ (n1 + 1) * f) y ≤
            (2 : Int) ^ (n1 + 1) * rP' ^ (k + 1 + (n1 + 1)) * B0 := by
        rw [show k + 1 + (n1 + 1) = k + (n1 + 2) by omega]
        refine Int.le_of_mul_le_mul_left ?_ (by omega : (0 : Int) < 2)
        rw [show 2 * ((2 : Int) ^ (n1 + 1) * rP' ^ (k + (n1 + 2)) * B0) =
          N * rP' ^ (k + (n1 + 2)) * B0 by grind]
        exact neg_convex_branch' (rQ'_nn (k + (n1 + 2))) hN hv0 hv1 (by grind) hy hphi0 hphi1
      have hcap' : 857 * rP' * (2 : Int) ^ (n1 + 1) * rQ' ^ (k + 1 - (n1 + 1)) ≤
          rQ' * rP' ^ (k + 1 - (n1 + 1)) * B0 := by
        rw [show k + 1 - (n1 + 1) = (k - (n1 + 2)) + 2 by omega, Int.pow_add rQ', Int.pow_add rP']
        have h1 := mulR' hcap (by decide : (0 : Int) ≤ rP' ^ 2)
        have h2 : (rQ' : Int) ^ 2 ≤ 2 * rP' ^ 2 := by decide
        have h3 := mulL' h2 (Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 857 * rP')
          (two_nn' (n1 + 1))) (rQ'_nn (k - (n1 + 2))))
        have hpow : (2 : Int) ^ (n1 + 2) = 2 * (2 : Int) ^ (n1 + 1) := by grind [Int.pow_succ]
        rw [hpow] at h1; grind
      have hgf' : 634 * (2 * rP') * (iabs' ((g + g % 2 * f) / 2) - iabs' f) *
            rQ' ^ (k + 1 - (n1 + 1)) ≤ rQ' * rP' ^ (k + 1 - (n1 + 1)) * B0 := by
        have htri : 2 * (iabs' ((g + g % 2 * f) / 2) - iabs' f) ≤ iabs' g - iabs' f := by
          rcases (by omega : g % 2 = 0 ∨ g % 2 = 1) with hg' | hg' <;>
            rw [hg'] <;> unfold iabs' <;> omega
        by_cases hneg : iabs' ((g + g % 2 * f) / 2) - iabs' f ≤ 0
        · have hL : 634 * (2 * rP') * (iabs' ((g + g % 2 * f) / 2) - iabs' f) *
              rQ' ^ (k + 1 - (n1 + 1)) ≤ 0 := by
            have := Int.mul_nonpos_of_nonneg_of_nonpos
              (by decide : (0 : Int) ≤ 634 * (2 * rP')) hneg
            exact Int.mul_nonpos_of_nonpos_of_nonneg this (rQ'_nn _)
          have hR : 0 ≤ rQ' * rP' ^ (k + 1 - (n1 + 1)) * B0 :=
            Int.mul_nonneg (Int.mul_nonneg (by decide) (rP'_nn _)) hB0
          exact Int.le_trans hL hR
        · have hpos' : 0 ≤ iabs' ((g + g % 2 * f) / 2) - iabs' f := by omega
          rw [show k + 1 - (n1 + 1) = (k - (n1 + 2)) + 2 by omega, Int.pow_add rQ', Int.pow_add rP']
          have h1 := mulR' hgf (by decide : (0 : Int) ≤ rP' ^ 2)
          have h2 : (rQ' : Int) ^ 2 ≤ 2 * rP' ^ 2 := by decide
          have h3 := mulL' h2
            (Int.mul_nonneg
              (Int.mul_nonneg (by decide : (0 : Int) ≤ 634 * (2 * rP')) hpos')
              (rQ'_nn (k - (n1 + 2))))
          have h4 := mulL' htri (Int.mul_nonneg (by decide : (0 : Int) ≤ 634 * (2 * rP') * rP' ^ 2)
            (rQ'_nn (k - (n1 + 2))))
          grind
      exact Or.inr ⟨n1 + 1, by omega, by omega, by omega, hcap', hgf',
        hstep _ (g % 2) (by omega) (by omega) h2g,
        hstep _ (N - 2 + g % 2) (by omega) (by omega) (by grind)⟩

private theorem divstep2_iter_bound_ext (k : Nat) (B0 d0 f0 g0 : Int) (hB0 : 0 ≤ B0)
    (hf0 : f0 % 2 = 1) (hb0 : DivstepBoundExt 0 B0 d0 f0 g0) :
    let (dk, fk, gk, _) := divstep2Iter k d0 f0 g0
    DivstepBoundExt k B0 dk fk gk := by
  induction k with
  | zero => exact hb0
  | succ k ih =>
    have hinv := divstep2_iter_invariant k d0 f0 g0 hf0
    rcases hiter : divstep2Iter k d0 f0 g0 with ⟨dk, fk, gk, _⟩
    rw [hiter] at ih hinv
    simp only [divstep2Iter, hiter]
    exact divstep2_step_bound_ext hB0 hinv.1 ih

private structure AbsLtBound (k B z : Nat) : Prop where
  h : let (_, fk, gk, _) := divstep2Iter k 1 (p25519 : Int) ((z % p25519 : Nat) : Int)
      (-(2 : Int) ^ B < fk ∧ fk < (2 : Int) ^ B) ∧ (-(2 : Int) ^ B < gk ∧ gk < (2 : Int) ^ B)

private theorem divstep2Iter_abs_lt_mono {k B z : Nat} (hk : AbsLtBound k B z) :
    ∀ k' : Nat, k ≤ k' → AbsLtBound k' B z := by
  intro k' hle
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simpa using hk
  | succ d ih =>
    rw [← Nat.add_assoc]
    refine ⟨?_⟩
    have ih' := ih.h
    rcases h : divstep2Iter (k + d) 1 (p25519 : Int) ((z % p25519 : Nat) : Int) with ⟨dk, fk, gk, _⟩
    rw [h] at ih'
    simp only [divstep2Iter, h]
    exact divstep2Spec_abs_lt ih'.1 ih'.2

private theorem p25519_eq_ed' : p25519 = Ed25519.p25519 := by
  unfold p25519 Ed25519.p25519; rfl

private theorem p25519_pos' : 0 < p25519 :=
  Nat.lt_of_lt_of_le (by omega : 0 < 2) (show IsPrime p25519 from p25519_eq_ed' ▸ p25519_prime).1

private theorem p25519_lt_pow255' : (p25519 : Int) < (2 : Int) ^ 255 := by
  have h19 : 19 < 2 ^ 255 :=
    Nat.lt_of_lt_of_le (by decide : 19 < 2 ^ 5)
      (Nat.pow_le_pow_right (by decide) (by decide : 5 ≤ 255))
  have hlt : p25519 < 2 ^ 255 := by
    unfold p25519
    omega
  exact_mod_cast hlt

private theorem gcd_prime_mod_eq_one' {p z : Nat} (hp : IsPrime p) (hz : z % p ≠ 0) :
    Int.gcd (p : Int) ((z % p : Nat) : Int) = 1 := by
  simp only [Int.gcd, Int.natAbs_natCast]
  rcases hp.2 _ (Nat.gcd_dvd_left p (z % p)) with h1 | hpeq
  · exact h1
  · have hdvd := Nat.gcd_dvd_right p (z % p)
    rw [hpeq] at hdvd
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hdvd)
      (Nat.not_le_of_lt (Nat.mod_lt z (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1)))

private theorem pow_base_mul {a b : Nat} (hbase : rP' ^ a * (2 : Int) ^ b ≤ rQ' ^ a) (q : Nat) :
    rP' ^ (a * q) * (2 : Int) ^ (b * q) ≤ rQ' ^ (a * q) := by
  have h := pow_le' (Int.mul_nonneg (rP'_nn a) (two_nn' b)) hbase q
  rw [Int.mul_pow, ← Int.pow_mul, ← Int.pow_mul, ← Int.pow_mul] at h
  exact h

private theorem pow_ratio_cert (cL cR : Int) (e eR q67 q37 q7 re extra r2 : Nat)
    (he : e = 67 * q67 + 37 * q37 + 7 * q7 + re + extra := by omega)
    (he2 : 255 = eR + (29 * q67 + 16 * q37 + 3 * q7 + r2) := by omega)
    (hcL : 0 ≤ cL := by decide) (hcR : 0 ≤ cR := by decide)
    (hrem : cL * rP' ^ re * (2 : Int) ^ r2 ≤ cR * rQ' ^ re := by decide) :
    cL * rP' ^ e * (2 : Int) ^ 255 ≤ cR * (2 : Int) ^ eR * rQ' ^ e := by
  have p67 : rP' ^ (67 * q67) * (2 : Int) ^ (29 * q67) ≤ rQ' ^ (67 * q67) :=
    pow_base_mul (by decide) q67
  have p37 : rP' ^ (37 * q37) * (2 : Int) ^ (16 * q37) ≤ rQ' ^ (37 * q37) :=
    pow_base_mul (by decide) q37
  have p7 : rP' ^ (7 * q7) * (2 : Int) ^ (3 * q7) ≤ rQ' ^ (7 * q7) :=
    pow_base_mul (by decide) q7
  have pEx : rP' ^ extra ≤ rQ' ^ extra := pow_le' (by decide) (by decide) extra
  have h1 := Int.mul_le_mul p67 p37
    (Int.mul_nonneg (rP'_nn _) (two_nn' _)) (rQ'_nn _)
  have h2 := Int.mul_le_mul h1 p7
    (Int.mul_nonneg (rP'_nn _) (two_nn' _)) (Int.mul_nonneg (rQ'_nn _) (rQ'_nn _))
  have h3 := Int.mul_le_mul h2 hrem
    (Int.mul_nonneg (Int.mul_nonneg hcL (rP'_nn _)) (two_nn' _))
    (Int.mul_nonneg (Int.mul_nonneg (rQ'_nn _) (rQ'_nn _)) (rQ'_nn _))
  have h4 := Int.mul_le_mul h3 pEx (rP'_nn _)
    (Int.mul_nonneg
      (Int.mul_nonneg (Int.mul_nonneg (rQ'_nn _) (rQ'_nn _)) (rQ'_nn _))
      (Int.mul_nonneg hcR (rQ'_nn _)))
  have h5 := mulL' h4 (two_nn' eR)
  rw [he, he2]
  simp only [Int.pow_add]
  grind

private theorem pow_split_two {B : Nat} (hB : 2 ≤ B) :
    (2 : Int) ^ B = 4 * (2 : Int) ^ (B - 2) := by
  rw [show (4 : Int) = (2 : Int) ^ 2 from rfl, ← Int.pow_add]; congr 1; omega

private theorem divstep2_checkpoint_bound (k M N B : Nat) (hMk : M + 1 ≤ k) (hNk : N + 1 ≤ k)
    (hB : 2 ≤ B)
    (h1a : 946 * rP' ^ (k - (M + 1)) * (2 : Int) ^ 255 ≤
      857 * (2 : Int) ^ (M + 1) * rQ' ^ (k - (M + 1)))
    (h1b : 946 * rP' ^ (k - M) * (2 : Int) ^ 255 ≤
      634 * (2 : Int) ^ B * rQ' ^ (k - M))
    (h2a : (rQ' * 946) * rP' ^ (k - (N + 1)) * (2 : Int) ^ 255 ≤
      (857 * rP') * (2 : Int) ^ (N + 1) * rQ' ^ (k - (N + 1)))
    (h2b : (rQ' * 946) * rP' ^ (k - N) * (2 : Int) ^ 255 ≤
      (634 * (2 * rP') * 3) * (2 : Int) ^ (B - 2) * rQ' ^ (k - N))
    (h2c : 946 * rP' ^ k * (2 : Int) ^ 255 ≤
      634 * (2 : Int) ^ (B - 2) * rQ' ^ k)
    (z : Nat) (hz : z % p25519 ≠ 0) : AbsLtBound k B z := by
  refine ⟨?_⟩
  have hp0 : (0 : Int) ≤ (p25519 : Int) := Int.natCast_nonneg p25519
  have hB0nn : (0 : Int) ≤ 946 * (p25519 : Int) := by omega
  have hB0lt : 946 * (p25519 : Int) < 946 * (2 : Int) ^ 255 :=
    Int.mul_lt_mul_of_pos_left p25519_lt_pow255' (by omega)
  have hinit : phi1' (p25519 : Int) ((z % p25519 : Nat) : Int) ≤ 946 * (p25519 : Int) := by
    have hg_lt : z % p25519 < p25519 := Nat.mod_lt z p25519_pos'
    have hscale (y : Int) (hy : phi1' 1 y ≤ 946) :
        phi1' (p25519 : Int) (p25519 * y) ≤ 946 * p25519 := by
      have h := phi1'_scale hp0 1 y; rw [Int.mul_one] at h; rw [h, Int.mul_comm 946]
      exact mulL' hy hp0
    refine phi1'_convex_max (u := (p25519 : Int) - ((z % p25519 : Nat) : Int))
      (v := ((z % p25519 : Nat) : Int)) (by omega) (by omega) (by omega)
      (x1 := (p25519 : Int)) (y1 := 0) (x2 := (p25519 : Int)) (y2 := (p25519 : Int))
      (by grind) (by grind) (by simpa using hscale 0 (by decide))
      (by simpa using hscale 1 (by decide))
  have hb0 : DivstepBoundExt 0 (946 * (p25519 : Int)) 1 (p25519 : Int) ((z % p25519 : Nat) : Int) :=
    Or.inl ⟨0, Nat.le_refl 0, rfl, by simpa using hinit⟩
  rcases hiter : divstep2Iter k 1 (p25519 : Int) ((z % p25519 : Nat) : Int) with ⟨dk, fk, gk, mat⟩
  dsimp only
  have hbd := divstep2_iter_bound_ext k (946 * (p25519 : Int)) 1
    (p25519 : Int) ((z % p25519 : Nat) : Int) hB0nn rfl hb0
  have hgcd := divstep2_iter_gcd k 1 (p25519 : Int) ((z % p25519 : Nat) : Int) rfl
  rw [hiter] at hbd hgcd
  dsimp only at hbd hgcd
  have h2B4 : (4 : Int) ≤ (2 : Int) ^ B := by
    have hpow := pow_split_two hB
    have := two_pos' (B - 2); omega
  by_cases hgk0 : gk = 0
  · rw [hgk0, Int.gcd_zero_right, gcd_prime_mod_eq_one' (p25519_eq_ed' ▸ p25519_prime) hz] at hgcd
    rw [hgk0]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · have hgk1 : 1 ≤ iabs' gk := by unfold iabs'; omega
    suffices h : iabs' fk < (2 : Int) ^ B ∧ iabs' gk < (2 : Int) ^ B by
      unfold iabs' at h; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    rcases hbd with ⟨m, hm, _, hphi⟩ | ⟨n, hn, hnk, _, hcap, hgf, hphi0, _⟩
    · -- Branch 1
      have hmLe : m ≤ M := Classical.byContradiction fun hgt => by
        have h1 : M + 1 ≤ m := by omega
        let t := m - (M + 1)
        have hlb : 857 * (2 : Int) ^ m ≤ phi1' fk ((2 : Int) ^ m * gk) := by
          have hy := lb_y' fk ((2 : Int) ^ m * gk)
          rw [iabs'_mul_nn (two_nn' m)] at hy
          have hmul := mulL' hgk1 (two_nn' m); rw [Int.mul_one] at hmul
          exact Int.le_trans (mulL' hmul (by omega)) hy
        have hstep := Int.le_trans (mulL' hlb (rQ'_nn (k - m))) hphi
        have hQP : rQ' ^ t ≤ (2 * rP') ^ t := pow_le' (by decide) (by decide) t
        rw [Int.mul_pow] at hQP
        have hL : 857 * (2 : Int) ^ (M + 1) * rQ' ^ (k - (M + 1)) ≤
            rP' ^ (k - (M + 1)) * (946 * (p25519 : Int)) := by
          rw [show k - (M + 1) = (k - m) + t by omega, Int.pow_add rQ', Int.pow_add rP']
          have hpowM : (2 : Int) ^ m = (2 : Int) ^ (M + 1) * (2 : Int) ^ t := by
            rw [show m = (M + 1) + t by omega, Int.pow_add]
          rw [hpowM] at hstep
          have := mulL' hQP (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 857)
            (two_nn' (M + 1))) (rQ'_nn (k - m)))
          have := mulL' hstep (rP'_nn t)
          grind
        have hlt := Int.mul_lt_mul_of_pos_left hB0lt (pow_pos' (a := rP') (by decide) (k - (M + 1)))
        omega
      have hfLt : iabs' fk < (2 : Int) ^ B := by
        let t := M - m
        have hfx := Int.le_trans (mulL' (lb_x' fk ((2 : Int) ^ m * gk)) (rQ'_nn (k - m))) hphi
        have hPQ : rP' ^ t ≤ rQ' ^ t := pow_le' (by decide) (by decide) t
        rw [show k - m = (k - M) + t by omega, Int.pow_add rQ', Int.pow_add rP'] at hfx
        have hR := mulR' hPQ (Int.mul_nonneg (rP'_nn (k - M)) hB0nn)
        have hR' : 634 * iabs' fk * rQ' ^ (k - M) * rQ' ^ t ≤
            rP' ^ (k - M) * (946 * (p25519 : Int)) * rQ' ^ t := by grind
        have hcancel := Int.le_of_mul_le_mul_right hR' (pow_pos' (a := rQ') (by decide) t)
        have hlt := Int.mul_lt_mul_of_pos_left hB0lt (pow_pos' (a := rP') (by decide) (k - M))
        have hlt2 : 634 * iabs' fk * rQ' ^ (k - M) < 634 * (2 : Int) ^ B * rQ' ^ (k - M) := by omega
        have hpos : (0 : Int) < 634 * rQ' ^ (k - M) :=
          Int.mul_pos (by omega) (pow_pos' (by decide) (k - M))
        exact Int.lt_of_mul_lt_mul_right (by grind : iabs' fk * (634 * rQ' ^ (k - M)) <
          (2 : Int) ^ B * (634 * rQ' ^ (k - M))) (Int.le_of_lt hpos)
      have hgLt : iabs' gk < (2 : Int) ^ B := by
        have hgy := lb_y' fk ((2 : Int) ^ m * gk)
        rw [iabs'_mul_nn (two_nn' m)] at hgy
        have hstep := Int.le_trans (mulL' hgy (rQ'_nn (k - m))) hphi
        have hQP : rQ' ^ m ≤ (2 * rP') ^ m := pow_le' (by decide) (by decide) m
        rw [Int.mul_pow] at hQP
        have h857 : 857 * iabs' gk * rQ' ^ k ≤ rP' ^ k * (946 * (p25519 : Int)) := by
          rw [show k = (k - m) + m by omega, Int.pow_add rQ', Int.pow_add rP']
          have := mulL' hQP (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 857)
            (by unfold iabs'; omega : 0 ≤ iabs' gk)) (rQ'_nn (k - m)))
          have := mulL' hstep (rP'_nn m)
          grind
        have hlt := Int.mul_lt_mul_of_pos_left hB0lt (pow_pos' (a := rP') (by decide) k)
        have hpow := pow_split_two hB
        have hpos : (0 : Int) < 857 * rQ' ^ k :=
          Int.mul_pos (by omega) (pow_pos' (by decide) k)
        have h2B2 := two_nn' (B - 2)
        have hcmp : 634 * (2 : Int) ^ (B - 2) * rQ' ^ k ≤ 857 * (2 : Int) ^ B * rQ' ^ k := by
          rw [hpow]
          have := mulL'
            (by omega : 634 * (2 : Int) ^ (B - 2) ≤ 857 * (4 * (2 : Int) ^ (B - 2)))
            (rQ'_nn k)
          grind
        exact Int.lt_of_mul_lt_mul_right (by grind : iabs' gk * (857 * rQ' ^ k) <
          (2 : Int) ^ B * (857 * rQ' ^ k)) (Int.le_of_lt hpos)
      exact ⟨hfLt, hgLt⟩
    · -- Branch 2
      have hnLe : n ≤ N := Classical.byContradiction fun hgt => by
        have h1 : N + 1 ≤ n := by omega
        let t := n - (N + 1)
        have hQP : rQ' ^ t ≤ (2 * rP') ^ t := pow_le' (by decide) (by decide) t
        rw [Int.mul_pow] at hQP
        have hL : 857 * rP' * (2 : Int) ^ (N + 1) * rQ' ^ (k - (N + 1)) ≤
            rQ' * rP' ^ (k - (N + 1)) * (946 * (p25519 : Int)) := by
          rw [show k - (N + 1) = (k - n) + t by omega, Int.pow_add rQ', Int.pow_add rP']
          have hpowN : (2 : Int) ^ n = (2 : Int) ^ (N + 1) * (2 : Int) ^ t := by
            rw [show n = (N + 1) + t by omega, Int.pow_add]
          rw [hpowN] at hcap
          have := mulL' hQP (Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 857 * rP')
            (two_nn' (N + 1))) (rQ'_nn (k - n)))
          have := mulL' hcap (rP'_nn t)
          grind
        have hlt := Int.mul_lt_mul_of_pos_left hB0lt
          (Int.mul_pos (by decide : (0 : Int) < rQ')
            (pow_pos' (a := rP') (by decide) (k - (N + 1))))
        grind
      have hfSmall : iabs' fk < (2 : Int) ^ (B - 2) := by
        have hfx := lb_x' ((2 : Int) ^ n * fk) gk
        rw [iabs'_mul_nn (two_nn' n)] at hfx
        have hstep := Int.le_trans (mulL' hfx (rQ'_nn (k + n))) hphi0
        have hcancel2 : 634 * iabs' fk * rQ' ^ (k + n) ≤ rP' ^ (k + n) * (946 * (p25519 : Int)) :=
          Int.le_of_mul_le_mul_left (by grind : (2 : Int) ^ n * (634 * iabs' fk * rQ' ^ (k + n)) ≤
            (2 : Int) ^ n * (rP' ^ (k + n) * (946 * (p25519 : Int)))) (two_pos' n)
        rw [Int.pow_add rQ', Int.pow_add rP'] at hcancel2
        have hPQ : rP' ^ n ≤ rQ' ^ n := pow_le' (by decide) (by decide) n
        have hR := mulR' hPQ (Int.mul_nonneg (rP'_nn k) hB0nn)
        have hcancelQ : 634 * iabs' fk * rQ' ^ k ≤ rP' ^ k * (946 * (p25519 : Int)) :=
          Int.le_of_mul_le_mul_right (by grind) (pow_pos' (a := rQ') (by decide) n)
        have hlt := Int.mul_lt_mul_of_pos_left hB0lt (pow_pos' (a := rP') (by decide) k)
        have hpos : (0 : Int) < 634 * rQ' ^ k := Int.mul_pos (by omega) (pow_pos' (by decide) k)
        exact Int.lt_of_mul_lt_mul_right (by grind : iabs' fk * (634 * rQ' ^ k) <
          (2 : Int) ^ (B - 2) * (634 * rQ' ^ k)) (Int.le_of_lt hpos)
      have hdiffLt : iabs' gk - iabs' fk < 3 * (2 : Int) ^ (B - 2) := by
        let t := N - n
        have hPQ : rP' ^ t ≤ rQ' ^ t := pow_le' (by decide) (by decide) t
        rw [show k - n = (k - N) + t by omega, Int.pow_add rQ', Int.pow_add rP'] at hgf
        have hR := mulR' hPQ (Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ rQ')
          (rP'_nn (k - N))) hB0nn)
        have hcancelQ : 634 * (2 * rP') * (iabs' gk - iabs' fk) * rQ' ^ (k - N) ≤
            rQ' * rP' ^ (k - N) * (946 * (p25519 : Int)) :=
          Int.le_of_mul_le_mul_right (by grind) (pow_pos' (a := rQ') (by decide) t)
        have hlt := Int.mul_lt_mul_of_pos_left hB0lt
          (Int.mul_pos (by decide : (0 : Int) < rQ') (pow_pos' (a := rP') (by decide) (k - N)))
        have hpos : (0 : Int) < 634 * (2 * rP') * rQ' ^ (k - N) :=
          Int.mul_pos (by decide) (pow_pos' (by decide) (k - N))
        exact Int.lt_of_mul_lt_mul_right
          (by grind : (iabs' gk - iabs' fk) * (634 * (2 * rP') * rQ' ^ (k - N)) <
            (3 * (2 : Int) ^ (B - 2)) * (634 * (2 * rP') * rQ' ^ (k - N))) (Int.le_of_lt hpos)
      have hpow := pow_split_two hB
      have h2B2 := two_pos' (B - 2)
      exact ⟨by omega, by omega⟩

public section

/-- At every round `r < 20` of Core 1's progressive limb-shrinking SafeGCD, for every nonzero
    `z % p25519 ≠ 0` and every `k ≥ sgRoundSteps r` (covering both the input at `sgRoundSteps r`
    and the output at `sgRoundSteps (r + 1)`), `|f_k|, |g_k| < 2^(32 * sgNu r + 31)`. -/
theorem divstep2Iter_sgNu_bound (r : Nat) (hr : r < 20) (z : Nat) (hz : z % p25519 ≠ 0)
    (k : Nat) (hk : sgRoundSteps r ≤ k) :
    let (_, fk, gk, _) := divstep2Iter k 1 (p25519 : Int) ((z % p25519 : Nat) : Int)
    (-(2 : Int) ^ (32 * sgNu r + 31) < fk ∧ fk < (2 : Int) ^ (32 * sgNu r + 31)) ∧
    (-(2 : Int) ^ (32 * sgNu r + 31) < gk ∧ gk < (2 : Int) ^ (32 * sgNu r + 31)) := by
  have h255 := divstep2Iter_abs_lt_255 k z
  by_cases hlt10 : r < 10
  · have hge : 255 ≤ 32 * sgNu r + 31 := by
      simp only [sgNu, Nat.min_def]; split <;> (try split) <;> omega
    have hpow : (2 : Int) ^ 255 ≤ (2 : Int) ^ (32 * sgNu r + 31) := by
      have hsplit : (2 : Int) ^ (32 * sgNu r + 31) =
          (2 : Int) ^ 255 * (2 : Int) ^ (32 * sgNu r + 31 - 255) := by
        rw [← Int.pow_add]
        exact congrArg ((2 : Int) ^ ·) (by omega)
      have h1 : (1 : Int) ≤ (2 : Int) ^ (32 * sgNu r + 31 - 255) := by
        have := two_pos' (32 * sgNu r + 31 - 255); omega
      have h2 := mulL' h1 (two_nn' 255); rw [Int.mul_one, ← hsplit] at h2; exact h2
    rcases h : divstep2Iter k 1 (p25519 : Int) ((z % p25519 : Nat) : Int) with ⟨_, fk, gk, _⟩
    rw [h] at h255; dsimp only at h255 ⊢; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · have hk30 : 30 * r ≤ k := by
      simp only [sgRoundSteps] at hk; split at hk <;> omega
    have hcases : (sgNu r = 6 ∧ 300 ≤ k) ∨ (sgNu r = 5 ∧ 360 ≤ k) ∨
        (sgNu r = 4 ∧ 420 ≤ k) ∨ (sgNu r = 3 ∧ 480 ≤ k) ∨ (sgNu r = 2 ∧ 540 ≤ k) := by
      simp only [sgNu, Nat.min_def]; split <;> (try split) <;> omega
    rcases hcases with ⟨hnu, hk'⟩ | ⟨hnu, hk'⟩ | ⟨hnu, hk'⟩ | ⟨hnu, hk'⟩ | ⟨hnu, hk'⟩ <;>
      rw [hnu]
    · rw [show 32 * 6 + 31 = 223 from rfl]
      exact (divstep2Iter_abs_lt_mono (divstep2_checkpoint_bound 300 220 221 223
        (by decide) (by decide) (by decide)
        (pow_ratio_cert _ _ _ _ 1 0 1 5 0 2)
        (pow_ratio_cert _ _ _ _ 1 0 1 2 4 0)
        (pow_ratio_cert _ _ _ _ 1 0 1 4 0 1)
        (pow_ratio_cert _ _ _ _ 1 0 1 1 4 2)
        (pow_ratio_cert _ _ _ _ 1 0 1 6 220 2) z hz) k hk').h
    · rw [show 32 * 5 + 31 = 191 from rfl]
      exact (divstep2Iter_abs_lt_mono (divstep2_checkpoint_bound 360 175 175 191
        (by decide) (by decide) (by decide)
        (pow_ratio_cert _ _ _ _ 2 1 1 5 1 2)
        (pow_ratio_cert _ _ _ _ 2 0 2 2 35 0)
        (pow_ratio_cert _ _ _ _ 2 1 1 6 0 2)
        (pow_ratio_cert _ _ _ _ 2 0 2 1 36 2)
        (pow_ratio_cert _ _ _ _ 2 0 2 6 206 2) z hz) k hk').h
    · rw [show 32 * 4 + 31 = 159 from rfl]
      exact (divstep2Iter_abs_lt_mono (divstep2_checkpoint_bound 420 129 130 159
        (by decide) (by decide) (by decide)
        (pow_ratio_cert _ _ _ _ 4 0 3 1 0 0)
        (pow_ratio_cert _ _ _ _ 3 0 3 2 67 0)
        (pow_ratio_cert _ _ _ _ 4 0 2 6 1 2)
        (pow_ratio_cert _ _ _ _ 3 0 3 1 67 2)
        (pow_ratio_cert _ _ _ _ 3 0 3 6 192 2) z hz) k hk').h
    · rw [show 32 * 3 + 31 = 127 from rfl]
      exact (divstep2Iter_abs_lt_mono (divstep2_checkpoint_bound 480 83 84 127
        (by decide) (by decide) (by decide)
        (pow_ratio_cert _ _ _ _ 5 1 3 3 0 1)
        (pow_ratio_cert _ _ _ _ 4 0 4 2 99 0)
        (pow_ratio_cert _ _ _ _ 5 1 3 2 0 0)
        (pow_ratio_cert _ _ _ _ 4 0 4 1 99 2)
        (pow_ratio_cert _ _ _ _ 4 0 4 6 178 2) z hz) k hk').h
    · rw [show 32 * 2 + 31 = 95 from rfl]
      exact (divstep2Iter_abs_lt_mono (divstep2_checkpoint_bound 540 37 38 95
        (by decide) (by decide) (by decide)
        (pow_ratio_cert _ _ _ _ 7 0 4 5 0 2)
        (pow_ratio_cert _ _ _ _ 5 0 5 2 131 0)
        (pow_ratio_cert _ _ _ _ 7 0 4 4 0 1)
        (pow_ratio_cert _ _ _ _ 5 1 0 0 130 1)
        (pow_ratio_cert _ _ _ _ 5 1 0 4 164 1) z hz) k hk').h

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
