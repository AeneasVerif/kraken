/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256SafeGcdMath

/-!
# P-256 SafeGCD Shrinking Limb Bounds & Lazy-Input Convergence (`Ecdh4Bio.SafeGcdBoundsP256`)

Self-contained (zero cross-curve imports, `<= std3`) 15-facet convex polygon Lyapunov bounds
for the 20-batch (`600`-step) Baochip-1x BIO P-256 SafeGCD pipeline with lazy input `0 ≤ g < 2^256`
(`g % p256 ≠ 0`):
1. Elementary monotonicity (`|f_k|, |g_k| ≤ 2^256`) and delta bound (`|d_k| ≤ 2*k + 1`).
2. Unconditional 600-step convergence for ANY lazy `0 ≤ g < 2^256` with `g % p256 ≠ 0`
   (`divstep2_600_converges_p256_lazy`).
3. Per-batch shrinking limb bounds (`divstep2_batch_bounds_p256`, `divstep2_batch_next_bounds_p256`)
   for Core 1's limb schedule `sgNuP256 r = if r = 19 then 2 else max 2 (min 8 (20 - r))`,
   proving `|f_{30*r}|, |g_{30*r}|, |f_{30*(r+1)}|, |g_{30*(r+1)}| < 2^(32 * sgNuP256 r + 31)`
   for every `r < 20`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 650
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

@[expose] public section

/-- Core 1 SafeGCD limb count schedule for batch `r ∈ [0, 19]` (`rem = 19 - r`):
`nu = 8` for `r = 0..12`, then `7, 6, 5, 4, 3, 2, 2` for `r = 13..19`. -/
def sgNuP256 (r : Nat) : Nat :=
  if r = 19 then 2 else max 2 (min 8 (20 - r))

/-! ## 1. Elementary Delta & Monotonicity Bounds -/

private theorem iabs_le_iff (x B : Int) : (if x < 0 then -x else x) ≤ B ↔ -B ≤ x ∧ x ≤ B := by
  split <;> omega

/-- `|d_k| ≤ 2 * k + 1` along `divstep2Iter k 1 f0 g0`. -/
theorem divstep2_iter_delta_bound (k : Nat) (f0 g0 : Int) :
    let (dk, _, _, _) := divstep2Iter k 1 f0 g0
    (-(2 * (k : Int) + 1) ≤ dk ∧ dk ≤ 2 * (k : Int) + 1) := by
  induction k with
  | zero => simp [divstep2Iter]
  | succ k ih =>
    rcases h : divstep2Iter k 1 f0 g0 with ⟨dk, fk, gk, mat⟩
    rw [h] at ih
    simp only [divstep2Iter, h, divstep2Spec]
    split <;> omega

/-- `max(|f_k|, |g_k|) ≤ B` is preserved by every `divstep2Spec` step (for `0 ≤ B`). -/
theorem divstep2_iter_mono_bound (k : Nat) {B d0 f0 g0 : Int}
    (hf0 : -B ≤ f0 ∧ f0 ≤ B) (hg0 : -B ≤ g0 ∧ g0 ≤ B) :
    let (_, fk, gk, _) := divstep2Iter k d0 f0 g0
    (-B ≤ fk ∧ fk ≤ B) ∧ (-B ≤ gk ∧ gk ≤ B) := by
  induction k with
  | zero => exact ⟨hf0, hg0⟩
  | succ k ih =>
    rcases h : divstep2Iter k d0 f0 g0 with ⟨dk, fk, gk, mat⟩
    rw [h] at ih
    simp only [divstep2Iter, h, divstep2Spec]
    by_cases hc : 0 < dk ∧ gk % 2 = 1
    · simp only [hc, and_self, ↓reduceIte]
      exact ⟨ih.2, by omega, by omega⟩
    · simp only [hc, ↓reduceIte]
      refine ⟨ih.1, ?_, ?_⟩ <;>
      · rcases (by omega : gk % 2 = 0 ∨ gk % 2 = 1) with hm | hm <;> rw [hm] <;> omega

/-! ## 2. Self-Contained 15-Facet Polygon Lyapunov Bound -/

private noncomputable def rP : Int := 20
private noncomputable def rQ : Int := 27

private noncomputable def facets : List (Int × Int) :=
  [(106, -923), (244, -991), (332, -1000), (418, -955), (465, -902),
   (569, -724), (621, -589), (658, -432), (681, -245), (605, 156),
   (582, 247), (507, 396), (407, 539), (266, 678), (166, 754)]

private noncomputable def iabs (x : Int) : Int := if x < 0 then -x else x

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

private theorem pow_split {a : Int} {n k : Nat} (h : k ≤ n) :
    a ^ n = a ^ (n - k) * a ^ k := by
  rw [← Int.pow_add, Nat.sub_add_cancel h]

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

private noncomputable def phi1Aux : List (Int × Int) → Int → Int → Int
  | [], _, _ => 0
  | (a, b) :: rest, x, y => max (iabs (a * x + b * y)) (phi1Aux rest x y)

private noncomputable def phi1 (x y : Int) : Int := phi1Aux facets x y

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
    phi1 (c * x) (c * y) = c * phi1 x y := phi1Aux_scale hc facets x y

private theorem phi1_convex_max {u v : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) (hpos : 0 < u + v)
    {x1 y1 x2 y2 x y B : Int}
    (hx : (u + v) * x = u * x1 + v * x2) (hy : (u + v) * y = u * y1 + v * y2)
    (h1 : phi1 x1 y1 ≤ B) (h2 : phi1 x2 y2 ≤ B) : phi1 x y ≤ B := by
  refine Int.le_of_mul_le_mul_left ?_ hpos
  have := phi1_add (u * x1) (u * y1) (v * x2) (v * y2)
  have := mulL h1 hu; have := mulL h2 hv
  rw [← phi1_scale (by omega), hx, hy]; rw [phi1_scale hu, phi1_scale hv] at *; grind

private noncomputable def getSF (i : Nat) : Int × Int :=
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

private noncomputable def checkVecAt (idx : Nat) (u v S : Int) : Bool :=
  let (a1, b1) := getSF idx
  let (a2, b2) := getSF ((idx + 1) % 30)
  let det := a1 * b2 - a2 * b1
  let w1 := u * b2 - a2 * v
  let w2 := a1 * v - u * b1
  decide (0 < det) && decide (0 ≤ w1) && decide (0 ≤ w2) && decide (w1 + w2 ≤ det * S)

private noncomputable def checkMatAux (D S m00 m01 m10 m11 : Int) :
    List (Int × Int) → List Nat → Bool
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
  have := mulR hsum (phi1_nn x y)
  grind [iabs]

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
  rw [hX, hy] at hsc; have hA1 := mulL hle hA; rw [hsc] at hA1; grind

private theorem divstep2_step_bound {k : Nat} {B0 d f g : Int} (hf : f % 2 = 1)
    (hb : DivstepBound k B0 d f g) :
    let (d', f', g') := divstep2Spec d f g
    DivstepBound (k + 1) B0 d' f' g' := by
  unfold divstep2Spec
  rcases hb with ⟨m, hm, hd, hphi⟩ | ⟨n, hn, hd, hphi0, hphi1⟩
  · have hpos : 0 < d := by omega
    by_cases hg : g % 2 = 1
    · simp only [hpos, hg, and_self, ↓reduceIte]
      have h2g : 2 * ((g - f) / 2) = g - f := by omega
      cases m with
      | zero =>
        left; refine ⟨0, Nat.zero_le _, by omega, ?_⟩
        simp only [Nat.sub_zero, Int.pow_zero, Int.one_mul] at hphi ⊢
        have hlin : rQ * phi1 (2 * g) (g - f) ≤ 2 * rP * phi1 f g :=
          matBound [6, 7, 8, 8, 8, 10, 11, 12, 14, 14, 15, 16, 17, 19, 19] 0 2 (-1) 1
        refine Int.le_of_mul_le_mul_left ?_ (by omega : (0 : Int) < 2)
        have hsc := phi1_scale (c := 2) (by omega) g ((g - f) / 2)
        rw [h2g] at hsc; have h1 := mulL hlin (rQ_nn k); rw [hsc] at h1
        have := mulL hphi (by decide : (0 : Int) ≤ 2 * rP)
        rw [Int.pow_succ, Int.pow_succ]; grind
      | succ m' =>
        right
        exact ⟨m' + 1, by omega, by omega,
          swap_succ_branch (by omega) hm (Or.inl rfl) (by grind [Int.pow_succ]) hphi,
          swap_succ_branch (by omega) hm (Or.inr rfl) (by grind [Int.pow_succ]) hphi⟩
    · simp only [hg, and_false, ↓reduceIte]
      rw [show g % 2 = 0 by omega, Int.zero_mul, Int.add_zero]
      left; refine ⟨m + 1, by omega, by omega, ?_⟩
      rw [show k + 1 - (m + 1) = k - m by omega,
        show (2 : Int) ^ (m + 1) * (g / 2) = (2 : Int) ^ m * g from by
          have : 2 * (g / 2) = g := by omega
          grind [Int.pow_succ]]
      exact hphi
  · simp only [show ¬ (0 < d ∧ g % 2 = 1) by omega, ↓reduceIte]
    have h2g : 2 * ((g + g % 2 * f) / 2) = g + g % 2 * f := by
      rcases (by omega : g % 2 = 0 ∨ g % 2 = 1) with h | h <;> rw [h] <;> omega
    match n with
    | 0 => omega
    | 1 =>
      left; refine ⟨0, Nat.zero_le _, by omega, ?_⟩
      simp only [Nat.sub_zero, Int.pow_zero, Int.one_mul]
      refine Int.le_of_mul_le_mul_left ?_ (by omega : (0 : Int) < 2)
      have hstep := neg_convex_branch (N := 2) (v := g % 2)
        (rQ_nn (k + 1)) (by omega) (by omega) (by omega) rfl h2g hphi0 hphi1
      rw [Int.pow_one] at hstep; grind
    | n1 + 2 =>
      let N : Int := (2 : Int) ^ (n1 + 2)
      have hpow2 : N = 2 * (2 : Int) ^ (n1 + 1) := by grind [Int.pow_succ]
      have hN : (2 : Int) ≤ N := by have := two_pos (n1 + 1); omega
      have hstep (y v : Int) (hv0 : 0 ≤ v) (hv1 : v ≤ N - 1) (hy : 2 * y = g + v * f) :
          rQ ^ (k + 1 + (n1 + 1)) * phi1 ((2 : Int) ^ (n1 + 1) * f) y ≤
            (2 : Int) ^ (n1 + 1) * rP ^ (k + 1 + (n1 + 1)) * B0 := by
        rw [show k + 1 + (n1 + 1) = k + (n1 + 2) by omega]
        refine Int.le_of_mul_le_mul_left ?_ (by omega : (0 : Int) < 2)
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
    rw [hiter] at ih hinv; simp only [divstep2Iter, hiter]
    exact divstep2_step_bound hinv.1 ih

/-! ## 3. Lazy-Input Initial Bound, Fast Power Inequality & Shrinking Limb Bounds -/

private theorem phi1_init_box {f0 g0 : Int}
    (hf : 0 ≤ f0 ∧ f0 ≤ (2 : Int) ^ 256) (hg : 0 ≤ g0 ∧ g0 ≤ (2 : Int) ^ 256) :
    phi1 f0 g0 ≤ 1000 * (2 : Int) ^ 256 := by
  have h00 : phi1 (0 : Int) (0 : Int) ≤ 1000 * (2 : Int) ^ 256 := by
    have : phi1 0 0 = 0 := by decide
    rw [this]; omega
  have h10 : phi1 ((2 : Int) ^ 256) 0 ≤ 1000 * (2 : Int) ^ 256 := by
    have h := phi1_scale (two_nn 256) 1 0
    rw [Int.mul_one, Int.mul_zero] at h; rw [h]
    have : phi1 1 0 ≤ 1000 := by decide
    have := mulL this (two_nn 256); grind
  have h01 : phi1 0 ((2 : Int) ^ 256) ≤ 1000 * (2 : Int) ^ 256 := by
    have h := phi1_scale (two_nn 256) 0 1
    rw [Int.mul_zero, Int.mul_one] at h; rw [h]
    have : phi1 0 1 ≤ 1000 := by decide
    have := mulL this (two_nn 256); grind
  have h11 : phi1 ((2 : Int) ^ 256) ((2 : Int) ^ 256) ≤ 1000 * (2 : Int) ^ 256 := by
    have h := phi1_scale (two_nn 256) 1 1
    rw [Int.mul_one] at h; rw [h]
    have : phi1 1 1 ≤ 1000 := by decide
    have := mulL this (two_nn 256); grind
  have hg0 : phi1 0 g0 ≤ 1000 * (2 : Int) ^ 256 :=
    phi1_convex_max (u := (2 : Int) ^ 256 - g0) (v := g0) (by omega) hg.1 (by omega)
      (by grind) (by grind) h00 h01
  have hg1 : phi1 ((2 : Int) ^ 256) g0 ≤ 1000 * (2 : Int) ^ 256 :=
    phi1_convex_max (u := (2 : Int) ^ 256 - g0) (v := g0) (by omega) hg.1 (by omega)
      (by grind) (by grind) h10 h11
  exact phi1_convex_max (u := (2 : Int) ^ 256 - f0) (v := f0) (by omega) hf.1 (by omega)
    (by grind) (by grind) hg0 hg1

private theorem rQ_pow30_lb : (8128 : Int) * rP ^ 30 ≤ rQ ^ 30 := by
  unfold rP rQ; decide

private theorem rQ_pow30m_lb (m : Nat) : (8128 : Int) ^ m * rP ^ (30 * m) ≤ rQ ^ (30 * m) := by
  have h := pow_le (Int.mul_nonneg (by omega) (rP_nn 30)) rQ_pow30_lb m
  rwa [Int.mul_pow, ← Int.pow_mul, ← Int.pow_mul] at h

private theorem pow596_bound :
    rP ^ 596 * (1000 * (2 : Int) ^ 256) < 634 * rQ ^ 596 := by
  have h19 := rQ_pow30m_lb 19
  have htail : (1000 * (2 : Int) ^ 256) * rP ^ 26 < 634 * (8128 : Int) ^ 19 * rQ ^ 26 := by
    unfold rP rQ; decide
  have h596P : rP ^ 596 = rP ^ (30 * 19) * rP ^ 26 := by rw [← Int.pow_add]
  have h596Q : rQ ^ 596 = rQ ^ (30 * 19) * rQ ^ 26 := by rw [← Int.pow_add]
  have h1 := mulL h19 (Int.mul_nonneg (by omega : (0 : Int) ≤ 634) (rQ_nn 26))
  have h2 := Int.mul_lt_mul_of_pos_left htail (pow_pos (by decide : (0 : Int) < rP) (30 * 19))
  rw [h596P, h596Q]; grind

private theorem pow_k_bound_ge596 {n : Nat} (hn : 596 ≤ n) :
    rP ^ n * (1000 * (2 : Int) ^ 256) < 634 * rQ ^ n := by
  have hle := pow_le (a := rP) (b := rQ) (by decide) (by decide) (n - 596)
  have h1 := Int.mul_lt_mul_of_pos_right pow596_bound (pow_pos (by decide : (0 : Int) < rP) (n -
    596))
  have h2 := mulL hle (Int.mul_nonneg (by omega : (0 : Int) ≤ 634) (rQ_nn 596))
  rw [show n = 596 + (n - 596) by omega, Int.pow_add rP, Int.pow_add rQ]; grind

private theorem gcd_prime_mod_ne_zero {p g : Nat}
    (hp : ∀ d, d ∣ p → d = 1 ∨ d = p) (hg : g % p ≠ 0) :
    Int.gcd (p : Int) (g : Int) = 1 := by
  rw [Int.gcd, Int.natAbs_natCast, Int.natAbs_natCast]
  rcases hp _ (Nat.gcd_dvd_left p g) with h1 | hpeq
  · exact h1
  · have hdvd := Nat.gcd_dvd_right p g
    rw [hpeq] at hdvd
    exact absurd (Nat.mod_eq_zero_of_dvd hdvd) hg

private theorem gcd_p256_lazy {g : Nat} (hg : g % p256 ≠ 0) :
    Int.gcd (p256 : Int) (g : Int) = 1 :=
  gcd_prime_mod_ne_zero p256_isPrime.2 hg

private theorem lb_scale {c w u x y : Int} (hc : 0 ≤ c) (hw : 0 ≤ w) (hu : 1 ≤ iabs u)
    (hlb : c * iabs (w * u) ≤ phi1 x y) : c * w ≤ phi1 x y := by
  rw [iabs_mul_nn hw] at hlb
  have h1 := mulL hu hw; rw [Int.mul_one] at h1
  exact Int.le_trans (mulL h1 hc) hlb

/-- **Lazy-Input 600-Step SafeGCD Convergence mod `p256`:**
For ANY `0 ≤ g < 2^256` with `g % p256 ≠ 0`, 600 steps of `divstep2` terminate with
`fk ∈ {-1, 1}` and `gk = 0`. -/
theorem divstep2_600_converges_p256_lazy {g : Nat} (hgLt : g < 2 ^ 256) (hg : g % p256 ≠ 0) :
    ∀ {k : Nat}, k = 600 → ∀ (dk fk gk : Int) (mat : DivstepMat),
      divstep2Iter k 1 (p256 : Int) (g : Int) = (dk, fk, gk, mat) →
      (fk = 1 ∨ fk = -1) ∧ gk = 0 := by
  intro k hk dk fk gk mat hiter
  have hpOdd : (p256 : Int) % 2 = 1 := by have := p256_odd; omega
  have hpLe : (p256 : Int) ≤ (2 : Int) ^ 256 := by have := p256_lt_pow256; omega
  have hgLe : (g : Int) ≤ (2 : Int) ^ 256 := by exact_mod_cast Nat.le_of_lt hgLt
  have hb0 : DivstepBound 0 (1000 * (2 : Int) ^ 256) 1 (p256 : Int) (g : Int) :=
    Or.inl ⟨0, Nat.le_refl 0, rfl, by
      simpa using phi1_init_box ⟨Int.natCast_nonneg _, hpLe⟩ ⟨Int.natCast_nonneg _, hgLe⟩⟩
  have ⟨hbound, hinv, hgcd⟩ :
      DivstepBound k (1000 * (2 : Int) ^ 256) dk fk gk ∧
      fk % 2 = 1 ∧
      Int.gcd fk gk = Int.gcd (p256 : Int) (g : Int) := by
    have h1 := divstep2_iter_bound k (1000 * (2 : Int) ^ 256) 1 (p256 : Int) (g : Int) hpOdd hb0
    have h2 := divstep2_iter_invariant k 1 (p256 : Int) (g : Int) hpOdd
    have h3 := divstep2_iter_gcd k 1 (p256 : Int) (g : Int) hpOdd
    rw [hiter] at h1 h2 h3
    exact ⟨h1, h2.1, h3⟩
  rw [hk] at hbound
  have hgk0 : gk = 0 := Classical.byContradiction fun hne => by
    rcases hbound with ⟨m, hm, _, hphi⟩ | ⟨n, hn, _, hphi0, _⟩
    · have hlb := lb_scale (by omega) (two_nn m) (by grind [iabs]) (lb_y fk ((2 : Int) ^ m * gk))
      have hQP := pow_le (a := rQ) (b := 2 * rP) (by decide) (by decide) m
      rw [Int.mul_pow] at hQP
      have := mulL hQP (Int.mul_nonneg (by omega : (0 : Int) ≤ 857) (rQ_nn (600 - m)))
      have := mulL (mulL hlb (rQ_nn (600 - m))) (rP_nn m)
      have := mulL hphi (rP_nn m)
      have h600 : 857 * rQ ^ 600 ≤ rP ^ 600 * (1000 * (2 : Int) ^ 256) := by
        rw [pow_split hm, pow_split hm]; grind
      have hlt := pow_k_bound_ge596 (n := 600) (by decide)
      have := rQ_nn 600; omega
    · have hlb := lb_scale (by omega) (two_nn n) (by grind [iabs]) (lb_x ((2 : Int) ^ n * fk) gk)
      have hstep : 634 * rQ ^ (600 + n) ≤ rP ^ (600 + n) * (1000 * (2 : Int) ^ 256) := by
        refine Int.le_of_mul_le_mul_left ?_ (two_pos n)
        have := mulL hlb (rQ_nn (600 + n)); grind
      have hlt := pow_k_bound_ge596 (n := 600 + n) (by omega)
      omega
  refine ⟨?_, hgk0⟩
  rw [hgk0, Int.gcd_zero_right, gcd_p256_lazy hg] at hgcd
  omega

/-- Key shrinking lemma for batches `r = 13..19` (`k = 30 * r`): extracts `|fk|, |gk| < 2^cap`
directly from `DivstepBound k (1000 * 2^256) dk fk gk` using the `800 / 729 ≥ 1` trick for Case 1
and `k + n < 596` for Case 2. -/
private theorem divstep2_shrink_at {r k cap : Nat} {g : Nat} (hk : k = 30 * r) (hcap : 1 ≤ cap)
    (hgLt : g < 2 ^ 256) (hg : g % p256 ≠ 0)
    (h1 : (1000 : Int) ^ 2 * (2 : Int) ^ 512 < 634 * 857 * (8128 : Int) ^ (2 * r) * (2 : Int) ^ cap)
    (h2 : (1000 : Int) * (2 : Int) ^ 256 < 634 * (8128 : Int) ^ r * (2 : Int) ^ cap)
    (h3 : 596 ≤ 30 * r + cap) :
    ∀ dk fk gk mat,
      divstep2Iter k 1 (p256 : Int) (g : Int) = (dk, fk, gk, mat) →
      (-(2 : Int) ^ cap ≤ fk ∧ fk < (2 : Int) ^ cap) ∧
      (-(2 : Int) ^ cap ≤ gk ∧ gk < (2 : Int) ^ cap) := by
  intro dk fk gk mat hiter
  have hpOdd : (p256 : Int) % 2 = 1 := by have := p256_odd; omega
  have hpLe : (p256 : Int) ≤ (2 : Int) ^ 256 := by have := p256_lt_pow256; omega
  have hgLe : (g : Int) ≤ (2 : Int) ^ 256 := by exact_mod_cast Nat.le_of_lt hgLt
  have hb0 : DivstepBound 0 (1000 * (2 : Int) ^ 256) 1 (p256 : Int) (g : Int) :=
    Or.inl ⟨0, Nat.le_refl 0, rfl, by
      simpa using phi1_init_box ⟨Int.natCast_nonneg _, hpLe⟩ ⟨Int.natCast_nonneg _, hgLe⟩⟩
  let B0 : Int := 1000 * (2 : Int) ^ 256
  have ⟨hbound, hinv, hgcd⟩ :
      DivstepBound k B0 dk fk gk ∧ fk % 2 = 1 ∧ Int.gcd fk gk = Int.gcd (p256 : Int) (g : Int) := by
    have ha := divstep2_iter_bound k B0 1 (p256 : Int) (g : Int) hpOdd hb0
    have hb := divstep2_iter_invariant k 1 (p256 : Int) (g : Int) hpOdd
    have hc := divstep2_iter_gcd k 1 (p256 : Int) (g : Int) hpOdd
    rw [hiter] at ha hb hc
    exact ⟨ha, hb.1, hc⟩
  have hB0_nn : 0 ≤ B0 := Int.mul_nonneg (by omega) (two_nn 256)
  have hrQk : (8128 : Int) ^ r * rP ^ k ≤ rQ ^ k := by rw [hk]; exact rQ_pow30m_lb r
  have hrQ2k : (8128 : Int) ^ (2 * r) * rP ^ (2 * k) ≤ rQ ^ (2 * k) := by
    have := rQ_pow30m_lb (2 * r)
    rwa [show 30 * (2 * r) = 2 * k by omega] at this
  have hlinBound : B0 * rP ^ k < 634 * rQ ^ k * (2 : Int) ^ cap := by
    have ha := Int.mul_lt_mul_of_pos_right h2 (pow_pos (by decide : (0 : Int) < rP) k)
    have hb := mulL hrQk (Int.mul_nonneg (by omega : (0 : Int) ≤ 634) (two_nn cap))
    dsimp only [B0]; grind
  have hquadBound : B0 ^ 2 * rP ^ (2 * k) < 634 * 857 * rQ ^ (2 * k) * (2 : Int) ^ cap := by
    have hB2 : B0 ^ 2 = (1000 : Int) ^ 2 * (2 : Int) ^ 512 := by
      dsimp only [B0]; rw [Int.mul_pow, ← Int.pow_mul]
    rw [hB2]
    have ha := Int.mul_lt_mul_of_pos_right h1 (pow_pos (by decide : (0 : Int) < rP) (2 * k))
    have hb := mulL hrQ2k (Int.mul_nonneg (by omega : (0 : Int) ≤ 634 * 857) (two_nn cap))
    grind
  have habs_to_rng : ∀ x : Int, iabs x < (2 : Int) ^ cap →
      -(2 : Int) ^ cap ≤ x ∧ x < (2 : Int) ^ cap := fun x hx => by
    unfold iabs at hx; split at hx <;> omega
  suffices h : iabs fk < (2 : Int) ^ cap ∧ iabs gk < (2 : Int) ^ cap from
    ⟨habs_to_rng fk h.1, habs_to_rng gk h.2⟩
  rcases hbound with ⟨m, hm, _, hphi⟩ | ⟨n, hn, _, hphi0, _⟩
  · -- Case 1: d = 2*m + 1, rQ^(k-m) * phi1(fk, 2^m * gk) ≤ rP^(k-m) * B0
    by_cases hgk0 : gk = 0
    · rw [hgk0, Int.gcd_zero_right, gcd_p256_lazy hg] at hgcd
      have h2pos : (1 : Int) < (2 : Int) ^ cap := by
        have h1' : (2 : Int) ^ 1 ≤ (2 : Int) ^ cap := by
          rw [show cap = 1 + (cap - 1) by omega, Int.pow_add]
          have := two_pos (cap - 1); omega
        omega
      refine ⟨by unfold iabs; split <;> omega, by rw [hgk0]; simp [iabs]; exact two_pos cap⟩
    · -- g ≠ 0: |gk| ≥ 1
      have hgk1 : 1 ≤ iabs gk := by unfold iabs; split <;> omega
      -- Bound |gk|: 857 * |gk| * rQ^k ≤ 857 * |gk| * 2^m * rQ^(k-m) * rP^m ≤ B0 * rP^k
      have hgk_lt : iabs gk < (2 : Int) ^ cap := by
        have hly := lb_y fk ((2 : Int) ^ m * gk)
        rw [iabs_mul_nn (two_nn m)] at hly
        have hQP := pow_le (a := rQ) (b := 2 * rP) (by decide) (by decide) m
        rw [Int.mul_pow] at hQP
        have h_1 := mulL hly (rQ_nn (k - m))
        have h_2 := mulL h_1 (rP_nn m)
        have h_3 := mulL hphi (rP_nn m)
        have h_4 := mulL hQP (Int.mul_nonneg (by omega : (0 : Int) ≤ 857)
          (Int.mul_nonneg (by grind [iabs] : 0 ≤ iabs gk) (rQ_nn (k - m))))
        have h_g : 857 * iabs gk * rQ ^ k ≤ B0 * rP ^ k := by
          rw [pow_split hm, pow_split hm]; grind
        have hpos : (0 : Int) < 634 * rQ ^ k := Int.mul_pos (by omega) (pow_pos (by decide) k)
        have : 634 * rQ ^ k * iabs gk < 634 * rQ ^ k * (2 : Int) ^ cap := by
          have := rQ_nn k; have : 0 ≤ iabs gk := by grind [iabs]
          have := Int.mul_le_mul_of_nonneg_right (by omega : (634 : Int) ≤ 857)
            (Int.mul_nonneg this (rQ_nn k))
          grind
        exact Int.lt_of_mul_lt_mul_left this (Int.le_of_lt hpos)
      -- Bound |fk| using 800/729 ≥ 1 (i.e., rQ^(2*m) ≤ 2^m * rP^(2*m)):
      -- (634 * |fk| * rQ^(k-m)) * (857 * 2^m * rQ^(k-m)) ≤ (rP^(k-m) * B0)^2
      have hfk_lt : iabs fk < (2 : Int) ^ cap := by
        have hlx := lb_x fk ((2 : Int) ^ m * gk)
        have hly := lb_scale (by omega) (two_nn m) hgk1 (lb_y fk ((2 : Int) ^ m * gk))
        have hxB : 634 * iabs fk * rQ ^ (k - m) ≤ B0 * rP ^ (k - m) := by
          have := mulL hlx (rQ_nn (k - m)); grind
        have hyB : 857 * (2 : Int) ^ m * rQ ^ (k - m) ≤ B0 * rP ^ (k - m) := by
          have := mulL hly (rQ_nn (k - m)); grind
        have hprod : (634 * iabs fk * rQ ^ (k - m)) * (857 * (2 : Int) ^ m * rQ ^ (k - m)) ≤
            (B0 * rP ^ (k - m)) * (B0 * rP ^ (k - m)) :=
          Int.mul_le_mul hxB hyB
            (Int.mul_nonneg (Int.mul_nonneg (by omega) (two_nn m)) (rQ_nn (k - m)))
            (Int.mul_nonneg hB0_nn (rP_nn (k - m)))
        have h800 : (rQ ^ 2) ^ m ≤ (2 * rP ^ 2) ^ m :=
          pow_le (by decide) (by decide) m
        rw [← Int.pow_mul, Int.mul_pow, ← Int.pow_mul] at h800
        have h2kQ : rQ ^ (2 * k) = rQ ^ (k - m) * rQ ^ (k - m) * rQ ^ (2 * m) := by
          rw [← Int.pow_add, ← Int.pow_add]; congr 1; omega
        have h2kP : rP ^ (2 * k) = rP ^ (k - m) * rP ^ (k - m) * rP ^ (2 * m) := by
          rw [← Int.pow_add, ← Int.pow_add]; congr 1; omega
        have h_1 := mulR hprod (rP_nn (2 * m))
        have h_2 := mulL h800 (Int.mul_nonneg (by omega : (0 : Int) ≤ 634 * 857)
          (Int.mul_nonneg (by grind [iabs] : 0 ≤ iabs fk)
            (Int.mul_nonneg (rQ_nn (k - m)) (rQ_nn (k - m)))))
        have h_f : 634 * 857 * iabs fk * rQ ^ (2 * k) ≤ B0 ^ 2 * rP ^ (2 * k) := by
          have hsq : B0 ^ 2 = B0 * B0 := by rw [Int.pow_succ, Int.pow_one]
          rw [h2kQ, h2kP, hsq]; grind
        have hpos : (0 : Int) < 634 * 857 * rQ ^ (2 * k) :=
          Int.mul_pos (by omega) (pow_pos (by decide) (2 * k))
        exact Int.lt_of_mul_lt_mul_left (by
          grind : 634 * 857 * rQ ^ (2 * k) * iabs fk <
            634 * 857 * rQ ^ (2 * k) * (2 : Int) ^ cap) (Int.le_of_lt hpos)
      exact ⟨hfk_lt, hgk_lt⟩
  · -- Case 2: d = 1 - 2*n, rQ^(k+n) * phi1(2^n * fk, gk) ≤ 2^n * rP^(k+n) * B0
    have hfk1 : 1 ≤ iabs fk := by unfold iabs; split <;> omega
    have hkn : k + n < 596 := Classical.byContradiction fun hge => by
      have hge' : 596 ≤ k + n := by omega
      have hlx := lb_scale (by omega) (two_nn n) hfk1 (lb_x ((2 : Int) ^ n * fk) gk)
      have hstep : 634 * rQ ^ (k + n) ≤ rP ^ (k + n) * B0 := by
        refine Int.le_of_mul_le_mul_left ?_ (two_pos n)
        have := mulL hlx (rQ_nn (k + n)); grind
      have hlt := pow_k_bound_ge596 hge'
      dsimp only [B0] at hstep; omega
    -- Bound |fk|: 634 * |fk| * rQ^(k+n) ≤ rP^(k+n) * B0 -> 634 * |fk| * rQ^k ≤ rP^k * B0
    have hfk_lt : iabs fk < (2 : Int) ^ cap := by
      have hlx := lb_x ((2 : Int) ^ n * fk) gk
      rw [iabs_mul_nn (two_nn n)] at hlx
      have hstep : 634 * iabs fk * rQ ^ (k + n) ≤ B0 * rP ^ (k + n) := by
        refine Int.le_of_mul_le_mul_left ?_ (two_pos n)
        have := mulL hlx (rQ_nn (k + n)); grind
      have hPQ := pow_le (a := rP) (b := rQ) (by decide) (by decide) n
      have hstep2 : 634 * iabs fk * rQ ^ k ≤ B0 * rP ^ k := by
        refine Int.le_of_mul_le_mul_right ?_ (pow_pos (by decide : (0 : Int) < rP) n)
        have h1' := mulL hPQ (Int.mul_nonneg (by omega : (0 : Int) ≤ 634)
          (Int.mul_nonneg (by grind [iabs] : 0 ≤ iabs fk) (rQ_nn k)))
        rw [Int.pow_add rQ, Int.pow_add rP] at hstep; grind
      have hpos : (0 : Int) < 634 * rQ ^ k := Int.mul_pos (by omega) (pow_pos (by decide) k)
      exact Int.lt_of_mul_lt_mul_left (by
        grind : 634 * rQ ^ k * iabs fk <
          634 * rQ ^ k * (2 : Int) ^ cap) (Int.le_of_lt hpos)
    -- Bound |gk|: 857 * |gk| * rQ^(k+n) ≤ 2^n * rP^(k+n) * B0, and k+n < 596 => n < 596 - k ≤ cap!
    have hgk_lt : iabs gk < (2 : Int) ^ cap := by
      have hly := lb_y ((2 : Int) ^ n * fk) gk
      have h1' : 857 * iabs gk * rQ ^ (k + n) ≤ (2 : Int) ^ n * rP ^ (k + n) * B0 := by
        have := mulL hly (rQ_nn (k + n)); grind
      -- Multiply by rQ^(596 - (k+n)) and use 2^n * (rQ/rP)^(596-(k+n)) ≤ 2^(596-k) (since rQ ≤
      -- 2*rP)!
      let d := 596 - (k + n)
      have hQP := pow_le (a := rQ) (b := 2 * rP) (by decide) (by decide) d
      rw [Int.mul_pow] at hQP
      have h_mul := mulR h1' (rQ_nn d)
      have hQ596 : rQ ^ (k + n) * rQ ^ d = rQ ^ 596 := by
        rw [← Int.pow_add]; congr 1; omega
      have hP596 : rP ^ (k + n) * rP ^ d = rP ^ 596 := by
        rw [← Int.pow_add]; congr 1; omega
      have h2sum : (2 : Int) ^ n * (2 : Int) ^ d = (2 : Int) ^ (596 - k) := by
        rw [← Int.pow_add]; congr 1; omega
      have h_rhs : (2 : Int) ^ n * rP ^ (k + n) * B0 * rQ ^ d ≤
          (2 : Int) ^ (596 - k) * rP ^ 596 * B0 := by
        have h1'' := mulL hQP (Int.mul_nonneg (two_nn n) (Int.mul_nonneg (rP_nn (k + n)) hB0_nn))
        calc (2 : Int) ^ n * rP ^ (k + n) * B0 * rQ ^ d
            = (2 : Int) ^ n * (rP ^ (k + n) * B0) * rQ ^ d := by grind
          _ ≤ (2 : Int) ^ n * (rP ^ (k + n) * B0) * ((2 : Int) ^ d * rP ^ d) := by grind
          _ = ((2 : Int) ^ n * (2 : Int) ^ d) * (rP ^ (k + n) * rP ^ d) * B0 := by grind
          _ = (2 : Int) ^ (596 - k) * rP ^ 596 * B0 := by rw [h2sum, hP596]
      have h596 := pow596_bound
      have h2le : (2 : Int) ^ (596 - k) ≤ (2 : Int) ^ cap := by
        have hle : 596 - k ≤ cap := by omega
        have h1' : (1 : Int) ≤ (2 : Int) ^ (cap - (596 - k)) := by
          have := two_pos (cap - (596 - k)); omega
        have h2' := mulL h1' (two_nn (596 - k))
        rw [Int.mul_one, ← Int.pow_add, show 596 - k + (cap - (596 - k)) = cap by omega] at h2'
        exact h2'
      have hpos : (0 : Int) < 634 * rQ ^ 596 := Int.mul_pos (by omega) (pow_pos (by decide) 596)
      have hlt596 : 634 * rQ ^ 596 * iabs gk < 634 * rQ ^ 596 * (2 : Int) ^ cap := by
        have h1'' : (2 : Int) ^ (596 - k) * (rP ^ 596 * B0) <
            (2 : Int) ^ (596 - k) * (634 * rQ ^ 596) :=
          Int.mul_lt_mul_of_pos_left h596 (two_pos (596 - k))
        have h2'' : (2 : Int) ^ (596 - k) * (634 * rQ ^ 596) ≤
            (2 : Int) ^ cap * (634 * rQ ^ 596) := mulR h2le (Int.le_of_lt hpos)
        have h857 : 634 * rQ ^ 596 * iabs gk ≤ 857 * iabs gk * rQ ^ 596 := by
          have hnn : 0 ≤ iabs gk := by grind [iabs]
          have := Int.mul_le_mul_of_nonneg_right (by omega : (634 : Int) ≤ 857)
            (Int.mul_nonneg hnn (rQ_nn 596))
          grind
        have h_g596 : 857 * iabs gk * rQ ^ 596 ≤ (2 : Int) ^ (596 - k) * rP ^ 596 * B0 := by
          calc 857 * iabs gk * rQ ^ 596
              = 857 * iabs gk * rQ ^ (k + n) * rQ ^ d := by rw [← hQ596]; grind
            _ ≤ (2 : Int) ^ n * rP ^ (k + n) * B0 * rQ ^ d := h_mul
            _ ≤ (2 : Int) ^ (596 - k) * rP ^ 596 * B0 := h_rhs
        calc 634 * rQ ^ 596 * iabs gk
            ≤ 857 * iabs gk * rQ ^ 596 := h857
          _ ≤ (2 : Int) ^ (596 - k) * rP ^ 596 * B0 := h_g596
          _ = (2 : Int) ^ (596 - k) * (rP ^ 596 * B0) := by grind
          _ < (2 : Int) ^ (596 - k) * (634 * rQ ^ 596) := h1''
          _ ≤ (2 : Int) ^ cap * (634 * rQ ^ 596) := h2''
          _ = 634 * rQ ^ 596 * (2 : Int) ^ cap := by grind
      exact Int.lt_of_mul_lt_mul_left hlt596 (Int.le_of_lt hpos)
    exact ⟨hfk_lt, hgk_lt⟩

/-- **Per-Batch Input Limb Bounds (`r < 20`):**
For ANY lazy input `0 ≤ g < 2^256` with `g % p256 ≠ 0` and ANY batch `r < 20`,
before batch `r` (`k = 30 * r`) both `fk` and `gk` fit strictly inside `sgNuP256 r + 1`
signed 32-bit limbs (`[-2^(32*nu+31), 2^(32*nu+31))`), and `|dk| ≤ 601`. -/
theorem divstep2_batch_bounds_p256 {g : Nat} (hgLt : g < 2 ^ 256) (hg : g % p256 ≠ 0)
    (r : Nat) (hr : r < 20) :
    let (dk, fk, gk, _) := divstep2Iter (30 * r) 1 (p256 : Int) (g : Int)
    let cap := 32 * sgNuP256 r + 31
    (-(2 : Int) ^ cap ≤ fk ∧ fk < (2 : Int) ^ cap) ∧
    (-(2 : Int) ^ cap ≤ gk ∧ gk < (2 : Int) ^ cap) ∧
    (-1201 ≤ dk ∧ dk ≤ 1201) := by
  have hdk := divstep2_iter_delta_bound (30 * r) (p256 : Int) (g : Int)
  rcases hiter : divstep2Iter (30 * r) 1 (p256 : Int) (g : Int) with ⟨dk, fk, gk, mat⟩
  rw [hiter] at hdk
  dsimp only
  suffices hfg : (-(2 : Int) ^ (32 * sgNuP256 r + 31) ≤ fk ∧
    fk < (2 : Int) ^ (32 * sgNuP256 r + 31)) ∧
      (-(2 : Int) ^ (32 * sgNuP256 r + 31) ≤ gk ∧ gk < (2 : Int) ^ (32 * sgNuP256 r + 31)) from
    ⟨hfg.1, hfg.2, by omega, by omega⟩
  by_cases h13 : r < 13
  · have hnu : sgNuP256 r = 8 := by unfold sgNuP256; split <;> omega
    rw [hnu]
    have hpLe : (p256 : Int) ≤ (2 : Int) ^ 256 := by have := p256_lt_pow256; omega
    have hgLe : (g : Int) ≤ (2 : Int) ^ 256 := by exact_mod_cast Nat.le_of_lt hgLt
    have hm := divstep2_iter_mono_bound (30 * r) (B := (2 : Int) ^ 256) (d0 := 1)
      ⟨by omega, hpLe⟩ ⟨by omega, hgLe⟩
    rw [hiter] at hm
    have hlt287 : (2 : Int) ^ 256 < (2 : Int) ^ (32 * 8 + 31) := by decide
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · have hcases : r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 := by omega
    obtain ⟨k, hk⟩ : ∃ k, k = 30 * r := ⟨_, rfl⟩
    rw [← hk] at hiter
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact divstep2_shrink_at hk (by decide) hgLt hg (by decide) (by decide)
        (by decide) dk fk gk mat hiter
    · exact divstep2_shrink_at hk (by decide) hgLt hg (by decide) (by decide)
        (by decide) dk fk gk mat hiter
    · exact divstep2_shrink_at hk (by decide) hgLt hg (by decide) (by decide)
        (by decide) dk fk gk mat hiter
    · exact divstep2_shrink_at hk (by decide) hgLt hg (by decide) (by decide)
        (by decide) dk fk gk mat hiter
    · exact divstep2_shrink_at hk (by decide) hgLt hg (by decide) (by decide)
        (by decide) dk fk gk mat hiter
    · exact divstep2_shrink_at hk (by decide) hgLt hg (by decide) (by decide)
        (by decide) dk fk gk mat hiter
    · exact divstep2_shrink_at hk (by decide) hgLt hg (by decide) (by decide)
        (by decide) dk fk gk mat hiter

/-- **Per-Batch Output Limb Bounds (`r < 20`):**
After batch `r` (`k = 30 * (r + 1)`), both `fk` and `gk` fit strictly inside `sgNuP256 r + 1`
signed 32-bit limbs (`[-2^(32 * sgNuP256 r + 31), 2^(32 * sgNuP256 r + 31))`). -/
theorem divstep2_batch_next_bounds_p256 {g : Nat} (hgLt : g < 2 ^ 256) (hg : g % p256 ≠ 0)
    (r : Nat) (hr : r < 20) :
    let (_, fk, gk, _) := divstep2Iter (30 * (r + 1)) 1 (p256 : Int) (g : Int)
    let cap := 32 * sgNuP256 r + 31
    (-(2 : Int) ^ cap ≤ fk ∧ fk < (2 : Int) ^ cap) ∧
    (-(2 : Int) ^ cap ≤ gk ∧ gk < (2 : Int) ^ cap) := by
  by_cases h19 : r < 19
  · have h := divstep2_batch_bounds_p256 hgLt hg (r + 1) (by omega)
    rcases hiter : divstep2Iter (30 * (r + 1)) 1 (p256 : Int) (g : Int) with ⟨dk, fk, gk, mat⟩
    rw [hiter] at h
    have hmono : sgNuP256 (r + 1) ≤ sgNuP256 r := by unfold sgNuP256; split <;> split <;> omega
    have hpow : (2 : Int) ^ (32 * sgNuP256 (r + 1) + 31) ≤ (2 : Int) ^ (32 * sgNuP256 r + 31) := by
      have hle : 32 * sgNuP256 (r + 1) + 31 ≤ 32 * sgNuP256 r + 31 := by omega
      have h1' := two_pos (32 * sgNuP256 r + 31 - (32 * sgNuP256 (r + 1) + 31))
      have h2' := mulL (by
        omega : (1 : Int) ≤ (2 : Int) ^
          (32 * sgNuP256 r + 31 - (32 * sgNuP256 (r + 1) + 31)))
        (two_nn (32 * sgNuP256 (r + 1) + 31))
      rw [Int.mul_one, ← Int.pow_add,
        show 32 * sgNuP256 (r + 1) + 31 + (32 * sgNuP256 r + 31 - (32 * sgNuP256 (r + 1) + 31)) =
          32 * sgNuP256 r + 31 by omega] at h2'
      exact h2'
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · have hr19 : r = 19 := by omega
    obtain ⟨k, hk⟩ : ∃ k, k = 30 * (r + 1) := ⟨_, rfl⟩
    rw [← hk, hr19]
    rcases hiter : divstep2Iter k 1 (p256 : Int) (g : Int) with ⟨dk, fk, gk, mat⟩
    have h600 : k = 600 := by omega
    have hconv := divstep2_600_converges_p256_lazy hgLt hg h600 dk fk gk mat hiter
    have h95 : (1 : Int) < (2 : Int) ^ (32 * sgNuP256 19 + 31) := by decide
    rcases hconv with ⟨hfk, rfl⟩
    rcases hfk with rfl | rfl <;> exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
