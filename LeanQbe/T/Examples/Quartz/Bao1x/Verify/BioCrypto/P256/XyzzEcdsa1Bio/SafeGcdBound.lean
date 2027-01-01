/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256SafeGcdMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SwarDivstepMath

/-!
# P-256 20-Batch SafeGCD Round Limb Bounds & `mDivstep2N` Bridge (`XyzzEcdsa1Bio.SafeGcdBound`)

Proves:
1. Exact correspondence between `SwarDivstepMath.mDivstep2N` (firmware `m = -delta - 1/2`) and
   `Concurrency.divstep2Iter` (Bernstein-Yang `d = -(2*m + 1)`), plus elementary `divstep2Iter`
   bounds and batch composition.
2. Unconditional intermediate size-shrinking theorem **`divstep2_round_limb_bound_p256`**:
   for EVERY `0 < g0 < p256` and EVERY SafeGCD batch index `b ≤ 20`, after `30 * b` steps of
   `divstep2Iter`, both `f_{30b}` and `g_{30b}` strictly fit in `sgLimbs b + 1` signed 32-bit
   limbs (`|f|, |g| < 2^(32 * (sgLimbs b + 1) - 1)`), where `sgLimbs b = min 8 ((19 - b) / 2 + 3)`
   for `b < 20` and `sgLimbs 20 = 3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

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
    phi1 (c * x) (c * y) = c * phi1 x y :=
  phi1Aux_scale hc facets x y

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
  unfold checkVecAt at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hdet, hw1⟩, hw2⟩, hsum⟩
  let a1 := (getSF idx).1; let b1 := (getSF idx).2
  let a2 := (getSF ((idx + 1) % 30)).1; let b2 := (getSF ((idx + 1) % 30)).2
  let det := a1 * b2 - a2 * b1; let w1 := u * b2 - a2 * v; let w2 := a1 * v - u * b1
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

/-- Strengthened `DivstepBound` carrying the swap-entry `I2` bound `857 * 2^n * rQ^(k-1-n) ≤ ...`,
which cancels `n` completely for intermediate `|g_k|` bounds! -/
private noncomputable def DivstepBound2 (k : Nat) (B0 d f g : Int) : Prop :=
  (∃ m : Nat, m ≤ k ∧ d = 2 * m + 1 ∧
    rQ ^ (k - m) * phi1 f ((2 : Int) ^ m * g) ≤ rP ^ (k - m) * B0) ∨
  (∃ n : Nat, 1 ≤ n ∧ n ≤ k - 1 ∧ d = 1 - 2 * n ∧
    857 * (2 : Int) ^ n * rQ ^ (k - 1 - n) ≤ rP ^ (k - 1 - n) * B0 ∧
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

private theorem divstep2_step_bound2 {k : Nat} {B0 d f g : Int} (hf : f % 2 = 1)
    (hb : DivstepBound2 k B0 d f g) :
    let (d', f', g') := divstep2Spec d f g
    DivstepBound2 (k + 1) B0 d' f' g' := by
  unfold divstep2Spec
  rcases hb with ⟨m, hm, hd, hphi⟩ | ⟨n, hn, hnk, hd, hi2, hphi0, hphi1⟩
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
        have hsc := phi1_scale (c := 2) (by omega) g ((g - f) / 2); rw [h2g] at hsc
        have h1 := mulL hlin (rQ_nn k); rw [hsc] at h1
        have := mulL hphi (by decide : (0 : Int) ≤ 2 * rP)
        rw [Int.pow_succ, Int.pow_succ]; grind
      | succ m' =>
        right
        have hlb : 857 * (2 : Int) ^ (m' + 1) ≤ phi1 f ((2 : Int) ^ (m' + 1) * g) := by
          have hy := lb_y f ((2 : Int) ^ (m' + 1) * g)
          rw [iabs_mul_nn (two_nn (m' + 1))] at hy
          have hg1 : 1 ≤ iabs g := by unfold iabs; omega
          have h1 := mulL (mulL hg1 (two_nn (m' + 1))) (by decide : (0 : Int) ≤ 857)
          rw [Int.mul_one] at h1; omega
        have hi2' : 857 * (2 : Int) ^ (m' + 1) * rQ ^ (k + 1 - 1 - (m' + 1)) ≤
            rP ^ (k + 1 - 1 - (m' + 1)) * B0 := by
          rw [show k + 1 - 1 - (m' + 1) = k - (m' + 1) by omega]
          have := mulR hlb (rQ_nn (k - (m' + 1))); grind
        exact ⟨m' + 1, by omega, by omega, by omega, hi2',
          swap_succ_branch (by omega) hm (Or.inl rfl) (by grind [Int.pow_succ]) hphi,
          swap_succ_branch (by omega) hm (Or.inr rfl) (by grind [Int.pow_succ]) hphi⟩
    · simp only [hg, and_false, ↓reduceIte]
      rw [show g % 2 = 0 by omega, Int.zero_mul, Int.add_zero]
      left; refine ⟨m + 1, by omega, by omega, ?_⟩
      rw [show k + 1 - (m + 1) = k - m by omega,
        show (2 : Int) ^ (m + 1) * (g / 2) = (2 : Int) ^ m * g from by
          have hg2 : 2 * (g / 2) = g := by omega
          rw [Int.pow_succ, Int.mul_assoc, hg2]]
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
      have hi2' : 857 * (2 : Int) ^ (n1 + 1) * rQ ^ (k + 1 - 1 - (n1 + 1)) ≤
          rP ^ (k + 1 - 1 - (n1 + 1)) * B0 := by
        rw [show k + 1 - 1 - (n1 + 1) = (k - 1 - (n1 + 2)) + 2 by omega,
          Int.pow_add rQ, Int.pow_add rP]
        have hq2 : rQ ^ 2 ≤ 2 * rP ^ 2 := by decide
        have h1 :=
          mulL hq2 (Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 857) (two_nn (n1 + 1)))
          (rQ_nn (k - 1 - (n1 + 2))))
        have h2 := mulR hi2 (rP_nn 2)
        rw [Int.pow_succ 2 (n1 + 1)] at h2
        grind
      exact Or.inr ⟨n1 + 1, by omega, by omega, by omega, hi2',
        hstep _ (g % 2) (by omega) (by omega) h2g,
        hstep _ (N - 2 + g % 2) (by omega) (by omega) (by grind)⟩

private theorem divstep2_iter_bound2 (k : Nat) (B0 d0 f0 g0 : Int)
    (hf0 : f0 % 2 = 1) (hb0 : DivstepBound2 0 B0 d0 f0 g0) :
    let (dk, fk, gk, _) := divstep2Iter k d0 f0 g0
    DivstepBound2 k B0 dk fk gk := by
  induction k with
  | zero => exact hb0
  | succ k ih =>
    have hinv := divstep2_iter_invariant k d0 f0 g0 hf0
    rcases hiter : divstep2Iter k d0 f0 g0 with ⟨dk, fk, gk, _⟩
    rw [hiter] at ih hinv
    simp only [divstep2Iter, hiter]
    exact divstep2_step_bound2 hinv.1 ih

private theorem pow60_step : rP ^ 60 * (2 : Int) ^ 25 ≤ rQ ^ 60 := by unfold rP rQ; decide
private theorem pow60_step16 : rP ^ 60 * (2 : Int) ^ 16 ≤ rQ ^ 60 := by unfold rP rQ; decide

private theorem pow600_bound :
    (4 : Int) ^ 8 * (rP ^ 600 * (2 : Int) ^ 256) ≤ 3 ^ 8 * rQ ^ 600 := by
  have h75 : (4 : Int) * (rP ^ 75 * (2 : Int) ^ 32) ≤ 3 * rQ ^ 75 := by unfold rP rQ; decide
  have h := pow_le (Int.mul_nonneg (by omega) (Int.mul_nonneg (rP_nn 75) (two_nn 32))) h75 8
  rwa [Int.mul_pow, Int.mul_pow, Int.mul_pow, ← Int.pow_mul, ← Int.pow_mul, ← Int.pow_mul] at h

private theorem single_bound_step (s : Nat) (hs : s ≤ 4) :
    rP ^ (300 + 60 * s) * (946 * (2 : Int) ^ 256) <
      634 * (2 : Int) ^ (255 - 32 * s) * rQ ^ (300 + 60 * s) := by
  have hpow : (rP ^ 60 * (2 : Int) ^ 25) ^ (5 + s) ≤ (rQ ^ 60) ^ (5 + s) :=
    pow_le (Int.mul_nonneg (rP_nn 60) (two_nn 25)) pow60_step (5 + s)
  rw [Int.mul_pow, ← Int.pow_mul, ← Int.pow_mul, ← Int.pow_mul] at hpow
  have heq : 60 * (5 + s) = 300 + 60 * s := by omega
  rw [heq] at hpow
  have hmul := mulR hpow (by decide : (0 : Int) ≤ 946)
  have h2split : 25 * (5 + s) + (255 - 32 * s) ≥ 257 := by omega
  have h2pow : (2 : Int) ^ 257 ≤ (2 : Int) ^ (25 * (5 + s)) * (2 : Int) ^ (255 - 32 * s) := by
    rw [← Int.pow_add]
    have h1 := pow_le (by omega : (0 : Int) ≤ 1) (by omega : (1 : Int) ≤ 2)
      (25 * (5 + s) + (255 - 32 * s) - 257)
    rw [Int.one_pow] at h1
    have h2 := mulL h1 (two_nn 257)
    rw [Int.mul_one, ← Int.pow_add, Nat.add_sub_of_le h2split] at h2
    exact h2
  have h257 : (2 : Int) ^ 257 = 2 * (2 : Int) ^ 256 := by grind [Int.pow_succ]
  have hcoef : (946 : Int) < 634 * 2 := by decide
  have hA := mulL h2pow (Int.mul_nonneg (by decide : (0 : Int) ≤ 634) (rP_nn (300 + 60 * s)))
  have hB := mulR hpow (Int.mul_nonneg (by decide : (0 : Int) ≤ 634) (two_nn (255 - 32 * s)))
  have hpos : (0 : Int) < (2 : Int) ^ (25 * (5 + s)) := two_pos _
  have hpos2 : (0 : Int) < rP ^ (300 + 60 * s) * (2 : Int) ^ 256 :=
    Int.mul_pos (pow_pos (by decide) _) (two_pos 256)
  have hlt1 : rP ^ (300 + 60 * s) * (946 * (2 : Int) ^ 256) <
      634 * (rP ^ (300 + 60 * s) * (2 : Int) ^ 257) := by
    rw [h257]; grind
  refine Int.lt_of_lt_of_le hlt1 ?_
  refine Int.le_of_mul_le_mul_left ?_ hpos
  have h1 : (2 : Int) ^ (25 * (5 + s)) * (634 * (rP ^ (300 + 60 * s) * (2 : Int) ^ 257)) ≤
      (2 : Int) ^ (25 * (5 + s)) *
        (634 * (rP ^ (300 + 60 * s) * ((2 : Int) ^ (25 * (5 + s)) * (2 : Int) ^ (255 - 32 * s)))) :=
    mulL (by grind) (two_nn _)
  have h2 : (2 : Int) ^ (25 * (5 + s)) *
        (634 * (rP ^ (300 + 60 * s) * ((2 : Int) ^ (25 * (5 + s)) * (2 : Int) ^ (255 - 32 * s)))) ≤
      (2 : Int) ^ (25 * (5 + s)) * (634 * (2 : Int) ^ (255 - 32 * s) * rQ ^ (300 + 60 * s)) := by
    have := mulL hB (two_nn (25 * (5 + s))); grind
  exact Int.le_trans h1 h2

private theorem double_bound_step (s : Nat) (hs : s ≤ 4) :
    rP ^ (599 + 120 * s) * (946 * (2 : Int) ^ 256) ^ 2 <
      634 * 857 * (2 : Int) ^ (255 - 32 * s) * rQ ^ (599 + 120 * s) := by
  have hstep16 : (rP ^ 60 * (2 : Int) ^ 16) ^ (2 * s) ≤ (rQ ^ 60) ^ (2 * s) :=
    pow_le (Int.mul_nonneg (rP_nn 60) (two_nn 16)) pow60_step16 (2 * s)
  rw [Int.mul_pow, ← Int.pow_mul, ← Int.pow_mul, ← Int.pow_mul] at hstep16
  rw [show 60 * (2 * s) = 120 * s by omega, show 16 * (2 * s) = 32 * s by omega] at hstep16
  have hbase : rP ^ 599 * (946 * (2 : Int) ^ 256) ^ 2 <
      634 * 857 * (2 : Int) ^ 255 * rQ ^ 599 := by
    refine Int.lt_of_mul_lt_mul_left ?_ (by decide : (0 : Int) ≤ (4 : Int) ^ 8 * rP)
    have hpow := mulR pow600_bound (Int.mul_nonneg (by decide : (0 : Int) ≤ 946 ^ 2) (two_nn 256))
    have hcoef : (3 : Int) ^ 8 * (946 ^ 2 * 2 * rQ) < (4 : Int) ^ 8 * (634 * 857 * rP) := by
      unfold rP rQ; decide
    have hlt := Int.mul_lt_mul_of_pos_right hcoef
      (Int.mul_pos (two_pos 255) (pow_pos (by decide : (0 : Int) < rQ) 599))
    have h600 : rP ^ 600 = rP * rP ^ 599 := by rw [Int.pow_succ]; grind
    have hq600 : rQ ^ 600 = rQ * rQ ^ 599 := by rw [Int.pow_succ]; grind
    have h256 : (2 : Int) ^ 256 = 2 * (2 : Int) ^ 255 := by grind [Int.pow_succ]
    rw [Int.mul_pow, show ((2 : Int) ^ 256) ^ 2 = (2 : Int) ^ 256 * (2 : Int) ^ 256 by grind]
    rw [h600, hq600] at hpow
    rw [h256] at hpow ⊢
    grind
  have h2split : (2 : Int) ^ 255 = (2 : Int) ^ (32 * s) * (2 : Int) ^ (255 - 32 * s) := by
    rw [← Int.pow_add, Nat.add_sub_of_le (by omega)]
  have h1 :=
    Int.mul_lt_mul_of_pos_right hbase (pow_pos (by decide) (120 * s) : (0 : Int) < rP ^ (120 * s))
  have h2 := mulL hstep16 (Int.mul_nonneg (by decide : (0 : Int) ≤ 634 * 857)
    (Int.mul_nonneg (two_nn (255 - 32 * s)) (rQ_nn 599)))
  rw [Int.pow_add rP 599 (120 * s), Int.pow_add rQ 599 (120 * s)]
  rw [h2split] at h1
  grind

@[expose] public section

/-- Firmware active limb count parameter `n_fg` at SafeGCD batch `b` (`0 ≤ b ≤ 20`):
matches `min 8 ((19 - b) / 2 + 3)` for `b < 20` and `3` for `b = 20`. -/
noncomputable def sgLimbs (b : Nat) : Nat :=
  if b < 10 then 8
  else if b < 12 then 7
  else if b < 14 then 6
  else if b < 16 then 5
  else if b < 18 then 4
  else 3

theorem sgLimbs_eq_formula {b : Nat} (hb : b < 20) :
    sgLimbs b = min 8 ((19 - b) / 2 + 3) := by
  unfold sgLimbs; repeat (split <;> try omega)

theorem sgLimbs_anti {b1 b2 : Nat} (h : b1 ≤ b2) : sgLimbs b2 ≤ sgLimbs b1 := by
  unfold sgLimbs; repeat (split <;> try omega)

/-- Elementary `divstep2Iter` invariants (`d` odd, `|d| ≤ |d0| + 2k`, `f` odd,
`|f|, |g| ≤ max |f0| |g0|`, and matrix row L1 norms `≤ 2^k`). -/
theorem divstep2Iter_basic_props (k : Nat) (d f g : Int) (hd : d % 2 = 1) (hf : f % 2 = 1) :
    ∀ dk fk gk mk, divstep2Iter k d f g = (dk, fk, gk, mk) →
      dk % 2 = 1 ∧ dk.natAbs ≤ d.natAbs + 2 * k ∧ fk % 2 = 1 ∧
      fk.natAbs ≤ max f.natAbs g.natAbs ∧ gk.natAbs ≤ max f.natAbs g.natAbs ∧
      mk.u.natAbs + mk.v.natAbs ≤ 2 ^ k ∧ mk.q.natAbs + mk.r.natAbs ≤ 2 ^ k := by
  have hi2 : ∀ x : Int, (2 * x).natAbs = 2 * x.natAbs := fun x => by
    rw [Int.natAbs_mul]; rfl
  have hisub : ∀ x y : Int, (-x + y).natAbs ≤ x.natAbs + y.natAbs := fun x y =>
    Nat.le_trans (Int.natAbs_add_le (-x) y) (by rw [Int.natAbs_neg]; exact Nat.le_refl _)
  have havg : ∀ (a b : Int) (M : Nat), a.natAbs ≤ M → b.natAbs ≤ M →
      ((a + b) / 2).natAbs ≤ M ∧ ((a - b) / 2).natAbs ≤ M ∧ (a / 2).natAbs ≤ M :=
        fun a b M ha hb => by
    refine ⟨?_, ?_, ?_⟩ <;> omega
  induction k with
  | zero =>
    intro dk fk gk mk h0
    simp only [divstep2Iter, Prod.mk.injEq] at h0
    rcases h0 with ⟨rfl, rfl, rfl, rfl⟩
    simp only [DivstepMat.id, Nat.mul_zero, Nat.add_zero, Nat.pow_zero]
    refine ⟨hd, by omega, hf, by omega, by omega, by decide, by decide⟩
  | succ k ih =>
    intro dk' fk' gk' mk' hsucc
    rcases h : divstep2Iter k d f g with ⟨dk, fk, gk, mk⟩
    rcases ih dk fk gk mk h with ⟨hdk, hdb, hfk, hfb, hgb, huv, hqr⟩
    simp only [divstep2Iter, h, divstep2Spec, divstep2MatStep, DivstepMat.mul] at hsucc
    by_cases h1 : 0 < dk ∧ gk % 2 = 1
    · rw [ite_eq_left h1, ite_eq_left h1.2, ite_eq_left h1.1] at hsucc
      simp only [Prod.mk.injEq] at hsucc
      rcases hsucc with ⟨rfl, rfl, rfl, rfl⟩
      simp only [Nat.pow_succ, Int.zero_mul, Int.zero_add, Int.one_mul, Int.neg_mul]
      refine ⟨by omega, by omega, h1.2, hgb, (havg gk fk _ hgb hfb).2.1,
        by rw [hi2, hi2]; omega,
        by have := hisub mk.u mk.q; have := hisub mk.v mk.r; omega⟩
    · rw [ite_eq_right h1] at hsucc
      by_cases hg : gk % 2 = 1
      · have hnd : ¬ 0 < dk := by omega
        rw [ite_eq_left hg, ite_eq_right hnd, hg] at hsucc
        simp only [Prod.mk.injEq] at hsucc
        rcases hsucc with ⟨rfl, rfl, rfl, rfl⟩
        simp only [Nat.pow_succ, Int.zero_mul, Int.add_zero, Int.one_mul]
        refine ⟨by omega, by clear h huv hqr hfb hgb; omega, hfk, hfb, (havg gk fk _ hgb hfb).1,
          by rw [hi2, hi2]; omega,
          by have := Int.natAbs_add_le mk.u mk.q; have := Int.natAbs_add_le mk.v mk.r; omega⟩
      · have hg0 : gk % 2 = 0 := by omega
        rw [ite_eq_right hg, hg0] at hsucc
        simp only [Prod.mk.injEq] at hsucc
        rcases hsucc with ⟨rfl, rfl, rfl, rfl⟩
        simp only [Nat.pow_succ, Int.zero_mul, Int.add_zero, Int.zero_add, Int.one_mul]
        refine ⟨by omega, by clear h huv hqr hfb hgb; omega, hfk, hfb, (havg gk fk _ hgb hfb).2.2,
          by rw [hi2, hi2]; omega, by omega⟩

theorem divstep2Iter_apply_eq (k : Nat) (d f g : Int) (hf : f % 2 = 1) :
    ∀ dk fk gk mk, divstep2Iter k d f g = (dk, fk, gk, mk) →
      mk.u * f + mk.v * g = (2 ^ k : Int) * fk ∧
      mk.q * f + mk.r * g = (2 ^ k : Int) * gk := by
  intro dk fk gk mk h
  have hinv := divstep2_iter_invariant k d f g hf
  rw [h] at hinv
  simpa [DivstepMat.apply] using hinv.2.2

/-- Exact composition law for `divstep2Iter`. -/
theorem divstep2Iter_add (k1 k2 : Nat) (d f g : Int) :
    ∀ d1 f1 g1 m1 d2 f2 g2 m2,
      divstep2Iter k1 d f g = (d1, f1, g1, m1) →
      divstep2Iter k2 d1 f1 g1 = (d2, f2, g2, m2) →
      divstep2Iter (k1 + k2) d f g = (d2, f2, g2, m2.mul m1) := by
  intro d1 f1 g1 m1
  induction k2 with
  | zero =>
    intro d2 f2 g2 m2 h1 h2
    simp only [divstep2Iter, Prod.mk.injEq] at h2
    rcases h2 with ⟨rfl, rfl, rfl, rfl⟩
    simp [h1, DivstepMat.mul, DivstepMat.id]
  | succ k2 ih =>
    intro d2' f2' g2' m2' h1 h2'
    rcases h2 : divstep2Iter k2 d1 f1 g1 with ⟨d2, f2, g2, m2⟩
    have hih := ih d2 f2 g2 m2 h1 h2
    simp only [divstep2Iter, h2] at h2'
    rw [show k1 + (k2 + 1) = (k1 + k2) + 1 by omega]
    simp only [divstep2Iter, hih]
    rcases hsp : divstep2Spec d2 f2 g2 with ⟨d3, f3, g3⟩
    simp only [hsp, Prod.mk.injEq] at h2'
    rcases h2' with ⟨rfl, rfl, rfl, rfl⟩
    simp only [DivstepMat.mul]
    congr 1; grind

/-- Exact equivalence between `SwarDivstepMath.mDivstep2N` (firmware `m`) and
`Concurrency.divstep2Iter` (Bernstein-Yang `d = -(2*m + 1)`). -/
theorem mDivstep2N_eq_divstep2Iter (k : Nat) (m f g : Int) :
    let s := mDivstep2N k ⟨m, f, g, SwarMat.id⟩
    ∀ dk fk gk mk,
      divstep2Iter k (-(2 * m + 1)) f g = (dk, fk, gk, mk) →
      -(2 * s.m + 1) = dk ∧ s.f = fk ∧ s.g = gk ∧
      s.mat.u = mk.u ∧ s.mat.v = mk.v ∧ s.mat.q = mk.q ∧ s.mat.r = mk.r := by
  intro s dk fk gk mk h0
  have hby := mDivstep2N_equiv_byDivstep2N k ⟨m, f, g, SwarMat.id⟩
  have hiter : ∀ (n : Nat) (d f g : Int) (dn fn gn : Int) (mn : DivstepMat),
      divstep2Iter n d f g = (dn, fn, gn, mn) →
      let b := byDivstep2N n ⟨d, f, g, SwarMat.id⟩
      b.m = dn ∧ b.f = fn ∧ b.g = gn ∧
      b.mat.u = mn.u ∧ b.mat.v = mn.v ∧ b.mat.q = mn.q ∧ b.mat.r = mn.r := by
    intro n
    induction n with
    | zero =>
      intro d f g dn fn gn mn h
      simp only [divstep2Iter, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      simp [byDivstep2N, SwarMat.id, DivstepMat.id]
    | succ n ih =>
      intro d f g dn' fn' gn' mn' hsucc
      dsimp only
      have hcomp : byDivstep2N (n + 1) ⟨d, f, g, SwarMat.id⟩ =
          byDivstep2Step (byDivstep2N n ⟨d, f, g, SwarMat.id⟩) := by
        have h1 : ∀ (t : Nat) (s : DivstepState),
            byDivstep2N (t + 1) s = byDivstep2Step (byDivstep2N t s) := by
          intro t; induction t with
          | zero => intro s; rfl
          | succ t ih' => intro s; exact ih' (byDivstep2Step s)
        exact h1 n _
      rw [hcomp]
      rcases h0' : divstep2Iter n d f g with ⟨dn, fn, gn, mn⟩
      have hih := ih d f g dn fn gn mn h0'
      rcases hb : byDivstep2N n ⟨d, f, g, SwarMat.id⟩ with ⟨bm, bf, bg, ⟨bu, bv, bq, br⟩⟩
      simp only [hb] at hih
      rcases hih with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      simp only [divstep2Iter, h0', divstep2Spec, divstep2MatStep, DivstepMat.mul] at hsucc
      simp only [byDivstep2Step]
      by_cases h1 : 0 < bm ∧ bg % 2 = 1
      · have h1' : bm > 0 ∧ bg % 2 ≠ 0 := by omega
        rw [ite_eq_left h1, ite_eq_left h1.2, ite_eq_left h1.1] at hsucc
        rw [ite_eq_left h1']
        simp only [Prod.mk.injEq] at hsucc; rcases hsucc with ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨rfl, rfl, rfl, by grind, by grind, by grind, by grind⟩
      · have h1' : ¬ (bm > 0 ∧ bg % 2 ≠ 0) := by omega
        rw [ite_eq_right h1] at hsucc; rw [ite_eq_right h1']
        by_cases hg : bg % 2 = 1
        · have hg' : bg % 2 ≠ 0 := by omega
          have hnd : ¬ 0 < bm := by omega
          rw [ite_eq_left hg, ite_eq_right hnd, hg, Int.one_mul] at hsucc
          rw [ite_eq_left hg']
          simp only [Prod.mk.injEq] at hsucc; rcases hsucc with ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨rfl, rfl, rfl, by grind, by grind, by grind, by grind⟩
        · have hg0 : bg % 2 = 0 := by omega
          have hg' : ¬ bg % 2 ≠ 0 := by omega
          rw [ite_eq_right hg, hg0, Int.zero_mul, Int.add_zero] at hsucc
          rw [ite_eq_right hg']
          simp only [Prod.mk.injEq] at hsucc; rcases hsucc with ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨rfl, rfl, rfl, by grind, by grind, by grind, by grind⟩
  have h1 := hiter k (-(2 * m + 1)) f g dk fk gk mk h0
  simp only [DivstepState.toBY] at hby
  rw [hby] at h1
  exact h1

private theorem int_gcd_eq_one_of_isPrime {p g : Nat} (hp : ∀ d, d ∣ p → d = 1 ∨ d = p)
    (hg0 : 0 < g) (hglt : g < p) : Int.gcd (p : Int) (g : Int) = 1 := by
  simp only [Int.gcd, Int.natAbs_natCast]
  rcases hp _ (Nat.gcd_dvd_left p g) with h1 | hpeq
  · exact h1
  · have hdvd := Nat.gcd_dvd_right p g; rw [hpeq] at hdvd
    exact absurd (Nat.le_of_dvd hg0 hdvd) (Nat.not_le_of_lt hglt)

private theorem divstep2_iter_gcd_of_prime {p g k : Nat} {dk fk gk : Int} {mk : DivstepMat}
    (hp : ∀ d, d ∣ p → d = 1 ∨ d = p) (hpOdd : (p : Int) % 2 = 1) (hg0 : 0 < g) (hglt : g < p)
    (hiter : divstep2Iter k 1 (p : Int) (g : Int) = (dk, fk, gk, mk)) :
    Int.gcd fk gk = 1 := by
  have hcop := int_gcd_eq_one_of_isPrime hp hg0 hglt
  have hgcd := divstep2_iter_gcd k 1 (p : Int) (g : Int) hpOdd
  rw [hiter, hcop] at hgcd; exact hgcd

/-- **Unconditional P-256 SafeGCD Round Limb Bound:**
For ANY `0 < g0 < p256` and ANY batch `b ≤ 20`, after `30 * b` steps of `divstep2Iter` from
`(1, p256, g0)`:
- `|fk| < 2^(32 * (sgLimbs b + 1) - 1)` and `|gk| < 2^(32 * (sgLimbs b + 1) - 1)`,
so both `fk` and `gk` strictly fit in `sgLimbs b + 1` signed 32-bit limbs. -/
theorem divstep2_round_limb_bound (M : Nat) (hMprime : ∀ d, d ∣ M → d = 1 ∨ d = M)
    (hMOdd : (M : Int) % 2 = 1) (hMLt256 : (M : Int) < (2 : Int) ^ 256)
    {g0 : Nat} (hg0 : 0 < g0) (hgLt : g0 < M)
    (b : Nat) (hb : b ≤ 20) :
    ∀ dk fk gk mk,
      divstep2Iter (30 * b) 1 (M : Int) (g0 : Int) = (dk, fk, gk, mk) →
      -((2 : Int) ^ (32 * (sgLimbs b + 1) - 1)) ≤ fk ∧
      fk < (2 : Int) ^ (32 * (sgLimbs b + 1) - 1) ∧
      -((2 : Int) ^ (32 * (sgLimbs b + 1) - 1)) ≤ gk ∧
      gk < (2 : Int) ^ (32 * (sgLimbs b + 1) - 1) ∧
      fk % 2 = 1 ∧ dk % 2 = 1 ∧ dk.natAbs ≤ 1 + 60 * b := by
  intro dk fk gk mk hiter
  have hpOdd : (M : Int) % 2 = 1 := hMOdd
  have hbasic := divstep2Iter_basic_props (30 * b) 1 (M : Int) (g0 : Int) rfl hpOdd
    dk fk gk mk hiter
  have hdkB : dk.natAbs ≤ 1 + 60 * b := by have := hbasic.2.1; omega
  suffices hfit : iabs fk < (2 : Int) ^ (32 * (sgLimbs b + 1) - 1) ∧
      iabs gk < (2 : Int) ^ (32 * (sgLimbs b + 1) - 1) by
    unfold iabs at hfit
    exact ⟨by omega, by omega, by omega, by omega, hbasic.2.2.1, hbasic.1, hdkB⟩
  have hiabs_nn : ∀ x : Int, 0 ≤ iabs x := fun x => by unfold iabs; omega
  by_cases hb10 : b < 10
  · have hsg : sgLimbs b = 8 := by unfold sgLimbs; simp [hb10]
    rw [hsg]
    have hpLt : (M : Int) < (2 : Int) ^ 287 := by
      have h1 : (M : Int) < (2 : Int) ^ 256 := hMLt256
      have h2 : (2 : Int) ^ 256 ≤ (2 : Int) ^ 287 := by
        have h := pow_le (by omega : (0 : Int) ≤ 1) (by omega : (1 : Int) ≤ 2) 31
        rw [Int.one_pow] at h
        have hm := mulL h (two_nn 256)
        rwa [Int.mul_one, ← Int.pow_add] at hm
      omega
    have hmax : max (M : Int).natAbs (g0 : Int).natAbs ≤ M := by
      simp only [Int.natAbs_natCast]; omega
    have hfI : iabs fk ≤ (M : Int) := by
      have := hbasic.2.2.2.1; unfold iabs; omega
    have hgI : iabs gk ≤ (M : Int) := by
      have := hbasic.2.2.2.2.1; unfold iabs; omega
    exact ⟨by omega, by omega⟩
  · -- `10 ≤ b ≤ 20`: use strengthened `DivstepBound2`!
    have hinit : phi1 (M : Int) (g0 : Int) ≤ 946 * (M : Int) := by
      have hp_nn : (0 : Int) ≤ (M : Int) := Int.natCast_nonneg M
      have hscale (y : Int) (hy : phi1 1 y ≤ 946) :
          phi1 (M : Int) ((M : Int) * y) ≤ 946 * (M : Int) := by
        have h := phi1_scale hp_nn 1 y; rw [Int.mul_one] at h; rw [h, Int.mul_comm 946]
        exact mulL hy hp_nn
      have hpPos : (0 : Int) < (M : Int) := by omega
      refine phi1_convex_max (u := (M : Int) - (g0 : Int)) (v := (g0 : Int))
        (by omega) (by omega) (by omega)
        (x1 := (M : Int)) (y1 := 0) (x2 := (M : Int)) (y2 := (M : Int))
        (by grind) (by grind) (by simpa using hscale 0 (by decide))
        (by simpa using hscale 1 (by decide))
    have hb0 : DivstepBound2 0 (946 * (M : Int)) 1 (M : Int) (g0 : Int) :=
      Or.inl ⟨0, Nat.le_refl 0, rfl, by simpa using hinit⟩
    have hB2 := divstep2_iter_bound2 (30 * b) (946 * (M : Int)) 1 (M : Int) (g0 : Int)
      hpOdd hb0
    rw [hiter] at hB2; dsimp only at hB2
    have hgcd : Int.gcd fk gk = 1 :=
      divstep2_iter_gcd_of_prime hMprime hpOdd hg0 hgLt hiter
    -- Reduce to `s = min 4 ((b - 10) / 2)` so `300 + 60*s ≤ 30*b` and `32*(sgLimbs b + 1) - 1 = 255
    -- - 32*s`
    let s : Nat := min 4 ((b - 10) / 2)
    have hs4 : s ≤ 4 := Nat.min_le_left ..
    have hkge : 300 + 60 * s ≤ 30 * b := by dsimp only [s]; omega
    have hlimEq : 32 * (sgLimbs b + 1) - 1 = 255 - 32 * s := by
      by_cases hb20 : b = 20
      · subst hb20; decide
      · rw [sgLimbs_eq_formula (by omega)]; dsimp only [s]; omega
    rw [hlimEq]
    have hpLt256 : (M : Int) < (2 : Int) ^ 256 := hMLt256
    have hB0Lt : 946 * (M : Int) < 946 * (2 : Int) ^ 256 := by omega
    have hB0nn : (0 : Int) ≤ 946 * (M : Int) := by omega
    -- Monotonicity of `(rP/rQ)^k`: from `300 + 60*s ≤ 30*b`
    have hmono : ∀ (a c : Nat), a ≤ c → ∀ (X Y : Int), 0 ≤ X → 0 ≤ Y →
        X * rQ ^ c ≤ rP ^ c * Y → X * rQ ^ a ≤ rP ^ a * Y := fun a c hac X Y hX hY hle => by
      have hPQ : rP ^ (c - a) ≤ rQ ^ (c - a) := pow_le (by decide) (by decide) (c - a)
      have h1 := mulL hPQ (Int.mul_nonneg hX (rQ_nn a))
      have hqsp : rQ ^ c = rQ ^ a * rQ ^ (c - a) := by
        rw [← Int.pow_add, Nat.add_sub_of_le hac]
      have hpsp : rP ^ c = rP ^ (c - a) * rP ^ a := by
        rw [← Int.pow_add, Nat.sub_add_cancel hac]
      have h3 : rP ^ (c - a) * (X * rQ ^ a) ≤ rP ^ (c - a) * (rP ^ a * Y) := by
        rw [hqsp, hpsp] at hle; grind
      exact Int.le_of_mul_le_mul_left h3 (pow_pos (by decide) (c - a))
    have hfrom1 : ∀ (x : Int), 0 ≤ x →
        634 * x * rQ ^ (30 * b) ≤ rP ^ (30 * b) * (946 * (M : Int)) →
        x < (2 : Int) ^ (255 - 32 * s) := fun x hx hle => by
      have h1 := hmono (300 + 60 * s) (30 * b) hkge (634 * x) (946 * (M : Int))
        (by omega) hB0nn hle
      have h2 := single_bound_step s hs4
      have h3 : rP ^ (300 + 60 * s) * (946 * (M : Int)) ≤
          rP ^ (300 + 60 * s) * (946 * (2 : Int) ^ 256) :=
        mulL (Int.le_of_lt hB0Lt) (rP_nn _)
      have h4 : 634 * x * rQ ^ (300 + 60 * s) <
          634 * (2 : Int) ^ (255 - 32 * s) * rQ ^ (300 + 60 * s) :=
        Int.lt_of_le_of_lt (Int.le_trans h1 h3) h2
      have hnn : (0 : Int) ≤ 634 * rQ ^ (300 + 60 * s) :=
        Int.mul_nonneg (by decide) (rQ_nn _)
      exact Int.lt_of_mul_lt_mul_right (a := 634 * rQ ^ (300 + 60 * s)) (by grind) hnn
    have hfrom2 : ∀ (x : Int), 0 ≤ x →
        634 * 857 * x * rQ ^ (2 * (30 * b) - 1) ≤
          rP ^ (2 * (30 * b) - 1) * (946 * (M : Int)) ^ 2 →
        x < (2 : Int) ^ (255 - 32 * s) := fun x hx hle => by
      have h1 := hmono (599 + 120 * s) (2 * (30 * b) - 1) (by omega)
        (634 * 857 * x) ((946 * (M : Int)) ^ 2) (by omega) (pow_nonneg hB0nn 2) hle
      have h2 := double_bound_step s hs4
      have hsq : (946 * (M : Int)) ^ 2 ≤ (946 * (2 : Int) ^ 256) ^ 2 :=
        pow_le hB0nn (Int.le_of_lt hB0Lt) 2
      have h3 := mulL hsq (rP_nn (599 + 120 * s))
      have h4 : 634 * 857 * x * rQ ^ (599 + 120 * s) <
          634 * 857 * (2 : Int) ^ (255 - 32 * s) * rQ ^ (599 + 120 * s) :=
        Int.lt_of_le_of_lt (Int.le_trans h1 h3) h2
      have hnn : (0 : Int) ≤ 634 * 857 * rQ ^ (599 + 120 * s) :=
        Int.mul_nonneg (by decide) (rQ_nn _)
      exact Int.lt_of_mul_lt_mul_right (a := 634 * 857 * rQ ^ (599 + 120 * s)) (by grind) hnn
    by_cases hgk0 : gk = 0
    · rw [hgk0, Int.gcd_zero_right] at hgcd
      have h2pos : (1 : Int) < (2 : Int) ^ (255 - 32 * s) := by
        have h1 := pow_le (by omega : (0 : Int) ≤ 1) (by omega : (1 : Int) ≤ 2) (255 - 32 * s - 1)
        rw [Int.one_pow] at h1
        have h2 := mulR h1 (by omega : (0 : Int) ≤ 2)
        rw [Int.one_mul, ← Int.pow_succ, show (255 - 32 * s - 1).succ = 255 - 32 * s by omega] at h2
        omega
      refine ⟨by unfold iabs; omega, by rw [hgk0]; unfold iabs; omega⟩
    · rcases hB2 with ⟨m, hm, _, hphi⟩ | ⟨n, hn, hnk, _, hi2, hphi0, _⟩
      · -- Branch 1 (`m ≤ 30*b`, `gk ≠ 0`)
        have hg1 : 1 ≤ iabs gk := by unfold iabs; omega
        have h2m : 857 * (2 : Int) ^ m * rQ ^ (30 * b - m) ≤
          rP ^ (30 * b - m) * (946 * (M : Int)) := by
          have hy := lb_y fk ((2 : Int) ^ m * gk)
          rw [iabs_mul_nn (two_nn m)] at hy
          have h1 := mulL (mulL hg1 (two_nn m)) (by decide : (0 : Int) ≤ 857)
          rw [Int.mul_one] at h1
          have h2 := mulL (Int.le_trans h1 hy) (rQ_nn (30 * b - m))
          grind
        have hqm : rQ ^ (2 * m) ≤ (2 : Int) ^ m * rP ^ (2 * m) := by
          have h := pow_le (by decide : (0 : Int) ≤ rQ ^ 2) (by decide : rQ ^ 2 ≤ 2 * rP ^ 2) m
          rwa [Int.mul_pow, ← Int.pow_mul, ← Int.pow_mul] at h
        have hqm1 : 857 * rQ ^ (30 * b + m) ≤ rP ^ (30 * b + m) * (946 * (M : Int)) := by
          have h1 := mulR hqm (Int.mul_nonneg (by decide : (0 : Int) ≤ 857) (rQ_nn (30 * b - m)))
          have h2 := mulR h2m (rP_nn (2 * m))
          rw [show 30 * b + m = 2 * m + (30 * b - m) by omega, Int.pow_add rQ, Int.pow_add rP]
          grind
        have hfB : 634 * iabs fk * rQ ^ (30 * b - m) ≤ rP ^ (30 * b - m) * (946 * (M : Int)) :=
          by
          have h1 := mulL (lb_x fk ((2 : Int) ^ m * gk)) (rQ_nn (30 * b - m)); grind
        have hf2 : 634 * 857 * iabs fk * rQ ^ (2 * (30 * b) - 1) ≤
            rP ^ (2 * (30 * b) - 1) * (946 * (M : Int)) ^ 2 := by
          have hprod := Int.mul_le_mul hfB hqm1
            (Int.mul_nonneg (by decide) (rQ_nn (30 * b + m)))
            (Int.mul_nonneg (rP_nn (30 * b - m)) hB0nn)
          have hqsp : rQ ^ (30 * b - m) * rQ ^ (30 * b + m) = rQ * rQ ^ (2 * (30 * b) - 1) := by
            rw [← Int.pow_add, show (30 * b - m) + (30 * b + m) = (2 * (30 * b) - 1) + 1 by omega,
              Int.pow_succ, Int.mul_comm]
          have hpsp : rP ^ (30 * b - m) * rP ^ (30 * b + m) = rP * rP ^ (2 * (30 * b) - 1) := by
            rw [← Int.pow_add, show (30 * b - m) + (30 * b + m) = (2 * (30 * b) - 1) + 1 by omega,
              Int.pow_succ, Int.mul_comm]
          have hPQ : rP ≤ rQ := by decide
          have hStep : rP * (634 * 857 * iabs fk * rQ ^ (2 * (30 * b) - 1)) ≤
              rP * (rP ^ (2 * (30 * b) - 1) * (946 * (M : Int)) ^ 2) := by
            have hlt1 := mulR hPQ (Int.mul_nonneg (by decide : (0 : Int) ≤ 634 * 857)
              (Int.mul_nonneg (hiabs_nn fk) (rQ_nn (2 * (30 * b) - 1))))
            have hL : (634 * iabs fk * rQ ^ (30 * b - m)) * (857 * rQ ^ (30 * b + m)) =
                rQ * (634 * 857 * iabs fk * rQ ^ (2 * (30 * b) - 1)) := by
              rw [show (634 * iabs fk * rQ ^ (30 * b - m)) * (857 * rQ ^ (30 * b + m)) =
                634 * 857 * iabs fk * (rQ ^ (30 * b - m) * rQ ^ (30 * b + m)) by grind, hqsp]
              grind
            have hR : (rP ^ (30 * b - m) * (946 * (M : Int))) *
                  (rP ^ (30 * b + m) * (946 * (M : Int))) =
                rP * (rP ^ (2 * (30 * b) - 1) * (946 * (M : Int)) ^ 2) := by
              rw [show (rP ^ (30 * b - m) * (946 * (M : Int))) *
                    (rP ^ (30 * b + m) * (946 * (M : Int))) =
                  (rP ^ (30 * b - m) * rP ^ (30 * b + m)) * (946 * (M : Int)) ^ 2 by grind,
                hpsp]
              grind
            rw [hL, hR] at hprod
            exact Int.le_trans (by grind) hprod
          exact Int.le_of_mul_le_mul_left hStep (by decide : (0 : Int) < rP)
        have hgB : 634 * iabs gk * rQ ^ (30 * b) ≤ rP ^ (30 * b) * (946 * (M : Int)) := by
          have hy := lb_y fk ((2 : Int) ^ m * gk)
          rw [iabs_mul_nn (two_nn m)] at hy
          have hqle : rQ ^ m ≤ (2 : Int) ^ m * rP ^ m := by
            have h := pow_le (by decide : (0 : Int) ≤ rQ) (by decide : rQ ≤ 2 * rP) m
            rwa [Int.mul_pow] at h
          have h1 := mulL hy (rQ_nn (30 * b - m))
          have h2 := mulR hqle (Int.mul_nonneg (by decide : (0 : Int) ≤ 857)
            (Int.mul_nonneg (hiabs_nn gk) (rQ_nn (30 * b - m))))
          have h3 := mulR (Int.le_trans h1 hphi) (rP_nn m)
          have hqsp : rQ ^ (30 * b) = rQ ^ m * rQ ^ (30 * b - m) := by
            rw [← Int.pow_add, Nat.add_sub_of_le hm]
          have hpsp : rP ^ (30 * b) = rP ^ (30 * b - m) * rP ^ m := by
            rw [← Int.pow_add, Nat.sub_add_cancel hm]
          have h634 : 634 * iabs gk ≤ 857 * iabs gk := by have := hiabs_nn gk; omega
          have h4 := mulR h634 (rQ_nn (30 * b))
          rw [hqsp] at h4 ⊢; rw [hpsp]; grind
        exact ⟨hfrom2 _ (hiabs_nn fk) hf2, hfrom1 _ (hiabs_nn gk) hgB⟩
      · -- Branch 2 (`1 ≤ n ≤ 30*b - 1`)
        have hfB : 634 * iabs fk * rQ ^ (30 * b) ≤ rP ^ (30 * b) * (946 * (M : Int)) := by
          have hx := lb_x ((2 : Int) ^ n * fk) gk
          rw [iabs_mul_nn (two_nn n)] at hx
          have h1 := Int.le_trans (mulL hx (rQ_nn (30 * b + n))) hphi0
          have h2 : 634 * iabs fk * rQ ^ (30 * b + n) ≤
              rP ^ (30 * b + n) * (946 * (M : Int)) :=
            Int.le_of_mul_le_mul_left (a := (2 : Int) ^ n) (by grind) (two_pos n)
          exact hmono (30 * b) (30 * b + n) (by omega) _ _
            (Int.mul_nonneg (by decide) (hiabs_nn fk)) hB0nn h2
        have hg2 : 634 * 857 * iabs gk * rQ ^ (2 * (30 * b) - 1) ≤
            rP ^ (2 * (30 * b) - 1) * (946 * (M : Int)) ^ 2 := by
          have hy := lb_y ((2 : Int) ^ n * fk) gk
          have h1 : 857 * iabs gk * rQ ^ (30 * b + n) ≤
              (2 : Int) ^ n * rP ^ (30 * b + n) * (946 * (M : Int)) := by
            have := mulL hy (rQ_nn (30 * b + n)); grind
          have hprod := Int.mul_le_mul h1 hi2
            (Int.mul_nonneg (Int.mul_nonneg (by decide) (two_nn n)) (rQ_nn (30 * b - 1 - n)))
            (Int.mul_nonneg (Int.mul_nonneg (two_nn n) (rP_nn (30 * b + n))) hB0nn)
          have hqsp : rQ ^ (30 * b + n) * rQ ^ (30 * b - 1 - n) = rQ ^ (2 * (30 * b) - 1) := by
            rw [← Int.pow_add, show (30 * b + n) + (30 * b - 1 - n) = 2 * (30 * b) - 1 by omega]
          have hpsp : rP ^ (30 * b + n) * rP ^ (30 * b - 1 - n) = rP ^ (2 * (30 * b) - 1) := by
            rw [← Int.pow_add, show (30 * b + n) + (30 * b - 1 - n) = 2 * (30 * b) - 1 by omega]
          have h857 : 857 * 857 * iabs gk * rQ ^ (2 * (30 * b) - 1) ≤
              rP ^ (2 * (30 * b) - 1) * (946 * (M : Int)) ^ 2 := by
            refine Int.le_of_mul_le_mul_left (a := (2 : Int) ^ n) ?_ (two_pos n)
            rw [← hqsp, ← hpsp]; grind
          have h634 : 634 * 857 * iabs gk ≤ 857 * 857 * iabs gk := by have := hiabs_nn gk; omega
          have h4 := mulR h634 (rQ_nn (2 * (30 * b) - 1))
          exact Int.le_trans h4 h857
        exact ⟨hfrom1 _ (hiabs_nn fk) hfB, hfrom2 _ (hiabs_nn gk) hg2⟩

/-- Concrete specialization of `divstep2_round_limb_bound` to `p256`. -/
theorem divstep2_round_limb_bound_p256 {g0 : Nat} (hg0 : 0 < g0) (hgLt : g0 < p256)
    (b : Nat) (hb : b ≤ 20) :
    ∀ dk fk gk mk,
      divstep2Iter (30 * b) 1 (p256 : Int) (g0 : Int) = (dk, fk, gk, mk) →
      -((2 : Int) ^ (32 * (sgLimbs b + 1) - 1)) ≤ fk ∧
      fk < (2 : Int) ^ (32 * (sgLimbs b + 1) - 1) ∧
      -((2 : Int) ^ (32 * (sgLimbs b + 1) - 1)) ≤ gk ∧
      gk < (2 : Int) ^ (32 * (sgLimbs b + 1) - 1) ∧
      fk % 2 = 1 ∧ dk % 2 = 1 ∧ dk.natAbs ≤ 1 + 60 * b :=
  divstep2_round_limb_bound p256 p256_isPrime.2 (by decide) (by decide) hg0 hgLt b hb

/-- Concrete specialization of `divstep2_round_limb_bound` to `n256`. -/
theorem divstep2_round_limb_bound_n256 {g0 : Nat} (hg0 : 0 < g0) (hgLt : g0 < n256)
    (b : Nat) (hb : b ≤ 20) :
    ∀ dk fk gk mk,
      divstep2Iter (30 * b) 1 (n256 : Int) (g0 : Int) = (dk, fk, gk, mk) →
      -((2 : Int) ^ (32 * (sgLimbs b + 1) - 1)) ≤ fk ∧
      fk < (2 : Int) ^ (32 * (sgLimbs b + 1) - 1) ∧
      -((2 : Int) ^ (32 * (sgLimbs b + 1) - 1)) ≤ gk ∧
      gk < (2 : Int) ^ (32 * (sgLimbs b + 1) - 1) ∧
      fk % 2 = 1 ∧ dk % 2 = 1 ∧ dk.natAbs ≤ 1 + 60 * b :=
  divstep2_round_limb_bound n256 n256_isPrime.2 (by decide) (by decide) hg0 hgLt b hb

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
