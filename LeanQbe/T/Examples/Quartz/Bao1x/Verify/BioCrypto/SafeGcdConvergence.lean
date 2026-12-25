/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.MultiBioX25519
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519FieldPrime

/-! # Zero-Hypothesis SafeGCD 590-Step `divstep2` Convergence & Fermat Inversion -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

/-! ## Fermat Inversion & `divstep2` GCD Preservation -/

public section

/-- Exact Fermat inversion law for `X25519.feInvChain`, discharged from `Boot0.feMul_feInv`. -/
theorem feMul_feInvChain_proved (z : Nat) (hz : z % p25519 ≠ 0) :
    (z * X25519.feInvChain z) % p25519 = 1 := by
  rw [X25519.feInvChain_eq_feInv]
  have h := Boot0.feMul_feInv hz
  rwa [Ed25519.feInv_eq_pow] at h

end

private theorem int_gcd_div2 {f x : Int} (hf : f % 2 = 1) (hx : 2 * (x / 2) = x) :
    Int.gcd f (x / 2) = Int.gcd f x := by
  have hcop : Nat.Coprime 2 f.natAbs := by
    rw [Nat.Coprime, Nat.gcd_rec, show f.natAbs % 2 = 1 by omega]
    rfl
  have h2 : Int.gcd f (2 * (x / 2)) = Int.gcd f (x / 2) := by
    simp only [Int.gcd, Int.natAbs_mul, show Int.natAbs 2 = 2 from rfl]
    rw [Nat.gcd_comm f.natAbs, hcop.gcd_mul_left_cancel, Nat.gcd_comm]
  rw [← h2, hx]

public section

/-- Single `divstep2Spec` step preserves `Int.gcd f g` whenever `f` is odd. -/
theorem divstep2_step_gcd {d f g : Int} (hf : f % 2 = 1) :
    let (_, f', g') := divstep2Spec d f g
    Int.gcd f' g' = Int.gcd f g := by
  unfold divstep2Spec
  by_cases h : 0 < d ∧ g % 2 = 1
  · simp only [h, and_self, ↓reduceIte]
    rw [int_gcd_div2 h.2 (by omega), show g - f = -f + 1 * g by omega,
      Int.gcd_comm g, Int.gcd_add_mul_right_left]
    simp [Int.gcd]
  · simp only [h, ↓reduceIte]
    rcases (by omega : g % 2 = 0 ∨ g % 2 = 1) with h0 | h1
    · rw [h0, Int.zero_mul, Int.add_zero, int_gcd_div2 hf (by omega)]
    · rw [h1, Int.one_mul, int_gcd_div2 hf (by omega), show g + f = g + 1 * f by omega,
        Int.gcd_comm f, Int.gcd_add_mul_right_left, Int.gcd_comm]

/-- `k` iterations of `divstep2Spec` preserve `Int.gcd f g` whenever `f0` is odd. -/
theorem divstep2_iter_gcd (k : Nat) (d0 f0 g0 : Int) (hf0 : f0 % 2 = 1) :
    let (_, fk, gk, _) := divstep2Iter k d0 f0 g0
    Int.gcd fk gk = Int.gcd f0 g0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hinv := divstep2_iter_invariant k d0 f0 g0 hf0
    rcases hiter : divstep2Iter k d0 f0 g0 with ⟨dk, fk, gk, _⟩
    rw [hiter] at ih hinv
    simp only [divstep2Iter, hiter]
    have hstep := divstep2_step_gcd (d := dk) (g := gk) hinv.1
    rcases hsp : divstep2Spec dk fk gk with ⟨_, _, _⟩
    rw [hsp] at hstep
    exact hstep.trans ih

end

private theorem p25519_eq_ed : p25519 = Ed25519.p25519 := by
  unfold p25519 Ed25519.p25519
  rfl

private theorem p25519_pos : 0 < p25519 :=
  Nat.lt_of_lt_of_le (by omega : 0 < 2) (show IsPrime p25519 from p25519_eq_ed ▸ p25519_prime).1

private theorem p25519_lt_pow255 : (p25519 : Int) < (2 : Int) ^ 255 := by
  have h19 : 19 < 2 ^ 255 :=
    Nat.lt_of_lt_of_le (by decide : 19 < 2 ^ 5)
      (Nat.pow_le_pow_right (by decide) (by decide : 5 ≤ 255))
  have hlt : p25519 < 2 ^ 255 := by
    unfold p25519
    omega
  exact_mod_cast hlt

private theorem gcd_prime_mod_eq_one {p z : Nat} (hp : IsPrime p) (hz : z % p ≠ 0) :
    Int.gcd (p : Int) ((z % p : Nat) : Int) = 1 := by
  simp only [Int.gcd, Int.natAbs_natCast]
  rcases hp.2 _ (Nat.gcd_dvd_left p (z % p)) with h1 | hpeq
  · exact h1
  · have hdvd := Nat.gcd_dvd_right p (z % p)
    rw [hpeq] at hdvd
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hdvd)
      (Nat.not_le_of_lt (Nat.mod_lt z (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1)))

/-! ## Symmetric 15-Facet Convex Polygon Norm & Reflected Farkas Checker -/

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
    · subst hc0
      simp
    · have := Int.mul_neg_of_pos_of_neg (by omega : 0 < c) hx
      grind
  · have := Int.mul_nonneg hc (by omega : 0 ≤ x)
    grind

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
  unfold phi1
  rw [phi1Aux_le_iff]
  refine ⟨Int.add_nonneg (phi1Aux_nn _ _ _) (phi1Aux_nn _ _ _), fun ab hab => ?_⟩
  have := mem_le_phi1Aux hab x1 y1
  have := mem_le_phi1Aux hab x2 y2
  grind [iabs]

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
  have := mulL h1 hu
  have := mulL h2 hv
  rw [← phi1_scale (by omega), hx, hy]
  rw [phi1_scale hu, phi1_scale hv] at *
  grind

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
  unfold getSF phi1
  dsimp only
  split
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
  let a1 := (getSF idx).1
  let b1 := (getSF idx).2
  let a2 := (getSF ((idx + 1) % 30)).1
  let b2 := (getSF ((idx + 1) % 30)).2
  let det := a1 * b2 - a2 * b1
  let w1 := u * b2 - a2 * v
  let w2 := a1 * v - u * b1
  refine Int.le_of_mul_le_mul_left ?_ hdet
  have hcomb : det * iabs (u * x + v * y) =
      iabs (w1 * (a1 * x + b1 * y) + w2 * (a2 * x + b2 * y)) := by
    rw [← iabs_mul_nn (Int.le_of_lt hdet)]
    congr 1
    grind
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
  unfold phi1
  rw [phi1Aux_le_iff]
  refine ⟨Int.le_trans (by grind [iabs]) (hall (106, -923) (by simp [facets]) x y),
    fun ⟨a, b⟩ hab => ?_⟩
  rw [show a * (D * (m00 * x + m01 * y)) + b * (D * (m10 * x + m11 * y)) =
    D * (a * m00 + b * m10) * x + D * (a * m01 + b * m11) * y by grind]
  exact hall (a, b) hab x y

/-! ## Kernel-Checked Matrix & Lower-Bound Certificates -/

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
    rw [hQsplit, hPsplit]
    grind

/-! ## `k`-Step Invariant & 590-Step Convergence -/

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
  rw [hsc, hpow] at h1
  rw [hpow] at h2
  grind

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
  · have hpos : 0 < d := by omega
    by_cases hg : g % 2 = 1
    · simp only [hpos, hg, and_self, ↓reduceIte]
      have h2g : 2 * ((g - f) / 2) = g - f := by omega
      cases m with
      | zero =>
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
      | succ m' =>
        right
        exact ⟨m' + 1, by omega, by omega,
          swap_succ_branch (by omega) hm (Or.inl rfl) (by grind [Int.pow_succ]) hphi,
          swap_succ_branch (by omega) hm (Or.inr rfl) (by grind [Int.pow_succ]) hphi⟩
    · simp only [hg, and_false, ↓reduceIte]
      rw [show g % 2 = 0 by omega, Int.zero_mul, Int.add_zero]
      left
      refine ⟨m + 1, by omega, by omega, ?_⟩
      rw [show k + 1 - (m + 1) = k - m by omega,
        show (2 : Int) ^ (m + 1) * (g / 2) = (2 : Int) ^ m * g by
          have : 2 * (g / 2) = g := by omega
          grind [Int.pow_succ]]
      exact hphi
  · rw [ite_eq_right (show ¬ (0 < d ∧ g % 2 = 1) by omega)]
    have h2g : 2 * ((g + g % 2 * f) / 2) = g + g % 2 * f := by
      rcases (by omega : g % 2 = 0 ∨ g % 2 = 1) with h | h <;> rw [h] <;> omega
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
      have hpow2 : N = 2 * (2 : Int) ^ (n1 + 1) := by grind [Int.pow_succ]
      have hN : (2 : Int) ≤ N := by
        have := two_pos (n1 + 1)
        omega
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
    rw [hiter] at ih hinv
    simp only [divstep2Iter, hiter]
    exact divstep2_step_bound hinv.1 ih

private theorem pow590_bound :
    (106 : Int) ^ 5 * (rP ^ 590 * (2 : Int) ^ 255) ≤ 100 ^ 5 * rQ ^ 590 := by
  have h118 : (106 : Int) * (rP ^ 118 * (2 : Int) ^ 51) ≤ 100 * rQ ^ 118 := by
    unfold rP rQ
    decide
  have h := pow_le (Int.mul_nonneg (by omega) (Int.mul_nonneg (rP_nn 118) (two_nn 51))) h118 5
  rwa [Int.mul_pow, Int.mul_pow, Int.mul_pow, ← Int.pow_mul, ← Int.pow_mul, ← Int.pow_mul] at h

private theorem final_bound (n k : Nat) (hn : n = 590 + k) (C : Int)
    (hc : (946 * rP ^ k) * 100 ^ 5 ≤ 106 ^ 5 * (C * rQ ^ k)) :
    rP ^ n * (946 * (p25519 : Int)) < C * rQ ^ n := by
  have hrPk : 0 < rP ^ k := pow_pos (by decide) k
  have hpos : (0 : Int) < (106 : Int) ^ 5 * rP ^ 590 * (946 * rP ^ k) :=
    Int.mul_pos (Int.mul_pos (by omega) (pow_pos (by decide) 590)) (by omega)
  have := Int.mul_lt_mul_of_pos_left p25519_lt_pow255 hpos
  have := mulL pow590_bound (by omega : (0 : Int) ≤ 946 * rP ^ k)
  have := mulR hc (rQ_nn 590)
  rw [hn, Int.pow_add rP, Int.pow_add rQ]
  exact Int.lt_of_mul_lt_mul_left (a := (106 : Int) ^ 5) (by grind) (by omega)

private theorem lb_scale {c w u x y : Int} (hc : 0 ≤ c) (hw : 0 ≤ w) (hu : 1 ≤ iabs u)
    (hlb : c * iabs (w * u) ≤ phi1 x y) : c * w ≤ phi1 x y := by
  rw [iabs_mul_nn hw] at hlb
  have h1 := mulL hu hw
  rw [Int.mul_one] at h1
  exact Int.le_trans (mulL h1 hc) hlb

public section

/-- Unconditional 590-step SafeGCD `divstep2` convergence for all nonzero `z mod p25519`. -/
theorem divstep2_590_converges (z : Nat) (hz : z % p25519 ≠ 0) :
    ∀ dk fk gk mat,
      divstep2Iter safeGcdSteps590 1 (p25519 : Int) ((z % p25519 : Nat) : Int) =
        (dk, fk, gk, mat) →
      (fk = 1 ∨ fk = -1) ∧ gk = 0 := by
  intro dk fk gk mat hiter
  have hg_lt : z % p25519 < p25519 := Nat.mod_lt z p25519_pos
  have hp_pos : (0 : Int) < (p25519 : Int) := Int.natCast_pos.mpr p25519_pos
  have hp0 : (0 : Int) ≤ (p25519 : Int) := Int.natCast_nonneg p25519
  have hinit : phi1 (p25519 : Int) ((z % p25519 : Nat) : Int) ≤ 946 * (p25519 : Int) := by
    have hscale (y : Int) (hy : phi1 1 y ≤ 946) :
        phi1 (p25519 : Int) (p25519 * y) ≤ 946 * p25519 := by
      have h := phi1_scale hp0 1 y
      rw [Int.mul_one] at h
      rw [h, Int.mul_comm 946]
      exact mulL hy hp0
    refine phi1_convex_max (u := (p25519 : Int) - ((z % p25519 : Nat) : Int))
      (v := ((z % p25519 : Nat) : Int)) (by omega) (by omega) (by omega)
      (x1 := (p25519 : Int)) (y1 := 0) (x2 := (p25519 : Int)) (y2 := (p25519 : Int))
      (by grind) (by grind) (by simpa using hscale 0 (by decide))
      (by simpa using hscale 1 (by decide))
  have hb0 : DivstepBound 0 (946 * (p25519 : Int)) 1 (p25519 : Int) ((z % p25519 : Nat) : Int) :=
    Or.inl ⟨0, Nat.le_refl 0, rfl, by simpa using hinit⟩
  have ⟨hbound, hinv, hgcd⟩ :
      DivstepBound safeGcdSteps590 (946 * (p25519 : Int)) dk fk gk ∧
      fk % 2 = 1 ∧
      Int.gcd fk gk = Int.gcd (p25519 : Int) ((z % p25519 : Nat) : Int) := by
    generalize safeGcdSteps590 = N at hiter ⊢
    have h1 := divstep2_iter_bound N (946 * (p25519 : Int)) 1
      (p25519 : Int) ((z % p25519 : Nat) : Int) rfl hb0
    have h2 := divstep2_iter_invariant N 1 (p25519 : Int) ((z % p25519 : Nat) : Int) rfl
    have h3 := divstep2_iter_gcd N 1 (p25519 : Int) ((z % p25519 : Nat) : Int) rfl
    rw [hiter] at h1 h2 h3
    exact ⟨h1, h2.1, h3⟩
  have hgk0 : gk = 0 := Classical.byContradiction fun hne => by
    dsimp only [safeGcdSteps590] at hbound
    rcases hbound with ⟨m, hm, _, hphi⟩ | ⟨n, hn, _, hphi0, _⟩
    · have hlb := lb_scale (by omega) (two_nn m) (by grind [iabs]) (lb_y fk ((2 : Int) ^ m * gk))
      have hQP := pow_le (a := rQ) (b := 2 * rP) (by decide) (by decide) m
      rw [Int.mul_pow] at hQP
      have := mulL hQP (Int.mul_nonneg (by omega : (0 : Int) ≤ 857) (rQ_nn (590 - m)))
      have := mulL (mulL hlb (rQ_nn (590 - m))) (rP_nn m)
      have := mulL hphi (rP_nn m)
      have h590 : 857 * rQ ^ 590 ≤ rP ^ 590 * (946 * (p25519 : Int)) := by
        rw [pow_split hm, pow_split hm]
        grind
      have := final_bound 590 0 rfl 857 (by decide)
      omega
    · have hlb := lb_scale (by omega) (two_nn n) (by grind [iabs]) (lb_x ((2 : Int) ^ n * fk) gk)
      have hstep1 : 634 * rQ ^ (590 + n) ≤ rP ^ (590 + n) * (946 * (p25519 : Int)) := by
        refine Int.le_of_mul_le_mul_left ?_ (two_pos n)
        have := mulL hlb (rQ_nn (590 + n))
        grind
      have := mulR (pow_le (a := rP) (b := rQ) (by decide) (by decide) (n - 1))
        (Int.mul_nonneg (by omega : (0 : Int) ≤ 634) (rQ_nn 591))
      rw [pow_split (by omega : n - 1 ≤ 590 + n), pow_split (by omega : n - 1 ≤ 590 + n),
        show 590 + n - (n - 1) = 591 by omega] at hstep1
      have h591 : 634 * rQ ^ 591 ≤ rP ^ 591 * (946 * (p25519 : Int)) :=
        Int.le_of_mul_le_mul_left (a := rP ^ (n - 1)) (by grind) (pow_pos (by decide) (n - 1))
      have := final_bound 591 1 rfl 634 (by decide)
      omega
  refine ⟨?_, hgk0⟩
  rw [hgk0, Int.gcd_zero_right, gcd_prime_mod_eq_one (p25519_eq_ed ▸ p25519_prime) hz] at hgcd
  omega

/-! ## Unconditional Discharge of `SafeGcd590Assumptions` -/

theorem safeGcd590Assumptions_proved : SafeGcd590Assumptions where
  converges := divstep2_590_converges
  fermat := feMul_feInvChain_proved

theorem safeGcdInv590_eq_feInvChain_unconditional (z : Nat) :
    safeGcdInv590 z = X25519.feInvChain z :=
  safeGcdInv590_eq_feInvChain (divstep2_590_converges z) (feMul_feInvChain_proved z)

theorem x25519_1core_refines_spec_unconditional (scalar u : List UInt8) :
    x25519Bio1Core scalar u = X25519.x25519Spec scalar u :=
  x25519_1core_refines_spec safeGcd590Assumptions_proved scalar u

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
