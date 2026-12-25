/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.MultiBioX25519
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519FieldPrime

/-!
# Zero-Hypothesis SafeGCD 590-Step `divstep2` Convergence & Fermat Inversion

Eliminates both fields of `SafeGcd590Assumptions` from `MultiBioX25519`:
1. `feMul_feInvChain_proved`: Fermat inversion `(z * X25519.feInvChain z) % p25519 = 1` for
   `z % p25519 ≠ 0`, bridged from kernel-verified primality `Boot0.p25519_prime`.
2. `divstep2_590_converges`: unconditional convergence of 590 iterations of `divstep2Spec` from
   `(1, p25519, z % p25519)` to `(±1, 0)` via an exact 15-facet symmetric convex polygon Lyapunov
   potential with contraction rate `20 / 27` per step, verified by reflected Farkas certificates.
3. `safeGcd590Assumptions_proved`, `safeGcdInv590_eq_feInvChain_unconditional`, and
   `x25519_1core_refines_spec_unconditional`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

/-! ## 1. Fermat Inversion for `X25519.feInvChain` -/

public section

/-- Exact Fermat inversion law for `X25519.feInvChain`, discharged from `Boot0.feMul_feInv`. -/
theorem feMul_feInvChain_proved (z : Nat) (hz : z % p25519 ≠ 0) :
    (z * X25519.feInvChain z) % p25519 = 1 := by
  rw [X25519.feInvChain_eq_feInv]
  have h := Boot0.feMul_feInv hz
  rwa [Ed25519.feInv_eq_pow] at h

end

/-! ## 2. `divstep2` GCD Preservation -/

private theorem int_gcd_div2 {f x : Int} (hf : f % 2 = 1) (hx : 2 * (x / 2) = x) :
    Int.gcd f (x / 2) = Int.gcd f x := by
  have hcop : Nat.Coprime 2 f.natAbs := by
    unfold Nat.Coprime
    rw [Nat.gcd_rec, show f.natAbs % 2 = 1 by omega]
    decide
  have h2 : Int.gcd f (2 * (x / 2)) = Int.gcd f (x / 2) := by
    unfold Int.gcd
    rw [Int.natAbs_mul, show Int.natAbs 2 = 2 from rfl,
      Nat.gcd_comm f.natAbs, hcop.gcd_mul_left_cancel, Nat.gcd_comm]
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
  unfold p25519 Ed25519.p25519; rfl

private theorem p25519_pos : 0 < p25519 :=
  Nat.lt_of_lt_of_le (by decide : 0 < 2) (p25519_eq_ed ▸ p25519_prime).1

private theorem p25519_lt_pow255 : (p25519 : Int) < (2 : Int) ^ 255 := by
  have h19 : 19 < 2 ^ 255 :=
    Nat.lt_of_lt_of_le (by decide : 19 < 2 ^ 5)
      (Nat.pow_le_pow_right (by decide) (by decide : 5 ≤ 255))
  have hlt : p25519 < 2 ^ 255 := by unfold p25519; omega
  exact_mod_cast hlt

private theorem gcd_prime_mod_eq_one {p z : Nat} (hp : IsPrime p) (hz : z % p ≠ 0) :
    Int.gcd (p : Int) ((z % p : Nat) : Int) = 1 := by
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1
  unfold Int.gcd
  simp only [Int.natAbs_natCast]
  rcases hp.2 _ (Nat.gcd_dvd_left p (z % p)) with h1 | hpeq
  · exact h1
  · have hdvd := Nat.gcd_dvd_right p (z % p)
    rw [hpeq] at hdvd
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hdvd
    have := Nat.mod_lt z hp_pos
    omega

private theorem gcd_p25519_eq_one {z : Nat} (hz : z % p25519 ≠ 0) :
    Int.gcd (p25519 : Int) ((z % p25519 : Nat) : Int) = 1 :=
  gcd_prime_mod_eq_one (p25519_eq_ed ▸ p25519_prime) hz

/-! ## 3. Symmetric 15-Facet Convex Polygon Norm & Reflected Farkas Checker -/

private def rP : Int := 20
private def rQ : Int := 27

private def facets : List (Int × Int) :=
  [(106, -923), (244, -991), (332, -1000), (418, -955), (465, -902),
   (569, -724), (621, -589), (658, -432), (681, -245), (605, 156),
   (582, 247), (507, 396), (407, 539), (266, 678), (166, 754)]

private def iabs (x : Int) : Int := if x < 0 then -x else x

private theorem iabs_nonneg (x : Int) : 0 ≤ iabs x := by unfold iabs; split <;> omega
private theorem iabs_neg (x : Int) : iabs (-x) = iabs x := by unfold iabs; split <;> split <;> omega
private theorem iabs_add (x y : Int) : iabs (x + y) ≤ iabs x + iabs y := by
  unfold iabs; split <;> split <;> split <;> omega

private theorem iabs_mul_nonneg {c : Int} (hc : 0 ≤ c) (x : Int) :
    iabs (c * x) = c * iabs x := by
  unfold iabs
  by_cases hx : x < 0
  · by_cases hc0 : c = 0
    · subst hc0; simp
    · have := Int.mul_neg_of_pos_of_neg (by omega : 0 < c) hx
      simp [hx, this]; grind
  · have := Int.mul_nonneg hc (by omega : 0 ≤ x)
    simp [hx, show ¬ (c * x < 0) by omega]

private theorem mul_max_le {a x y b : Int} (hx : a * x ≤ b) (hy : a * y ≤ b) :
    a * max x y ≤ b := by
  by_cases h : x ≤ y
  · rw [Int.max_eq_right h]; exact hy
  · rw [Int.max_eq_left (by omega)]; exact hx

private def phi1Aux : List (Int × Int) → Int → Int → Int
  | [], _, _ => 0
  | (a, b) :: rest, x, y => max (iabs (a * x + b * y)) (phi1Aux rest x y)

private def phi1 (x y : Int) : Int := phi1Aux facets x y

private theorem phi1Aux_nonneg : ∀ (fs : List (Int × Int)) (x y : Int), 0 ≤ phi1Aux fs x y
  | [], _, _ => Int.le_refl 0
  | (_, _) :: _, _, _ => Int.le_trans (iabs_nonneg _) (Int.le_max_left _ _)

private theorem phi1_nonneg (x y : Int) : 0 ≤ phi1 x y := phi1Aux_nonneg facets x y

private theorem phi1Aux_le_iff : ∀ (fs : List (Int × Int)) (x y B : Int),
    phi1Aux fs x y ≤ B ↔ 0 ≤ B ∧ ∀ ab ∈ fs, iabs (ab.1 * x + ab.2 * y) ≤ B
  | [], _, _, B => by simp [phi1Aux]
  | (a, b) :: rest, x, y, B => by
    simp only [phi1Aux, List.mem_cons, forall_eq_or_imp, Int.max_le, phi1Aux_le_iff rest x y B]
    exact ⟨fun ⟨h1, hB, h2⟩ => ⟨hB, h1, h2⟩, fun ⟨hB, h1, h2⟩ => ⟨h1, hB, h2⟩⟩

private theorem mem_le_phi1Aux {fs : List (Int × Int)} {ab : Int × Int}
    (h : ab ∈ fs) (x y : Int) : iabs (ab.1 * x + ab.2 * y) ≤ phi1Aux fs x y :=
  ((phi1Aux_le_iff fs x y _).mp (Int.le_refl _)).2 ab h

private theorem phi1_add (x1 y1 x2 y2 : Int) :
    phi1 (x1 + x2) (y1 + y2) ≤ phi1 x1 y1 + phi1 x2 y2 := by
  unfold phi1
  rw [phi1Aux_le_iff]
  refine ⟨Int.add_nonneg (phi1Aux_nonneg _ _ _) (phi1Aux_nonneg _ _ _), fun ab hab => ?_⟩
  rw [show ab.1 * (x1 + x2) + ab.2 * (y1 + y2) =
    (ab.1 * x1 + ab.2 * y1) + (ab.1 * x2 + ab.2 * y2) by grind]
  exact Int.le_trans (iabs_add _ _)
    (Int.add_le_add (mem_le_phi1Aux hab x1 y1) (mem_le_phi1Aux hab x2 y2))

private theorem phi1Aux_scale {c : Int} (hc : 0 ≤ c) :
    ∀ (fs : List (Int × Int)) (x y : Int), phi1Aux fs (c * x) (c * y) = c * phi1Aux fs x y
  | [], _, _ => by simp [phi1Aux]
  | (a, b) :: rest, x, y => by
    simp only [phi1Aux, phi1Aux_scale hc rest x y,
      show a * (c * x) + b * (c * y) = c * (a * x + b * y) by grind, iabs_mul_nonneg hc]
    by_cases hle : iabs (a * x + b * y) ≤ phi1Aux rest x y
    · simp [Int.max_eq_right hle, Int.max_eq_right (Int.mul_le_mul_of_nonneg_left hle hc)]
    · have hge : phi1Aux rest x y ≤ iabs (a * x + b * y) := by omega
      simp [Int.max_eq_left hge, Int.max_eq_left (Int.mul_le_mul_of_nonneg_left hge hc)]

private theorem phi1_scale {c : Int} (hc : 0 ≤ c) (x y : Int) :
    phi1 (c * x) (c * y) = c * phi1 x y :=
  phi1Aux_scale hc facets x y

private theorem phi1_convex_max {u v : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) (hpos : 0 < u + v)
    {x1 y1 x2 y2 x y B : Int}
    (hx : (u + v) * x = u * x1 + v * x2) (hy : (u + v) * y = u * y1 + v * y2)
    (h1 : phi1 x1 y1 ≤ B) (h2 : phi1 x2 y2 ≤ B) : phi1 x y ≤ B := by
  refine Int.le_of_mul_le_mul_left ?_ hpos
  calc (u + v) * phi1 x y
      = phi1 (u * x1 + v * x2) (u * y1 + v * y2) := by rw [← phi1_scale (by omega), hx, hy]
    _ ≤ u * phi1 x1 y1 + v * phi1 x2 y2 := by
        rw [← phi1_scale hu, ← phi1_scale hv]; exact phi1_add _ _ _ _
    _ ≤ (u + v) * B := by
        rw [Int.add_mul]
        exact Int.add_le_add
          (Int.mul_le_mul_of_nonneg_left h1 hu) (Int.mul_le_mul_of_nonneg_left h2 hv)

private def getSF : Nat → Int × Int
  | 0  => (106, -923)  | 1  => (244, -991)  | 2  => (332, -1000)
  | 3  => (418, -955)  | 4  => (465, -902)  | 5  => (569, -724)
  | 6  => (621, -589)  | 7  => (658, -432)  | 8  => (681, -245)
  | 9  => (605, 156)   | 10 => (582, 247)   | 11 => (507, 396)
  | 12 => (407, 539)   | 13 => (266, 678)   | 14 => (166, 754)
  | 15 => (-106, 923)  | 16 => (-244, 991)  | 17 => (-332, 1000)
  | 18 => (-418, 955)  | 19 => (-465, 902)  | 20 => (-569, 724)
  | 21 => (-621, 589)  | 22 => (-658, 432)  | 23 => (-681, 245)
  | 24 => (-605, -156) | 25 => (-582, -247) | 26 => (-507, -396)
  | 27 => (-407, -539) | 28 => (-266, -678) | _  => (-166, -754)

private theorem getSF_mem (i : Nat) :
    getSF i ∈ facets ∨ (-(getSF i).1, -(getSF i).2) ∈ facets := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 => left; decide
  | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 => right; decide
  | _ + 29 => right; simp only [getSF]; decide

private theorem getSF_le (i : Nat) (x y : Int) :
    iabs ((getSF i).1 * x + (getSF i).2 * y) ≤ phi1 x y := by
  rcases getSF_mem i with h | h
  · exact mem_le_phi1Aux h x y
  · have hm := mem_le_phi1Aux h x y
    rw [show -(getSF i).1 * x + -(getSF i).2 * y = -((getSF i).1 * x + (getSF i).2 * y) by grind,
      iabs_neg] at hm
    exact hm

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

private def checkMatWith (idxs : List Nat) (D S m00 m01 m10 m11 : Int) : Bool :=
  checkMatAux D S m00 m01 m10 m11 facets idxs

private theorem checkVecAt_sound {idx : Nat} {u v S : Int} (h : checkVecAt idx u v S = true)
    (x y : Int) : iabs (u * x + v * y) ≤ S * phi1 x y := by
  unfold checkVecAt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hdet, hw1⟩, hw2⟩, hsum⟩
  let a1 := (getSF idx).1; let b1 := (getSF idx).2
  let a2 := (getSF ((idx + 1) % 30)).1; let b2 := (getSF ((idx + 1) % 30)).2
  let det := a1 * b2 - a2 * b1
  let w1 := u * b2 - a2 * v
  let w2 := a1 * v - u * b1
  refine Int.le_of_mul_le_mul_left ?_ hdet
  calc det * iabs (u * x + v * y)
      = iabs (w1 * (a1 * x + b1 * y) + w2 * (a2 * x + b2 * y)) := by
        rw [← iabs_mul_nonneg (Int.le_of_lt hdet)]; congr 1; grind
    _ ≤ w1 * iabs (a1 * x + b1 * y) + w2 * iabs (a2 * x + b2 * y) := by
        rw [← iabs_mul_nonneg hw1, ← iabs_mul_nonneg hw2]; exact iabs_add _ _
    _ ≤ (w1 + w2) * phi1 x y := by
        rw [Int.add_mul]
        exact Int.add_le_add
          (Int.mul_le_mul_of_nonneg_left (getSF_le idx x y) hw1)
          (Int.mul_le_mul_of_nonneg_left (getSF_le ((idx + 1) % 30) x y) hw2)
    _ ≤ det * (S * phi1 x y) := by
        rw [← Int.mul_assoc]
        exact Int.mul_le_mul_of_nonneg_right hsum (phi1_nonneg x y)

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

private theorem checkMat_apply {idxs : List Nat} {D S m00 m01 m10 m11 : Int} (hD : 0 ≤ D)
    (h : checkMatWith idxs D S m00 m01 m10 m11 = true) {x y x' y' : Int}
    (hx : x' = m00 * x + m01 * y) (hy : y' = m10 * x + m11 * y) :
    D * phi1 x' y' ≤ S * phi1 x y := by
  rw [hx, hy, ← phi1_scale hD]
  have hall := checkMatAux_sound h
  unfold phi1
  rw [phi1Aux_le_iff]
  refine ⟨Int.le_trans (iabs_nonneg _) (hall (106, -923) (by simp [facets]) x y),
    fun ⟨a, b⟩ hab => ?_⟩
  rw [show a * (D * (m00 * x + m01 * y)) + b * (D * (m10 * x + m11 * y)) =
    D * (a * m00 + b * m10) * x + D * (a * m01 + b * m11) * y by grind]
  exact hall (a, b) hab x y

/-! ## 4. Kernel-Checked Matrix & Lower-Bound Certificates -/

private theorem cert_m0 :
    checkMatWith [6, 7, 8, 8, 8, 10, 11, 12, 14, 14, 15, 16, 17, 19, 19]
      rQ (2 * rP) 0 2 (-1) 1 = true := rfl
private theorem cert_m1_0 :
    checkMatWith [8, 8, 8, 9, 10, 11, 12, 12, 14, 15, 15, 16, 18, 19, 21]
      (rQ ^ 3) (2 ^ 3 * rP ^ 3) 0 4 (-2) 1 = true := rfl
private theorem cert_m1_1 :
    checkMatWith [5, 5, 6, 7, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 18]
      (rQ ^ 3) (2 ^ 3 * rP ^ 3) 0 4 (-2) 3 = true := rfl
private theorem cert_m2_0 :
    checkMatWith [8, 8, 9, 10, 10, 11, 12, 13, 14, 15, 15, 17, 19, 20, 21]
      (rQ ^ 5) (2 ^ 5 * rP ^ 5) 0 8 (-4) 1 = true := rfl
private theorem cert_m2_3 :
    checkMatWith [4, 5, 5, 6, 6, 8, 9, 11, 13, 14, 15, 15, 16, 17, 18]
      (rQ ^ 5) (2 ^ 5 * rP ^ 5) 0 8 (-4) 7 = true := rfl
private theorem cert_m3_0 :
    checkMatWith [8, 9, 10, 10, 11, 12, 12, 13, 14, 15, 15, 17, 19, 21, 22]
      (rQ ^ 7) (2 ^ 7 * rP ^ 7) 0 16 (-8) 1 = true := rfl
private theorem cert_m3_7 :
    checkMatWith [4, 4, 5, 5, 6, 8, 8, 11, 13, 14, 15, 15, 16, 17, 17]
      (rQ ^ 7) (2 ^ 7 * rP ^ 7) 0 16 (-8) 15 = true := rfl
private theorem cert_tail_0 :
    checkMatWith [8, 10, 10, 11, 11, 12, 12, 13, 14, 15, 15, 17, 19, 21, 22]
      (rQ ^ 9) (2 ^ 5 * rP ^ 9) 0 2 (-1) 0 = true := rfl
private theorem cert_tail_1 :
    checkMatWith [4, 4, 4, 5, 5, 7, 8, 11, 13, 14, 15, 15, 16, 17, 17]
      (rQ ^ 9) (2 ^ 5 * rP ^ 9) 0 2 (-1) 2 = true := rfl
private theorem cert_lb_x : checkVecAt 8 634 0 1 = true := rfl
private theorem cert_lb_y : checkVecAt 14 0 857 1 = true := rfl
private theorem phi1_1_0 : phi1 1 0 ≤ 946 := by decide
private theorem phi1_1_1 : phi1 1 1 ≤ 946 := by decide

private theorem lb_x (x y : Int) : 634 * iabs x ≤ phi1 x y := by
  have h := checkVecAt_sound cert_lb_x x y
  rwa [Int.zero_mul, Int.add_zero, Int.one_mul, iabs_mul_nonneg (by decide)] at h

private theorem lb_y (x y : Int) : 857 * iabs y ≤ phi1 x y := by
  have h := checkVecAt_sound cert_lb_y x y
  rwa [Int.zero_mul, Int.zero_add, Int.one_mul, iabs_mul_nonneg (by decide)] at h

private theorem int_pow_pos {a : Int} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => by rw [Int.pow_zero]; decide
  | n + 1 => by rw [Int.pow_succ]; exact Int.mul_pos (int_pow_pos ha n) ha

private theorem int_pow_nonneg {a : Int} (ha : 0 ≤ a) : ∀ n : Nat, 0 ≤ a ^ n
  | 0 => by rw [Int.pow_zero]; decide
  | n + 1 => by rw [Int.pow_succ]; exact Int.mul_nonneg (int_pow_nonneg ha n) ha

private theorem int_pow_le_pow {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => by rw [Int.pow_zero, Int.pow_zero]; exact Int.le_refl 1
  | n + 1 => by
    rw [Int.pow_succ, Int.pow_succ]
    exact Int.mul_le_mul (int_pow_le_pow ha hab n) hab ha (int_pow_nonneg (by omega) n)

private theorem rQ_pow_nonneg (n : Nat) : 0 ≤ rQ ^ n := int_pow_nonneg (by decide) n
private theorem rP_pow_nonneg (n : Nat) : 0 ≤ rP ^ n := int_pow_nonneg (by decide) n
private theorem two_pow_pos (n : Nat) : (0 : Int) < 2 ^ n := int_pow_pos (by decide) n
private theorem two_pow_nonneg (n : Nat) : (0 : Int) ≤ 2 ^ n := int_pow_nonneg (by decide) n

private theorem swap_contract (m : Nat) (hm : 1 ≤ m) (c : Int)
    (hc : c = 1 ∨ c = (2 : Int) ^ (m + 1) - 1) (X Y : Int) :
    rQ ^ (2 * m + 1) * phi1 ((2 : Int) ^ (m + 1) * Y) (c * Y - (2 : Int) ^ m * X) ≤
      (2 : Int) ^ (2 * m + 1) * rP ^ (2 * m + 1) * phi1 X Y := by
  match m with
  | 0 => omega
  | 1 =>
    rcases hc with rfl | rfl
    · exact checkMat_apply (by decide) cert_m1_0 (by omega) (by omega)
    · exact checkMat_apply (by decide) cert_m1_1 (by omega) (by omega)
  | 2 =>
    rcases hc with rfl | rfl
    · exact checkMat_apply (by decide) cert_m2_0 (by omega) (by omega)
    · exact checkMat_apply (by decide) cert_m2_3 (by omega) (by omega)
  | 3 =>
    rcases hc with rfl | rfl
    · exact checkMat_apply (by decide) cert_m3_0 (by omega) (by omega)
    · exact checkMat_apply (by decide) cert_m3_7 (by omega) (by omega)
  | k + 4 =>
    have hpow2 : (2 : Int) ^ (k + 4 + 1) = 2 * (2 : Int) ^ (k + 4) := by rw [Int.pow_succ]; grind
    have h2m_pos := two_pow_pos (k + 4)
    have hc0 : 0 ≤ c := by rcases hc with rfl | rfl <;> omega
    have hc1 : c ≤ (2 : Int) ^ (k + 4 + 1) := by rcases hc with rfl | rfl <;> omega
    have hconv : phi1 ((2 : Int) ^ (k + 4 + 1) * Y) (c * Y - (2 : Int) ^ (k + 4) * X) ≤
        (2 : Int) ^ (k + 4) * max (phi1 (2 * Y) (-X)) (phi1 (2 * Y) (2 * Y - X)) := by
      refine phi1_convex_max (u := (2 : Int) ^ (k + 4 + 1) - c) (v := c)
        (by omega) hc0 (by omega)
        (x1 := (2 : Int) ^ (k + 4) * (2 * Y)) (y1 := (2 : Int) ^ (k + 4) * (-X))
        (x2 := (2 : Int) ^ (k + 4) * (2 * Y)) (y2 := (2 : Int) ^ (k + 4) * (2 * Y - X))
        (by grind) (by grind) ?_ ?_
      · rw [phi1_scale (by omega)]
        exact Int.mul_le_mul_of_nonneg_left (Int.le_max_left _ _) (by omega)
      · rw [phi1_scale (by omega)]
        exact Int.mul_le_mul_of_nonneg_left (Int.le_max_right _ _) (by omega)
    have hmax : rQ ^ 9 * max (phi1 (2 * Y) (-X)) (phi1 (2 * Y) (2 * Y - X)) ≤
        2 ^ 5 * rP ^ 9 * phi1 X Y :=
      mul_max_le
        (checkMat_apply (by decide) cert_tail_0 (by omega) (by omega))
        (checkMat_apply (by decide) cert_tail_1 (by omega) (by omega))
    have hQk : (0 : Int) ≤ (rQ ^ 2) ^ k := int_pow_nonneg (by decide) k
    have hQsplit : rQ ^ (2 * (k + 4) + 1) = (rQ ^ 2) ^ k * rQ ^ 9 := by
      rw [show 2 * (k + 4) + 1 = 2 * k + 9 by omega, Int.pow_add, Int.pow_mul]
    have hPsplit : (2 : Int) ^ (2 * (k + 4) + 1) * rP ^ (2 * (k + 4) + 1) =
        (2 : Int) ^ (k + 4) * (2 * rP ^ 2) ^ k * (2 ^ 5 * rP ^ 9) := by
      have h2s : (2 : Int) ^ (2 * (k + 4) + 1) = (2 : Int) ^ (k + 4) * (2 : Int) ^ k * 2 ^ 5 := by
        rw [show 2 * (k + 4) + 1 = (k + 4) + k + 5 by omega, Int.pow_add, Int.pow_add]
      have hPs : rP ^ (2 * (k + 4) + 1) = (rP ^ 2) ^ k * rP ^ 9 := by
        rw [show 2 * (k + 4) + 1 = 2 * k + 9 by omega, Int.pow_add, Int.pow_mul]
      rw [h2s, hPs, Int.mul_pow]; grind
    rw [hQsplit, hPsplit]
    calc (rQ ^ 2) ^ k * rQ ^ 9 *
          phi1 ((2 : Int) ^ (k + 4 + 1) * Y) (c * Y - (2 : Int) ^ (k + 4) * X)
        ≤ (2 : Int) ^ (k + 4) * (rQ ^ 2) ^ k *
            (rQ ^ 9 * max (phi1 (2 * Y) (-X)) (phi1 (2 * Y) (2 * Y - X))) := by
          have := Int.mul_le_mul_of_nonneg_left hconv (Int.mul_nonneg hQk (rQ_pow_nonneg 9))
          grind
      _ ≤ (rQ ^ 2) ^ k * ((2 : Int) ^ (k + 4) * (2 ^ 5 * rP ^ 9 * phi1 X Y)) := by
          have := Int.mul_le_mul_of_nonneg_left hmax (Int.mul_nonneg (two_pow_nonneg (k + 4)) hQk)
          grind
      _ ≤ (2 * rP ^ 2) ^ k * ((2 : Int) ^ (k + 4) * (2 ^ 5 * rP ^ 9 * phi1 X Y)) :=
          Int.mul_le_mul_of_nonneg_right (int_pow_le_pow (by decide) (by decide) k)
            (Int.mul_nonneg (by omega) (Int.mul_nonneg (by decide) (phi1_nonneg X Y)))
      _ = (2 : Int) ^ (k + 4) * (2 * rP ^ 2) ^ k * (2 ^ 5 * rP ^ 9) * phi1 X Y := by grind

/-! ## 5. `k`-Step Invariant & 590-Step Convergence -/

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
  have hsub : k + 1 + m = (k - m) + (2 * m + 1) := by omega
  have h2m1_pos := two_pow_pos (m + 1)
  have hcon := swap_contract m hm c hc f ((2 : Int) ^ m * g)
  refine Int.le_of_mul_le_mul_left ?_ h2m1_pos
  rw [hsub, Int.pow_add rQ, Int.pow_add rP]
  calc (2 : Int) ^ (m + 1) * (rQ ^ (k - m) * rQ ^ (2 * m + 1) * phi1 ((2 : Int) ^ m * g) y')
      = rQ ^ (k - m) * (rQ ^ (2 * m + 1) *
          phi1 ((2 : Int) ^ (m + 1) * ((2 : Int) ^ m * g))
            (c * ((2 : Int) ^ m * g) - (2 : Int) ^ m * f)) := by
        rw [← hy, phi1_scale (by omega)]; grind
    _ ≤ (2 : Int) ^ (2 * m + 1) * rP ^ (2 * m + 1) *
          (rQ ^ (k - m) * phi1 f ((2 : Int) ^ m * g)) := by
        have := Int.mul_le_mul_of_nonneg_left hcon (rQ_pow_nonneg (k - m)); grind
    _ ≤ (2 : Int) ^ (2 * m + 1) * rP ^ (2 * m + 1) * (rP ^ (k - m) * B0) :=
        Int.mul_le_mul_of_nonneg_left hphi (Int.mul_nonneg (two_pow_nonneg _) (rP_pow_nonneg _))
    _ = (2 : Int) ^ (m + 1) * ((2 : Int) ^ m * (rP ^ (k - m) * rP ^ (2 * m + 1)) * B0) := by
        rw [show 2 * m + 1 = (m + 1) + m by omega, Int.pow_add]; grind

private theorem neg_convex_branch {A B X X' g f y v N : Int}
    (hA : 0 ≤ A) (hN : 2 ≤ N) (hv0 : 0 ≤ v) (hv1 : v ≤ N - 1)
    (hX : 2 * X' = X) (hy : 2 * y = g + v * f)
    (h0 : A * phi1 X g ≤ B) (h1 : A * phi1 X (g + (N - 1) * f) ≤ B) :
    2 * (A * phi1 X' y) ≤ B := by
  have hle : phi1 X (g + v * f) ≤ max (phi1 X g) (phi1 X (g + (N - 1) * f)) :=
    phi1_convex_max (u := N - 1 - v) (v := v) (by omega) hv0 (by omega)
      (by grind) (by grind) (Int.le_max_left _ _) (Int.le_max_right _ _)
  calc 2 * (A * phi1 X' y)
      = A * phi1 X (g + v * f) := by rw [← hX, ← hy, phi1_scale (by decide)]; grind
    _ ≤ A * max (phi1 X g) (phi1 X (g + (N - 1) * f)) := Int.mul_le_mul_of_nonneg_left hle hA
    _ ≤ B := mul_max_le h0 h1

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
          checkMat_apply (by decide) cert_m0 (by omega) (by omega)
        refine Int.le_of_mul_le_mul_left ?_ (by decide : (0 : Int) < 2)
        calc 2 * (rQ ^ (k + 1) * phi1 g ((g - f) / 2))
            = rQ ^ k * (rQ * phi1 (2 * g) (g - f)) := by
              rw [← h2g, phi1_scale (by decide), Int.pow_succ]; grind
          _ ≤ 2 * rP * (rQ ^ k * phi1 f g) := by
              have := Int.mul_le_mul_of_nonneg_left hlin (rQ_pow_nonneg k); grind
          _ ≤ 2 * (rP ^ (k + 1) * B0) := by
              have := Int.mul_le_mul_of_nonneg_left hphi (by decide : (0 : Int) ≤ 2 * rP)
              rw [Int.pow_succ]; grind
      | succ m' =>
        right
        let m := m' + 1
        refine ⟨m, by omega, by omega,
          swap_succ_branch (by omega) hm (Or.inl rfl) (by rw [Int.pow_succ]; grind) hphi,
          swap_succ_branch (by omega) hm (Or.inr rfl) (by rw [Int.pow_succ]; grind) hphi⟩
    · simp only [hg, and_false, ↓reduceIte]
      rw [show g % 2 = 0 by omega, Int.zero_mul, Int.add_zero]
      left
      refine ⟨m + 1, by omega, by omega, ?_⟩
      have h2g : 2 * (g / 2) = g := by omega
      rw [show k + 1 - (m + 1) = k - m by omega,
        show (2 : Int) ^ (m + 1) * (g / 2) = (2 : Int) ^ m * g by rw [Int.pow_succ]; grind]
      exact hphi
  · rw [ite_eq_right (show ¬ (0 < d ∧ g % 2 = 1) by omega)]
    have hbmod : g % 2 = 0 ∨ g % 2 = 1 := by omega
    have h2g : 2 * ((g + g % 2 * f) / 2) = g + g % 2 * f := by
      rcases hbmod with h0 | h1
      · rw [h0, Int.zero_mul, Int.add_zero]; omega
      · rw [h1, Int.one_mul]; omega
    have hQnn := rQ_pow_nonneg (k + n)
    cases n with
    | zero => omega
    | succ n' =>
      cases n' with
      | zero =>
        left
        refine ⟨0, Nat.zero_le _, by omega, ?_⟩
        simp only [Nat.sub_zero, Int.pow_zero, Int.one_mul]
        refine Int.le_of_mul_le_mul_left ?_ (by decide : (0 : Int) < 2)
        have hstep := neg_convex_branch (N := 2) (v := g % 2)
          hQnn (by decide) (by omega) (by omega) rfl h2g hphi0 hphi1
        rw [Int.pow_one] at hstep; grind
      | succ n'' =>
        right
        let n1 := n'' + 1
        have hsum : k + 1 + n1 = k + (n1 + 1) := by omega
        have hpow2 : (2 : Int) ^ (n1 + 1) = 2 * (2 : Int) ^ n1 := by rw [Int.pow_succ]; grind
        have hN : (2 : Int) ≤ (2 : Int) ^ (n1 + 1) := by have := two_pow_pos n1; omega
        have hX : 2 * ((2 : Int) ^ n1 * f) = (2 : Int) ^ (n1 + 1) * f := by rw [hpow2]; grind
        have hstep : ∀ y v, 0 ≤ v → v ≤ (2 : Int) ^ (n1 + 1) - 1 → 2 * y = g + v * f →
            rQ ^ (k + 1 + n1) * phi1 ((2 : Int) ^ n1 * f) y ≤
              (2 : Int) ^ n1 * rP ^ (k + 1 + n1) * B0 := fun y v hv0 hv1 hy => by
          rw [hsum]
          refine Int.le_of_mul_le_mul_left ?_ (by decide : (0 : Int) < 2)
          rw [show 2 * ((2 : Int) ^ n1 * rP ^ (k + (n1 + 1)) * B0) =
            (2 : Int) ^ (n1 + 1) * rP ^ (k + (n1 + 1)) * B0 by rw [hpow2]; grind]
          exact neg_convex_branch hQnn hN hv0 hv1 hX hy hphi0 hphi1
        exact ⟨n1, by omega, by omega,
          hstep _ (g % 2) (by omega) (by omega) h2g,
          hstep _ ((2 : Int) ^ (n1 + 1) - 2 + g % 2) (by omega) (by omega)
            (by rw [hpow2]; grind)⟩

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

private theorem pow118_step :
    (106 : Int) * (rP ^ 118 * (2 : Int) ^ 51) ≤ 100 * rQ ^ 118 := by
  unfold rP rQ; decide

private theorem pow590_bound :
    (106 : Int) ^ 5 * (rP ^ 590 * (2 : Int) ^ 255) ≤ 100 ^ 5 * rQ ^ 590 := by
  have h := int_pow_le_pow (by unfold rP; decide) pow118_step 5
  rw [Int.mul_pow, Int.mul_pow, Int.mul_pow, ← Int.pow_mul, ← Int.pow_mul, ← Int.pow_mul] at h
  exact h

private theorem final_bound_pos :
    (rP : Int) ^ 590 * (946 * (p25519 : Int)) < 857 * rQ ^ 590 := by
  have hp : (p25519 : Int) < (2 : Int) ^ 255 := p25519_lt_pow255
  have h1 : (106 : Int) ^ 5 * (rP ^ 590 * (946 * (p25519 : Int))) <
      946 * ((106 : Int) ^ 5 * (rP ^ 590 * (2 : Int) ^ 255)) := by
    have hpos : (0 : Int) < (106 : Int) ^ 5 * rP ^ 590 * 946 :=
      Int.mul_pos (Int.mul_pos (by decide) (int_pow_pos (by unfold rP; decide) 590)) (by decide)
    have hmul := Int.mul_lt_mul_of_pos_left hp hpos
    grind
  have h2 := Int.mul_le_mul_of_nonneg_left pow590_bound (by decide : (0 : Int) ≤ 946)
  have h3 : (946 : Int) * (100 ^ 5 * rQ ^ 590) ≤ (106 : Int) ^ 5 * (857 * rQ ^ 590) := by
    have hc : (946 : Int) * 100 ^ 5 ≤ 106 ^ 5 * 857 := by decide
    have := Int.mul_le_mul_of_nonneg_right hc (rQ_pow_nonneg 590)
    grind
  exact Int.lt_of_mul_lt_mul_left (Int.lt_of_lt_of_le h1 (Int.le_trans h2 h3))
    (by decide : (0 : Int) ≤ 106 ^ 5)

private theorem final_bound_neg :
    (rP : Int) ^ 591 * (946 * (p25519 : Int)) < 634 * rQ ^ 591 := by
  have hp : (p25519 : Int) < (2 : Int) ^ 255 := p25519_lt_pow255
  have h591P : rP ^ 591 = rP ^ 590 * rP := Int.pow_succ rP 590
  have h591Q : rQ ^ 591 = rQ ^ 590 * rQ := Int.pow_succ rQ 590
  rw [h591P, h591Q]
  have h1 : (106 : Int) ^ 5 * (rP ^ 590 * rP * (946 * (p25519 : Int))) <
      (946 * rP) * ((106 : Int) ^ 5 * (rP ^ 590 * (2 : Int) ^ 255)) := by
    have hpos : (0 : Int) < (106 : Int) ^ 5 * rP ^ 590 * (946 * rP) :=
      Int.mul_pos (Int.mul_pos (by decide) (int_pow_pos (by unfold rP; decide) 590))
        (by unfold rP; decide)
    have hmul := Int.mul_lt_mul_of_pos_left hp hpos
    grind
  have h2 := Int.mul_le_mul_of_nonneg_left pow590_bound
    (by unfold rP; decide : (0 : Int) ≤ 946 * rP)
  have h3 : (946 * rP) * (100 ^ 5 * rQ ^ 590) ≤ (106 : Int) ^ 5 * (634 * (rQ ^ 590 * rQ)) := by
    have hc : (946 * rP) * 100 ^ 5 ≤ 106 ^ 5 * (634 * rQ) := by unfold rP rQ; decide
    have := Int.mul_le_mul_of_nonneg_right hc (rQ_pow_nonneg 590)
    grind
  exact Int.lt_of_mul_lt_mul_left (Int.lt_of_lt_of_le h1 (Int.le_trans h2 h3))
    (by decide : (0 : Int) ≤ 106 ^ 5)

private theorem lb_scale {c w u x y : Int} (hc : 0 ≤ c) (hw : 0 ≤ w) (hu : 1 ≤ iabs u)
    (hlb : c * iabs (w * u) ≤ phi1 x y) : c * w ≤ phi1 x y := by
  rw [iabs_mul_nonneg hw] at hlb
  have h1 := Int.mul_le_mul_of_nonneg_left hu hw
  rw [Int.mul_one] at h1
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left h1 hc) hlb

public section

/-- Unconditional 590-step SafeGCD `divstep2` convergence for all nonzero `z mod p25519`. -/
theorem divstep2_590_converges (z : Nat) (hz : z % p25519 ≠ 0) :
    ∀ dk fk gk mat,
      divstep2Iter safeGcdSteps590 1 (p25519 : Int) ((z % p25519 : Nat) : Int) =
        (dk, fk, gk, mat) →
      (fk = 1 ∨ fk = -1) ∧ gk = 0 := by
  intro dk fk gk mat hiter
  have hg_lt : z % p25519 < p25519 := Nat.mod_lt z p25519_pos
  have hg0 : (0 : Int) ≤ ((z % p25519 : Nat) : Int) := Int.natCast_nonneg _
  have hgle : ((z % p25519 : Nat) : Int) ≤ (p25519 : Int) := by exact_mod_cast Nat.le_of_lt hg_lt
  have hp_pos : (0 : Int) < (p25519 : Int) := Int.natCast_pos.mpr p25519_pos
  have hinit : phi1 (p25519 : Int) ((z % p25519 : Nat) : Int) ≤ 946 * (p25519 : Int) := by
    refine phi1_convex_max (u := (p25519 : Int) - ((z % p25519 : Nat) : Int))
      (v := ((z % p25519 : Nat) : Int)) (by omega) hg0 (by omega)
      (x1 := (p25519 : Int)) (y1 := 0) (x2 := (p25519 : Int)) (y2 := (p25519 : Int))
      (by grind) (by grind) ?_ ?_
    · have h := phi1_scale (Int.le_of_lt hp_pos) 1 0
      rw [Int.mul_one, Int.mul_zero] at h
      rw [h, Int.mul_comm 946]
      exact Int.mul_le_mul_of_nonneg_left phi1_1_0 (Int.le_of_lt hp_pos)
    · have h := phi1_scale (Int.le_of_lt hp_pos) 1 1
      rw [Int.mul_one] at h
      rw [h, Int.mul_comm 946]
      exact Int.mul_le_mul_of_nonneg_left phi1_1_1 (Int.le_of_lt hp_pos)
  have hb0 : DivstepBound 0 (946 * (p25519 : Int)) 1 (p25519 : Int) ((z % p25519 : Nat) : Int) :=
    Or.inl ⟨0, Nat.le_refl 0, rfl, by
      rw [Nat.sub_zero, Int.pow_zero, Int.pow_zero, Int.pow_zero,
        Int.one_mul, Int.one_mul, Int.one_mul]
      exact hinit⟩
  have ⟨hbound, hinv, hgcd⟩ :
      DivstepBound safeGcdSteps590 (946 * (p25519 : Int)) dk fk gk ∧
      fk % 2 = 1 ∧
      Int.gcd fk gk = Int.gcd (p25519 : Int) ((z % p25519 : Nat) : Int) := by
    generalize hN : safeGcdSteps590 = N at hiter ⊢
    have h1 := divstep2_iter_bound N (946 * (p25519 : Int)) 1
      (p25519 : Int) ((z % p25519 : Nat) : Int) rfl hb0
    have h2 := divstep2_iter_invariant N 1 (p25519 : Int) ((z % p25519 : Nat) : Int) rfl
    have h3 := divstep2_iter_gcd N 1 (p25519 : Int) ((z % p25519 : Nat) : Int) rfl
    rw [hiter] at h1 h2 h3
    exact ⟨h1, h2.1, h3⟩
  have hgk0 : gk = 0 := Classical.byContradiction fun hne => by
    dsimp only [safeGcdSteps590] at hbound
    have hgk_ge1 : (1 : Int) ≤ iabs gk := by unfold iabs; omega
    have hfk_ge1 : (1 : Int) ≤ iabs fk := by unfold iabs; omega
    rcases hbound with ⟨m, hm, _, hphi⟩ | ⟨n, hn, _, hphi0, _⟩
    · have hlb := lb_scale (by decide) (two_pow_nonneg m) hgk_ge1 (lb_y fk ((2 : Int) ^ m * gk))
      have h590 : 857 * rQ ^ 590 ≤ rP ^ 590 * (946 * (p25519 : Int)) := by
        have hQs : rQ ^ 590 = rQ ^ (590 - m) * rQ ^ m := by
          rw [← Int.pow_add, show 590 - m + m = 590 by omega]
        have hPs : rP ^ 590 = rP ^ (590 - m) * rP ^ m := by
          rw [← Int.pow_add, show 590 - m + m = 590 by omega]
        calc 857 * rQ ^ 590
            ≤ rP ^ m * (rQ ^ (590 - m) * (857 * (2 : Int) ^ m)) := by
              have hQP := int_pow_le_pow (by decide : (0 : Int) ≤ rQ) (by decide : rQ ≤ 2 * rP) m
              have := Int.mul_le_mul_of_nonneg_left hQP
                (Int.mul_nonneg (by decide : (0 : Int) ≤ 857) (rQ_pow_nonneg (590 - m)))
              rw [Int.mul_pow] at this; rw [hQs]; grind
          _ ≤ rP ^ m * (rQ ^ (590 - m) * phi1 fk ((2 : Int) ^ m * gk)) :=
              Int.mul_le_mul_of_nonneg_left
                (Int.mul_le_mul_of_nonneg_left hlb (rQ_pow_nonneg (590 - m))) (rP_pow_nonneg m)
          _ ≤ rP ^ 590 * (946 * (p25519 : Int)) := by
              have := Int.mul_le_mul_of_nonneg_left hphi (rP_pow_nonneg m)
              rw [hPs]; grind
      have := final_bound_pos; omega
    · have hlb := lb_scale (by decide) (two_pow_nonneg n) hfk_ge1 (lb_x ((2 : Int) ^ n * fk) gk)
      have hstep1 : 634 * rQ ^ (590 + n) ≤ rP ^ (590 + n) * (946 * (p25519 : Int)) := by
        refine Int.le_of_mul_le_mul_left ?_ (two_pow_pos n)
        have := Int.mul_le_mul_of_nonneg_left hlb (rQ_pow_nonneg (590 + n))
        grind
      have h591 : 634 * rQ ^ 591 ≤ rP ^ 591 * (946 * (p25519 : Int)) := by
        refine Int.le_of_mul_le_mul_left ?_ (int_pow_pos (by decide : (0 : Int) < rP) (n - 1))
        have hPQ := int_pow_le_pow (by decide : (0 : Int) ≤ rP) (by decide : rP ≤ rQ) (n - 1)
        have hQs : rQ ^ (590 + n) = rQ ^ 591 * rQ ^ (n - 1) := by
          rw [← Int.pow_add, show 591 + (n - 1) = 590 + n by omega]
        have hPs : rP ^ (590 + n) = rP ^ 591 * rP ^ (n - 1) := by
          rw [← Int.pow_add, show 591 + (n - 1) = 590 + n by omega]
        have h1 := Int.mul_le_mul_of_nonneg_right hPQ
          (Int.mul_nonneg (by decide : (0 : Int) ≤ 634) (rQ_pow_nonneg 591))
        rw [hQs, hPs] at hstep1; grind
      have := final_bound_neg; omega
  refine ⟨?_, hgk0⟩
  rw [hgk0, Int.gcd_zero_right, gcd_p25519_eq_one hz] at hgcd
  omega

/-! ## 6. Unconditional Discharge of `SafeGcd590Assumptions` & 1-Core X25519 Refinement -/

/-- Both fields of `SafeGcd590Assumptions` proved unconditionally (`<= std3`, zero axioms). -/
theorem safeGcd590Assumptions_proved : SafeGcd590Assumptions where
  converges := divstep2_590_converges
  fermat := feMul_feInvChain_proved

/-- Unconditional equivalence between 590-step SafeGCD inversion and `X25519.feInvChain`. -/
theorem safeGcdInv590_eq_feInvChain_unconditional (z : Nat) :
    safeGcdInv590 z = X25519.feInvChain z :=
  safeGcdInv590_eq_feInvChain (divstep2_590_converges z) (feMul_feInvChain_proved z)

/-- Unconditional end-to-end refinement of 1-core BIO X25519 to `X25519.x25519Spec`. -/
theorem x25519_1core_refines_spec_unconditional (scalar u : List UInt8) :
    x25519Bio1Core scalar u = X25519.x25519Spec scalar u :=
  x25519_1core_refines_spec safeGcd590Assumptions_proved scalar u

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
