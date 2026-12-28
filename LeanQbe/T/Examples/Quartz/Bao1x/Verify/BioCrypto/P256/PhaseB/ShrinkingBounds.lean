/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256SafeGcdMath

/-!
# Unconditional 20-Batch Shrinking-Limb Bounds (`P256.PhaseB.ShrinkingBounds`)

Proves unconditionally (for every `1 ≤ k < n256` and every batch `b ∈ 0..20`) that the exact
`divstep2Iter (30 * b) 1 n256 k` state `(d_b, f_b, g_b)` fits strictly inside the signed
`(phaseBBatchT1 b + 1)`-limb capacity used by `p256_1core_phase_b_ecdsa.S`:
- Batches `b = 0..9` (`s ≤ 270`, `t1 = 8`, `287b`): forward monotonicity `|f|, |g| ≤ n256 < 2^256`.
- Batches `b = 10..12` (`s ∈ {300, 330, 360}`, `t1 ∈ {7, 7, 6}`, `255b/255b/223b`): 1-line
  quadratic Lyapunov function `Q(X, Y) = X² - X·Y + 2·Y²` (`rho = 5/6`) + `A = 2` induction
  `|g_s| ≤ 2·C(s)`.
- Batches `b = 13..20` (`s ≥ 390`, `t1 ∈ {6..2}`, `223b..95b`): 3-line backwards bound
  `|f_s| + |g_s| ≤ 2^(600 - s)` from `P256SafeGcdMath.divstep2_600_converges_n256`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-- Shrinking-limb parameter `t1` used by `p256_1core_phase_b_ecdsa.S` at batch `b ∈ 1..20`
(`rem = 20 - b`): `t1 = 2` for `rem = 0`, else `min 8 ((rem / 2) + 3)`. -/
def phaseBBatchT1 (b : Nat) : Nat :=
  let rem := 20 - b
  if rem = 0 then 2 else min 8 (rem / 2 + 3)

private noncomputable def lyapQ (x y : Int) : Int := x * x - x * y + 2 * y * y

private theorem int_sq_nn (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem int_pow_two (x : Int) : x ^ 2 = x * x := by
  rw [Int.pow_succ, Int.pow_one]

private theorem int_pow_le_pow {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Int.pow_succ, Int.pow_succ]
    exact Int.mul_le_mul (int_pow_le_pow ha hab n) hab ha (Int.pow_nonneg (by omega))

private theorem lyapQ_nonneg (x y : Int) : 0 ≤ lyapQ x y := by
  have h : 4 * lyapQ x y = (2 * x - y) * (2 * x - y) + 7 * (y * y) := by grind [lyapQ]
  have h1 := int_sq_nn (2 * x - y)
  have h2 := int_sq_nn y
  omega

private theorem lyapQ_lb_x (x y : Int) : 7 * (x * x) ≤ 8 * lyapQ x y := by
  have h : 8 * lyapQ x y - 7 * (x * x) = (x - 4 * y) * (x - 4 * y) := by grind [lyapQ]
  have h1 := int_sq_nn (x - 4 * y)
  omega

private theorem lyapQ_lb_y (x y : Int) : 7 * (y * y) ≤ 4 * lyapQ x y := by
  have h : 4 * lyapQ x y - 7 * (y * y) = (2 * x - y) * (2 * x - y) := by grind [lyapQ]
  have h1 := int_sq_nn (2 * x - y)
  omega

private theorem lyapQ_scale (c x y : Int) : lyapQ (c * x) (c * y) = c * c * lyapQ x y := by
  grind [lyapQ]

private theorem lyapQ_convex_y {u v : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) (hpos : 0 < u + v)
    {x y y1 y2 B : Int} (hy : (u + v) * y = u * y1 + v * y2)
    (h1 : lyapQ x y1 ≤ B) (h2 : lyapQ x y2 ≤ B) : lyapQ x y ≤ B := by
  have hdiff : (u + v) * (u * lyapQ x y1 + v * lyapQ x y2) -
      (u + v) * (u + v) * lyapQ x y =
      2 * u * v * ((y1 - y2) * (y1 - y2)) := by
    have hsy : (u + v) * (u + v) * lyapQ x y =
        ((u + v) * x) * ((u + v) * x) - ((u + v) * x) * ((u + v) * y) +
          2 * ((u + v) * y) * ((u + v) * y) := by grind [lyapQ]
    rw [hsy, hy]
    grind [lyapQ]
  have hsq : 0 ≤ 2 * u * v * ((y1 - y2) * (y1 - y2)) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) hu) hv) (int_sq_nn _)
  have hB : u * lyapQ x y1 + v * lyapQ x y2 ≤ (u + v) * B := by
    have ha := Int.mul_le_mul_of_nonneg_left h1 hu
    have hb := Int.mul_le_mul_of_nonneg_left h2 hv
    grind
  have hmul := Int.mul_le_mul_of_nonneg_left hB (Int.le_of_lt hpos)
  exact Int.le_of_mul_le_mul_left (a := (u + v) * (u + v)) (by grind) (Int.mul_pos hpos hpos)

private theorem lyapQ_swap0 (x y : Int) :
    36 * lyapQ (2 * y) (y - x) ≤ 100 * lyapQ x y := by
  have heq : lyapQ (2 * y) (y - x) = 2 * lyapQ x y := by grind [lyapQ]
  have hnn := lyapQ_nonneg x y
  omega

private theorem lyapQ_swap_m (m : Nat) (hm : 1 ≤ m) (c : Int)
    (hc : c = 1 ∨ c = (2 : Int) ^ (m + 1) - 1) (x y : Int) :
    36 ^ (2 * m + 1) * lyapQ ((2 : Int) ^ (m + 1) * y) (c * y - (2 : Int) ^ m * x) ≤
      (4 : Int) ^ (2 * m + 1) * 25 ^ (2 * m + 1) * lyapQ x y := by
  have h2m_pos : (0 : Int) < (2 : Int) ^ m := Int.pow_pos (by decide)
  have h2m1 : (2 : Int) ^ (m + 1) = 2 * (2 : Int) ^ m := by
    rw [Int.pow_succ]
    omega
  have hc0 : 0 ≤ c := by rcases hc with rfl | rfl <;> omega
  have hc1 : c ≤ (2 : Int) ^ (m + 1) := by rcases hc with rfl | rfl <;> omega
  have hconv : lyapQ ((2 : Int) ^ (m + 1) * y) (c * y - (2 : Int) ^ m * x) ≤
      ((2 : Int) ^ m * (2 : Int) ^ m) * max (lyapQ (2 * y) (-x)) (lyapQ (2 * y) (2 * y - x)) := by
    refine lyapQ_convex_y (u := (2 : Int) ^ (m + 1) - c) (v := c) (by omega) hc0 (by omega)
      (y1 := (2 : Int) ^ m * (-x)) (y2 := (2 : Int) ^ m * (2 * y - x)) (by grind) ?_ ?_
    · rw [h2m1, Int.mul_comm 2 ((2 : Int) ^ m), Int.mul_assoc, lyapQ_scale]
      exact Int.mul_le_mul_of_nonneg_left (Int.le_max_left _ _) (int_sq_nn _)
    · rw [h2m1, Int.mul_comm 2 ((2 : Int) ^ m), Int.mul_assoc, lyapQ_scale]
      exact Int.mul_le_mul_of_nonneg_left (Int.le_max_right _ _) (int_sq_nn _)
  have h5a : lyapQ (2 * y) (-x) ≤ 5 * lyapQ x y := by
    have h : 12 * (5 * lyapQ x y - lyapQ (2 * y) (-x)) =
        (6 * x - 7 * y) * (6 * x - 7 * y) + 23 * (y * y) := by grind [lyapQ]
    have h1 := int_sq_nn (6 * x - 7 * y)
    have h2 := int_sq_nn y
    omega
  have h5b : lyapQ (2 * y) (2 * y - x) ≤ 5 * lyapQ x y := by
    have h : 12 * (5 * lyapQ x y - lyapQ (2 * y) (2 * y - x)) =
        (6 * x + y) * (6 * x + y) + 23 * (y * y) := by grind [lyapQ]
    have h1 := int_sq_nn (6 * x + y)
    have h2 := int_sq_nn y
    omega
  have hmax : max (lyapQ (2 * y) (-x)) (lyapQ (2 * y) (2 * y - x)) ≤ 5 * lyapQ x y :=
    Int.max_le.mpr ⟨h5a, h5b⟩
  have hpow4 : ((2 : Int) ^ m) * ((2 : Int) ^ m) = (4 : Int) ^ m := by
    rw [← Int.mul_pow, show (2 : Int) * 2 = 4 from rfl]
  have hcomb : lyapQ ((2 : Int) ^ (m + 1) * y) (c * y - (2 : Int) ^ m * x) ≤
      5 * (4 : Int) ^ m * lyapQ x y := by
    have h1 := Int.mul_le_mul_of_nonneg_left hmax (int_sq_nn ((2 : Int) ^ m))
    rw [hpow4] at h1 hconv
    grind
  have hcoeff : 36 ^ (2 * m + 1) * (5 * (4 : Int) ^ m) ≤ (4 : Int) ^ (2 * m + 1) * 25 ^
    (2 * m + 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hsplitL : (36 : Int) ^ (2 * (k + 1) + 1) * (5 * (4 : Int) ^ (k + 1)) =
        (36 ^ 3 * 5 * 4) * (36 ^ 2 * 4) ^ k := by
      rw [show 2 * (k + 1) + 1 = 3 + 2 * k by omega, Int.pow_add, Int.pow_mul,
        Int.pow_succ 4 k, Int.mul_pow]
      grind
    have hsplitR : (4 : Int) ^ (2 * (k + 1) + 1) * 25 ^ (2 * (k + 1) + 1) =
        (4 ^ 3 * 25 ^ 3) * (4 ^ 2 * 25 ^ 2) ^ k := by
      rw [show 2 * (k + 1) + 1 = 3 + 2 * k by omega, Int.pow_add, Int.pow_add,
        Int.pow_mul, Int.pow_mul, Int.mul_pow]
      grind
    rw [hsplitL, hsplitR]
    exact Int.mul_le_mul (by decide : (36 : Int) ^ 3 * 5 * 4 ≤ 4 ^ 3 * 25 ^ 3)
      (int_pow_le_pow (by decide) (by decide) k)
      (Int.pow_nonneg (by decide : (0 : Int) ≤ 36 ^ 2 * 4)) (by decide)
  calc 36 ^ (2 * m + 1) * lyapQ ((2 : Int) ^ (m + 1) * y) (c * y - (2 : Int) ^ m * x)
      ≤ 36 ^ (2 * m + 1) * (5 * (4 : Int) ^ m * lyapQ x y) :=
        Int.mul_le_mul_of_nonneg_left hcomb (Int.pow_nonneg (by decide))
    _ = (36 ^ (2 * m + 1) * (5 * (4 : Int) ^ m)) * lyapQ x y := by grind
    _ ≤ ((4 : Int) ^ (2 * m + 1) * 25 ^ (2 * m + 1)) * lyapQ x y :=
        Int.mul_le_mul_of_nonneg_right hcoeff (lyapQ_nonneg x y)

private def QuadBound (s : Nat) (B0 d f g : Int) : Prop :=
  (∃ m : Nat, m ≤ s ∧ d = 2 * m + 1 ∧
    36 ^ (s - m) * lyapQ f ((2 : Int) ^ m * g) ≤ 25 ^ (s - m) * B0) ∨
  (∃ n : Nat, 1 ≤ n ∧ d = 1 - 2 * n ∧
    36 ^ (s + n) * lyapQ ((2 : Int) ^ n * f) g ≤ (4 : Int) ^ n * 25 ^ (s + n) * B0 ∧
    36 ^ (s + n) * lyapQ ((2 : Int) ^ n * f) (g + ((2 : Int) ^ n - 1) * f) ≤
      (4 : Int) ^ n * 25 ^ (s + n) * B0)

private theorem quadBound_step {s : Nat} {B0 d f g : Int} (hf : f % 2 = 1)
    (hb : QuadBound s B0 d f g) :
    let (d', f', g') := divstep2Spec d f g
    QuadBound (s + 1) B0 d' f' g' := by
  unfold divstep2Spec
  rcases hb with ⟨m, hm, hd, hq⟩ | ⟨n, hn, hd, hq0, hq1⟩
  · have hpos : 0 < d := by omega
    by_cases hg : g % 2 = 1
    · simp only [hpos, hg, and_self, ↓reduceIte]
      have h2g : 2 * ((g - f) / 2) = g - f := by omega
      cases m with
      | zero =>
        left
        refine ⟨0, Nat.zero_le _, by omega, ?_⟩
        simp only [Nat.sub_zero, Int.pow_zero, Int.one_mul] at hq ⊢
        have hsc : lyapQ (2 * g) (g - f) = 4 * lyapQ g ((g - f) / 2) := by
          have h := lyapQ_scale 2 g ((g - f) / 2)
          rw [h2g] at h
          grind
        have h1 := Int.mul_le_mul_of_nonneg_left (lyapQ_swap0 f g)
          (Int.pow_nonneg (m := s) (by decide : (0 : Int) ≤ 36))
        have h2 := Int.mul_le_mul_of_nonneg_left hq (by decide : (0 : Int) ≤ 100)
        rw [Int.pow_succ, Int.pow_succ]
        refine Int.le_of_mul_le_mul_left (a := (4 : Int)) ?_ (by decide)
        calc 4 * (36 ^ s * 36 * lyapQ g ((g - f) / 2))
            = 36 ^ s * (36 * (4 * lyapQ g ((g - f) / 2))) := by grind
          _ = 36 ^ s * (36 * lyapQ (2 * g) (g - f)) := by rw [hsc]
          _ ≤ 36 ^ s * (100 * lyapQ f g) := h1
          _ = 100 * (36 ^ s * lyapQ f g) := by grind
          _ ≤ 100 * (25 ^ s * B0) := h2
          _ = 4 * (25 ^ s * 25 * B0) := by grind
      | succ m' =>
        right
        have hswap : ∀ c : Int, (c = 1 ∨ c = (2 : Int) ^ (m' + 1 + 1) - 1) →
            ∀ y' : Int, (2 : Int) ^ (m' + 1 + 1) * y' = c * ((2 : Int) ^ (m' + 1) * g) -
              (2 : Int) ^ (m' + 1) * f →
            36 ^ (s + 1 + (m' + 1)) * lyapQ ((2 : Int) ^ (m' + 1) * g) y' ≤
              (4 : Int) ^ (m' + 1) * 25 ^ (s + 1 + (m' + 1)) * B0 := by
          intro c hc y' hy'
          have hsm := lyapQ_swap_m (m' + 1) (by omega) c hc f ((2 : Int) ^ (m' + 1) * g)
          have hsc := lyapQ_scale ((2 : Int) ^ (m' + 1 + 1)) ((2 : Int) ^ (m' + 1) * g) y'
          rw [hy'] at hsc
          have h4 : ((2 : Int) ^ (m' + 1 + 1)) * ((2 : Int) ^ (m' + 1 + 1)) =
              (4 : Int) ^ (m' + 2) := by
            rw [← Int.mul_pow, show (2 : Int) * 2 = 4 from rfl]
          have h4sp : (4 : Int) ^ (2 * (m' + 1) + 1) = (4 : Int) ^ (m' + 2) * (4 : Int) ^
            (m' + 1) := by
            rw [← Int.pow_add]
            congr 1
            omega
          refine Int.le_of_mul_le_mul_left ?_ (Int.pow_pos (n := (4 : Int)) (m := m' + 2) (by
            decide))
          rw [show s + 1 + (m' + 1) = (s - (m' + 1)) + (2 * (m' + 1) + 1) by omega,
            Int.pow_add 36, Int.pow_add 25]
          have h1 := Int.mul_le_mul_of_nonneg_left hsm
            (Int.pow_nonneg (m := s - (m' + 1)) (by decide : (0 : Int) ≤ 36))
          have h2 := Int.mul_le_mul_of_nonneg_left hq
            (Int.mul_nonneg (Int.pow_nonneg (m := 2 * (m' + 1) + 1) (by decide : (0 : Int) ≤ 4))
              (Int.pow_nonneg (m := 2 * (m' + 1) + 1) (by decide : (0 : Int) ≤ 25)))
          rw [hsc, h4, h4sp] at h1
          rw [h4sp] at h2
          grind
        exact ⟨m' + 1, by omega, by omega,
          hswap 1 (Or.inl rfl) _ (by
            rw [Int.pow_succ]
            grind),
          hswap _ (Or.inr rfl) _ (by
            rw [Int.pow_succ]
            grind)⟩
    · simp only [hg, and_false, ↓reduceIte]
      rw [show g % 2 = 0 by omega, Int.zero_mul, Int.add_zero]
      left
      refine ⟨m + 1, by omega, by omega, ?_⟩
      rw [show s + 1 - (m + 1) = s - m by omega,
        show (2 : Int) ^ (m + 1) * (g / 2) = (2 : Int) ^ m * g by
          have : 2 * (g / 2) = g := by omega
          rw [Int.pow_succ]
          grind]
      exact hq
  · rw [ite_eq_right (show ¬ (0 < d ∧ g % 2 = 1) by omega)]
    have h2g : 2 * ((g + g % 2 * f) / 2) = g + g % 2 * f := by
      rcases (by omega : g % 2 = 0 ∨ g % 2 = 1) with h | h <;> rw [h] <;> omega
    have hnegStep : ∀ (A B X X' y v N : Int), 0 ≤ A → 2 ≤ N → 0 ≤ v → v ≤ N - 1 →
        2 * X' = X → 2 * y = g + v * f →
        A * lyapQ X g ≤ B → A * lyapQ X (g + (N - 1) * f) ≤ B →
        4 * (A * lyapQ X' y) ≤ B := by
      intro A B X X' y v N hA hN hv0 hv1 hX hy h0 h1
      have hcv := lyapQ_convex_y (u := N - 1 - v) (v := v) (by omega) hv0 (by omega)
        (x := X) (y := g + v * f) (y1 := g) (y2 := g + (N - 1) * f) (by grind)
        (Int.le_max_left _ _) (Int.le_max_right _ _)
      have hsc := lyapQ_scale 2 X' y
      rw [hX, hy] at hsc
      have hA1 := Int.mul_le_mul_of_nonneg_left hcv hA
      rw [hsc] at hA1
      grind
    match n with
    | 0 => omega
    | 1 =>
      left
      refine ⟨0, Nat.zero_le _, by omega, ?_⟩
      simp only [Nat.sub_zero, Int.pow_zero, Int.one_mul]
      have hstep := hnegStep (36 ^ (s + 1)) (4 * 25 ^ (s + 1) * B0) (2 * f) f
        ((g + g % 2 * f) / 2) (g % 2) 2 (Int.pow_nonneg (by decide)) (by decide)
        (by omega) (by omega) rfl h2g (by simpa using hq0) (by simpa using hq1)
      have h4e : 4 * (25 ^ (s + 1) * B0) = 4 * 25 ^ (s + 1) * B0 := by grind
      omega
    | n1 + 2 =>
      let N : Int := (2 : Int) ^ (n1 + 2)
      have hpow2 : N = 2 * (2 : Int) ^ (n1 + 1) := by
        dsimp [N]
        rw [Int.pow_succ]
        omega
      have hN : (2 : Int) ≤ N := by
        have := Int.pow_pos (n := (2 : Int)) (m := n1 + 1) (by decide)
        omega
      have hstep (y v : Int) (hv0 : 0 ≤ v) (hv1 : v ≤ N - 1) (hy : 2 * y = g + v * f) :
          36 ^ (s + 1 + (n1 + 1)) * lyapQ ((2 : Int) ^ (n1 + 1) * f) y ≤
            (4 : Int) ^ (n1 + 1) * 25 ^ (s + 1 + (n1 + 1)) * B0 := by
        rw [show s + 1 + (n1 + 1) = s + (n1 + 2) by omega]
        refine Int.le_of_mul_le_mul_left (a := (4 : Int)) ?_ (by decide)
        have h4 : 4 * ((4 : Int) ^ (n1 + 1) * 25 ^ (s + (n1 + 2)) * B0) =
            (4 : Int) ^ (n1 + 2) * 25 ^ (s + (n1 + 2)) * B0 := by
          rw [Int.pow_succ (4 : Int) (n1 + 1)]
          grind
        rw [h4]
        exact hnegStep (36 ^ (s + (n1 + 2))) _ _ _ y v N (Int.pow_nonneg (by decide)) hN
          hv0 hv1 (by grind) hy hq0 hq1
      exact Or.inr ⟨n1 + 1, by omega, by omega,
        hstep _ (g % 2) (by omega) (by omega) h2g,
        hstep _ (N - 2 + g % 2) (by omega) (by omega) (by grind)⟩

private theorem quadBound_iter (s : Nat) (M g : Nat) (hM_odd : M % 2 = 1) (hg : g < M) :
    let (ds, fs, gs, _) := divstep2Iter s 1 (M : Int) (g : Int)
    QuadBound s (2 * (M : Int) * (M : Int)) ds fs gs := by
  have hb0 : QuadBound 0 (2 * (M : Int) * (M : Int)) 1 (M : Int) (g : Int) := by
    left
    refine ⟨0, Nat.le_refl 0, rfl, ?_⟩
    simp only [Nat.sub_zero, Int.pow_zero, Int.one_mul]
    have hdiff : 2 * (M : Int) * (M : Int) - lyapQ (M : Int) (g : Int) =
        ((M : Int) - (g : Int)) * ((M : Int) + 2 * (g : Int)) := by grind [lyapQ]
    have h1 : 0 ≤ ((M : Int) - (g : Int)) * ((M : Int) + 2 * (g : Int)) :=
      Int.mul_nonneg (by omega) (by omega)
    omega
  induction s with
  | zero => exact hb0
  | succ k ih =>
    have hinv := divstep2_iter_invariant k 1 (M : Int) (g : Int) (by omega)
    rcases hiter : divstep2Iter k 1 (M : Int) (g : Int) with ⟨dk, fk, gk, _⟩
    rw [hiter] at ih hinv
    simp only [divstep2Iter, hiter]
    exact quadBound_step hinv.1 ih

/-- Forward monotonicity of `divstep2Iter`: `|d_s| ≤ 2*s + 1` and `|f_s|, |g_s| ≤ M`. -/
theorem divstep2_d_and_fg_forward (s : Nat) (M g : Nat) (hM_odd : M % 2 = 1) (hg : g < M) :
    let (ds, fs, gs, _) := divstep2Iter s 1 (M : Int) (g : Int)
    (-(2 * (s : Int) + 1) ≤ ds ∧ ds ≤ 2 * (s : Int) + 1) ∧
    fs.natAbs ≤ M ∧ gs.natAbs ≤ M := by
  induction s with
  | zero =>
    simp only [divstep2Iter, Int.natAbs_natCast]
    omega
  | succ k ih =>
    rcases hiter : divstep2Iter k 1 (M : Int) (g : Int) with ⟨dk, fk, gk, _⟩
    rw [hiter] at ih
    simp only [divstep2Iter, hiter, divstep2Spec]
    split
    · dsimp only
      omega
    · dsimp only
      rcases (by omega : gk % 2 = 0 ∨ gk % 2 = 1) with h0 | h1
      · rw [h0]
        omega
      · rw [h1]
        omega

private theorem divstep2_iter_add_state (a b : Nat) (d0 f0 g0 : Int) :
    let r1 := divstep2Iter a d0 f0 g0
    let r2 := divstep2Iter (a + b) d0 f0 g0
    let r3 := divstep2Iter b r1.1 r1.2.1 r1.2.2.1
    r2.1 = r3.1 ∧ r2.2.1 = r3.2.1 ∧ r2.2.2.1 = r3.2.2.1 := by
  induction b with
  | zero => simp [divstep2Iter]
  | succ m ihm =>
    simp only [divstep2Iter] at ihm ⊢
    rcases h1 : divstep2Iter a d0 f0 g0 with ⟨da, fa, ga, _⟩
    rcases h2 : divstep2Iter (a + m) d0 f0 g0 with ⟨d2, f2, g2, _⟩
    rcases h3 : divstep2Iter m da fa ga with ⟨d3, f3, g3, _⟩
    rw [h1, h2, h3] at ihm
    dsimp only at ihm
    rcases ihm with ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl⟩

private theorem divstep2_backwards_iter (k : Nat) (d f g : Int) (hf : f % 2 = 1) :
    let (_, fk, gk, _) := divstep2Iter k d f g
    f.natAbs + g.natAbs ≤ 2 ^ k * (fk.natAbs + gk.natAbs) := by
  induction k generalizing d f g with
  | zero => simp [divstep2Iter]
  | succ n ih =>
    have h1 := divstep2_iter_add_state 1 n d f g
    rw [show 1 + n = n + 1 by omega] at h1
    rcases htot : divstep2Iter (n + 1) d f g with ⟨dt, ft, gt, _⟩
    rcases h1s : divstep2Iter 1 d f g with ⟨d1, f1, g1, _⟩
    have hst : divstep2Spec d f g = (d1, f1, g1) := by
      simp only [divstep2Iter] at h1s
      rcases hs : divstep2Spec d f g with ⟨a, b, c⟩
      rw [hs] at h1s
      cases h1s
      rfl
    rcases hrem : divstep2Iter n d1 f1 g1 with ⟨dr, fr, gr, _⟩
    rw [h1s, htot] at h1
    dsimp only at h1
    rw [hrem] at h1
    dsimp only at h1
    rcases h1 with ⟨_, hfeq, hgeq⟩
    have ⟨hf1, hstep⟩ : f1 % 2 = 1 ∧ f.natAbs + g.natAbs ≤ 2 * (f1.natAbs + g1.natAbs) := by
      unfold divstep2Spec at hst
      split at hst
      · rename_i hcond
        cases hst
        have h2 : 2 * ((g - f) / 2) = g - f := by omega
        exact ⟨hcond.2, by omega⟩
      · rcases (by omega : g % 2 = 0 ∨ g % 2 = 1) with h0 | h1'
        · rw [h0] at hst
          cases hst
          have h2 : 2 * ((g + 0 * f) / 2) = g := by omega
          exact ⟨hf, by omega⟩
        · rw [h1'] at hst
          cases hst
          have h2 : 2 * ((g + 1 * f) / 2) = g + f := by omega
          exact ⟨hf, by omega⟩
    have hrec := ih d1 f1 g1 hf1
    rw [hrem] at hrec
    dsimp only at hrec
    rw [← hfeq, ← hgeq] at hrec
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by
      rw [Nat.pow_succ]
      omega
    rw [hpow]
    calc f.natAbs + g.natAbs
        ≤ 2 * (f1.natAbs + g1.natAbs) := hstep
      _ ≤ 2 * (2 ^ n * (ft.natAbs + gt.natAbs)) := Nat.mul_le_mul_left 2 hrec
      _ = 2 * 2 ^ n * (ft.natAbs + gt.natAbs) := (Nat.mul_assoc ..).symm

/-- Backwards convergence bound from `600` steps: for any `s ≤ 600` and `1 ≤ k < n256`,
`|f_s| + |g_s| ≤ 2^(600 - s)`. -/
theorem divstep2_n256_backwards_bound (s : Nat) (hs : s ≤ 600) (k : Nat)
    (hk1 : 1 ≤ k) (hklt : k < n256) :
    let (_, fs, gs, _) := divstep2Iter s 1 (n256 : Int) (k : Int)
    fs.natAbs + gs.natAbs ≤ 2 ^ (600 - s) := by
  have hkmod : k % n256 = k := Nat.mod_eq_of_lt hklt
  have hconv := divstep2_600_converges_n256 k (by omega)
  have hinv := divstep2_iter_invariant s 1 (n256 : Int) (k : Int) (by decide)
  have hsp := divstep2_iter_add_state s (600 - s) 1 (n256 : Int) (k : Int)
  rw [Nat.add_sub_of_le hs] at hsp
  rcases hs_eq : divstep2Iter s 1 (n256 : Int) (k : Int) with ⟨ds, fs, gs, _⟩
  rcases h600 : divstep2Iter 600 1 (n256 : Int) (k : Int) with ⟨d6, f6, g6, m6⟩
  rcases hrem : divstep2Iter (600 - s) ds fs gs with ⟨dr, fr, gr, _⟩
  rw [hs_eq] at hinv
  rw [hs_eq, h600] at hsp
  dsimp only at hsp
  rw [hrem] at hsp
  dsimp only at hsp
  rcases hsp with ⟨_, rfl, rfl⟩
  have ⟨hf6, hg6⟩ := hconv d6 f6 g6 m6 (by simpa [safeGcdSteps600, hkmod] using h600)
  have hback := divstep2_backwards_iter (600 - s) ds fs gs hinv.1
  rw [hrem] at hback
  dsimp only at hback
  have hsum1 : f6.natAbs + g6.natAbs = 1 := by rcases hf6 with rfl | rfl <;> simp [hg6]
  rw [hsum1, Nat.mul_one] at hback
  exact hback

private theorem int_pow_add_eq (a : Int) {m n k : Nat} (h : m + n = k) :
    a ^ m * a ^ n = a ^ k := by
  rw [← h, Int.pow_add]

private theorem int_pow_le_nat (a n b m : Nat) (h : a ^ n ≤ b ^ m) :
    (a : Int) ^ n ≤ (b : Int) ^ m := by
  simpa only [Int.natCast_pow] using Int.ofNat_le.mpr h

private theorem int_two_pow_le {a b : Nat} (hab : a ≤ b) : (2 : Int) ^ a ≤ (2 : Int) ^ b := by
  have hsp : (2 : Int) ^ b = (2 : Int) ^ a * (2 : Int) ^ (b - a) := by
    rw [← Int.pow_add, Nat.add_sub_of_le hab]
  have hpos : (1 : Int) ≤ (2 : Int) ^ (b - a) := Int.pow_pos (by decide)
  have h := Int.mul_le_mul_of_nonneg_left hpos (Int.pow_nonneg (m := a) (by decide : (0 : Int) ≤ 2))
  rw [Int.mul_one] at h
  rwa [hsp]

private theorem pow_base_360_gt_one (s : Nat) (hs : s ≤ 360) :
    (7 : Int) ^ 15 * 36 ^ (15 * s) ≤
      (2 : Int) ^ 45 * 25 ^ (15 * s) * (2 * (n256 : Int) * (n256 : Int)) ^ 15 := by
  have hB : (2 : Int) ^ 510 ≤ 2 * (n256 : Int) * (n256 : Int) := by
    have hn : (2 : Int) ^ 255 ≤ (n256 : Int) := by
      have h := Int.ofNat_le.mpr (by decide : 2 ^ 255 ≤ n256)
      rw [Int.natCast_pow] at h
      exact h
    have hm := Int.mul_le_mul hn hn (Int.pow_nonneg (by decide)) (Int.natCast_nonneg n256)
    have hp : (2 : Int) ^ 255 * (2 : Int) ^ 255 = (2 : Int) ^ 510 :=
      int_pow_add_eq 2 (by decide)
    rw [hp] at hm
    have hnn : (0 : Int) ≤ (n256 : Int) * (n256 : Int) := int_sq_nn _
    have h2 : 2 * (n256 : Int) * (n256 : Int) = (n256 : Int) * (n256 : Int) +
        (n256 : Int) * (n256 : Int) := by
      rw [Int.mul_assoc, Int.two_mul]
    omega
  have hB15 : ((2 : Int) ^ 510) ^ 15 ≤ (2 * (n256 : Int) * (n256 : Int)) ^ 15 :=
    int_pow_le_pow (Int.pow_nonneg (by decide)) hB 15
  have h36le : (36 : Int) ^ (15 * s) ≤ 25 ^ (15 * s) * (2 : Int) ^ (15 * s) := by
    rw [← Int.mul_pow]
    exact int_pow_le_pow (by decide) (by decide) (15 * s)
  have h2le : (2 : Int) ^ (15 * s) ≤ ((2 : Int) ^ 510) ^ 15 := by
    rw [← Int.pow_mul]
    exact int_two_pow_le (by omega)
  have h7le : (7 : Int) ^ 15 ≤ (2 : Int) ^ 45 := int_pow_le_nat 7 15 2 45 (by decide)
  have h1 := Int.mul_le_mul h7le h36le (Int.pow_nonneg (by decide)) (Int.pow_nonneg (by decide))
  have h2 := Int.mul_le_mul_of_nonneg_left (Int.le_trans h2le hB15)
    (Int.mul_nonneg (Int.pow_nonneg (m := 45) (by decide : (0 : Int) ≤ 2))
      (Int.pow_nonneg (m := 15 * s) (by decide : (0 : Int) ≤ 25)))
  rw [← Int.mul_assoc] at h1
  exact Int.le_trans h1 h2

private theorem int_gcd_eq_one_of_prime {p k : Nat} (hp : ∀ d, d ∣ p → d = 1 ∨ d = p)
    (hk1 : 1 ≤ k) (hklt : k < p) : Int.gcd (p : Int) (k : Int) = 1 := by
  simp only [Int.gcd, Int.natAbs_natCast]
  rcases hp _ (Nat.gcd_dvd_left p k) with h1 | hpeq
  · exact h1
  · have hdvd := Nat.gcd_dvd_right p k
    rw [hpeq] at hdvd
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)

private theorem divstep2_f_pow22_le (s : Nat) (hs : s ≤ 360) (k : Nat)
    (hk1 : 1 ≤ k) (hklt : k < n256) :
    let (_, fs, _, _) := divstep2Iter s 1 (n256 : Int) (k : Int)
    (7 : Int) ^ 15 * 36 ^ (15 * s) * fs ^ 22 ≤
      (2 : Int) ^ 45 * 25 ^ (15 * s) * (2 * (n256 : Int) * (n256 : Int)) ^ 15 := by
  have hqb := quadBound_iter s n256 k n256_odd hklt
  have hgcd := divstep2_iter_gcd s 1 (n256 : Int) (k : Int) (by decide)
  have hcop : Int.gcd (n256 : Int) (k : Int) = 1 :=
    int_gcd_eq_one_of_prime n256_isPrime.2 hk1 hklt
  rcases hiter : divstep2Iter s 1 (n256 : Int) (k : Int) with ⟨ds, fs, gs, _⟩
  rw [hiter] at hqb hgcd
  have hB0_pos : (0 : Int) < 2 * (n256 : Int) * (n256 : Int) := by
    have hn : (0 : Int) < (n256 : Int) := by decide
    exact Int.mul_pos (Int.mul_pos (by decide) hn) hn
  have hbase360 := pow_base_360_gt_one s hs
  generalize (2 * (n256 : Int) * (n256 : Int)) = B0 at hqb hB0_pos hbase360 ⊢
  dsimp only
  have h36nn : ∀ n, (0 : Int) ≤ 36 ^ n := fun _ => Int.pow_nonneg (by decide)
  have h25nn : ∀ n, (0 : Int) ≤ 25 ^ n := fun _ => Int.pow_nonneg (by decide)
  have hfs2_nn : (0 : Int) ≤ fs * fs := int_sq_nn fs
  have hfs22 : fs ^ 22 = (fs * fs) ^ 11 := by
    rw [← int_pow_two, ← Int.pow_mul, show (2 * 11 : Nat) = 22 from rfl]
  rcases hqb with ⟨m, hm, _, hq⟩ | ⟨n, hn, _, hq0, _⟩
  · by_cases hg0 : gs = 0
    · dsimp only at hgcd
      rw [hg0, Int.gcd_zero_right, hcop] at hgcd
      have hfs1 : fs * fs = 1 := by
        have : fs = 1 ∨ fs = -1 := by omega
        rcases this with rfl | rfl <;> rfl
      rw [hfs22, hfs1, Int.one_pow, Int.mul_one]
      exact hbase360
    · have h1 : 7 * (4 : Int) ^ m * 36 ^ (s - m) ≤ 4 * 25 ^ (s - m) * B0 := by
        have hgy : (4 : Int) ^ m ≤ ((2 : Int) ^ m * gs) * ((2 : Int) ^ m * gs) := by
          have hgs1 : 1 ≤ gs * gs := by
            have h1 := Nat.mul_le_mul (show 1 ≤ gs.natAbs by omega) (show 1 ≤ gs.natAbs by omega)
            have h2 : (gs * gs).natAbs = gs.natAbs * gs.natAbs := Int.natAbs_mul gs gs
            have h3 := int_sq_nn gs
            omega
          have h4 : ((2 : Int) ^ m * gs) * ((2 : Int) ^ m * gs) = (4 : Int) ^ m * (gs * gs) := by
            have : (2 : Int) ^ m * (2 : Int) ^ m = (4 : Int) ^ m := by
              rw [← Int.mul_pow]
              rfl
            grind
          rw [h4]
          have := Int.mul_le_mul_of_nonneg_left hgs1
            (Int.pow_nonneg (m := m) (by decide : (0 : Int) ≤ 4))
          omega
        have hly := lyapQ_lb_y fs ((2 : Int) ^ m * gs)
        have hmul := Int.mul_le_mul_of_nonneg_left
          (Int.le_trans (Int.mul_le_mul_of_nonneg_left hgy (by decide)) hly) (h36nn (s - m))
        have hq4 := Int.mul_le_mul_of_nonneg_left hq (by decide : (0 : Int) ≤ 4)
        grind
      have h2 : 7 * 36 ^ (s - m) * (fs * fs) ≤ 8 * 25 ^ (s - m) * B0 := by
        have hlx := lyapQ_lb_x fs ((2 : Int) ^ m * gs)
        have hmul := Int.mul_le_mul_of_nonneg_left hlx (h36nn (s - m))
        have hq8 := Int.mul_le_mul_of_nonneg_left hq (by decide : (0 : Int) ≤ 8)
        grind
      have hp1 := int_pow_le_pow
        (Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.pow_nonneg (by
          decide))) (h36nn (s - m))) h1 4
      have hp2 := int_pow_le_pow
        (Int.mul_nonneg (Int.mul_nonneg (by decide) (h36nn (s - m))) hfs2_nn) h2 11
      have hmul12 := Int.mul_le_mul hp2 hp1
        (Int.pow_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.pow_nonneg (by decide)))
          (h36nn (s - m))))
        (Int.pow_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) (h25nn (s - m)))
          (Int.le_of_lt hB0_pos)))
      have h36m : ((36 : Int) ^ 15) ^ m ≤ ((4 : Int) ^ 4 * 25 ^ 15) ^ m :=
        int_pow_le_pow (Int.pow_nonneg (by decide)) (by
          have h := Int.ofNat_le.mpr (by decide : 36 ^ 15 ≤ 4 ^ 4 * 25 ^ 15)
          rw [Int.natCast_mul, Int.natCast_pow, Int.natCast_pow, Int.natCast_pow] at h
          exact h) m
      have hsp36 : 36 ^ (15 * s) = 36 ^ (15 * (s - m)) * ((36 : Int) ^ 15) ^ m := by
        rw [← Int.pow_mul, ← Int.pow_add]
        congr 1
        omega
      have hsp25 : 25 ^ (15 * s) = 25 ^ (15 * (s - m)) * ((25 : Int) ^ 15) ^ m := by
        rw [← Int.pow_mul, ← Int.pow_add]
        congr 1
        omega
      rw [hfs22, hsp36, hsp25]
      have hL : (7 : Int) ^ 15 * (36 ^ (15 * (s - m)) * ((4 : Int) ^ 4 * 25 ^ 15) ^ m) *
        (fs * fs) ^ 11 =
          ((7 * 36 ^ (s - m) * (fs * fs)) ^ 11 * (7 * (4 : Int) ^ m * 36 ^ (s - m)) ^ 4) *
            ((25 : Int) ^ 15) ^ m := by
        simp only [Int.mul_pow, ← Int.pow_mul]
        have h7 : (7 : Int) ^ 15 = 7 ^ 11 * 7 ^ 4 := (int_pow_add_eq 7 (by decide)).symm
        have h36e : (36 : Int) ^ (15 * (s - m)) = 36 ^ ((s - m) * 11) * 36 ^ ((s - m) * 4) := by
          rw [← Int.pow_add]
          congr 1
          omega
        have h4e : (4 : Int) ^ (4 * m) = 4 ^ (m * 4) := by
          congr 1
          omega
        rw [h7, h36e, h4e]
        ac_rfl
      have hR : ((8 * 25 ^ (s - m) * B0) ^ 11 * (4 * 25 ^ (s - m) * B0) ^ 4) *
        ((25 : Int) ^ 15) ^ m =
          (2 : Int) ^ 41 * (25 ^ (15 * (s - m)) * ((25 : Int) ^ 15) ^ m) * B0 ^ 15 := by
        simp only [Int.mul_pow, ← Int.pow_mul]
        have h241 : (8 : Int) ^ 11 * (4 : Int) ^ 4 = (2 : Int) ^ 41 := by
          rw [show (8 : Int) = 2 ^ 3 from rfl, show (4 : Int) = 2 ^ 2 from rfl,
            ← Int.pow_mul, ← Int.pow_mul]
          exact int_pow_add_eq 2 (by decide)
        have h25e : (25 : Int) ^ (15 * (s - m)) = 25 ^ ((s - m) * 11) * 25 ^ ((s - m) * 4) := by
          rw [← Int.pow_add]
          congr 1
          omega
        have hB15 : B0 ^ 15 = B0 ^ 11 * B0 ^ 4 := (int_pow_add_eq B0 (by decide)).symm
        rw [← h241, h25e, hB15]
        ac_rfl
      have hstep1 : (7 : Int) ^ 15 * (36 ^ (15 * (s - m)) * ((36 : Int) ^ 15) ^ m) *
        (fs * fs) ^ 11 ≤
          (7 : Int) ^ 15 * (36 ^ (15 * (s - m)) * ((4 : Int) ^ 4 * 25 ^ 15) ^ m) *
            (fs * fs) ^ 11 := by
        have hnn := Int.mul_nonneg (Int.mul_nonneg (Int.pow_nonneg (m := 15) (by
          decide : (0 : Int) ≤ 7)) (h36nn (15 * (s - m)))) (Int.pow_nonneg (m := 11) hfs2_nn)
        have hm' := Int.mul_le_mul_of_nonneg_left h36m hnn
        have hl : (7 : Int) ^ 15 * 36 ^ (15 * (s - m)) * (fs * fs) ^ 11 * ((36 : Int) ^ 15) ^ m =
            (7 : Int) ^ 15 * (36 ^ (15 * (s - m)) * ((36 : Int) ^ 15) ^ m) * (fs * fs) ^ 11 := by
          ac_rfl
        have hr : (7 : Int) ^ 15 * 36 ^ (15 * (s - m)) * (fs * fs) ^ 11 *
            ((4 : Int) ^ 4 * 25 ^ 15) ^ m =
            (7 : Int) ^ 15 * (36 ^ (15 * (s - m)) * ((4 : Int) ^ 4 * 25 ^ 15) ^ m) *
              (fs * fs) ^ 11 := by
          ac_rfl
        rwa [hl, hr] at hm'
      have hstep2 := Int.mul_le_mul_of_nonneg_right hmul12 (Int.pow_nonneg (m := m) (h25nn 15))
      rw [← hL, hR] at hstep2
      have h41le45 : (2 : Int) ^ 41 ≤ (2 : Int) ^ 45 := int_two_pow_le (by decide)
      have hstep3 := Int.mul_le_mul_of_nonneg_right h41le45
        (Int.mul_nonneg (Int.mul_nonneg (h25nn (15 * (s - m)))
          (Int.pow_nonneg (m := m) (h25nn 15)))
          (Int.pow_nonneg (m := 15) (Int.le_of_lt hB0_pos)))
      calc (7 : Int) ^ 15 * (36 ^ (15 * (s - m)) * (36 ^ 15) ^ m) * (fs * fs) ^ 11
          ≤ (2 : Int) ^ 41 * (25 ^ (15 * (s - m)) * (25 ^ 15) ^ m) * B0 ^ 15 :=
            Int.le_trans hstep1 hstep2
        _ = (2 : Int) ^ 41 * ((25 ^ (15 * (s - m)) * (25 ^ 15) ^ m) * B0 ^ 15) := by ac_rfl
        _ ≤ (2 : Int) ^ 45 * ((25 ^ (15 * (s - m)) * (25 ^ 15) ^ m) * B0 ^ 15) := hstep3
        _ = (2 : Int) ^ 45 * (25 ^ (15 * (s - m)) * (25 ^ 15) ^ m) * B0 ^ 15 := by ac_rfl
  · have hlx := lyapQ_lb_x ((2 : Int) ^ n * fs) gs
    have h4 : ((2 : Int) ^ n * fs) * ((2 : Int) ^ n * fs) = (4 : Int) ^ n * (fs * fs) := by
      have : (2 : Int) ^ n * (2 : Int) ^ n = (4 : Int) ^ n := by
        rw [← Int.mul_pow]
        rfl
      grind
    rw [h4] at hlx
    have h36s : 7 * 36 ^ s * (fs * fs) ≤ 8 * 25 ^ s * B0 := by
      have h1 : (4 : Int) ^ n * (36 ^ (s + n) * (7 * (fs * fs))) ≤
          (4 : Int) ^ n * (8 * 25 ^ (s + n) * B0) := by
        have ha := Int.mul_le_mul_of_nonneg_left hlx (h36nn (s + n))
        have hb := Int.mul_le_mul_of_nonneg_left hq0 (by decide : (0 : Int) ≤ 8)
        grind
      have h2 := Int.le_of_mul_le_mul_left h1 (Int.pow_pos (n := (4 : Int)) (by decide))
      rw [Int.pow_add 36, Int.pow_add 25] at h2
      have h25le36 : (25 : Int) ^ n ≤ 36 ^ n := int_pow_le_pow (by decide) (by decide) n
      refine Int.le_of_mul_le_mul_right (a := (36 : Int) ^ n) ?_ (Int.pow_pos (by decide))
      have hr := Int.mul_le_mul_of_nonneg_left h25le36
        (Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 8) (h25nn s))
          (Int.le_of_lt hB0_pos))
      grind
    have hfs_ge1 : 1 ≤ fs * fs := by
      have hinv := divstep2_iter_invariant s 1 (n256 : Int) (k : Int) (by decide)
      rw [hiter] at hinv
      have h1 := Nat.mul_le_mul (show 1 ≤ fs.natAbs by omega) (show 1 ≤ fs.natAbs by omega)
      have h2 : (fs * fs).natAbs = fs.natAbs * fs.natAbs := Int.natAbs_mul fs fs
      omega
    have h36s1 : 7 * 36 ^ s ≤ 8 * 25 ^ s * B0 := by
      have := Int.mul_le_mul_of_nonneg_left hfs_ge1
        (Int.mul_nonneg (by decide : (0 : Int) ≤ 7) (h36nn s))
      omega
    have hp11 := int_pow_le_pow (Int.mul_nonneg (Int.mul_nonneg (by
      decide) (h36nn s)) hfs2_nn) h36s 11
    have hp4 := int_pow_le_pow (Int.mul_nonneg (by decide) (h36nn s)) h36s1 4
    have hmul := Int.mul_le_mul hp11 hp4
      (Int.pow_nonneg (Int.mul_nonneg (by decide) (h36nn s)))
      (Int.pow_nonneg (Int.mul_nonneg (Int.mul_nonneg (by
        decide) (h25nn s)) (Int.le_of_lt hB0_pos)))
    rw [hfs22]
    have hL : (7 : Int) ^ 15 * 36 ^ (15 * s) * (fs * fs) ^ 11 =
        (7 * 36 ^ s * (fs * fs)) ^ 11 * (7 * 36 ^ s) ^ 4 := by
      simp only [Int.mul_pow, ← Int.pow_mul]
      have h7 : (7 : Int) ^ 15 = 7 ^ 11 * 7 ^ 4 := (int_pow_add_eq 7 (by decide)).symm
      have h36e : (36 : Int) ^ (15 * s) = 36 ^ (s * 11) * 36 ^ (s * 4) := by
        rw [← Int.pow_add]
        congr 1
        omega
      rw [h7, h36e]
      ac_rfl
    have hR : (8 * 25 ^ s * B0) ^ 11 * (8 * 25 ^ s * B0) ^ 4 =
        (2 : Int) ^ 45 * 25 ^ (15 * s) * B0 ^ 15 := by
      simp only [Int.mul_pow, ← Int.pow_mul]
      have h245 : (8 : Int) ^ 11 * (8 : Int) ^ 4 = (2 : Int) ^ 45 := by
        rw [show (8 : Int) = 2 ^ 3 from rfl, ← Int.pow_mul, ← Int.pow_mul]
        exact int_pow_add_eq 2 (by decide)
      have h25e : (25 : Int) ^ (15 * s) = 25 ^ (s * 11) * 25 ^ (s * 4) := by
        rw [← Int.pow_add]
        congr 1
        omega
      have hB15 : B0 ^ 15 = B0 ^ 11 * B0 ^ 4 := (int_pow_add_eq B0 (by decide)).symm
      rw [← h245, h25e, hB15]
      ac_rfl
    rw [hL, ← hR]
    exact hmul

private theorem divstep2_g_pow22_le (s : Nat) (hs : s ≤ 360) (k : Nat)
    (hk1 : 1 ≤ k) (hklt : k < n256) :
    let (_, _, gs, _) := divstep2Iter s 1 (n256 : Int) (k : Int)
    (7 : Int) ^ 15 * 36 ^ (15 * s) * gs ^ 22 ≤
      (2 : Int) ^ 67 * 25 ^ (15 * s) * (2 * (n256 : Int) * (n256 : Int)) ^ 15 := by
  have hB0_pos : (0 : Int) < 2 * (n256 : Int) * (n256 : Int) := by
    have hn : (0 : Int) < (n256 : Int) := by decide
    exact Int.mul_pos (Int.mul_pos (by decide) hn) hn
  induction s with
  | zero =>
    simp only [divstep2Iter, Nat.mul_zero, Int.pow_zero, Int.mul_one]
    have hgk : ((k : Int) * (k : Int)) ≤ 2 * (n256 : Int) * (n256 : Int) := by
      have h1 := Int.mul_le_mul (show (k : Int) ≤ (n256 : Int) by omega)
        (show (k : Int) ≤ (n256 : Int) by omega) (by omega) (by omega)
      have h2 := int_sq_nn (n256 : Int)
      have hB : 2 * (n256 : Int) * (n256 : Int) =
          (n256 : Int) * (n256 : Int) + (n256 : Int) * (n256 : Int) := by
        rw [Int.mul_assoc, Int.two_mul]
      omega
    generalize (2 * (n256 : Int) * (n256 : Int)) = B0 at hB0_pos hgk ⊢
    have hk22 : (k : Int) ^ 22 = ((k : Int) * (k : Int)) ^ 11 := by
      rw [← int_pow_two, ← Int.pow_mul, show (2 * 11 : Nat) = 22 from rfl]
    have h1 := int_pow_le_pow (int_sq_nn (k : Int)) hgk 11
    have h7 : (7 : Int) ^ 15 ≤ (2 : Int) ^ 67 := int_pow_le_nat 7 15 2 67 (by decide)
    have hB1 : B0 ^ 11 ≤ B0 ^ 15 := by
      have hge1 : 1 ≤ B0 ^ 4 := Int.pow_pos hB0_pos
      have hm := Int.mul_le_mul_of_nonneg_left hge1 (Int.pow_nonneg (m :=
        11) (Int.le_of_lt hB0_pos))
      rw [Int.mul_one, int_pow_add_eq B0 (by decide : 11 + 4 = 15)] at hm
      exact hm
    rw [hk22]
    exact Int.mul_le_mul h7 (Int.le_trans h1 hB1) (Int.pow_nonneg (int_sq_nn _))
      (Int.pow_nonneg (by decide))
  | succ t ih =>
    have hf := divstep2_f_pow22_le t (by omega) k hk1 hklt
    have hg := ih (by omega)
    have hinv := divstep2_iter_invariant t 1 (n256 : Int) (k : Int) (by decide)
    rcases hiter : divstep2Iter t 1 (n256 : Int) (k : Int) with ⟨dt, ft, gt, _⟩
    rw [hiter] at hf hg hinv
    have hft_odd : ft % 2 = 1 := hinv.1
    simp only [divstep2Iter, hiter]
    generalize (2 * (n256 : Int) * (n256 : Int)) = B0 at hB0_pos hf hg ⊢
    have hstepAbs : 2 * (divstep2Spec dt ft gt).2.2.natAbs ≤ gt.natAbs + ft.natAbs := by
      unfold divstep2Spec
      by_cases hcond : 0 < dt ∧ gt % 2 = 1
      · simp only [hcond, and_self, ↓reduceIte]
        have hgt_odd : gt % 2 = 1 := hcond.2
        have h2 : 2 * ((gt - ft) / 2) = gt - ft := by omega
        omega
      · simp only [hcond, ↓reduceIte]
        rcases (by omega : gt % 2 = 0 ∨ gt % 2 = 1) with h0 | h1
        · rw [h0]
          have h2 : 2 * ((gt + 0 * ft) / 2) = gt := by omega
          omega
        · rw [h1]
          have h2 : 2 * ((gt + 1 * ft) / 2) = gt + ft := by omega
          omega
    rcases hsp : divstep2Spec dt ft gt with ⟨d', f', g'⟩
    rw [hsp] at hstepAbs
    dsimp only at hstepAbs ⊢
    have hcase : (2 * g'.natAbs ≤ 3 * ft.natAbs) ∨ (4 * g'.natAbs ≤ 3 * gt.natAbs) := by omega
    have h22_abs : ∀ z : Int, (z.natAbs : Int) ^ 22 = z ^ 22 := fun z => by
      have hsq : (z.natAbs : Int) * (z.natAbs : Int) = z * z := by
        have h1 : (z * z).natAbs = z.natAbs * z.natAbs := Int.natAbs_mul z z
        have h2 := int_sq_nn z
        omega
      rw [show (22 : Nat) = 2 * 11 from rfl, Int.pow_mul, Int.pow_mul, int_pow_two, int_pow_two,
        hsq]
    have hfac : (3 : Int) ^ 22 * 36 ^ 15 ≤ (4 : Int) ^ 22 * 25 ^ 15 := by
      have h1 : (3 : Int) ^ 11 * 6 ^ 15 ≤ (4 : Int) ^ 11 * 5 ^ 15 := by
        have h := Int.ofNat_le.mpr (by decide : 3 ^ 11 * 6 ^ 15 ≤ 4 ^ 11 * 5 ^ 15)
        rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_pow, Int.natCast_pow,
          Int.natCast_pow, Int.natCast_pow] at h
        exact h
      have h2 := Int.mul_le_mul h1 h1
        (Int.mul_nonneg (Int.pow_nonneg (by decide)) (Int.pow_nonneg (by decide)))
        (Int.mul_nonneg (Int.pow_nonneg (by decide)) (Int.pow_nonneg (by decide)))
      have hL : ((3 : Int) ^ 11 * 6 ^ 15) * ((3 : Int) ^ 11 * 6 ^ 15) =
        (3 : Int) ^ 22 * 36 ^ 15 := by
        rw [show (36 : Int) = 6 * 6 from rfl, Int.mul_pow, show (22 : Nat) = 11 + 11 from rfl,
          Int.pow_add]
        ac_rfl
      have hR : ((4 : Int) ^ 11 * 5 ^ 15) * ((4 : Int) ^ 11 * 5 ^ 15) =
        (4 : Int) ^ 22 * 25 ^ 15 := by
        rw [show (25 : Int) = 5 * 5 from rfl, Int.mul_pow, show (22 : Nat) = 11 + 11 from rfl,
          Int.pow_add]
        ac_rfl
      rwa [hL, hR] at h2
    have h36s : (36 : Int) ^ (15 * (t + 1)) = 36 ^ (15 * t) * 36 ^ 15 := by
      rw [Nat.mul_add, Nat.mul_one, Int.pow_add]
    have h25s : (25 : Int) ^ (15 * (t + 1)) = 25 ^ (15 * t) * 25 ^ 15 := by
      rw [Nat.mul_add, Nat.mul_one, Int.pow_add]
    rw [h36s, h25s]
    rcases hcase with hcf | hcg
    · have hp : ((2 : Int) * g'.natAbs) ^ 22 ≤ ((3 : Int) * ft.natAbs) ^ 22 :=
        int_pow_le_pow (by omega) (by exact_mod_cast hcf) 22
      rw [Int.mul_pow, Int.mul_pow, h22_abs g', h22_abs ft] at hp
      have hmul := Int.mul_le_mul_of_nonneg_left hp
        (Int.mul_nonneg (Int.pow_nonneg (m := 15) (by decide : (0 : Int) ≤ 7))
          (Int.pow_nonneg (m := 15 * t) (by decide : (0 : Int) ≤ 36)))
      have h22 : (2 : Int) ^ 22 * (2 : Int) ^ 45 = (2 : Int) ^ 67 := int_pow_add_eq 2 (by decide)
      have h422 : (4 : Int) ^ 22 = (2 : Int) ^ 22 * (2 : Int) ^ 22 := by
        rw [← Int.mul_pow]
        rfl
      refine Int.le_of_mul_le_mul_left (a := (2 : Int) ^ 22) ?_ (Int.pow_pos (by decide))
      have hstep1 : (2 : Int) ^ 22 * ((7 : Int) ^ 15 * (36 ^ (15 * t) * 36 ^ 15) * g' ^ 22) ≤
          (3 : Int) ^ 22 * 36 ^ 15 * ((7 : Int) ^ 15 * 36 ^ (15 * t) * ft ^ 22) := by
        have hm := Int.mul_le_mul_of_nonneg_right hmul (Int.pow_nonneg (m := 15) (by
          decide : (0 : Int) ≤ 36))
        have hl : (7 : Int) ^ 15 * 36 ^ (15 * t) * ((2 : Int) ^ 22 * g' ^ 22) * 36 ^ 15 =
            (2 : Int) ^ 22 * ((7 : Int) ^ 15 * (36 ^ (15 * t) * 36 ^ 15) * g' ^ 22) := by ac_rfl
        have hr : (7 : Int) ^ 15 * 36 ^ (15 * t) * ((3 : Int) ^ 22 * ft ^ 22) * 36 ^ 15 =
            (3 : Int) ^ 22 * 36 ^ 15 * ((7 : Int) ^ 15 * 36 ^ (15 * t) * ft ^ 22) := by ac_rfl
        rwa [hl, hr] at hm
      have hstep2 := Int.mul_le_mul_of_nonneg_left hf
        (Int.mul_nonneg (Int.pow_nonneg (m := 22) (by decide : (0 : Int) ≤ 3))
          (Int.pow_nonneg (m := 15) (by decide : (0 : Int) ≤ 36)))
      have hstep3 := Int.mul_le_mul_of_nonneg_right hfac
        (Int.mul_nonneg (Int.mul_nonneg (Int.pow_nonneg (m := 45) (by decide : (0 : Int) ≤ 2))
          (Int.pow_nonneg (m := 15 * t) (by decide : (0 : Int) ≤ 25)))
          (Int.pow_nonneg (m := 15) (Int.le_of_lt hB0_pos)))
      rw [h422] at hstep3
      rw [← h22]
      calc (2 : Int) ^ 22 * ((7 : Int) ^ 15 * (36 ^ (15 * t) * 36 ^ 15) * g' ^ 22)
          ≤ (3 : Int) ^ 22 * 36 ^ 15 * ((7 : Int) ^ 15 * 36 ^ (15 * t) * ft ^ 22) := hstep1
        _ ≤ (3 : Int) ^ 22 * 36 ^ 15 * ((2 : Int) ^ 45 * 25 ^ (15 * t) * B0 ^ 15) := hstep2
        _ = ((3 : Int) ^ 22 * 36 ^ 15) * ((2 : Int) ^ 45 * 25 ^ (15 * t) * B0 ^ 15) := by ac_rfl
        _ ≤ ((2 : Int) ^ 22 * (2 : Int) ^ 22 * 25 ^ 15) *
            ((2 : Int) ^ 45 * 25 ^ (15 * t) * B0 ^ 15) := hstep3
        _ = (2 : Int) ^ 22 * ((2 : Int) ^ 22 * (2 : Int) ^ 45 * (25 ^
          (15 * t) * 25 ^ 15) * B0 ^ 15) := by
            ac_rfl
    · have hp : ((4 : Int) * g'.natAbs) ^ 22 ≤ ((3 : Int) * gt.natAbs) ^ 22 :=
        int_pow_le_pow (by omega) (by exact_mod_cast hcg) 22
      rw [Int.mul_pow, Int.mul_pow, h22_abs g', h22_abs gt] at hp
      have hmul := Int.mul_le_mul_of_nonneg_left hp
        (Int.mul_nonneg (Int.pow_nonneg (m := 15) (by decide : (0 : Int) ≤ 7))
          (Int.pow_nonneg (m := 15 * t) (by decide : (0 : Int) ≤ 36)))
      refine Int.le_of_mul_le_mul_left (a := (4 : Int) ^ 22) ?_ (Int.pow_pos (by decide))
      have hstep1 : (4 : Int) ^ 22 * ((7 : Int) ^ 15 * (36 ^ (15 * t) * 36 ^ 15) * g' ^ 22) ≤
          (3 : Int) ^ 22 * 36 ^ 15 * ((7 : Int) ^ 15 * 36 ^ (15 * t) * gt ^ 22) := by
        have hm := Int.mul_le_mul_of_nonneg_right hmul (Int.pow_nonneg (m := 15) (by
          decide : (0 : Int) ≤ 36))
        have hl : (7 : Int) ^ 15 * 36 ^ (15 * t) * ((4 : Int) ^ 22 * g' ^ 22) * 36 ^ 15 =
            (4 : Int) ^ 22 * ((7 : Int) ^ 15 * (36 ^ (15 * t) * 36 ^ 15) * g' ^ 22) := by ac_rfl
        have hr : (7 : Int) ^ 15 * 36 ^ (15 * t) * ((3 : Int) ^ 22 * gt ^ 22) * 36 ^ 15 =
            (3 : Int) ^ 22 * 36 ^ 15 * ((7 : Int) ^ 15 * 36 ^ (15 * t) * gt ^ 22) := by ac_rfl
        rwa [hl, hr] at hm
      have hstep2 := Int.mul_le_mul_of_nonneg_left hg
        (Int.mul_nonneg (Int.pow_nonneg (m := 22) (by decide : (0 : Int) ≤ 3))
          (Int.pow_nonneg (m := 15) (by decide : (0 : Int) ≤ 36)))
      have hstep3 := Int.mul_le_mul_of_nonneg_right hfac
        (Int.mul_nonneg (Int.mul_nonneg (Int.pow_nonneg (m := 67) (by decide : (0 : Int) ≤ 2))
          (Int.pow_nonneg (m := 15 * t) (by decide : (0 : Int) ≤ 25)))
          (Int.pow_nonneg (m := 15) (Int.le_of_lt hB0_pos)))
      calc (4 : Int) ^ 22 * ((7 : Int) ^ 15 * (36 ^ (15 * t) * 36 ^ 15) * g' ^ 22)
          ≤ (3 : Int) ^ 22 * 36 ^ 15 * ((7 : Int) ^ 15 * 36 ^ (15 * t) * gt ^ 22) := hstep1
        _ ≤ (3 : Int) ^ 22 * 36 ^ 15 * ((2 : Int) ^ 67 * 25 ^ (15 * t) * B0 ^ 15) := hstep2
        _ ≤ ((4 : Int) ^ 22 * 25 ^ 15) * ((2 : Int) ^ 67 * 25 ^ (15 * t) * B0 ^ 15) := hstep3
        _ = (4 : Int) ^ 22 * ((2 : Int) ^ 67 * (25 ^ (15 * t) * 25 ^ 15) * B0 ^ 15) := by ac_rfl

private theorem pow22_lt_of_bound {z : Int} {s cap : Nat}
    (hz : (7 : Int) ^ 15 * 36 ^ (15 * s) * z ^ 22 ≤
      (2 : Int) ^ 67 * 25 ^ (15 * s) * (2 * (n256 : Int) * (n256 : Int)) ^ 15)
    (h15 : s % 15 = 0) (hcap : 7762 ≤ 22 * cap + 118 * (s / 15) + 24) :
    z.natAbs < 2 ^ cap := by
  have hB : 2 * (n256 : Int) * (n256 : Int) < (2 : Int) ^ 513 := by
    have hn : (n256 : Int) < (2 : Int) ^ 256 := by
      have h := Int.ofNat_lt.mpr n256_lt_pow256
      rw [Int.natCast_pow] at h
      exact h
    have hm := Int.mul_lt_mul_of_pos_left hn (by decide : (0 : Int) < (n256 : Int))
    have hm2 := Int.mul_lt_mul_of_pos_right hn (Int.pow_pos (m := 256) (by decide : (0 : Int) < 2))
    have hpow : (2 : Int) ^ 256 * (2 : Int) ^ 256 = (2 : Int) ^ 512 :=
      int_pow_add_eq 2 (by decide)
    have hpow2 : (2 : Int) ^ 513 = 2 * (2 : Int) ^ 512 :=
      (Int.pow_succ (2 : Int) 512).trans (Int.mul_comm _ _)
    have hmul : (n256 : Int) * (n256 : Int) < (2 : Int) ^ 512 := by
      rw [hpow] at hm2
      exact Int.lt_trans hm hm2
    rw [Int.mul_assoc, hpow2]
    exact Int.mul_lt_mul_of_pos_left hmul (by decide)
  have h236 : ((236 : Int) * 25 ^ 15) ^ s ≤ ((36 : Int) ^ 15) ^ s :=
    int_pow_le_pow (Int.mul_nonneg (by decide) (Int.pow_nonneg (by decide))) (by
      have h := Int.ofNat_le.mpr (by decide : 236 * 25 ^ 15 ≤ 36 ^ 15)
      rw [Int.natCast_mul, Int.natCast_pow, Int.natCast_pow] at h
      exact h) s
  rw [Int.mul_pow, ← Int.pow_mul, ← Int.pow_mul] at h236
  have h236_2 : ((2 : Int) ^ 118) ^ (s / 15) ≤ ((236 : Int) ^ 15) ^ (s / 15) :=
    int_pow_le_pow (Int.pow_nonneg (by decide)) (int_pow_le_nat 2 118 236 15 (by decide)) (s / 15)
  rw [← Int.pow_mul, ← Int.pow_mul, show 15 * (s / 15) = s by omega] at h236_2
  have h7 : (2 : Int) ^ 24 ≤ (7 : Int) ^ 15 := int_pow_le_nat 2 24 7 15 (by decide)
  have hz22_abs : (z.natAbs : Int) ^ 22 = z ^ 22 := by
    have hsq : (z.natAbs : Int) * (z.natAbs : Int) = z * z := by
      have h1 : (z * z).natAbs = z.natAbs * z.natAbs := Int.natAbs_mul z z
      have h2 := int_sq_nn z
      omega
    rw [show (22 : Nat) = 2 * 11 from rfl, Int.pow_mul, Int.pow_mul, int_pow_two, int_pow_two, hsq]
  have hB15 : (2 * (n256 : Int) * (n256 : Int)) ^ 15 < ((2 : Int) ^ 513) ^ 15 := by
    have hpos : (0 : Int) ≤ 2 * (n256 : Int) * (n256 : Int) := by
      have hn : (0 : Int) ≤ (n256 : Int) := Int.natCast_nonneg n256
      exact Int.mul_nonneg (Int.mul_nonneg (by decide) hn) hn
    have hlt_pow : ∀ (a b : Int) (n : Nat), 0 ≤ a → a < b → 1 ≤ n → a ^ n < b ^ n := by
      intro a b n ha hab hn1
      induction n with
      | zero => omega
      | succ m ih =>
        rw [Int.pow_succ, Int.pow_succ]
        cases m with
        | zero => simpa using hab
        | succ m' =>
          have h1 := ih (by omega)
          have hbp : 0 < b ^ (m' + 1) := Int.pow_pos (by omega)
          exact Int.lt_of_le_of_lt
            (Int.mul_le_mul_of_nonneg_right (Int.le_of_lt h1) ha)
            (Int.mul_lt_mul_of_pos_left hab hbp)
    exact hlt_pow _ _ 15 hpos hB (by decide)
  rw [← Int.pow_mul] at hB15
  have hlt_main : (2 : Int) ^ (24 + 118 * (s / 15)) * (z.natAbs : Int) ^ 22 <
      (2 : Int) ^ 7762 := by
    refine Int.lt_of_mul_lt_mul_right (a := (25 : Int) ^ (15 * s)) ?_
      (Int.pow_nonneg (n := (25 : Int)) (m := 15 * s) (by decide))
    have h2l : (2 : Int) ^ (24 + 118 * (s / 15)) * (25 : Int) ^ (15 * s) ≤
        (7 : Int) ^ 15 * 36 ^ (15 * s) := by
      rw [Int.pow_add]
      have hm1 := Int.mul_le_mul h7 h236_2 (Int.pow_nonneg (by decide))
        (Int.pow_nonneg (by decide))
      have hm2 := Int.mul_le_mul_of_nonneg_left h236
        (Int.pow_nonneg (m := 15) (by decide : (0 : Int) ≤ 7))
      have hm3 := Int.mul_le_mul_of_nonneg_right hm1
        (Int.pow_nonneg (m := 15 * s) (by decide : (0 : Int) ≤ 25))
      rw [← Int.mul_assoc] at hm2
      exact Int.le_trans hm3 hm2
    have hL := Int.mul_le_mul_of_nonneg_right h2l
      (Int.pow_nonneg (m := 22) (Int.natCast_nonneg z.natAbs))
    have hR := Int.mul_lt_mul_of_pos_left hB15
      (Int.mul_pos (Int.pow_pos (m := 67) (by decide : (0 : Int) < 2))
        (Int.pow_pos (m := 15 * s) (by decide : (0 : Int) < 25)))
    rw [hz22_abs] at hL
    have h27762 : (2 : Int) ^ 67 * (2 : Int) ^ (513 * 15) = (2 : Int) ^ 7762 :=
      int_pow_add_eq 2 (by decide)
    have hL' : (2 : Int) ^ (24 + 118 * (s / 15)) * (z.natAbs : Int) ^ 22 *
        (25 : Int) ^ (15 * s) ≤
        (7 : Int) ^ 15 * 36 ^ (15 * s) * z ^ 22 := by
      calc (2 : Int) ^ (24 + 118 * (s / 15)) * (z.natAbs : Int) ^ 22 * (25 : Int) ^ (15 * s)
          = (2 : Int) ^ (24 + 118 * (s / 15)) * (25 : Int) ^ (15 * s) * (z.natAbs : Int) ^ 22 := by
            ac_rfl
        _ ≤ (7 : Int) ^ 15 * 36 ^ (15 * s) * z ^ 22 := by
          rw [hz22_abs]
          exact hL
    have hR' : (2 : Int) ^ 67 * (25 : Int) ^ (15 * s) * (2 * (n256 : Int) * (n256 : Int)) ^ 15 <
        (2 : Int) ^ 7762 * (25 : Int) ^ (15 * s) := by
      calc (2 : Int) ^ 67 * (25 : Int) ^ (15 * s) * (2 * (n256 : Int) * (n256 : Int)) ^ 15
          < (2 : Int) ^ 67 * (25 : Int) ^ (15 * s) * (2 : Int) ^ (513 * 15) := hR
        _ = (2 : Int) ^ 7762 * (25 : Int) ^ (15 * s) := by
          rw [← h27762, Int.mul_assoc, Int.mul_comm ((25 : Int) ^ (15 * s)), ← Int.mul_assoc]
    exact Int.lt_of_le_of_lt (Int.le_trans hL' hz) hR'
  have hlt22 : (z.natAbs : Int) ^ 22 < ((2 : Int) ^ cap) ^ 22 := by
    rw [← Int.pow_mul]
    have hle : (2 : Int) ^ 7762 ≤ (2 : Int) ^ (24 + 118 * (s / 15) + cap * 22) :=
      int_two_pow_le (by omega)
    have htot := Int.lt_of_lt_of_le hlt_main hle
    rw [Int.pow_add (2 : Int) (24 + 118 * (s / 15)) (cap * 22)] at htot
    exact Int.lt_of_mul_lt_mul_left htot
      (Int.pow_nonneg (n := (2 : Int)) (m := 24 + 118 * (s / 15)) (by decide))
  exact Classical.byContradiction fun hge => by
    have hgeI : (2 : Int) ^ cap ≤ (z.natAbs : Int) := by
      exact_mod_cast Nat.le_of_not_lt hge
    have hp := int_pow_le_pow (Int.pow_nonneg (by decide)) hgeI 22
    exact Int.not_le.mpr hlt22 hp

/-- **Headline Shrinking-Limb Bound Theorem (`divstep2_n256_batch_bounds`):**
For every `1 ≤ k < n256` and every batch `b ∈ 0..20` (`s = 30 * b`):
1. `|d_s| ≤ 2 * s + 1` (so firmware `m = -(d + 1) / 2` lies strictly in `[-601, 600]`),
2. If `1 ≤ b`, both `|f_s|` and `|g_s|` fit strictly in signed `(phaseBBatchT1 b + 1)` limbs
   (`< 2^(32 * (phaseBBatchT1 b + 1) - 1)`), AND
3. If `b < 20`, both `|f_s|` and `|g_s|` ALSO fit strictly in the NEXT batch's signed
   `(phaseBBatchT1 (b + 1) + 1)` limbs (`< 2^(32 * (phaseBBatchT1 (b + 1) + 1) - 1)`). -/
theorem divstep2_n256_batch_bounds (b : Nat) (hb : b ≤ 20) (k : Nat)
    (hk1 : 1 ≤ k) (hklt : k < n256) :
    let (ds, fs, gs, _) := divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)
    (-(2 * ((30 * b : Nat) : Int) + 1) ≤ ds ∧ ds ≤ 2 * ((30 * b : Nat) : Int) + 1) ∧
    (1 ≤ b → fs.natAbs < 2 ^ (32 * (phaseBBatchT1 b + 1) - 1) ∧
             gs.natAbs < 2 ^ (32 * (phaseBBatchT1 b + 1) - 1)) ∧
    (b < 20 → fs.natAbs < 2 ^ (32 * (phaseBBatchT1 (b + 1) + 1) - 1) ∧
              gs.natAbs < 2 ^ (32 * (phaseBBatchT1 (b + 1) + 1) - 1)) := by
  have hfwd := divstep2_d_and_fg_forward (30 * b) n256 k n256_odd hklt
  have hback := divstep2_n256_backwards_bound (30 * b) (by omega) k hk1 hklt
  rcases hiter : divstep2Iter (30 * b) 1 (n256 : Int) (k : Int) with ⟨ds, fs, gs, _⟩
  rw [hiter] at hfwd hback
  have hfgCap : ∀ cap : Nat,
      (256 ≤ cap ∨ 600 - 30 * b < cap ∨
        (30 * b ≤ 360 ∧ 7762 ≤ 22 * cap + 118 * (2 * b) + 24)) →
      fs.natAbs < 2 ^ cap ∧ gs.natAbs < 2 ^ cap := by
    intro cap hcond
    rcases hcond with h256 | hbk | ⟨hs360, hlyap⟩
    · have hn := n256_lt_pow256
      have hpow : 2 ^ 256 ≤ 2 ^ cap := Nat.pow_le_pow_right (by decide) h256
      omega
    · have hpow : 2 ^ (600 - 30 * b) < 2 ^ cap := Nat.pow_lt_pow_right (by decide) hbk
      omega
    · have hf := divstep2_f_pow22_le (30 * b) hs360 k hk1 hklt
      have hg := divstep2_g_pow22_le (30 * b) hs360 k hk1 hklt
      rw [hiter] at hf hg
      have hf' : (7 : Int) ^ 15 * 36 ^ (15 * (30 * b)) * fs ^ 22 ≤
          (2 : Int) ^ 67 * 25 ^ (15 * (30 * b)) * (2 * (n256 : Int) * (n256 : Int)) ^ 15 := by
        have h45 : (2 : Int) ^ 45 ≤ (2 : Int) ^ 67 := int_two_pow_le (by decide)
        have hnn : (0 : Int) ≤ 25 ^ (15 * (30 * b)) * (2 * (n256 : Int) * (n256 : Int)) ^ 15 :=
          Int.mul_nonneg (Int.pow_nonneg (by decide))
            (Int.pow_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) (by decide)) (by decide)))
        have hm := Int.mul_le_mul_of_nonneg_right h45 hnn
        rw [← Int.mul_assoc, ← Int.mul_assoc] at hm
        exact Int.le_trans hf hm
      exact ⟨pow22_lt_of_bound hf' (by omega)
          (by simpa [show 30 * b / 15 = 2 * b by omega] using hlyap),
        pow22_lt_of_bound hg (by omega) (by simpa [show 30 * b / 15 = 2 * b by omega] using hlyap)⟩
  refine ⟨hfwd.1, fun hb1 => hfgCap _ ?_, fun hb20 => hfgCap _ ?_⟩
  · rcases (by omega : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨
      b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 ∨ b = 16 ∨ b = 17 ∨ b = 18 ∨ b = 19 ∨
      b = 20) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨
      b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 ∨ b = 16 ∨ b = 17 ∨ b = 18 ∨
      b = 19) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB
