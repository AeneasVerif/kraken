/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# SWAR `0x6000`-Biased 15+15 `divstep2` Arithmetic Foundations
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-! ## 1. SWAR `0x6000`-Biased 15+15 `divstep2` -/

/-- 2×2 integer transition matrix for Bernstein-Yang `divstep2` (`[[u, v], [q, r]]`). -/
structure SwarMat where
  u : Int
  v : Int
  q : Int
  r : Int
  deriving DecidableEq, Repr

/-- Identity 2×2 transition matrix `[[1, 0], [0, 1]]`. -/
def SwarMat.id : SwarMat := ⟨1, 0, 0, 1⟩

/-- 2×2 matrix multiplication `B * A`. -/
def SwarMat.mul (B A : SwarMat) : SwarMat :=
  ⟨B.u * A.u + B.v * A.q, B.u * A.v + B.v * A.r,
   B.q * A.u + B.r * A.q, B.q * A.v + B.r * A.r⟩

/-- Row-1 L1 norm `|u| + |v|`. -/
def SwarMat.l1Row1 (M : SwarMat) : Nat := M.u.natAbs + M.v.natAbs

/-- Row-2 L1 norm `|q| + |r|`. -/
def SwarMat.l1Row2 (M : SwarMat) : Nat := M.q.natAbs + M.r.natAbs

/-- State of integer `divstep2` iterations (`m` or `d`, `f`, `g`, transition matrix `mat`). -/
structure DivstepState where
  m : Int
  f : Int
  g : Int
  mat : SwarMat
  deriving DecidableEq, Repr

/-- Single step of standard Bernstein-Yang `divstep2` parameterized by odd integer
`d = 2 * delta`. -/
def byDivstep2Step (s : DivstepState) : DivstepState :=
  if s.m > 0 ∧ s.g % 2 ≠ 0 then
    ⟨2 - s.m, s.g, (s.g - s.f) / 2,
      ⟨2 * s.mat.q, 2 * s.mat.r, s.mat.q - s.mat.u, s.mat.r - s.mat.v⟩⟩
  else if s.g % 2 ≠ 0 then
    ⟨s.m + 2, s.f, (s.g + s.f) / 2,
      ⟨2 * s.mat.u, 2 * s.mat.v, s.mat.q + s.mat.u, s.mat.r + s.mat.v⟩⟩
  else
    ⟨s.m + 2, s.f, s.g / 2, ⟨2 * s.mat.u, 2 * s.mat.v, s.mat.q, s.mat.r⟩⟩

/-- Single step of firmware `m = -delta - 1/2` `divstep2` (`c = (m < 0 && g odd)`). -/
def mDivstep2Step (s : DivstepState) : DivstepState :=
  if s.m < 0 ∧ s.g % 2 ≠ 0 then
    ⟨-s.m - 2, s.g, (s.g - s.f) / 2,
      ⟨2 * s.mat.q, 2 * s.mat.r, s.mat.q - s.mat.u, s.mat.r - s.mat.v⟩⟩
  else if s.g % 2 ≠ 0 then
    ⟨s.m - 1, s.f, (s.g + s.f) / 2,
      ⟨2 * s.mat.u, 2 * s.mat.v, s.mat.q + s.mat.u, s.mat.r + s.mat.v⟩⟩
  else
    ⟨s.m - 1, s.f, s.g / 2, ⟨2 * s.mat.u, 2 * s.mat.v, s.mat.q, s.mat.r⟩⟩

/-- Iterate `byDivstep2Step` `k` times. -/
def byDivstep2N : Nat → DivstepState → DivstepState
  | 0, s => s
  | k + 1, s => byDivstep2N k (byDivstep2Step s)

/-- Iterate `mDivstep2Step` `k` times. -/
def mDivstep2N : Nat → DivstepState → DivstepState
  | 0, s => s
  | k + 1, s => mDivstep2N k (mDivstep2Step s)

theorem SwarMat.mul_id_right (M : SwarMat) : M.mul SwarMat.id = M := by
  cases M; simp [SwarMat.mul, SwarMat.id]

theorem SwarMat.mul_id_left (M : SwarMat) : SwarMat.id.mul M = M := by
  cases M; simp [SwarMat.mul, SwarMat.id]

theorem SwarMat.mul_assoc (C B A : SwarMat) : (C.mul B).mul A = C.mul (B.mul A) := by
  cases C; cases B; cases A
  simp only [SwarMat.mul, SwarMat.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- Map firmware state `(m, f, g, M)` to Bernstein-Yang state `(-(2*m + 1), f, g, M)`. -/
def DivstepState.toBY (s : DivstepState) : DivstepState :=
  ⟨-(2 * s.m + 1), s.f, s.g, s.mat⟩

/-- Exact single-step equivalence between firmware `m = -delta - 1/2` and Bernstein-Yang
`d = -(2 * m + 1)`. -/
theorem mDivstep2Step_equiv_byDivstep2Step (s : DivstepState) :
    byDivstep2Step s.toBY = (mDivstep2Step s).toBY := by
  unfold byDivstep2Step mDivstep2Step DivstepState.toBY
  dsimp only
  by_cases h1 : s.m < 0 ∧ s.g % 2 ≠ 0
  · have h1' : -(2 * s.m + 1) > 0 ∧ s.g % 2 ≠ 0 := ⟨by omega, h1.2⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1'), ite_eq_left_of_eq_true _ _ (eq_true h1)]
    dsimp only; congr 1; omega
  · have h1' : ¬(-(2 * s.m + 1) > 0 ∧ s.g % 2 ≠ 0) := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1'), ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h2 : s.g % 2 ≠ 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true h2)]
      dsimp only; congr 1; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h2)]
      dsimp only; congr 1; omega

/-- Exact `k`-step equivalence between `mDivstep2N` and Bernstein-Yang `byDivstep2N` via
`d = -(2 * m + 1)`. -/
theorem mDivstep2N_equiv_byDivstep2N (k : Nat) (s : DivstepState) :
    byDivstep2N k s.toBY = (mDivstep2N k s).toBY := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [byDivstep2N, mDivstep2N, mDivstep2Step_equiv_byDivstep2Step]
    exact ih (mDivstep2Step s)

/-- Right-multiply the matrix component of a `DivstepState`. -/
def DivstepState.mulRight (s : DivstepState) (A : SwarMat) : DivstepState :=
  ⟨s.m, s.f, s.g, s.mat.mul A⟩

/-- Right-multiplication equivariance of one `mDivstep2Step`. -/
theorem mDivstep2Step_mul_right (s : DivstepState) (A : SwarMat) :
    mDivstep2Step (s.mulRight A) = (mDivstep2Step s).mulRight A := by
  unfold mDivstep2Step DivstepState.mulRight
  dsimp only
  by_cases h1 : s.m < 0 ∧ s.g % 2 ≠ 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]; simp only [SwarMat.mul]; grind
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h2 : s.g % 2 ≠ 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]; simp only [SwarMat.mul]; grind
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]; simp only [SwarMat.mul]; grind

/-- Right-multiplication equivariance of `k` steps of `mDivstep2N`. -/
theorem mDivstep2N_mul_right (k : Nat) (s : DivstepState) (A : SwarMat) :
    mDivstep2N k (s.mulRight A) = (mDivstep2N k s).mulRight A := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [mDivstep2N, mDivstep2Step_mul_right]
    exact ih (mDivstep2Step s)

/-- Exact additive step composition `mDivstep2N (k1 + k2) s = mDivstep2N k2 (mDivstep2N k1 s)`. -/
theorem mDivstep2N_add (k1 k2 : Nat) (s : DivstepState) :
    mDivstep2N (k1 + k2) s = mDivstep2N k2 (mDivstep2N k1 s) := by
  induction k1 generalizing s with
  | zero => simp [mDivstep2N]
  | succ k1 ih =>
    rw [show k1 + 1 + k2 = (k1 + k2) + 1 by omega]
    simp only [mDivstep2N]
    exact ih (mDivstep2Step s)

/-- Exact matrix-product composition for `k1 + k2` divsteps: `M_{k1+k2} = M2 * M1`. -/
theorem mDivstep2N_compose (k1 k2 : Nat) (m f g : Int) :
    let s1 := mDivstep2N k1 ⟨m, f, g, SwarMat.id⟩
    let s2 := mDivstep2N k2 ⟨s1.m, s1.f, s1.g, SwarMat.id⟩
    mDivstep2N (k1 + k2) ⟨m, f, g, SwarMat.id⟩ = ⟨s2.m, s2.f, s2.g, s2.mat.mul s1.mat⟩ := by
  dsimp only
  rw [mDivstep2N_add]
  have hmr := mDivstep2N_mul_right k2
    ⟨(mDivstep2N k1 ⟨m, f, g, SwarMat.id⟩).m,
     (mDivstep2N k1 ⟨m, f, g, SwarMat.id⟩).f,
     (mDivstep2N k1 ⟨m, f, g, SwarMat.id⟩).g, SwarMat.id⟩
    (mDivstep2N k1 ⟨m, f, g, SwarMat.id⟩).mat
  have heq : DivstepState.mulRight
      ⟨(mDivstep2N k1 ⟨m, f, g, SwarMat.id⟩).m,
       (mDivstep2N k1 ⟨m, f, g, SwarMat.id⟩).f,
       (mDivstep2N k1 ⟨m, f, g, SwarMat.id⟩).g, SwarMat.id⟩
      (mDivstep2N k1 ⟨m, f, g, SwarMat.id⟩).mat =
      mDivstep2N k1 ⟨m, f, g, SwarMat.id⟩ := by
    cases mDivstep2N k1 ⟨m, f, g, SwarMat.id⟩
    simp [DivstepState.mulRight, SwarMat.mul_id_left]
  rw [heq] at hmr
  exact hmr

/-- Instantiation for firmware `divsteps_n` with `15 + 15 = 30` steps. -/
theorem divsteps_15_15_compose_30 (m f g : Int) :
    let s1 := mDivstep2N 15 ⟨m, f, g, SwarMat.id⟩
    let s2 := mDivstep2N 15 ⟨s1.m, s1.f, s1.g, SwarMat.id⟩
    mDivstep2N 30 ⟨m, f, g, SwarMat.id⟩ = ⟨s2.m, s2.f, s2.g, s2.mat.mul s1.mat⟩ := by
  have h := mDivstep2N_compose 15 15 m f g
  exact (congrArg (fun n => mDivstep2N n ⟨m, f, g, SwarMat.id⟩)
    (show (30 : Nat) = 15 + 15 from rfl)).trans h

/-- Instantiation for firmware `divsteps_n` with `10 + 10 = 20` steps (final SafeGCD batch). -/
theorem divsteps_10_10_compose_20 (m f g : Int) :
    let s1 := mDivstep2N 10 ⟨m, f, g, SwarMat.id⟩
    let s2 := mDivstep2N 10 ⟨s1.m, s1.f, s1.g, SwarMat.id⟩
    mDivstep2N 20 ⟨m, f, g, SwarMat.id⟩ = ⟨s2.m, s2.f, s2.g, s2.mat.mul s1.mat⟩ := by
  have h := mDivstep2N_compose 10 10 m f g
  exact (congrArg (fun n => mDivstep2N n ⟨m, f, g, SwarMat.id⟩)
    (show (20 : Nat) = 10 + 10 from rfl)).trans h

/-- Exact matrix-vector invariant of `mDivstep2N` when `f` is odd:
`2^k * f' = u * f + v * g`, `2^k * g' = q * f + r * g`, and `f'` remains odd. -/
theorem mDivstep2N_matrix_invariant (k : Nat) (m f g : Int) (hf : f % 2 ≠ 0) :
    let s' := mDivstep2N k ⟨m, f, g, SwarMat.id⟩
    s'.f % 2 ≠ 0 ∧
    (2 ^ k : Int) * s'.f = s'.mat.u * f + s'.mat.v * g ∧
    (2 ^ k : Int) * s'.g = s'.mat.q * f + s'.mat.r * g := by
  suffices h : ∀ (n : Nat) (s : DivstepState),
      s.f % 2 ≠ 0 →
      (2 ^ n : Int) * s.f = s.mat.u * f + s.mat.v * g →
      (2 ^ n : Int) * s.g = s.mat.q * f + s.mat.r * g →
      let s' := mDivstep2N k s
      s'.f % 2 ≠ 0 ∧
      (2 ^ (n + k) : Int) * s'.f = s'.mat.u * f + s'.mat.v * g ∧
      (2 ^ (n + k) : Int) * s'.g = s'.mat.q * f + s'.mat.r * g by
    have h0 := h 0 ⟨m, f, g, SwarMat.id⟩ hf (by simp [SwarMat.id]) (by simp [SwarMat.id])
    simpa only [Nat.zero_add] using h0
  induction k with
  | zero =>
    intro n s hf1 hfe hge
    simpa only [Nat.add_zero, mDivstep2N] using ⟨hf1, hfe, hge⟩
  | succ k ih =>
    intro n s hf1 hfe hge
    have hpow : (2 ^ (n + (k + 1)) : Int) = (2 ^ ((n + 1) + k) : Int) := by congr 1; omega
    rw [hpow]
    simp only [mDivstep2N, mDivstep2Step]
    have hpow1 : (2 ^ (n + 1) : Int) = 2 * (2 ^ n : Int) := by rw [Int.pow_succ]; omega
    by_cases h1 : s.m < 0 ∧ s.g % 2 ≠ 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      have hdiv : 2 * ((s.g - s.f) / 2) = s.g - s.f := by omega
      exact ih (n + 1) _ h1.2 (by dsimp only; grind) (by dsimp only; grind)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      by_cases h2 : s.g % 2 ≠ 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
        have hdiv : 2 * ((s.g + s.f) / 2) = s.g + s.f := by omega
        exact ih (n + 1) _ hf1 (by dsimp only; grind) (by dsimp only; grind)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
        have hdiv : 2 * (s.g / 2) = s.g := by omega
        exact ih (n + 1) _ hf1 (by dsimp only; grind) (by dsimp only; grind)

private theorem int_pow2_pos (n : Nat) : (0 : Int) < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Int.pow_succ]; omega

/-- Locality modulo `2^k`: `k` divsteps produce the exact same `(m', mat')` when `(f, g)` are
replaced by any `(f0, g0)` congruent modulo `2^k`. -/
theorem mDivstep2N_mod_pow2 (k : Nat) (m f g f0 g0 : Int) (M : SwarMat)
    (hf : f % (2 ^ k : Int) = f0 % (2 ^ k : Int))
    (hg : g % (2 ^ k : Int) = g0 % (2 ^ k : Int)) :
    let s1 := mDivstep2N k ⟨m, f, g, M⟩
    let s2 := mDivstep2N k ⟨m, f0, g0, M⟩
    s1.m = s2.m ∧ s1.mat = s2.mat := by
  induction k generalizing m f g f0 g0 M with
  | zero => simp [mDivstep2N]
  | succ k ih =>
    have hpow : (2 ^ (k + 1) : Int) = 2 * (2 ^ k : Int) := by rw [Int.pow_succ]; omega
    have hmod2 : ∀ a b : Int, a % (2 * (2 ^ k : Int)) = b % (2 * (2 ^ k : Int)) →
        a % 2 = b % 2 ∧ a % (2 ^ k : Int) = b % (2 ^ k : Int) := by
      intro a b hab
      have hdvd : (2 * (2 ^ k : Int)) ∣ (a - b) :=
        Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hab)
      rcases hdvd with ⟨q, hq⟩
      have h1 : (a - b) % 2 = 0 := Int.dvd_iff_emod_eq_zero.mp ⟨(2 ^ k : Int) * q, by grind⟩
      have h2 : (a - b) % (2 ^ k : Int) = 0 := Int.dvd_iff_emod_eq_zero.mp ⟨2 * q, by grind⟩
      exact ⟨Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h1,
             Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h2⟩
    rw [hpow] at hf hg
    have ⟨_, hfk⟩ := hmod2 f f0 hf
    have ⟨hg2, hgk⟩ := hmod2 g g0 hg
    have hdiv_mod : ∀ x y : Int, x % (2 * (2 ^ k : Int)) = y % (2 * (2 ^ k : Int)) →
        (x / 2) % (2 ^ k : Int) = (y / 2) % (2 ^ k : Int) := by
      intro x y hxy
      have hdvd : (2 * (2 ^ k : Int)) ∣ (x - y) :=
        Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hxy)
      rcases hdvd with ⟨q, hq⟩
      have hxe : x = y + 2 * ((2 ^ k : Int) * q) := by grind
      have hdiv : x / 2 - y / 2 = (2 ^ k : Int) * q := by omega
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
        (Int.dvd_iff_emod_eq_zero.mp ⟨q, hdiv⟩)
    simp only [mDivstep2N, mDivstep2Step]
    by_cases h1 : m < 0 ∧ g % 2 ≠ 0
    · have h1' : m < 0 ∧ g0 % 2 ≠ 0 := ⟨h1.1, by omega⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h1')]
      have hsub : (g - f) % (2 * (2 ^ k : Int)) = (g0 - f0) % (2 * (2 ^ k : Int)) := by
        rw [Int.sub_emod, hg, hf, ← Int.sub_emod]
      exact ih (-m - 2) g ((g - f) / 2) g0 ((g0 - f0) / 2) _ hgk (hdiv_mod _ _ hsub)
    · have h1' : ¬(m < 0 ∧ g0 % 2 ≠ 0) := fun h => h1 ⟨h.1, by omega⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h1')]
      by_cases h2 : g % 2 ≠ 0
      · have h2' : g0 % 2 ≠ 0 := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true h2')]
        have hadd : (g + f) % (2 * (2 ^ k : Int)) = (g0 + f0) % (2 * (2 ^ k : Int)) := by
          rw [Int.add_emod, hg, hf, ← Int.add_emod]
        exact ih (m - 1) f ((g + f) / 2) f0 ((g0 + f0) / 2) _ hfk (hdiv_mod _ _ hadd)
      · have h2' : ¬(g0 % 2 ≠ 0) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h2')]
        exact ih (m - 1) f (g / 2) f0 (g0 / 2) _ hfk (hdiv_mod g g0 hg)

/-- Unconstrained 5-inequality linear polytope invariant on a single column `(u, q)` of the
`k`-step `divstep2` matrix. Closes tightly under all three transitions E/O/S! -/
def DivstepColBound (k : Nat) (u q : Int) : Prop :=
  -(2 ^ k : Int) ≤ 2 * u ∧ u ≤ (2 ^ k : Int) ∧
  -(2 ^ k : Int) ≤ 2 * q ∧ q ≤ (2 ^ k : Int) ∧
  u - q ≤ (2 ^ k : Int) ∧
  (1 ≤ k → q ≤ (2 ^ k : Int) - 1)

private theorem divstepColBound_step_E {k : Nat} {u q : Int} (h : DivstepColBound k u q) :
    DivstepColBound (k + 1) (2 * u) q := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  have hp : (2 ^ (k + 1) : Int) = 2 * (2 ^ k : Int) := by rw [Int.pow_succ]; omega
  have hpos : (1 : Int) ≤ 2 ^ k := by have := int_pow2_pos k; omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, fun _ => ?_⟩
  by_cases hk : 1 ≤ k
  · have := h6 hk; omega
  · have hk0 : k = 0 := by omega
    subst hk0; simp only [Int.pow_zero] at *; omega

private theorem divstepColBound_step_O {k : Nat} {u q : Int} (h : DivstepColBound k u q)
    (h0 : k = 0 → u + q ≤ 1) :
    DivstepColBound (k + 1) (2 * u) (q + u) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  have hp : (2 ^ (k + 1) : Int) = 2 * (2 ^ k : Int) := by rw [Int.pow_succ]; omega
  have hpos : (1 : Int) ≤ 2 ^ k := by have := int_pow2_pos k; omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, fun _ => ?_⟩
  by_cases hk : 1 ≤ k
  · have := h6 hk; omega
  · have hk0 : k = 0 := by omega
    have := h0 hk0
    subst hk0; simp only [Int.pow_zero] at *; omega

private theorem divstepColBound_step_S {k : Nat} {u q : Int} (h : DivstepColBound k u q) :
    DivstepColBound (k + 1) (2 * q) (q - u) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  have hp : (2 ^ (k + 1) : Int) = 2 * (2 ^ k : Int) := by rw [Int.pow_succ]; omega
  have hpos : (1 : Int) ≤ 2 ^ k := by have := int_pow2_pos k; omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, fun _ => ?_⟩
  by_cases hk : 1 ≤ k
  · have := h6 hk; omega
  · have hk0 : k = 0 := by omega
    subst hk0; simp only [Int.pow_zero] at *; omega

/-- Inductive column-bound invariant for `k` steps of `mDivstep2N` starting from `SwarMat.id`. -/
theorem mDivstep2N_col_bounds (k : Nat) (m f g : Int) :
    let M := (mDivstep2N k ⟨m, f, g, SwarMat.id⟩).mat
    DivstepColBound k M.u M.q ∧ DivstepColBound k M.v M.r := by
  suffices h : ∀ (n : Nat) (s : DivstepState),
      DivstepColBound n s.mat.u s.mat.q → DivstepColBound n s.mat.v s.mat.r →
      (n = 0 → s.mat.u + s.mat.q ≤ 1 ∧ s.mat.v + s.mat.r ≤ 1) →
      let M' := (mDivstep2N k s).mat
      DivstepColBound (n + k) M'.u M'.q ∧ DivstepColBound (n + k) M'.v M'.r by
    have h0 := h 0 ⟨m, f, g, SwarMat.id⟩
      ⟨by simp [SwarMat.id], by simp [SwarMat.id], by simp [SwarMat.id],
       by simp [SwarMat.id], by simp [SwarMat.id], fun h => by omega⟩
      ⟨by simp [SwarMat.id], by simp [SwarMat.id], by simp [SwarMat.id],
       by simp [SwarMat.id], by simp [SwarMat.id], fun h => by omega⟩
      (fun _ => ⟨by simp [SwarMat.id], by simp [SwarMat.id]⟩)
    simpa only [Nat.zero_add] using h0
  induction k with
  | zero =>
    intro n s hu hv _
    simpa only [Nat.add_zero, mDivstep2N] using ⟨hu, hv⟩
  | succ k ih =>
    intro n s hu hv h0
    have hadd : n + (k + 1) = (n + 1) + k := by omega
    rw [hadd]
    simp only [mDivstep2N, mDivstep2Step]
    by_cases h1 : s.m < 0 ∧ s.g % 2 ≠ 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      exact ih (n + 1) _ (divstepColBound_step_S hu) (divstepColBound_step_S hv)
        (fun hn => by omega)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      by_cases h2 : s.g % 2 ≠ 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
        exact ih (n + 1) _
          (divstepColBound_step_O hu (fun hn => (h0 hn).1))
          (divstepColBound_step_O hv (fun hn => (h0 hn).2))
          (fun hn => by omega)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
        exact ih (n + 1) _ (divstepColBound_step_E hu) (divstepColBound_step_E hv)
          (fun hn => by omega)

/-- Exact unconstrained `k`-step entry bounds for `k ≥ 1`:
`u, v ∈ [-2^(k-1), 2^k]` and `q, r ∈ [-2^(k-1), 2^k - 1]`. -/
theorem mDivstep2N_entry_bounds (k : Nat) (hk : 1 ≤ k) (m f g : Int) :
    let M := (mDivstep2N k ⟨m, f, g, SwarMat.id⟩).mat;
    -(2 ^ (k - 1) : Int) ≤ M.u ∧ M.u ≤ (2 ^ k : Int) ∧
    -(2 ^ (k - 1) : Int) ≤ M.v ∧ M.v ≤ (2 ^ k : Int) ∧
    -(2 ^ (k - 1) : Int) ≤ M.q ∧ M.q ≤ (2 ^ k : Int) - 1 ∧
    -(2 ^ (k - 1) : Int) ≤ M.r ∧ M.r ≤ (2 ^ k : Int) - 1 := by
  have ⟨hu, hv⟩ := mDivstep2N_col_bounds k m f g
  have hpow : (2 ^ k : Int) = 2 * (2 ^ (k - 1) : Int) := by
    cases k with
    | zero => omega
    | succ n => rw [Nat.add_sub_cancel, Int.pow_succ]; omega
  rcases hu with ⟨hu1, hu2, hq1, _, _, hq6⟩
  rcases hv with ⟨hv1, hv2, hr1, _, _, hr6⟩
  have := hq6 hk
  have := hr6 hk
  omega

/-- Parametric SWAR unpack-range theorem for any `1 ≤ k ≤ 15`:
`u, v ∈ [-2^14, 2^15] ⊆ [-0x6000, 0x9FFF] = [-24576, 40959]` and
`q, r ∈ [-2^14, 2^15 - 1] ⊆ [-32768, 32767]`. -/
theorem mDivstep2N_bounds_le15 (k : Nat) (hk1 : 1 ≤ k) (hk15 : k ≤ 15) (m f g : Int) :
    let M := (mDivstep2N k ⟨m, f, g, SwarMat.id⟩).mat
    (-24576 : Int) ≤ M.u ∧ M.u ≤ 40959 ∧
    (-24576 : Int) ≤ M.v ∧ M.v ≤ 40959 ∧
    (-32768 : Int) ≤ M.q ∧ M.q ≤ 32767 ∧
    (-32768 : Int) ≤ M.r ∧ M.r ≤ 32767 := by
  have h := mDivstep2N_entry_bounds k hk1 m f g
  have hp1 : (2 ^ k : Int) ≤ 32768 := by
    have hle : ((2 ^ k : Nat) : Int) ≤ ((2 ^ 15 : Nat) : Int) :=
      Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) hk15)
    rw [Int.natCast_pow] at hle
    exact hle
  have hp2 : (2 ^ (k - 1) : Int) ≤ 16384 := by
    have hle : ((2 ^ (k - 1) : Nat) : Int) ≤ ((2 ^ 14 : Nat) : Int) :=
      Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Int.natCast_pow] at hle
    exact hle
  omega

/-- Exact 15-step SWAR unpack range theorem:
`u, v ∈ [-2^14, 2^15] ⊆ [-0x6000, 0x9FFF] = [-24576, 40959]` and
`q, r ∈ [-2^14, 2^15 - 1] ⊆ [-32768, 32767]`. -/
theorem mDivstep2N_bounds_15 (m f g : Int) :
    let M := (mDivstep2N 15 ⟨m, f, g, SwarMat.id⟩).mat
    (-24576 : Int) ≤ M.u ∧ M.u ≤ 40959 ∧
    (-24576 : Int) ≤ M.v ∧ M.v ≤ 40959 ∧
    (-32768 : Int) ≤ M.q ∧ M.q ≤ 32767 ∧
    (-32768 : Int) ≤ M.r ∧ M.r ≤ 32767 :=
  mDivstep2N_bounds_le15 15 (by decide) (by decide) m f g

/-- Exact 10-step SWAR unpack range theorem (for the final `10 + 10 = 20` SafeGCD batch). -/
theorem mDivstep2N_bounds_10 (m f g : Int) :
    let M := (mDivstep2N 10 ⟨m, f, g, SwarMat.id⟩).mat
    (-24576 : Int) ≤ M.u ∧ M.u ≤ 40959 ∧
    (-24576 : Int) ≤ M.v ∧ M.v ≤ 40959 ∧
    (-32768 : Int) ≤ M.q ∧ M.q ≤ 32767 ∧
    (-32768 : Int) ≤ M.r ∧ M.r ≤ 32767 :=
  mDivstep2N_bounds_le15 10 (by decide) (by decide) m f g

/-- L1 row-norm bound for `k` divsteps: `|u| + |v| ≤ 2^k` and `|q| + |r| ≤ 2^k`. -/
theorem mDivstep2N_l1_bounds (k : Nat) (m f g : Int) :
    let M := (mDivstep2N k ⟨m, f, g, SwarMat.id⟩).mat
    M.l1Row1 ≤ 2 ^ k ∧ M.l1Row2 ≤ 2 ^ k := by
  suffices h : ∀ (n : Nat) (s : DivstepState),
      s.mat.l1Row1 ≤ 2 ^ n → s.mat.l1Row2 ≤ 2 ^ n →
      let M' := (mDivstep2N k s).mat
      M'.l1Row1 ≤ 2 ^ (n + k) ∧ M'.l1Row2 ≤ 2 ^ (n + k) by
    have h0 := h 0 ⟨m, f, g, SwarMat.id⟩
      (by simp [SwarMat.id, SwarMat.l1Row1]) (by simp [SwarMat.id, SwarMat.l1Row2])
    simpa only [Nat.zero_add] using h0
  induction k with
  | zero =>
    intro n s h1 h2
    simpa only [Nat.add_zero, mDivstep2N] using ⟨h1, h2⟩
  | succ k ih =>
    intro n s h1 h2
    have hadd : n + (k + 1) = (n + 1) + k := by omega
    rw [hadd]
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    simp only [mDivstep2N, mDivstep2Step]
    by_cases hc : s.m < 0 ∧ s.g % 2 ≠ 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
      apply ih (n + 1) _ <;> (simp only [SwarMat.l1Row1, SwarMat.l1Row2] at *; omega)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
      by_cases hg : s.g % 2 ≠ 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hg)]
        apply ih (n + 1) _ <;> (simp only [SwarMat.l1Row1, SwarMat.l1Row2] at *; omega)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hg)]
        apply ih (n + 1) _ <;> (simp only [SwarMat.l1Row1, SwarMat.l1Row2] at *; omega)

/-! ### 1.2 Exact 32-Bit `BitVec` SWAR Packing, `DIVSTEP2_SWAR` Step, and Unpack Soundness -/

/-- Linear modular SWAR packing of `(u, v)` into a 32-bit register: `(u + 2^16 * v) mod 2^32`. -/
def packUV (u v : Int) : BitVec 32 := BitVec.ofInt 32 (u + 65536 * v)

/-- Linear modular SWAR packing of `(q, r)` into a 32-bit register: `(q + 2^16 * r) mod 2^32`. -/
def packQR (q r : Int) : BitVec 32 := BitVec.ofInt 32 (q + 65536 * r)

/-- 32-bit register state during `DIVSTEP2_SWAR` loop (`a0=m, a1=f0, a2=g0, s0=uv, s1=qr`). -/
structure SwarRegState where
  m : BitVec 32
  f0 : BitVec 32
  g0 : BitVec 32
  uv : BitVec 32
  qr : BitVec 32
  deriving DecidableEq, Repr

/-- Unpacked 32-bit output of `divsteps_swar_half`. -/
structure SwarUnpackState where
  m : BitVec 32
  f0 : BitVec 32
  g0 : BitVec 32
  u : BitVec 32
  v : BitVec 32
  q : BitVec 32
  r : BitVec 32
  deriving DecidableEq, Repr

/-- Exact 32-bit `BitVec` model of the `DIVSTEP2_SWAR` macro (`x25519_3core_safegcd.inc:18-45`). -/
def divstep2SwarStep (st : SwarRegState) : SwarRegState :=
  let a3 := (st.g0 <<< 31).sshiftRight 31
  let a4 := (st.m.sshiftRight 31) &&& a3
  let m' := (st.m ^^^ a4) + BitVec.ofInt 32 (-1)
  let a5_fg := ((st.f0 &&& a3) ^^^ a4) - a4
  let f0' := st.f0 ^^^ ((st.f0 ^^^ st.g0) &&& a4)
  let g0' := (st.g0 + a5_fg).sshiftRight 1
  let a5_uv := ((st.uv &&& a3) ^^^ a4) - a4
  let uv_mid := st.uv ^^^ ((st.uv ^^^ st.qr) &&& a4)
  let qr' := st.qr + a5_uv
  let uv' := uv_mid <<< 1
  ⟨m', f0', g0', uv', qr'⟩

/-- Iterate `divstep2SwarStep` `k` times. -/
def divstep2SwarN : Nat → SwarRegState → SwarRegState
  | 0, st => st
  | k + 1, st => divstep2SwarN k (divstep2SwarStep st)

/-- Exact `0x6000`-biased SWAR unpack sequence for `(u, v)` (`x25519_3core_safegcd.inc:85-94`). -/
def unpackBiasedUV (uv : BitVec 32) : BitVec 32 × BitVec 32 :=
  let bias : BitVec 32 := 0x00006000#32
  let biasHi : BitVec 32 := 0x60000000#32
  let u := (((uv + bias) <<< 16) >>> 16) - bias
  let v := (((uv - u) + biasHi) >>> 16) - bias
  (u, v)

/-- Exact signed 16-bit SWAR unpack sequence for `(q, r)` (`x25519_3core_safegcd.inc:96-101`). -/
def unpackSignedQR (qr : BitVec 32) : BitVec 32 × BitVec 32 :=
  let q := (qr <<< 16).sshiftRight 16
  let r := (qr - q).sshiftRight 16
  (q, r)

/-- Complete `divsteps_swar_half` (`k` steps starting from `uv = 1`, `qr = 0x10000`, followed by
biased `uv` unpack and signed `qr` unpack). -/
def divstepsSwarHalf (k : Nat) (m f0 g0 : BitVec 32) : SwarUnpackState :=
  let st := divstep2SwarN k ⟨m, f0, g0, 0x00000001#32, 0x00010000#32⟩
  let uv := unpackBiasedUV st.uv
  let qr := unpackSignedQR st.qr
  ⟨st.m, st.f0, st.g0, uv.1, uv.2, qr.1, qr.2⟩

private theorem bv32_ofInt_eq_iff (x y : Int) :
    BitVec.ofInt 32 x = BitVec.ofInt 32 y ↔ x % (2 ^ 32 : Int) = y % (2 ^ 32 : Int) := by
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofInt] at hn
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt]
    omega

private theorem bv32_ofInt_add (x y : Int) :
    BitVec.ofInt 32 x + BitVec.ofInt 32 y = BitVec.ofInt 32 (x + y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

private theorem bv32_ofInt_sub (x y : Int) :
    BitVec.ofInt 32 x - BitVec.ofInt 32 y = BitVec.ofInt 32 (x - y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofInt]
  omega

private theorem bv32_ofInt_mul (x y : Int) :
    BitVec.ofInt 32 x * BitVec.ofInt 32 y = BitVec.ofInt 32 (x * y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofInt]
  have hx : 0 ≤ x % (2 ^ 32 : Int) := Int.emod_nonneg x (by decide)
  have hy : 0 ≤ y % (2 ^ 32 : Int) := Int.emod_nonneg y (by decide)
  have hxy : 0 ≤ (x * y) % (2 ^ 32 : Int) := Int.emod_nonneg (x * y) (by decide)
  have hmul : (x % (2 ^ 32 : Int) * (y % (2 ^ 32 : Int))) % (2 ^ 32 : Int) =
      (x * y) % (2 ^ 32 : Int) := (Int.mul_emod x y (2 ^ 32 : Int)).symm
  apply Int.ofNat.inj
  change (((x % (2 ^ 32 : Int)).toNat * (y % (2 ^ 32 : Int)).toNat % 2 ^ 32 : Nat) : Int) =
      (((x * y) % (2 ^ 32 : Int)).toNat : Int)
  rw [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy,
    Int.toNat_of_nonneg hxy]
  exact hmul

private theorem bv32_ofInt_shl1 (x : Int) :
    BitVec.ofInt 32 x <<< 1 = BitVec.ofInt 32 (2 * x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofInt]
  omega

private theorem bv32_ofInt_toInt_exact (x : Int) (hlo : -(2 ^ 31 : Int) ≤ x)
    (hhi : x < (2 ^ 31 : Int)) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  omega

private theorem bv32_neg_mask_a3 (g0 : BitVec 32) :
    (g0 <<< 31).sshiftRight 31 = if g0.toNat % 2 = 1 then BitVec.allOnes 32 else 0#32 := by
  apply BitVec.eq_of_toInt_eq
  have hmod : (g0 <<< 31).toNat = (g0.toNat % 2) * 2 ^ 31 := by
    simp only [BitVec.toNat_shiftLeft]; omega
  by_cases h : g0.toNat % 2 = 1
  · simp only [h, ↓reduceIte, BitVec.toInt_sshiftRight, BitVec.toInt_allOnes]
    have hge : (g0 <<< 31).toNat = 2 ^ 31 := by omega
    have hti : (g0 <<< 31).toInt = -(2 ^ 31 : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; omega
    rw [hti]; decide
  · simp only [h, ↓reduceIte, BitVec.toInt_sshiftRight, BitVec.toInt_zero]
    have hge : (g0 <<< 31).toNat = 0 := by omega
    have hti : (g0 <<< 31).toInt = 0 := by
      rw [BitVec.toInt_eq_toNat_cond]; omega
    rw [hti]; decide

private theorem bv32_sign_mask_m (m : BitVec 32) :
    m.sshiftRight 31 = if m.toInt < 0 then BitVec.allOnes 32 else 0#32 := by
  have hmsb : m.msb = decide (m.toInt < 0) := by
    rw [BitVec.msb_eq_toNat, BitVec.toInt_eq_toNat_cond]
    have hlt := m.isLt
    by_cases h : 2 * m.toNat < 2 ^ 32 <;> simp [h] <;> omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  have hnot : ¬(32 ≤ i) := by omega
  by_cases hi0 : i = 0
  · subst hi0
    have hlast : m.getLsbD 31 = m.msb := (BitVec.msb_eq_getLsbD_last (x := m)).symm
    by_cases h : m.toInt < 0
    · simp only [h, ↓reduceIte, BitVec.getLsbD_allOnes, hi, decide_true, Nat.add_zero,
        show ¬(32 ≤ 0) by decide, show (31 : Nat) < 32 by decide, hlast, hmsb]; decide
    · simp only [h, ↓reduceIte, BitVec.getLsbD_zero, Nat.add_zero, show ¬(32 ≤ 0) by decide,
        show (31 : Nat) < 32 by decide, hlast, hmsb]; decide
  · have hge : ¬(31 + i < 32) := by omega
    by_cases h : m.toInt < 0
    · simp only [h, ↓reduceIte, BitVec.getLsbD_allOnes, hi, decide_true, hnot, hge, hmsb]; decide
    · simp only [h, ↓reduceIte, BitVec.getLsbD_zero, hnot, hge, hmsb]; decide

private theorem bv32_not_eq_neg_sub_one (x : BitVec 32) :
    ~~~x = BitVec.ofInt 32 (-1) - x := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofInt 32 (-1)).toNat = 2 ^ 32 - 1 := by decide
  rw [BitVec.toNat_not, BitVec.toNat_sub, h1]
  have h := x.isLt; omega

private theorem bv32_not_sub_allOnes (x : BitVec 32) :
    ~~~x - BitVec.allOnes 32 = -x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_allOnes, BitVec.toNat_neg]
  have hx := x.isLt; omega

private theorem bv32_ofInt_neg (x : Int) :
    -(BitVec.ofInt 32 x) = BitVec.ofInt 32 (-x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_neg, BitVec.toNat_ofInt]; omega

private theorem bv32_add_neg_eq_sub (a b : BitVec 32) : a + -b = a - b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_sub]
  have ha := a.isLt; have hb := b.isLt; omega

private theorem bv32_sshiftRight1_toNat (x : BitVec 32) :
    (x.sshiftRight 1).toNat =
      if x.toNat < 2 ^ 31 then x.toNat / 2 else x.toNat / 2 + 2 ^ 31 := by
  have hx := x.isLt
  rw [BitVec.toNat_sshiftRight, BitVec.msb_eq_toNat, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow]
  by_cases h : x.toNat < 2 ^ 31
  · have hge : ¬(2 ^ 31 ≤ x.toNat) := by omega
    simp only [h, hge, decide_false, Bool.false_eq_true, ↓reduceIte]
  · have hge : 2 ^ 31 ≤ x.toNat := by omega
    simp only [h, hge, decide_true, ↓reduceIte]; omega

private theorem bv32_sub_mod_pow2 (g0 f0 : BitVec 32) (k : Nat) (hk : k ≤ 32) :
    ((g0 - f0).toNat : Int) % (2 ^ k : Int) =
      ((g0.toNat : Int) - (f0.toNat : Int)) % (2 ^ k : Int) := by
  have hdvd : (2 ^ k : Int) ∣ (2 ^ 32 : Int) := Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 hk)
  rcases hdvd with ⟨c, hc⟩
  have hf_lt := f0.isLt; have hg_lt := g0.isLt
  simp only [BitVec.toNat_sub]
  by_cases h : f0.toNat ≤ g0.toNat
  · have hm : (2 ^ 32 - f0.toNat + g0.toNat) % 2 ^ 32 = g0.toNat - f0.toNat := by omega
    rw [hm]; congr 1; omega
  · have hm : (2 ^ 32 - f0.toNat + g0.toNat) % 2 ^ 32 = 2 ^ 32 + g0.toNat - f0.toNat := by omega
    rw [hm]
    have hre : (((2 ^ 32 + g0.toNat - f0.toNat : Nat) : Int)) =
        ((g0.toNat : Int) - (f0.toNat : Int)) + (2 ^ k : Int) * c := by omega
    rw [hre, Int.add_mul_emod_self_left]

private theorem bv32_add_mod_pow2 (g0 f0 : BitVec 32) (k : Nat) (hk : k ≤ 32) :
    ((g0 + f0).toNat : Int) % (2 ^ k : Int) =
      ((g0.toNat : Int) + (f0.toNat : Int)) % (2 ^ k : Int) := by
  have hdvd : (2 ^ k : Int) ∣ (2 ^ 32 : Int) := Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 hk)
  rcases hdvd with ⟨c, hc⟩
  have hf_lt := f0.isLt; have hg_lt := g0.isLt
  simp only [BitVec.toNat_add]
  by_cases h : g0.toNat + f0.toNat < 2 ^ 32
  · rw [Nat.mod_eq_of_lt h]; congr 1
  · have hm : (g0.toNat + f0.toNat) % 2 ^ 32 = g0.toNat + f0.toNat - 2 ^ 32 := by omega
    rw [hm]
    have hre : (((g0.toNat + f0.toNat - 2 ^ 32 : Nat) : Int)) =
        ((g0.toNat : Int) + (f0.toNat : Int)) + (2 ^ k : Int) * (-c) := by
      rw [Int.mul_neg]; omega
    rw [hre, Int.add_mul_emod_self_left]

/-- One 32-bit `DIVSTEP2_SWAR` step preserves the linear SWAR packing `(packUV, packQR)`
unconditionally for all `(u, v, q, r)` and tracks `(m, f0, g0)` modulo `2^k`! -/
theorem divstep2SwarStep_preserves_pack (s : DivstepState) (k : Nat)
    (hk : 1 ≤ k) (hk32 : k ≤ 32)
    (hm_lo : -(2 ^ 31 : Int) + 2 ≤ s.m) (hm_hi : s.m < (2 ^ 31 : Int) - 2)
    (f0 g0 : BitVec 32)
    (hf0 : (f0.toNat : Int) % (2 ^ k : Int) = s.f % (2 ^ k : Int))
    (hg0 : (g0.toNat : Int) % (2 ^ k : Int) = s.g % (2 ^ k : Int)) :
    let s' := mDivstep2Step s
    let st' := divstep2SwarStep
      ⟨BitVec.ofInt 32 s.m, f0, g0, packUV s.mat.u s.mat.v, packQR s.mat.q s.mat.r⟩
    st'.m = BitVec.ofInt 32 s'.m ∧
    (st'.f0.toNat : Int) % (2 ^ (k - 1) : Int) = s'.f % (2 ^ (k - 1) : Int) ∧
    (st'.g0.toNat : Int) % (2 ^ (k - 1) : Int) = s'.g % (2 ^ (k - 1) : Int) ∧
    st'.uv = packUV s'.mat.u s'.mat.v ∧
    st'.qr = packQR s'.mat.q s'.mat.r := by
  have hpow : (2 ^ k : Int) = 2 * (2 ^ (k - 1) : Int) := by
    cases k with
    | zero => omega
    | succ n => rw [Nat.add_sub_cancel, Int.pow_succ]; omega
  have hpow_dvd : (2 ^ (k - 1) : Int) ∣ (2 ^ 31 : Int) :=
    Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 (by omega))
  have hg_par : g0.toNat % 2 = 1 ↔ s.g % 2 ≠ 0 := by
    have hdvd : (2 * (2 ^ (k - 1) : Int)) ∣ ((g0.toNat : Int) - s.g) :=
      Int.dvd_iff_emod_eq_zero.mpr
        (by rw [← hpow]; exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hg0)
    rcases hdvd with ⟨q, hq⟩
    have : (g0.toNat : Int) - s.g = 2 * ((2 ^ (k - 1) : Int) * q) := by rw [hq, Int.mul_assoc]
    omega
  have hm_int : (BitVec.ofInt 32 s.m).toInt = s.m :=
    bv32_ofInt_toInt_exact s.m (by omega) (by omega)
  have ha3 : (g0 <<< 31).sshiftRight 31 =
      if s.g % 2 ≠ 0 then BitVec.allOnes 32 else 0#32 := by
    rw [bv32_neg_mask_a3]
    by_cases h : s.g % 2 ≠ 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
        ite_eq_left_of_eq_true _ _ (eq_true (hg_par.mpr h))]
    · have h0 : ¬(g0.toNat % 2 = 1) := fun ht => h (hg_par.mp ht)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h0)]
  have hm_mask : (BitVec.ofInt 32 s.m).sshiftRight 31 =
      if s.m < 0 then BitVec.allOnes 32 else 0#32 := by
    rw [bv32_sign_mask_m, hm_int]
  have hsrai_mod : ∀ (x : BitVec 32) (z : Int),
      (x.toNat : Int) % (2 ^ k : Int) = z % (2 ^ k : Int) →
      ((x.sshiftRight 1).toNat : Int) % (2 ^ (k - 1) : Int) = (z / 2) % (2 ^ (k - 1) : Int) := by
    intro x z hxz
    have hdiv_eq : ((x.toNat / 2 : Nat) : Int) % (2 ^ (k - 1) : Int) =
        (z / 2) % (2 ^ (k - 1) : Int) := by
      have hdvd : (2 * (2 ^ (k - 1) : Int)) ∣ ((x.toNat : Int) - z) :=
        Int.dvd_iff_emod_eq_zero.mpr
          (by rw [← hpow]; exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hxz)
      rcases hdvd with ⟨q, hq⟩
      have h1 : (x.toNat : Int) - z = 2 * ((2 ^ (k - 1) : Int) * q) := by rw [hq, Int.mul_assoc]
      have h2 : ((x.toNat / 2 : Nat) : Int) - z / 2 = (2 ^ (k - 1) : Int) * q := by omega
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp ⟨q, h2⟩)
    rw [bv32_sshiftRight1_toNat]
    split
    · exact hdiv_eq
    · rcases hpow_dvd with ⟨c, hc⟩
      have hshift : (((x.toNat / 2 + 2 ^ 31 : Nat) : Int)) =
          ((x.toNat / 2 : Nat) : Int) + (2 ^ (k - 1) : Int) * c := by omega
      rw [hshift, Int.add_mul_emod_self_left]; exact hdiv_eq
  have hsub_mod : ∀ (a b : Int), a % (2 ^ k : Int) = b % (2 ^ k : Int) →
      a % (2 ^ (k - 1) : Int) = b % (2 ^ (k - 1) : Int) := by
    intro a b hab
    have hdvd : (2 * (2 ^ (k - 1) : Int)) ∣ (a - b) :=
      Int.dvd_iff_emod_eq_zero.mpr
        (by rw [← hpow]; exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hab)
    rcases hdvd with ⟨q, hq⟩
    have hmul : a - b = (2 ^ (k - 1) : Int) * (2 * q) := by
      rw [hq, Int.mul_assoc, Int.mul_left_comm]
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      (Int.dvd_iff_emod_eq_zero.mp ⟨2 * q, hmul⟩)
  unfold divstep2SwarStep mDivstep2Step packUV packQR
  dsimp only
  rw [ha3, hm_mask]
  by_cases h1 : s.m < 0 ∧ s.g % 2 ≠ 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h1.1),
      ite_eq_left_of_eq_true _ _ (eq_true h1.2)]
    simp only [BitVec.and_allOnes, BitVec.xor_allOnes]
    have hnot_m : ~~~(BitVec.ofInt 32 s.m) + BitVec.ofInt 32 (-1) = BitVec.ofInt 32 (-s.m - 2) := by
      rw [bv32_not_eq_neg_sub_one, bv32_ofInt_sub, bv32_ofInt_add]
      congr 1; omega
    have hfg_swap : f0 ^^^ (f0 ^^^ g0) = g0 := by
      rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    have huv_swap : BitVec.ofInt 32 (s.mat.u + 65536 * s.mat.v) ^^^
        (BitVec.ofInt 32 (s.mat.u + 65536 * s.mat.v) ^^^
          BitVec.ofInt 32 (s.mat.q + 65536 * s.mat.r)) =
        BitVec.ofInt 32 (s.mat.q + 65536 * s.mat.r) := by
      rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    rw [hnot_m, bv32_not_sub_allOnes, bv32_not_sub_allOnes, hfg_swap, huv_swap]
    refine ⟨rfl, hsub_mod _ _ hg0, ?_, ?_, ?_⟩
    · apply hsrai_mod
      rw [bv32_add_neg_eq_sub, bv32_sub_mod_pow2 g0 f0 k hk32, Int.sub_emod, hg0, hf0,
        ← Int.sub_emod]
    · rw [bv32_ofInt_shl1]; congr 1; omega
    · rw [bv32_ofInt_neg, bv32_ofInt_add]; congr 1; omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h2 : s.g % 2 ≠ 0
    · have hm_ge : ¬(s.m < 0) := fun hm => h1 ⟨hm, h2⟩
      simp only [eq_true h2, eq_false hm_ge, ↓reduceIte, BitVec.and_allOnes,
        BitVec.and_zero, BitVec.xor_zero, BitVec.sub_zero]
      refine ⟨?_, hsub_mod _ _ hf0, ?_, ?_, ?_⟩
      · rw [bv32_ofInt_add]; congr 1
      · apply hsrai_mod
        rw [bv32_add_mod_pow2 g0 f0 k hk32, Int.add_emod, hg0, hf0, ← Int.add_emod]
      · rw [bv32_ofInt_shl1]; congr 1; omega
      · rw [bv32_ofInt_add]; congr 1; omega
    · simp only [eq_false h2, ↓reduceIte, BitVec.and_zero, BitVec.xor_zero, BitVec.sub_zero,
        BitVec.add_zero]
      refine ⟨?_, hsub_mod _ _ hf0, ?_, ?_, trivial⟩
      · rw [bv32_ofInt_add]; congr 1
      · exact hsrai_mod g0 s.g hg0
      · rw [bv32_ofInt_shl1]; congr 1; omega

private theorem swarRegState_eq_of_fields (st : SwarRegState) (m uv qr : BitVec 32)
    (hm : st.m = m) (huv : st.uv = uv) (hqr : st.qr = qr) :
    st = ⟨m, st.f0, st.g0, uv, qr⟩ := by
  cases st; simp only at hm huv hqr; rw [hm, huv, hqr]

/-- `k`-step `divstep2SwarN` preserves `(m_bv, packUV, packQR)` exactly for `k ≤ 30` and `m` in
safe 32-bit range! -/
theorem divstep2SwarN_preserves_pack (k : Nat) (hk : k ≤ 30) (s : DivstepState)
    (hm_lo : -(2 ^ 30 : Int) + (k : Int) ≤ s.m) (hm_hi : s.m ≤ (2 ^ 30 : Int) - (k : Int))
    (f0 g0 : BitVec 32)
    (hf0 : (f0.toNat : Int) % (2 ^ k : Int) = s.f % (2 ^ k : Int))
    (hg0 : (g0.toNat : Int) % (2 ^ k : Int) = s.g % (2 ^ k : Int)) :
    let s' := mDivstep2N k s
    let st' := divstep2SwarN k
      ⟨BitVec.ofInt 32 s.m, f0, g0, packUV s.mat.u s.mat.v, packQR s.mat.q s.mat.r⟩
    st'.m = BitVec.ofInt 32 s'.m ∧
    st'.uv = packUV s'.mat.u s'.mat.v ∧
    st'.qr = packQR s'.mat.q s'.mat.r := by
  induction k generalizing s f0 g0 with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    have hk_le32 : k + 1 ≤ 32 := Nat.le_trans hk (by decide)
    have hmlo' : -(2 ^ 31 : Int) + 2 ≤ s.m := by clear hf0 hg0; omega
    have hmhi' : s.m < (2 ^ 31 : Int) - 2 := by clear hf0 hg0; omega
    have hstep := divstep2SwarStep_preserves_pack s (k + 1) (Nat.succ_pos k) hk_le32
      hmlo' hmhi' f0 g0 hf0 hg0
    dsimp only at hstep
    rcases hstep with ⟨hmb, hf1, hg1, huv1, hqr1⟩
    have hst1 := swarRegState_eq_of_fields
      (divstep2SwarStep
        ⟨BitVec.ofInt 32 s.m, f0, g0, packUV s.mat.u s.mat.v, packQR s.mat.q s.mat.r⟩)
      _ _ _ hmb huv1 hqr1
    have hm1_b : -(2 ^ 30 : Int) + (k : Int) ≤ (mDivstep2Step s).m ∧
        (mDivstep2Step s).m ≤ (2 ^ 30 : Int) - (k : Int) := by
      clear hf0 hg0 hf1 hg1 hmb huv1 hqr1 hst1
      unfold mDivstep2Step
      split
      · dsimp only; omega
      · split <;> (dsimp only; omega)
    dsimp only
    rw [mDivstep2N, divstep2SwarN, hst1]
    exact ih (Nat.le_of_succ_le hk) (mDivstep2Step s) hm1_b.1 hm1_b.2 _ _
      (by simpa only [Nat.add_sub_cancel] using hf1)
      (by simpa only [Nat.add_sub_cancel] using hg1)

private theorem bv32_ofInt_shl16 (x : Int) :
    BitVec.ofInt 32 x <<< 16 = BitVec.ofInt 32 (65536 * x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofInt, Nat.shiftLeft_eq]
  omega

private theorem bv32_mask16_ofInt (x y : Int) (hx0 : 0 ≤ x) (hx1 : x < 65536) :
    ((BitVec.ofInt 32 (x + 65536 * y) <<< 16) >>> 16) = BitVec.ofInt 32 x := by
  rw [bv32_ofInt_shl16]
  have hmul : BitVec.ofInt 32 (65536 * (x + 65536 * y)) = BitVec.ofInt 32 (65536 * x) := by
    rw [bv32_ofInt_eq_iff]; omega
  rw [hmul]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofInt, Nat.shiftRight_eq_div_pow]
  omega

private theorem bv32_sra16_mul65536 (x : Int) (hx0 : (-32768 : Int) ≤ x) (hx1 : x ≤ 32767) :
    (BitVec.ofInt 32 (65536 * x)).sshiftRight 16 = BitVec.ofInt 32 x := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow,
    bv32_ofInt_toInt_exact (65536 * x) (by omega) (by omega),
    bv32_ofInt_toInt_exact x (by omega) (by omega)]
  omega

/-- Exact bitvector unpack soundness for firmware `0x6000`-biased `uv` unpacking:
for all `u, v ∈ [-0x6000, 0x9FFF] = [-24576, 40959]`, `unpackBiasedUV (packUV u v)` recovers
`(BitVec.ofInt 32 u, BitVec.ofInt 32 v)`! -/
theorem unpackBiasedUV_sound (u v : Int)
    (hu_lo : (-24576 : Int) ≤ u) (hu_hi : u ≤ 40959)
    (hv_lo : (-24576 : Int) ≤ v) (hv_hi : v ≤ 40959) :
    unpackBiasedUV (packUV u v) = (BitVec.ofInt 32 u, BitVec.ofInt 32 v) := by
  unfold unpackBiasedUV packUV
  dsimp only
  have hbias : (0x00006000#32 : BitVec 32) = BitVec.ofInt 32 24576 := by decide
  have hbiasHi : (0x60000000#32 : BitVec 32) = BitVec.ofInt 32 (65536 * 24576) := by decide
  rw [hbias, hbiasHi]
  have hu_add : BitVec.ofInt 32 (u + 65536 * v) + BitVec.ofInt 32 24576 =
      BitVec.ofInt 32 ((u + 24576) + 65536 * v) := by
    rw [bv32_ofInt_add]; congr 1; omega
  have hu_eq :
      ((((BitVec.ofInt 32 (u + 65536 * v) + BitVec.ofInt 32 24576) <<< 16) >>> 16) -
        BitVec.ofInt 32 24576) = BitVec.ofInt 32 u := by
    rw [hu_add, bv32_mask16_ofInt (u + 24576) v (by omega) (by omega), bv32_ofInt_sub]
    congr 1; omega
  rw [hu_eq]
  refine Prod.ext rfl ?_
  have hv_sub : BitVec.ofInt 32 (u + 65536 * v) - BitVec.ofInt 32 u +
      BitVec.ofInt 32 (65536 * 24576) = BitVec.ofInt 32 (65536 * (v + 24576)) := by
    rw [bv32_ofInt_sub, bv32_ofInt_add]; congr 1; omega
  rw [hv_sub]
  have hv_shr : (BitVec.ofInt 32 (65536 * (v + 24576)) >>> 16) = BitVec.ofInt 32 (v + 24576) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofInt, Nat.shiftRight_eq_div_pow]
    have h1 : (65536 * (v + 24576)) % ((2 ^ 32 : Nat) : Int) = 65536 * (v + 24576) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have h2 : (v + 24576) % ((2 ^ 32 : Nat) : Int) = v + 24576 :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [h1, h2]
    omega
  rw [hv_shr, bv32_ofInt_sub, show v + 24576 - 24576 = v by omega]

/-- Exact bitvector unpack soundness for firmware signed 16-bit `qr` unpacking:
for all `q, r ∈ [-32768, 32767]`, `unpackSignedQR (packQR q r)` recovers
`(BitVec.ofInt 32 q, BitVec.ofInt 32 r)`! -/
theorem unpackSignedQR_sound (q r : Int)
    (hq_lo : (-32768 : Int) ≤ q) (hq_hi : q ≤ 32767)
    (hr_lo : (-32768 : Int) ≤ r) (hr_hi : r ≤ 32767) :
    unpackSignedQR (packQR q r) = (BitVec.ofInt 32 q, BitVec.ofInt 32 r) := by
  unfold unpackSignedQR packQR
  dsimp only
  have hq_shl : BitVec.ofInt 32 (q + 65536 * r) <<< 16 = BitVec.ofInt 32 (65536 * q) := by
    rw [bv32_ofInt_shl16, bv32_ofInt_eq_iff]; omega
  have hq_eq : ((BitVec.ofInt 32 (q + 65536 * r) <<< 16).sshiftRight 16) = BitVec.ofInt 32 q := by
    rw [hq_shl, bv32_sra16_mul65536 q hq_lo hq_hi]
  rw [hq_eq]
  refine Prod.ext rfl ?_
  have hsub :
      BitVec.ofInt 32 (q + 65536 * r) - BitVec.ofInt 32 q = BitVec.ofInt 32 (65536 * r) := by
    rw [bv32_ofInt_sub]; congr 1; omega
  rw [hsub, bv32_sra16_mul65536 r hr_lo hr_hi]

/-- Parametric `divsteps_swar_half` soundness for any `1 ≤ k ≤ 15`: running `k` 32-bit
`DIVSTEP2_SWAR` steps and unpacking recovers exact `(m', u, v, q, r)` as 32-bit `BitVec`s! -/
theorem divstepsSwarHalf_sound (k : Nat) (hk1 : 1 ≤ k) (hk15 : k ≤ 15) (m f g : Int)
    (hm_lo : -(2 ^ 30 : Int) + (k : Int) ≤ m) (hm_hi : m ≤ (2 ^ 30 : Int) - (k : Int))
    (f0 g0 : BitVec 32)
    (hf0 : (f0.toNat : Int) % (2 ^ k : Int) = f % (2 ^ k : Int))
    (hg0 : (g0.toNat : Int) % (2 ^ k : Int) = g % (2 ^ k : Int)) :
    let s' := mDivstep2N k ⟨m, f, g, SwarMat.id⟩
    let res := divstepsSwarHalf k (BitVec.ofInt 32 m) f0 g0
    res.m = BitVec.ofInt 32 s'.m ∧
    res.u = BitVec.ofInt 32 s'.mat.u ∧ res.v = BitVec.ofInt 32 s'.mat.v ∧
    res.q = BitVec.ofInt 32 s'.mat.q ∧ res.r = BitVec.ofInt 32 s'.mat.r := by
  have hpack := divstep2SwarN_preserves_pack k (by omega) ⟨m, f, g, SwarMat.id⟩ hm_lo hm_hi f0 g0
    hf0 hg0
  have hbnd := mDivstep2N_bounds_le15 k hk1 hk15 m f g
  unfold divstepsSwarHalf
  have hid1 : packUV SwarMat.id.u SwarMat.id.v = 0x00000001#32 := by decide
  have hid2 : packQR SwarMat.id.q SwarMat.id.r = 0x00010000#32 := by decide
  rw [hid1, hid2] at hpack
  dsimp only at hpack hbnd ⊢
  rcases hpack with ⟨hm_eq, huv_eq, hqr_eq⟩
  rcases hbnd with ⟨hu1, hu2, hv1, hv2, hq1, hq2, hr1, hr2⟩
  rw [huv_eq, hqr_eq, unpackBiasedUV_sound _ _ hu1 hu2 hv1 hv2,
    unpackSignedQR_sound _ _ hq1 hq2 hr1 hr2]
  exact ⟨hm_eq, rfl, rfl, rfl, rfl⟩

/-- End-to-end 15-step `divsteps_swar_half` soundness. -/
theorem divstepsSwarHalf_15_sound (m f g : Int)
    (hm_lo : -(2 ^ 30 : Int) + 15 ≤ m) (hm_hi : m ≤ (2 ^ 30 : Int) - 15)
    (f0 g0 : BitVec 32)
    (hf0 : (f0.toNat : Int) % (2 ^ 15 : Int) = f % (2 ^ 15 : Int))
    (hg0 : (g0.toNat : Int) % (2 ^ 15 : Int) = g % (2 ^ 15 : Int)) :
    let s' := mDivstep2N 15 ⟨m, f, g, SwarMat.id⟩
    let res := divstepsSwarHalf 15 (BitVec.ofInt 32 m) f0 g0
    res.m = BitVec.ofInt 32 s'.m ∧
    res.u = BitVec.ofInt 32 s'.mat.u ∧ res.v = BitVec.ofInt 32 s'.mat.v ∧
    res.q = BitVec.ofInt 32 s'.mat.q ∧ res.r = BitVec.ofInt 32 s'.mat.r :=
  divstepsSwarHalf_sound 15 (by decide) (by decide) m f g hm_lo hm_hi f0 g0 hf0 hg0

/-- End-to-end 10-step `divsteps_swar_half` soundness (used for the final `10 + 10 = 20` batch). -/
theorem divstepsSwarHalf_10_sound (m f g : Int)
    (hm_lo : -(2 ^ 30 : Int) + 10 ≤ m) (hm_hi : m ≤ (2 ^ 30 : Int) - 10)
    (f0 g0 : BitVec 32)
    (hf0 : (f0.toNat : Int) % (2 ^ 10 : Int) = f % (2 ^ 10 : Int))
    (hg0 : (g0.toNat : Int) % (2 ^ 10 : Int) = g % (2 ^ 10 : Int)) :
    let s' := mDivstep2N 10 ⟨m, f, g, SwarMat.id⟩
    let res := divstepsSwarHalf 10 (BitVec.ofInt 32 m) f0 g0
    res.m = BitVec.ofInt 32 s'.m ∧
    res.u = BitVec.ofInt 32 s'.mat.u ∧ res.v = BitVec.ofInt 32 s'.mat.v ∧
    res.q = BitVec.ofInt 32 s'.mat.q ∧ res.r = BitVec.ofInt 32 s'.mat.r :=
  divstepsSwarHalf_sound 10 (by decide) (by decide) m f g hm_lo hm_hi f0 g0 hf0 hg0

/-- Exact 32-bit `BitVec` matrix multiplication agreement for `divsteps_n` (`mul` + `add`). -/
theorem swarMatMul_bv32_exact (B A : SwarMat) :
    let M := B.mul A
    BitVec.ofInt 32 B.u * BitVec.ofInt 32 A.u + BitVec.ofInt 32 B.v * BitVec.ofInt 32 A.q =
      BitVec.ofInt 32 M.u ∧
    BitVec.ofInt 32 B.u * BitVec.ofInt 32 A.v + BitVec.ofInt 32 B.v * BitVec.ofInt 32 A.r =
      BitVec.ofInt 32 M.v ∧
    BitVec.ofInt 32 B.q * BitVec.ofInt 32 A.u + BitVec.ofInt 32 B.r * BitVec.ofInt 32 A.q =
      BitVec.ofInt 32 M.q ∧
    BitVec.ofInt 32 B.q * BitVec.ofInt 32 A.v + BitVec.ofInt 32 B.r * BitVec.ofInt 32 A.r =
      BitVec.ofInt 32 M.r := by
  simp only [SwarMat.mul, bv32_ofInt_mul, bv32_ofInt_add, and_self]

/-- Parametric signed-32-bit exactness for any `k ≤ 30` divsteps. -/
theorem divsteps_s32_exact (k : Nat) (hk : k ≤ 30) (m f g : Int) :
    let M := (mDivstep2N k ⟨m, f, g, SwarMat.id⟩).mat
    M.l1Row1 ≤ 2 ^ k ∧ M.l1Row2 ≤ 2 ^ k ∧
    (BitVec.ofInt 32 M.u).toInt = M.u ∧ (BitVec.ofInt 32 M.v).toInt = M.v ∧
    (BitVec.ofInt 32 M.q).toInt = M.q ∧ (BitVec.ofInt 32 M.r).toInt = M.r := by
  have ⟨h1, h2⟩ := mDivstep2N_l1_bounds k m f g
  have hpow : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hk
  dsimp only [SwarMat.l1Row1, SwarMat.l1Row2] at h1 h2 ⊢
  refine ⟨h1, h2,
    bv32_ofInt_toInt_exact _ (by omega) (by omega),
    bv32_ofInt_toInt_exact _ (by omega) (by omega),
    bv32_ofInt_toInt_exact _ (by omega) (by omega),
    bv32_ofInt_toInt_exact _ (by omega) (by omega)⟩

/-- Every entry of the 30-step composed matrix fits strictly inside signed 32-bit `[-2^30, 2^30]`,
so `.toInt` of the `BitVec 32` products in `divsteps_n` equals the exact mathematical matrix! -/
theorem divsteps_30_s32_exact (m f g : Int) :
    let M := (mDivstep2N 30 ⟨m, f, g, SwarMat.id⟩).mat
    M.l1Row1 ≤ 2 ^ 30 ∧ M.l1Row2 ≤ 2 ^ 30 ∧
    (BitVec.ofInt 32 M.u).toInt = M.u ∧ (BitVec.ofInt 32 M.v).toInt = M.v ∧
    (BitVec.ofInt 32 M.q).toInt = M.q ∧ (BitVec.ofInt 32 M.r).toInt = M.r :=
  divsteps_s32_exact 30 (by decide) m f g

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
