/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-! # SWAR `0x6000`-Biased 15+15 `divstep2` Arithmetic Foundations -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-! ## Integer `divstep2` State, Composition & Polytope Bounds -/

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

/-- Single step of Bernstein-Yang `divstep2` parameterized by odd integer `d = 2 * delta`. -/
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
  cases M
  simp [SwarMat.mul, SwarMat.id]

theorem SwarMat.mul_id_left (M : SwarMat) : SwarMat.id.mul M = M := by
  cases M
  simp [SwarMat.mul, SwarMat.id]

theorem SwarMat.mul_assoc (C B A : SwarMat) : (C.mul B).mul A = C.mul (B.mul A) := by
  grind [SwarMat.mul]

/-- Map firmware state `(m, f, g, M)` to Bernstein-Yang state `(-(2*m + 1), f, g, M)`. -/
def DivstepState.toBY (s : DivstepState) : DivstepState :=
  ⟨-(2 * s.m + 1), s.f, s.g, s.mat⟩

theorem mDivstep2Step_equiv_byDivstep2Step (s : DivstepState) :
    byDivstep2Step s.toBY = (mDivstep2Step s).toBY := by
  grind [byDivstep2Step, mDivstep2Step, DivstepState.toBY]

theorem mDivstep2N_equiv_byDivstep2N (k : Nat) (s : DivstepState) :
    byDivstep2N k s.toBY = (mDivstep2N k s).toBY := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simpa [byDivstep2N, mDivstep2N, mDivstep2Step_equiv_byDivstep2Step] using ih _

/-- Right-multiply the matrix component of a `DivstepState`. -/
def DivstepState.mulRight (s : DivstepState) (A : SwarMat) : DivstepState :=
  ⟨s.m, s.f, s.g, s.mat.mul A⟩

theorem mDivstep2Step_mul_right (s : DivstepState) (A : SwarMat) :
    mDivstep2Step (s.mulRight A) = (mDivstep2Step s).mulRight A := by
  grind [mDivstep2Step, DivstepState.mulRight, SwarMat.mul]

theorem mDivstep2N_mul_right (k : Nat) (s : DivstepState) (A : SwarMat) :
    mDivstep2N k (s.mulRight A) = (mDivstep2N k s).mulRight A := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simpa [mDivstep2N, mDivstep2Step_mul_right] using ih _

theorem mDivstep2N_add (k1 k2 : Nat) (s : DivstepState) :
    mDivstep2N (k1 + k2) s = mDivstep2N k2 (mDivstep2N k1 s) := by
  induction k1 generalizing s with
  | zero => simp [mDivstep2N]
  | succ k1 ih =>
    rw [show k1 + 1 + k2 = (k1 + k2) + 1 by omega]
    exact ih (mDivstep2Step s)

theorem mDivstep2N_compose (k1 k2 : Nat) (m f g : Int) :
    let s1 := mDivstep2N k1 ⟨m, f, g, SwarMat.id⟩
    let s2 := mDivstep2N k2 ⟨s1.m, s1.f, s1.g, SwarMat.id⟩
    mDivstep2N (k1 + k2) ⟨m, f, g, SwarMat.id⟩ = ⟨s2.m, s2.f, s2.g, s2.mat.mul s1.mat⟩ := by
  dsimp only
  rw [mDivstep2N_add]
  let s1 := mDivstep2N k1 ⟨m, f, g, SwarMat.id⟩
  have heq : DivstepState.mulRight ⟨s1.m, s1.f, s1.g, SwarMat.id⟩ s1.mat = s1 := by
    cases s1
    simp [DivstepState.mulRight, SwarMat.mul_id_left]
  have hmr := mDivstep2N_mul_right k2 ⟨s1.m, s1.f, s1.g, SwarMat.id⟩ s1.mat
  rw [heq] at hmr
  exact hmr

theorem divsteps_15_15_compose_30 (m f g : Int) :
    let s1 := mDivstep2N 15 ⟨m, f, g, SwarMat.id⟩
    let s2 := mDivstep2N 15 ⟨s1.m, s1.f, s1.g, SwarMat.id⟩
    mDivstep2N 30 ⟨m, f, g, SwarMat.id⟩ = ⟨s2.m, s2.f, s2.g, s2.mat.mul s1.mat⟩ :=
  mDivstep2N_compose 15 15 m f g

theorem divsteps_10_10_compose_20 (m f g : Int) :
    let s1 := mDivstep2N 10 ⟨m, f, g, SwarMat.id⟩
    let s2 := mDivstep2N 10 ⟨s1.m, s1.f, s1.g, SwarMat.id⟩
    mDivstep2N 20 ⟨m, f, g, SwarMat.id⟩ = ⟨s2.m, s2.f, s2.g, s2.mat.mul s1.mat⟩ :=
  mDivstep2N_compose 10 10 m f g

theorem mDivstep2N_matrix_invariant (k : Nat) (m f g : Int) (hf : f % 2 ≠ 0) :
    let s' := mDivstep2N k ⟨m, f, g, SwarMat.id⟩
    s'.f % 2 ≠ 0 ∧
    (2 ^ k : Int) * s'.f = s'.mat.u * f + s'.mat.v * g ∧
    (2 ^ k : Int) * s'.g = s'.mat.q * f + s'.mat.r * g := by
  suffices h : ∀ (n : Nat) (s : DivstepState), s.f % 2 ≠ 0 →
      (2 ^ n : Int) * s.f = s.mat.u * f + s.mat.v * g →
      (2 ^ n : Int) * s.g = s.mat.q * f + s.mat.r * g →
      let s' := mDivstep2N k s
      s'.f % 2 ≠ 0 ∧
      (2 ^ (n + k) : Int) * s'.f = s'.mat.u * f + s'.mat.v * g ∧
      (2 ^ (n + k) : Int) * s'.g = s'.mat.q * f + s'.mat.r * g by
    simpa using h 0 ⟨m, f, g, SwarMat.id⟩ hf (by simp [SwarMat.id]) (by simp [SwarMat.id])
  induction k with
  | zero =>
    intro n s hf1 hfe hge
    simpa [mDivstep2N] using ⟨hf1, hfe, hge⟩
  | succ k ih =>
    intro n s hf1 hfe hge
    rw [show n + (k + 1) = (n + 1) + k by omega]
    have hp : (2 ^ (n + 1) : Int) = 2 * (2 ^ n : Int) := by grind [Int.pow_succ]
    simp only [mDivstep2N, mDivstep2Step]
    by_cases h1 : s.m < 0 ∧ s.g % 2 ≠ 0
    · rw [ite_eq_left h1]
      have : 2 * ((s.g - s.f) / 2) = s.g - s.f := by omega
      refine ih (n + 1) _ h1.2 ?_ ?_
      all_goals
        clear ih
        dsimp only
        grind
    · rw [ite_eq_right h1]
      by_cases h2 : s.g % 2 ≠ 0
      · rw [ite_eq_left h2]
        have : 2 * ((s.g + s.f) / 2) = s.g + s.f := by omega
        refine ih (n + 1) _ hf1 ?_ ?_
        all_goals
          clear ih
          dsimp only
          grind
      · rw [ite_eq_right h2]
        have : 2 * (s.g / 2) = s.g := by omega
        refine ih (n + 1) _ hf1 ?_ ?_
        all_goals
          clear ih
          dsimp only
          grind

private theorem int_pow2_pos : ∀ n : Nat, (0 : Int) < 2 ^ n
  | 0 => by omega
  | n + 1 => by
    have := int_pow2_pos n
    rw [Int.pow_succ]
    omega

private theorem emod_mul2_eq {k : Nat} {a b : Int}
    (h : a % (2 ^ (k + 1) : Int) = b % (2 ^ (k + 1) : Int)) :
    a % 2 = b % 2 ∧
    a % (2 ^ k : Int) = b % (2 ^ k : Int) ∧
    (a / 2) % (2 ^ k : Int) = (b / 2) % (2 ^ k : Int) := by
  have hdvd : (2 * (2 ^ k : Int)) ∣ (a - b) := by
    rw [show 2 * (2 ^ k : Int) = 2 ^ (k + 1) by grind [Int.pow_succ]]
    exact Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)
  rcases hdvd with ⟨q, hq⟩
  rw [Int.mul_assoc] at hq
  refine ⟨by omega, ?_, ?_⟩
  · exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      (Int.dvd_iff_emod_eq_zero.mp ⟨2 * q, by grind⟩)
  · exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      (Int.dvd_iff_emod_eq_zero.mp ⟨q, by omega⟩)

theorem mDivstep2N_mod_pow2 (k : Nat) (m f g f0 g0 : Int) (M : SwarMat)
    (hf : f % (2 ^ k : Int) = f0 % (2 ^ k : Int))
    (hg : g % (2 ^ k : Int) = g0 % (2 ^ k : Int)) :
    let s1 := mDivstep2N k ⟨m, f, g, M⟩
    let s2 := mDivstep2N k ⟨m, f0, g0, M⟩
    s1.m = s2.m ∧ s1.mat = s2.mat := by
  induction k generalizing m f g f0 g0 M with
  | zero => simp [mDivstep2N]
  | succ k ih =>
    have ⟨_, hfk, _⟩ := emod_mul2_eq hf
    have ⟨hg2, hgk, hgd⟩ := emod_mul2_eq hg
    simp only [mDivstep2N, mDivstep2Step]
    by_cases h1 : m < 0 ∧ g % 2 ≠ 0
    · have h1' : m < 0 ∧ g0 % 2 ≠ 0 := ⟨h1.1, by omega⟩
      rw [ite_eq_left h1, ite_eq_left h1']
      have hsub : (g - f) % (2 ^ (k + 1) : Int) = (g0 - f0) % (2 ^ (k + 1) : Int) := by
        rw [Int.sub_emod, hg, hf, ← Int.sub_emod]
      exact ih (-m - 2) g ((g - f) / 2) g0 ((g0 - f0) / 2) _ hgk (emod_mul2_eq hsub).2.2
    · have h1' : ¬(m < 0 ∧ g0 % 2 ≠ 0) := by omega
      rw [ite_eq_right h1, ite_eq_right h1']
      by_cases h2 : g % 2 ≠ 0
      · have h2' : g0 % 2 ≠ 0 := by omega
        rw [ite_eq_left h2, ite_eq_left h2']
        have hadd : (g + f) % (2 ^ (k + 1) : Int) = (g0 + f0) % (2 ^ (k + 1) : Int) := by
          rw [Int.add_emod, hg, hf, ← Int.add_emod]
        exact ih (m - 1) f ((g + f) / 2) f0 ((g0 + f0) / 2) _ hfk (emod_mul2_eq hadd).2.2
      · have h2' : ¬(g0 % 2 ≠ 0) := by omega
        rw [ite_eq_right h2, ite_eq_right h2']
        exact ih (m - 1) f (g / 2) f0 (g0 / 2) _ hfk hgd

/-- Unconstrained 5-inequality linear polytope invariant on a column `(u, q)`. -/
def DivstepColBound (k : Nat) (u q : Int) : Prop :=
  -(2 ^ k : Int) ≤ 2 * u ∧ u ≤ (2 ^ k : Int) ∧
  -(2 ^ k : Int) ≤ 2 * q ∧ q ≤ (2 ^ k : Int) ∧
  u - q ≤ (2 ^ k : Int) ∧
  (1 ≤ k → q ≤ (2 ^ k : Int) - 1)

theorem mDivstep2N_col_bounds (k : Nat) (m f g : Int) :
    let M := (mDivstep2N k ⟨m, f, g, SwarMat.id⟩).mat
    DivstepColBound k M.u M.q ∧ DivstepColBound k M.v M.r := by
  suffices h : ∀ (n : Nat) (s : DivstepState),
      DivstepColBound n s.mat.u s.mat.q → DivstepColBound n s.mat.v s.mat.r →
      (n = 0 → s.mat.u + s.mat.q ≤ 1 ∧ s.mat.v + s.mat.r ≤ 1) →
      let M' := (mDivstep2N k s).mat
      DivstepColBound (n + k) M'.u M'.q ∧ DivstepColBound (n + k) M'.v M'.r by
    simpa using h 0 ⟨m, f, g, SwarMat.id⟩
      (by grind [DivstepColBound, SwarMat.id]) (by grind [DivstepColBound, SwarMat.id])
      (by grind [SwarMat.id])
  induction k with
  | zero =>
    intro n s hu hv _
    simpa [mDivstep2N] using ⟨hu, hv⟩
  | succ k ih =>
    intro n s hu hv h0
    rw [show n + (k + 1) = (n + 1) + k by omega]
    have := int_pow2_pos n
    apply ih (n + 1) (mDivstep2Step s) _ _ (by omega)
    all_goals
      clear ih
      cases n <;> grind [mDivstep2Step, DivstepColBound, Int.pow_succ]

theorem mDivstep2N_entry_bounds (k : Nat) (hk : 1 ≤ k) (m f g : Int) :
    let M := (mDivstep2N k ⟨m, f, g, SwarMat.id⟩).mat
    (-(2 ^ (k - 1) : Int)) ≤ M.u ∧ M.u ≤ (2 ^ k : Int) ∧
    -(2 ^ (k - 1) : Int) ≤ M.v ∧ M.v ≤ (2 ^ k : Int) ∧
    -(2 ^ (k - 1) : Int) ≤ M.q ∧ M.q ≤ (2 ^ k : Int) - 1 ∧
    -(2 ^ (k - 1) : Int) ≤ M.r ∧ M.r ≤ (2 ^ k : Int) - 1 := by
  cases k with
  | zero => omega
  | succ n =>
    have := mDivstep2N_col_bounds (n + 1) m f g
    grind [DivstepColBound, Int.pow_succ]

theorem mDivstep2N_bounds_le15 (k : Nat) (hk1 : 1 ≤ k) (hk15 : k ≤ 15) (m f g : Int) :
    let M := (mDivstep2N k ⟨m, f, g, SwarMat.id⟩).mat
    (-24576 : Int) ≤ M.u ∧ M.u ≤ 40959 ∧
    (-24576 : Int) ≤ M.v ∧ M.v ≤ 40959 ∧
    (-32768 : Int) ≤ M.q ∧ M.q ≤ 32767 ∧
    (-32768 : Int) ≤ M.r ∧ M.r ≤ 32767 := by
  have := mDivstep2N_entry_bounds k hk1 m f g
  have h1 : (2 ^ k : Int) ≤ (2 ^ 15 : Int) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) hk15
  have h2 : (2 ^ (k - 1) : Int) ≤ (2 ^ 14 : Int) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : k - 1 ≤ 14)
  omega

theorem mDivstep2N_bounds_15 (m f g : Int) :
    let M := (mDivstep2N 15 ⟨m, f, g, SwarMat.id⟩).mat
    (-24576 : Int) ≤ M.u ∧ M.u ≤ 40959 ∧
    (-24576 : Int) ≤ M.v ∧ M.v ≤ 40959 ∧
    (-32768 : Int) ≤ M.q ∧ M.q ≤ 32767 ∧
    (-32768 : Int) ≤ M.r ∧ M.r ≤ 32767 :=
  mDivstep2N_bounds_le15 15 (by omega) (by omega) m f g

theorem mDivstep2N_bounds_10 (m f g : Int) :
    let M := (mDivstep2N 10 ⟨m, f, g, SwarMat.id⟩).mat
    (-24576 : Int) ≤ M.u ∧ M.u ≤ 40959 ∧
    (-24576 : Int) ≤ M.v ∧ M.v ≤ 40959 ∧
    (-32768 : Int) ≤ M.q ∧ M.q ≤ 32767 ∧
    (-32768 : Int) ≤ M.r ∧ M.r ≤ 32767 :=
  mDivstep2N_bounds_le15 10 (by omega) (by omega) m f g

theorem mDivstep2N_l1_bounds (k : Nat) (m f g : Int) :
    let M := (mDivstep2N k ⟨m, f, g, SwarMat.id⟩).mat
    M.l1Row1 ≤ 2 ^ k ∧ M.l1Row2 ≤ 2 ^ k := by
  suffices h : ∀ (n : Nat) (s : DivstepState), s.mat.l1Row1 ≤ 2 ^ n → s.mat.l1Row2 ≤ 2 ^ n →
      let M' := (mDivstep2N k s).mat
      M'.l1Row1 ≤ 2 ^ (n + k) ∧ M'.l1Row2 ≤ 2 ^ (n + k) by
    simpa using h 0 ⟨m, f, g, SwarMat.id⟩ (by simp [SwarMat.id, SwarMat.l1Row1])
      (by simp [SwarMat.id, SwarMat.l1Row2])
  induction k with
  | zero =>
    intro n s h1 h2
    simpa [mDivstep2N] using ⟨h1, h2⟩
  | succ k ih =>
    intro n s h1 h2
    rw [show n + (k + 1) = (n + 1) + k by omega]
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by
      rw [Nat.pow_succ]
      omega
    simp only [mDivstep2N, mDivstep2Step]
    split
    · refine ih (n + 1) _ ?_ ?_
      all_goals
        simp only [SwarMat.l1Row1, SwarMat.l1Row2] at *
        omega
    · split
      · refine ih (n + 1) _ ?_ ?_
        all_goals
          simp only [SwarMat.l1Row1, SwarMat.l1Row2] at *
          omega
      · refine ih (n + 1) _ ?_ ?_
        all_goals
          simp only [SwarMat.l1Row1, SwarMat.l1Row2] at *
          omega

/-! ## Exact 32-Bit `BitVec` SWAR Packing, `DIVSTEP2_SWAR` Step & Unpack Soundness -/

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

/-- Exact 32-bit `BitVec` model of the `DIVSTEP2_SWAR` macro. -/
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

/-- Exact `0x6000`-biased SWAR unpack sequence for `(u, v)`. -/
def unpackBiasedUV (uv : BitVec 32) : BitVec 32 × BitVec 32 :=
  let bias : BitVec 32 := 0x00006000#32
  let biasHi : BitVec 32 := 0x60000000#32
  let u := (((uv + bias) <<< 16) >>> 16) - bias
  let v := (((uv - u) + biasHi) >>> 16) - bias
  (u, v)

/-- Exact signed 16-bit SWAR unpack sequence for `(q, r)`. -/
def unpackSignedQR (qr : BitVec 32) : BitVec 32 × BitVec 32 :=
  let q := (qr <<< 16).sshiftRight 16
  let r := (qr - q).sshiftRight 16
  (q, r)

/-- Complete `divsteps_swar_half` (`k` steps from `uv = 1, qr = 0x10000`, then unpack). -/
def divstepsSwarHalf (k : Nat) (m f0 g0 : BitVec 32) : SwarUnpackState :=
  let st := divstep2SwarN k ⟨m, f0, g0, 0x00000001#32, 0x00010000#32⟩
  let uv := unpackBiasedUV st.uv
  let qr := unpackSignedQR st.qr
  ⟨st.m, st.f0, st.g0, uv.1, uv.2, qr.1, qr.2⟩

private theorem bv32_ofInt_eq_iff (x y : Int) :
    BitVec.ofInt 32 x = BitVec.ofInt 32 y ↔ x % (2 ^ 32 : Int) = y % (2 ^ 32 : Int) := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofInt] at this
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

private theorem bv32_ofInt_neg (x : Int) : -(BitVec.ofInt 32 x) = BitVec.ofInt 32 (-x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_neg, BitVec.toNat_ofInt]
  omega

private theorem bv32_ofInt_mul (x y : Int) :
    BitVec.ofInt 32 x * BitVec.ofInt 32 y = BitVec.ofInt 32 (x * y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofInt]
  apply Int.ofNat.inj
  change (((x % (2 ^ 32 : Int)).toNat * (y % (2 ^ 32 : Int)).toNat % 2 ^ 32 : Nat) : Int) =
      (((x * y) % (2 ^ 32 : Int)).toNat : Int)
  rw [Int.natCast_emod, Int.natCast_mul,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  exact (Int.mul_emod x y (2 ^ 32 : Int)).symm

private theorem bv32_ofInt_shl1 (x : Int) :
    BitVec.ofInt 32 x <<< 1 = BitVec.ofInt 32 (2 * x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofInt]
  omega

private theorem bv32_ofInt_shl16 (x : Int) :
    BitVec.ofInt 32 x <<< 16 = BitVec.ofInt 32 (65536 * x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofInt, Nat.shiftLeft_eq]
  omega

private theorem bv32_ofInt_toInt_exact (x : Int) (hlo : -(2 ^ 31 : Int) ≤ x)
    (hhi : x < (2 ^ 31 : Int)) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  omega

private theorem bv32_neg_mask_a3 (g0 : BitVec 32) :
    (g0 <<< 31).sshiftRight 31 = if g0.toNat % 2 = 1 then BitVec.allOnes 32 else 0#32 := by
  apply BitVec.eq_of_toInt_eq
  have hmod : (g0 <<< 31).toNat = (g0.toNat % 2) * 2 ^ 31 := by
    simp only [BitVec.toNat_shiftLeft]
    omega
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toInt_eq_toNat_cond, hmod]
  by_cases h : g0.toNat % 2 = 1
  · simp only [h, ↓reduceIte, BitVec.toInt_allOnes]
    split <;> omega
  · simp only [h, ↓reduceIte, BitVec.toInt_zero]
    split <;> omega

private theorem bv32_sign_mask_m (m : BitVec 32) :
    m.sshiftRight 31 = if m.toInt < 0 then BitVec.allOnes 32 else 0#32 := by
  apply BitVec.eq_of_toInt_eq
  have := m.toInt_lt
  have := m.le_toInt
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  split
  · rw [BitVec.toInt_allOnes]
    omega
  · rw [BitVec.toInt_zero]
    omega

private theorem bv32_mod_pow2_of_eq (x : BitVec 32) (z : Int) (k : Nat) (hk : k ≤ 32)
    (h : (x.toNat : Int) % (2 ^ 32 : Int) = z % (2 ^ 32 : Int)) :
    (x.toNat : Int) % (2 ^ k : Int) = z % (2 ^ k : Int) := by
  have hdvd : (2 ^ k : Int) ∣ (2 ^ 32 : Int) := Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 hk)
  rw [← Int.emod_emod_of_dvd (x.toNat : Int) hdvd, h, Int.emod_emod_of_dvd z hdvd]

private theorem bv32_not_sub_allOnes (x : BitVec 32) : ~~~x - BitVec.allOnes 32 = -x := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_allOnes, BitVec.toNat_neg]
  omega

private theorem bv32_not_add_neg1 (m : Int) :
    ~~~(BitVec.ofInt 32 m) + BitVec.ofInt 32 (-1) = BitVec.ofInt 32 (-m - 2) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofInt 32 (-1)).toNat = 2 ^ 32 - 1 := by decide
  rw [BitVec.toNat_add, h1, BitVec.toNat_not, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  omega

private theorem bv32_sshiftRight1_toNat (x : BitVec 32) :
    (x.sshiftRight 1).toNat =
      if x.toNat < 2 ^ 31 then x.toNat / 2 else x.toNat / 2 + 2 ^ 31 := by
  have := x.isLt
  rw [BitVec.toNat_sshiftRight, BitVec.msb_eq_toNat, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow]
  by_cases h : x.toNat < 2 ^ 31 <;>
    simp [h, show (2 ^ 31 ≤ x.toNat) ↔ ¬(x.toNat < 2 ^ 31) by omega] <;> omega

private theorem bv32_add_neg_mod (g0 f0 : BitVec 32) (k : Nat) (hk : k ≤ 32) :
    ((g0 + -f0).toNat : Int) % (2 ^ k : Int) =
      ((g0.toNat : Int) - (f0.toNat : Int)) % (2 ^ k : Int) := by
  apply bv32_mod_pow2_of_eq _ _ _ hk
  have := f0.isLt
  have := g0.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_neg]
  omega

private theorem bv32_add_mod (g0 f0 : BitVec 32) (k : Nat) (hk : k ≤ 32) :
    ((g0 + f0).toNat : Int) % (2 ^ k : Int) =
      ((g0.toNat : Int) + (f0.toNat : Int)) % (2 ^ k : Int) := by
  apply bv32_mod_pow2_of_eq _ _ _ hk
  simp only [BitVec.toNat_add]
  omega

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
  cases k with
  | zero => omega
  | succ n =>
    simp only [Nat.add_sub_cancel] at *
    have ⟨hg_par, hgk, hgd⟩ := emod_mul2_eq hg0
    have ⟨_, hfk, _⟩ := emod_mul2_eq hf0
    have ha3 : (g0 <<< 31).sshiftRight 31 = if s.g % 2 ≠ 0 then BitVec.allOnes 32 else 0#32 := by
      rw [bv32_neg_mask_a3]
      by_cases h : s.g % 2 ≠ 0 <;> simp [h, show g0.toNat % 2 = 1 ↔ s.g % 2 ≠ 0 by omega]
    have hm_mask : (BitVec.ofInt 32 s.m).sshiftRight 31 =
        if s.m < 0 then BitVec.allOnes 32 else 0#32 := by
      rw [bv32_sign_mask_m, bv32_ofInt_toInt_exact s.m (by omega) (by omega)]
    have hsrai (x : BitVec 32) (z : Int)
        (hxz : (x.toNat : Int) % (2 ^ (n + 1) : Int) = z % (2 ^ (n + 1) : Int)) :
        ((x.sshiftRight 1).toNat : Int) % (2 ^ n : Int) = (z / 2) % (2 ^ n : Int) := by
      have hdiv := (emod_mul2_eq hxz).2.2
      rw [bv32_sshiftRight1_toNat]
      split
      · exact hdiv
      · rcases Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 (by omega : n ≤ 31)) with ⟨c, hc⟩
        rw [Int.natCast_add, hc, Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl,
          Int.add_mul_emod_self_left]
        exact hdiv
    unfold divstep2SwarStep mDivstep2Step packUV packQR
    dsimp only
    rw [ha3, hm_mask]
    by_cases h1 : s.m < 0 ∧ s.g % 2 ≠ 0
    · simp only [ite_eq_left h1, ite_eq_left h1.1, ite_eq_left h1.2,
        BitVec.and_allOnes, BitVec.xor_allOnes]
      have hswap : ∀ a b : BitVec 32, a ^^^ (a ^^^ b) = b := fun a b => by
        rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
      rw [bv32_not_add_neg1, bv32_not_sub_allOnes, bv32_not_sub_allOnes, hswap, hswap]
      refine ⟨rfl, hgk, ?_, ?_, ?_⟩
      · apply hsrai
        rw [bv32_add_neg_mod g0 f0 (n + 1) hk32, Int.sub_emod, hg0, hf0, ← Int.sub_emod]
      · rw [bv32_ofInt_shl1]
        congr 1
        omega
      · rw [bv32_ofInt_neg, bv32_ofInt_add]
        congr 1
        omega
    · simp only [ite_eq_right h1]
      by_cases h2 : s.g % 2 ≠ 0
      · have hm_ge : ¬(s.m < 0) := fun hm => h1 ⟨hm, h2⟩
        simp only [ite_eq_left h2, ite_eq_right hm_ge,
          BitVec.and_allOnes, BitVec.and_zero, BitVec.xor_zero, BitVec.sub_zero]
        refine ⟨?_, hfk, ?_, ?_, ?_⟩
        · rw [bv32_ofInt_add]
          congr 1
        · apply hsrai
          rw [bv32_add_mod g0 f0 (n + 1) hk32, Int.add_emod, hg0, hf0, ← Int.add_emod]
        · rw [bv32_ofInt_shl1]
          congr 1
          omega
        · rw [bv32_ofInt_add]
          congr 1
          omega
      · simp only [ite_eq_right h2, BitVec.and_zero, BitVec.xor_zero, BitVec.sub_zero,
          BitVec.add_zero]
        refine ⟨?_, hfk, hsrai g0 s.g hg0, ?_, trivial⟩
        · rw [bv32_ofInt_add]
          congr 1
        · rw [bv32_ofInt_shl1]
          congr 1
          omega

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
    have hmlo' : -(2 ^ 31 : Int) + 2 ≤ s.m := by
      clear hf0 hg0
      omega
    have hmhi' : s.m < (2 ^ 31 : Int) - 2 := by
      clear hf0 hg0
      omega
    let st0 : SwarRegState :=
      ⟨BitVec.ofInt 32 s.m, f0, g0, packUV s.mat.u s.mat.v, packQR s.mat.q s.mat.r⟩
    have hstep := divstep2SwarStep_preserves_pack s (k + 1)
      (Nat.succ_pos k) (by omega) hmlo' hmhi' f0 g0 hf0 hg0
    rcases hst : divstep2SwarStep st0 with ⟨m1, f1, g1, uv1, qr1⟩
    rw [hst] at hstep
    rcases hstep with ⟨hm1', hf1, hg1, huv1, hqr1⟩
    dsimp only at hm1' hf1 hg1 huv1 hqr1 ⊢
    have hm1 : -(2 ^ 30 : Int) + (k : Int) ≤ (mDivstep2Step s).m ∧
        (mDivstep2Step s).m ≤ (2 ^ 30 : Int) - (k : Int) := by
      clear hf0 hg0 hf1 hg1 hm1' huv1 hqr1 hst
      grind [mDivstep2Step]
    rw [mDivstep2N, divstep2SwarN, hst, hm1', huv1, hqr1]
    exact ih (by omega) (mDivstep2Step s) hm1.1 hm1.2 f1 g1
      (by simpa using hf1) (by simpa using hg1)

theorem unpackBiasedUV_sound (u v : Int)
    (hu_lo : (-24576 : Int) ≤ u) (hu_hi : u ≤ 40959)
    (hv_lo : (-24576 : Int) ≤ v) (hv_hi : v ≤ 40959) :
    unpackBiasedUV (packUV u v) = (BitVec.ofInt 32 u, BitVec.ofInt 32 v) := by
  unfold unpackBiasedUV packUV
  dsimp only
  have hbias : (0x00006000#32 : BitVec 32) = BitVec.ofInt 32 24576 := rfl
  have hbiasHi : (0x60000000#32 : BitVec 32) = BitVec.ofInt 32 (65536 * 24576) := rfl
  rw [hbias, hbiasHi, bv32_ofInt_add, bv32_ofInt_shl16]
  have hu : (BitVec.ofInt 32 (65536 * (u + 65536 * v + 24576)) >>> 16) -
      BitVec.ofInt 32 24576 = BitVec.ofInt 32 u := by
    have hmul : BitVec.ofInt 32 (65536 * (u + 65536 * v + 24576)) =
        BitVec.ofInt 32 (65536 * (u + 24576)) := by
      rw [bv32_ofInt_eq_iff]
      omega
    rw [hmul]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_ofInt,
      Nat.shiftRight_eq_div_pow]
    omega
  rw [hu]
  refine Prod.ext rfl ?_
  rw [bv32_ofInt_sub, bv32_ofInt_add]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_ofInt,
    Nat.shiftRight_eq_div_pow]
  omega

theorem unpackSignedQR_sound (q r : Int)
    (hq_lo : (-32768 : Int) ≤ q) (hq_hi : q ≤ 32767)
    (hr_lo : (-32768 : Int) ≤ r) (hr_hi : r ≤ 32767) :
    unpackSignedQR (packQR q r) = (BitVec.ofInt 32 q, BitVec.ofInt 32 r) := by
  have hsra (x : Int) (h0 : (-32768 : Int) ≤ x) (h1 : x ≤ 32767) :
      (BitVec.ofInt 32 (65536 * x)).sshiftRight 16 = BitVec.ofInt 32 x := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow,
      bv32_ofInt_toInt_exact (65536 * x) (by omega) (by omega),
      bv32_ofInt_toInt_exact x (by omega) (by omega)]
    omega
  unfold unpackSignedQR packQR
  dsimp only
  have hmul : BitVec.ofInt 32 (65536 * (q + 65536 * r)) = BitVec.ofInt 32 (65536 * q) := by
    rw [bv32_ofInt_eq_iff]
    omega
  have hq : (BitVec.ofInt 32 (q + 65536 * r) <<< 16).sshiftRight 16 = BitVec.ofInt 32 q := by
    rw [bv32_ofInt_shl16, hmul, hsra q hq_lo hq_hi]
  rw [hq]
  refine Prod.ext rfl ?_
  rw [bv32_ofInt_sub, show q + 65536 * r - q = 65536 * r by omega, hsra r hr_lo hr_hi]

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
  have ⟨hm_eq, huv_eq, hqr_eq⟩ := divstep2SwarN_preserves_pack k (by omega) ⟨m, f, g, SwarMat.id⟩
    hm_lo hm_hi f0 g0 hf0 hg0
  have ⟨hu1, hu2, hv1, hv2, hq1, hq2, hr1, hr2⟩ := mDivstep2N_bounds_le15 k hk1 hk15 m f g
  unfold divstepsSwarHalf
  have hid1 : packUV SwarMat.id.u SwarMat.id.v = 0x00000001#32 := rfl
  have hid2 : packQR SwarMat.id.q SwarMat.id.r = 0x00010000#32 := rfl
  rw [hid1, hid2] at hm_eq huv_eq hqr_eq
  dsimp only
  rw [huv_eq, hqr_eq, unpackBiasedUV_sound _ _ hu1 hu2 hv1 hv2,
    unpackSignedQR_sound _ _ hq1 hq2 hr1 hr2]
  exact ⟨hm_eq, rfl, rfl, rfl, rfl⟩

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
  divstepsSwarHalf_sound 15 (by omega) (by omega) m f g hm_lo hm_hi f0 g0 hf0 hg0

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
  divstepsSwarHalf_sound 10 (by omega) (by omega) m f g hm_lo hm_hi f0 g0 hf0 hg0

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

theorem divsteps_s32_exact (k : Nat) (hk : k ≤ 30) (m f g : Int) :
    let M := (mDivstep2N k ⟨m, f, g, SwarMat.id⟩).mat
    M.l1Row1 ≤ 2 ^ k ∧ M.l1Row2 ≤ 2 ^ k ∧
    (BitVec.ofInt 32 M.u).toInt = M.u ∧ (BitVec.ofInt 32 M.v).toInt = M.v ∧
    (BitVec.ofInt 32 M.q).toInt = M.q ∧ (BitVec.ofInt 32 M.r).toInt = M.r := by
  have ⟨h1, h2⟩ := mDivstep2N_l1_bounds k m f g
  have hpow : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk
  dsimp only [SwarMat.l1Row1, SwarMat.l1Row2] at h1 h2 ⊢
  refine ⟨h1, h2,
    bv32_ofInt_toInt_exact _ (by omega) (by omega),
    bv32_ofInt_toInt_exact _ (by omega) (by omega),
    bv32_ofInt_toInt_exact _ (by omega) (by omega),
    bv32_ofInt_toInt_exact _ (by omega) (by omega)⟩

theorem divsteps_30_s32_exact (m f g : Int) :
    let M := (mDivstep2N 30 ⟨m, f, g, SwarMat.id⟩).mat
    M.l1Row1 ≤ 2 ^ 30 ∧ M.l1Row2 ≤ 2 ^ 30 ∧
    (BitVec.ofInt 32 M.u).toInt = M.u ∧ (BitVec.ofInt 32 M.v).toInt = M.v ∧
    (BitVec.ofInt 32 M.q).toInt = M.q ∧ (BitVec.ofInt 32 M.r).toInt = M.r :=
  divsteps_s32_exact 30 (by omega) m f g

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
