/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SafeGcdConvergence
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SwarDivstepMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256SafeGcdMath

/-!
# Parameterized SafeGCD / Bernstein-Yang Refinement Functor (`KrakenKit.SafeGcdKit`)

Topology-agnostic, zero-Kraken-TCB (`<= std3`), zero-`Nat.gcd` SafeGCD refinement functor
reusing `Curve25519Math.divstep2Iter`, `SafeGcdConvergence.divstep2_590_converges`,
`SwarDivstepMath.byDivstep2N`/`mDivstep2N`, and `P256SafeGcdMath.divstep2_600_converges_*`:
1. Exact composition & SWAR bridges (`divstep2Iter_compose`, `byDivstep2N_eq_divstep2Iter`,
   `mDivstep2N_eq_divstep2Iter`, `divstep2Iter_l1_bounds`, `divstep2Iter_mod_pow2`).
2. Pure odd-modulus Bézout invariant preservation (`u * r - v * q = 2^B`,
   `d * g ≡ e * f (mod M)`, `d * (z % M) ≡ 2^k * e0 * f (mod M)`) with ZERO `Nat.gcd` calls.
3. Parameterized `SafeGcdParams` & topology-agnostic `SafeGcdImpl` (works uniformly for
   1-core sequential, 3-core, and 4-core Kahn epochs) + master soundness theorem
   `safeGcdImpl_sound` discharging BOTH nonzero modular inversion and zero-input preservation.
4. Concrete `p256`, `n256`, and `p25519` parameter bundles + live SWAR / 2-fold `sgUpdateDe2Fold`
   instantiation tests.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Examples.FiatCrypto.P256Ecc (p256 n256)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0 (IsPrime p25519_prime)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. `divstep2Iter` Composition & `SwarDivstepMath` Bridges -/

/-- Convert a `SwarDivstepMath.SwarMat` into a `Concurrency.DivstepMat`. -/
noncomputable def toDivstepMat (M : SwarMat) : DivstepMat := ⟨M.u, M.v, M.q, M.r⟩

/-- Additive batch composition for `Concurrency.divstep2Iter`. -/
theorem divstep2Iter_compose (m n : Nat) (d f g : Int) :
    let (d1, f1, g1, M1) := divstep2Iter m d f g
    let (d2, f2, g2, M2) := divstep2Iter n d1 f1 g1
    divstep2Iter (m + n) d f g = (d2, f2, g2, M2.mul M1) := by
  induction n with
  | zero =>
    rcases divstep2Iter m d f g with ⟨_, _, _, ⟨_, _, _, _⟩⟩
    simp only [divstep2Iter, DivstepMat.mul, DivstepMat.id]
    grind
  | succ k ih =>
    rcases h1 : divstep2Iter m d f g with ⟨d1, f1, g1, M1⟩
    rcases h2 : divstep2Iter k d1 f1 g1 with ⟨d2, f2, g2, M2⟩
    simp only [h1, h2] at ih
    rw [show m + (k + 1) = (m + k) + 1 by omega]
    dsimp only [divstep2Iter]
    rw [ih, h2]
    rcases divstep2Spec d2 f2 g2 with ⟨_, _, _⟩
    rcases divstep2MatStep d2 f2 g2 with ⟨_, _, _, _⟩
    rcases M2 with ⟨_, _, _, _⟩
    rcases M1 with ⟨_, _, _, _⟩
    simp only [Prod.mk.injEq, true_and, DivstepMat.mul, DivstepMat.mk.injEq]
    grind

private theorem byDivstep2N_succ_right (k : Nat) (s : DivstepState) :
    byDivstep2N (k + 1) s = byDivstep2Step (byDivstep2N k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [byDivstep2N]
    exact ih (byDivstep2Step s)

private theorem byDivstep2Step_eq_spec (s : DivstepState) :
    let s' := byDivstep2Step s
    let (d', f', g') := divstep2Spec s.m s.f s.g
    s'.m = d' ∧ s'.f = f' ∧ s'.g = g' ∧
    toDivstepMat s'.mat = (divstep2MatStep s.m s.f s.g).mul (toDivstepMat s.mat) := by
  grind [byDivstep2Step, divstep2Spec, divstep2MatStep, toDivstepMat, DivstepMat.mul]

/-- Exact equivalence between `SwarDivstepMath.byDivstep2N` and `Concurrency.divstep2Iter`. -/
theorem byDivstep2N_eq_divstep2Iter (k : Nat) (d f g : Int) :
    let s := byDivstep2N k ⟨d, f, g, SwarMat.id⟩
    divstep2Iter k d f g = (s.m, s.f, s.g, toDivstepMat s.mat) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [byDivstep2N_succ_right]
    simp only [divstep2Iter]
    rw [ih]
    have hstep := byDivstep2Step_eq_spec (byDivstep2N k ⟨d, f, g, SwarMat.id⟩)
    rcases hsp : divstep2Spec (byDivstep2N k ⟨d, f, g, SwarMat.id⟩).m
        (byDivstep2N k ⟨d, f, g, SwarMat.id⟩).f
        (byDivstep2N k ⟨d, f, g, SwarMat.id⟩).g with ⟨d', f', g'⟩
    rw [hsp] at hstep
    simp only [Prod.mk.injEq]
    exact ⟨hstep.1.symm, hstep.2.1.symm, hstep.2.2.1.symm, hstep.2.2.2.symm⟩

/-- Exact equivalence between firmware `SwarDivstepMath.mDivstep2N` (`m = -δ - 1/2`) and
`Concurrency.divstep2Iter` (`d = -(2 * m + 1)`). -/
theorem mDivstep2N_eq_divstep2Iter (k : Nat) (m f g : Int) :
    let s := mDivstep2N k ⟨m, f, g, SwarMat.id⟩
    divstep2Iter k (-(2 * m + 1)) f g = (-(2 * s.m + 1), s.f, s.g, toDivstepMat s.mat) := by
  have hby := byDivstep2N_eq_divstep2Iter k (-(2 * m + 1)) f g
  have heq := mDivstep2N_equiv_byDivstep2N k ⟨m, f, g, SwarMat.id⟩
  simp only [DivstepState.toBY] at heq
  rw [heq] at hby
  exact hby

/-- Row-L1 matrix norm bounds `|u| + |v| ≤ 2^k` and `|q| + |r| ≤ 2^k` for `divstep2Iter`
(directly lifted from `SwarDivstepMath.mDivstep2N_l1_bounds`, zero re-proving). -/
theorem divstep2Iter_l1_bounds (k : Nat) (d f g : Int) (hd : d % 2 = 1) :
    let (_, _, _, M) := divstep2Iter k d f g
    M.u.natAbs + M.v.natAbs ≤ 2 ^ k ∧ M.q.natAbs + M.r.natAbs ≤ 2 ^ k := by
  let m : Int := -(d + 1) / 2
  have hm : -(2 * m + 1) = d := by omega
  have heq := mDivstep2N_eq_divstep2Iter k m f g
  rw [hm] at heq
  rw [heq]
  exact mDivstep2N_l1_bounds k m f g

/-- Low-`k`-bit locality for `divstep2Iter`: `(d', M)` depends only on `f mod 2^k` and `g mod 2^k`
(directly lifted from `SwarDivstepMath.mDivstep2N_mod_pow2`). -/
theorem divstep2Iter_mod_pow2 (k : Nat) (d f g f0 g0 : Int) (hd : d % 2 = 1)
    (hf : f % (2 ^ k : Int) = f0 % (2 ^ k : Int))
    (hg : g % (2 ^ k : Int) = g0 % (2 ^ k : Int)) :
    let (d1, _, _, M1) := divstep2Iter k d f g
    let (d2, _, _, M2) := divstep2Iter k d f0 g0
    d1 = d2 ∧ M1 = M2 := by
  let m : Int := -(d + 1) / 2
  have hm : -(2 * m + 1) = d := by omega
  have h1 := mDivstep2N_eq_divstep2Iter k m f g
  have h2 := mDivstep2N_eq_divstep2Iter k m f0 g0
  rw [hm] at h1 h2
  rw [h1, h2]
  have hmod := mDivstep2N_mod_pow2 k m f g f0 g0 SwarMat.id hf hg
  dsimp only at hmod ⊢
  rw [hmod.1, hmod.2]
  exact ⟨rfl, rfl⟩

/-! ## 2. Pure Odd-Modulus Bézout Invariant Lemmas (Zero `Nat.gcd`) -/

private theorem int_emod_mul_left (a b m : Int) : ((a % m) * b) % m = (a * b) % m := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem int_emod_mul_right (a b m : Int) : (a * (b % m)) % m = (a * b) % m := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem lincomb_emod {m a b x y x' y' : Int} (hx : x % m = x' % m) (hy : y % m = y' % m) :
    (a * x + b * y) % m = (a * x' + b * y') % m := by
  rw [Int.add_emod, Int.mul_emod a, Int.mul_emod b, hx, hy,
    ← Int.mul_emod a, ← Int.mul_emod b, ← Int.add_emod]

/-- Cancel a factor of `2` modulo any odd `M` using `inv2 = (M + 1) / 2` (zero `Nat.gcd`). -/
theorem cancel_two_emod {M : Nat} (hM_odd : M % 2 = 1) {a b : Int}
    (h : (2 * a) % (M : Int) = (2 * b) % (M : Int)) :
    a % (M : Int) = b % (M : Int) := by
  let inv2 : Int := ((M + 1) / 2 : Nat)
  have h2 : inv2 * 2 = (M : Int) + 1 := by omega
  have hm : (inv2 * (2 * a)) % (M : Int) = (inv2 * (2 * b)) % (M : Int) := by
    rw [← int_emod_mul_right, h, int_emod_mul_right]
  have hrw : ∀ x : Int, (inv2 * (2 * x)) % (M : Int) = x % (M : Int) := fun x => by
    rw [← Int.mul_assoc, h2, show ((M : Int) + 1) * x = x + x * (M : Int) by grind,
      Int.add_mul_emod_self_right]
  rwa [hrw a, hrw b] at hm

/-- Cancel a factor of `2 ^ k` modulo any odd `M` (zero `Nat.gcd`). -/
theorem cancel_pow2_emod {M : Nat} (hM_odd : M % 2 = 1) :
    ∀ (k : Nat) {a b : Int},
      ((2 ^ k : Int) * a) % (M : Int) = ((2 ^ k : Int) * b) % (M : Int) →
      a % (M : Int) = b % (M : Int)
  | 0, _, _, h => by simpa using h
  | k + 1, a, b, h => by
    rw [Int.pow_succ, Int.mul_comm ((2 ^ k : Int)) 2, Int.mul_assoc, Int.mul_assoc] at h
    exact cancel_pow2_emod hM_odd k (cancel_two_emod hM_odd h)

/-- Cross-determinant Bézout preservation using `u * r - v * q = 2^B` (zero `Nat.gcd`):
`(d * g) ≡ (e * f) (mod M)` is preserved across any batch transition with determinant `2^B`. -/
theorem bezout_det_step {M B : Nat} (hM_odd : M % 2 = 1)
    {u v q r f g f' g' d e d' e' : Int}
    (hdet : u * r - v * q = (2 ^ B : Int))
    (hf' : (2 ^ B : Int) * f' = u * f + v * g)
    (hg' : (2 ^ B : Int) * g' = q * f + r * g)
    (hd' : d' % (M : Int) = (u * d + v * e) % (M : Int))
    (he' : e' % (M : Int) = (q * d + r * e) % (M : Int))
    (hinv : (d * g) % (M : Int) = (e * f) % (M : Int)) :
    (d' * g') % (M : Int) = (e' * f') % (M : Int) := by
  refine cancel_pow2_emod hM_odd B ?_
  have hl : ((2 ^ B : Int) * (d' * g')) % (M : Int) =
      ((u * d + v * e) * (q * f + r * g)) % (M : Int) := by
    rw [show (2 ^ B : Int) * (d' * g') = d' * ((2 ^ B : Int) * g') by grind,
      hg', ← int_emod_mul_left, hd', int_emod_mul_left]
  have hr : ((2 ^ B : Int) * (e' * f')) % (M : Int) =
      ((q * d + r * e) * (u * f + v * g)) % (M : Int) := by
    rw [show (2 ^ B : Int) * (e' * f') = e' * ((2 ^ B : Int) * f') by grind,
      hf', ← int_emod_mul_left, he', int_emod_mul_left]
  rw [hl, hr]
  have hdiff : (u * d + v * e) * (q * f + r * g) - (q * d + r * e) * (u * f + v * g) =
      (u * r - v * q) * (d * g - e * f) := by grind
  have hdg0 : (d * g - e * f) % (M : Int) = 0 :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hinv
  have hsub0 : ((u * d + v * e) * (q * f + r * g) -
      (q * d + r * e) * (u * f + v * g)) % (M : Int) = 0 := by
    rw [hdiff, hdet, Int.mul_emod, hdg0, Int.mul_zero, Int.zero_emod]
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hsub0

/-- Scaled Bézout invariant step:
if `d * z ≡ 2^s * e0 * f (mod M)` and `e * z ≡ 2^s * e0 * g (mod M)`, then
`d' * z ≡ 2^(s + B) * e0 * f' (mod M)` whenever `2^B * f' = u * f + v * g` and
`d' ≡ u * d + v * e (mod M)`. -/
theorem bezout_scale_step {M : Nat} (s B : Nat) {u v f g f' d e d' z e0 : Int}
    (hf' : (2 ^ B : Int) * f' = u * f + v * g)
    (hd' : d' % (M : Int) = (u * d + v * e) % (M : Int))
    (hdz : (d * z) % (M : Int) = ((2 ^ s : Int) * e0 * f) % (M : Int))
    (hez : (e * z) % (M : Int) = ((2 ^ s : Int) * e0 * g) % (M : Int)) :
    (d' * z) % (M : Int) = ((2 ^ (s + B) : Int) * e0 * f') % (M : Int) := by
  rw [← int_emod_mul_left, hd', int_emod_mul_left, Int.add_mul,
    Int.mul_assoc, Int.mul_assoc, lincomb_emod hdz hez]
  congr 1
  rw [Int.pow_add]
  grind

/-! ## 3. Parameterized `SafeGcdParams`, `SafeGcdImpl`, & Master Theorem `safeGcdImpl_sound` -/

/-- Curve/modulus parameter bundle for fixed-batch-size SafeGCD modular inversion. -/
structure SafeGcdParams where
  /-- Odd prime modulus `M`. -/
  M : Nat
  /-- Parity witness `M % 2 = 1`. -/
  hM_odd : M % 2 = 1
  /-- Primality witness `Boot0.IsPrime M`. -/
  hM_prime : IsPrime M
  /-- Number of `divstep2` steps per batch (e.g. `30` for P-256, `10` for 59×10 X25519). -/
  batchSteps : Nat
  /-- Total number of batches (`totalSteps = batchSteps * numBatches`). -/
  numBatches : Nat
  /-- Initial scaling factor `e0` loaded into `e` (e.g. `2⁻³⁴⁴ mod p256`, `2⁻⁵⁹⁰ mod p25519`). -/
  e0 : Nat
  /-- Unconditional convergence certificate for all nonzero residues `z % M ≠ 0`. -/
  hConv : ∀ z : Nat, z % M ≠ 0 →
    ∀ dk fk gk mat,
      divstep2Iter (batchSteps * numBatches) 1 (M : Int) ((z % M : Nat) : Int) =
        (dk, fk, gk, mat) →
      (fk = 1 ∨ fk = -1) ∧ gk = 0

/-- Total number of `divstep2` iterations (`batchSteps * numBatches`). -/
noncomputable def SafeGcdParams.totalSteps (P : SafeGcdParams) : Nat :=
  P.batchSteps * P.numBatches

/-- Topology-agnostic SafeGCD hardware refinement contract (works uniformly for 1-core
sequential, 3-core, and 4-core Kahn epochs). Each concrete implementation supplies ONLY the
3 local batch transition contracts (`stepDivsteps`, `stepUpdateFg`, `stepUpdateDe`) plus
`init_spec` and `stepFinalize`. -/
structure SafeGcdImpl (P : SafeGcdParams) (State : Type) where
  /-- Observable Bernstein-Yang `d` (`= 2 * δ = -(2 * m + 1)`). -/
  delta : State → Int
  /-- Observable exact signed integer `f`. -/
  fVal : State → Int
  /-- Observable exact signed integer `g`. -/
  gVal : State → Int
  /-- Observable Bézout state `d` (evaluated modulo `P.M`). -/
  dVal : State → Int
  /-- Observable Bézout state `e` (evaluated modulo `P.M`). -/
  eVal : State → Int
  /-- Optional hardware side-invariant preserved across epochs (limb bounds, shrinking-limb
  capacity, FIFO emptiness, etc.). -/
  sideInv : Nat → State → Prop := fun _ _ => True
  /-- Initial state loader for input `z : Nat`. -/
  init : Nat → State
  /-- Initial state contract. -/
  init_spec : ∀ z : Nat,
    let s0 := init z
    delta s0 = 1 ∧
    fVal s0 = (P.M : Int) ∧
    gVal s0 = ((z % P.M : Nat) : Int) ∧
    dVal s0 % (P.M : Int) = 0 ∧
    eVal s0 % (P.M : Int) = (P.e0 : Int) % (P.M : Int) ∧
    sideInv 0 s0
  /-- Local transition 1: compute `P.batchSteps` divsteps and transition matrix `mat`. -/
  runDivsteps : Nat → State → State × DivstepMat
  /-- Local transition 2: update `(f, g)` by `mat / 2^B`. -/
  runUpdateFg : Nat → State → DivstepMat → State
  /-- Local transition 3: update `(d, e)` by `mat (mod M)`. -/
  runUpdateDe : Nat → State → DivstepMat → State
  /-- Finalization: sign-correct `d` by `f ∈ {-1, 1}` (and freeze mod `M`). -/
  runFinalize : State → Nat
  /-- Local contract 1 (`stepDivsteps`). -/
  stepDivsteps : ∀ (b : Nat) (s : State), b < P.numBatches → sideInv b s → fVal s % 2 = 1 →
    let (s1, mat) := runDivsteps b s
    let (d', _, _, matSpec) := divstep2Iter P.batchSteps (delta s) (fVal s) (gVal s)
    delta s1 = d' ∧ mat = matSpec ∧
    fVal s1 = fVal s ∧ gVal s1 = gVal s ∧
    dVal s1 % (P.M : Int) = dVal s % (P.M : Int) ∧
    eVal s1 % (P.M : Int) = eVal s % (P.M : Int)
  /-- Local contract 2 (`stepUpdateFg`). -/
  stepUpdateFg : ∀ (b : Nat) (s : State), b < P.numBatches → sideInv b s → fVal s % 2 = 1 →
    let (s1, mat) := runDivsteps b s
    let s2 := runUpdateFg b s1 mat
    delta s2 = delta s1 ∧
    (2 ^ P.batchSteps : Int) * fVal s2 = mat.u * fVal s1 + mat.v * gVal s1 ∧
    (2 ^ P.batchSteps : Int) * gVal s2 = mat.q * fVal s1 + mat.r * gVal s1 ∧
    dVal s2 % (P.M : Int) = dVal s1 % (P.M : Int) ∧
    eVal s2 % (P.M : Int) = eVal s1 % (P.M : Int)
  /-- Local contract 3 (`stepUpdateDe`). -/
  stepUpdateDe : ∀ (b : Nat) (s : State), b < P.numBatches → sideInv b s → fVal s % 2 = 1 →
    let (s1, mat) := runDivsteps b s
    let s2 := runUpdateFg b s1 mat
    let s3 := runUpdateDe b s2 mat
    delta s3 = delta s2 ∧ fVal s3 = fVal s2 ∧ gVal s3 = gVal s2 ∧
    dVal s3 % (P.M : Int) = (mat.u * dVal s2 + mat.v * eVal s2) % (P.M : Int) ∧
    eVal s3 % (P.M : Int) = (mat.q * dVal s2 + mat.r * eVal s2) % (P.M : Int) ∧
    sideInv (b + 1) s3
  /-- Local contract 4 (`stepFinalize`). -/
  stepFinalize : ∀ (s : State), sideInv P.numBatches s →
    ((fVal s = 1 ∨ fVal s = -1) →
      ((runFinalize s : Nat) : Int) % (P.M : Int) = (fVal s * dVal s) % (P.M : Int)) ∧
    (dVal s % (P.M : Int) = 0 → (runFinalize s) % P.M = 0)

/-- Execute one epoch (`divsteps → updateFg → updateDe`) at batch index `b`. -/
noncomputable def SafeGcdImpl.runBatch {P : SafeGcdParams} {State : Type}
    (impl : SafeGcdImpl P State) (b : Nat) (s : State) : State :=
  let (s1, mat) := impl.runDivsteps b s
  let s2 := impl.runUpdateFg b s1 mat
  impl.runUpdateDe b s2 mat

/-- Execute the first `b` batches (`0, 1, ..., b - 1`) in order. -/
noncomputable def SafeGcdImpl.runBatches {P : SafeGcdParams} {State : Type}
    (impl : SafeGcdImpl P State) : Nat → State → State
  | 0, s => s
  | b + 1, s => impl.runBatch b (impl.runBatches b s)

/-- Full SafeGCD execution (`init → numBatches epochs → finalize`). -/
noncomputable def SafeGcdImpl.run {P : SafeGcdParams} {State : Type}
    (impl : SafeGcdImpl P State) (z : Nat) : Nat :=
  impl.runFinalize (impl.runBatches P.numBatches (impl.init z))

private theorem int_mul_cancel_pow2 (k : Nat) {a b : Int}
    (h : (2 ^ k : Int) * a = (2 ^ k : Int) * b) : a = b := by
  have hpos : (0 : Int) < (2 ^ k : Int) := Int.pow_pos (by decide)
  exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hpos) h

/-- **Epoch Invariant Theorem:** After `b ≤ P.numBatches` epochs (`k = P.batchSteps * b` steps),
the hardware state matches `divstep2Iter k 1 M (z % M)` and preserves all three Bézout
invariants (`u*r - v*q = 2^k`, `d*g ≡ e*f (mod M)`, `d*(z%M) ≡ 2^k*e0*f (mod M)`, and
`d ≡ V*e0 (mod M)`). -/
theorem safeGcdImpl_epoch_inv {P : SafeGcdParams} {State : Type}
    (impl : SafeGcdImpl P State) (z : Nat) :
    ∀ b : Nat, b ≤ P.numBatches →
      let sb := impl.runBatches b (impl.init z)
      let k := P.batchSteps * b
      (∃ mat : DivstepMat,
        divstep2Iter k 1 (P.M : Int) ((z % P.M : Nat) : Int) =
          (impl.delta sb, impl.fVal sb, impl.gVal sb, mat) ∧
        mat.u * mat.r - mat.v * mat.q = (2 ^ k : Int) ∧
        impl.dVal sb % (P.M : Int) = (mat.v * (P.e0 : Int)) % (P.M : Int) ∧
        impl.eVal sb % (P.M : Int) = (mat.r * (P.e0 : Int)) % (P.M : Int)) ∧
      impl.fVal sb % 2 = 1 ∧
      (impl.dVal sb * impl.gVal sb) % (P.M : Int) =
        (impl.eVal sb * impl.fVal sb) % (P.M : Int) ∧
      (impl.dVal sb * ((z % P.M : Nat) : Int)) % (P.M : Int) =
        ((2 ^ k : Int) * (P.e0 : Int) * impl.fVal sb) % (P.M : Int) ∧
      (impl.eVal sb * ((z % P.M : Nat) : Int)) % (P.M : Int) =
        ((2 ^ k : Int) * (P.e0 : Int) * impl.gVal sb) % (P.M : Int) ∧
      impl.sideInv b sb := by
  intro b
  induction b with
  | zero =>
    intro _
    have hi := impl.init_spec z
    rcases hi with ⟨hdel, hf, hg, hd, he, hside⟩
    refine ⟨⟨DivstepMat.id, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, hside⟩
    · simp [SafeGcdImpl.runBatches, divstep2Iter, hdel, hf, hg]
    · simp [DivstepMat.id]
    · simp [SafeGcdImpl.runBatches, DivstepMat.id, hd]
    · simp [SafeGcdImpl.runBatches, DivstepMat.id, he]
    · simp only [SafeGcdImpl.runBatches, hf]
      have := P.hM_odd
      omega
    · dsimp only [SafeGcdImpl.runBatches]
      rw [hf, ← int_emod_mul_left, hd, Int.zero_mul, Int.zero_emod, Int.mul_emod_left]
    · dsimp only [SafeGcdImpl.runBatches]
      rw [hf, ← int_emod_mul_left, hd, Int.zero_mul, Int.zero_emod, Int.mul_emod_left]
    · simp only [SafeGcdImpl.runBatches, hg, Nat.mul_zero, Int.pow_zero, Int.one_mul]
      rw [← int_emod_mul_left, he, int_emod_mul_left]
  | succ b ih =>
    intro hle
    have hlt : b < P.numBatches := by omega
    rcases ih (by omega) with
      ⟨⟨mat0, hiter0, hdet0, hdmat0, hemat0⟩, hfodd0, hcross0, hdz0, hez0, hside0⟩
    let sb := impl.runBatches b (impl.init z)
    let st1 := impl.runDivsteps b sb
    let s1 := st1.1
    let matB := st1.2
    let s2 := impl.runUpdateFg b s1 matB
    let s3 := impl.runUpdateDe b s2 matB
    have hs1 := impl.stepDivsteps b sb hlt hside0 hfodd0
    have hs2 := impl.stepUpdateFg b sb hlt hside0 hfodd0
    have hs3 := impl.stepUpdateDe b sb hlt hside0 hfodd0
    rcases hiterB : divstep2Iter P.batchSteps (impl.delta sb) (impl.fVal sb) (impl.gVal sb) with
      ⟨dB, fB, gB, matSpec⟩
    rw [hiterB] at hs1
    dsimp only at hs1 hs2 hs3
    rcases hs1 with ⟨hd1, hmatEq, hf1, hg1, hd1m, he1m⟩
    rcases hs2 with ⟨hd2, hf2, hg2, hd2m, he2m⟩
    rcases hs3 with ⟨hd3, hf3, hg3, hd3m, he3m, hside3⟩
    have hinvB := divstep2_iter_invariant P.batchSteps (impl.delta sb) (impl.fVal sb)
      (impl.gVal sb) hfodd0
    rw [hiterB] at hinvB
    rcases hinvB with ⟨hfB_odd, hdetB, happB⟩
    simp only [DivstepMat.apply, Prod.mk.injEq] at happB
    have hmatB_eq : matB = matSpec := hmatEq
    have hmatB_det : matB.u * matB.r - matB.v * matB.q = (2 ^ P.batchSteps : Int) := by
      rw [hmatB_eq]
      exact hdetB
    have hf2' : (2 ^ P.batchSteps : Int) * impl.fVal s2 =
        matB.u * impl.fVal sb + matB.v * impl.gVal sb := by
      rw [hf1, hg1] at hf2
      exact hf2
    have hg2' : (2 ^ P.batchSteps : Int) * impl.gVal s2 =
        matB.q * impl.fVal sb + matB.r * impl.gVal sb := by
      rw [hf1, hg1] at hg2
      exact hg2
    have hf_eq : impl.fVal s3 = fB := by
      rw [hf3]
      refine int_mul_cancel_pow2 P.batchSteps ?_
      rw [hf2', hmatB_eq, happB.1]
    have hg_eq : impl.gVal s3 = gB := by
      rw [hg3]
      refine int_mul_cancel_pow2 P.batchSteps ?_
      rw [hg2', hmatB_eq, happB.2]
    have hd_eq : impl.delta s3 = dB := by rw [hd3, hd2, hd1]
    have hcomp := divstep2Iter_compose (P.batchSteps * b) P.batchSteps 1 (P.M : Int)
      ((z % P.M : Nat) : Int)
    rw [hiter0] at hcomp
    dsimp only at hcomp
    rw [hiterB] at hcomp
    dsimp only at hcomp
    have hstep_k : P.batchSteps * (b + 1) = P.batchSteps * b + P.batchSteps := by
      rw [Nat.mul_succ]
    have hd3m' : impl.dVal s3 % (P.M : Int) =
        (matB.u * impl.dVal sb + matB.v * impl.eVal sb) % (P.M : Int) :=
      hd3m.trans (lincomb_emod (hd2m.trans hd1m) (he2m.trans he1m))
    have he3m' : impl.eVal s3 % (P.M : Int) =
        (matB.q * impl.dVal sb + matB.r * impl.eVal sb) % (P.M : Int) :=
      he3m.trans (lincomb_emod (hd2m.trans hd1m) (he2m.trans he1m))
    have hrun : impl.runBatches (b + 1) (impl.init z) = s3 := rfl
    rw [hrun, hstep_k]
    refine ⟨⟨matB.mul mat0, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, hside3⟩
    · rw [hcomp, hd_eq, hf_eq, hg_eq, hmatB_eq]
    · simp only [DivstepMat.mul]
      rw [Int.pow_add]
      grind
    · rw [hd3m', lincomb_emod hdmat0 hemat0]
      simp only [DivstepMat.mul]
      congr 1
      grind
    · rw [he3m', lincomb_emod hdmat0 hemat0]
      simp only [DivstepMat.mul]
      congr 1
      grind
    · rwa [hf_eq]
    · exact bezout_det_step P.hM_odd hmatB_det (hf3.symm ▸ hf2') (hg3.symm ▸ hg2')
        hd3m' he3m' hcross0
    · exact bezout_scale_step (P.batchSteps * b) P.batchSteps (hf3.symm ▸ hf2') hd3m' hdz0 hez0
    · exact bezout_scale_step (P.batchSteps * b) P.batchSteps (hg3.symm ▸ hg2') he3m' hdz0 hez0

/-- **Master Soundness Theorem (`KrakenKit.SafeGcdKit`):**
For ANY `SafeGcdParams` and ANY topology-agnostic `SafeGcdImpl` (1-core, 3-core, or 4-core
Kahn epochs), `impl.run z` simultaneously satisfies:
1. **Nonzero modular inversion:**
   `z % M ≠ 0 → (out * (z % M)) % M = (2 ^ (batchSteps * numBatches) * e0) % M`, AND
2. **Zero-input preservation:**
   `z % M = 0 → out % M = 0`,
proved purely via Bézout invariants (`u * r - v * q = 2^B`, `d * g ≡ e * f (mod M)`,
`d * (z % M) ≡ 2^k * e0 * f (mod M)`) with ZERO `Nat.gcd` calls! -/
theorem safeGcdImpl_sound {P : SafeGcdParams} {State : Type}
    (impl : SafeGcdImpl P State) (z : Nat) :
    let out := impl.run z
    (z % P.M ≠ 0 →
      (out * (z % P.M)) % P.M = (2 ^ (P.batchSteps * P.numBatches) * P.e0) % P.M) ∧
    (z % P.M = 0 → out % P.M = 0) := by
  dsimp only [SafeGcdImpl.run]
  let sN := impl.runBatches P.numBatches (impl.init z)
  rcases safeGcdImpl_epoch_inv impl z P.numBatches (Nat.le_refl _) with
    ⟨⟨mat, hiter, _, hdmat, _⟩, _, _, hdz, _, hside⟩
  have hfin := impl.stepFinalize sN hside
  constructor
  · intro hnz
    have hconv := P.hConv z hnz (impl.delta sN) (impl.fVal sN) (impl.gVal sN) mat hiter
    have hf1 := hconv.1
    have hfin1 := hfin.1 hf1
    have hf2 : impl.fVal sN * impl.fVal sN = 1 := by rcases hf1 with h | h <;> rw [h] <;> rfl
    have hI : (((impl.runFinalize sN : Nat) : Int) * ((z % P.M : Nat) : Int)) % (P.M : Int) =
        (((2 ^ (P.batchSteps * P.numBatches) * P.e0 : Nat) : Int)) % (P.M : Int) := by
      rw [← int_emod_mul_left, hfin1, int_emod_mul_left, Int.mul_assoc,
        Int.mul_emod (impl.fVal sN), hdz, ← Int.mul_emod (impl.fVal sN)]
      congr 1
      have hcast : ((2 ^ (P.batchSteps * P.numBatches) * P.e0 : Nat) : Int) =
          (2 ^ (P.batchSteps * P.numBatches) : Int) * (P.e0 : Int) := by
        simp [Int.natCast_mul, Int.natCast_pow]
      rw [hcast]
      grind
    exact_mod_cast hI
  · intro hz0
    have hiter0 := hiter
    rw [hz0, Int.natCast_zero] at hiter0
    have hv0 := divstep2_zero_v_eq_zero (P.batchSteps * P.numBatches) 1 (P.M : Int)
    rw [hiter0] at hv0
    have hd0 : impl.dVal sN % (P.M : Int) = 0 := by
      rw [hdmat, hv0.2.2, Int.zero_mul, Int.zero_emod]
    exact hfin.2 hd0

/-- Scaling corollary: when `(2 ^ (batchSteps * numBatches) * e0) % M = target % M`,
`impl.run z` produces exact `(out * z) % M = target % M` for nonzero inputs and `0` for zero. -/
theorem safeGcdImpl_scaled_inv {P : SafeGcdParams} {State : Type}
    (impl : SafeGcdImpl P State) {target : Nat}
    (hscale : (2 ^ (P.batchSteps * P.numBatches) * P.e0) % P.M = target % P.M) (z : Nat) :
    (z % P.M ≠ 0 → (impl.run z * z) % P.M = target % P.M) ∧
    (z % P.M = 0 → impl.run z % P.M = 0) := by
  have hs := safeGcdImpl_sound impl z
  refine ⟨fun hnz => ?_, hs.2⟩
  have h1 : (impl.run z * (z % P.M)) % P.M = (impl.run z * z) % P.M := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [← h1, hs.1 hnz, hscale]

/-! ## 4. Concrete Parameter Bundles (`p256`, `n256`, `p25519`) & Live SWAR/2-Fold Tests -/

/-- NIST P-256 field prime `SafeGcdParams` (`20 × 30 = 600` steps, reusing `P256SafeGcdMath`). -/
noncomputable def p256SafeGcdParams (e0 : Nat) : SafeGcdParams where
  M := p256
  hM_odd := p256_odd
  hM_prime := p256_isPrime
  batchSteps := 30
  numBatches := 20
  e0 := e0
  hConv := divstep2_600_converges_p256

/-- NIST P-256 scalar order `n256` `SafeGcdParams` (`20 × 30 = 600` steps, reusing
`P256SafeGcdMath`). -/
noncomputable def n256SafeGcdParams (e0 : Nat) : SafeGcdParams where
  M := n256
  hM_odd := n256_odd
  hM_prime := n256_isPrime
  batchSteps := 30
  numBatches := 20
  e0 := e0
  hConv := divstep2_600_converges_n256

/-- Curve25519 field prime `p25519` `SafeGcdParams` (`59 × 10 = 590` steps, reusing
`SafeGcdConvergence.divstep2_590_converges`). -/
noncomputable def p25519SafeGcdParams (e0 : Nat) : SafeGcdParams where
  M := p25519
  hM_odd := by decide
  hM_prime := by
    change IsPrime LeanQbe.T.Examples.Crypto.Ed25519.p25519
    exact p25519_prime
  batchSteps := 10
  numBatches := 59
  e0 := e0
  hConv := divstep2_590_converges

/-- Hardware-faithful SWAR + 2-fold `sgUpdateDe2Fold` state (`m = -δ - 1/2`, exact `(f, g)`,
unreduced 256-bit unsigned `(d, e) < 2^256`). -/
structure Swar2FoldState where
  m : Int
  f : Int
  g : Int
  d : Nat
  e : Nat
  deriving DecidableEq, Repr

/-- Concrete `SafeGcdImpl` combining `SwarDivstepMath.mDivstep2N 30` (firmware `m`-form) and
`P256SafeGcdMath.sgUpdateDe2Fold K` for any 256-bit pseudo-Mersenne/Solinas modulus
`M + K = 2^256`. -/
noncomputable def mkSwar2FoldImpl (P : SafeGcdParams) (K : Nat)
    (hB : P.batchSteps = 30) (hMK : P.M + K = 2 ^ 256)
    (hK0 : 0 < K) (hK : K < 2 ^ 224) (he0 : P.e0 < 2 ^ 256) :
    SafeGcdImpl P Swar2FoldState where
  delta s := -(2 * s.m + 1)
  fVal s := s.f
  gVal s := s.g
  dVal s := (s.d : Int)
  eVal s := (s.e : Int)
  sideInv _ s := s.d < 2 ^ 256 ∧ s.e < 2 ^ 256
  init z := ⟨-1, (P.M : Int), ((z % P.M : Nat) : Int), 0, P.e0⟩
  init_spec z := by
    dsimp only
    refine ⟨by decide, rfl, rfl, by simp, rfl, by decide, he0⟩
  runDivsteps _ s :=
    let st := mDivstep2N 30 ⟨s.m, s.f, s.g, SwarMat.id⟩
    (⟨st.m, s.f, s.g, s.d, s.e⟩, toDivstepMat st.mat)
  runUpdateFg _ s mat :=
    ⟨s.m, (mat.u * s.f + mat.v * s.g) / (2 ^ 30 : Int),
      (mat.q * s.f + mat.r * s.g) / (2 ^ 30 : Int), s.d, s.e⟩
  runUpdateDe _ s mat :=
    ⟨s.m, s.f, s.g,
      (sgUpdateDe2Fold K mat.u mat.v s.d s.e).toNat,
      (sgUpdateDe2Fold K mat.q mat.r s.d s.e).toNat⟩
  runFinalize s :=
    if s.f < 0 then (P.M - s.d % P.M) % P.M else s.d % P.M
  stepDivsteps _ s _ _ _ := by
    rw [hB]
    have heq := mDivstep2N_eq_divstep2Iter 30 s.m s.f s.g
    generalize mDivstep2N 30 ⟨s.m, s.f, s.g, SwarMat.id⟩ = st at heq ⊢
    rw [heq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  stepUpdateFg _ s _ _ hf := by
    rw [hB]
    have hinv := mDivstep2N_matrix_invariant 30 s.m s.f s.g (by omega)
    generalize mDivstep2N 30 ⟨s.m, s.f, s.g, SwarMat.id⟩ = st at hinv ⊢
    rcases hinv with ⟨_, hfe, hge⟩
    dsimp only [toDivstepMat]
    refine ⟨rfl, ?_, ?_, rfl, rfl⟩
    · rw [← hfe, Int.mul_ediv_cancel_left _ (by decide : (2 ^ 30 : Int) ≠ 0)]
    · rw [← hge, Int.mul_ediv_cancel_left _ (by decide : (2 ^ 30 : Int) ≠ 0)]
  stepUpdateDe _ s _ hside _ := by
    have hl1 := mDivstep2N_l1_bounds 30 s.m s.f s.g
    generalize mDivstep2N 30 ⟨s.m, s.f, s.g, SwarMat.id⟩ = st at hl1 ⊢
    dsimp only [SwarMat.l1Row1, SwarMat.l1Row2] at hl1
    dsimp only [toDivstepMat]
    have hsp1 := sgUpdateDe2Fold_spec hMK hK0 hK hside.1 hside.2 hl1.1
    have hsp2 := sgUpdateDe2Fold_spec hMK hK0 hK hside.1 hside.2 hl1.2
    have hd_cast : ((sgUpdateDe2Fold K st.mat.u st.mat.v s.d s.e).toNat : Int) =
        sgUpdateDe2Fold K st.mat.u st.mat.v s.d s.e := Int.toNat_of_nonneg hsp1.2.2.1.1
    have he_cast : ((sgUpdateDe2Fold K st.mat.q st.mat.r s.d s.e).toNat : Int) =
        sgUpdateDe2Fold K st.mat.q st.mat.r s.d s.e := Int.toNat_of_nonneg hsp2.2.2.1.1
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · rw [hd_cast]
      exact hsp1.2.2.2
    · rw [he_cast]
      exact hsp2.2.2.2
    · have := hsp1.2.2.1.2
      omega
    · have := hsp2.2.2.1.2
      omega
  stepFinalize s _ := by
    have hM_pos : 0 < P.M := Nat.lt_of_lt_of_le (by decide : 0 < 2) P.hM_prime.1
    have hd_lt : s.d % P.M < P.M := Nat.mod_lt s.d hM_pos
    constructor
    · intro hf
      rcases hf with hf1 | hfm1
      · simp only [hf1, show ¬ ((1 : Int) < 0) by decide, ↓reduceIte, Int.one_mul]
        exact_mod_cast Nat.mod_mod s.d P.M
      · simp only [hfm1, show ((-1 : Int) < 0) by decide, ↓reduceIte]
        have hsub : ((P.M - s.d % P.M : Nat) : Int) = (P.M : Int) - ((s.d % P.M : Nat) : Int) := by
          omega
        rw [Int.natCast_emod, hsub, Int.emod_emod, Int.emod_eq_emod_iff_emod_sub_eq_zero]
        have hdiv : (P.M : Int) ∣ ((P.M : Int) - ((s.d % P.M : Nat) : Int) -
            (-1 : Int) * (s.d : Int)) := by
          refine ⟨1 + (s.d / P.M : Nat), ?_⟩
          have hdm : P.M * (s.d / P.M) + s.d % P.M = s.d := Nat.div_add_mod s.d P.M
          have hdmI : (P.M : Int) * ((s.d / P.M : Nat) : Int) + ((s.d % P.M : Nat) : Int) =
              (s.d : Int) := by exact_mod_cast hdm
          grind
        exact Int.dvd_iff_emod_eq_zero.mp hdiv
    · intro hd0
      have hd0N : s.d % P.M = 0 := by exact_mod_cast hd0
      split <;> simp [hd0N]

private theorem pow_split_mul_mod {M n a b e0 : Nat} (hn : n = a + b)
    (h : (2 ^ b * e0) % M = 1) : (2 ^ n * e0) % M = 2 ^ a % M := by
  rw [hn, Nat.pow_add, Nat.mul_assoc, Nat.mul_mod, h, Nat.mul_one, Nat.mod_mod]

set_option exponentiation.threshold 350 in
/-- **Live Instantiation Test 1 (NIST P-256 `ZZ⁻¹` Direct SafeGCD):**
Instantiates `SafeGcdImpl` on `p256SafeGcdParams constE0SgPZz` with SWAR 30-step divsteps and
2-fold `sgUpdateDe2Fold p256Delta`, discharging both nonzero inversion (`out*z ≡ 2^256 (mod p256)`)
and zero preservation in one call to `safeGcdImpl_sound`. -/
theorem live_test_p256_safegcd (z : Nat) :
    let impl := mkSwar2FoldImpl (p256SafeGcdParams constE0SgPZz) p256Delta
      rfl p256_add_delta (by decide) p256Delta_lt_pow224
      (Nat.lt_trans constE0SgPZz_spec.1 p256_lt_pow256)
    (z % p256 ≠ 0 → (impl.run z * (z % p256)) % p256 = 2 ^ 256 % p256) ∧
    (z % p256 = 0 → impl.run z % p256 = 0) := by
  intro impl
  have hs := safeGcdImpl_sound impl z
  have hscale : (2 ^ ((p256SafeGcdParams constE0SgPZz).batchSteps *
      (p256SafeGcdParams constE0SgPZz).numBatches) *
      (p256SafeGcdParams constE0SgPZz).e0) % (p256SafeGcdParams constE0SgPZz).M =
      2 ^ 256 % p256 :=
    pow_split_mul_mod (a := 256) (b := 344) rfl constE0SgPZz_spec.2
  exact ⟨fun hnz => (hs.1 hnz).trans hscale, hs.2⟩

set_option exponentiation.threshold 350 in
/-- **Live Instantiation Test 2 (NIST P-256 Order `n256` Scalar SafeGCD):**
Instantiates `SafeGcdImpl` on `n256SafeGcdParams constE0SgN` with SWAR 30-step divsteps and
2-fold `sgUpdateDe2Fold kN`, discharging both nonzero inversion (`out * z ≡ 2^256 (mod n256)`)
and zero preservation in one call to `safeGcdImpl_sound`. -/
theorem live_test_n256_safegcd (z : Nat) :
    let impl := mkSwar2FoldImpl (n256SafeGcdParams constE0SgN) kN
      rfl n256_add_kN kN_pos kN_lt_pow224
      (Nat.lt_trans constE0SgN_spec.1 n256_lt_pow256)
    (z % n256 ≠ 0 → (impl.run z * (z % n256)) % n256 = 2 ^ 256 % n256) ∧
    (z % n256 = 0 → impl.run z % n256 = 0) := by
  intro impl
  have hs := safeGcdImpl_sound impl z
  have hscale : (2 ^ ((n256SafeGcdParams constE0SgN).batchSteps *
      (n256SafeGcdParams constE0SgN).numBatches) *
      (n256SafeGcdParams constE0SgN).e0) % (n256SafeGcdParams constE0SgN).M =
      2 ^ 256 % n256 :=
    pow_split_mul_mod (a := 256) (b := 344) rfl constE0SgN_spec.2
  exact ⟨fun hnz => (hs.1 hnz).trans hscale, hs.2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
