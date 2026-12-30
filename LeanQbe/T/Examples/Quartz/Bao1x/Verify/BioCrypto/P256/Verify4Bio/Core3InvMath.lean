/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core3InvSubrsA

/-!
# Core 3 SafeGCD Batch Invariants & Early-Exit Convergence (`P256.Verify4Bio.Core3InvMath`)

Pure mathematical bridges connecting Core 3's `divstepMatRun 30` (30-step variable-time matrix)
and `inv_var_unified` batch loop (early exit when `g = 0`, adaptive `fg_last` shrinking, unreduced
signed `d, e` -> modular 8-word promotion, final sign-fix & `shift_left_30_mod` scaling) to
`P256SafeGcdMath.divstep2_600_converges_{p256,n256}` and `WnafInvMath.invVar_mod{N,P}_spec`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

@[expose] public section

/-! ## 1. `divstep2Iter` Additivity, `g = 0` Stability, & `divstepMatRun` Bridge -/

theorem divstep2Iter_add (a b : Nat) (d f g : Int) :
    let (da, fa, ga, _) := divstep2Iter a d f g
    let (dab, fab, gab, _) := divstep2Iter (a + b) d f g
    let (db, fb, gb, _) := divstep2Iter b da fa ga
    dab = db ∧ fab = fb ∧ gab = gb := by
  induction b with
  | zero => simp [divstep2Iter]
  | succ b ih =>
    rw [Nat.add_succ]
    simp only [divstep2Iter]
    rcases ha : divstep2Iter a d f g with ⟨da, fa, ga, _⟩
    rcases hab : divstep2Iter (a + b) d f g with ⟨dab, fab, gab, _⟩
    rcases hb : divstep2Iter b da fa ga with ⟨db, fb, gb, _⟩
    dsimp only at ih
    rw [ha, hab, hb] at ih
    rcases ih with ⟨rfl, rfl, rfl⟩
    rcases divstep2Spec dab fab gab with ⟨d', f', g'⟩
    exact ⟨rfl, rfl, rfl⟩

theorem divstep2Iter_g_zero (k : Nat) (d f : Int) :
    let (dk, fk, gk, _) := divstep2Iter k d f 0
    dk = d + 2 * (k : Int) ∧ fk = f ∧ gk = 0 := by
  induction k with
  | zero => simp [divstep2Iter]
  | succ k ih =>
    simp only [divstep2Iter]
    rcases hk : divstep2Iter k d f 0 with ⟨dk, fk, gk, _⟩
    dsimp only at ih
    rw [hk] at ih
    rcases ih with ⟨rfl, rfl, rfl⟩
    unfold divstep2Spec
    simp only [show ¬ (0 < d + 2 * (k : Int) ∧ (0 : Int) % 2 = 1) by omega, ↓reduceIte]
    exact ⟨by omega, trivial, by simp⟩

private theorem divstepMatOne_det (st : DivstepMatState) :
    let st' := divstepMatOne st
    (st'.u * st'.r - st'.v * st'.q = 2 * (st.u * st.r - st.v * st.q) ∨
     st'.u * st'.r - st'.v * st'.q = -(2 * (st.u * st.r - st.v * st.q))) := by
  dsimp only [divstepMatOne]
  by_cases hg : st.g % 2 = 1
  · by_cases he : st.eta < 0
    · simp only [hg, he, ↓reduceIte]; left; grobner
    · simp only [hg, he, ↓reduceIte]; left; grobner
  · simp only [hg, ↓reduceIte]; left; grobner

theorem divstepMatRun_spec (k : Nat) :
    ∀ (st : DivstepMatState) (f0 g0 : Int) (j : Nat),
      st.f % 2 = 1 →
      st.u * f0 + st.v * g0 = 2 ^ j * st.f →
      st.q * f0 + st.r * g0 = 2 ^ j * st.g →
      st.u.natAbs + st.v.natAbs ≤ 2 ^ j →
      st.q.natAbs + st.r.natAbs ≤ 2 ^ j →
      (st.u * st.r - st.v * st.q = 2 ^ j ∨ st.u * st.r - st.v * st.q = -(2 ^ j)) →
      let st' := divstepMatRun k st
      let (dk, fk, gk, _) := divstep2Iter k (-(2 * st.eta + 1)) st.f st.g
      dk = -(2 * st'.eta + 1) ∧ fk = st'.f ∧ gk = st'.g ∧
      st'.f % 2 = 1 ∧
      st'.u * f0 + st'.v * g0 = 2 ^ (j + k) * st'.f ∧
      st'.q * f0 + st'.r * g0 = 2 ^ (j + k) * st'.g ∧
      st'.u.natAbs + st'.v.natAbs ≤ 2 ^ (j + k) ∧
      st'.q.natAbs + st'.r.natAbs ≤ 2 ^ (j + k) ∧
      (st'.u * st'.r - st'.v * st'.q = 2 ^ (j + k) ∨
       st'.u * st'.r - st'.v * st'.q = -(2 ^ (j + k))) ∧
      st'.eta.natAbs ≤ st.eta.natAbs + 2 * k := by
  induction k with
  | zero =>
    intro st f0 g0 j hfOdd hlinF hlinG huv hqr hdet
    dsimp only [divstepMatRun, divstep2Iter]
    rw [Nat.add_zero, Nat.mul_zero, Nat.add_zero]
    exact ⟨rfl, rfl, rfl, hfOdd, hlinF, hlinG, huv, hqr, hdet, Nat.le_refl _⟩
  | succ k ih =>
    intro st f0 g0 j hfOdd hlinF hlinG huv hqr hdet
    have h1 := divstepMatOne_inv st f0 g0 j hfOdd hlinF hlinG huv hqr
    have hd1 := divstepMatOne_det st
    have hpow : (2 : Int) ^ (j + 1) = 2 * 2 ^ j := by rw [Int.pow_succ, Int.mul_comm]
    have hdet1 : (divstepMatOne st).u * (divstepMatOne st).r -
        (divstepMatOne st).v * (divstepMatOne st).q = 2 ^ (j + 1) ∨
        (divstepMatOne st).u * (divstepMatOne st).r -
        (divstepMatOne st).v * (divstepMatOne st).q = -(2 ^ (j + 1)) := by
      rcases hdet with hd | hd <;> rcases hd1 with hs | hs
      · left; rw [hs, hd, hpow]
      · right; rw [hs, hd, hpow]
      · right; rw [hs, hd, hpow]; omega
      · left; rw [hs, hd, hpow]; omega
    have hrec := ih (divstepMatOne st) f0 g0 (j + 1) h1.2.1 h1.2.2.1 h1.2.2.2.1
      h1.2.2.2.2.1 h1.2.2.2.2.2.1 hdet1
    have hbij := divstepVtOne_eq_divstep2Spec st.eta st.f st.g
    have hst1Eq : (divstepMatOne st).eta = (divstepVtOne st.eta st.f st.g).1 ∧
        (divstepMatOne st).f = (divstepVtOne st.eta st.f st.g).2.1 ∧
        (divstepMatOne st).g = (divstepVtOne st.eta st.f st.g).2.2 := by
      have h := h1.1
      exact ⟨congrArg Prod.fst h, congrArg (fun p => p.2.1) h, congrArg (fun p => p.2.2) h⟩
    have hadd := divstep2Iter_add 1 k (-(2 * st.eta + 1)) st.f st.g
    rw [show 1 + k = k + 1 by omega] at hadd
    rcases hsp : divstep2Spec (-(2 * st.eta + 1)) st.f st.g with ⟨d1, f1, g1⟩
    dsimp only at hbij
    rw [hsp] at hbij
    have h1eq : d1 = -(2 * (divstepMatOne st).eta + 1) ∧ f1 = (divstepMatOne st).f ∧
        g1 = (divstepMatOne st).g := by
      rcases hvt : divstepVtOne st.eta st.f st.g with ⟨e1, fv1, gv1⟩
      rw [hvt] at hbij hst1Eq
      dsimp only at hbij hst1Eq
      rw [hst1Eq.1, hst1Eq.2.1, hst1Eq.2.2]
      exact ⟨hbij.1, hbij.2.1.symm, hbij.2.2.symm⟩
    rcases h1eq with ⟨rfl, rfl, rfl⟩
    rcases h1it : divstep2Iter 1 (-(2 * st.eta + 1)) st.f st.g with ⟨d1', f1', g1', m1⟩
    have h1eq' : d1' = -(2 * (divstepMatOne st).eta + 1) ∧ f1' = (divstepMatOne st).f ∧
        g1' = (divstepMatOne st).g := by
      simp [divstep2Iter, hsp] at h1it
      exact ⟨h1it.1.symm, h1it.2.1.symm, h1it.2.2.1.symm⟩
    rcases h1eq' with ⟨rfl, rfl, rfl⟩
    rcases hi1 : divstep2Iter (k + 1) (-(2 * st.eta + 1)) st.f st.g with ⟨dk1, fk1, gk1, _⟩
    rcases hi2 : divstep2Iter k (-(2 * (divstepMatOne st).eta + 1)) (divstepMatOne st).f
        (divstepMatOne st).g with ⟨dk2, fk2, gk2, _⟩
    dsimp only at hadd hrec
    rw [h1it, hi1, hi2] at hadd
    rw [hi2] at hrec
    rcases hadd with ⟨rfl, rfl, rfl⟩
    have hjk : j + 1 + k = j + (k + 1) := by omega
    dsimp only [divstepMatRun]
    exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1,
      hjk ▸ hrec.2.2.2.2.1, hjk ▸ hrec.2.2.2.2.2.1,
      hjk ▸ hrec.2.2.2.2.2.2.1, hjk ▸ hrec.2.2.2.2.2.2.2.1,
      hjk ▸ hrec.2.2.2.2.2.2.2.2.1,
      (by have := h1.2.2.2.2.2.2; have := hrec.2.2.2.2.2.2.2.2.2; omega)⟩

theorem divstepMatRun_batch (n : Nat) (eta f g : Int) (hfOdd : f % 2 = 1) :
    let st' := divstepMatRun n { eta := eta, f := f, g := g, u := 1, v := 0, q := 0, r := 1 }
    let (dn, fn, gn, _) := divstep2Iter n (-(2 * eta + 1)) f g
    dn = -(2 * st'.eta + 1) ∧ fn = st'.f ∧ gn = st'.g ∧
    st'.f % 2 = 1 ∧
    st'.u * f + st'.v * g = 2 ^ n * st'.f ∧
    st'.q * f + st'.r * g = 2 ^ n * st'.g ∧
    st'.u.natAbs + st'.v.natAbs ≤ 2 ^ n ∧
    st'.q.natAbs + st'.r.natAbs ≤ 2 ^ n ∧
    (st'.u * st'.r - st'.v * st'.q = 2 ^ n ∨ st'.u * st'.r - st'.v * st'.q = -(2 ^ n)) ∧
    st'.eta.natAbs ≤ eta.natAbs + 2 * n ∧
    st'.f.natAbs ≤ max f.natAbs g.natAbs ∧
    st'.g.natAbs ≤ max f.natAbs g.natAbs := by
  have h := divstepMatRun_spec n { eta := eta, f := f, g := g, u := 1, v := 0, q := 0, r := 1 }
    f g 0 hfOdd (by simp) (by simp) (by simp) (by simp) (Or.inl (by simp))
  simp only [Nat.zero_add] at h
  dsimp only at h ⊢
  rcases hiter : divstep2Iter n (-(2 * eta + 1)) f g with ⟨dn, fn, gn, _⟩
  rw [hiter] at h
  rcases h with ⟨hd, hf, hg, hfO, hlinF, hlinG, huv, hqr, hdet, heta⟩
  have hmax : ∀ (a b z : Int), a * f + b * g = 2 ^ n * z → a.natAbs + b.natAbs ≤ 2 ^ n →
      z.natAbs ≤ max f.natAbs g.natAbs := by
    intro a b z hlin hab
    have h1 : (2 ^ n * z).natAbs = 2 ^ n * z.natAbs := by
      rw [Int.natAbs_mul]; simp [Int.natAbs_pow]
    have h2 : (a * f + b * g).natAbs ≤ a.natAbs * f.natAbs + b.natAbs * g.natAbs := by
      have ha : (a * f).natAbs = a.natAbs * f.natAbs := Int.natAbs_mul a f
      have hb : (b * g).natAbs = b.natAbs * g.natAbs := Int.natAbs_mul b g
      have htri := Int.natAbs_add_le (a * f) (b * g)
      omega
    have h3 : a.natAbs * f.natAbs + b.natAbs * g.natAbs ≤
        (a.natAbs + b.natAbs) * max f.natAbs g.natAbs := by
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))
        (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))
    have h4 : (a.natAbs + b.natAbs) * max f.natAbs g.natAbs ≤
        2 ^ n * max f.natAbs g.natAbs := Nat.mul_le_mul_right _ hab
    rw [hlin, h1] at h2
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans h2 (Nat.le_trans h3 h4)) (Nat.pow_pos (by decide))
  exact ⟨hd, hf, hg, hfO, hlinF, hlinG, huv, hqr, hdet, heta,
    hmax _ _ _ hlinF huv, hmax _ _ _ hlinG hqr⟩

/-! ## 2. Batch-1 Non-Zero `g` & 20-Batch Early-Exit Convergence -/

theorem divstep2Iter_batch_g_ne_zero {n M g0 : Nat} (hn : 1 ≤ n) (hM_prime : IsPrime M)
    (hM_big : 2 ^ n < M) (hg0_pos : 0 < g0) (hg0_lt : g0 < M) :
    (divstep2Iter n 1 (M : Int) (g0 : Int)).2.2.1 ≠ 0 := by
  have hM_gt2 : 2 < M := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hn) hM_big
  have hM_odd : (M : Int) % 2 = 1 := by
    have h2 : ¬ (2 ∣ M) := by
      intro hdvd
      rcases hM_prime.2 2 hdvd with h1 | h2 <;> omega
    have hm : M % 2 = 1 := by
      rcases (by omega : M % 2 = 0 ∨ M % 2 = 1) with h0 | h1
      · exact absurd (Nat.dvd_of_mod_eq_zero h0) h2
      · exact h1
    exact_mod_cast hm
  have h30 := divstepMatRun_batch n (-1) (M : Int) (g0 : Int) hM_odd
  dsimp only at h30
  rcases hi : divstep2Iter n 1 (M : Int) (g0 : Int) with ⟨d1, f1, g1, mat1⟩
  rw [show -(2 * (-1 : Int) + 1) = 1 from rfl, hi] at h30
  dsimp only
  intro hg1z
  rw [hg1z] at h30
  rcases h30 with ⟨_, _, hgEq, _, _, hlinG, _, hqr, hdet, _, _, _⟩
  rw [← hgEq, Int.mul_zero] at hlinG
  let st := divstepMatRun n { eta := -1, f := M, g := g0, u := 1, v := 0, q := 0, r := 1 }
  change st.q * M + st.r * g0 = 0 at hlinG
  change st.q.natAbs + st.r.natAbs ≤ 2 ^ n at hqr
  change st.u * st.r - st.v * st.q = 2 ^ n ∨ st.u * st.r - st.v * st.q = -(2 ^ n) at hdet
  have hrNe : st.r ≠ 0 := by
    intro hr0
    rw [hr0, Int.zero_mul, Int.add_zero] at hlinG
    have hq0 : st.q = 0 := by
      rcases Int.mul_eq_zero.mp hlinG with h | h
      · exact h
      · omega
    rw [hr0, hq0] at hdet
    have hpos : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)
    omega
  have hdvd : (M : Nat) ∣ st.r.natAbs * g0 := by
    have h1 : (M : Int) ∣ st.r * (g0 : Int) := ⟨-st.q, by grobner⟩
    rcases h1 with ⟨k, hk⟩
    refine ⟨k.natAbs, ?_⟩
    have h2 := congrArg Int.natAbs hk
    rw [Int.natAbs_mul, Int.natAbs_mul] at h2
    simpa using h2
  have hcop : Nat.Coprime M g0 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    rcases hM_prime.2 (Nat.gcd M g0) (Nat.gcd_dvd_left M g0) with h1 | h2
    · exact h1
    · have := Nat.le_of_dvd hg0_pos (h2 ▸ Nat.gcd_dvd_right M g0)
      omega
  have hMdvdR : M ∣ st.r.natAbs := hcop.dvd_of_dvd_mul_right hdvd
  have hle : M ≤ st.r.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hrNe) hMdvdR
  omega

theorem divstep2Iter_batch1_g_ne_zero {M g0 : Nat} (hM_prime : IsPrime M)
    (hM_big : 2 ^ 30 < M) (hg0_pos : 0 < g0) (hg0_lt : g0 < M) :
    (divstep2Iter 30 1 (M : Int) (g0 : Int)).2.2.1 ≠ 0 :=
  divstep2Iter_batch_g_ne_zero (by decide) hM_prime hM_big hg0_pos hg0_lt

theorem divstep2Iter_early_exit_f_unit {M g0 B : Nat} (hB : B ≤ 20)
    (hconv : ∀ dk fk gk mat,
      divstep2Iter safeGcdSteps600 1 (M : Int) (g0 : Int) = (dk, fk, gk, mat) →
      (fk = 1 ∨ fk = -1) ∧ gk = 0)
    {dB fB gB matB} (hiter : divstep2Iter (30 * B) 1 (M : Int) (g0 : Int) = (dB, fB, gB, matB))
    (hg0 : gB = 0) :
    fB = 1 ∨ fB = -1 := by
  have hadd := divstep2Iter_add (30 * B) (30 * (20 - B)) 1 (M : Int) (g0 : Int)
  dsimp only at hadd
  rw [show 30 * B + 30 * (20 - B) = safeGcdSteps600 by unfold safeGcdSteps600; omega, hiter,
    hg0] at hadd
  rcases h600 : divstep2Iter safeGcdSteps600 1 (M : Int) (g0 : Int) with ⟨d6, f6, g6, m6⟩
  have hstab := divstep2Iter_g_zero (30 * (20 - B)) dB fB
  dsimp only at hstab
  rcases hrest : divstep2Iter (30 * (20 - B)) dB fB 0 with ⟨dr, fr, gr, mr⟩
  rw [h600, hrest] at hadd
  rw [hrest] at hstab
  dsimp only at hadd hstab
  have hc := hconv d6 f6 g6 m6 h600
  rw [hadd.2.1, hstab.2.1] at hc
  exact hc.1

/-! ## 3. Adaptive `fg_last` Shrink & Unreduced `de_words` Redundancy Lemmas -/

theorem words32Int_take_of_signExt (ws : L32) {k : Nat} (hk1 : 1 ≤ k) (hL : ws.length = k + 1)
    (htop : ws[k]'(by omega) = (ws[k - 1]'(by omega)).sshiftRight 31) :
    words32Int (ws.take k) = words32Int ws := by
  induction ws generalizing k with
  | nil => simp at hL
  | cons a tl ih =>
    cases k with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        rcases tl with _ | ⟨b, _ | _⟩ <;> try (simp at hL)
        simp only [List.take_succ_cons, List.take_zero, words32Int]
        have hb : b = a.sshiftRight 31 := htop
        have hsr := bv32_sshiftRight_31 a
        have ha := bv32_toInt_eq a
        rw [hb, hsr]
        split at ha <;> split <;> omega
      | succ m' =>
        have htlL : tl.length = (m' + 1) + 1 := by simpa using hL
        have htlTop : tl[m' + 1]'(by omega) = (tl[m']'(by omega)).sshiftRight 31 := htop
        have hih := ih (by omega) htlL htlTop
        have hne1 : tl.take (m' + 1) ≠ [] := by
          intro h; have := congrArg List.length h; simp [htlL] at this
        have hne2 : tl ≠ [] := by intro h; simp [h] at htlL
        rw [List.take_succ_cons, words32Int_cons_ne_nil a hne1, words32Int_cons_ne_nil a hne2, hih]

theorem words32Int_shrink_bound (ws : L32) {k : Nat} (hk1 : 1 ≤ k) (hL : ws.length = k + 1)
    (htop1 : ws[k]'(by omega) = (ws[k - 1]'(by omega)).sshiftRight 31)
    (htop2 : ws[k]'(by omega) = ((ws[k - 1]'(by omega)).sshiftRight 15).sshiftRight 15) :
    words32Int (ws.take k) = words32Int ws ∧
    (words32Int (ws.take k)).natAbs ≤ 2 ^ (32 * (k - 1) + 30) := by
  refine ⟨words32Int_take_of_signExt ws hk1 hL htop1, ?_⟩
  let pen := ws[k - 1]'(by omega)
  have hpenB : -(2 ^ 30 : Int) ≤ pen.toInt ∧ pen.toInt < 2 ^ 30 := by
    have hsr31 := bv32_sshiftRight_31 pen
    have heq : ((pen.sshiftRight 15).sshiftRight 15).toInt = (pen.sshiftRight 31).toInt := by
      rw [← htop2, htop1]
    have hsr30 : ((pen.sshiftRight 15).sshiftRight 15).toInt = pen.toInt / 2 ^ 30 := by
      have h1 : ∀ x : W32, (x.sshiftRight 15).toInt = x.toInt / 2 ^ 15 := fun x => by
        rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; rfl
      rw [h1, h1, Int.ediv_ediv_of_nonneg (by decide : (0 : Int) ≤ 2 ^ 15)]
      rfl
    rw [hsr30, hsr31] at heq
    have hb := bv32_toInt_bounds pen
    by_cases hneg : pen.toInt < 0
    · simp only [hneg, ↓reduceIte] at heq; omega
    · simp only [hneg, ↓reduceIte] at heq; omega
  have htwo : ∀ (l : L32) (n : Nat) (hn1 : 1 ≤ n) (hl : l.length = n),
      -(2 ^ 30 : Int) ≤ (l[n - 1]'(by omega)).toInt →
      (l[n - 1]'(by omega)).toInt < 2 ^ 30 →
      -(2 ^ (32 * (n - 1) + 30) : Int) ≤ words32Int l ∧
      words32Int l < 2 ^ (32 * (n - 1) + 30) := by
    intro l n hn1 hl hlo hhi
    induction l generalizing n with
    | nil => simp at hl; omega
    | cons a tl ih =>
      cases tl with
      | nil =>
        have hnEq : n = 1 := by simpa using hl.symm
        subst hnEq; simp only [words32Int, Nat.sub_self, Nat.mul_zero, Nat.zero_add]
        simp only [Nat.sub_self, List.getElem_cons_zero] at hlo hhi
        exact ⟨hlo, hhi⟩
      | cons b tl2 =>
        have hn2 : 2 ≤ n := by simp at hl; omega
        have hl' : (b :: tl2).length = n - 1 := by simp only [List.length_cons] at hl ⊢; omega
        have hidx : (a :: b :: tl2)[n - 1]'(by omega) = (b :: tl2)[n - 1 - 1]'(by omega) := by
          cases n with
          | zero => omega
          | succ n1 =>
            cases n1 with
            | zero => omega
            | succ n2 => rfl
        have hih := ih (n - 1) (by omega) hl' (hidx ▸ hlo) (hidx ▸ hhi)
        rw [words32Int_cons_ne_nil a (List.cons_ne_nil _ _)]
        have haLt := a.isLt
        have hpow : (2 : Int) ^ (32 * (n - 1) + 30) = 2 ^ 32 * 2 ^ (32 * (n - 1 - 1) + 30) := by
          rw [show 32 * (n - 1) + 30 = 32 + (32 * (n - 1 - 1) + 30) by omega, Int.pow_add]
        rw [hpow]; omega
  have hres := htwo (ws.take k) k hk1 (by simp [hL])
    (by simpa [List.getElem_take] using hpenB.1) (by simpa [List.getElem_take] using hpenB.2)
  have hnat : ((words32Int (ws.take k)).natAbs : Int) ≤ (2 : Int) ^ (32 * (k - 1) + 30) := by omega
  exact Int.ofNat_le.mp (by simpa only [Int.natCast_pow,
    show ((2 : Nat) : Int) = 2 from rfl] using hnat)

/-! ## 4. Modular `d, e` Invariant Step & Final Scaling -/

theorem de_mod_invariant_step {M B : Nat} {g0 f g f' _g' u v d e d' : Int}
    (hlin : u * f + v * g = 2 ^ 30 * f')
    (hd : (d * g0) % (M : Int) = (2 ^ (30 * B) * f) % (M : Int))
    (he : (e * g0) % (M : Int) = (2 ^ (30 * B) * g) % (M : Int))
    (hd' : d' % (M : Int) = (u * d + v * e) % (M : Int)) :
    (d' * g0) % (M : Int) = (2 ^ (30 * (B + 1)) * f') % (M : Int) := by
  have hp : (2 : Int) ^ (30 * (B + 1)) = 2 ^ (30 * B) * 2 ^ 30 := by
    rw [Nat.mul_add, Nat.mul_one, Int.pow_add]
  have hmodMul : ∀ a b m : Int, ((a % m) * b) % m = (a * b) % m := fun a b m => by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  calc (d' * g0) % (M : Int)
      = ((d' % M) * g0) % M := (hmodMul ..).symm
    _ = (((u * d + v * e) % M) * g0) % M := by rw [hd']
    _ = ((u * d + v * e) * g0) % M := hmodMul ..
    _ = (u * (d * g0) + v * (e * g0)) % M := by congr 1; grobner
    _ = (u * ((d * g0) % M) + v * ((e * g0) % M)) % M := by
        rw [Int.add_emod, Int.mul_emod u (d * g0), Int.mul_emod v (e * g0),
          Int.add_emod (u * ((d * g0) % M)), Int.mul_emod u ((d * g0) % M),
          Int.mul_emod v ((e * g0) % M), Int.emod_emod, Int.emod_emod]
    _ = (u * ((2 ^ (30 * B) * f) % M) + v * ((2 ^ (30 * B) * g) % M)) % M := by rw [hd, he]
    _ = (u * (2 ^ (30 * B) * f) + v * (2 ^ (30 * B) * g)) % M := by
        rw [Int.add_emod, Int.mul_emod u ((2 ^ (30 * B) * f) % M),
          Int.mul_emod v ((2 ^ (30 * B) * g) % M), Int.emod_emod, Int.emod_emod,
          ← Int.mul_emod, ← Int.mul_emod, ← Int.add_emod]
    _ = (2 ^ (30 * B) * (u * f + v * g)) % M := by congr 1; grobner
    _ = (2 ^ (30 * B) * (2 ^ 30 * f')) % M := by rw [hlin]
    _ = (2 ^ (30 * (B + 1)) * f') % M := by rw [hp, Int.mul_assoc]

theorem de_mod_batch1 {M : Nat} {g0 f1 u v : Int}
    (hlin : u * (M : Int) + v * g0 = 2 ^ 30 * f1) :
    (v * g0) % (M : Int) = (2 ^ 30 * f1) % (M : Int) := by
  have h1 : v * g0 = 2 ^ 30 * f1 + (-u) * (M : Int) := by grobner
  rw [h1, Int.add_mul_emod_self_right]

theorem de_mod_sign_fix {M g0 B d : Nat} {fB : Int}
    (hM_odd : M % 2 = 1) (hM_gt1 : 1 < M) (hdLt : d < M)
    (hf : fB = 1 ∨ fB = -1)
    (hinv : ((d : Int) * (g0 : Int)) % (M : Int) = (2 ^ (30 * B) * fB) % (M : Int)) :
    let dFixed := if fB < 0 then M - d else d
    dFixed < M ∧ (dFixed * g0) % M = 2 ^ (30 * B) % M := by
  dsimp only
  rcases hf with rfl | rfl
  · simp only [show ¬ ((1 : Int) < 0) by decide, ↓reduceIte, Int.mul_one] at hinv ⊢
    refine ⟨hdLt, ?_⟩
    have hz : (((d * g0) % M : Nat) : Int) = ((2 ^ (30 * B) % M : Nat) : Int) := by
      simpa only [Int.natCast_emod, Int.natCast_mul, Int.natCast_pow,
        show ((2 : Nat) : Int) = 2 from rfl] using hinv
    exact Int.ofNat.inj hz
  · simp only [show ((-1 : Int) < 0) by decide, ↓reduceIte]
    have hdPos : 0 < d := Classical.byContradiction fun h0 => by
      have hd0 : d = 0 := by omega
      rw [hd0] at hinv
      simp only [Int.natCast_zero, Int.zero_mul, Int.zero_emod] at hinv
      have hdvd : (M : Int) ∣ 2 ^ (30 * B) * (-1 : Int) := Int.dvd_of_emod_eq_zero hinv.symm
      have hMdvd2 : M ∣ 2 ^ (30 * B) := by
        rcases hdvd with ⟨q, hq⟩
        refine ⟨q.natAbs, ?_⟩
        have h := congrArg Int.natAbs hq
        rw [Int.natAbs_mul, Int.natAbs_mul] at h
        simpa using h
      have hcop : Nat.Coprime M (2 ^ (30 * B)) := by
        have h2 : Nat.Coprime M 2 := by
          rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hM_odd]; rfl
        exact h2.pow_right (30 * B)
      have hM1 : M ∣ 1 := hcop.dvd_of_dvd_mul_left (by simpa using hMdvd2)
      have hMle1 : M ≤ 1 := Nat.le_of_dvd (by decide) hM1
      omega
    refine ⟨by omega, ?_⟩
    have hz : ((((M - d) * g0) % M : Nat) : Int) = ((2 ^ (30 * B) % M : Nat) : Int) := by
      rw [Int.natCast_emod, Int.natCast_mul, Int.natCast_sub (Nat.le_of_lt hdLt),
        Int.natCast_emod, Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl]
      have h1 : (((M : Int) - (d : Int)) * (g0 : Int)) % (M : Int) =
          (-((d : Int) * (g0 : Int))) % (M : Int) := by
        have heq : ((M : Int) - (d : Int)) * (g0 : Int) =
            -((d : Int) * (g0 : Int)) + (g0 : Int) * (M : Int) := by grobner
        rw [heq, Int.add_mul_emod_self_right]
      have hnegMod : ∀ a m : Int, (-a) % m = (-(a % m)) % m := fun a m => by
        have h : -a = -(a % m) + (-(a / m)) * m := by have := Int.emod_add_mul_ediv a m; grobner
        rw [h, Int.add_mul_emod_self_right]
      rw [h1, hnegMod, hinv, ← hnegMod]
      congr 1; omega
    exact Int.ofNat.inj hz

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
