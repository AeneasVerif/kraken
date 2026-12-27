/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.MultiBioX25519
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.Core1Base

/-!
# Mathematical Foundations for 20-Round 590-Step SafeGCD (`Ed25519_1Bio.Core1SafeGcdMath`)

Proves:
1. Elementary `divstep2Iter` invariants: oddness of `d`, monotonicity of `max (iabs f) (iabs g)`,
   matrix `L1` bounds, exact batching, and unit-on-zero property.
2. Complete zero-assumption Bernstein-Yang size-shrinking theorem via an explicit 8-row
   integer polygon norm (`149/200` per step): for every `0 < z < p25519` and every SafeGCD
   round `i < 20` of `ed25519_1core.bin`, both `f_{30i}` and `g_{30i}` strictly fit in
   `min((19 - i) / 2 + 2, 8) + 1` signed 32-bit limbs (`< 2^(32 * (t1 + 1) - 1)`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio

open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
  (divstep2Spec divstep2MatStep divstep2Iter DivstepMat safeGcdSteps590 inv2_590
   divstep2_zero_v_eq_zero divstep2_iter_invariant SafeGcd590Assumptions)

@[expose] public section

/-- Integer absolute value returning `Int` (natively unfolded by `omega`). -/
def iabs (x : Int) : Int := if x < 0 then -x else x

theorem iabs_nonneg (x : Int) : 0 ≤ iabs x := by unfold iabs; omega
theorem iabs_neg (x : Int) : iabs (-x) = iabs x := by unfold iabs; omega
theorem iabs_add_le (x y : Int) : iabs (x + y) ≤ iabs x + iabs y := by unfold iabs; omega
theorem iabs_mul_nonneg {a : Int} (ha : 0 ≤ a) (x : Int) : iabs (a * x) = a * iabs x := by
  unfold iabs
  by_cases hx : x < 0
  · have hax : a * x ≤ 0 := by
      have : 0 ≤ a * (-x) := Int.mul_nonneg ha (by omega)
      rw [Int.mul_neg] at this; omega
    by_cases hax0 : a * x < 0
    · simp only [hx, hax0, ↓reduceIte, Int.mul_neg]
    · simp only [hx, hax0, ↓reduceIte, Int.mul_neg]; omega
  · have hax : 0 ≤ a * x := Int.mul_nonneg ha (by omega)
    have hnot : ¬ a * x < 0 := by omega
    simp only [hx, hnot, ↓reduceIte]

theorem int_pow_pos {a : Int} (ha : 0 < a) (n : Nat) : 0 < a ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Int.pow_succ]; exact Int.mul_pos ih ha

/-! ## 1. Elementary `divstep2` Invariants & Batching -/

theorem divstep2Spec_props {d f g : Int} (hd : d % 2 = 1) (hf : f % 2 = 1) :
    let (d', f', g') := divstep2Spec d f g
    d' % 2 = 1 ∧ iabs d' ≤ iabs d + 2 ∧ f' % 2 = 1 ∧
    iabs f' ≤ max (iabs f) (iabs g) ∧ iabs g' ≤ max (iabs f) (iabs g) := by
  dsimp only [divstep2Spec]
  by_cases h : 0 < d ∧ g % 2 = 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; dsimp only; unfold iabs; omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; dsimp only
    by_cases hg : g % 2 = 1
    · rw [hg, Int.one_mul]; unfold iabs; omega
    · have hg0 : g % 2 = 0 := by omega
      rw [hg0, Int.zero_mul, Int.add_zero]; unfold iabs; omega

theorem divstep2Iter_props (k : Nat) (d f g : Int) (hd : d % 2 = 1) (hf : f % 2 = 1) :
    let (dk, fk, gk, mk) := divstep2Iter k d f g
    dk % 2 = 1 ∧ iabs dk ≤ iabs d + 2 * (k : Int) ∧ fk % 2 = 1 ∧
    iabs fk ≤ max (iabs f) (iabs g) ∧ iabs gk ≤ max (iabs f) (iabs g) ∧
    iabs mk.u + iabs mk.v ≤ 2 ^ k ∧ iabs mk.q + iabs mk.r ≤ 2 ^ k := by
  induction k with
  | zero =>
    simp only [divstep2Iter, DivstepMat.id, Int.ofNat_zero, Int.mul_zero, Int.add_zero,
      Int.pow_zero]
    refine ⟨hd, by unfold iabs; omega, hf, by omega, by omega, by unfold iabs; omega,
      by unfold iabs; omega⟩
  | succ k ih =>
    rcases h : divstep2Iter k d f g with ⟨dk, fk, gk, mk⟩
    simp only [h] at ih
    rcases ih with ⟨hdk, hdb, hfk, hfb, hgb, huv, hqr⟩
    have hsp := @divstep2Spec_props dk fk gk hdk hfk
    rcases hs : divstep2Spec dk fk gk with ⟨d', f', g'⟩
    simp only [hs] at hsp
    simp only [divstep2Iter, h, hs]
    refine ⟨hsp.1, by omega, hsp.2.2.1, by omega, by omega, ?_, ?_⟩
    · dsimp only [divstep2MatStep, DivstepMat.mul]
      rw [Int.pow_succ]
      by_cases hg : gk % 2 = 1
      · by_cases hd0 : 0 < dk
        · simp only [hg, hd0, ↓reduceIte, Int.zero_mul, Int.zero_add]
          unfold iabs at huv hqr ⊢; omega
        · simp only [hg, hd0, ↓reduceIte, Int.zero_mul, Int.add_zero]
          unfold iabs at huv hqr ⊢; omega
      · simp only [hg, ↓reduceIte, Int.zero_mul, Int.add_zero]
        unfold iabs at huv hqr ⊢; omega
    · dsimp only [divstep2MatStep, DivstepMat.mul]
      rw [Int.pow_succ]
      by_cases hg : gk % 2 = 1
      · by_cases hd0 : 0 < dk
        · simp only [hg, hd0, ↓reduceIte, Int.one_mul, Int.neg_mul]
          unfold iabs at huv hqr ⊢; omega
        · simp only [hg, hd0, ↓reduceIte, Int.one_mul]
          unfold iabs at huv hqr ⊢; omega
      · simp only [hg, ↓reduceIte, Int.zero_mul, Int.one_mul, Int.zero_add]
        unfold iabs at huv hqr ⊢; omega

theorem divstep2Iter_add (k₁ k₂ : Nat) (d f g : Int) :
    let (d1, f1, g1, m1) := divstep2Iter k₁ d f g
    let (d2, f2, g2, m2) := divstep2Iter k₂ d1 f1 g1
    divstep2Iter (k₁ + k₂) d f g = (d2, f2, g2, m2.mul m1) := by
  rcases h1 : divstep2Iter k₁ d f g with ⟨d1, f1, g1, m1⟩
  induction k₂ with
  | zero =>
    simp [divstep2Iter, h1, DivstepMat.mul, DivstepMat.id]
  | succ k₂ ih =>
    rcases h2 : divstep2Iter k₂ d1 f1 g1 with ⟨d2, f2, g2, m2⟩
    simp only [h2] at ih
    rw [show k₁ + (k₂ + 1) = (k₁ + k₂) + 1 by omega]
    simp only [divstep2Iter, ih, h2]
    rcases divstep2Spec d2 f2 g2 with ⟨d3, f3, g3⟩
    simp only [DivstepMat.mul]
    congr 1
    grind

theorem divstep2Iter_g_zero (k : Nat) (d f : Int) :
    let (_, fk, gk, _) := divstep2Iter k d f 0
    fk = f ∧ gk = 0 := by
  have h := divstep2_zero_v_eq_zero k d f
  rcases h1 : divstep2Iter k d f 0 with ⟨_, _, _, _⟩
  rw [h1] at h
  exact ⟨h.1, h.2.1⟩

theorem divstep2Iter_f_unit_of_g_zero (hSG : SafeGcd590Assumptions) {z : Nat}
    (hz0 : z % p25519 ≠ 0) {k : Nat} (hk : k ≤ safeGcdSteps590)
    {dk fk : Int} {mk : DivstepMat}
    (hIt : divstep2Iter k 1 p25519 ↑(z % p25519) = (dk, fk, 0, mk)) :
    fk = 1 ∨ fk = -1 := by
  have hadd := divstep2Iter_add k (safeGcdSteps590 - k) 1 p25519 ↑(z % p25519)
  rw [Nat.add_sub_of_le hk, hIt] at hadd
  have hz := divstep2Iter_g_zero (safeGcdSteps590 - k) dk fk
  rcases hrem : divstep2Iter (safeGcdSteps590 - k) dk fk 0 with ⟨d2, f2, g2, m2⟩
  simp only [hrem] at hadd hz
  have hconv := hSG.converges z hz0 d2 f2 g2 (m2.mul mk) hadd
  rw [hz.1] at hconv
  exact hconv.1

/-! ## 2. 8-Row Integer Polygon Norm & Bernstein-Yang Size-Shrinking Proof -/

private noncomputable def sgRows : List (Int × Int) :=
  [(18, -919), (204, -1024), (426, -1024), (603, -745),
   (700, -507), (719, -274), (615, 278), (310, 700)]

private noncomputable def sgSRows : List (Int × Int) :=
  sgRows ++ sgRows.map fun p => (-p.1, -p.2)

/-- 8-row symmetric integer polygon norm on `(f, g)`. -/
private noncomputable def sgNorm (f g : Int) : Int :=
  sgRows.foldl (fun acc p => max acc (iabs (p.1 * f + p.2 * g))) 0

private theorem foldl_max_ge_init {α : Type} (v : α → Int) :
    ∀ (l : List α) (acc : Int), acc ≤ l.foldl (fun a p => max a (v p)) acc
  | [], _ => Int.le_refl _
  | p :: ps, acc =>
    Int.le_trans (by omega : acc ≤ max acc (v p)) (foldl_max_ge_init v ps (max acc (v p)))

private theorem foldl_max_ge_mem {α : Type} (v : α → Int) :
    ∀ (l : List α) (acc : Int) (p : α), p ∈ l → v p ≤ l.foldl (fun a q => max a (v q)) acc
  | [], _, _, h => nomatch h
  | q :: qs, acc, p, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | hmem
    · exact Int.le_trans (by omega : v p ≤ max acc (v p)) (foldl_max_ge_init v qs (max acc (v p)))
    · exact foldl_max_ge_mem v qs (max acc (v q)) p hmem

private theorem sgNorm_nonneg (f g : Int) : 0 ≤ sgNorm f g := by
  rw [sgNorm]
  exact foldl_max_ge_init (fun p : Int × Int => iabs (p.1 * f + p.2 * g)) sgRows 0

private theorem sgNorm_ge_row (f g : Int) (p : Int × Int) (hp : p ∈ sgRows) :
    iabs (p.1 * f + p.2 * g) ≤ sgNorm f g := by
  rw [sgNorm]
  exact foldl_max_ge_mem (fun q : Int × Int => iabs (q.1 * f + q.2 * g)) sgRows 0 p hp

private theorem sgNorm_ge_srow (f g : Int) (idx : Nat) (h : idx < 16) :
    let p := sgSRows.getD idx (0, 0)
    iabs (p.1 * f + p.2 * g) ≤ sgNorm f g := by
  have hi : idx < 8 ∨ (8 ≤ idx ∧ idx < 16) := by omega
  rcases hi with hlt | ⟨hge, hlt⟩
  · have hmem : sgSRows.getD idx (0, 0) ∈ sgRows := by
      have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨
             idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact sgNorm_ge_row f g _ hmem
  · have hneg : ∃ p ∈ sgRows, sgSRows.getD idx (0, 0) = (-p.1, -p.2) := by
      have : idx = 8 ∨ idx = 9 ∨ idx = 10 ∨ idx = 11 ∨
             idx = 12 ∨ idx = 13 ∨ idx = 14 ∨ idx = 15 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact ⟨_, by decide, rfl⟩
    rcases hneg with ⟨p, hmem, heq⟩
    simp only [heq]
    have hge' := sgNorm_ge_row f g p hmem
    have : -p.1 * f + -p.2 * g = -(p.1 * f + p.2 * g) := by grind
    rw [this, iabs_neg]
    exact hge'

private theorem sgNorm_lin_of_wit (f g al be num den : Int)
    (i j : Nat) (p1 p2 D : Int)
    (hi : i < 16) (hj : j < 16) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hD : 0 < D) (hden : 0 < den)
    (ha : D * al = p1 * (sgSRows.getD i (0, 0)).1 + p2 * (sgSRows.getD j (0, 0)).1)
    (hb : D * be = p1 * (sgSRows.getD i (0, 0)).2 + p2 * (sgSRows.getD j (0, 0)).2)
    (hbnd : (p1 + p2) * den ≤ D * num) :
    den * iabs (al * f + be * g) ≤ num * sgNorm f g := by
  let r1 := (sgSRows.getD i (0, 0)).1 * f + (sgSRows.getD i (0, 0)).2 * g
  let r2 := (sgSRows.getD j (0, 0)).1 * f + (sgSRows.getD j (0, 0)).2 * g
  have h1 : iabs r1 ≤ sgNorm f g := sgNorm_ge_srow f g i hi
  have h2 : iabs r2 ≤ sgNorm f g := sgNorm_ge_srow f g j hj
  have hlin : D * (al * f + be * g) = p1 * r1 + p2 * r2 := by
    have : D * (al * f + be * g) = (D * al) * f + (D * be) * g := by grind
    rw [this, ha, hb]
    grind
  have htri : D * iabs (al * f + be * g) ≤ (p1 + p2) * sgNorm f g := by
    rw [← iabs_mul_nonneg (by omega : 0 ≤ D), hlin]
    have hp1r : iabs (p1 * r1) ≤ p1 * sgNorm f g := by
      rw [iabs_mul_nonneg hp1]; exact Int.mul_le_mul_of_nonneg_left h1 hp1
    have hp2r : iabs (p2 * r2) ≤ p2 * sgNorm f g := by
      rw [iabs_mul_nonneg hp2]; exact Int.mul_le_mul_of_nonneg_left h2 hp2
    have hadd := iabs_add_le (p1 * r1) (p2 * r2)
    have : p1 * sgNorm f g + p2 * sgNorm f g = (p1 + p2) * sgNorm f g := by grind
    omega
  have hmul : D * (den * iabs (al * f + be * g)) ≤ D * (num * sgNorm f g) := by
    have h1' : D * (den * iabs (al * f + be * g)) = den * (D * iabs (al * f + be * g)) := by grind
    have h2' := Int.mul_le_mul_of_nonneg_left htri (by omega : 0 ≤ den)
    have h3' := Int.mul_le_mul_of_nonneg_right hbnd (sgNorm_nonneg f g)
    have h4' : den * ((p1 + p2) * sgNorm f g) = (p1 + p2) * den * sgNorm f g := by grind
    have h5' : D * num * sgNorm f g = D * (num * sgNorm f g) := by grind
    omega
  exact Int.le_of_mul_le_mul_left hmul hD

private noncomputable def checkRowWits (alFn beFn : Int → Int → Int)
    (num den : Int) (wits : List (Nat × Nat × Int × Int × Int)) : Bool :=
  wits.length == 8 &&
  (sgRows.zip wits).all fun ((a, b), (i, j, p1, p2, D)) =>
    let s1 := sgSRows.getD i (0, 0)
    let s2 := sgSRows.getD j (0, 0)
    decide (i < 16) && decide (j < 16) && decide (0 ≤ p1) && decide (0 ≤ p2) &&
    decide (0 < D) && decide (D * alFn a b = p1 * s1.1 + p2 * s2.1) &&
    decide (D * beFn a b = p1 * s1.2 + p2 * s2.2) && decide ((p1 + p2) * den ≤ D * num)

private theorem sgNorm_map_of_check {alFn beFn : Int → Int → Int} {num den : Int}
    {wits : List (Nat × Nat × Int × Int × Int)} (hden : 0 < den)
    (hchk : checkRowWits alFn beFn num den wits = true)
    (f g f' g' : Int) (scale : Int) (hscale : 0 < scale)
    (hrel : ∀ a b, scale * (a * f' + b * g') = alFn a b * f + beFn a b * g) :
    scale * den * sgNorm f' g' ≤ num * sgNorm f g := by
  have hnn : 0 ≤ num * sgNorm f g := by
    have h0 := sgNorm_nonneg f g
    simp only [checkRowWits, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
    rcases wits with _ | ⟨⟨i, j, p1, p2, D⟩, _⟩
    · simp at hchk
    · have hmem := hchk.2 ((18, -919), (i, j, p1, p2, D)) (by simp [sgRows])
      simp only [decide_eq_true_eq] at hmem
      have hnum : 0 ≤ num := by
        have hpd : 0 ≤ (p1 + p2) * den := Int.mul_nonneg (by omega) (by omega)
        have hDn : 0 ≤ D * num := by omega
        by_cases hlt : num < 0
        · have hneg : D * num < 0 := Int.mul_neg_of_pos_of_neg hmem.1.1.1.2 hlt
          omega
        · omega
      exact Int.mul_nonneg hnum h0
  have hall : ∀ p ∈ sgRows, scale * den * iabs (p.1 * f' + p.2 * g') ≤ num * sgNorm f g := by
    intro p hp
    simp only [checkRowWits, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
    have hidx : ∃ k < 8, sgRows.getD k (0, 0) = p := by
      unfold sgRows at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
      · exact ⟨3, by decide, rfl⟩
      · exact ⟨4, by decide, rfl⟩
      · exact ⟨5, by decide, rfl⟩
      · exact ⟨6, by decide, rfl⟩
      · exact ⟨7, by decide, rfl⟩
    rcases hidx with ⟨k, hk, hpk⟩
    have hlen1 : sgRows.length = 8 := rfl
    have hzip : (sgRows[k]'(by omega), wits[k]'(by omega)) ∈ sgRows.zip wits := by
      have hltz : k < (sgRows.zip wits).length := by simp [hlen1, hchk.1]; omega
      have hge := List.getElem_mem hltz
      simpa [List.getElem_zip] using hge
    have hrow := hchk.2 _ hzip
    have hpeq : sgRows[k]'(by omega) = p := by
      rw [← hpk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [hpeq] at hrow
    rcases hw : wits[k]'(by omega) with ⟨i, j, p1, p2, D⟩
    rw [hw] at hrow
    simp only [decide_eq_true_eq] at hrow
    have hlin := sgNorm_lin_of_wit f g (alFn p.1 p.2) (beFn p.1 p.2) num den i j p1 p2 D
      hrow.1.1.1.1.1.1.1 hrow.1.1.1.1.1.1.2 hrow.1.1.1.1.1.2 hrow.1.1.1.1.2
      hrow.1.1.1.2 hden hrow.1.1.2 hrow.1.2 hrow.2
    have hsc : scale * den * iabs (p.1 * f' + p.2 * g') =
        den * iabs (scale * (p.1 * f' + p.2 * g')) := by
      rw [iabs_mul_nonneg (by omega : 0 ≤ scale)]; grind
    rw [hsc, hrel p.1 p.2]
    exact hlin
  unfold sgNorm
  have hfold : ∀ (l : List (Int × Int)) (acc : Int),
      scale * den * acc ≤ num * sgNorm f g →
      (∀ p ∈ l, scale * den * iabs (p.1 * f' + p.2 * g') ≤ num * sgNorm f g) →
      scale * den * l.foldl (fun a p => max a (iabs (p.1 * f' + p.2 * g'))) acc ≤
        num * sgNorm f g := by
    intro l
    induction l with
    | nil => intro acc h _; exact h
    | cons p ps ih =>
      intro acc ha hl
      apply ih
      · have hp := hl p (by simp)
        dsimp only
        by_cases hle : acc ≤ iabs (p.1 * f' + p.2 * g')
        · rw [show max acc (iabs (p.1 * f' + p.2 * g')) = iabs (p.1 * f' + p.2 * g') by omega]
          exact hp
        · rw [show max acc (iabs (p.1 * f' + p.2 * g')) = acc by omega]
          exact ha
      · intro q hq; exact hl q (by simp [hq])
  exact hfold sgRows 0 (by simpa using hnn) hall

private noncomputable def witsM0 : List (Nat × Nat × Int × Int × Int) :=
  [(3, 4, 152167, 152206, 215779), (4, 5, 162328, 87968, 172733),
   (5, 6, 97613, 39227, 92098), (6, 7, 75718, 15281, 68864),
   (6, 7, 78070, 408249, 344320), (7, 8, 136379, 84520, 148745),
   (8, 9, 11480, 114169, 84522), (10, 11, 137230, 77240, 150051)]

private noncomputable def witsM1a : List (Nat × Nat × Int × Int × Int) :=
  [(4, 5, 105381, 338966, 172733), (5, 6, 87158, 51450, 46049),
   (5, 6, 18893, 131259, 46049), (6, 7, 105246, 122197, 68864),
   (7, 8, 97314, 103, 29749), (7, 8, 275224, 211510, 148745),
   (9, 10, 149261, 2698, 56832), (10, 11, 63410, 303580, 150051)]

private noncomputable def witsM1b : List (Nat × Nat × Int × Int × Int) :=
  [(2, 3, 249745, 738302, 300102), (3, 4, 540864, 165392, 215779),
   (4, 5, 422440, 80736, 172733), (5, 6, 305365, 535523, 368392),
   (6, 7, 313310, 504693, 344320), (7, 8, 270292, 126570, 148745),
   (8, 9, 25658, 112918, 42261), (10, 11, 485510, 5380, 150051)]

private noncomputable def witsM2a : List (Nat × Nat × Int × Int × Int) :=
  [(5, 6, 1498553, 449999, 368392), (5, 6, 95596, 194932, 46049),
   (6, 7, 133010, 20467, 21520), (6, 7, 164302, 336029, 68864),
   (7, 8, 977703, 79615, 148745), (7, 8, 552914, 465490, 148745),
   (9, 10, 268915, 19574, 56832), (11, 12, 806400, 168460, 215779)]

private noncomputable def witsM2b : List (Nat × Nat × Int × Int × Int) :=
  [(2, 3, 1053647, 1085110, 300102), (2, 3, 143344, 917984, 150051),
   (3, 4, 555328, 784240, 215779), (5, 6, 1068905, 535391, 368392),
   (6, 7, 783790, 697581, 344320), (7, 8, 538118, 210670, 148745),
   (8, 9, 65494, 224585, 42261), (9, 10, 34585, 170210, 28416)]

private noncomputable def witsM3a : List (Nat × Nat × Int × Int × Int) :=
  [(5, 6, 116671, 138845, 184196), (5, 6, 4219, 71741, 46049),
   (6, 7, 113170, 59827, 86080), (6, 7, 7382, 26729, 17216),
   (7, 8, 491133, 79100, 297490), (7, 8, 27769, 25398, 29749),
   (9, 10, 59827, 8438, 56832), (11, 12, 79100, 147640, 215779)]

private noncomputable def witsM3b : List (Nat × Nat × Int × Int × Int) :=
  [(2, 3, 36541, 15764, 27282), (2, 3, 113020, 174968, 150051),
   (3, 4, 318032, 41692, 215779), (4, 5, 6, 16265, 15703),
   (6, 7, 58810, 24111, 86080), (7, 8, 133913, 42050, 148745),
   (8, 9, 39836, 111667, 84522), (9, 10, 17965, 38090, 28416)]

private theorem sgNorm_wits_ok :
    checkRowWits (fun _ b => -b) (fun a b => 2 * a + b) (2 * 149) 200 witsM0 = true ∧
    checkRowWits (fun _ b => -2 * b) (fun a b => 4 * a + b) (8 * 149 ^ 3) (200 ^ 3) witsM1a = true ∧
    checkRowWits (fun _ b => -2 * b) (fun a b =>
      4 * a + 3 * b) (8 * 149 ^ 3) (200 ^ 3) witsM1b = true ∧
    checkRowWits (fun _ b => -4 * b) (fun a b =>
      8 * a + b) (32 * 149 ^ 5) (200 ^ 5) witsM2a = true ∧
    checkRowWits (fun _ b => -4 * b) (fun a b =>
      8 * a + 7 * b) (32 * 149 ^ 5) (200 ^ 5) witsM2b = true ∧
    checkRowWits (fun _ b => -b) (fun a _ => 2 * a) (16 * 149 ^ 7) (200 ^ 7) witsM3a = true ∧
    checkRowWits (fun _ b => -b) (fun a b =>
      2 * a + 2 * b) (16 * 149 ^ 7) (200 ^ 7) witsM3b = true := by
  decide +kernel

private theorem sgNorm_f_bound (f g : Int) : 46049 * iabs f ≤ 69 * sgNorm f g := by
  have h := sgNorm_lin_of_wit f g 1 0 69 46049 5 6 139 137 184196
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  simpa using h

private theorem sgNorm_g_bound (f g : Int) : 148745 * iabs g ≤ 164 * sgNorm f g := by
  have h := sgNorm_lin_of_wit f g 0 1 164 148745 7 8 9 155 148745
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  simpa using h

private theorem sgNorm_init_bound {f g M : Int} (_hf0 : 0 ≤ f) (hfM : f ≤ M)
    (hg0 : 0 ≤ g) (hgf : g ≤ f) : sgNorm f g ≤ 1010 * M := by
  have hrow : ∀ p ∈ sgRows, iabs (p.1 * f + p.2 * g) ≤ 1010 * M := by
    intro p hp
    unfold sgRows at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold iabs <;> omega
  have hfold : ∀ (l : List (Int × Int)) (acc : Int),
      acc ≤ 1010 * M → (∀ p ∈ l, iabs (p.1 * f + p.2 * g) ≤ 1010 * M) →
      l.foldl (fun a p => max a (iabs (p.1 * f + p.2 * g))) acc ≤ 1010 * M := by
    intro l
    induction l with
    | nil => intro acc h _; exact h
    | cons p ps ih =>
      intro acc ha hl
      apply ih
      · have hp := hl p (by simp); dsimp only; omega
      · intro q hq; exact hl q (by simp [hq])
  exact hfold sgRows 0 (by omega) hrow

private theorem sgNorm_scale {S : Int} (hS : 0 < S) (f g : Int) :
    sgNorm (S * f) (S * g) = S * sgNorm f g := by
  have hfold : ∀ (l : List (Int × Int)) (acc : Int),
      l.foldl (fun a p => max a (iabs (p.1 * (S * f) + p.2 * (S * g)))) (S * acc) =
        S * l.foldl (fun a p => max a (iabs (p.1 * f + p.2 * g))) acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons p ps ih =>
      intro acc
      simp only [List.foldl]
      have h1 : p.1 * (S * f) + p.2 * (S * g) = S * (p.1 * f + p.2 * g) := by grind
      rw [h1, iabs_mul_nonneg (by omega : 0 ≤ S)]
      have hm : max (S * acc) (S * iabs (p.1 * f + p.2 * g)) =
          S * max acc (iabs (p.1 * f + p.2 * g)) := by
        by_cases hxy : acc ≤ iabs (p.1 * f + p.2 * g)
        · have hle := Int.mul_le_mul_of_nonneg_left hxy (by omega : 0 ≤ S)
          rw [show max acc (iabs (p.1 * f + p.2 * g)) = iabs (p.1 * f + p.2 * g) by omega,
              show max (S * acc) (S * iabs (p.1 * f + p.2 * g)) =
                S * iabs (p.1 * f + p.2 * g) by omega]
        · have hle :=
            Int.mul_le_mul_of_nonneg_left (by omega : iabs (p.1 * f + p.2 * g) ≤
            acc) (by omega : 0 ≤ S)
          rw [show max acc (iabs (p.1 * f + p.2 * g)) = acc by omega,
              show max (S * acc) (S * iabs (p.1 * f + p.2 * g)) = S * acc by omega]
      rw [hm]
      exact ih _
  simpa [sgNorm] using hfold sgRows 0

private theorem sgNorm_convex_g (f' g' g1 g2 w D : Int) (hw0 : 0 ≤ w) (hwD : w ≤ D) (hD : 0 < D)
    (heq : D * g' = (D - w) * g1 + w * g2) :
    sgNorm f' g' ≤ max (sgNorm f' g1) (sgNorm f' g2) := by
  have hrow : ∀ p ∈ sgRows, iabs (p.1 * f' + p.2 * g') ≤ max (sgNorm f' g1) (sgNorm f' g2) := by
    intro p hp
    have h1 := sgNorm_ge_row f' g1 p hp
    have h2 := sgNorm_ge_row f' g2 p hp
    let M := max (sgNorm f' g1) (sgNorm f' g2)
    have h1M : iabs (p.1 * f' + p.2 * g1) ≤ M := Int.le_trans h1 (by omega)
    have h2M : iabs (p.1 * f' + p.2 * g2) ≤ M := Int.le_trans h2 (by omega)
    have hcomb : D * (p.1 * f' + p.2 * g') =
        (D - w) * (p.1 * f' + p.2 * g1) + w * (p.1 * f' + p.2 * g2) := by
      have : D * (p.1 * f' + p.2 * g') = D * p.1 * f' + p.2 * (D * g') := by grind
      rw [this, heq]; grind
    have hle : D * iabs (p.1 * f' + p.2 * g') ≤ D * M := by
      rw [← iabs_mul_nonneg (by omega : 0 ≤ D), hcomb]
      have ha1 : iabs ((D - w) * (p.1 * f' + p.2 * g1)) ≤ (D - w) * M := by
        rw [iabs_mul_nonneg (by omega)]; exact Int.mul_le_mul_of_nonneg_left h1M (by omega)
      have ha2 : iabs (w * (p.1 * f' + p.2 * g2)) ≤ w * M := by
        rw [iabs_mul_nonneg hw0]; exact Int.mul_le_mul_of_nonneg_left h2M hw0
      have htri := iabs_add_le ((D - w) * (p.1 * f' + p.2 * g1)) (w * (p.1 * f' + p.2 * g2))
      have : (D - w) * M + w * M = D * M := by grind
      omega
    exact Int.le_of_mul_le_mul_left hle hD
  unfold sgNorm
  have hfold : ∀ (l : List (Int × Int)) (acc : Int),
      acc ≤ max (sgNorm f' g1) (sgNorm f' g2) →
      (∀ p ∈ l, iabs (p.1 * f' + p.2 * g') ≤ max (sgNorm f' g1) (sgNorm f' g2)) →
      l.foldl (fun a p => max a (iabs (p.1 * f' + p.2 * g'))) acc ≤
        max (sgNorm f' g1) (sgNorm f' g2) := by
    intro l
    induction l with
    | nil => intro acc h _; exact h
    | cons p ps ih =>
      intro acc ha hl
      apply ih
      · have hp := hl p (by simp)
        dsimp only
        by_cases hle : acc ≤ iabs (p.1 * f' + p.2 * g')
        · rw [show max acc (iabs (p.1 * f' + p.2 * g')) = iabs (p.1 * f' + p.2 * g') by omega]
          exact hp
        · rw [show max acc (iabs (p.1 * f' + p.2 * g')) = acc by omega]
          exact ha
      · intro q hq; exact hl q (by simp [hq])
  have h0le : 0 ≤ max (sgNorm f' g1) (sgNorm f' g2) :=
    Int.le_trans (sgNorm_nonneg f' g1) (by omega)
  exact hfold sgRows 0 h0le hrow

private theorem sgNorm_excursion_m0 {f g f' g' : Int} (hf' : f' = g) (hg' : 2 * g' = g - f) :
    200 * sgNorm f' g' ≤ 149 * sgNorm f g := by
  have h := sgNorm_map_of_check (by decide) sgNorm_wits_ok.1 f g f' g' 2 (by decide)
    (fun a b => by rw [hf']; grind)
  omega

private theorem sgNorm_excursion_pos {m : Nat} (hm : 1 ≤ m) {f g f' g' c : Int}
    (hc0 : 0 ≤ c) (hcM : c < 2 ^ m)
    (hf' : 2 ^ m * f' = g)
    (hg' : 2 ^ (2 * m + 1) * g' = (2 * c + 1) * g - 2 ^ m * f) :
    200 ^ (2 * m + 1) * sgNorm f' g' ≤ 149 ^ (2 * m + 1) * sgNorm f g := by
  by_cases hm1 : m = 1
  · subst hm1
    have hc : c = 0 ∨ c = 1 := by omega
    rcases hc with rfl | rfl
    · have h := sgNorm_map_of_check (by decide) sgNorm_wits_ok.2.1 f g f' g' 8 (by decide)
        (fun a b => by grind)
      omega
    · have h := sgNorm_map_of_check (by decide) sgNorm_wits_ok.2.2.1 f g f' g' 8 (by decide)
        (fun a b => by grind)
      omega
  · by_cases hm2 : m = 2
    · subst hm2
      let g1 := g - 4 * f
      let g2 := 7 * g - 4 * f
      have ha := sgNorm_map_of_check (by decide) sgNorm_wits_ok.2.2.2.1 f g (32 * f') g1 1
        (by decide) (fun a b => by dsimp only [g1]; grind)
      have hb := sgNorm_map_of_check (by decide) sgNorm_wits_ok.2.2.2.2.1 f g (32 * f') g2 1
        (by decide) (fun a b => by dsimp only [g2]; grind)
      have hcv := sgNorm_convex_g (32 * f') (32 * g') g1 g2 c 3 (by omega) (by omega) (by decide)
        (by dsimp only [g1, g2]; grind)
      rw [sgNorm_scale (by decide : (0 : Int) < 32)] at hcv
      have hmax : max (sgNorm (32 * f') g1) (sgNorm (32 * f') g2) * 200 ^ 5 ≤
          32 * 149 ^ 5 * sgNorm f g := by
        by_cases hle : sgNorm (32 * f') g1 ≤ sgNorm (32 * f') g2
        · rw [show max (sgNorm (32 * f') g1) (sgNorm (32 * f') g2) = sgNorm (32 * f') g2 by omega]
          omega
        · rw [show max (sgNorm (32 * f') g1) (sgNorm (32 * f') g2) = sgNorm (32 * f') g1 by omega]
          omega
      have hmul := Int.mul_le_mul_of_nonneg_right hcv (by decide : (0 : Int) ≤ 200 ^ 5)
      omega
    · have hm3 : 3 ≤ m := by omega
      let S : Int := 2 ^ (m + 1)
      have hSpos : 0 < S := int_pow_pos (by decide) (m + 1)
      let g1 := -f
      let g2 := 2 * g - f
      have ha := sgNorm_map_of_check (by decide) sgNorm_wits_ok.2.2.2.2.2.1 f g (2 * g) g1 1
        (by decide) (fun a b => by dsimp only [g1]; grind)
      have hb := sgNorm_map_of_check (by decide) sgNorm_wits_ok.2.2.2.2.2.2 f g (2 * g) g2 1
        (by decide) (fun a b => by dsimp only [g2]; grind)
      have hpow2 : (2 : Int) ^ (m + 1) = 2 * 2 ^ m := by rw [Int.pow_succ]; grind
      have hpow : (2 : Int) ^ (2 * m + 1) = 2 ^ m * 2 ^ (m + 1) := by
        rw [← Int.pow_add]; congr 1; omega
      have hcv := sgNorm_convex_g (2 * g) (S * g') g1 g2 (2 * c + 1) S (by omega) (by omega) hSpos
        (by dsimp only [S, g1, g2]
            have hmul : (2 : Int) ^ m * (2 ^ (m + 1) * (2 ^ (m + 1) * g')) =
                2 ^ m * ((2 ^ (m + 1) - (2 * c + 1)) * -f + (2 * c + 1) * (2 * g - f)) := by
              have : (2 : Int) ^ m * (2 ^ (m + 1) * (2 ^ (m + 1) * g')) =
                  2 ^ (m + 1) * (2 ^ (2 * m + 1) * g') := by rw [hpow]; grind
              rw [this, hg', hpow2]; grind
            exact Int.eq_of_mul_eq_mul_left (by
              have :=
                int_pow_pos (by decide : (0 : Int) < 2) m; omega) hmul)
      have h2g : 2 * g = S * f' := by dsimp only [S]; rw [hpow2, Int.mul_assoc, hf']
      rw [h2g, sgNorm_scale hSpos] at hcv
      have hbase : 200 ^ 7 * (S * sgNorm f' g') ≤ 16 * 149 ^ 7 * sgNorm f g := by
        simp only [Int.one_mul] at ha hb
        have h1 : 200 ^ 7 * max (sgNorm (2 * g) g1) (sgNorm (2 * g) g2) ≤
            16 * 149 ^ 7 * sgNorm f g := by
          by_cases hle : sgNorm (2 * g) g1 ≤ sgNorm (2 * g) g2
          · rw [show max (sgNorm (2 * g) g1) (sgNorm (2 * g) g2) = sgNorm (2 * g) g2 by omega]
            exact hb
          · rw [show max (sgNorm (2 * g) g1) (sgNorm (2 * g) g2) = sgNorm (2 * g) g1 by omega]
            exact ha
        have h2 := Int.mul_le_mul_of_nonneg_left hcv (by decide : (0 : Int) ≤ 200 ^ 7)
        rw [h2g] at h1
        exact Int.le_trans h2 h1
      let r := m - 3
      have hm_eq : m = r + 3 := by omega
      have hfac : (200 : Int) ^ (2 * r) ≤ 2 ^ r * 149 ^ (2 * r) := by
        clear hbase hcv ha hb h2g
        induction r with
        | zero => decide
        | succ k ih =>
          have h1 : (200 : Int) ^ (2 * (k + 1)) = 40000 * 200 ^ (2 * k) := by
            rw [show 2 * (k + 1) = 2 * k + 2 by omega, Int.pow_add]; grind
          have h2 : (2 : Int) ^ (k + 1) * 149 ^ (2 * (k + 1)) =
              44402 * (2 ^ k * 149 ^ (2 * k)) := by
            rw [Int.pow_succ, show 2 * (k + 1) = 2 * k + 2 by omega, Int.pow_add]; grind
          rw [h1, h2]
          have hnn : (0 : Int) ≤ 2 ^ k * 149 ^ (2 * k) :=
            Int.mul_nonneg (Int.le_of_lt (int_pow_pos (by decide) k))
              (Int.le_of_lt (int_pow_pos (by decide) (2 * k)))
          have h40 := Int.mul_le_mul_of_nonneg_left ih (by decide : (0 : Int) ≤ 40000)
          omega
      have hS_eq : S = 16 * 2 ^ r := by
        dsimp only [S]; rw [hm_eq, show r + 3 + 1 = r + 4 by omega, Int.pow_add]; grind
      have hp200 : (200 : Int) ^ (2 * m + 1) = 200 ^ 7 * 200 ^ (2 * r) := by
        rw [hm_eq, show 2 * (r + 3) + 1 = 7 + 2 * r by omega, Int.pow_add]
      have hp149 : (149 : Int) ^ (2 * m + 1) = 149 ^ 7 * 149 ^ (2 * r) := by
        rw [hm_eq, show 2 * (r + 3) + 1 = 7 + 2 * r by omega, Int.pow_add]
      have hnn149 : (0 : Int) ≤ 149 ^ (2 * r) := Int.le_of_lt (int_pow_pos (by decide) (2 * r))
      have hnnN : (0 : Int) ≤ 16 * 200 ^ 7 * sgNorm f' g' :=
        Int.mul_nonneg (by decide) (sgNorm_nonneg f' g')
      have hstep1 := Int.mul_le_mul_of_nonneg_right hbase hnn149
      have hstep2 := Int.mul_le_mul_of_nonneg_right hfac hnnN
      rw [hS_eq] at hstep1
      have hcomb : 16 * (200 ^ (2 * m + 1) * sgNorm f' g') ≤
          16 * (149 ^ (2 * m + 1) * sgNorm f g) := by
        rw [hp200, hp149]
        have heq1 : 16 * (200 ^ 7 * 200 ^ (2 * r) * sgNorm f' g') =
            200 ^ (2 * r) * (16 * 200 ^ 7 * sgNorm f' g') := by grind
        have heq2 : 2 ^ r * 149 ^ (2 * r) * (16 * 200 ^ 7 * sgNorm f' g') =
            200 ^ 7 * (16 * 2 ^ r * sgNorm f' g') * 149 ^ (2 * r) := by grind
        have heq3 : 16 * 149 ^ 7 * sgNorm f g * 149 ^ (2 * r) =
            16 * (149 ^ 7 * 149 ^ (2 * r) * sgNorm f g) := by grind
        omega
      exact Int.le_of_mul_le_mul_left hcomb (by decide)

/-! ## 3. Excursion Induction & All-20-Round Limb Bounds -/

private def ExcursionInv (f0 g0 : Int) (k : Nat) (dk fk gk : Int) : Prop :=
  ∃ t ft gt : Int, ∃ tn : Nat, t = tn ∧ tn ≤ k ∧
    200 ^ tn * sgNorm ft gt ≤ 149 ^ tn * sgNorm f0 g0 ∧
    ( (dk = 1 + 2 * ((k - tn : Nat) : Int) ∧ fk = ft ∧ 2 ^ (k - tn) * gk = gt) ∨
      (∃ m r : Nat, ∃ c : Int, 1 ≤ m ∧ r < m ∧ k = tn + m + 1 + r ∧
        0 ≤ c ∧ c < 2 ^ r ∧
        dk = 1 - 2 * ((m - r : Nat) : Int) ∧
        2 ^ m * fk = gt ∧
        2 ^ (m + r + 1) * gk = (2 * c + 1) * gt - 2 ^ m * ft) )

private theorem divstep2Iter_excursion (f0 g0 : Int) (hf0 : f0 % 2 = 1) :
    ∀ k : Nat, let (dk, fk, gk, _) := divstep2Iter k 1 f0 g0
      ExcursionInv f0 g0 k dk fk gk := by
  intro k
  induction k with
  | zero =>
    dsimp only [divstep2Iter]
    refine ⟨0, f0, g0, 0, rfl, Nat.le_refl 0, by simp, Or.inl ⟨by simp, rfl, by simp⟩⟩
  | succ k ih =>
    have hpr := divstep2Iter_props k 1 f0 g0 rfl hf0
    rcases hk : divstep2Iter k 1 f0 g0 with ⟨dk, fk, gk, mk⟩
    simp only [hk] at ih hpr
    rcases ih with ⟨t, ft, gt, tn, hteq, htnle, hnorm, hcases⟩
    simp only [divstep2Iter, hk]
    rcases hcases with ⟨hdk, hfk, hgk⟩ | ⟨m, r, c, hm1, hrm, hkEq, hc0, hcM, hdk, hfk, hgk⟩
    · -- Case 1: `dk = 1 + 2*(k - tn) > 0`
      have hdkpos : 0 < dk := by omega
      by_cases hgodd : gk % 2 = 1
      · have hcond : 0 < dk ∧ gk % 2 = 1 := ⟨hdkpos, hgodd⟩
        rw [divstep2Spec, ite_eq_left_of_eq_true _ _ (eq_true hcond)]; dsimp only
        have hdiv : 2 * ((gk - fk) / 2) = gk - fk := by
          have hfk_odd := hpr.2.2.1; omega
        by_cases hkt : k = tn
        · -- `m = 0`: 1-step return to `d = 1`
          subst hkt
          simp only [Nat.sub_self, Int.pow_zero, Int.one_mul] at hgk hdk
          have hnorm' : 200 ^ (k + 1) * sgNorm gk ((gk - fk) / 2) ≤
              149 ^ (k + 1) * sgNorm f0 g0 := by
            have hstep := sgNorm_excursion_m0 (f := ft) (g := gt) (f' := gk)
              (g' := (gk - fk) / 2) hgk (by rw [← hgk, ← hfk]; exact hdiv)
            have hmul1 := Int.mul_le_mul_of_nonneg_left hstep
              (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 200) k))
            have hmul2 := Int.mul_le_mul_of_nonneg_left hnorm (by decide : (0 : Int) ≤ 149)
            rw [Int.pow_succ, Int.pow_succ]
            have e1 : 200 ^ k * 200 * sgNorm gk ((gk - fk) / 2) =
                200 ^ k * (200 * sgNorm gk ((gk - fk) / 2)) := by grind
            have e2 : 200 ^ k * (149 * sgNorm ft gt) = 149 * (200 ^ k * sgNorm ft gt) := by grind
            have e3 : 149 * (149 ^ k * sgNorm f0 g0) = 149 ^ k * 149 * sgNorm f0 g0 := by grind
            omega
          refine ⟨k + 1, gk, (gk - fk) / 2, k + 1, rfl, Nat.le_refl _, hnorm',
            Or.inl ⟨by omega, rfl, by simp⟩⟩
        · -- `m = k - tn ≥ 1`: enter Case 2 with `r = 0, c = 0`
          refine ⟨t, ft, gt, tn, hteq, by omega, hnorm, Or.inr ⟨k - tn, 0, 0, by omega, by omega,
            by omega, by omega, by decide, by omega, hgk, ?_⟩⟩
          have hpow : (2 : Int) ^ (k - tn + 0 + 1) = 2 ^ (k - tn) * 2 := by
            rw [Nat.add_zero, Int.pow_succ]
          rw [hpow, Int.mul_assoc, hdiv]
          have : (2 : Int) ^ (k - tn) * (gk - fk) = 2 ^ (k - tn) * gk - 2 ^ (k - tn) * fk := by
            grind
          rw [this, hgk, hfk]; grind
      · -- `gk` even: stay in Case 1
        have hge : gk % 2 = 0 := by omega
        have hcond : ¬ (0 < dk ∧ gk % 2 = 1) := by omega
        rw [divstep2Spec, ite_eq_right_of_eq_false _ _ (eq_false hcond)]; dsimp only
        rw [hge, Int.zero_mul, Int.add_zero]
        have hdiv : 2 * (gk / 2) = gk := by omega
        refine ⟨t, ft, gt, tn, hteq, by omega, hnorm, Or.inl ⟨by omega, hfk, ?_⟩⟩
        rw [show k + 1 - tn = (k - tn) + 1 by omega, Int.pow_succ, Int.mul_assoc, hdiv, hgk]
    · -- Case 2: `dk = 1 - 2*(m - r) < 0`
      have hcond : ¬ (0 < dk ∧ gk % 2 = 1) := by omega
      rw [divstep2Spec, ite_eq_right_of_eq_false _ _ (eq_false hcond)]; dsimp only
      let b : Int := gk % 2
      have hb01 : b = 0 ∨ b = 1 := by dsimp only [b]; omega
      have hdiv : 2 * ((gk + b * fk) / 2) = gk + b * fk := by
        have hfk_odd := hpr.2.2.1
        rcases hb01 with hb | hb
        · have hge : gk % 2 = 0 := by dsimp only [b] at hb; exact hb
          rw [hb, Int.zero_mul, Int.add_zero]; omega
        · have hgo : gk % 2 = 1 := by dsimp only [b] at hb; exact hb
          rw [hb, Int.one_mul]; omega
      let c' : Int := c + b * 2 ^ r
      have hc'0 : 0 ≤ c' := by
        dsimp only [c']; rcases hb01 with hb | hb
        · rw [hb]; omega
        · rw [hb, Int.one_mul]; have := int_pow_pos (by decide : (0 : Int) < 2) r; omega
      have hc'M : c' < 2 ^ (r + 1) := by
        dsimp only [c']; rw [Int.pow_succ]; rcases hb01 with hb | hb <;> rw [hb] <;> omega
      have hgk' : 2 ^ (m + (r + 1) + 1) * ((gk + b * fk) / 2) =
          (2 * c' + 1) * gt - 2 ^ m * ft := by
        have hp1 : (2 : Int) ^ (m + (r + 1) + 1) = 2 ^ (m + r + 1) * 2 := by
          rw [show m + (r + 1) + 1 = (m + r + 1) + 1 by omega, Int.pow_succ]
        have hp2 : (2 : Int) ^ (m + r + 1) = 2 ^ (r + 1) * 2 ^ m := by
          rw [← Int.pow_add]; congr 1; omega
        rw [hp1, Int.mul_assoc, hdiv]
        have hdist : (2 : Int) ^ (m + r + 1) * (gk + b * fk) =
            2 ^ (m + r + 1) * gk + b * 2 ^ (r + 1) * (2 ^ m * fk) := by rw [hp2]; grind
        rw [hdist, hgk, hfk]
        have hp3 : (2 : Int) ^ (r + 1) = 2 * 2 ^ r := by rw [Int.pow_succ]; grind
        dsimp only [c']; rw [hp3]; grind
      by_cases hdone : r + 1 < m
      · refine ⟨t, ft, gt, tn, hteq, by omega, hnorm, Or.inr ⟨m, r + 1, c', hm1, hdone,
          by omega, hc'0, hc'M, by omega, hfk, hgk'⟩⟩
      · have hrmEq : r + 1 = m := by omega
        rw [hrmEq, show m + m + 1 = 2 * m + 1 by omega] at hgk'
        rw [hrmEq] at hc'M
        have hstep := sgNorm_excursion_pos hm1 hc'0 hc'M hfk hgk'
        have hk1 : k + 1 = tn + (2 * m + 1) := by omega
        have hnorm' : 200 ^ (k + 1) * sgNorm fk ((gk + b * fk) / 2) ≤
            149 ^ (k + 1) * sgNorm f0 g0 := by
          rw [hk1, Int.pow_add 200 tn, Int.pow_add 149 tn]
          have h1 := Int.mul_le_mul_of_nonneg_left hstep
            (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 200) tn))
          have h2 := Int.mul_le_mul_of_nonneg_left hnorm
            (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 149) (2 * m + 1)))
          have e1 : 200 ^ tn * 200 ^ (2 * m + 1) * sgNorm fk ((gk + b * fk) / 2) =
              200 ^ tn * (200 ^ (2 * m + 1) * sgNorm fk ((gk + b * fk) / 2)) := by grind
          have e2 : 200 ^ tn * (149 ^ (2 * m + 1) * sgNorm ft gt) =
              149 ^ (2 * m + 1) * (200 ^ tn * sgNorm ft gt) := by grind
          have e3 : 149 ^ (2 * m + 1) * (149 ^ tn * sgNorm f0 g0) =
              149 ^ tn * 149 ^ (2 * m + 1) * sgNorm f0 g0 := by grind
          rw [e1, ← e3]; rw [e2] at h1; exact Int.le_trans h1 h2
        have hmr1 : m - r = 1 := by omega
        rw [hmr1] at hdk
        refine ⟨k + 1, fk, (gk + b * fk) / 2, k + 1, rfl, Nat.le_refl _, hnorm',
          Or.inl ⟨by simp only [Nat.sub_self, Int.ofNat_zero]; omega, rfl,
            by simp only [Nat.sub_self, Int.pow_zero, Int.one_mul]; rfl⟩⟩

private theorem pow_int_mono_ratio {a b : Int} (ha : 0 < a) (hab : a ≤ b) :
    ∀ {n m : Nat}, n ≤ m → a ^ m * b ^ n ≤ b ^ m * a ^ n := by
  intro n m hnm
  induction hnm with
  | refl => exact Int.le_of_eq (Int.mul_comm _ _)
  | @step m' _ ih =>
    rw [Int.pow_succ, Int.pow_succ]
    have h1 := Int.mul_le_mul_of_nonneg_right ih (Int.le_of_lt ha)
    have h2 := Int.mul_le_mul_of_nonneg_left hab
      (Int.mul_nonneg (Int.le_of_lt (int_pow_pos (by omega : 0 < b) m'))
        (Int.le_of_lt (int_pow_pos ha n)))
    have e1 : a ^ m' * a * b ^ n = a ^ m' * b ^ n * a := by grind
    have e2 : b ^ m' * b * a ^ n = b ^ m' * a ^ n * b := by grind
    rw [e1, e2]
    exact Int.le_trans h1 h2

private theorem int_pow2_mono {a b : Nat} (h : a ≤ b) : (2 : Int) ^ a ≤ 2 ^ b := by
  induction h with
  | refl => exact Int.le_refl _
  | @step m _ ih => rw [Int.pow_succ]; have := int_pow_pos (by decide : (0 : Int) < 2) m; omega


/-- Pure `Nat` threshold certificate (kernel-checked in <0.5s via GMP). -/
private noncomputable def checkThresholdNat (k lim t0 : Nat) : Bool :=
  let Fnum := 69 * 1010
  let Fden := 46049
  let Gnum := 164 * 1010
  let Gden := 148745
  let L := 2 ^ lim
  let c1 := decide (Fnum * 149 ^ t0 * 2 ^ 255 < L * Fden * 200 ^ t0)
  let tm := t0 - 1
  let c2 := decide (k ≥ 255) &&
    decide (Gnum * 149 ^ tm < 2 ^ (k - 255) * Gden * 100 ^ tm)
  let D := Fden * Gden * 20000 ^ tm * 2 ^ k
  let T1 := Fnum * Gnum * 22201 ^ tm * 2 ^ 510
  let c3 := decide (T1 < L * D) &&
    let rem := L * D - T1
    decide (Fden * Fden * Gnum * Gnum * 22201 ^ tm * 20000 ^ tm * 2 ^ (510 + k) < rem * rem)
  decide (0 < t0) && c1 && c2 && c3

set_option exponentiation.threshold 1000 in
private theorem thresholds_ok :
    checkThresholdNat 300 223 77 = true ∧
    checkThresholdNat 360 191 153 = true ∧
    checkThresholdNat 420 159 228 = true := by
  decide +kernel

private theorem int_lt_of_mul_pos {c a b : Int} (hc : 0 < c) (h : c * a < c * b) : a < b := by
  by_cases hab : b ≤ a
  · have := Int.mul_le_mul_of_nonneg_left hab (Int.le_of_lt hc); omega
  · omega

private theorem divstep2_backward_step {d f g : Int} (hf : f % 2 = 1) :
    let (_, f', g') := divstep2Spec d f g
    iabs f + iabs g ≤ 2 * (iabs f' + iabs g') := by
  dsimp only [divstep2Spec]
  by_cases h : 0 < d ∧ g % 2 = 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; dsimp only; unfold iabs; omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; dsimp only
    by_cases hg : g % 2 = 1
    · rw [hg, Int.one_mul]; unfold iabs; omega
    · have hg0 : g % 2 = 0 := by omega
      rw [hg0, Int.zero_mul, Int.add_zero]; unfold iabs; omega

private theorem divstep2_backward_iter (n : Nat) (d f g : Int) (hd : d % 2 = 1) (hf : f % 2 = 1) :
    let (_, fn, gn, _) := divstep2Iter n d f g
    iabs f + iabs g ≤ 2 ^ n * (iabs fn + iabs gn) := by
  induction n with
  | zero => simp [divstep2Iter]
  | succ k ih =>
    have hpr := divstep2Iter_props k d f g hd hf
    rcases hk : divstep2Iter k d f g with ⟨dk, fk, gk, mk⟩
    simp only [hk] at ih hpr
    have hst := @divstep2_backward_step dk fk gk hpr.2.2.1
    simp only [divstep2Iter, hk]
    rcases hsp : divstep2Spec dk fk gk with ⟨d', f', g'⟩
    simp only [hsp] at hst ⊢
    have hmul :=
      Int.mul_le_mul_of_nonneg_left hst (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 2) k))
    have e1 : (2 : Int) ^ k * (2 * (iabs f' + iabs g')) = 2 ^ (k + 1) * (iabs f' + iabs g') := by
      rw [Int.pow_succ]; grind
    rw [e1] at hmul
    exact Int.le_trans ih hmul

/-- Helper: `tn ≥ t0` case of threshold bound (zero `omega` on large powers). -/
private theorem sg_threshold_ge {ft gt : Int} {tn t0 lim : Nat}
    (hge : t0 ≤ tn)
    (hftB : 46049 * 200 ^ tn * iabs ft ≤ 69 * 1010 * 149 ^ tn * 2 ^ 255)
    (hgtB : 148745 * 200 ^ tn * iabs gt ≤ 164 * 1010 * 149 ^ tn * 2 ^ 255)
    (hc1 : (69 * 1010 : Int) * 149 ^ t0 * 2 ^ 255 < 2 ^ lim * 46049 * 200 ^ t0) :
    iabs ft < 2 ^ lim ∧ iabs gt < 2 ^ lim := by
  have hrat := pow_int_mono_ratio (by decide : (0 : Int) < 149) (by decide : (149 : Int) ≤ 200) hge
  have hpos : (0 : Int) < 46049 * 200 ^ tn * 200 ^ t0 :=
    Int.mul_pos (Int.mul_pos (by decide) (int_pow_pos (by decide) tn)) (int_pow_pos (by decide) t0)
  have hStep : ∀ x : Int, 46049 * 200 ^ tn * x ≤ 69 * 1010 * 149 ^ tn * 2 ^ 255 → x < 2 ^ lim := by
    intro x hx
    have hp1 :=
      Int.mul_le_mul_of_nonneg_right hx (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) <
      200) t0))
    have hp2 := Int.mul_le_mul_of_nonneg_left hrat
      (Int.mul_nonneg (by decide : (0 : Int) ≤
        69 * 1010) (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 2) 255)))
    have hp3 := Int.mul_lt_mul_of_pos_right hc1 (int_pow_pos (by decide : (0 : Int) < 200) tn)
    have h1 : 46049 * 200 ^ tn * 200 ^ t0 * x ≤
      (69 * 1010 : Int) * 2 ^ 255 * (149 ^ tn * 200 ^ t0) := by
      have e1 : (46049 : Int) * 200 ^ tn * x * 200 ^ t0 = 46049 * 200 ^ tn * 200 ^ t0 * x := by
        grind
      have e2 : ∀ P : Int, (69 * 1010 : Int) * 149 ^ tn * P * 200 ^ t0 =
          69 * 1010 * P * (149 ^ tn * 200 ^ t0) := fun _ => by grind
      rw [← e1, ← e2 (2 ^ 255)]; exact hp1
    have h2 : (69 * 1010 : Int) * 2 ^ 255 * (200 ^ tn * 149 ^ t0) <
        46049 * 200 ^ tn * 200 ^ t0 * 2 ^ lim := by
      have e3 : ∀ P : Int, (69 * 1010 : Int) * P * (200 ^ tn * 149 ^ t0) =
          69 * 1010 * 149 ^ t0 * P * 200 ^ tn := fun _ => by grind
      have e4 : (2 : Int) ^ lim * 46049 * 200 ^ t0 * 200 ^ tn =
          46049 * 200 ^ tn * 200 ^ t0 * 2 ^ lim := by grind
      rw [e3 (2 ^ 255), ← e4]; exact hp3
    exact int_lt_of_mul_pos hpos (Int.lt_of_le_of_lt (Int.le_trans h1 hp2) h2)
  have hgtB' : 46049 * 200 ^ tn * iabs gt ≤ 69 * 1010 * 149 ^ tn * 2 ^ 255 := by
    have hfg : (164 * 46049 : Int) ≤ 69 * 148745 := by decide
    have h1 := Int.mul_le_mul_of_nonneg_left hgtB (by decide : (0 : Int) ≤ 46049)
    have h2 := Int.mul_le_mul_of_nonneg_right hfg
      (Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 1010)
        (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 2) 255)))
        (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 149) tn)))
    have h3 : 148745 * (46049 * 200 ^ tn * iabs gt) ≤
        148745 * (69 * 1010 * 149 ^ tn * 2 ^ 255) := by
      have e1 : 148745 * (46049 * 200 ^ tn * iabs gt) = 46049 * (148745 * 200 ^ tn * iabs gt) := by
        grind
      have e2 : ∀ P : Int, (46049 : Int) * (164 * 1010 * 149 ^ tn * P) =
          164 * 46049 * (1010 * P * 149 ^ tn) := fun _ => by grind
      have e3 : ∀ P : Int, (69 * 148745 : Int) * (1010 * P * 149 ^ tn) =
          148745 * (69 * 1010 * 149 ^ tn * P) := fun _ => by grind
      rw [e1]; rw [e2 (2 ^ 255)] at h1; rw [e3 (2 ^ 255)] at h2; exact Int.le_trans h1 h2
    exact Int.le_of_mul_le_mul_left h3 (by decide)
  exact ⟨hStep (iabs ft) hftB, hStep (iabs gt) hgtB'⟩

private theorem pow200_sq (n : Nat) : (200 : Int) ^ n * 200 ^ n = 2 ^ n * 20000 ^ n := by
  induction n with
  | zero => simp
  | succ j ih =>
    rw [Int.pow_succ 200, Int.pow_succ 2, Int.pow_succ 20000]
    have : (200 : Int) ^ j * 200 * (200 ^ j * 200) = 40000 * (200 ^ j * 200 ^ j) := by grind
    rw [this, ih]; grind

private theorem pow149_sq (n : Nat) : (149 : Int) ^ n * 149 ^ n = 22201 ^ n := by
  induction n with
  | zero => simp
  | succ j ih =>
    rw [Int.pow_succ 149, Int.pow_succ 22201]
    have : (149 : Int) ^ j * 149 * (149 ^ j * 149) = 22201 * (149 ^ j * 149 ^ j) := by grind
    rw [this, ih]; grind

private theorem pow200_split (n : Nat) : (200 : Int) ^ n = 2 ^ n * 100 ^ n := by
  induction n with
  | zero => simp
  | succ j ih => rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, ih]; grind

/-- Helper: `tn ≤ t0 - 1` Case 1 contradiction (zero `omega` on large powers). -/
private theorem sg_threshold_lt_case1 {gt gk : Int} {k k0 tn t0 : Nat}
    (hk0 : k0 ≤ k) (hk255 : 255 ≤ k0) (htnle : tn ≤ k) (htm : tn ≤ t0 - 1)
    (hgz : gk ≠ 0) (hgk : 2 ^ (k - tn) * gk = gt)
    (hgtB : 148745 * 200 ^ tn * iabs gt ≤ 164 * 1010 * 149 ^ tn * 2 ^ 255)
    (hc2 : (164 * 1010 : Int) * 149 ^ (t0 - 1) < 2 ^ (k0 - 255) * 148745 * 100 ^ (t0 - 1)) :
    False := by
  have hgtge : 2 ^ (k - tn) ≤ iabs gt := by
    have h1 : 1 ≤ iabs gk := by unfold iabs; omega
    have h2 :=
      Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) <
      2) (k - tn)))
    rw [Int.mul_one, ← iabs_mul_nonneg (Int.le_of_lt (int_pow_pos (by decide) (k - tn))), hgk] at h2
    exact h2
  have hpow2 : (2 : Int) ^ (k - tn) * 200 ^ tn = 2 ^ k * 100 ^ tn := by
    have hktn : (2 : Int) ^ (k - tn) * 2 ^ tn = 2 ^ k := by
      rw [← Int.pow_add, Nat.sub_add_cancel htnle]
    rw [pow200_split, ← Int.mul_assoc, hktn]
  have hge1 : (148745 : Int) * 2 ^ k * 100 ^ tn ≤ 164 * 1010 * 149 ^ tn * 2 ^ 255 := by
    have h1 := Int.mul_le_mul_of_nonneg_left hgtge
      (Int.mul_nonneg (by decide : (0 : Int) ≤
        148745) (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 200) tn)))
    have e1 : (148745 : Int) * 200 ^ tn * 2 ^ (k - tn) = 148745 * (2 ^ (k - tn) * 200 ^ tn) := by
      grind
    rw [e1, hpow2] at h1
    have e2 : (148745 : Int) * (2 ^ k * 100 ^ tn) = 148745 * 2 ^ k * 100 ^ tn := by grind
    rw [e2] at h1
    exact Int.le_trans h1 hgtB
  have hpowk : (2 : Int) ^ (k0 - 255) * 2 ^ 255 ≤ 2 ^ k := by
    rw [← Int.pow_add, Nat.sub_add_cancel hk255]; exact int_pow2_mono hk0
  have hrat := pow_int_mono_ratio (by decide : (0 : Int) < 100) (by decide : (100 : Int) ≤ 149) htm
  have hA : (148745 : Int) * 2 ^ k * 100 ^ tn * 100 ^ (t0 - 1) ≤
      164 * 1010 * 2 ^ 255 * (100 ^ (t0 - 1) * 149 ^ tn) := by
    have h1 := Int.mul_le_mul_of_nonneg_right hge1
      (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 100) (t0 - 1)))
    have e1 : (164 * 1010 : Int) * 149 ^ tn * 2 ^ 255 * 100 ^ (t0 - 1) =
        164 * 1010 * 2 ^ 255 * (100 ^ (t0 - 1) * 149 ^ tn) := by grind
    rwa [e1] at h1
  have hB := Int.mul_le_mul_of_nonneg_left hrat
    (Int.mul_nonneg (by decide : (0 : Int) ≤
      164 * 1010) (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 2) 255)))
  have hC := Int.mul_lt_mul_of_pos_right hc2
    (Int.mul_pos (int_pow_pos (by decide : (0 : Int) < 2) 255) (int_pow_pos (by decide : (0 : Int) <
      100) tn))
  have hD := Int.mul_le_mul_of_nonneg_left hpowk
    (Int.mul_nonneg (by decide : (0 : Int) ≤ 148745)
      (Int.mul_nonneg (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 100) tn))
        (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 100) (t0 - 1)))))
  have hBC : (164 * 1010 : Int) * 2 ^ 255 * (100 ^ (t0 - 1) * 149 ^ tn) <
      148745 * 2 ^ k * 100 ^ tn * 100 ^ (t0 - 1) := by
    have e2 : (164 * 1010 : Int) * 2 ^ 255 * (149 ^ (t0 - 1) * 100 ^ tn) =
        164 * 1010 * 149 ^ (t0 - 1) * (2 ^ 255 * 100 ^ tn) := by grind
    have e3 : (2 : Int) ^ (k0 - 255) * 148745 * 100 ^ (t0 - 1) * (2 ^ 255 * 100 ^ tn) =
        148745 * (100 ^ tn * 100 ^ (t0 - 1)) * (2 ^ (k0 - 255) * 2 ^ 255) := by grind
    have e4 : (148745 : Int) * (100 ^ tn * 100 ^ (t0 - 1)) * 2 ^ k =
        148745 * 2 ^ k * 100 ^ tn * 100 ^ (t0 - 1) := by grind
    rw [e2] at hB; rw [e3] at hC; rw [e4] at hD
    exact Int.lt_of_le_of_lt hB (Int.lt_of_lt_of_le hC hD)
  exact Int.lt_irrefl _ (Int.lt_of_le_of_lt hA hBC)

/-- Helper: `tn ≤ t0 - 1` Case 2 bound (zero `omega` on large powers). -/
private theorem sg_threshold_lt_case2 {ft gt fk gk c : Int} {k k0 tn t0 lim m r : Nat}
    (hk0 : k0 ≤ k) (htnle : tn ≤ k) (htm : tn ≤ t0 - 1) (hrm : r < m)
    (hkEq : k = tn + m + 1 + r) (hc0 : 0 ≤ c) (hcM : c < 2 ^ r) (hfkOdd : fk % 2 = 1)
    (hfk : 2 ^ m * fk = gt) (hgk : 2 ^ (m + r + 1) * gk = (2 * c + 1) * gt - 2 ^ m * ft)
    (hftB : 46049 * 200 ^ tn * iabs ft ≤ 69 * 1010 * 149 ^ tn * 2 ^ 255)
    (hgtB : 148745 * 200 ^ tn * iabs gt ≤ 164 * 1010 * 149 ^ tn * 2 ^ 255)
    (hremPos : 0 < (2 : Int) ^ lim * (46049 * 148745 * 20000 ^ (t0 - 1) * 2 ^ k0) -
      69 * 1010 * (164 * 1010) * 22201 ^ (t0 - 1) * 2 ^ 510)
    (hc3 : (46049 * 46049 : Int) * (164 * 1010) * (164 * 1010) * 22201 ^ (t0 - 1) *
      20000 ^ (t0 - 1) * 2 ^ (510 + k0) <
      ((2 : Int) ^ lim * (46049 * 148745 * 20000 ^ (t0 - 1) * 2 ^ k0) -
        69 * 1010 * (164 * 1010) * 22201 ^ (t0 - 1) * 2 ^ 510) *
      ((2 : Int) ^ lim * (46049 * 148745 * 20000 ^ (t0 - 1) * 2 ^ k0) -
        69 * 1010 * (164 * 1010) * 22201 ^ (t0 - 1) * 2 ^ 510)) :
    iabs fk < 2 ^ lim ∧ iabs gk < 2 ^ lim := by
  let D0 : Int := 46049 * 148745 * 20000 ^ (t0 - 1) * 2 ^ k0
  let T1 : Int := 69 * 1010 * (164 * 1010) * 22201 ^ (t0 - 1) * 2 ^ 510
  let rem : Int := 2 ^ lim * D0 - T1
  have hD0pos : 0 < D0 := Int.mul_pos (Int.mul_pos (by decide) (int_pow_pos (by decide) (t0 - 1)))
    (int_pow_pos (by decide) k0)
  have hT1pos : 0 < T1 := Int.mul_pos (Int.mul_pos (by decide) (int_pow_pos (by decide) (t0 - 1)))
    (int_pow_pos (by decide) 510)
  have h2m_ge : (2 : Int) ^ (k - tn) ≤ 2 ^ (2 * m) := int_pow2_mono (by omega)
  have h2k_ge : (2 : Int) ^ k0 ≤ 2 ^ k := int_pow2_mono hk0
  have hrat :=
    pow_int_mono_ratio (by decide : (0 : Int) < 20000) (by decide : (20000 : Int) ≤ 22201) htm
  have h510 : (2 : Int) ^ 255 * 2 ^ 255 = 2 ^ 510 := by rw [← Int.pow_add]
  have hgt_ge2m : 2 ^ m ≤ iabs gt := by
    have h1 : 1 ≤ iabs fk := by unfold iabs; omega
    have h2 :=
      Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 2) m))
    rw [Int.mul_one, ← iabs_mul_nonneg (Int.le_of_lt (int_pow_pos (by decide) m)), hfk] at h2
    exact h2
  have hfkSq : 148745 * 148745 * 20000 ^ tn * 2 ^ k * (iabs fk * iabs fk) ≤
      164 * 1010 * (164 * 1010) * 22201 ^ tn * 2 ^ 510 := by
    have hgtSq := Int.mul_le_mul hgtB hgtB
      (Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 148745)
        (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 200) tn))) (iabs_nonneg gt))
      (Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 164 * 1010)
        (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 149) tn)))
        (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 2) 255)))
    have hgtF : iabs gt * iabs gt = 2 ^ (2 * m) * (iabs fk * iabs fk) := by
      have h1 : iabs gt = 2 ^ m * iabs fk := by
        rw [← iabs_mul_nonneg (Int.le_of_lt (int_pow_pos (by decide) m)), hfk]
      rw [h1, show 2 * m = m + m by omega, Int.pow_add]; grind
    have hlo := Int.mul_le_mul_of_nonneg_left
      (Int.mul_le_mul_of_nonneg_right h2m_ge (Int.mul_nonneg (iabs_nonneg fk) (iabs_nonneg fk)))
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 148745 * 148745)
        (Int.mul_nonneg (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 200) tn))
          (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 200) tn))))
    have hktn : (2 : Int) ^ (k - tn) * 2 ^ tn = 2 ^ k := by
      rw [← Int.pow_add, Nat.sub_add_cancel htnle]
    have eL : 148745 * 200 ^ tn * iabs gt * (148745 * 200 ^ tn * iabs gt) =
        148745 * 148745 * (200 ^ tn * 200 ^ tn) * (2 ^ (2 * m) * (iabs fk * iabs fk)) := by
      have h0 : (148745 : Int) * 200 ^ tn * iabs gt * (148745 * 200 ^ tn * iabs gt) =
          148745 * 148745 * (200 ^ tn * 200 ^ tn) * (iabs gt * iabs gt) := by grind
      rw [h0, hgtF]
    have eL2 : 148745 * 148745 * (200 ^ tn * 200 ^ tn) * (2 ^ (k - tn) * (iabs fk * iabs fk)) =
        148745 * 148745 * 20000 ^ tn * 2 ^ k * (iabs fk * iabs fk) := by
      rw [pow200_sq]
      have h1 : (2 : Int) ^ tn * 20000 ^ tn * 2 ^ (k - tn) = 20000 ^ tn * 2 ^ k := by
        rw [← hktn]; grind
      have h2 : 148745 * 148745 * (2 ^ tn * 20000 ^ tn) * (2 ^ (k - tn) * (iabs fk * iabs fk)) =
          148745 * 148745 * (2 ^ tn * 20000 ^ tn * 2 ^ (k - tn)) * (iabs fk * iabs fk) := by grind
      rw [h2, h1]; grind
    have eR : (164 * 1010 : Int) * 149 ^ tn * 2 ^ 255 * (164 * 1010 * 149 ^ tn * 2 ^ 255) =
        164 * 1010 * (164 * 1010) * 22201 ^ tn * 2 ^ 510 := by
      rw [← pow149_sq, ← h510]; grind
    rw [eL2] at hlo; rw [eL, eR] at hgtSq
    exact Int.le_trans hlo hgtSq
  have hfkRem : D0 * iabs fk < rem := by
    have h1 := Int.mul_le_mul_of_nonneg_left hfkSq
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 46049 * 46049)
        (Int.mul_nonneg (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 20000) (t0 - 1)))
          (Int.mul_nonneg (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 20000) (t0 - 1)))
            (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 2) k0)))))
    have h2 := Int.mul_le_mul_of_nonneg_right h2k_ge
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 46049 * 46049 * (148745 * 148745))
        (Int.mul_nonneg (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 20000) tn))
          (Int.mul_nonneg (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 20000) (t0 - 1)))
            (Int.mul_nonneg (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 20000) (t0 - 1)))
              (Int.mul_nonneg (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 2) k0))
                (Int.mul_nonneg (iabs_nonneg fk) (iabs_nonneg fk)))))))
    have h3 := Int.mul_le_mul_of_nonneg_left hrat
      (Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤
        46049 * 46049 * (164 * 1010 * (164 * 1010)))
        (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 2) 510)))
        (Int.mul_nonneg (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 20000) (t0 - 1)))
          (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 2) k0))))
    have h4 := Int.mul_lt_mul_of_pos_right hc3 (int_pow_pos (by decide : (0 : Int) < 20000) tn)
    have h510k : (2 : Int) ^ (510 + k0) = 2 ^ 510 * 2 ^ k0 := Int.pow_add 2 510 k0
    have e1 : (20000 : Int) ^ tn * (D0 * iabs fk * (D0 * iabs fk)) =
        2 ^ k0 * (46049 * 46049 * (148745 * 148745) * (20000 ^ tn * (20000 ^ (t0 - 1) *
          (20000 ^ (t0 - 1) * (2 ^ k0 * (iabs fk * iabs fk)))))) := by dsimp only [D0]; grind
    have e2 : (2 : Int) ^ k * (46049 * 46049 * (148745 * 148745) * (20000 ^ tn * (20000 ^ (t0 - 1) *
          (20000 ^ (t0 - 1) * (2 ^ k0 * (iabs fk * iabs fk)))))) =
        46049 * 46049 * (20000 ^ (t0 - 1) * (20000 ^ (t0 - 1) * 2 ^ k0)) *
          (148745 * 148745 * 20000 ^ tn * 2 ^ k * (iabs fk * iabs fk)) := by grind
    have e3 : (46049 * 46049 : Int) * (20000 ^ (t0 - 1) * (20000 ^ (t0 - 1) * 2 ^ k0)) *
          (164 * 1010 * (164 * 1010) * 22201 ^ tn * 2 ^ 510) =
        46049 * 46049 * (164 * 1010 * (164 * 1010)) * 2 ^ 510 * (20000 ^ (t0 - 1) * 2 ^ k0) *
          (20000 ^ (t0 - 1) * 22201 ^ tn) := by grind
    have e4 : (46049 * 46049 : Int) * (164 * 1010 * (164 * 1010)) * 2 ^ 510 * (20000 ^ (t0 -
      1) * 2 ^ k0) *
          (22201 ^ (t0 - 1) * 20000 ^ tn) =
        46049 * 46049 * (164 * 1010) * (164 * 1010) * 22201 ^ (t0 - 1) * 20000 ^ (t0 - 1) *
          2 ^ (510 + k0) * 20000 ^ tn := by rw [h510k]; grind
    have e5 : rem * rem * 20000 ^ tn = 20000 ^ tn * (rem * rem) := by grind
    rw [← e1, e2] at h2; rw [e3] at h1; rw [e4] at h3; dsimp only [rem] at e5; rw [e5] at h4
    have hsqLt := int_lt_of_mul_pos (int_pow_pos (by decide : (0 : Int) < 20000) tn)
      (Int.lt_of_le_of_lt (Int.le_trans h2 (Int.le_trans h1 h3)) h4)
    by_cases hbad : rem ≤ D0 * iabs fk
    · have hge := Int.mul_le_mul hbad hbad (Int.le_of_lt hremPos)
        (Int.mul_nonneg (Int.le_of_lt hD0pos) (iabs_nonneg fk))
      exact False.elim (Int.lt_irrefl _ (Int.lt_of_lt_of_le hsqLt hge))
    · exact Int.not_le.mp hbad
  have hfkLt : iabs fk < 2 ^ lim := by
    have h1 : rem < D0 * 2 ^ lim := by
      have : rem + T1 = D0 * 2 ^ lim := by dsimp only [rem]; grind
      rw [← this]; exact Int.lt_add_of_pos_right rem hT1pos
    exact int_lt_of_mul_pos hD0pos (Int.lt_trans hfkRem h1)
  have hftDiv : 46049 * 148745 * 20000 ^ tn * 2 ^ k * iabs ft ≤
      69 * 1010 * (164 * 1010) * 22201 ^ tn * 2 ^ 510 * 2 ^ (r + 1) := by
    have hfg := Int.mul_le_mul hftB hgtB
      (Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 148745)
        (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 200) tn))) (iabs_nonneg gt))
      (Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 69 * 1010)
        (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 149) tn)))
        (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 2) 255)))
    have hlo := Int.mul_le_mul_of_nonneg_left hgt_ge2m
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 46049 * 148745)
        (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) <
          200) tn))
          (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 200) tn))) (iabs_nonneg ft)))
    have hmulR := Int.mul_le_mul_of_nonneg_right (Int.le_trans hlo (by
      have e : 46049 * 148745 * (200 ^ tn * 200 ^ tn * iabs ft) * iabs gt =
          46049 * 200 ^ tn * iabs ft * (148745 * 200 ^ tn * iabs gt) := by grind
      rw [e]; exact hfg)) (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 2) (r + 1)))
    have hkpow : (2 : Int) ^ tn * 2 ^ m * 2 ^ (r + 1) = 2 ^ k := by
      rw [← Int.pow_add, ← Int.pow_add]; congr 1; omega
    have eL : (46049 * 148745 : Int) * (200 ^ tn * 200 ^ tn * iabs ft) * 2 ^ m * 2 ^ (r + 1) =
        46049 * 148745 * 20000 ^ tn * 2 ^ k * iabs ft := by
      rw [pow200_sq]
      have h1 : (2 : Int) ^ tn * 20000 ^ tn * iabs ft * 2 ^ m * 2 ^ (r + 1) =
          20000 ^ tn * 2 ^ k * iabs ft := by rw [← hkpow]; grind
      have e' : (46049 * 148745 : Int) * (2 ^ tn * 20000 ^ tn * iabs ft) * 2 ^ m * 2 ^ (r + 1) =
          46049 * 148745 * (2 ^ tn * 20000 ^ tn * iabs ft * 2 ^ m * 2 ^ (r + 1)) := by grind
      rw [e', h1]; grind
    have eR : (69 * 1010 : Int) * 149 ^ tn * 2 ^ 255 * (164 * 1010 * 149 ^ tn * 2 ^ 255) * 2 ^ (r +
      1) =
        69 * 1010 * (164 * 1010) * 22201 ^ tn * 2 ^ 510 * 2 ^ (r + 1) := by
      rw [← pow149_sq, ← h510]; grind
    rwa [eL, eR] at hmulR
  have hftT1 : D0 * iabs ft ≤ T1 * 2 ^ (r + 1) := by
    have h1 := Int.mul_le_mul_of_nonneg_right hftDiv
      (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 20000) (t0 - 1)))
    have h2 := Int.mul_le_mul_of_nonneg_right h2k_ge
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 46049 * 148745)
        (Int.mul_nonneg (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 20000) tn))
          (Int.mul_nonneg (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 20000) (t0 - 1)))
            (iabs_nonneg ft))))
    have h3 := Int.mul_le_mul_of_nonneg_left hrat
      (Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 69 * 1010 * (164 * 1010))
        (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 2) 510)))
        (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 2) (r + 1))))
    have e1 : (20000 : Int) ^ tn * (D0 * iabs ft) =
        2 ^ k0 * (46049 * 148745 * (20000 ^ tn * (20000 ^ (t0 - 1) * iabs ft))) := by
          dsimp only [D0]; grind
    have e2 : (2 : Int) ^ k * (46049 * 148745 * (20000 ^ tn * (20000 ^ (t0 - 1) * iabs ft))) =
        46049 * 148745 * 20000 ^ tn * 2 ^ k * iabs ft * 20000 ^ (t0 - 1) := by grind
    have e3 : (69 * 1010 : Int) * (164 * 1010) * 22201 ^ tn * 2 ^ 510 * 2 ^ (r +
      1) * 20000 ^ (t0 - 1) =
        69 * 1010 * (164 * 1010) * 2 ^ 510 * 2 ^ (r + 1) * (20000 ^ (t0 - 1) * 22201 ^ tn) := by
          grind
    have e4 : (69 * 1010 : Int) * (164 * 1010) * 2 ^ 510 * 2 ^ (r +
      1) * (22201 ^ (t0 - 1) * 20000 ^ tn) =
        20000 ^ tn * (T1 * 2 ^ (r + 1)) := by dsimp only [T1]; grind
    rw [← e1, e2] at h2; rw [e3] at h1; rw [e4] at h3
    exact Int.le_of_mul_le_mul_left (Int.le_trans h2 (Int.le_trans h1 h3))
      (int_pow_pos (by decide) tn)
  have hgkLt : iabs gk < 2 ^ lim := by
    have hpm : (0 : Int) < 2 ^ m := int_pow_pos (by decide) m
    have hpr1 : (0 : Int) < 2 ^ (r + 1) := int_pow_pos (by decide) (r + 1)
    have hdiv : 2 ^ (r + 1) * gk = (2 * c + 1) * fk - ft := by
      have hmul : 2 ^ m * (2 ^ (r + 1) * gk) = 2 ^ m * ((2 * c + 1) * fk - ft) := by
        have hp : (2 : Int) ^ (m + r + 1) = 2 ^ m * 2 ^ (r + 1) := by rw [← Int.pow_add]; congr 1
        rw [← Int.mul_assoc, ← hp, hgk]
        have : (2 : Int) ^ m * ((2 * c + 1) * fk - ft) = (2 * c + 1) * (2 ^ m * fk) - 2 ^ m * ft :=
          by grind
        rw [this, hfk]
      exact Int.eq_of_mul_eq_mul_left (by omega) hmul
    have h2c : 2 * c + 1 ≤ 2 ^ (r + 1) := by rw [Int.pow_succ]; omega
    have habs : 2 ^ (r + 1) * iabs gk ≤ 2 ^ (r + 1) * iabs fk + iabs ft := by
      rw [← iabs_mul_nonneg (Int.le_of_lt hpr1), hdiv]
      have htri := iabs_add_le ((2 * c + 1) * fk) (-ft)
      rw [iabs_mul_nonneg (by omega), iabs_neg] at htri
      have h1 := Int.mul_le_mul_of_nonneg_right h2c (iabs_nonneg fk)
      have : (2 * c + 1) * fk - ft = (2 * c + 1) * fk + -ft := by omega
      rw [this]; omega
    have hmulD := Int.mul_le_mul_of_nonneg_left habs (Int.le_of_lt hD0pos)
    have hmulF := Int.mul_lt_mul_of_pos_left hfkRem hpr1
    have hadd := Int.add_lt_add_of_lt_of_le hmulF hftT1
    have e1 : D0 * (2 ^ (r + 1) * iabs gk) = D0 * 2 ^ (r + 1) * iabs gk := by grind
    have e2 : D0 * (2 ^ (r + 1) * iabs fk + iabs ft) =
      2 ^ (r + 1) * (D0 * iabs fk) + D0 * iabs ft := by grind
    have e3 : 2 ^ (r + 1) * rem + T1 * 2 ^ (r + 1) = D0 * 2 ^ (r + 1) * 2 ^ lim := by
      dsimp only [rem]; grind
    rw [e1, e2] at hmulD; rw [e3] at hadd
    exact int_lt_of_mul_pos (Int.mul_pos hD0pos hpr1) (Int.lt_of_le_of_lt hmulD hadd)
  exact ⟨hfkLt, hgkLt⟩

private theorem checkThresholdNat_elim {k lim t0 : Nat} (h : checkThresholdNat k lim t0 = true) :
    0 < t0 ∧
    69 * 1010 * 149 ^ t0 * 2 ^ 255 < 2 ^ lim * 46049 * 200 ^ t0 ∧
    255 ≤ k ∧
    164 * 1010 * 149 ^ (t0 - 1) < 2 ^ (k - 255) * 148745 * 100 ^ (t0 - 1) ∧
    69 * 1010 * (164 * 1010) * 22201 ^ (t0 - 1) * 2 ^ 510 <
      2 ^ lim * (46049 * 148745 * 20000 ^ (t0 - 1) * 2 ^ k) ∧
    46049 * 46049 * (164 * 1010) * (164 * 1010) * 22201 ^ (t0 - 1) * 20000 ^ (t0 - 1) * 2 ^ (510 +
      k) <
      (2 ^ lim * (46049 * 148745 * 20000 ^ (t0 - 1) * 2 ^ k) -
        69 * 1010 * (164 * 1010) * 22201 ^ (t0 - 1) * 2 ^ 510) *
      (2 ^ lim * (46049 * 148745 * 20000 ^ (t0 - 1) * 2 ^ k) -
        69 * 1010 * (164 * 1010) * 22201 ^ (t0 - 1) * 2 ^ 510) := by
  unfold checkThresholdNat at h
  dsimp only at h
  have h123 := Bool.and_eq_true _ _ |>.mp h
  have h12 := Bool.and_eq_true _ _ |>.mp h123.1
  have h01 := Bool.and_eq_true _ _ |>.mp h12.1
  have h2 := Bool.and_eq_true _ _ |>.mp h12.2
  have h3 := Bool.and_eq_true _ _ |>.mp h123.2
  exact ⟨of_decide_eq_true h01.1, of_decide_eq_true h01.2,
    of_decide_eq_true h2.1, of_decide_eq_true h2.2,
    of_decide_eq_true h3.1, of_decide_eq_true h3.2⟩

set_option exponentiation.threshold 1000 in
private theorem divstep2_bound_of_threshold (hSG : SafeGcd590Assumptions)
    {z : Nat} (hz0 : z % p25519 ≠ 0) {k k0 lim t0 : Nat}
    (hk0 : k0 ≤ k) (hk590 : k ≤ safeGcdSteps590) (hlim : 1 ≤ lim)
    (hchk : checkThresholdNat k0 lim t0 = true) :
    let (_, fk, gk, _) := divstep2Iter k 1 p25519 ↑(z % p25519)
    iabs fk < 2 ^ lim ∧ iabs gk < 2 ^ lim := by
  have hzlt : (z % p25519 : Int) < p25519 := by
    have := Nat.mod_lt z (by decide : 0 < p25519); omega
  have hp255 : (p25519 : Int) ≤ 2 ^ 255 := by decide
  have hinit : sgNorm p25519 ↑(z % p25519) ≤ 1010 * 2 ^ 255 :=
    sgNorm_init_bound (by decide) hp255 (by omega) (by omega)
  have hpr := divstep2Iter_props k 1 p25519 ↑(z % p25519) rfl rfl
  have hex := divstep2Iter_excursion p25519 ↑(z % p25519) rfl k
  rcases hIt : divstep2Iter k 1 p25519 ↑(z % p25519) with ⟨dk, fk, gk, mk⟩
  simp only [hIt] at hpr hex ⊢
  by_cases hgz : gk = 0
  · subst hgz
    have hfu := divstep2Iter_f_unit_of_g_zero hSG hz0 hk590 hIt
    have h2l : (2 : Int) ≤ 2 ^ lim := by simpa using int_pow2_mono hlim
    rcases hfu with rfl | rfl <;> unfold iabs <;> omega
  · rcases hex with ⟨_, ft, gt, tn, _, htnle, hnorm, hcases⟩
    have hnorm0 : 200 ^ tn * sgNorm ft gt ≤ 149 ^ tn * (1010 * 2 ^ 255) :=
      Int.le_trans hnorm (Int.mul_le_mul_of_nonneg_left hinit
        (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 149) tn)))
    have hftB : 46049 * 200 ^ tn * iabs ft ≤ 69 * 1010 * 149 ^ tn * 2 ^ 255 := by
      have h1 := Int.mul_le_mul_of_nonneg_left (sgNorm_f_bound ft gt)
        (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 200) tn))
      have h2 := Int.mul_le_mul_of_nonneg_left hnorm0 (by decide : (0 : Int) ≤ 69)
      have e1 : (46049 : Int) * 200 ^ tn * iabs ft = 200 ^ tn * (46049 * iabs ft) := by grind
      have e2 : (200 : Int) ^ tn * (69 * sgNorm ft gt) = 69 * (200 ^ tn * sgNorm ft gt) := by grind
      have e3 : (69 : Int) * (149 ^ tn * (1010 * 2 ^ 255)) = 69 * 1010 * 149 ^ tn * 2 ^ 255 := by
        grind
      rw [e1, ← e3]; rw [e2] at h1; exact Int.le_trans h1 h2
    have hgtB : 148745 * 200 ^ tn * iabs gt ≤ 164 * 1010 * 149 ^ tn * 2 ^ 255 := by
      have h1 := Int.mul_le_mul_of_nonneg_left (sgNorm_g_bound ft gt)
        (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 200) tn))
      have h2 := Int.mul_le_mul_of_nonneg_left hnorm0 (by decide : (0 : Int) ≤ 164)
      have e1 : (148745 : Int) * 200 ^ tn * iabs gt = 200 ^ tn * (148745 * iabs gt) := by grind
      have e2 : (200 : Int) ^ tn * (164 * sgNorm ft gt) = 164 * (200 ^ tn * sgNorm ft gt) := by
        grind
      have e3 : (164 : Int) * (149 ^ tn * (1010 * 2 ^ 255)) = 164 * 1010 * 149 ^ tn * 2 ^ 255 := by
        grind
      rw [e1, ← e3]; rw [e2] at h1; exact Int.le_trans h1 h2
    have ⟨ht0pos, hc1n, hk255, hc2n, hremn, hc3n⟩ := checkThresholdNat_elim hchk
    by_cases hge : t0 ≤ tn
    · have hc1 : (69 * 1010 : Int) * 149 ^ t0 * 2 ^ 255 < 2 ^ lim * 46049 * 200 ^ t0 := by
        have h := Int.ofNat_lt.mpr hc1n
        repeat rw [Int.natCast_mul] at h
        repeat rw [Int.natCast_pow] at h
        exact h
      have ⟨hftLt, hgtLt⟩ := sg_threshold_ge hge hftB hgtB hc1
      rcases hcases with ⟨_, hfk, hgk⟩ | ⟨m, r, c, _, _, _, hc0, hcM, _, hfk, hgk⟩
      · have hgkLt : iabs gk < 2 ^ lim := by
          have hp2 : (1 : Int) ≤ 2 ^ (k - tn) := int_pow_pos (by decide) (k - tn)
          have h1 := Int.mul_le_mul_of_nonneg_right hp2 (iabs_nonneg gk)
          rw [Int.one_mul, ← iabs_mul_nonneg (by omega), hgk] at h1
          exact Int.lt_of_le_of_lt h1 hgtLt
        exact ⟨by rw [hfk]; exact hftLt, hgkLt⟩
      · have hfkLt : iabs fk < 2 ^ lim := by
          have hp2 : (1 : Int) ≤ 2 ^ m := int_pow_pos (by decide) m
          have h1 := Int.mul_le_mul_of_nonneg_right hp2 (iabs_nonneg fk)
          rw [Int.one_mul, ← iabs_mul_nonneg (by omega), hfk] at h1
          exact Int.lt_of_le_of_lt h1 hgtLt
        have hgkLt : iabs gk < 2 ^ lim := by
          have hpm : (0 : Int) < 2 ^ m := int_pow_pos (by decide) m
          have hpr1 : (0 : Int) < 2 ^ (r + 1) := int_pow_pos (by decide) (r + 1)
          have hdiv : 2 ^ (r + 1) * gk = (2 * c + 1) * fk - ft := by
            have hmul : 2 ^ m * (2 ^ (r + 1) * gk) = 2 ^ m * ((2 * c + 1) * fk - ft) := by
              have hp : (2 : Int) ^ (m + r + 1) = 2 ^ m * 2 ^ (r + 1) := by
                rw [← Int.pow_add]; congr 1
              rw [← Int.mul_assoc, ← hp, hgk]
              have : (2 : Int) ^ m * ((2 * c + 1) * fk - ft) =
                (2 * c + 1) * (2 ^ m * fk) - 2 ^ m * ft := by grind
              rw [this, hfk]
            exact Int.eq_of_mul_eq_mul_left (by omega) hmul
          have h2c : 2 * c + 1 ≤ 2 ^ (r + 1) - 1 := by rw [Int.pow_succ]; omega
          have habs : 2 ^ (r + 1) * iabs gk ≤ (2 ^ (r + 1) - 1) * iabs fk + iabs ft := by
            rw [← iabs_mul_nonneg (Int.le_of_lt hpr1), hdiv]
            have htri := iabs_add_le ((2 * c + 1) * fk) (-ft)
            rw [iabs_mul_nonneg (by omega), iabs_neg] at htri
            have h1 := Int.mul_le_mul_of_nonneg_right h2c (iabs_nonneg fk)
            have : (2 * c + 1) * fk - ft = (2 * c + 1) * fk + -ft := by omega
            rw [this]; omega
          have hlt1 :=
            Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hfkLt) (by omega : (0 : Int) ≤
            2 ^ (r + 1) - 1)
          have hcomb : (2 ^ (r + 1) - 1) * iabs fk + iabs ft < 2 ^ (r + 1) * 2 ^ lim := by
            have hadd := Int.add_lt_add_of_le_of_lt hlt1 hftLt
            have e : (2 ^ (r + 1) - 1) * (2 : Int) ^ lim + 2 ^ lim = 2 ^ (r + 1) * 2 ^ lim := by
              grind
            rwa [e] at hadd
          exact int_lt_of_mul_pos hpr1 (Int.lt_of_le_of_lt habs hcomb)
        exact ⟨hfkLt, hgkLt⟩
    · have htm : tn ≤ t0 - 1 := by omega
      rcases hcases with ⟨_, _, hgk⟩ | ⟨m, r, c, _, hrm, hkEq, hc0, hcM, _, hfk, hgk⟩
      · have hc2 : (164 * 1010 : Int) * 149 ^ (t0 - 1) < 2 ^ (k0 - 255) * 148745 * 100 ^ (t0 - 1) :=
          by
          have h := Int.ofNat_lt.mpr hc2n
          repeat rw [Int.natCast_mul] at h
          repeat rw [Int.natCast_pow] at h
          exact h
        exact False.elim (sg_threshold_lt_case1 hk0 hk255 htnle htm hgz hgk hgtB hc2)
      · have hltRem : (69 * 1010 * (164 * 1010) * 22201 ^ (t0 - 1) * 2 ^ 510 : Int) <
            2 ^ lim * (46049 * 148745 * 20000 ^ (t0 - 1) * 2 ^ k0) := by
          have h := Int.ofNat_lt.mpr hremn
          repeat rw [Int.natCast_mul] at h
          repeat rw [Int.natCast_pow] at h
          exact h
        have hremPos : 0 < (2 : Int) ^ lim * (46049 * 148745 * 20000 ^ (t0 - 1) * 2 ^ k0) -
            69 * 1010 * (164 * 1010) * 22201 ^ (t0 - 1) * 2 ^ 510 :=
          Int.sub_pos.mpr hltRem
        have hc3 : (46049 * 46049 : Int) * (164 * 1010) * (164 * 1010) * 22201 ^ (t0 - 1) *
            20000 ^ (t0 - 1) * 2 ^ (510 + k0) <
            ((2 : Int) ^ lim * (46049 * 148745 * 20000 ^ (t0 - 1) * 2 ^ k0) -
              69 * 1010 * (164 * 1010) * 22201 ^ (t0 - 1) * 2 ^ 510) *
            ((2 : Int) ^ lim * (46049 * 148745 * 20000 ^ (t0 - 1) * 2 ^ k0) -
              69 * 1010 * (164 * 1010) * 22201 ^ (t0 - 1) * 2 ^ 510) := by
          have hcast := Int.ofNat_lt.mpr hc3n
          repeat rw [Int.natCast_mul] at hcast
          rw [Int.ofNat_sub (Nat.le_of_lt hremn)] at hcast
          repeat rw [Int.natCast_mul] at hcast
          repeat rw [Int.natCast_pow] at hcast
          exact hcast
        exact sg_threshold_lt_case2 hk0 htnle htm hrm hkEq hc0 hcM hpr.2.2.1 hfk hgk hftB hgtB
          hremPos hc3

private theorem divstep2_bound_of_backward (hSG : SafeGcd590Assumptions)
    {z : Nat} (hz0 : z % p25519 ≠ 0) {k lim : Nat}
    (hk590 : k ≤ safeGcdSteps590) (hgap : safeGcdSteps590 - k < lim) :
    let (_, fk, gk, _) := divstep2Iter k 1 p25519 ↑(z % p25519)
    iabs fk < 2 ^ lim ∧ iabs gk < 2 ^ lim := by
  have hpr := divstep2Iter_props k 1 p25519 ↑(z % p25519) rfl rfl
  have hadd := divstep2Iter_add k (safeGcdSteps590 - k) 1 p25519 ↑(z % p25519)
  rw [Nat.add_sub_of_le hk590] at hadd
  rcases hIt : divstep2Iter k 1 p25519 ↑(z % p25519) with ⟨dk, fk, gk, mk⟩
  simp only [hIt] at hpr hadd ⊢
  have hbk := divstep2_backward_iter (safeGcdSteps590 - k) dk fk gk hpr.1 hpr.2.2.1
  rcases hrem : divstep2Iter (safeGcdSteps590 - k) dk fk gk with ⟨d2, f2, g2, m2⟩
  simp only [hrem] at hadd hbk
  have hconv := hSG.converges z hz0 d2 f2 g2 (m2.mul mk) hadd
  have hunit : iabs f2 + iabs g2 = 1 := by
    rw [hconv.2]; rcases hconv.1 with h1 | h1 <;> rw [h1] <;> decide
  rw [hunit, Int.mul_one] at hbk
  have hpow : (2 : Int) ^ (safeGcdSteps590 - k) < 2 ^ lim := by
    have hle := int_pow2_mono (show safeGcdSteps590 - k + 1 ≤ lim by omega)
    rw [Int.pow_succ] at hle
    have hpos := int_pow_pos (by decide : (0 : Int) < 2) (safeGcdSteps590 - k)
    omega
  have hfnn := iabs_nonneg fk; have hgnn := iabs_nonneg gk
  exact ⟨Int.lt_of_le_of_lt (by omega) hpow, Int.lt_of_le_of_lt (by omega) hpow⟩

/-- **Complete 20-Round SafeGCD Limb Bound (`ed25519_1core.bin`):**
For EVERY `z` with `z % p25519 ≠ 0` and EVERY round `i < 20` of `ed25519_1core`'s SafeGCD loop,
let `t1 = min ((19 - i) / 2 + 2) 8` (`L = t1 + 1` signed 32-bit limbs). Then after `30 * i`
divsteps, both `f` and `g` strictly fit in `L` signed 32-bit words (`iabs < 2^(32 * L - 1)`). -/
theorem divstep2_round_limb_bound (hSG : SafeGcd590Assumptions) {z : Nat} (hz0 : z % p25519 ≠ 0)
    (i : Nat) (hi : i < 20) :
    let t1 := min ((19 - i) / 2 + 2) 8
    let (_, fi, gi, _) := divstep2Iter (30 * i) 1 p25519 ↑(z % p25519)
    iabs fi < 2 ^ (32 * (t1 + 1) - 1) ∧ iabs gi < 2 ^ (32 * (t1 + 1) - 1) := by
  by_cases hi10 : i < 10
  · have hpr := divstep2Iter_props (30 * i) 1 p25519 ↑(z % p25519) rfl rfl
    rcases hIt : divstep2Iter (30 * i) 1 p25519 ↑(z % p25519) with ⟨_, fi, gi, _⟩
    simp only [hIt] at hpr
    have hzlt : (z % p25519 : Int) < p25519 := by
      have := Nat.mod_lt z (by decide : 0 < p25519); omega
    have hp : (p25519 : Int) < 2 ^ 255 := by decide
    have hpow : (2 : Int) ^ 255 ≤ 2 ^ (32 * (min ((19 - i) / 2 + 2) 8 + 1) - 1) :=
      int_pow2_mono (by omega)
    have hmax : max (iabs p25519) (iabs ↑(z % p25519)) < 2 ^ 255 := by unfold iabs; omega
    exact ⟨Int.lt_of_lt_of_le (Int.lt_of_le_of_lt hpr.2.2.2.1 hmax) hpow,
      Int.lt_of_lt_of_le (Int.lt_of_le_of_lt hpr.2.2.2.2.1 hmax) hpow⟩
  · dsimp only
    by_cases hi12 : i < 12
    · have hlim : 32 * (min ((19 - i) / 2 + 2) 8 + 1) - 1 = 223 := by omega
      rw [hlim]
      exact divstep2_bound_of_threshold hSG hz0 (k := 30 * i) (k0 := 300) (lim := 223) (t0 := 77)
        (by omega) (by unfold safeGcdSteps590; omega) (by decide) thresholds_ok.1
    · by_cases hi14 : i < 14
      · have hlim : 32 * (min ((19 - i) / 2 + 2) 8 + 1) - 1 = 191 := by omega
        rw [hlim]
        exact divstep2_bound_of_threshold hSG hz0 (k := 30 * i) (k0 := 360) (lim := 191) (t0 := 153)
          (by omega) (by unfold safeGcdSteps590; omega) (by decide) thresholds_ok.2.1
      · by_cases hi15 : i = 14
        · have hlim : 32 * (min ((19 - i) / 2 + 2) 8 + 1) - 1 = 159 := by omega
          rw [hlim]
          exact divstep2_bound_of_threshold hSG hz0 (k := 30 * i) (k0 := 420) (lim := 159) (t0 :=
            228)
            (by omega) (by unfold safeGcdSteps590; omega) (by decide) thresholds_ok.2.2
        · exact divstep2_bound_of_backward hSG hz0 (k := 30 * i)
            (lim := 32 * (min ((19 - i) / 2 + 2) 8 + 1) - 1)
            (by unfold safeGcdSteps590; omega) (by unfold safeGcdSteps590; omega)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
