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

theorem iabs_nonneg (x : Int) : 0 ≤ iabs x := by
  unfold iabs
  omega
theorem iabs_neg (x : Int) : iabs (-x) = iabs x := by
  unfold iabs
  omega
theorem iabs_add_le (x y : Int) : iabs (x + y) ≤ iabs x + iabs y := by
  unfold iabs
  omega

theorem iabs_mul_nonneg {a : Int} (ha : 0 ≤ a) (x : Int) : iabs (a * x) = a * iabs x := by
  unfold iabs
  by_cases hx : x < 0
  · have h1 := Int.mul_nonneg ha (by omega : 0 ≤ -x)
    rw [Int.mul_neg] at h1
    by_cases h2 : a * x < 0 <;> simp only [hx, h2, ↓reduceIte, Int.mul_neg] <;> omega
  · have h1 := Int.mul_nonneg ha (by omega : 0 ≤ x)
    simp only [hx, show ¬a * x < 0 by omega, ↓reduceIte]

theorem int_pow_pos {a : Int} (ha : 0 < a) (n : Nat) : 0 < a ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ]
    exact Int.mul_pos ih ha

private theorem ipow_nn {a : Int} (ha : 0 < a) (n : Nat) : 0 ≤ a ^ n :=
  Int.le_of_lt (int_pow_pos ha n)

/-! ## 1. Elementary `divstep2` Invariants & Batching -/

theorem divstep2Spec_props {d f g : Int} (hd : d % 2 = 1) (hf : f % 2 = 1) :
    let (d', f', g') := divstep2Spec d f g
    d' % 2 = 1 ∧ iabs d' ≤ iabs d + 2 ∧ f' % 2 = 1 ∧
    iabs f' ≤ max (iabs f) (iabs g) ∧ iabs g' ≤ max (iabs f) (iabs g) := by
  dsimp only [divstep2Spec]
  by_cases h : 0 < d ∧ g % 2 = 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    dsimp only
    unfold iabs
    omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    dsimp only
    by_cases hg : g % 2 = 1
    · simp only [hg, Int.one_mul]
      unfold iabs
      omega
    · simp only [show g % 2 = 0 by omega, Int.zero_mul, Int.add_zero]
      unfold iabs
      omega

theorem divstep2Iter_props (k : Nat) (d f g : Int) (hd : d % 2 = 1) (hf : f % 2 = 1) :
    let (dk, fk, gk, mk) := divstep2Iter k d f g
    dk % 2 = 1 ∧ iabs dk ≤ iabs d + 2 * (k : Int) ∧ fk % 2 = 1 ∧
    iabs fk ≤ max (iabs f) (iabs g) ∧ iabs gk ≤ max (iabs f) (iabs g) ∧
    iabs mk.u + iabs mk.v ≤ 2 ^ k ∧ iabs mk.q + iabs mk.r ≤ 2 ^ k := by
  induction k with
  | zero =>
    simp only [divstep2Iter, DivstepMat.id, Int.ofNat_zero, Int.mul_zero, Int.add_zero,
      Int.pow_zero]
    exact ⟨hd, by
        unfold iabs
        omega,
        hf,
        by omega,
        by omega,
        by
          unfold iabs
          omega,
        by
          unfold iabs
          omega⟩
  | succ k ih =>
    rcases h : divstep2Iter k d f g with ⟨dk, fk, gk, mk⟩
    simp only [h] at ih
    rcases ih with ⟨hdk, hdb, hfk, hfb, hgb, huv, hqr⟩
    have hsp := @divstep2Spec_props dk fk gk hdk hfk
    rcases hs : divstep2Spec dk fk gk with ⟨d', f', g'⟩
    simp only [hs] at hsp
    simp only [divstep2Iter, h, hs]
    refine ⟨hsp.1, by omega, hsp.2.2.1, by omega, by omega, ?_, ?_⟩ <;>
    · dsimp only [divstep2MatStep, DivstepMat.mul]
      rw [Int.pow_succ]
      by_cases hg : gk % 2 = 1
      · by_cases hd0 : 0 < dk <;>
          (simp only [hg, hd0, ↓reduceIte, Int.zero_mul, Int.one_mul, Int.neg_mul, Int.zero_add,
            Int.add_zero]
           unfold iabs at huv hqr ⊢
           omega)
      · simp only [hg, ↓reduceIte, Int.zero_mul, Int.one_mul, Int.zero_add, Int.add_zero]
        unfold iabs at huv hqr ⊢
        omega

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

private theorem foldl_max_le {α : Type} (v : α → Int) (B : Int) :
    ∀ (l : List α) (acc : Int), acc ≤ B → (∀ p ∈ l, v p ≤ B) →
      l.foldl (fun a p => max a (v p)) acc ≤ B
  | [], _, ha, _ => ha
  | p :: ps, acc, ha, hl =>
    foldl_max_le v B ps (max acc (v p))
      (by
        have := hl p (by simp)
        omega)
      (fun q hq => hl q (by simp [hq]))

private theorem foldl_max_mul_le {α : Type} (v : α → Int) (c B : Int) (hc : 0 ≤ c) :
    ∀ (l : List α) (acc : Int), c * acc ≤ B → (∀ p ∈ l, c * v p ≤ B) →
      c * l.foldl (fun a p => max a (v p)) acc ≤ B
  | [], _, ha, _ => ha
  | p :: ps, acc, ha, hl =>
    foldl_max_mul_le v c B hc ps (max acc (v p))
      (by
        have hp := hl p (by simp)
        by_cases hle : acc ≤ v p
        · rw [show max acc (v p) = v p by omega]
          exact hp
        · rw [show max acc (v p) = acc by omega]
          exact ha)
      (fun q hq => hl q (by simp [hq]))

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
  by_cases hlt : idx < 8
  · exact sgNorm_ge_row f g _ (by
      have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by
        omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  · have ⟨p, hmem, heq⟩ : ∃ p ∈ sgRows, sgSRows.getD idx (0, 0) = (-p.1, -p.2) := by
      have : idx = 8 ∨ idx = 9 ∨ idx = 10 ∨ idx = 11 ∨ idx = 12 ∨ idx = 13 ∨ idx = 14 ∨ idx =
        15 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_, by decide, rfl⟩
    simp only [heq]
    have hge' := sgNorm_ge_row f g p hmem
    rw [show -p.1 * f + -p.2 * g = -(p.1 * f + p.2 * g) by grind, iabs_neg]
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
  have htri : D * iabs (al * f + be * g) ≤ (p1 + p2) * sgNorm f g := by
    rw [← iabs_mul_nonneg (by omega : 0 ≤ D),
      show D * (al * f + be * g) = p1 * r1 + p2 * r2 by
        dsimp only [r1, r2]
        rw [show D * (al * f + be * g) = (D * al) * f + (D * be) * g by grind, ha, hb]
        grind]
    have h1 := Int.mul_le_mul_of_nonneg_left (sgNorm_ge_srow f g i hi) hp1
    have h2 := Int.mul_le_mul_of_nonneg_left (sgNorm_ge_srow f g j hj) hp2
    rw [← iabs_mul_nonneg hp1] at h1
    rw [← iabs_mul_nonneg hp2] at h2
    have hadd := iabs_add_le (p1 * r1) (p2 * r2)
    dsimp only [r1, r2] at hadd ⊢
    have : p1 * sgNorm f g + p2 * sgNorm f g = (p1 + p2) * sgNorm f g := by grind
    omega
  have h2' := Int.mul_le_mul_of_nonneg_left htri (by omega : 0 ≤ den)
  have h3' := Int.mul_le_mul_of_nonneg_right hbnd (sgNorm_nonneg f g)
  exact Int.le_of_mul_le_mul_left (by grind) hD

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
    have ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
    have hlen1 : sgRows.length = 8 := rfl
    have hzip : (sgRows[k]'hk, wits[k]'(by omega)) ∈ sgRows.zip wits := by
      have hltz : k < (sgRows.zip wits).length := by
        simp [hlen1, hchk.1]
        omega
      simpa [List.getElem_zip] using List.getElem_mem hltz
    have hrow := hchk.2 _ hzip
    rw [hpk] at hrow
    rcases hw : wits[k]'(by omega) with ⟨i, j, p1, p2, D⟩
    rw [hw] at hrow
    simp only [decide_eq_true_eq] at hrow
    have hlin := sgNorm_lin_of_wit f g (alFn p.1 p.2) (beFn p.1 p.2) num den i j p1 p2 D
      hrow.1.1.1.1.1.1.1 hrow.1.1.1.1.1.1.2 hrow.1.1.1.1.1.2 hrow.1.1.1.1.2
      hrow.1.1.1.2 hden hrow.1.1.2 hrow.1.2 hrow.2
    have hsc : scale * den * iabs (p.1 * f' + p.2 * g') =
        den * iabs (scale * (p.1 * f' + p.2 * g')) := by
      rw [iabs_mul_nonneg (by omega : 0 ≤ scale)]
      grind
    rw [hsc, hrel p.1 p.2]
    exact hlin
  exact foldl_max_mul_le (fun p : Int × Int => iabs (p.1 * f' + p.2 * g')) (scale * den)
    (num * sgNorm f g) (Int.mul_nonneg (by omega) (by omega)) sgRows 0 (by simpa using hnn) hall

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
  exact foldl_max_le (fun p : Int × Int => iabs (p.1 * f + p.2 * g)) (1010 * M) sgRows 0
    (by omega) hrow

private theorem sgNorm_scale {S : Int} (hS : 0 < S) (f g : Int) :
    sgNorm (S * f) (S * g) = S * sgNorm f g := by
  have hfold : ∀ (l : List (Int × Int)) (acc : Int),
      l.foldl (fun a p => max a (iabs (p.1 * (S * f) + p.2 * (S * g)))) (S * acc) =
        S * l.foldl (fun a p => max a (iabs (p.1 * f + p.2 * g))) acc := by
    intro l
    induction l with
    | nil =>
      intro acc
      rfl
    | cons p ps ih =>
      intro acc
      simp only [List.foldl, show p.1 * (S * f) + p.2 * (S * g) = S * (p.1 * f + p.2 * g) by grind,
        iabs_mul_nonneg (by omega : 0 ≤ S)]
      have hm : max (S * acc) (S * iabs (p.1 * f + p.2 * g)) =
        S * max acc (iabs (p.1 * f + p.2 * g)) := by
        by_cases h : acc ≤ iabs (p.1 * f + p.2 * g)
        · have hle := Int.mul_le_mul_of_nonneg_left h (by omega : 0 ≤ S)
          rw [show max acc (iabs (p.1 * f + p.2 * g)) = iabs (p.1 * f + p.2 * g) by omega,
              show max (S * acc) (S * iabs (p.1 * f + p.2 * g)) = S * iabs (p.1 * f + p.2 * g) by
                omega]
        · have hle :=
            Int.mul_le_mul_of_nonneg_left (by omega : iabs (p.1 * f + p.2 * g) ≤ acc)
              (by omega : 0 ≤ S)
          rw [show max acc (iabs (p.1 * f + p.2 * g)) = acc by omega,
              show max (S * acc) (S * iabs (p.1 * f + p.2 * g)) = S * acc by omega]
      rw [hm]
      exact ih _
  simpa [sgNorm] using hfold sgRows 0

private theorem sgNorm_convex_g (f' g' g1 g2 w D : Int) (hw0 : 0 ≤ w) (hwD : w ≤ D) (hD : 0 < D)
    (heq : D * g' = (D - w) * g1 + w * g2) :
    sgNorm f' g' ≤ max (sgNorm f' g1) (sgNorm f' g2) := by
  let M := max (sgNorm f' g1) (sgNorm f' g2)
  refine foldl_max_le (fun p : Int × Int => iabs (p.1 * f' + p.2 * g')) M sgRows 0
    (Int.le_trans (sgNorm_nonneg f' g1) (by omega)) fun p hp => ?_
  have h1 : iabs (p.1 * f' + p.2 * g1) ≤ M := Int.le_trans (sgNorm_ge_row f' g1 p hp) (by omega)
  have h2 : iabs (p.1 * f' + p.2 * g2) ≤ M := Int.le_trans (sgNorm_ge_row f' g2 p hp) (by omega)
  have hle : D * iabs (p.1 * f' + p.2 * g') ≤ D * M := by
    rw [← iabs_mul_nonneg (by omega : 0 ≤ D),
      show D * (p.1 * f' + p.2 * g') =
        (D - w) * (p.1 * f' + p.2 * g1) + w * (p.1 * f' + p.2 * g2) by
        rw [show D * (p.1 * f' + p.2 * g') = D * p.1 * f' + p.2 * (D * g') by grind, heq]
        grind]
    have ha1 := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ D - w)
    have ha2 := Int.mul_le_mul_of_nonneg_left h2 hw0
    rw [← iabs_mul_nonneg (by omega : 0 ≤ D - w)] at ha1
    rw [← iabs_mul_nonneg hw0] at ha2
    have htri := iabs_add_le ((D - w) * (p.1 * f' + p.2 * g1)) (w * (p.1 * f' + p.2 * g2))
    grind
  exact Int.le_of_mul_le_mul_left hle hD

private theorem sgNorm_excursion_m0 {f g f' g' : Int} (hf' : f' = g) (hg' : 2 * g' = g - f) :
    200 * sgNorm f' g' ≤ 149 * sgNorm f g := by
  have := sgNorm_map_of_check (by decide) sgNorm_wits_ok.1 f g f' g' 2 (by decide)
    (fun a b => by
        rw [hf']
        grind)
  omega

private theorem sgNorm_excursion_pos {m : Nat} (hm : 1 ≤ m) {f g f' g' c : Int}
    (hc0 : 0 ≤ c) (hcM : c < 2 ^ m)
    (hf' : 2 ^ m * f' = g)
    (hg' : 2 ^ (2 * m + 1) * g' = (2 * c + 1) * g - 2 ^ m * f) :
    200 ^ (2 * m + 1) * sgNorm f' g' ≤ 149 ^ (2 * m + 1) * sgNorm f g := by
  by_cases hm1 : m = 1
  · subst hm1
    have : c = 0 ∨ c = 1 := by omega
    rcases this with rfl | rfl
    · have :=
        sgNorm_map_of_check (by decide) sgNorm_wits_ok.2.1 f g f' g' 8 (by decide)
          (fun _ _ => by grind)
      omega
    · have :=
        sgNorm_map_of_check (by decide) sgNorm_wits_ok.2.2.1 f g f' g' 8 (by decide)
          (fun _ _ => by grind)
      omega
  · by_cases hm2 : m = 2
    · subst hm2
      let g1 := g - 4 * f
      let g2 := 7 * g - 4 * f
      have ha :=
        sgNorm_map_of_check (by decide) sgNorm_wits_ok.2.2.2.1 f g (32 * f') g1 1 (by decide)
          (fun _ _ => by
          dsimp only [g1]
          grind)
      have hb :=
        sgNorm_map_of_check (by decide) sgNorm_wits_ok.2.2.2.2.1 f g (32 * f') g2 1 (by decide)
          (fun _ _ => by
          dsimp only [g2]
          grind)
      have hcv :=
        sgNorm_convex_g (32 * f') (32 * g') g1 g2 c 3 (by omega) (by omega) (by decide) (by
          dsimp only [g1, g2]
          grind)
      rw [sgNorm_scale (by decide : (0 : Int) < 32)] at hcv
      have := Int.mul_le_mul_of_nonneg_right hcv (by decide : (0 : Int) ≤ 200 ^ 5)
      grind
    · let S : Int := 2 ^ (m + 1)
      have hSpos : 0 < S := int_pow_pos (by decide) (m + 1)
      let g1 := -f
      let g2 := 2 * g - f
      have ha :=
        sgNorm_map_of_check (by decide) sgNorm_wits_ok.2.2.2.2.2.1 f g (2 * g) g1 1 (by decide)
          (fun _ _ => by
          dsimp only [g1]
          grind)
      have hb :=
        sgNorm_map_of_check (by decide) sgNorm_wits_ok.2.2.2.2.2.2 f g (2 * g) g2 1 (by decide)
          (fun _ _ => by
          dsimp only [g2]
          grind)
      have hpow2 : (2 : Int) ^ (m + 1) = 2 * 2 ^ m := by
        rw [Int.pow_succ]
        grind
      have hpow : (2 : Int) ^ (2 * m + 1) = 2 ^ m * 2 ^ (m + 1) := by
        rw [← Int.pow_add]
        congr 1
        omega
      have hcv := sgNorm_convex_g (2 * g) (S * g') g1 g2 (2 * c + 1) S (by omega)
        (by
          dsimp only [S]
          rw [hpow2]
          omega) hSpos (by
        dsimp only [S, g1, g2]
        refine Int.eq_of_mul_eq_mul_left
          (Int.ne_of_gt (int_pow_pos (by decide : (0 : Int) < 2) m)) ?_
        rw [show (2 : Int) ^ m * (2 ^ (m + 1) * (2 ^ (m + 1) * g')) =
          2 ^ (m + 1) * (2 ^ (2 * m + 1) * g') by
            rw [hpow]
            grind, hg', hpow2]
        grind)
      have h2g : 2 * g = S * f' := by
        dsimp only [S]
        rw [hpow2, Int.mul_assoc, hf']
      rw [h2g, sgNorm_scale hSpos] at hcv
      have hbase : 200 ^ 7 * (S * sgNorm f' g') ≤ 16 * 149 ^ 7 * sgNorm f g := by
        have h2 := Int.mul_le_mul_of_nonneg_left hcv (by decide : (0 : Int) ≤ 200 ^ 7)
        rw [h2g] at ha hb
        grind
      let r := m - 3
      have hm_eq : m = r + 3 := by omega
      have hfac : (200 : Int) ^ (2 * r) ≤ 2 ^ r * 149 ^ (2 * r) := by
        clear hbase hcv ha hb h2g
        induction r with
        | zero => decide
        | succ k ih =>
          have hnn :=
            Int.mul_nonneg (ipow_nn (by decide : (0 : Int) < 2) k)
              (ipow_nn (by decide : (0 : Int) < 149) (2 * k))
          have h40 := Int.mul_le_mul_of_nonneg_left ih (by decide : (0 : Int) ≤ 40000)
          have h1 : (200 : Int) ^ (2 * (k + 1)) = 40000 * 200 ^ (2 * k) := by
            rw [show 2 * (k + 1) = 2 * k + 2 by omega, Int.pow_add,
              show (200 : Int) ^ 2 = 40000 from rfl]
            ac_rfl
          have h2 : (2 : Int) ^ (k + 1) * 149 ^ (2 * (k + 1)) =
            44402 * (2 ^ k * 149 ^ (2 * k)) := by
            rw [Int.pow_succ, show 2 * (k + 1) = 2 * k + 2 by omega, Int.pow_add,
              show (149 : Int) ^ 2 = 22201 from rfl]
            grind
          omega
      have hS_eq : S = 16 * 2 ^ r := by
        dsimp only [S]
        rw [hm_eq, show r + 3 + 1 = r + 4 by omega, Int.pow_add]
        grind
      have hp200 : (200 : Int) ^ (2 * m + 1) = 200 ^ 7 * 200 ^ (2 * r) := by
        rw [hm_eq, show 2 * (r + 3) + 1 = 7 + 2 * r by omega, Int.pow_add]
      have hp149 : (149 : Int) ^ (2 * m + 1) = 149 ^ 7 * 149 ^ (2 * r) := by
        rw [hm_eq, show 2 * (r + 3) + 1 = 7 + 2 * r by omega, Int.pow_add]
      have hstep1 :=
        Int.mul_le_mul_of_nonneg_right hbase (ipow_nn (by decide : (0 : Int) < 149) (2 * r))
      have hstep2 :=
        Int.mul_le_mul_of_nonneg_right hfac
          (Int.mul_nonneg (by decide : (0 : Int) ≤ 16 * 200 ^ 7) (sgNorm_nonneg f' g'))
      rw [hS_eq] at hstep1
      exact Int.le_of_mul_le_mul_left (by
          rw [hp200, hp149]
          grind) (by decide : (0 : Int) < 16)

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
    exact ⟨0, f0, g0, 0, rfl, Nat.le_refl 0, by simp, .inl ⟨by simp, rfl, by simp⟩⟩
  | succ k ih =>
    have hpr := divstep2Iter_props k 1 f0 g0 rfl hf0
    rcases hk : divstep2Iter k 1 f0 g0 with ⟨dk, fk, gk, mk⟩
    simp only [hk] at ih hpr
    rcases ih with ⟨t, ft, gt, tn, hteq, htnle, hnorm, hcases⟩
    simp only [divstep2Iter, hk]
    rcases hcases with ⟨hdk, hfk, hgk⟩ | ⟨m, r, c, hm1, hrm, hkEq, hc0, hcM, hdk, hfk, hgk⟩
    · by_cases hgodd : gk % 2 = 1
      · simp only [divstep2Spec, show 0 < dk ∧ gk % 2 = 1 by omega, and_self, ↓reduceIte]
        have hdiv : 2 * ((gk - fk) / 2) = gk - fk := by
          have := hpr.2.2.1
          omega
        by_cases hkt : k = tn
        · subst hkt
          simp only [Nat.sub_self, Int.pow_zero, Int.one_mul] at hgk hdk
          have hstep := sgNorm_excursion_m0 (f := ft) (g := gt) (f' := gk) (g' := (gk - fk) / 2)
            hgk (by
                rw [← hgk, ← hfk]
                exact hdiv)
          have h1 := Int.mul_le_mul_of_nonneg_left hstep (ipow_nn (by decide : (0 : Int) < 200) k)
          have h2 := Int.mul_le_mul_of_nonneg_left hnorm (by decide : (0 : Int) ≤ 149)
          refine ⟨k + 1, gk, (gk - fk) / 2, k + 1, rfl, Nat.le_refl _, ?_,
            .inl ⟨by omega, rfl, by simp⟩⟩
          rw [Int.pow_succ, Int.pow_succ]
          grind
        · refine ⟨t, ft, gt, tn, hteq, by omega, hnorm, .inr ⟨k - tn, 0, 0, by omega, by omega,
            by omega, by omega, by decide, by omega, hgk, ?_⟩⟩
          rw [Nat.add_zero, Int.pow_succ, Int.mul_assoc, hdiv]
          grind
      · rw [divstep2Spec, ite_eq_right (fun h => by omega)]
        dsimp only
        rw [show gk % 2 = 0 by omega, Int.zero_mul, Int.add_zero]
        refine ⟨t, ft, gt, tn, hteq, by omega, hnorm, .inl ⟨by omega, hfk, ?_⟩⟩
        rw [show k + 1 - tn = (k - tn) + 1 by omega, Int.pow_succ, Int.mul_assoc,
          show 2 * (gk / 2) = gk by omega, hgk]
    · rw [divstep2Spec, ite_eq_right (fun h => by omega)]
      dsimp only
      let b : Int := gk % 2
      have hb01 : b = 0 ∨ b = 1 := by
        dsimp only [b]
        omega
      have hdiv : 2 * ((gk + b * fk) / 2) = gk + b * fk := by
        have := hpr.2.2.1
        rcases hb01 with hb | hb <;>
          ( dsimp only [b] at hb ⊢
            rw [hb]
            omega )
      let c' : Int := c + b * 2 ^ r
      have hc'0 : 0 ≤ c' := by
        dsimp only [c']
        have := ipow_nn (by decide : (0 : Int) < 2) r
        rcases hb01 with hb | hb <;>
          ( rw [hb]
            omega )
      have hc'M : c' < 2 ^ (r + 1) := by
        dsimp only [c']
        rw [Int.pow_succ]
        rcases hb01 with hb | hb <;>
          ( rw [hb]
            omega )
      have hgk' : 2 ^ (m + (r + 1) + 1) * ((gk + b * fk) / 2) = (2 * c' + 1) * gt - 2 ^ m * ft := by
        rw [show m + (r + 1) + 1 = (m + r + 1) + 1 by omega, Int.pow_succ, Int.mul_assoc, hdiv]
        have hp2 : (2 : Int) ^ (m + r + 1) = 2 ^ (r + 1) * 2 ^ m := by
          rw [← Int.pow_add]
          congr 1
          omega
        have hp3 : (2 : Int) ^ (r + 1) = 2 * 2 ^ r := by
          rw [Int.pow_succ]
          grind
        dsimp only [c']
        grind
      by_cases hdone : r + 1 < m
      · exact ⟨t, ft, gt, tn, hteq, by omega, hnorm,
          .inr ⟨m, r + 1, c', hm1, hdone, by omega, hc'0, hc'M, by omega, hfk, hgk'⟩⟩
      · have hrmEq : r + 1 = m := by omega
        rw [hrmEq, show m + m + 1 = 2 * m + 1 by omega] at hgk'
        rw [hrmEq] at hc'M
        have h1 :=
          Int.mul_le_mul_of_nonneg_left (sgNorm_excursion_pos hm1 hc'0 hc'M hfk hgk')
            (ipow_nn (by decide : (0 : Int) < 200) tn)
        have h2 :=
          Int.mul_le_mul_of_nonneg_left hnorm (ipow_nn (by decide : (0 : Int) < 149) (2 * m + 1))
        refine ⟨k + 1, fk, (gk + b * fk) / 2, k + 1, rfl, Nat.le_refl _, ?_,
          .inl ⟨by omega, rfl, by
            simp
            rfl⟩⟩
        rw [show k + 1 = tn + (2 * m + 1) by omega, Int.pow_add 200 tn, Int.pow_add 149 tn]
        grind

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
  exact_mod_cast Nat.pow_le_pow_right (by omega) h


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
  · have := Int.mul_le_mul_of_nonneg_left hab (Int.le_of_lt hc)
    omega
  · omega

private theorem divstep2_backward_step {d f g : Int} (hf : f % 2 = 1) :
    let (_, f', g') := divstep2Spec d f g
    iabs f + iabs g ≤ 2 * (iabs f' + iabs g') := by
  dsimp only [divstep2Spec]
  by_cases h : 0 < d ∧ g % 2 = 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    dsimp only
    unfold iabs
    omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    dsimp only
    by_cases hg : g % 2 = 1
    · simp only [hg, Int.one_mul]
      unfold iabs
      omega
    · simp only [show g % 2 = 0 by omega, Int.zero_mul, Int.add_zero]
      unfold iabs
      omega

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
    have hmul := Int.mul_le_mul_of_nonneg_left hst (ipow_nn (by decide : (0 : Int) < 2) k)
    rw [Int.pow_succ]
    grind

private theorem sg_threshold_ge {ft gt : Int} {tn t0 lim : Nat}
    (hge : t0 ≤ tn)
    (hftB : 46049 * 200 ^ tn * iabs ft ≤ 69 * 1010 * 149 ^ tn * 2 ^ 255)
    (hgtB : 148745 * 200 ^ tn * iabs gt ≤ 164 * 1010 * 149 ^ tn * 2 ^ 255)
    (hc1 : (69 * 1010 : Int) * 149 ^ t0 * 2 ^ 255 < 2 ^ lim * 46049 * 200 ^ t0) :
    iabs ft < 2 ^ lim ∧ iabs gt < 2 ^ lim := by
  have hrat := pow_int_mono_ratio (by decide : (0 : Int) < 149) (by decide : (149 : Int) ≤ 200) hge
  have hpos : (0 : Int) < 46049 * 200 ^ tn * 200 ^ t0 :=
    Int.mul_pos (Int.mul_pos (by decide) (int_pow_pos (by decide) tn)) (int_pow_pos (by decide) t0)
  have hP255 : (0 : Int) ≤ 2 ^ 255 := ipow_nn (by decide) 255
  generalize (2 : Int) ^ 255 = P255 at hP255 hftB hgtB hc1
  have hStep (x : Int) (hx : 46049 * 200 ^ tn * x ≤ 69 * 1010 * 149 ^ tn * P255) : x < 2 ^ lim := by
    have hp1 := Int.mul_le_mul_of_nonneg_right hx (ipow_nn (by decide : (0 : Int) < 200) t0)
    have hp2 :=
      Int.mul_le_mul_of_nonneg_left hrat (Int.mul_nonneg (by decide : (0 : Int) ≤ 69 * 1010) hP255)
    have hp3 := Int.mul_lt_mul_of_pos_right hc1 (int_pow_pos (by decide : (0 : Int) < 200) tn)
    rw [show (46049 : Int) * 200 ^ tn * x * 200 ^ t0 = 46049 * 200 ^ tn * 200 ^ t0 * x by ac_rfl,
      show (69 * 1010 : Int) * 149 ^ tn * P255 * 200 ^ t0 =
        69 * 1010 * P255 * (149 ^ tn * 200 ^ t0) by ac_rfl] at hp1
    rw [show (69 * 1010 : Int) * 149 ^ t0 * P255 * 200 ^ tn =
      69 * 1010 * P255 * (200 ^ tn * 149 ^ t0) by ac_rfl,
      show (2 : Int) ^ lim * 46049 * 200 ^ t0 * 200 ^ tn = 46049 * 200 ^ tn * 200 ^ t0 * 2 ^ lim by
        ac_rfl] at hp3
    exact int_lt_of_mul_pos hpos (Int.lt_of_le_of_lt (Int.le_trans hp1 hp2) hp3)
  have hgtB' : 46049 * 200 ^ tn * iabs gt ≤ 69 * 1010 * 149 ^ tn * P255 := by
    have h1 := Int.mul_le_mul_of_nonneg_left hgtB (by decide : (0 : Int) ≤ 46049)
    have h2 := Int.mul_le_mul_of_nonneg_right (by decide : (164 * 46049 : Int) ≤ 69 * 148745)
      (Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 1010) hP255)
        (ipow_nn (by decide : (0 : Int) < 149) tn))
    rw [show (46049 : Int) * (148745 * 200 ^ tn * iabs gt) =
      148745 * (46049 * 200 ^ tn * iabs gt) by ac_rfl,
      show (46049 : Int) * (164 * 1010 * 149 ^ tn * P255) =
        164 * 46049 * (1010 * P255 * 149 ^ tn) by ac_rfl] at h1
    rw [show (69 * 148745 : Int) * (1010 * P255 * 149 ^ tn) =
      148745 * (69 * 1010 * 149 ^ tn * P255) by ac_rfl] at h2
    exact Int.le_of_mul_le_mul_left (Int.le_trans h1 h2) (by decide : (0 : Int) < 148745)
  exact ⟨hStep (iabs ft) hftB, hStep (iabs gt) hgtB'⟩

private theorem pow200_sq (n : Nat) : (200 : Int) ^ n * 200 ^ n = 2 ^ n * 20000 ^ n := by
  rw [← Int.mul_pow, ← Int.mul_pow]
  rfl
private theorem pow149_sq (n : Nat) : (149 : Int) ^ n * 149 ^ n = 22201 ^ n := by
  rw [← Int.mul_pow]
  rfl
private theorem pow200_split (n : Nat) : (200 : Int) ^ n = 2 ^ n * 100 ^ n := by
  rw [← Int.mul_pow]
  rfl

private theorem sg_threshold_lt_case1 {gt gk : Int} {k k0 tn t0 : Nat}
    (hk0 : k0 ≤ k) (hk255 : 255 ≤ k0) (htnle : tn ≤ k) (htm : tn ≤ t0 - 1)
    (hgz : gk ≠ 0) (hgk : 2 ^ (k - tn) * gk = gt)
    (hgtB : 148745 * 200 ^ tn * iabs gt ≤ 164 * 1010 * 149 ^ tn * 2 ^ 255)
    (hc2 : (164 * 1010 : Int) * 149 ^ (t0 - 1) < 2 ^ (k0 - 255) * 148745 * 100 ^ (t0 - 1)) :
    False := by
  have hgtge : 2 ^ (k - tn) ≤ iabs gt := by
    have h2 := Int.mul_le_mul_of_nonneg_left (by
        unfold iabs
        omega : 1 ≤ iabs gk) (ipow_nn (by decide : (0 : Int) < 2) (k - tn))
    rwa [Int.mul_one, ← iabs_mul_nonneg (ipow_nn (by decide) (k - tn)), hgk] at h2
  have hpow2 : (2 : Int) ^ (k - tn) * 200 ^ tn = 2 ^ k * 100 ^ tn := by
    rw [pow200_split, ← Int.mul_assoc, ← Int.pow_add, Nat.sub_add_cancel htnle]
  have hge1 : (148745 : Int) * 2 ^ k * 100 ^ tn ≤ 164 * 1010 * 149 ^ tn * 2 ^ 255 := by
    have h1 :=
      Int.mul_le_mul_of_nonneg_left hgtge
        (Int.mul_nonneg (by decide : (0 : Int) ≤ 148745) (ipow_nn (by decide : (0 : Int) < 200) tn))
    rw [show (148745 : Int) * 200 ^ tn * 2 ^ (k - tn) = 148745 * (2 ^ (k - tn) * 200 ^ tn) by
      ac_rfl, hpow2,
      show (148745 : Int) * (2 ^ k * 100 ^ tn) = 148745 * 2 ^ k * 100 ^ tn by ac_rfl] at h1
    exact Int.le_trans h1 hgtB
  have hpowk : (2 : Int) ^ (k0 - 255) * 2 ^ 255 ≤ 2 ^ k := by
    rw [← Int.pow_add, Nat.sub_add_cancel hk255]
    exact int_pow2_mono hk0
  have hP255 : (0 : Int) < 2 ^ 255 := int_pow_pos (by decide) 255
  generalize (2 : Int) ^ 255 = P255 at hP255 hge1 hpowk
  have hrat := pow_int_mono_ratio (by decide : (0 : Int) < 100) (by decide : (100 : Int) ≤ 149) htm
  have hA := Int.mul_le_mul_of_nonneg_right hge1 (ipow_nn (by decide : (0 : Int) < 100) (t0 - 1))
  have hB :=
    Int.mul_le_mul_of_nonneg_left hrat
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 164 * 1010) (Int.le_of_lt hP255))
  have hC :=
    Int.mul_lt_mul_of_pos_right hc2
      (Int.mul_pos hP255 (int_pow_pos (by decide : (0 : Int) < 100) tn))
  have hD := Int.mul_le_mul_of_nonneg_left hpowk
    (Int.mul_nonneg (by decide : (0 : Int) ≤ 148745)
      (Int.mul_nonneg (ipow_nn (by decide : (0 : Int) < 100) tn)
        (ipow_nn (by decide : (0 : Int) < 100) (t0 - 1))))
  rw [show (164 * 1010 : Int) * 149 ^ tn * P255 * 100 ^ (t0 - 1) =
    164 * 1010 * P255 * (100 ^ (t0 - 1) * 149 ^ tn) by ac_rfl] at hA
  rw [show (164 * 1010 : Int) * P255 * (149 ^ (t0 - 1) * 100 ^ tn) =
    164 * 1010 * 149 ^ (t0 - 1) * (P255 * 100 ^ tn) by ac_rfl] at hB
  rw [show (2 : Int) ^ (k0 - 255) * 148745 * 100 ^ (t0 - 1) * (P255 * 100 ^ tn) =
    148745 * (100 ^ tn * 100 ^ (t0 - 1)) * (2 ^ (k0 - 255) * P255) by grind] at hC
  rw [show (148745 : Int) * (100 ^ tn * 100 ^ (t0 - 1)) * 2 ^ k =
    148745 * 2 ^ k * 100 ^ tn * 100 ^ (t0 - 1) by ac_rfl] at hD
  exact Int.lt_irrefl _ (Int.lt_of_le_of_lt (Int.le_trans hA hB) (Int.lt_of_lt_of_le hC hD))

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
  have h510 : (2 : Int) ^ 255 * 2 ^ 255 = 2 ^ 510 := by rw [← Int.pow_add]
  have h510k : (2 : Int) ^ (510 + k0) = 2 ^ 510 * 2 ^ k0 := Int.pow_add 2 510 k0
  rw [h510k] at hc3
  have hP255 : (0 : Int) ≤ 2 ^ 255 := ipow_nn (by decide) 255
  have hP510 : (0 : Int) < 2 ^ 510 := int_pow_pos (by decide) 510
  generalize (2 : Int) ^ 255 = P255 at hP255 h510 hftB hgtB
  generalize (2 : Int) ^ 510 = P510 at hP510 h510 hremPos hc3
  let D0 : Int := 46049 * 148745 * 20000 ^ (t0 - 1) * 2 ^ k0
  let T1 : Int := 69 * 1010 * (164 * 1010) * 22201 ^ (t0 - 1) * P510
  let rem : Int := 2 ^ lim * D0 - T1
  have hD0pos : 0 < D0 :=
    Int.mul_pos (Int.mul_pos (by decide) (int_pow_pos (by decide) (t0 - 1)))
      (int_pow_pos (by decide) k0)
  have hT1pos : 0 < T1 :=
    Int.mul_pos (Int.mul_pos (by decide) (int_pow_pos (by decide) (t0 - 1))) hP510
  have h2m_ge : (2 : Int) ^ (k - tn) ≤ 2 ^ (2 * m) := int_pow2_mono (by omega)
  have h2k_ge : (2 : Int) ^ k0 ≤ 2 ^ k := int_pow2_mono hk0
  have hrat :=
    pow_int_mono_ratio (by decide : (0 : Int) < 20000) (by decide : (20000 : Int) ≤ 22201) htm
  have hp200 := pow200_sq tn
  have hp149 := pow149_sq tn
  have hgt_ge2m : 2 ^ m ≤ iabs gt := by
    have h2 := Int.mul_le_mul_of_nonneg_left (by
        unfold iabs
        omega : 1 ≤ iabs fk) (ipow_nn (by decide : (0 : Int) < 2) m)
    rwa [Int.mul_one, ← iabs_mul_nonneg (ipow_nn (by decide) m), hfk] at h2
  have hfkSq : 148745 * 148745 * 20000 ^ tn * 2 ^ k * (iabs fk * iabs fk) ≤
      164 * 1010 * (164 * 1010) * 22201 ^ tn * P510 := by
    have hgtSq := Int.mul_le_mul hgtB hgtB
      (Int.mul_nonneg
        (Int.mul_nonneg (by decide : (0 : Int) ≤ 148745)
          (ipow_nn (by decide : (0 : Int) < 200) tn)) (iabs_nonneg gt))
      (Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 164 *
        1010) (ipow_nn (by decide : (0 : Int) < 149) tn)) hP255)
    have hgtF : iabs gt * iabs gt = 2 ^ (2 * m) * (iabs fk * iabs fk) := by
      have h1 : iabs gt = 2 ^ m * iabs fk := by rw [← iabs_mul_nonneg (ipow_nn (by decide) m), hfk]
      rw [h1, show 2 * m = m + m by omega, Int.pow_add]
      grind
    have hlo := Int.mul_le_mul_of_nonneg_left
      (Int.mul_le_mul_of_nonneg_right h2m_ge (Int.mul_nonneg (iabs_nonneg fk) (iabs_nonneg fk)))
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 148745 * 148745)
        (Int.mul_nonneg (ipow_nn (by decide : (0 : Int) < 200) tn)
          (ipow_nn (by decide : (0 : Int) < 200) tn)))
    have hktn : (2 : Int) ^ (k - tn) * 2 ^ tn = 2 ^ k := by
      rw [← Int.pow_add, Nat.sub_add_cancel htnle]
    have hlo' : 148745 * 148745 * 20000 ^ tn * 2 ^ k * (iabs fk * iabs fk) ≤
        148745 * 200 ^ tn * iabs gt * (148745 * 200 ^ tn * iabs gt) := by
      rwa [show 148745 * 148745 * (200 ^ tn * 200 ^ tn) * (2 ^ (k - tn) * (iabs fk * iabs fk)) =
          148745 * 148745 * 20000 ^ tn * 2 ^ k * (iabs fk * iabs fk) by
            rw [hp200, ← hktn]
            ac_rfl,
        show 148745 * 148745 * (200 ^ tn * 200 ^ tn) * (2 ^ (2 * m) * (iabs fk * iabs fk)) =
          148745 * 200 ^ tn * iabs gt * (148745 * 200 ^ tn * iabs gt) by
            rw [← hgtF]
            ac_rfl] at hlo
    have eR2 : (164 * 1010 : Int) * 149 ^ tn * P255 * (164 * 1010 * 149 ^ tn * P255) =
        164 * 1010 * (164 * 1010) * 22201 ^ tn * P510 := by
          rw [← hp149, ← h510]
          ac_rfl
    exact Int.le_trans hlo' (eR2 ▸ hgtSq)
  have hfkRem : D0 * iabs fk < rem := by
    have h1 := Int.mul_le_mul_of_nonneg_left hfkSq
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 46049 * 46049)
        (Int.mul_nonneg (ipow_nn (by decide : (0 : Int) < 20000) (t0 - 1))
          (Int.mul_nonneg (ipow_nn (by decide : (0 : Int) < 20000) (t0 -
            1)) (ipow_nn (by decide : (0 : Int) < 2) k0))))
    have h2 := Int.mul_le_mul_of_nonneg_right h2k_ge
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 46049 * 46049 * (148745 * 148745))
        (Int.mul_nonneg (ipow_nn (by decide : (0 : Int) < 20000) tn)
          (Int.mul_nonneg (ipow_nn (by decide : (0 : Int) < 20000) (t0 - 1))
            (Int.mul_nonneg (ipow_nn (by decide : (0 : Int) < 20000) (t0 - 1))
              (Int.mul_nonneg (ipow_nn (by decide : (0 : Int) < 2) k0)
                (Int.mul_nonneg (iabs_nonneg fk) (iabs_nonneg fk)))))))
    have h3 := Int.mul_le_mul_of_nonneg_left hrat
      (Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 46049 * 46049 *
        (164 * 1010 * (164 * 1010))) (Int.le_of_lt hP510))
        (Int.mul_nonneg (ipow_nn (by decide : (0 : Int) < 20000) (t0 -
          1)) (ipow_nn (by decide : (0 : Int) < 2) k0)))
    have h4 := Int.mul_lt_mul_of_pos_right hc3 (int_pow_pos (by decide : (0 : Int) < 20000) tn)
    have hsqLt : D0 * iabs fk * (D0 * iabs fk) < rem * rem := by
      refine int_lt_of_mul_pos (int_pow_pos (by decide : (0 : Int) < 20000) tn) ?_
      have h2' : 20000 ^ tn * (D0 * iabs fk * (D0 * iabs fk)) ≤
          46049 * 46049 * (20000 ^ (t0 - 1) * (20000 ^ (t0 - 1) * 2 ^ k0)) *
            (148745 * 148745 * 20000 ^ tn * 2 ^ k * (iabs fk * iabs fk)) := by
        dsimp only [D0]
        rwa [show (2 : Int) ^ k0 * (46049 * 46049 * (148745 * 148745) * (20000 ^ tn *
          (20000 ^ (t0 - 1) * (20000 ^ (t0 - 1) * (2 ^ k0 * (iabs fk * iabs fk)))))) =
          20000 ^ tn * (46049 * 148745 * 20000 ^ (t0 - 1) * 2 ^ k0 * iabs fk *
            (46049 * 148745 * 20000 ^ (t0 - 1) * 2 ^ k0 * iabs fk)) by ac_rfl,
          show (2 : Int) ^ k *
            (46049 * 46049 * (148745 * 148745) * (20000 ^ tn * (20000 ^ (t0 - 1) *
            (20000 ^ (t0 - 1) * (2 ^ k0 * (iabs fk * iabs fk)))))) =
          46049 * 46049 * (20000 ^ (t0 - 1) * (20000 ^ (t0 - 1) * 2 ^ k0)) *
            (148745 * 148745 * 20000 ^ tn * 2 ^ k * (iabs fk * iabs fk)) by ac_rfl] at h2
      have h1' := Int.le_trans h2' h1
      have h3' : 46049 * 46049 * (20000 ^ (t0 - 1) * (20000 ^ (t0 - 1) * 2 ^ k0)) *
          (164 * 1010 * (164 * 1010) * 22201 ^ tn * P510) ≤
          46049 * 46049 * (164 * 1010) * (164 * 1010) * 22201 ^ (t0 - 1) * 20000 ^ (t0 - 1) *
            (P510 * 2 ^ k0) * 20000 ^ tn := by
        rwa [show (46049 * 46049 : Int) * (164 * 1010 * (164 * 1010)) * P510 *
          (20000 ^ (t0 - 1) * 2 ^ k0) *
            (20000 ^ (t0 - 1) * 22201 ^ tn) =
          46049 * 46049 * (20000 ^ (t0 - 1) * (20000 ^ (t0 - 1) * 2 ^ k0)) *
            (164 * 1010 * (164 * 1010) * 22201 ^ tn * P510) by ac_rfl,
          show (46049 * 46049 : Int) * (164 * 1010 * (164 * 1010)) * P510 *
            (20000 ^ (t0 - 1) * 2 ^ k0) *
            (22201 ^ (t0 - 1) * 20000 ^ tn) =
          46049 * 46049 * (164 * 1010) * (164 * 1010) * 22201 ^ (t0 - 1) * 20000 ^ (t0 - 1) *
            (P510 * 2 ^ k0) * 20000 ^ tn by ac_rfl] at h3
      exact Int.lt_of_le_of_lt (Int.le_trans h1' h3') (by
          dsimp only [rem, D0, T1]
          rw [Int.mul_comm (20000 ^ tn)]
          exact h4)
    by_cases hbad : rem ≤ D0 * iabs fk
    · have :=
        Int.mul_le_mul hbad hbad (Int.le_of_lt hremPos)
          (Int.mul_nonneg (Int.le_of_lt hD0pos) (iabs_nonneg fk))
      omega
    · omega
  have hfkLt : iabs fk < 2 ^ lim :=
    int_lt_of_mul_pos hD0pos (by
        dsimp only [rem] at hfkRem
        rw [Int.mul_comm (2 ^ lim)] at hfkRem
        omega)
  have hftDiv : 46049 * 148745 * 20000 ^ tn * 2 ^ k * iabs ft ≤
      69 * 1010 * (164 * 1010) * 22201 ^ tn * P510 * 2 ^ (r + 1) := by
    have hfg := Int.mul_le_mul hftB hgtB
      (Int.mul_nonneg
        (Int.mul_nonneg (by decide : (0 : Int) ≤ 148745)
          (ipow_nn (by decide : (0 : Int) < 200) tn)) (iabs_nonneg gt))
      (Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 69 *
        1010) (ipow_nn (by decide : (0 : Int) < 149) tn)) hP255)
    have hlo := Int.mul_le_mul_of_nonneg_left hgt_ge2m
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 46049 * 148745)
        (Int.mul_nonneg
          (Int.mul_nonneg (ipow_nn (by decide : (0 : Int) < 200) tn)
            (ipow_nn (by decide : (0 : Int) < 200) tn)) (iabs_nonneg ft)))
    have hmulR := Int.mul_le_mul_of_nonneg_right
      (Int.le_trans hlo (by rwa [show (46049 * 148745 : Int) * (200 ^ tn * 200 ^ tn * iabs ft) *
        iabs gt =
        46049 * 200 ^ tn * iabs ft * (148745 * 200 ^ tn * iabs gt) by ac_rfl]))
      (ipow_nn (by decide : (0 : Int) < 2) (r + 1))
    have hkpow : (2 : Int) ^ tn * 2 ^ m * 2 ^ (r + 1) = 2 ^ k := by
      rw [← Int.pow_add, ← Int.pow_add]
      congr 1
      omega
    rwa [show (46049 * 148745 : Int) * (200 ^ tn * 200 ^ tn * iabs ft) * 2 ^ m * 2 ^ (r + 1) =
        46049 * 148745 * 20000 ^ tn * 2 ^ k * iabs ft by
          rw [hp200, ← hkpow]
          ac_rfl,
      show (69 * 1010 : Int) * 149 ^ tn * P255 * (164 * 1010 * 149 ^ tn * P255) * 2 ^ (r + 1) =
        69 * 1010 * (164 * 1010) * 22201 ^ tn * P510 * 2 ^ (r + 1) by
          rw [← hp149, ← h510]
          ac_rfl] at hmulR
  have hftT1 : D0 * iabs ft ≤ T1 * 2 ^ (r + 1) := by
    have h1 :=
      Int.mul_le_mul_of_nonneg_right hftDiv (ipow_nn (by decide : (0 : Int) < 20000) (t0 - 1))
    have h2 := Int.mul_le_mul_of_nonneg_right h2k_ge
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 46049 * 148745)
        (Int.mul_nonneg (ipow_nn (by decide : (0 : Int) < 20000) tn)
          (Int.mul_nonneg (ipow_nn (by decide : (0 : Int) < 20000) (t0 - 1)) (iabs_nonneg ft))))
    have h3 := Int.mul_le_mul_of_nonneg_left hrat
      (Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 69 * 1010 *
        (164 * 1010)) (Int.le_of_lt hP510))
        (ipow_nn (by decide : (0 : Int) < 2) (r + 1)))
    refine Int.le_of_mul_le_mul_left ?_ (int_pow_pos (by decide : (0 : Int) < 20000) tn)
    dsimp only [D0, T1]
    rw [show (2 : Int) ^ k0 * (46049 * 148745 * (20000 ^ tn * (20000 ^ (t0 - 1) * iabs ft))) =
        20000 ^ tn * (46049 * 148745 * 20000 ^ (t0 - 1) * 2 ^ k0 * iabs ft) by ac_rfl,
      show (2 : Int) ^ k * (46049 * 148745 * (20000 ^ tn * (20000 ^ (t0 - 1) * iabs ft))) =
        46049 * 148745 * 20000 ^ tn * 2 ^ k * iabs ft * 20000 ^ (t0 - 1) by ac_rfl] at h2
    rw [show (69 * 1010 : Int) * (164 * 1010) * 22201 ^ tn * P510 * 2 ^ (r + 1) * 20000 ^ (t0 - 1) =
        69 * 1010 * (164 * 1010) * P510 * 2 ^ (r + 1) * (20000 ^ (t0 - 1) * 22201 ^ tn) by
          ac_rfl] at h1
    rw [show (69 * 1010 : Int) * (164 * 1010) * P510 * 2 ^ (r + 1) *
      (22201 ^ (t0 - 1) * 20000 ^ tn) =
        20000 ^ tn * (69 * 1010 * (164 * 1010) * 22201 ^ (t0 - 1) * P510 * 2 ^ (r + 1)) by
          ac_rfl] at h3
    exact Int.le_trans h2 (Int.le_trans h1 h3)
  have hgkLt : iabs gk < 2 ^ lim := by
    have hpm : (0 : Int) < 2 ^ m := int_pow_pos (by decide) m
    have hpr1 : (0 : Int) < 2 ^ (r + 1) := int_pow_pos (by decide) (r + 1)
    have hdiv : 2 ^ (r + 1) * gk = (2 * c + 1) * fk - ft :=
      Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hpm) (by
        have hp : (2 : Int) ^ (m + r + 1) = 2 ^ m * 2 ^ (r + 1) := by
          rw [← Int.pow_add, Nat.add_assoc]
        grind)
    have h2c : 2 * c + 1 ≤ 2 ^ (r + 1) := by
      rw [Int.pow_succ]
      omega
    have habs : 2 ^ (r + 1) * iabs gk ≤ 2 ^ (r + 1) * iabs fk + iabs ft := by
      rw [← iabs_mul_nonneg (Int.le_of_lt hpr1), hdiv,
        show (2 * c + 1) * fk - ft = (2 * c + 1) * fk + -ft by omega]
      have htri := iabs_add_le ((2 * c + 1) * fk) (-ft)
      rw [iabs_mul_nonneg (by omega), iabs_neg] at htri
      have := Int.mul_le_mul_of_nonneg_right h2c (iabs_nonneg fk)
      omega
    have hmulD := Int.mul_le_mul_of_nonneg_left habs (Int.le_of_lt hD0pos)
    have hmulF := Int.mul_lt_mul_of_pos_left hfkRem hpr1
    have hadd := Int.add_lt_add_of_lt_of_le hmulF hftT1
    rw [show D0 * (2 ^ (r + 1) * iabs gk) = D0 * 2 ^ (r + 1) * iabs gk by ac_rfl,
      show D0 * (2 ^ (r + 1) * iabs fk + iabs ft) = 2 ^ (r + 1) * (D0 * iabs fk) + D0 * iabs ft by
        grind] at hmulD
    rw [show 2 ^ (r + 1) * rem + T1 * 2 ^ (r + 1) = D0 * 2 ^ (r + 1) * 2 ^ lim by
      rw [show rem = 2 ^ lim * D0 - T1 from rfl]
      grind] at hadd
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
    have := Nat.mod_lt z (by decide : 0 < p25519)
    omega
  have hinit : sgNorm p25519 ↑(z % p25519) ≤ 1010 * 2 ^ 255 :=
    sgNorm_init_bound (by decide) (by decide) (by omega) (by omega)
  have hpr := divstep2Iter_props k 1 p25519 ↑(z % p25519) rfl rfl
  have hex := divstep2Iter_excursion p25519 ↑(z % p25519) rfl k
  rcases hIt : divstep2Iter k 1 p25519 ↑(z % p25519) with ⟨dk, fk, gk, mk⟩
  simp only [hIt] at hpr hex ⊢
  by_cases hgz : gk = 0
  · subst hgz
    have h2l : (2 : Int) ≤ 2 ^ lim := by simpa using int_pow2_mono hlim
    rcases divstep2Iter_f_unit_of_g_zero hSG hz0 hk590 hIt with rfl | rfl <;> unfold iabs <;> omega
  · rcases hex with ⟨_, ft, gt, tn, _, htnle, hnorm, hcases⟩
    have hnorm0 : 200 ^ tn * sgNorm ft gt ≤ 149 ^ tn * (1010 * 2 ^ 255) :=
      Int.le_trans hnorm
        (Int.mul_le_mul_of_nonneg_left hinit (ipow_nn (by decide : (0 : Int) < 149) tn))
    have hftB : 46049 * 200 ^ tn * iabs ft ≤ 69 * 1010 * 149 ^ tn * 2 ^ 255 := by
      have h1 :=
        Int.mul_le_mul_of_nonneg_left (sgNorm_f_bound ft gt)
          (ipow_nn (by decide : (0 : Int) < 200) tn)
      have h2 := Int.mul_le_mul_of_nonneg_left hnorm0 (by decide : (0 : Int) ≤ 69)
      rw [show (200 : Int) ^ tn * (46049 * iabs ft) = 46049 * 200 ^ tn * iabs ft by ac_rfl,
        show (200 : Int) ^ tn * (69 * sgNorm ft gt) = 69 * (200 ^ tn * sgNorm ft gt) by
          ac_rfl] at h1
      rw [show ∀ P : Int,
        (69 : Int) * (149 ^ tn * (1010 * P)) = 69 * 1010 * 149 ^ tn * P from fun _ => by
          ac_rfl] at h2
      exact Int.le_trans h1 h2
    have hgtB : 148745 * 200 ^ tn * iabs gt ≤ 164 * 1010 * 149 ^ tn * 2 ^ 255 := by
      have h1 :=
        Int.mul_le_mul_of_nonneg_left (sgNorm_g_bound ft gt)
          (ipow_nn (by decide : (0 : Int) < 200) tn)
      have h2 := Int.mul_le_mul_of_nonneg_left hnorm0 (by decide : (0 : Int) ≤ 164)
      rw [show (200 : Int) ^ tn * (148745 * iabs gt) = 148745 * 200 ^ tn * iabs gt by ac_rfl,
        show (200 : Int) ^ tn * (164 * sgNorm ft gt) = 164 * (200 ^ tn * sgNorm ft gt) by
          ac_rfl] at h1
      rw [show ∀ P : Int,
        (164 : Int) * (149 ^ tn * (1010 * P)) = 164 * 1010 * 149 ^ tn * P from fun _ => by
          ac_rfl] at h2
      exact Int.le_trans h1 h2
    have ⟨_, hc1n, hk255, hc2n, hremn, hc3n⟩ := checkThresholdNat_elim hchk
    by_cases hge : t0 ≤ tn
    · have hc1 : (69 * 1010 : Int) * 149 ^ t0 * 2 ^ 255 < 2 ^ lim * 46049 * 200 ^ t0 := by
        have h := Int.ofNat_lt.mpr hc1n
        simp only [Int.natCast_mul, Int.natCast_pow] at h
        exact h
      have ⟨hftLt, hgtLt⟩ := sg_threshold_ge hge hftB hgtB hc1
      rcases hcases with ⟨_, hfk, hgk⟩ | ⟨m, r, c, _, _, _, hc0, hcM, _, hfk, hgk⟩
      · have hp2 : (1 : Int) ≤ 2 ^ (k - tn) := int_pow_pos (by decide) (k - tn)
        have h1 := Int.mul_le_mul_of_nonneg_right hp2 (iabs_nonneg gk)
        rw [Int.one_mul, ← iabs_mul_nonneg (ipow_nn (by decide) (k - tn)), hgk] at h1
        exact ⟨hfk.symm ▸ hftLt, Int.lt_of_le_of_lt h1 hgtLt⟩
      · have hfkLt : iabs fk < 2 ^ lim := by
          have hp2 : (1 : Int) ≤ 2 ^ m := int_pow_pos (by decide) m
          have h1 := Int.mul_le_mul_of_nonneg_right hp2 (iabs_nonneg fk)
          rw [Int.one_mul, ← iabs_mul_nonneg (ipow_nn (by decide) m), hfk] at h1
          exact Int.lt_of_le_of_lt h1 hgtLt
        have hpm : (0 : Int) < 2 ^ m := int_pow_pos (by decide) m
        have hpr1 : (0 : Int) < 2 ^ (r + 1) := int_pow_pos (by decide) (r + 1)
        have hdiv : 2 ^ (r + 1) * gk = (2 * c + 1) * fk - ft :=
          Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hpm) (by
            have hp : (2 : Int) ^ (m + r + 1) = 2 ^ m * 2 ^ (r + 1) := by
              rw [← Int.pow_add, Nat.add_assoc]
            grind)
        have h2c : 2 * c + 1 ≤ 2 ^ (r + 1) - 1 := by
          rw [Int.pow_succ]
          omega
        have habs : 2 ^ (r + 1) * iabs gk ≤ (2 ^ (r + 1) - 1) * iabs fk + iabs ft := by
          rw [← iabs_mul_nonneg (Int.le_of_lt hpr1), hdiv,
            show (2 * c + 1) * fk - ft = (2 * c + 1) * fk + -ft by omega]
          have htri := iabs_add_le ((2 * c + 1) * fk) (-ft)
          rw [iabs_mul_nonneg (by omega), iabs_neg] at htri
          have := Int.mul_le_mul_of_nonneg_right h2c (iabs_nonneg fk)
          omega
        have hlt1 :=
          Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hfkLt)
            (by omega : (0 : Int) ≤ 2 ^ (r + 1) - 1)
        have hadd := Int.add_lt_add_of_le_of_lt hlt1 hftLt
        rw [show (2 ^ (r + 1) - 1) * (2 : Int) ^ lim + 2 ^ lim = 2 ^ (r + 1) * 2 ^ lim by
          grind] at hadd
        exact ⟨hfkLt, int_lt_of_mul_pos hpr1 (Int.lt_of_le_of_lt habs hadd)⟩
    · have htm : tn ≤ t0 - 1 := by omega
      rcases hcases with ⟨_, _, hgk⟩ | ⟨m, r, c, _, hrm, hkEq, hc0, hcM, _, hfk, hgk⟩
      · exact False.elim (sg_threshold_lt_case1 hk0 hk255 htnle htm hgz hgk hgtB
          (by
            have h := Int.ofNat_lt.mpr hc2n
            simp only [Int.natCast_mul, Int.natCast_pow] at h
            exact h))
      · have hremPos : 0 < (2 : Int) ^ lim * (46049 * 148745 * 20000 ^ (t0 - 1) * 2 ^ k0) -
            69 * 1010 * (164 * 1010) * 22201 ^ (t0 - 1) * 2 ^ 510 :=
          Int.sub_pos.mpr (by
              have h := Int.ofNat_lt.mpr hremn
              simp only [Int.natCast_mul, Int.natCast_pow] at h
              exact h)
        have hc3 := Int.ofNat_lt.mpr hc3n
        simp only [Int.natCast_mul, Int.ofNat_sub (Nat.le_of_lt hremn), Int.natCast_pow] at hc3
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
    rw [hconv.2]
    rcases hconv.1 with h1 | h1 <;> rw [h1] <;> decide
  rw [hunit, Int.mul_one] at hbk
  have hpow : (2 : Int) ^ (safeGcdSteps590 - k) < 2 ^ lim := by
    have hle := int_pow2_mono (show safeGcdSteps590 - k + 1 ≤ lim by omega)
    rw [Int.pow_succ] at hle
    have := int_pow_pos (by decide : (0 : Int) < 2) (safeGcdSteps590 - k)
    omega
  have := iabs_nonneg fk
  have := iabs_nonneg gk
  exact ⟨by omega, by omega⟩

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
    have := Nat.mod_lt z (by decide : 0 < p25519)
    have : (p25519 : Int) < 2 ^ 255 := by decide
    have hpow : (2 : Int) ^ 255 ≤ 2 ^ (32 * (min ((19 - i) / 2 + 2) 8 + 1) - 1) :=
      int_pow2_mono (by omega)
    have hmax : max (iabs p25519) (iabs ↑(z % p25519)) < 2 ^ 255 := by
      unfold iabs
      omega
    exact ⟨by omega, by omega⟩
  · dsimp only
    by_cases hi12 : i < 12
    · rw [show 32 * (min ((19 - i) / 2 + 2) 8 + 1) - 1 = 223 by omega]
      exact divstep2_bound_of_threshold hSG hz0 (k0 := 300) (t0 := 77) (by omega)
        (by
          unfold safeGcdSteps590
          omega) (by decide) thresholds_ok.1
    · by_cases hi14 : i < 14
      · rw [show 32 * (min ((19 - i) / 2 + 2) 8 + 1) - 1 = 191 by omega]
        exact divstep2_bound_of_threshold hSG hz0 (k0 := 360) (t0 := 153) (by omega)
          (by
            unfold safeGcdSteps590
            omega) (by decide) thresholds_ok.2.1
      · by_cases hi15 : i = 14
        · rw [show 32 * (min ((19 - i) / 2 + 2) 8 + 1) - 1 = 159 by omega]
          exact divstep2_bound_of_threshold hSG hz0 (k0 := 420) (t0 := 228) (by omega)
            (by
              unfold safeGcdSteps590
              omega) (by decide) thresholds_ok.2.2
        · exact divstep2_bound_of_backward hSG hz0 (by
            unfold safeGcdSteps590
            omega)
            (by
              unfold safeGcdSteps590
              omega)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
