/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpqMat
public import LeanQbe.T.Examples.Flint.Spec.FmpqMatFull
public import LeanQbe.T.Examples.Flint.Spec.CaDeps
public import LeanQbe.T.Examples.Flint.Proofs.MatrixCharpolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
public import LeanQbe.T.Examples.Flint.Proofs.FmpqMatBrOom
public import LeanQbe.T.Examples.Flint.Proofs.FmpqMatCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Data.Rat.Lemmas

/-!
# Exact Determinant WP Proof (`fmpq_mat_det`) via Gaussian Elimination
  (`Flint/Proofs/FmpqMatDet.lean`)

Zero-Mathlib, `<= std3`, `0`-`sorry` FrameCalc WP soundness (`set_option framecalc.check true`)
for `fmpq_mat_det` (`fmpqMatDetSpec`):
* Lifts `Ref.Poly.qMatDetFn` into `MatrixCharpolyMath.detC` via `CComplex.ofRat` to derive exact
  Gaussian-elimination invariance laws (`zero_col0`, `swap_rows`, `add_row_mul`,
    `expand_zero_col0`).
* Proves exact 4-region mark/release arena cleanup (`fmpq_mat_det_release4`), two-entry `BigRat`
  swap (`fmpq_mat_det_swap_cells`), modular inner loops (`fmpq_mat_det_swap_wp`,
  `fmpq_mat_det_elim_k_wp`, `fmpq_mat_det_elim_rows_wp`, `fmpq_mat_det_finish_wp`), and full
  `fmpq_mat_det_wp` (every declaration `< 350` LOC).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.FmpqMat
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

/-! ## 0. Direct Arithmetic & Bundled-Frame Micro-Helpers -/

private theorem fm_n_lt64 {n : Nat} (hn : n ≤ 0x00FFFFFF) : n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt hn (by decide)

private theorem fm_ofNat_le24 {n : Nat} (hn : n ≤ 0x00FFFFFF) : (BitVec.ofNat 64 n).toNat = n :=
  fk_ofNat64 (fm_n_lt64 hn)

private theorem fm_nn_lt48 {n : Nat} (hn : n ≤ 0x00FFFFFF) : n * n < 2 ^ 48 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul hn hn) (by decide)

private theorem fm_nn_lt64 {n : Nat} (hn : n ≤ 0x00FFFFFF) : n * n < 2 ^ 64 :=
  Nat.lt_trans (fm_nn_lt48 hn) (by decide)

private theorem fm_16_le64 {k : Nat} (hk : k < 2 ^ 48) : 16 * k ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hk (by decide)) (by decide))

private theorem fm_16_lt64 {k : Nat} (hk : k < 2 ^ 48) : 16 * k < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hk (by decide)) (by decide)

private theorem fm_add1_lt48 {x : BitVec 64} {m : Nat} (hx : x.toNat < m) (hm : m < 2 ^ 48) :
    (x + 1#64).toNat = x.toNat + 1 :=
  fk_add1_tn (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hx) hm) (by decide))

private theorem fm_add1_le24 {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : n ≤ 0x00FFFFFF) :
    (x + 1#64).toNat = x.toNat + 1 :=
  fm_add1_lt48 hx (Nat.lt_of_le_of_lt hn (by decide))

private theorem nat_row_col_lt {n r c : Nat} (hr : r < n) (hc : c < n) : r * n + c < n * n := by
  have h1 : (r + 1) * n ≤ n * n := Nat.mul_le_mul_right n hr
  rw [Nat.add_mul, Nat.one_mul] at h1
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc (r * n)) h1

private theorem nat_row_col_lt_row {n r1 r2 c1 c2 : Nat} (hr : r1 < r2) (hc1 : c1 < n) :
    r1 * n + c1 < r2 * n + c2 := by
  have h1 : (r1 + 1) * n ≤ r2 * n := Nat.mul_le_mul_right n hr
  rw [Nat.add_mul, Nat.one_mul] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc1 (r1 * n)) h1)
    (Nat.le_add_right _ _)

private theorem nat_row_col_inj {n r1 r2 c1 c2 : Nat} (hc1 : c1 < n) (hc2 : c2 < n)
    (h : r1 * n + c1 = r2 * n + c2) : r1 = r2 ∧ c1 = c2 := by
  have hr : r1 = r2 := by
    rcases Nat.lt_trichotomy r1 r2 with h1 | h1 | h1
    · exact absurd h (Nat.ne_of_lt (nat_row_col_lt_row h1 hc1))
    · exact h1
    · exact absurd h.symm (Nat.ne_of_lt (nat_row_col_lt_row h1 hc2))
  subst hr; exact ⟨rfl, Nat.add_left_cancel h⟩

private theorem fm_idx_bv {n : Nat} {r c : BitVec 64}
    (hn : (BitVec.ofNat 64 n).toNat = n) (hnn : n * n < 2 ^ 48)
    (hr : r.toNat < n) (hc : c.toNat < n) :
    (r * BitVec.ofNat 64 n + c).toNat = r.toNat * n + c.toNat := by
  have hrm : r.toNat * n < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right n (Nat.le_of_lt hr)) hnn) (by decide)
  have hrc : r.toNat * n + c.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_trans (nat_row_col_lt hr hc) hnn) (by decide)
  rw [BitVec.toNat_add, BitVec.toNat_mul, hn, Nat.mod_eq_of_lt hrm, Nat.mod_eq_of_lt hrc]

private theorem fm_ptr_rc {mPtr r c : BitVec 64} {n : Nat}
    (hn : (BitVec.ofNat 64 n).toNat = n) (hnn : n * n < 2 ^ 48)
    (hr : r.toNat < n) (hc : c.toNat < n) :
    mPtr + (r * BitVec.ofNat 64 n + c) * (16 : BitVec 64) =
      mPtr + BitVec.ofNat 64 (16 * (r.toNat * n + c.toNat)) := by
  change mPtr + (r * BitVec.ofNat 64 n + c) * 16#64 = _
  rw [bv64_ptr_add_mul16, fm_idx_bv hn hnn hr hc]

private theorem fm_add_sub_lt {a b c : Nat} (_hab : a < b) (hbc : c < b - a) : a + c < b :=
  Nat.add_comm c a ▸ Nat.lt_sub_iff_add_lt.mp hbc

private theorem fm_sub_add_cancel {a b : Nat} (h : a ≤ b) : a + (b - a) = b := by
  rw [Nat.add_comm, Nat.sub_add_cancel h]

private theorem fm_lt_of_le_sub {a b c : Nat} (hab : a ≤ b) (hbc : b < c) : b - a < c - a :=
  Nat.sub_lt_sub_right hab hbc

private theorem fm_sub_ne_zero {a b : Nat} (h : a < b) : b - a ≠ 0 :=
  Nat.ne_of_gt (Nat.sub_pos_of_lt h)

private theorem fm_lt_succ_iff_of_ne {c k : Nat} (hne : c ≠ k) : c < k ↔ c < k + 1 :=
  ⟨Nat.lt_succ_of_lt, fun h => fk_lt_succ_ne h hne⟩

/-- Bundled static tail frame carried across `fmpq_mat_det` copy, elimination, and finish phases. -/
private def DetTail (ctx pool arena det mat : BitVec 64) (ar ar4 : ArenaState) (M : FmpqMat)
    (R : Mem 64 → Prop) (st : PoolState) : Mem 64 → Prop :=
  BigRat.Slot det ⋆ FmpqMatAt st mat M ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
    FlintArenaAt arena ar4 ⋆ MemDom ar.retired ⋆ R

private theorem DetTail.mono {ctx pool arena det mat : BitVec 64} {ar ar4 : ArenaState}
    {M : FmpqMat} {R : Mem 64 → Prop} {st st' : PoolState} {m : Mem 64}
    (hExt : st.Extends st') (h : DetTail ctx pool arena det mat ar ar4 M R st m) :
    DetTail ctx pool arena det mat ar ar4 M R st' m := by
  unfold DetTail at h ⊢
  fsep_apply [FmpqMatAt.mono hExt] at h; fperm h

public section

/-! ## 1. Pure Gaussian-Elimination Determinant Lemmas (via `MatrixCharpolyMath.detC`) -/

/-- Trailing `(n - col) × (n - col)` submatrix starting at `(col, col)` of a flat row-major list. -/
def detSubMat (xs : List Rat) (n col i j : Nat) : Rat :=
  xs.getD ((col + i) * n + (col + j)) 0

theorem detC_ofRat_eq_qMatDetFn (n : Nat) (A : Nat → Nat → Rat) :
    detC n (fun i j => CComplex.ofRat (A i j)) = CComplex.ofRat (qMatDetFn n A) := by
  induction n generalizing A with
  | zero => rfl
  | succ m ih =>
    simp only [detC, qMatDetFn]
    have hsum : ∀ (f : Nat → Rat) (k : Nat),
        cSum (fun j => CComplex.ofRat (f j)) k = CComplex.ofRat (polyRatSum f k) := by
      intro f k; induction k with
      | zero => rfl
      | succ t iht => simp only [cSum, polyRatSum, iht, CComplex.ofRat_add_grind]
    rw [← hsum]
    apply cSum_congr; intro j _
    have hmin : detC m (matMinor (fun i j => CComplex.ofRat (A i j)) 0 j) =
        CComplex.ofRat (qMatDetFn m (qMatMinorFn A 0 j)) := by
      rw [← ih (qMatMinorFn A 0 j)]
      apply detC_congr; intro r c _ _
      unfold matMinor qMatMinorFn; simp only [Nat.not_lt_zero, ↓reduceIte]
    have hs : CComplex.ofRat (if j % 2 = 0 then 1 else -1) = cSign j := by
      unfold cSign; split
      · rfl
      · exact CComplex.ofRat_neg 1
    rw [hmin, CComplex.ofRat_mul_grind, CComplex.ofRat_mul_grind, hs]

private theorem qMatDetFn_eq_of_detC {n1 n2 : Nat} {A : Nat → Nat → Rat} {B : Nat → Nat → Rat}
    (h : detC n1 (fun i j => CComplex.ofRat (A i j)) =
      detC n2 (fun i j => CComplex.ofRat (B i j))) :
    qMatDetFn n1 A = qMatDetFn n2 B := by
  rw [detC_ofRat_eq_qMatDetFn, detC_ofRat_eq_qMatDetFn] at h
  exact CReal.ofRat_inj.mp (congrArg Prod.fst h)

theorem qMatDetFn_congr {n : Nat} {A B : Nat → Nat → Rat}
    (h : ∀ i j, i < n → j < n → A i j = B i j) : qMatDetFn n A = qMatDetFn n B :=
  qMatDetFn_eq_of_detC (detC_congr fun i j hi hj => by rw [h i j hi hj])

theorem qMatDetFn_zero_col0 {n : Nat} (hn : 1 ≤ n) {A : Nat → Nat → Rat}
    (hcol : ∀ i, i < n → A i 0 = 0) : qMatDetFn n A = 0 := by
  have h : detC n (fun i j => CComplex.ofRat (A i j)) = CComplex.ofRat (0 : Rat) :=
    detC_zero_col0 hn fun i hi => by rw [hcol i hi]; rfl
  rw [detC_ofRat_eq_qMatDetFn] at h
  exact CReal.ofRat_inj.mp (congrArg Prod.fst h)

theorem qMatDetFn_swap_rows {n r s : Nat} (hr : r < n) (hs : s < n) (hne : r ≠ s)
    (A : Nat → Nat → Rat) :
    qMatDetFn n (swapRows A r s) = -qMatDetFn n A := by
  have h1 : detC n (fun i j => CComplex.ofRat (swapRows A r s i j)) =
      detC n (swapRows (fun i j => CComplex.ofRat (A i j)) r s) :=
    detC_congr fun i j _ _ => by unfold swapRows; split <;> (try split) <;> rfl
  rw [detC_swap_rows hr hs hne, detC_ofRat_eq_qMatDetFn, detC_ofRat_eq_qMatDetFn] at h1
  have hneg : -CComplex.ofRat (qMatDetFn n A) = CComplex.ofRat (-qMatDetFn n A) :=
    (CComplex.ofRat_neg _).symm
  rw [hneg] at h1
  exact CReal.ofRat_inj.mp (congrArg Prod.fst h1)

theorem qMatDetFn_add_row_mul {n r s : Nat} (hr : r < n) (hs : s < n) (hne : r ≠ s)
    (c : Rat) (A : Nat → Nat → Rat) :
    qMatDetFn n (replaceRow A s (fun j => A s j + c * A r j)) = qMatDetFn n A := by
  have h1 : detC n (fun i j => CComplex.ofRat (replaceRow A s (fun j => A s j + c * A r j) i j)) =
      detC n (replaceRow (fun i j => CComplex.ofRat (A i j)) s
        (fun j => CComplex.ofRat (A s j) + CComplex.ofRat c * CComplex.ofRat (A r j))) :=
    detC_congr fun i j _ _ => by
      unfold replaceRow; split
      · rw [CComplex.ofRat_add_grind, CComplex.ofRat_mul_grind]
      · rfl
  rw [detC_add_row_mul hr hs hne] at h1
  exact qMatDetFn_eq_of_detC h1

theorem qMatDetFn_expand_zero_col0 {m : Nat} {A : Nat → Nat → Rat}
    (hcol : ∀ i, 1 ≤ i → i < m + 1 → A i 0 = 0) :
    qMatDetFn (m + 1) A = A 0 0 * qMatDetFn m (matMinor A 0 0) := by
  have hC : detC (m + 1) (fun i j => CComplex.ofRat (A i j)) =
      CComplex.ofRat (A 0 0) * detC m (fun i j => CComplex.ofRat (matMinor A 0 0 i j)) := by
    simp only [detC]
    rw [cSum_single _ (idx := 0) (Nat.succ_pos m)]
    · have hs0 : cSign 0 = 1 := rfl
      have hmin : detC m (matMinor (fun i j => CComplex.ofRat (A i j)) 0 0) =
          detC m (fun i j => CComplex.ofRat (matMinor A 0 0 i j)) :=
        detC_congr fun i j _ _ => by unfold matMinor; simp only [Nat.not_lt_zero, ↓reduceIte]
      rw [hs0, hmin]
      change CComplex.cMul (CComplex.cMul CComplex.one (CComplex.ofRat (A 0 0))) _ = _
      rw [CComplex.one_cMul]; rfl
    · intro j hj hne
      cases m with
      | zero => exact absurd (Nat.lt_one_iff.mp hj) hne
      | succ m' =>
        have hsub : detC (m' + 1) (matMinor (fun i j => CComplex.ofRat (A i j)) 0 j) = 0 := by
          apply detC_zero_col0 (Nat.succ_pos m')
          intro i hi; unfold matMinor
          have hjpos : 0 < j := Nat.pos_of_ne_zero hne
          simp only [Nat.not_lt_zero, ↓reduceIte, hjpos]
          rw [hcol (i + 1) (Nat.succ_pos i) (Nat.succ_lt_succ hi)]; rfl
        rw [hsub]
        exact CComplex.cMul_zero _
  rw [detC_ofRat_eq_qMatDetFn, detC_ofRat_eq_qMatDetFn, ← CComplex.ofRat_mul_grind] at hC
  exact CReal.ofRat_inj.mp (congrArg Prod.fst hC)

theorem qMatDet_one {M : FmpqMat} (hr : M.rows = 1) (hc : M.cols = 1) (hwf : M.Wf) :
    qMatDet M = M.entries[0]'(by rw [hwf, hr, hc]; decide) := by
  have hlen : M.entries.length = 1 := by rw [hwf, hr, hc]
  unfold qMatDet; rw [hr]; simp only [qMatDetFn, polyRatSum, Nat.zero_mod, ↓reduceIte]
  have h0 : M.get 0 0 = M.entries[0]'(hlen ▸ Nat.zero_lt_one) := by
    unfold FmpqMat.get; simp only [Nat.zero_mul, Nat.add_zero]
    exact list_getD_lt (hlen ▸ Nat.zero_lt_one)
  rw [h0, Rat.zero_add, Rat.one_mul, Rat.mul_one]

private theorem list_getD_set {α : Type} [Inhabited α] (xs : List α) (i j : Nat) (v d : α)
    (hi : i < xs.length) :
    (xs.set i v).getD j d = if j = i then v else xs.getD j d := by
  by_cases hj : j < xs.length
  · rw [list_getD_lt (by rw [List.length_set]; exact hj), list_getD_lt hj]
    by_cases hji : j = i
    · subst hji; simp [List.getElem_set_self]
    · simp [hji, List.getElem_set_ne (Ne.symm hji)]
  · have hge := Nat.le_of_not_lt hj
    have hne : j ≠ i := Nat.ne_of_gt (Nat.lt_of_lt_of_le hi hge)
    rw [list_getD_eq_zero_of_le (by rw [List.length_set]; exact hge),
      list_getD_eq_zero_of_le hge]
    simp [hne]

private theorem det_swap_preserves {n col piv : Nat} {xs xs' : List Rat}
    (hcol : col < n) (hpiv : col < piv) (hpivLt : piv < n)
    (hswap : ∀ r c, r < n → c < n →
      xs'.getD (r * n + c) 0 =
        if col ≤ c ∧ r = col then xs.getD (piv * n + c) 0
        else if col ≤ c ∧ r = piv then xs.getD (col * n + c) 0
        else xs.getD (r * n + c) 0) :
    qMatDetFn (n - col) (detSubMat xs' n col) = -qMatDetFn (n - col) (detSubMat xs n col) := by
  have hEq : qMatDetFn (n - col) (detSubMat xs' n col) =
      qMatDetFn (n - col) (swapRows (detSubMat xs n col) 0 (piv - col)) := by
    apply qMatDetFn_congr; intro i j hi hj
    unfold detSubMat swapRows
    rw [hswap (col + i) (col + j) (fm_add_sub_lt hcol hi) (fm_add_sub_lt hcol hj)]
    by_cases hi0 : i = 0
    · subst hi0
      have hc1 : col ≤ col + j ∧ col + 0 = col := ⟨Nat.le_add_right col j, Nat.add_zero col⟩
      simp only [hc1, and_self, ↓reduceIte]
      rw [fm_sub_add_cancel (Nat.le_of_lt hpiv)]
    · by_cases hiP : i = piv - col
      · subst hiP
        have hrEq : col + (piv - col) = piv := fm_sub_add_cancel (Nat.le_of_lt hpiv)
        have hne : piv ≠ col := Nat.ne_of_gt hpiv
        have hle : col ≤ col + j := Nat.le_add_right col j
        simp only [hi0, hrEq, hne, hle, and_false, and_self, ↓reduceIte, Nat.add_zero]
      · have hne1 : col + i ≠ col :=
          fun h => hi0 (Nat.add_left_cancel (h.trans (Nat.add_zero col).symm))
        have hne2 : col + i ≠ piv := fun h => hiP (Nat.eq_sub_of_add_eq (Nat.add_comm i col ▸ h))
        simp only [hi0, hiP, hne1, hne2, and_false, ↓reduceIte]
  rw [hEq]
  exact qMatDetFn_swap_rows (Nat.sub_pos_of_lt hcol) (fm_lt_of_le_sub (Nat.le_of_lt hpiv) hpivLt)
    (Ne.symm (fm_sub_ne_zero hpiv)) (detSubMat xs n col)

private theorem det_elim_row_preserves {n col row : Nat} {xs xs' : List Rat} {qPiv qEl : Rat}
    (hcol : col < n) (hrowGt : col < row) (hrowLt : row < n)
    (hpivNe : qPiv ≠ 0)
    (hpivEq : xs.getD (col * n + col) 0 = qPiv)
    (helEq : xs.getD (row * n + col) 0 = qEl)
    (hstep : ∀ r c, r < n → c < n →
      xs'.getD (r * n + c) 0 =
        if r = row ∧ c = col then 0
        else if r = row ∧ col + 1 ≤ c then
          xs.getD (r * n + c) 0 - (qEl / qPiv) * xs.getD (col * n + c) 0
        else xs.getD (r * n + c) 0) :
    qMatDetFn (n - col) (detSubMat xs' n col) = qMatDetFn (n - col) (detSubMat xs n col) := by
  have hEq : qMatDetFn (n - col) (detSubMat xs' n col) =
      qMatDetFn (n - col) (replaceRow (detSubMat xs n col) (row - col)
        (fun j => detSubMat xs n col (row - col) j + (-(qEl / qPiv)) * detSubMat xs n col 0 j)) :=
          by
    apply qMatDetFn_congr; intro i j hi hj
    unfold detSubMat replaceRow
    rw [hstep (col + i) (col + j) (fm_add_sub_lt hcol hi) (fm_add_sub_lt hcol hj)]
    by_cases hir : i = row - col
    · subst hir
      have hrEq : col + (row - col) = row := fm_sub_add_cancel (Nat.le_of_lt hrowGt)
      simp only [↓reduceIte, hrEq]
      by_cases hj0 : j = 0
      · subst hj0
        simp only [Nat.add_zero, and_self, ↓reduceIte]
        rw [hpivEq, helEq, Rat.neg_mul, Rat.div_mul_cancel hpivNe, Rat.add_neg_cancel]
      · have hne : col + j ≠ col :=
          fun h => hj0 (Nat.add_left_cancel (h.trans (Nat.add_zero col).symm))
        have hge : col + 1 ≤ col + j := Nat.add_le_add_left (Nat.pos_of_ne_zero hj0) col
        simp only [hne, hge, and_false, and_true, ↓reduceIte, Nat.add_zero]
        rw [Rat.neg_mul, ← Rat.sub_eq_add_neg]
    · have hne : col + i ≠ row := fun h => hir (Nat.eq_sub_of_add_eq (Nat.add_comm i col ▸ h))
      simp only [hir, hne, false_and, ↓reduceIte]
  rw [hEq]
  exact qMatDetFn_add_row_mul (Nat.sub_pos_of_lt hcol)
    (fm_lt_of_le_sub (Nat.le_of_lt hrowGt) hrowLt)
    (Ne.symm (fm_sub_ne_zero hrowGt)) (-(qEl / qPiv)) (detSubMat xs n col)

private theorem det_col_step_expand {n col : Nat} {xs : List Rat}
    (hcol : col < n)
    (hzeros : ∀ r, r < n → col + 1 ≤ r → xs.getD (r * n + col) 0 = 0) :
    qMatDetFn (n - col) (detSubMat xs n col) =
      xs.getD (col * n + col) 0 * qMatDetFn (n - (col + 1)) (detSubMat xs n (col + 1)) := by
  have hsub : n - col = (n - (col + 1)) + 1 := by
    rw [Nat.sub_add_eq]; exact (Nat.sub_add_cancel (Nat.sub_pos_of_lt hcol)).symm
  rw [hsub, qMatDetFn_expand_zero_col0]
  · rw [show detSubMat xs n col 0 0 = xs.getD (col * n + col) 0 from by
      unfold detSubMat; simp]
    congr 1
    apply qMatDetFn_congr; intro i j hi hj
    unfold matMinor detSubMat; simp only [Nat.not_lt_zero, ↓reduceIte]
    rw [Nat.add_right_comm col 1 i, Nat.add_assoc col i 1,
      Nat.add_right_comm col 1 j, Nat.add_assoc col j 1]
  · intro i hi1 hiLt
    unfold detSubMat; rw [Nat.add_zero]
    rw [← hsub] at hiLt
    exact hzeros (col + i) (fm_add_sub_lt hcol hiLt) (Nat.add_le_add_left hi1 col)

/-! ## 2. 4-Region Mark/Release Cleanup & Two-Entry `BigRat` Swap Helper -/

private theorem fmpq_mat_det_release4 {arena : BitVec 64} {ar ar1 ar2 ar3 ar4 : ArenaState}
    {mPtr acc fac prod : BitVec 64} {d1 d2 d3 d4 : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hwf4 : ar4.Wf)
    (h1 : ar1 = ar.clearRetired.bump d1)
    (h2 : ar2 = ar1.bump d2)
    (h3 : ar3 = ar2.bump d3)
    (h4 : ar4 = ar3.bump d4)
    (hmP : d1 > 0 → mPtr = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hacc : d2 > 0 → acc = ar.bufPtr + BitVec.ofNat 64 (ar.top + d1))
    (hfac : d3 > 0 → fac = ar.bufPtr + BitVec.ofNat 64 (ar.top + d1 + d2))
    (hprod : d4 > 0 → prod = ar.bufPtr + BitVec.ofNat 64 (ar.top + d1 + d2 + d3))
    (hm : (FlintArenaAt arena ar4 ⋆
      MemDom (inRange mPtr d1) ⋆ MemDom (inRange acc d2) ⋆
      MemDom (inRange fac d3) ⋆ MemDom (inRange prod d4) ⋆
      MemDom ar.retired ⋆ R) m) :
    storeOk m i64 (arena + 8#64) ∧
    (FlintArenaAt arena ar ⋆ R) (storeMem m i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have htop4 : ar4.top = ar.top + d1 + d2 + d3 + d4 := by
    rw [h4, h3, h2, h1]; simp [ArenaState.bump, ArenaState.clearRetired, Nat.add_assoc]
  have htop4' : ar4.top = ar.top + (d1 + d2 + d3 + d4) := by
    rw [htop4, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
  have hbuf4 : ar4.bufPtr = ar.bufPtr := by rw [h4, h3, h2, h1]; rfl
  have hcap4 : ar4.cap = ar.cap := by rw [h4, h3, h2, h1]; rfl
  have hret4 : ar4.retired = fun _ => False := by rw [h4, h3, h2, h1]; rfl
  have har4Lt : ar4.top < 2 ^ 58 := Nat.lt_of_le_of_lt hwf4.1 hwf4.2.1
  have hsumLt : d1 + d2 + d3 + d4 < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (htop4' ▸ Nat.le_add_left _ ar.top) har4Lt) (by decide)
  have hfit : d1 + d2 + d3 + d4 ≤ 2 ^ 64 := Nat.le_of_lt hsumLt
  have hfit3 : d1 + d2 + d3 ≤ 2 ^ 64 := Nat.le_trans (Nat.le_add_right _ d4) hfit
  have hfit2 : d1 + d2 ≤ 2 ^ 64 := Nat.le_trans (Nat.le_add_right _ d3) hfit3
  have hm12 := memDom_merge (fperm% hm : (MemDom (inRange mPtr d1) ⋆ MemDom (inRange acc d2) ⋆ _) m)
  have hm123 := memDom_merge (fperm% hm12 :
    (MemDom (fun k => inRange mPtr d1 k ∨ inRange acc d2 k) ⋆ MemDom (inRange fac d3) ⋆ _) m)
  have hm1234 := memDom_merge (fperm% hm123 :
    (MemDom (fun k => (inRange mPtr d1 k ∨ inRange acc d2 k) ∨ inRange fac d3 k) ⋆
     MemDom (inRange prod d4) ⋆ _) m)
  have hcov : ∀ k,
      (((inRange mPtr d1 k ∨ inRange acc d2 k) ∨ inRange fac d3 k) ∨ inRange prod d4 k) ∨
        ar4.retired k ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar4.top - ar.top) k := by
    intro k
    rw [hret4, htop4', Nat.add_sub_cancel_left]
    rw [inRange_add_iff hfit, inRange_add_iff hfit3, inRange_add_iff hfit2]
    have hp1 : ar.bufPtr + BitVec.ofNat 64 ar.top + BitVec.ofNat 64 d1 =
        ar.bufPtr + BitVec.ofNat 64 (ar.top + d1) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hp2 : ar.bufPtr + BitVec.ofNat 64 ar.top + BitVec.ofNat 64 (d1 + d2) =
        ar.bufPtr + BitVec.ofNat 64 (ar.top + d1 + d2) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
    have hp3 : ar.bufPtr + BitVec.ofNat 64 ar.top + BitVec.ofNat 64 (d1 + d2 + d3) =
        ar.bufPtr + BitVec.ofNat 64 (ar.top + d1 + d2 + d3) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.add_assoc, ← Nat.add_assoc]
    rw [hp1, hp2, hp3]
    have e1 : inRange mPtr d1 k ↔ inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) d1 k := by
      by_cases h : d1 = 0
      · subst h; simp [inRange_zero]
      · rw [hmP (Nat.pos_of_ne_zero h)]
    have e2 : inRange acc d2 k ↔ inRange (ar.bufPtr + BitVec.ofNat 64 (ar.top + d1)) d2 k := by
      by_cases h : d2 = 0
      · subst h; simp [inRange_zero]
      · rw [hacc (Nat.pos_of_ne_zero h)]
    have e3 : inRange fac d3 k ↔ inRange (ar.bufPtr + BitVec.ofNat 64 (ar.top + d1 + d2)) d3 k := by
      by_cases h : d3 = 0
      · subst h; simp [inRange_zero]
      · rw [hfac (Nat.pos_of_ne_zero h)]
    have e4 : inRange prod d4 k ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 (ar.top + d1 + d2 + d3)) d4 k := by
      by_cases h : d4 = 0
      · subst h; simp [inRange_zero]
      · rw [hprod (Nat.pos_of_ne_zero h)]
    rw [e1, e2, e3, e4, or_false]
  exact arena_release_frame (ar0 := ar) hwf4 hbuf4 hcap4 (htop4' ▸ Nat.le_add_right ar.top _)
    hcov (fperm% hm1234)

private theorem fmpq_mat_det_swap_cells {st : PoolState} {pA pB : BitVec 64} {qA qB : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.AtRat st pA qA ⋆ BigRat.AtRat st pB qB ⋆ R) m) :
    ∃ tn td bn bd : BitVec 64,
      loadVal m i64 pA = some tn ∧
      loadVal m i64 (pA + 8#64) = some td ∧
      loadVal m i64 pB = some bn ∧
      storeOk m i64 pA ∧
      let m1 := storeMem m i64 pA bn
      loadVal m1 i64 (pB + 8#64) = some bd ∧
      storeOk m1 i64 (pA + 8#64) ∧
      let m2 := storeMem m1 i64 (pA + 8#64) bd
      storeOk m2 i64 pB ∧
      let m3 := storeMem m2 i64 pB tn
      storeOk m3 i64 (pB + 8#64) ∧
      (BigRat.AtRat st pA qB ⋆ BigRat.AtRat st pB qA ⋆ R) (storeMem m3 i64 (pB + 8#64) td) := by
  obtain ⟨tn, td, hdtn, hdtd, hmA⟩ := bigRat_atRat_unpack
    (fperm% hm : (BigRat.AtRat st pA qA ⋆ (BigRat.AtRat st pB qB ⋆ R)) m)
  obtain ⟨bn, bd, hdbn, hdbd, hmAB⟩ := bigRat_atRat_unpack
    (fperm% hmA : (BigRat.AtRat st pB qB ⋆ _) m)
  have h1 : loadVal m i64 pA = some tn := loadVal_cell64 (fperm% hmAB)
  have h2 : loadVal m i64 (pA + 8#64) = some td := loadVal_cell64 (fperm% hmAB)
  have h3 : loadVal m i64 pB = some bn := loadVal_cell64 (fperm% hmAB)
  obtain ⟨hs1, hm1⟩ := store_cell64 bn (fperm% hmAB : (cell64 pA tn ⋆ _) m)
  have h4 : loadVal (storeMem m i64 pA bn) i64 (pB + 8#64) = some bd := loadVal_cell64 (fperm% hm1)
  obtain ⟨hs2, hm2⟩ := store_cell64 bd (m := storeMem m i64 pA bn)
    (fperm% hm1 : (cell64 (pA + 8#64) td ⋆ _) (storeMem m i64 pA bn))
  obtain ⟨hs3, hm3⟩ := store_cell64 tn
    (m := storeMem (storeMem m i64 pA bn) i64 (pA + 8#64) bd) (fperm% hm2 : (cell64 pB bn ⋆ _) _)
  obtain ⟨hs4, hm4⟩ := store_cell64 td
    (m := storeMem (storeMem (storeMem m i64 pA bn) i64 (pA + 8#64) bd) i64 pB tn)
    (fperm% hm3 : (cell64 (pB + 8#64) bd ⋆ _) _)
  have hpA := bigRat_atRat_pack (st := st) (q := qB)
    (m := storeMem (storeMem (storeMem (storeMem m i64 pA bn) i64 (pA + 8#64) bd) i64 pB tn)
      i64 (pB + 8#64) td) hdbn hdbd (fperm% hm4)
  have hpB := bigRat_atRat_pack (st := st) (q := qA)
    (m := storeMem (storeMem (storeMem (storeMem m i64 pA bn) i64 (pA + 8#64) bd) i64 pB tn)
      i64 (pB + 8#64) td) hdtn hdtd (fperm% hpA)
  exact ⟨tn, td, bn, bd, h1, h2, h3, hs1, h4, hs2, hs3, hs4, fperm% hpB⟩

private theorem bigRatArrayAt_focus2_to_slotsAt {st1 st2 : PoolState} {p : BitVec 64}
    {xs : List Rat} {i j : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hij : i < j) (hj : j < xs.length)
    (hm : (BigRat.Slot (p + BitVec.ofNat 64 (16 * i)) ⋆
      BigRat.Slot (p + BitVec.ofNat 64 (16 * j)) ⋆
      BigRatArrayAt st1 p (xs.take i) ⋆
      BigRatArrayAt st1 (p + BitVec.ofNat 64 (16 * (i + 1))) ((xs.drop (i + 1)).take (j - (i + 1)))
        ⋆
      BigRatArrayAt st2 (p + BitVec.ofNat 64 (16 * (j + 1))) (xs.drop (j + 1)) ⋆ R) m) :
    (BigRatSlotsAt p xs.length ⋆ R) m := by
  fsep_apply! [bigRatArrayAt_to_slotsAt_sep] at hm
  have hi_le : i ≤ xs.length := Nat.le_of_lt (Nat.lt_trans hij hj)
  have l1 : (xs.take i).length = i := List.length_take_of_le hi_le
  have l2 : ((xs.drop (i + 1)).take (j - (i + 1))).length = j - (i + 1) := by
    rw [List.length_take, List.length_drop]
    exact Nat.min_eq_left (Nat.sub_le_sub_right (Nat.le_of_lt hj) (i + 1))
  have l3 : (xs.drop (j + 1)).length = xs.length - (j + 1) := List.length_drop
  rw [l1, l2, l3] at hm
  have hS1 : (BigRatSlotsAt p i ⋆ BigRat.Slot (p + BitVec.ofNat 64 (16 * i))) =
      BigRatSlotsAt p (i + 1) := by
    rw [bigRatSlotsAt_add]; simp only [BigRatSlotsAt, sep_emp]
  have hS2 : (BigRatSlotsAt p (i + 1) ⋆
      BigRatSlotsAt (p + BitVec.ofNat 64 (16 * (i + 1))) (j - (i + 1))) =
      BigRatSlotsAt p j := by
    rw [← bigRatSlotsAt_add, fm_sub_add_cancel hij]
  have hS3 : (BigRatSlotsAt p j ⋆ BigRat.Slot (p + BitVec.ofNat 64 (16 * j))) =
      BigRatSlotsAt p (j + 1) := by
    rw [bigRatSlotsAt_add]; simp only [BigRatSlotsAt, sep_emp]
  have hS4 : (BigRatSlotsAt p (j + 1) ⋆
      BigRatSlotsAt (p + BitVec.ofNat 64 (16 * (j + 1))) (xs.length - (j + 1))) =
      BigRatSlotsAt p xs.length := by
    rw [← bigRatSlotsAt_add, fm_sub_add_cancel hj]
  fsep_apply [hS1, hS2, hS3, hS4] at hm
  fperm hm

/-! ## 3. Modular Inner Loop WP Helpers (`swap`, `elim_k`, `finish`) -/

/-- Row-swap loop (`for k = col .. n - 1`) + `neg_sign ^= 1` inside `fmpq_mat_det`. -/
private theorem fmpq_mat_det_swap_wp {Γ : Env}
    {mPtr negSign col piv : BitVec 64} {stL : PoolState} {n : Nat} {mVals : List Rat}
    {R : Mem 64 → Prop} {mp : Mem 64} {Q : Post [i64]} {X : XPost}
    {Jdone : Cont [i64]}
    (hnLe : n ≤ 0x00FFFFFF) (hcolLt : col.toNat < n)
    (hpivGt : col.toNat < piv.toNat) (hpivLt : piv.toNat < n)
    (hmLen : mVals.length = n * n)
    (hDone : ∀ (mVals' : List Rat) (m' : Mem 64),
      mVals'.length = n * n →
      (∀ r c, r < n → c < n →
        mVals'.getD (r * n + c) 0 =
          if col.toNat ≤ c ∧ r = col.toNat then mVals.getD (piv.toNat * n + c) 0
          else if col.toNat ≤ c ∧ r = piv.toNat then mVals.getD (col.toNat * n + c) 0
          else mVals.getD (r * n + c) 0) →
      (BigRatArrayAt stL mPtr mVals' ⋆ R) m' → Jdone (negSign ^^^ 1#64, ()) m')
    (hmp : (BigRatArrayAt stL mPtr mVals ⋆ R) mp) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun xs =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl)
          (Arg.var xs.fst, Arg.var (BitVec.ofNat 64 n), ())) fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var col, Arg.var (BitVec.ofNat 64 n), ()))
            fun p_1 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_1.fst, Arg.var xs.fst, ())) fun p_2 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var piv, Arg.var (BitVec.ofNat 64 n), ()))
            fun p_3 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_3.fst, Arg.var xs.fst, ())) fun p_4 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_2.fst, Arg.imm 16, ())) fun p_5 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var mPtr, Arg.var p_5.fst, ())) fun p_6 =>
          Expr.load i64 (Arg.var p_6.fst) fun ld =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_2.fst, Arg.imm 16, ())) fun p_7 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var mPtr, Arg.var p_7.fst, ())) fun p_8 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_8.fst, Arg.imm 8, ())) fun p_9 =>
          Expr.load i64 (Arg.var p_9.fst) fun ld_1 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_2.fst, Arg.imm 16, ())) fun p_10 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var mPtr, Arg.var p_10.fst, ())) fun p_11 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_4.fst, Arg.imm 16, ())) fun p_12 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var mPtr, Arg.var p_12.fst, ())) fun p_13 =>
          Expr.load i64 (Arg.var p_13.fst) fun ld_2 =>
          Expr.store (t := i64) (Arg.var ld_2) (Arg.var p_11.fst)
            (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_2.fst, Arg.imm 16, ())) fun p_14 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var mPtr, Arg.var p_14.fst, ())) fun p_15 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_15.fst, Arg.imm 8, ())) fun p_16 =>
            Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_4.fst, Arg.imm 16, ())) fun p_17 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var mPtr, Arg.var p_17.fst, ())) fun p_18 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_18.fst, Arg.imm 8, ())) fun p_19 =>
            Expr.load i64 (Arg.var p_19.fst) fun ld_3 =>
            Expr.store (t := i64) (Arg.var ld_3) (Arg.var p_16.fst)
              (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_4.fst, Arg.imm 16, ())) fun p_20 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var mPtr, Arg.var p_20.fst, ())) fun p_21 =>
              Expr.store (t := i64) (Arg.var ld) (Arg.var p_21.fst)
                (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_4.fst, Arg.imm 16, ())) fun p_22 =>
                Expr.let_ (Op.mk (OpCode.add i64) (Arg.var mPtr, Arg.var p_22.fst, ())) fun p_23 =>
                Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_23.fst, Arg.imm 8, ())) fun p_24 =>
                Expr.store (t := i64) (Arg.var ld_1) (Arg.var p_24.fst)
                  (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var xs.fst, Arg.imm 1, ())) fun p_25 =>
                  Expr.jump Js.fst (Arg.var p_25.fst, ()))))))
          (Expr.let_ (Op.mk (OpCode.xor i64) (Arg.var negSign, Arg.imm 1, ())) fun p_26 =>
          Expr.jump Jdone (Arg.var p_26.fst, ()))) Blocks.nil) fun Js =>
        Expr.jump Js.fst (Arg.var col, ())) mp := by
  have hnNat : (BitVec.ofNat 64 n).toNat = n := fm_ofNat_le24 hnLe
  have hnnLt : n * n < 2 ^ 48 := fm_nn_lt48 hnLe
  fwhile_vars (μ := fun k => n - k.toNat)
    (inv := fun k mk =>
      ∃ mValsK : List Rat,
        col.toNat ≤ k.toNat ∧ k.toNat ≤ n ∧ mValsK.length = n * n ∧
        (∀ r c, r < n → c < n →
          mValsK.getD (r * n + c) 0 =
            if col.toNat ≤ c ∧ c < k.toNat ∧ r = col.toNat then mVals.getD (piv.toNat * n + c) 0
            else if col.toNat ≤ c ∧ c < k.toNat ∧ r =
              piv.toNat then mVals.getD (col.toNat * n + c) 0
            else mVals.getD (r * n + c) 0) ∧
        (BigRatArrayAt stL mPtr mValsK ⋆ R) mk)
  · rintro ⟨mValsK, hkGe, hkLe, hmLenK, hSwInv, hmk⟩
    fbranch hklt hkge
    · rw [hnNat] at hklt
      let iA := col.toNat * n + k.toNat
      let iB := piv.toNat * n + k.toNat
      have hABlt : iA < iB := nat_row_col_lt_row hpivGt hklt
      have hiALt : iA < n * n := nat_row_col_lt hcolLt hklt
      have hiBLt : iB < n * n := nat_row_col_lt hpivLt hklt
      have hiALtK : iA < mValsK.length := hmLenK.symm ▸ hiALt
      have hiBLtK : iB < mValsK.length := hmLenK.symm ▸ hiBLt
      have hptrA := fm_ptr_rc (mPtr := mPtr) hnNat hnnLt hcolLt hklt
      have hptrB := fm_ptr_rc (mPtr := mPtr) hnNat hnnLt hpivLt hklt
      have hmFoc := bigRatArrayAt_focus2 (i := iA) (j := iB) hABlt hiBLtK hmk
      obtain ⟨tn, td, bn, bd, l1, l2, l3, s1, l4, s2, s3, s4, hmSwapped⟩ :=
        fmpq_mat_det_swap_cells hmFoc
      have hmUnf := bigRatArrayAt_unfocus2 (xs := mValsK) (i := iA) (j := iB)
        (qi := mValsK[iB]'hiBLtK) (qj := mValsK[iA]'hiALtK) hABlt hiBLtK hmSwapped
      rw [← hptrA] at l1 l2 s1 s2 l4 s3 s4 hmUnf
      rw [← hptrB] at l3 l4 s3 s4 hmUnf
      have hk1 : (k + 1#64).toNat = k.toNat + 1 := fm_add1_le24 hklt hnLe
      have hqAEq : mValsK[iA]'hiALtK = mVals.getD iA 0 := by
        rw [← list_getD_lt hiALtK]
        have h := hSwInv col.toNat k.toNat hcolLt hklt
        simp only [Nat.lt_irrefl, false_and, and_false, ↓reduceIte] at h; exact h
      have hqBEq : mValsK[iB]'hiBLtK = mVals.getD iB 0 := by
        rw [← list_getD_lt hiBLtK]
        have h := hSwInv piv.toNat k.toNat hpivLt hklt
        simp only [Nat.lt_irrefl, false_and, and_false, ↓reduceIte] at h; exact h
      fsteps_straight; refine wp_ld l1 ?_; fsteps_straight
      refine wp_ld l2 ?_; fsteps_straight; refine wp_ld l3 ?_
      refine wp_st s1 ?_; fsteps_straight; refine wp_ld l4 ?_
      refine wp_st s2 ?_; fsteps_straight; refine wp_st s3 ?_
      fsteps_straight; refine wp_st s4 ?_; fsteps_straight
      refine hBack (k + 1#64) _ (hk1 ▸ fk_sub_dec' hklt)
        ⟨(mValsK.set iA (mValsK[iB]'hiBLtK)).set iB (mValsK[iA]'hiALtK),
         hk1 ▸ Nat.le_succ_of_le hkGe, hk1 ▸ Nat.succ_le_of_lt hklt, by simp [hmLenK],
         ?_, fperm% hmUnf⟩
      intro r c hr hc; rw [hk1]
      rw [list_getD_set _ iB (r * n + c) _ _ (by rw [List.length_set]; exact hiBLtK),
        list_getD_set _ iA (r * n + c) _ _ hiALtK]
      by_cases hB : r = piv.toNat ∧ c = k.toNat
      · rcases hB with ⟨rfl, rfl⟩
        have hne : piv.toNat ≠ col.toNat := Nat.ne_of_gt hpivGt
        simp only [show piv.toNat * n + k.toNat = iB from rfl, hqAEq, hne, hkGe,
          Nat.lt_succ_self _, and_false, and_self, ↓reduceIte]; rfl
      · have hneB : r * n + c ≠ iB := fun heq => hB (nat_row_col_inj hc hklt heq)
        simp only [hneB, ↓reduceIte]
        by_cases hA : r = col.toNat ∧ c = k.toNat
        · rcases hA with ⟨rfl, rfl⟩
          simp only [show col.toNat * n + k.toNat = iA from rfl, hqBEq, hkGe,
            Nat.lt_succ_self _, and_self, ↓reduceIte]; rfl
        · have hneA : r * n + c ≠ iA := fun heq => hA (nat_row_col_inj hc hklt heq)
          simp only [hneA, ↓reduceIte]
          rw [hSwInv r c hr hc]
          have hiff1 : (col.toNat ≤ c ∧ c < k.toNat ∧ r = col.toNat) ↔
              (col.toNat ≤ c ∧ c < k.toNat + 1 ∧ r = col.toNat) :=
            ⟨fun h => ⟨h.1, Nat.lt_succ_of_lt h.2.1, h.2.2⟩,
             fun h => ⟨h.1, fk_lt_succ_ne h.2.1 (fun he => hA ⟨h.2.2, he⟩), h.2.2⟩⟩
          have hiff2 : (col.toNat ≤ c ∧ c < k.toNat ∧ r = piv.toNat) ↔
              (col.toNat ≤ c ∧ c < k.toNat + 1 ∧ r = piv.toNat) :=
            ⟨fun h => ⟨h.1, Nat.lt_succ_of_lt h.2.1, h.2.2⟩,
             fun h => ⟨h.1, fk_lt_succ_ne h.2.1 (fun he => hB ⟨h.2.2, he⟩), h.2.2⟩⟩
          simp only [hiff1, hiff2]
    · rw [hnNat] at hkge
      have hkN : k.toNat = n := Nat.le_antisymm hkLe hkge
      rw [hkN] at hSwInv
      fsteps_straight
      refine hDone mValsK mk hmLenK (fun r c hr hc => ?_) hmk
      have h := hSwInv r c hr hc
      simpa [hc] using h
  · fsteps_straight
    refine hJ col mp ⟨mVals, Nat.le_refl _, Nat.le_of_lt hcolLt, hmLen, fun r c _ _ => ?_, hmp⟩
    have h1 : ¬ (col.toNat ≤ c ∧ c < col.toNat ∧ r = col.toNat) :=
      fun h => Nat.not_lt_of_ge h.1 h.2.1
    have h2 : ¬ (col.toNat ≤ c ∧ c < col.toNat ∧ r = piv.toNat) :=
      fun h => Nat.not_lt_of_ge h.1 h.2.1
    simp only [h1, h2, ↓reduceIte]

/-- Inner `k`-loop (`for k = col + 1 .. n - 1`) subtracting `fac * m[col, k]` from `m[row, k]`. -/
private theorem fmpq_mat_det_elim_k_wp {Γ : Env}
    (hBrMul : Γ.Has "br_mul" brMulOomAliasSpec)
    (hBrSub : Γ.Has "br_sub" brSubOomAliasSpec)
    {pool arena savedTop mPtr fac prod col row : BitVec 64}
    {st st0 : PoolState} {n : Nat} {mVals0 : List Rat} {qFac : Rat}
    {R : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]} {X : XPost}
    {Jdone : Cont []}
    (hwf0 : st0.Wf) (hExt0 : st.Extends st0)
    (hnLe : n ≤ 0x00FFFFFF) (hcolLt : col.toNat < n)
    (hrowGt : col.toNat < row.toNat) (hrowLt : row.toNat < n)
    (hmLen : mVals0.length = n * n)
    (hFail : ∀ (st' : PoolState) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRatSlotsAt mPtr (n * n) ⋆
       BigRat.Slot fac ⋆ BigRat.Slot prod ⋆ R) m' →
      wp Γ Q X
        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
         Expr.store (t := i64) (Arg.var savedTop) (Arg.var p.fst)
           (Expr.ret (Arg.imm 0, ()))) m')
    (hDone : ∀ (st' : PoolState) (m' : Mem 64) (mVals' : List Rat),
      st'.Wf → st.Extends st' → mVals'.length = n * n →
      (∀ r c, r < n → c < n →
        mVals'.getD (r * n + c) 0 =
          if r = row.toNat ∧ col.toNat + 1 ≤ c then
            mVals0.getD (r * n + c) 0 - qFac * mVals0.getD (col.toNat * n + c) 0
          else mVals0.getD (r * n + c) 0) →
      (BiPool.At pool st' ⋆ BigRatArrayAt st' mPtr mVals' ⋆
       BigRat.Slot fac ⋆ BigRat.Slot prod ⋆ R) m' → Jdone () m')
    (hm0 : (BiPool.At pool st0 ⋆ BigRatArrayAt st0 mPtr mVals0 ⋆
      BigRat.AtRat st0 fac qFac ⋆ BigRat.Slot prod ⋆ R) m0) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun xs =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl)
          (Arg.var xs.fst, Arg.var (BitVec.ofNat 64 n), ())) fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var col, Arg.var (BitVec.ofNat 64 n), ()))
            fun p_1 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_1.fst, Arg.var xs.fst, ())) fun p_2 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_2.fst, Arg.imm 16, ())) fun p_3 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var mPtr, Arg.var p_3.fst, ())) fun p_4 =>
          Expr.group (sig := [[]]) (fun _JsNext => Blocks.cons (fun _ =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var xs.fst, Arg.imm 1, ())) fun p_5 =>
            Expr.jump Js.fst (Arg.var p_5.fst, ())) Blocks.nil) fun JsNext =>
          Expr.load i64 (Arg.var p_4.fst) fun ld =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var ld, Arg.imm 1, ()))
            fun p_6 =>
          Expr.jnz (Arg.var p_6.fst)
            (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var row, Arg.var (BitVec.ofNat 64 n), ()))
              fun p_7 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_7.fst, Arg.var xs.fst, ())) fun p_8 =>
            Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_8.fst, Arg.imm 16, ())) fun p_9 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var mPtr, Arg.var p_9.fst, ())) fun p_10 =>
            Expr.group (sig := [[]]) (fun _JsFail => Blocks.cons (fun _ =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p_11 =>
              Expr.store (t := i64) (Arg.var savedTop) (Arg.var p_11.fst)
                (Expr.ret (Arg.imm 0, ()))) Blocks.nil) fun JsFail =>
            Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_mul"
              (Arg.var pool, Arg.var prod, Arg.var fac, Arg.var p_4.fst, ()) fun p_12 =>
            Expr.let_
              (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var p_12.fst, Arg.imm 0, ()))
              fun p_13 =>
            Expr.jnz (Arg.var p_13.fst) (Expr.jump JsFail.fst ())
              (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_sub"
                (Arg.var pool, Arg.var p_10.fst, Arg.var p_10.fst, Arg.var prod, ()) fun p_14 =>
              Expr.let_
                (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var p_14.fst, Arg.imm 0, ()))
                fun p_15 =>
              Expr.jnz (Arg.var p_15.fst) (Expr.jump JsFail.fst ())
                (Expr.jump JsNext.fst ())))
            (Expr.jump JsNext.fst ()))
          (Expr.jump Jdone ())) Blocks.nil) fun Js =>
        Expr.jump Js.fst (Arg.var (col + 1#64), ())) m0 := by
  have hnNat : (BitVec.ofNat 64 n).toNat = n := fm_ofNat_le24 hnLe
  have hnnLt : n * n < 2 ^ 48 := fm_nn_lt48 hnLe
  fwhile_vars (μ := fun k => n - k.toNat)
    (inv := fun k mk =>
      ∃ (stK : PoolState) (mVals : List Rat),
        stK.Wf ∧ st.Extends stK ∧ col.toNat + 1 ≤ k.toNat ∧ k.toNat ≤ n ∧ mVals.length = n * n ∧
        (∀ r c, r < n → c < n →
          mVals.getD (r * n + c) 0 =
            if r = row.toNat ∧ col.toNat + 1 ≤ c ∧ c < k.toNat then
              mVals0.getD (r * n + c) 0 - qFac * mVals0.getD (col.toNat * n + c) 0
            else mVals0.getD (r * n + c) 0) ∧
        (BiPool.At pool stK ⋆ BigRatArrayAt stK mPtr mVals ⋆
         BigRat.AtRat stK fac qFac ⋆ BigRat.Slot prod ⋆ R) mk)
  · rintro ⟨stK, mVals, hwfK, hExtK, hkle1, hkle2, hlenK, hInvK, hmk⟩
    fbranch hklt hkge
    · rw [hnNat] at hklt
      let iA := col.toNat * n + k.toNat
      let iB := row.toNat * n + k.toNat
      have hABlt : iA < iB := nat_row_col_lt_row hrowGt hklt
      have hiALt : iA < mVals.length := hlenK.symm ▸ nat_row_col_lt hcolLt hklt
      have hiBLt : iB < mVals.length := hlenK.symm ▸ nat_row_col_lt hrowLt hklt
      have hptrA := fm_ptr_rc (mPtr := mPtr) hnNat hnnLt hcolLt hklt
      have hptrB := fm_ptr_rc (mPtr := mPtr) hnNat hnnLt hrowLt hklt
      have hk1 : (k + 1#64).toNat = k.toNat + 1 := fm_add1_le24 hklt hnLe
      have hmFoc := bigRatArrayAt_focus2 (i := iA) (j := iB) hABlt hiBLt
        (fperm% hmk : (BigRatArrayAt stK mPtr mVals ⋆ _) mk)
      dsimp only at hmFoc
      let qPk := mVals[iA]'hiALt
      let qRk := mVals[iB]'hiBLt
      have hqPkEq : qPk = mVals0.getD iA 0 := by
        dsimp only [qPk]; rw [← list_getD_lt hiALt]
        have h := hInvK col.toNat k.toNat hcolLt hklt
        simp only [Nat.lt_irrefl, and_false, ↓reduceIte] at h; exact h
      have hqRkEq : qRk = mVals0.getD iB 0 := by
        dsimp only [qRk]; rw [← list_getD_lt hiBLt]
        have h := hInvK row.toNat k.toNat hrowLt hklt
        simp only [Nat.lt_irrefl, and_false, ↓reduceIte] at h; exact h
      have hNextInv : ∀ r c, r < n → c < n →
          (mVals.set iB (qRk - qFac * qPk)).getD (r * n + c) 0 =
            if r = row.toNat ∧ col.toNat + 1 ≤ c ∧ c < k.toNat + 1 then
              mVals0.getD (r * n + c) 0 - qFac * mVals0.getD (col.toNat * n + c) 0
            else mVals0.getD (r * n + c) 0 := by
        intro r c hr hc
        rw [list_getD_set _ iB (r * n + c) _ _ hiBLt]
        by_cases hEq : r = row.toNat ∧ c = k.toNat
        · rcases hEq with ⟨rfl, rfl⟩
          simp only [show row.toNat * n + k.toNat = iB from rfl, hqRkEq, hqPkEq, hkle1,
            Nat.lt_succ_self _, and_self, ↓reduceIte]; rfl
        · have hne : r * n + c ≠ iB := fun heq => hEq (nat_row_col_inj hc hklt heq)
          simp only [hne, ↓reduceIte]
          rw [hInvK r c hr hc]
          have hiff : (r = row.toNat ∧ col.toNat + 1 ≤ c ∧ c < k.toNat) ↔
              (r = row.toNat ∧ col.toNat + 1 ≤ c ∧ c < k.toNat + 1) :=
            ⟨fun h => ⟨h.1, h.2.1, Nat.lt_succ_of_lt h.2.2⟩,
             fun h => ⟨h.1, h.2.1, fk_lt_succ_ne h.2.2 (fun he => hEq ⟨h.1, he⟩)⟩⟩
          simp only [hiff]
      obtain ⟨pkn, pkd, hdpkn, _, hmCPk⟩ := bigRat_atRat_unpack
        (fperm% hmFoc : (BigRat.AtRat stK (mPtr + BitVec.ofNat 64 (16 * iA)) qPk ⋆ _) mk)
      have hldPkN : loadVal mk i64 (mPtr + (col * BitVec.ofNat 64 n + k) * (16 : BitVec 64)) =
          some pkn := by
        rw [hptrA]; exact loadVal_cell64 (fperm% hmCPk)
      fsteps_straight
      refine wp_join_state0 (α := Unit) (fun _ mN =>
        ∃ (stN : PoolState), stN.Wf ∧ st.Extends stN ∧
        (BiPool.At pool stN ⋆ BigRatArrayAt stN mPtr (mVals.set iB (qRk - qFac * qPk)) ⋆
         BigRat.AtRat stN fac qFac ⋆ BigRat.Slot prod ⋆ R) mN)
        (fun _ _ mN ⟨stN, hwfN, hExtN, hmN⟩ => by
          fsteps_straight
          refine hBack (k + 1#64) mN (hk1 ▸ fk_sub_dec' hklt)
            ⟨stN, mVals.set iB (qRk - qFac * qPk), hwfN, hExtN,
             hk1 ▸ Nat.le_succ_of_le hkle1, hk1 ▸ Nat.succ_le_of_lt hklt,
             by simp [hlenK], by rw [hk1]; exact hNextInv, hmN⟩)
        (fun Jnext hJnext => ?_)
      refine wp_ld hldPkN ?_
      fbranch hpkNz hpk0
      · fsteps_straight
        refine wp_join_state0 (α := Unit) (fun _ mF =>
          ∃ (stF : PoolState), stF.Wf ∧ st.Extends stF ∧
          (BiPool.At pool stF ⋆ BigRatSlotsAt mPtr (n * n) ⋆
           BigRat.Slot fac ⋆ BigRat.Slot prod ⋆ R) mF)
          (fun _ _ mF ⟨stF, hwfF, hExtF, hmF⟩ => hFail stF mF hwfF hExtF hmF)
          (fun Jf hJf => ?_)
        have hUnfoc : ∀ (stX : PoolState) (mX : Mem 64) (qB' : Rat) (P0 : Mem 64 → Prop),
            stK.Extends stX →
            (BigRat.AtRat stX (mPtr + BitVec.ofNat 64 (16 * iA)) qPk ⋆
             BigRat.AtRat stX (mPtr + BitVec.ofNat 64 (16 * iB)) qB' ⋆
             BigRatArrayAt stK mPtr (mVals.take iA) ⋆
             BigRatArrayAt stK (mPtr + BitVec.ofNat 64 (16 * (iA + 1)))
               ((mVals.drop (iA + 1)).take (iB - (iA + 1))) ⋆
             BigRatArrayAt stK (mPtr + BitVec.ofNat 64 (16 * (iB + 1))) (mVals.drop (iB + 1)) ⋆
             P0) mX →
            (BigRatArrayAt stX mPtr (mVals.set iB qB') ⋆ P0) mX := by
          intro stX mX qB' P0 hExtKX hmX
          fsep_apply! [BigRatArrayAt.mono hExtKX] at hmX
          have u2 := bigRatArrayAt_unfocus2 (xs := mVals) (m := mX) (i := iA) (j := iB)
            (qi := qPk) (qj := qB') (R := P0) hABlt hiBLt (fperm% hmX)
          dsimp only [qPk] at u2
          rwa [List.set_getElem_self] at u2
        obtain ⟨h1, h2, h3, hmMulPre⟩ := bigRatBinPre_disjoint
          (fperm% hmFoc :
            (BigRat.Slot prod ⋆ BigRat.AtRat stK fac qFac ⋆
             BigRat.AtRat stK (mPtr + BitVec.ofNat 64 (16 * iA)) qPk ⋆ _) mk)
        rw [← hptrA] at hmMulPre
        refine wp_call_spec hBrMul ?_; dsimp only [vals, Arg.val]
        refine ⟨stK, qFac, qPk, _, hwfK, fperm% hmMulPre, ?_⟩
        dsimp only; intro rc1 st1 m1 hrc1 hwf1 hExtK1
        have hExt01 := PoolState.Extends.trans hExtK hExtK1
        constructor
        · intro hrc1Eq hm1; subst hrc1Eq
          rw [hptrA] at hm1
          have hm1Post := bigRatBinPost_disjoint h1 h2 h3
            (fperm% hm1 : (BigRatBinPost st1 prod fac _ qFac qPk (qFac * qPk) ⋆ _) m1)
          fsep_apply [BigRat.AtRat.mono hExtK1] at hm1Post
          obtain ⟨hneRP, hmSubPre⟩ := bigRatBinPre_inplace_l
            (fperm% hm1Post :
              (BigRat.AtRat st1 (mPtr + BitVec.ofNat 64 (16 * iB)) qRk ⋆
               BigRat.AtRat st1 prod (qFac * qPk) ⋆ _) m1)
          rw [← hptrB] at hmSubPre
          fguard
          refine wp_call_spec hBrSub ?_; dsimp only [vals, Arg.val]
          refine ⟨st1, qRk, qFac * qPk, _, hwf1, fperm% hmSubPre, ?_⟩
          dsimp only; intro rc2 st2 m2 hrc2 hwf2 hExt12
          have hExtK2 := PoolState.Extends.trans hExtK1 hExt12
          have hExt02 := PoolState.Extends.trans hExt01 hExt12
          constructor
          · intro hrc2Eq hm2; subst hrc2Eq
            rw [hptrB] at hm2
            have hm2Post := bigRatBinPost_inplace_l hneRP
              (fperm% hm2 : (BigRatBinPost st2 _ _ prod qRk (qFac * qPk) _ ⋆ _) m2)
            fsep_apply! [BigRat.AtRat.mono hExt12] at hm2Post
            have hm2Prod := bigRat_atRat_to_slot_sep
              (fperm% hm2Post : (BigRat.AtRat st2 prod (qFac * qPk) ⋆ _) m2)
            have hm2Arr := hUnfoc st2 m2 (qRk - qFac * qPk)
              (BiPool.At pool st2 ⋆ BigRat.AtRat st2 fac qFac ⋆ BigRat.Slot prod ⋆ R) hExtK2
              (fperm% hm2Prod)
            fguard; fsteps_straight
            exact hJnext () m2 ⟨st2, hwf2, hExt02, fperm% hm2Arr⟩
          · intro hrc2Eq hm2; subst hrc2Eq
            rw [hptrB] at hm2
            have hm2Fail := bigRatBinFail_inplace_l hneRP
              (fperm% hm2 : (BigRatBinFail st2 _ _ prod qRk (qFac * qPk) ⋆ _) m2)
            fsep_apply! [bigRat_atRat_to_slot_sep] at hm2Fail
            have hm2Slots := bigRatArrayAt_focus2_to_slotsAt (xs := mVals) (m := m2) (i := iA)
              (j := iB) hABlt hiBLt (fperm% hm2Fail)
            rw [hlenK] at hm2Slots
            fguard; fsteps_straight
            exact hJf () m2 ⟨st2, hwf2, hExt02, fperm% hm2Slots⟩
        · intro hrc1Eq hm1; subst hrc1Eq
          rw [hptrA] at hm1
          have hm1Fail := bigRatBinFail_disjoint h1 h2 h3
            (fperm% hm1 : (BigRatBinFail st1 prod fac _ qFac qPk ⋆ _) m1)
          fsep_apply! [bigRat_atRat_to_slot_sep] at hm1Fail
          have hm1Slots := bigRatArrayAt_focus2_to_slotsAt (xs := mVals) (m := m1) (i := iA)
            (j := iB) hABlt hiBLt (fperm% hm1Fail)
          rw [hlenK] at hm1Slots
          fguard; fsteps_straight
          exact hJf () m1 ⟨st1, hwf1, hExt01, fperm% hm1Slots⟩
      · have hpkZero : qPk = 0 := (bigRat_ofRat_num_eq_zero_iff qPk).mp
          ((BigInt.Denotes.eq_one_iff hdpkn).mp hpk0)
        fsteps_straight
        refine hJnext () mk ⟨stK, hwfK, hExtK, ?_⟩
        rw [hpkZero, Rat.mul_zero, r_sub_zero, List.set_getElem_self]
        exact hmk
    · rw [hnNat] at hkge
      have hkEq : k.toNat = n := Nat.le_antisymm hkle2 hkge
      rw [hkEq] at hInvK
      have hmSlot := bigRat_atRat_to_slot_sep
        (fperm% hmk : (BigRat.AtRat stK fac qFac ⋆ _) mk)
      fsteps_straight
      refine hDone stK mk mVals hwfK hExtK hlenK (fun r c hr hc => ?_) (fperm% hmSlot)
      have h := hInvK r c hr hc; simpa [hc] using h
  · fsteps_straight
    have hc1 : (col + 1#64).toNat = col.toNat + 1 := fm_add1_le24 hcolLt hnLe
    refine hJ (col + 1#64) m0 ⟨st0, mVals0, hwf0, hExt0, hc1 ▸ Nat.le_refl _,
      hc1 ▸ Nat.succ_le_of_lt hcolLt, hmLen, fun r c _ _ => ?_, hm0⟩
    rw [hc1]
    have hnot : ¬ (r = row.toNat ∧ col.toNat + 1 ≤ c ∧ c < col.toNat + 1) :=
      fun h => Nat.not_lt_of_ge h.2.1 h.2.2
    simp only [hnot, ↓reduceIte]

/-- Final sign-negation, copy `det = acc`, and 4-region arena release for `fmpq_mat_det`. -/
private theorem fmpq_mat_det_finish_wp {Γ : Env}
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    {ctx pool arena det mat mPtr acc fac prod negSign : BitVec 64}
    {st stL : PoolState} {ar ar1 ar2 ar3 ar4 : ArenaState} {M : FmpqMat}
    {qAcc : Rat} {R : Mem 64 → Prop} {ml : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwfL : stL.Wf) (hExtL : st.Extends stL) (harWf : ar.Wf) (hwf4 : ar4.Wf)
    (hnLe : M.rows ≤ 0x00FFFFFF)
    (h1 : ar1 = ar.clearRetired.bump (16 * (M.rows * M.rows)))
    (h2 : ar2 = ar1.bump 16) (h3 : ar3 = ar2.bump 16) (h4 : ar4 = ar3.bump 16)
    (hmP : mPtr = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hacc : acc = ar.bufPtr + BitVec.ofNat 64 (ar.top + 16 * (M.rows * M.rows)))
    (hfac : fac = ar.bufPtr + BitVec.ofNat 64 (ar.top + 16 * (M.rows * M.rows) + 16))
    (hprod : prod = ar.bufPtr + BitVec.ofNat 64 (ar.top + 16 * (M.rows * M.rows) + 16 + 16))
    (hnegBit : negSign = 0#64 ∨ negSign = 1#64)
    (hdetEq : (if negSign = 0#64 then (1 : Rat) else -1) * qAcc = qMatDet M)
    (hml : (BiPool.At pool stL ⋆ BigRatSlotsAt mPtr (M.rows * M.rows) ⋆
      BigRat.AtRat stL acc qAcc ⋆ BigRat.Slot fac ⋆ BigRat.Slot prod ⋆
      DetTail ctx pool arena det mat ar ar4 M R stL) ml)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (rc = 1#64 → (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ BigRat.AtRat st' det (qMatDet M) ⋆
        FmpqMatAt st' mat M ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ BigRat.Slot det ⋆
        FmpqMatAt st' mat M ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X
      (Expr.group (sig := [[]]) (fun _Js => Blocks.cons (fun _ =>
        Expr.load i64 (Arg.var acc) fun ld =>
        Expr.store (t := i64) (Arg.var ld) (Arg.var det)
          (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var acc, Arg.imm 8, ())) fun p_1 =>
          Expr.load i64 (Arg.var p_1.fst) fun ld_1 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var det, Arg.imm 8, ())) fun p_2 =>
          Expr.store (t := i64) (Arg.var ld_1) (Arg.var p_2.fst)
            (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p_3 =>
            Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 ar.top)) (Arg.var p_3.fst)
              (Expr.ret (Arg.imm 1, ()))))) Blocks.nil) fun Js =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var negSign, Arg.imm 0, ()))
          fun p_4 =>
        Expr.jnz (Arg.var p_4.fst)
          (Expr.load i64 (Arg.var acc) fun ld_2 =>
          Expr.call (as := [i64, i64]) (bs := [i64]) "bi_neg" (Arg.var pool, Arg.var ld_2, ())
            fun p_5 =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var p_5.fst, Arg.imm 0, ()))
            fun p_6 =>
          Expr.jnz (Arg.var p_6.fst)
            (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p_7 =>
            Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 ar.top)) (Arg.var p_7.fst)
              (Expr.ret (Arg.imm 0, ())))
            (Expr.store (t := i64) (Arg.var p_5.fst) (Arg.var acc) (Expr.jump Js.fst ())))
          (Expr.jump Js.fst ())) ml := by
  have h16Le : 16 * (M.rows * M.rows) ≤ 2 ^ 64 := fm_16_le64 (fm_nn_lt48 hnLe)
  refine wp_join_state0 (α := Unit) (fun _ mf =>
    ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
    (BiPool.At pool stF ⋆ BigRatSlotsAt mPtr (M.rows * M.rows) ⋆
     BigRat.AtRat stF acc (qMatDet M) ⋆ BigRat.Slot fac ⋆ BigRat.Slot prod ⋆
     DetTail ctx pool arena det mat ar ar4 M R stF) mf)
    (fun _ _ mf ⟨stF, hwfF, hExtF, hmf⟩ => ?_) (fun Jf hJf => ?_)
  · unfold DetTail at hmf
    obtain ⟨an, ad, hdan, hdad, hmAcc⟩ := bigRat_atRat_unpack
      (fperm% hmf : (BigRat.AtRat stF acc (qMatDet M) ⋆ _) mf)
    have hldN : loadVal mf i64 acc = some an := loadVal_cell64 (fperm% hmAcc)
    have hmS : (BigRat.Slot det ⋆
        (cell64 acc an ⋆ cell64 (acc + 8#64) ad ⋆ BiPool.At pool stF ⋆
         BigRatSlotsAt mPtr (M.rows * M.rows) ⋆ BigRat.Slot fac ⋆ BigRat.Slot prod ⋆
         FmpqMatAt stF mat M ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
         FlintArenaAt arena ar4 ⋆ MemDom ar.retired ⋆ R)) mf := fperm% hmAcc
    rcases sep_iff.mp hmS with ⟨ma, mb, hu, hd, ⟨w0, w1, hma⟩, hmb⟩
    have hx0 : (cell64 det w0 ⋆ (cell64 (det + 8#64) w1 ⋆
        (cell64 acc an ⋆ cell64 (acc + 8#64) ad ⋆ BiPool.At pool stF ⋆
         BigRatSlotsAt mPtr (M.rows * M.rows) ⋆ BigRat.Slot fac ⋆ BigRat.Slot prod ⋆
         FmpqMatAt stF mat M ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
         FlintArenaAt arena ar4 ⋆ MemDom ar.retired ⋆ R))) mf := by
      have hy : ((cell64 _ w0 ⋆ cell64 _ w1) ⋆ _) mf := sep_iff.mpr ⟨ma, mb, hu, hd, hma, hmb⟩
      fperm hy
    obtain ⟨hok1, hmf1⟩ := store_cell64 an hx0
    have hldD1 : loadVal (storeMem mf i64 det an) i64 (acc + 8#64) = some ad :=
      loadVal_cell64 (fperm% hmf1)
    obtain ⟨hok2, hmf2⟩ := store_cell64 ad (m := storeMem mf i64 det an)
      (fperm% hmf1 : (cell64 (det + 8#64) w1 ⋆ _) (storeMem mf i64 det an))
    have hdetAt := bigRat_atRat_pack (st := stF) (out := det) (q := qMatDet M)
      (m := storeMem (storeMem mf i64 det an) i64 (det + 8#64) ad) hdan hdad (fperm% hmf2)
    have haccAt := bigRat_atRat_pack (st := stF) (q := qMatDet M)
      (m := storeMem (storeMem mf i64 det an) i64 (det + 8#64) ad) hdan hdad
      (fperm% hdetAt :
        (cell64 acc an ⋆ cell64 (acc + 8#64) ad ⋆ _)
          (storeMem (storeMem mf i64 det an) i64 (det + 8#64) ad))
    have d1 := bigRatSlotsAt_to_memDom_sep h16Le
      (fperm% haccAt :
        (BigRatSlotsAt mPtr (M.rows * M.rows) ⋆ _)
          (storeMem (storeMem mf i64 det an) i64 (det + 8#64) ad))
    have d2 := bigRatAtRat_to_memDom_sep
      (fperm% d1 :
        (BigRat.AtRat stF acc _ ⋆ _) (storeMem (storeMem mf i64 det an) i64 (det + 8#64) ad))
    fsep_apply! [bigRatSlot_to_memDom_sep] at d2
    obtain ⟨hokRel, hmRel⟩ := fmpq_mat_det_release4 (mPtr := mPtr) (acc := acc) (fac := fac)
      (prod := prod) (m := storeMem (storeMem mf i64 det an) i64 (det + 8#64) ad)
      hwf4 h1 h2 h3 h4 (fun _ => hmP) (fun _ => hacc) (fun _ => hfac) (fun _ => hprod)
      (fperm% d2 :
        (FlintArenaAt arena ar4 ⋆ MemDom (inRange mPtr (16 * (M.rows * M.rows))) ⋆
         MemDom (inRange acc 16) ⋆ MemDom (inRange fac 16) ⋆ MemDom (inRange prod 16) ⋆
         MemDom ar.retired ⋆ _) (storeMem (storeMem mf i64 det an) i64 (det + 8#64) ad))
    have hctxAt := fm_ctxPtrs_pack
      (m := storeMem (storeMem (storeMem mf i64 det an) i64 (det + 8#64) ad)
        i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) (fperm% hmRel)
    refine wp_ld hldN ?_; refine wp_st hok1 ?_; fsteps_straight; refine wp_ld hldD1 ?_
    fsteps_straight; refine wp_st hok2 ?_
    exact wp_ret_store_off hokRel <|
      (hQ 1#64 stF ar _ (Or.inr rfl) hwfF hExtF harWf (ArenaState.Extends.refl ar)).1 rfl
        (fperm% hctxAt)
  · fbranch hnegNz hneg0
    · have hneg1 : negSign = 1#64 := hnegBit.resolve_left hnegNz
      have hdetNeg : -qAcc = qMatDet M := by
        rw [hneg1] at hdetEq; simp only [show (1#64 : BitVec 64) = 0#64 ↔ False by decide,
          ↓reduceIte, Rat.neg_mul, Rat.one_mul] at hdetEq
        exact hdetEq
      obtain ⟨an, ad, hdan, hdad, hmAcc⟩ := bigRat_atRat_unpack
        (fperm% hml : (BigRat.AtRat stL acc qAcc ⋆ _) ml)
      have hldAN : loadVal ml i64 acc = some an := loadVal_cell64 (fperm% hmAcc)
      refine wp_ld hldAN ?_
      refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
      refine ⟨stL, (BigRat.ofRat qAcc).num, _, hwfL, hdan, fperm% hmAcc, ?_⟩
      dsimp only; intro nn st2 m2 hwf2 hExtL2 hnnRes hm2
      have hExt02 := PoolState.Extends.trans hExtL hExtL2
      fbranch hnn0 hnnOk
      · have hm2T : (DetTail ctx pool arena det mat ar ar4 M R st2 ⋆ _) m2 :=
          sep_mono (fun _ h => DetTail.mono hExtL2 h)
            (fperm% hm2 : (DetTail ctx pool arena det mat ar ar4 M R stL ⋆ _) m2)
        unfold DetTail at hm2T
        have haccSlot : (BigRat.Slot acc ⋆ _) m2 :=
          bigRat_atRat_to_slot_sep (bigRat_atRat_pack (st := stL) (q := qAcc) (m := m2) hdan hdad
            (fperm% hm2T : (cell64 acc an ⋆ cell64 (acc + 8#64) ad ⋆ _) m2))
        have d1 := bigRatSlotsAt_to_memDom_sep h16Le
          (fperm% haccSlot : (BigRatSlotsAt mPtr (M.rows * M.rows) ⋆ _) m2)
        have d2 := bigRatSlot_to_memDom_sep (fperm% d1 : (BigRat.Slot acc ⋆ _) m2)
        have d3 := bigRatSlot_to_memDom_sep (fperm% d2 : (BigRat.Slot fac ⋆ _) m2)
        have d4 := bigRatSlot_to_memDom_sep (fperm% d3 : (BigRat.Slot prod ⋆ _) m2)
        obtain ⟨hokRel, hmRel⟩ := fmpq_mat_det_release4 (mPtr := mPtr) (acc := acc) (fac := fac)
          (prod := prod) (m := m2) hwf4 h1 h2 h3 h4 (fun _ => hmP) (fun _ => hacc) (fun _ => hfac)
          (fun _ => hprod)
          (fperm% d4 :
            (FlintArenaAt arena ar4 ⋆ MemDom (inRange mPtr (16 * (M.rows * M.rows))) ⋆
             MemDom (inRange acc 16) ⋆ MemDom (inRange fac 16) ⋆ MemDom (inRange prod 16) ⋆
             MemDom ar.retired ⋆ _) m2)
        have hctxAt := fm_ctxPtrs_pack
          (m := storeMem m2 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) (fperm% hmRel)
        exact wp_ret_store_off hokRel <|
          (hQ 0#64 st2 ar _ (Or.inl rfl) hwf2 hExt02 harWf (ArenaState.Extends.refl ar)).2 rfl
            (fperm% hctxAt)
      · have hnnDen : BigInt.Denotes st2 nn (BigRat.ofRat (qMatDet M)).num := by
          rw [← hdetNeg, bigRat_ofRat_neg]; exact hnnRes.resolve_left hnnOk
        have hadDen : BigInt.Denotes st2 ad ((BigRat.ofRat (qMatDet M)).den : Int) := by
          rw [← hdetNeg, bigRat_ofRat_neg]; exact BigInt.Denotes.mono hExtL2 hdad
        obtain ⟨hokS, hm3⟩ := store_cell64 nn (fperm% hm2 : (cell64 acc an ⋆ _) m2)
        have haccNeg := bigRat_atRat_pack (st := st2) (q := qMatDet M)
          (m := storeMem m2 i64 acc nn) hnnDen hadDen (fperm% hm3)
        have haccNegT : (DetTail ctx pool arena det mat ar ar4 M R st2 ⋆ _)
            (storeMem m2 i64 acc nn) :=
          sep_mono (fun _ h => DetTail.mono hExtL2 h)
            (fperm% haccNeg : (DetTail ctx pool arena det mat ar ar4 M R stL ⋆ _) _)
        refine wp_st hokS ?_; fsteps_straight
        exact hJf () _ ⟨st2, hwf2, hExt02, fperm% haccNegT⟩
    · have hdetSame : qAcc = qMatDet M := by rw [hneg0] at hdetEq; simp at hdetEq; exact hdetEq
      fsteps_straight; rw [hdetSame] at hml
      exact hJf () ml ⟨stL, hwfL, hExtL, hml⟩

/-! ## 4. Row-Elimination `row`-Loop Helper (`fmpq_mat_det_elim_rows_wp`) -/

/-- Row-elimination loop `for row = col + 1 .. n - 1` eliminating column `col` below the pivot. -/
private theorem fmpq_mat_det_elim_rows_wp {Γ : Env}
    (hBrSub : Γ.Has "br_sub" brSubOomAliasSpec)
    (hBrMul : Γ.Has "br_mul" brMulOomAliasSpec)
    (hBrDiv : Γ.Has "br_div" brDivOomAliasSpec)
    {pool arena savedTop mPtr fac prod col pivPtr : BitVec 64}
    {st stM : PoolState} {n : Nat} {mVals1 : List Rat} {qPiv : Rat}
    {R : Mem 64 → Prop} {mM : Mem 64} {Q : Post [i64]} {X : XPost}
    {Jcol : Cont [i64, i64]} {negSign1 : BitVec 64}
    (hwfM : stM.Wf) (hExt0M : st.Extends stM)
    (hnLe : n ≤ 0x00FFFFFF) (hcolLt : col.toNat < n)
    (hpivPtr : pivPtr = mPtr + BitVec.ofNat 64 (16 * (col.toNat * n + col.toNat)))
    (hmLen1 : mVals1.length = n * n) (hpivNz : qPiv ≠ 0)
    (hpivEq : mVals1.getD (col.toNat * n + col.toNat) 0 = qPiv)
    (hFail : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st.Extends stF →
      (BiPool.At pool stF ⋆ BigRatSlotsAt mPtr (n * n) ⋆
       BigRat.Slot fac ⋆ BigRat.Slot prod ⋆ R) mF →
      wp Γ Q X
        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
         Expr.store (t := i64) (Arg.var savedTop) (Arg.var p.fst)
           (Expr.ret (Arg.imm 0, ()))) mF)
    (hDone : ∀ (stR : PoolState) (mValsR : List Rat) (mr : Mem 64),
      stR.Wf → st.Extends stR → mValsR.length = n * n →
      qMatDetFn (n - col.toNat) (detSubMat mVals1 n col.toNat) =
        qPiv * qMatDetFn (n - (col.toNat + 1)) (detSubMat mValsR n (col.toNat + 1)) →
      (BiPool.At pool stR ⋆ BigRatArrayAt stR mPtr mValsR ⋆
       BigRat.Slot fac ⋆ BigRat.Slot prod ⋆ R) mr →
      Jcol (negSign1, col + 1#64, ()) mr)
    (hmM : (BiPool.At pool stM ⋆ BigRatArrayAt stM mPtr mVals1 ⋆
      BigRat.Slot fac ⋆ BigRat.Slot prod ⋆ R) mM) :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var col, Arg.imm 1, ())) fun p_0 =>
      Expr.group (sig := [[i64]]) (fun JsR => Blocks.cons (fun xs =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl)
          (Arg.var xs.fst, Arg.var (BitVec.ofNat 64 n), ())) fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var xs.fst, Arg.var (BitVec.ofNat 64 n), ()))
            fun p_1 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_1.fst, Arg.var col, ())) fun p_2 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_2.fst, Arg.imm 16, ())) fun p_3 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var mPtr, Arg.var p_3.fst, ())) fun p_4 =>
          Expr.group (sig := [[]]) (fun _JsRN => Blocks.cons (fun _ =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var xs.fst, Arg.imm 1, ())) fun p_5 =>
            Expr.jump JsR.fst (Arg.var p_5.fst, ())) Blocks.nil) fun JsRN =>
          Expr.load i64 (Arg.var p_4.fst) fun ld =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var ld, Arg.imm 1, ()))
            fun p_6 =>
          Expr.jnz (Arg.var p_6.fst)
            (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_div"
              (Arg.var pool, Arg.var fac, Arg.var p_4.fst, Arg.var pivPtr, ()) fun p_7 =>
            Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var p_7.fst, Arg.imm 0, ()))
              fun p_8 =>
            Expr.jnz (Arg.var p_8.fst)
              (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p_9 =>
              Expr.store (t := i64) (Arg.var savedTop) (Arg.var p_9.fst)
                (Expr.ret (Arg.imm 0, ())))
              (Expr.store (t := i64) (Arg.imm 1) (Arg.var p_4.fst)
                (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_4.fst, Arg.imm 8, ())) fun p_10 =>
                Expr.store (t := i64) (Arg.imm 3) (Arg.var p_10.fst)
                  (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var col, Arg.imm 1, ())) fun p_11 =>
                  Expr.group (sig := [[i64]]) (fun JsK => Blocks.cons (fun ks =>
                    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl)
                      (Arg.var ks.fst, Arg.var (BitVec.ofNat 64 n), ())) fun p_12 =>
                    Expr.jnz (Arg.var p_12.fst)
                      (Expr.let_
                        (Op.mk (OpCode.mul i64) (Arg.var col, Arg.var (BitVec.ofNat 64 n), ()))
                          fun p_13 =>
                      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_13.fst, Arg.var ks.fst, ()))
                        fun p_14 =>
                      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_14.fst, Arg.imm 16, ()))
                        fun p_15 =>
                      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var mPtr, Arg.var p_15.fst, ()))
                        fun p_16 =>
                      Expr.group (sig := [[]]) (fun _JsKN => Blocks.cons (fun _ =>
                        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ks.fst, Arg.imm 1, ()))
                          fun p_17 =>
                        Expr.jump JsK.fst (Arg.var p_17.fst, ())) Blocks.nil) fun JsKN =>
                      Expr.load i64 (Arg.var p_16.fst) fun ld_1 =>
                      Expr.let_
                        (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var ld_1, Arg.imm 1, ()))
                        fun p_18 =>
                      Expr.jnz (Arg.var p_18.fst)
                        (Expr.let_
                          (Op.mk (OpCode.mul i64) (Arg.var xs.fst, Arg.var (BitVec.ofNat 64 n), ()))
                            fun p_19 =>
                        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_19.fst, Arg.var ks.fst, ()))
                          fun p_20 =>
                        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_20.fst, Arg.imm 16, ()))
                          fun p_21 =>
                        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var mPtr, Arg.var p_21.fst, ()))
                          fun p_22 =>
                        Expr.group (sig := [[]]) (fun _JsFail => Blocks.cons (fun _ =>
                          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ()))
                            fun p_23 =>
                          Expr.store (t := i64) (Arg.var savedTop) (Arg.var p_23.fst)
                            (Expr.ret (Arg.imm 0, ()))) Blocks.nil) fun JsFail =>
                        Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_mul"
                          (Arg.var pool, Arg.var prod, Arg.var fac, Arg.var p_16.fst, ())
                            fun p_24 =>
                        Expr.let_
                          (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                            (Arg.var p_24.fst, Arg.imm 0, ()))
                          fun p_25 =>
                        Expr.jnz (Arg.var p_25.fst) (Expr.jump JsFail.fst ())
                          (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_sub"
                            (Arg.var pool, Arg.var p_22.fst, Arg.var p_22.fst, Arg.var prod, ())
                              fun p_26 =>
                          Expr.let_
                            (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                              (Arg.var p_26.fst, Arg.imm 0, ()))
                            fun p_27 =>
                          Expr.jnz (Arg.var p_27.fst) (Expr.jump JsFail.fst ())
                            (Expr.jump JsKN.fst ())))
                        (Expr.jump JsKN.fst ()))
                      (Expr.jump JsRN.fst ())) Blocks.nil) fun JsK =>
                    Expr.jump JsK.fst (Arg.var p_11.fst, ())))))
            (Expr.jump JsRN.fst ()))
          (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var col, Arg.imm 1, ())) fun p_28 =>
          Expr.jump Jcol (Arg.var negSign1, Arg.var p_28.fst, ()))) Blocks.nil) fun JsR =>
        Expr.jump JsR.fst (Arg.var p_0.fst, ())) mM := by
  have hnNat : (BitVec.ofNat 64 n).toNat = n := fm_ofNat_le24 hnLe
  have hnnLt : n * n < 2 ^ 48 := fm_nn_lt48 hnLe
  have hcol1 : (col + 1#64).toNat = col.toNat + 1 := fm_add1_le24 hcolLt hnLe
  let iP := col.toNat * n + col.toNat
  fsteps_straight
  fwhile_vars (μ := fun row => n - row.toNat)
    (inv := fun row mr =>
      ∃ (stR : PoolState) (mValsR : List Rat),
        stR.Wf ∧ st.Extends stR ∧ col.toNat + 1 ≤ row.toNat ∧
        row.toNat ≤ n ∧ mValsR.length = n * n ∧
        mValsR.getD iP 0 = qPiv ∧
        (∀ r, r < n → col.toNat + 1 ≤ r → r < row.toNat → mValsR.getD (r * n + col.toNat) 0 = 0) ∧
        qMatDetFn (n - col.toNat) (detSubMat mValsR n col.toNat) =
          qMatDetFn (n - col.toNat) (detSubMat mVals1 n col.toNat) ∧
        (BiPool.At pool stR ⋆ BigRatArrayAt stR mPtr mValsR ⋆
         BigRat.Slot fac ⋆ BigRat.Slot prod ⋆ R) mr)
  · rintro ⟨stR, mValsR, hwfR, hExtR, hrowGe, hrowLe, hmLenR, hpivREq, hzerosR, hdetREq, hmr⟩
    fbranch hrowLt hrowGeN
    · rw [hnNat] at hrowLt
      have hrowGt : col.toNat < row.toNat := hrowGe
      let iE := row.toNat * n + col.toNat
      have hCRlt : iP < iE := nat_row_col_lt_row hrowGt hcolLt
      have hptrEl := fm_ptr_rc (mPtr := mPtr) hnNat hnnLt hrowLt hcolLt
      have hrow1 : (row + 1#64).toNat = row.toNat + 1 := fm_add1_le24 hrowLt hnLe
      have hiPLt : iP < mValsR.length := hmLenR.symm ▸ nat_row_col_lt hcolLt hcolLt
      have hiELt : iE < mValsR.length := hmLenR.symm ▸ nat_row_col_lt hrowLt hcolLt
      let qEl := mValsR[iE]'hiELt
      have hpivRElem : mValsR[iP]'hiPLt = qPiv := by rwa [← list_getD_lt hiPLt]
      have helREq : mValsR.getD (row.toNat * n + col.toNat) 0 = qEl := list_getD_lt hiELt
      have hmFoc2 := bigRatArrayAt_focus2 (i := iP) (j := iE) hCRlt hiELt
        (fperm% hmr : (BigRatArrayAt stR mPtr mValsR ⋆ _) mr)
      dsimp only at hmFoc2
      obtain ⟨eln, _, hdeln, _, hmCEl⟩ := bigRat_atRat_unpack
        (fperm% hmFoc2 : (BigRat.AtRat stR (mPtr + BitVec.ofNat 64 (16 * iE)) qEl ⋆ _) mr)
      have hldElN : loadVal mr i64 (mPtr + (row * BitVec.ofNat 64 n + col) * (16 : BitVec 64)) =
          some eln := by
        rw [hptrEl]; exact loadVal_cell64 (fperm% hmCEl)
      fsteps_straight
      refine wp_join_state0 (α := Unit) (fun _ mrN =>
        ∃ (stN : PoolState) (mValsN : List Rat),
          stN.Wf ∧ st.Extends stN ∧ mValsN.length = n * n ∧
          mValsN.getD iP 0 = qPiv ∧
          (∀ r, r < n → col.toNat + 1 ≤ r → r < row.toNat + 1 → mValsN.getD (r * n + col.toNat) 0 =
            0) ∧
          qMatDetFn (n - col.toNat) (detSubMat mValsN n col.toNat) =
            qMatDetFn (n - col.toNat) (detSubMat mVals1 n col.toNat) ∧
          (BiPool.At pool stN ⋆ BigRatArrayAt stN mPtr mValsN ⋆
           BigRat.Slot fac ⋆ BigRat.Slot prod ⋆ R) mrN)
        (fun _ _ mrN ⟨stN, mValsN, hwfN, hExtN, hmLenN, hpivNEq, hzerosN, hdetNEq, hmrN⟩ => by
          fsteps_straight
          exact hBack (row + 1#64) mrN (hrow1 ▸ fk_sub_dec' hrowLt)
            ⟨stN, mValsN, hwfN, hExtN, hrow1 ▸ Nat.le_succ_of_le hrowGe,
             hrow1 ▸ Nat.succ_le_of_lt hrowLt, hmLenN, hpivNEq,
             by rw [hrow1]; exact hzerosN, hdetNEq, hmrN⟩)
        (fun Jr hJr => ?_)
      refine wp_ld hldElN ?_
      fbranch helNz hel0
      · obtain ⟨h1, h2, h3, hmDivPre⟩ := bigRatBinPre_disjoint
          (fperm% hmFoc2 :
            (BigRat.Slot fac ⋆ BigRat.AtRat stR (mPtr + BitVec.ofNat 64 (16 * iE)) qEl ⋆
             BigRat.AtRat stR (mPtr + BitVec.ofNat 64 (16 * iP)) (mValsR[iP]'hiPLt) ⋆ _) mr)
        rw [← hptrEl, ← hpivPtr] at hmDivPre
        refine wp_call_spec hBrDiv ?_; dsimp only [vals, Arg.val]
        refine ⟨stR, qEl, mValsR[iP]'hiPLt,
          BigRatArrayAt stR mPtr (mValsR.take iP) ⋆
          BigRatArrayAt stR (mPtr + BitVec.ofNat 64 (16 * (iP + 1)))
            ((mValsR.drop (iP + 1)).take (iE - (iP + 1))) ⋆
          BigRatArrayAt stR (mPtr + BitVec.ofNat 64 (16 * (iE + 1))) (mValsR.drop (iE + 1)) ⋆
          BigRat.Slot prod ⋆ R, hwfR, fperm% hmDivPre, ?_⟩
        dsimp only; intro rcD stD mD hrcD hwfD hExtRD
        have hExt0D := PoolState.Extends.trans hExtR hExtRD
        constructor
        · intro hrcD1 _ hmD; subst hrcD1
          rw [hptrEl, hpivPtr] at hmD
          have hmDPost := bigRatBinPost_disjoint h1 h2 h3
            (fperm% hmD : (BigRatBinPost stD fac _ _ qEl _ (qEl / mValsR[iP]'hiPLt) ⋆ _) mD)
          have hDivEq : qEl / mValsR[iP]'hiPLt = qEl / qPiv := by rw [hpivRElem]
          rw [hDivEq] at hmDPost
          have hmElSlot := bigRat_atRat_to_slot_sep
            (fperm% hmDPost : (BigRat.AtRat stD (mPtr + BitVec.ofNat 64 (16 * iE)) qEl ⋆ _) mD)
          obtain ⟨hokE1, hokE2, hmD2⟩ := bigRat_slot_store (hn := 1#64) (hd := 3#64) hmElSlot
          have hmEl0 := bigRat_atRat_pack (st := stD) (q := (0 : Rat))
            (m := storeMem (storeMem mD i64 (mPtr + BitVec.ofNat 64 (16 * iE)) 1#64)
              i64 (mPtr + BitVec.ofNat 64 (16 * iE) + 8#64) 3#64)
            (BigInt.Denotes.zero stD) (BigInt.Denotes.one stD) hmD2
          fsep_apply! [BigRatArrayAt.mono hExtRD] at hmEl0
          have u2 := bigRatArrayAt_unfocus2 (xs := mValsR)
            (m := storeMem (storeMem mD i64 (mPtr + BitVec.ofNat 64 (16 * iE)) 1#64)
              i64 (mPtr + BitVec.ofNat 64 (16 * iE) + 8#64) 3#64)
            (i := iP) (j := iE) (qi := mValsR[iP]'hiPLt) (qj := (0 : Rat))
            (R := BiPool.At pool stD ⋆ BigRat.AtRat stD fac (qEl / qPiv) ⋆ BigRat.Slot prod ⋆ R)
            hCRlt hiELt (fperm% hmEl0)
          rw [List.set_getElem_self] at u2
          rw [← hptrEl] at hokE1 hokE2 u2
          fguard; refine wp_st_imm hokE1 ?_; fsteps_straight
          refine wp_st_imm hokE2 ?_; fsteps_straight
          refine fmpq_mat_det_elim_k_wp hBrMul hBrSub (st := stD)
            (savedTop := savedTop) (n := n) (mVals0 := mValsR.set iE 0) (qFac := qEl / qPiv)
            hwfD (PoolState.Extends.refl stD) hnLe hcolLt hrowGt hrowLt
            (by simp [hmLenR])
            (fun stF mF hwfF hExtDF hmF => hFail stF mF hwfF (PoolState.Extends.trans hExt0D hExtDF)
              hmF)
            ?_ (fperm% u2)
          intro stK mK mValsK hwfK hExtDK hmLenK hInvK hmK
          have hExt0K := PoolState.Extends.trans hExt0D hExtDK
          have hstep : ∀ r c, r < n → c < n →
              mValsK.getD (r * n + c) 0 =
                if r = row.toNat ∧ c = col.toNat then 0
                else if r = row.toNat ∧ col.toNat + 1 ≤ c then
                  mValsR.getD (r * n + c) 0 - (qEl / qPiv) * mValsR.getD (col.toNat * n + c) 0
                else mValsR.getD (r * n + c) 0 := by
            intro r c hr hc
            rw [hInvK r c hr hc, list_getD_set _ iE (r * n + c) _ _ hiELt,
              list_getD_set _ iE (col.toNat * n + c) _ _ hiELt]
            by_cases hE : r = row.toNat ∧ c = col.toNat
            · rcases hE with ⟨rfl, rfl⟩
              have hnot : ¬ (col.toNat + 1 ≤ col.toNat) := Nat.not_succ_le_self _
              simp only [hnot, show row.toNat * n + col.toNat = iE from rfl, and_self, and_false,
                ↓reduceIte]
            · have hne : r * n + c ≠ iE := fun heq => hE (nat_row_col_inj hc hcolLt heq)
              have hneC : col.toNat * n + c ≠ iE := fun heq =>
                Nat.ne_of_lt hrowGt (nat_row_col_inj hc hcolLt heq).1
              simp only [hE, hne, hneC, ↓reduceIte]
          have hpivK : mValsK.getD iP 0 = qPiv := by
            have h := hstep col.toNat col.toNat hcolLt hcolLt
            simp only [Nat.ne_of_lt hrowGt, false_and, ↓reduceIte] at h
            rw [h]; exact hpivREq
          have hzerosK : ∀ r, r < n → col.toNat + 1 ≤ r → r < row.toNat + 1 →
              mValsK.getD (r * n + col.toNat) 0 = 0 := by
            intro r hr hr1 hr2
            rw [hstep r col.toNat hr hcolLt]
            by_cases hrr : r = row.toNat
            · subst hrr; simp
            · simp only [hrr, false_and, ↓reduceIte]
              exact hzerosR r hr hr1 (fk_lt_succ_ne hr2 hrr)
          have hdetK : qMatDetFn (n - col.toNat) (detSubMat mValsK n col.toNat) =
              qMatDetFn (n - col.toNat) (detSubMat mVals1 n col.toNat) := by
            rw [← hdetREq]
            exact det_elim_row_preserves hcolLt hrowGt hrowLt hpivNz hpivREq helREq hstep
          exact hJr () mK ⟨stK, mValsK, hwfK, hExt0K, hmLenK, hpivK, hzerosK, hdetK, hmK⟩
        · intro hrcD0 hmD; subst hrcD0
          rw [hptrEl, hpivPtr] at hmD
          have hmDFail := bigRatBinFail_disjoint h1 h2 h3
            (fperm% hmD : (BigRatBinFail stD fac _ _ _ _ ⋆ _) mD)
          fsep_apply! [bigRat_atRat_to_slot_sep] at hmDFail
          have hmDSlots := bigRatArrayAt_focus2_to_slotsAt (xs := mValsR) (m := mD)
            (i := iP) (j := iE) hCRlt hiELt (fperm% hmDFail)
          rw [hmLenR] at hmDSlots
          fguard; exact hFail stD mD hwfD hExt0D (fperm% hmDSlots)
      · have helZero : qEl = 0 := (bigRat_ofRat_num_eq_zero_iff qEl).mp
          ((BigInt.Denotes.eq_one_iff hdeln).mp hel0)
        fsteps_straight
        refine hJr () mr ⟨stR, mValsR, hwfR, hExtR, hmLenR, hpivREq, ?_, hdetREq, hmr⟩
        intro r hr hr1 hr2
        by_cases hrr : r = row.toNat
        · subst hrr; rw [helREq]; exact helZero
        · exact hzerosR r hr hr1 (fk_lt_succ_ne hr2 hrr)
    · rw [hnNat] at hrowGeN
      have hrowN : row.toNat = n := Nat.le_antisymm hrowLe hrowGeN
      rw [hrowN] at hzerosR
      have hexp := det_col_step_expand hcolLt (fun r hr hge => hzerosR r hr hge hr)
      rw [hpivREq] at hexp
      fsteps_straight
      exact hDone stR mValsR mr hwfR hExtR hmLenR (by rw [← hdetREq, hexp]) hmr
  · fsteps_straight
    refine hJ (col + 1#64) mM ⟨stM, mVals1, hwfM, hExt0M, hcol1 ▸ Nat.le_refl _,
      hcol1 ▸ Nat.succ_le_of_lt hcolLt, hmLen1, hpivEq,
      fun r _ hr1 hr2 => absurd (hcol1 ▸ hr2) (Nat.not_lt_of_ge hr1), rfl, hmM⟩

/-! ## 5. Shared Memory Helpers & Full `fmpq_mat_det_wp` (`fmpqMatDetSpec`) -/

/-- Uniform postcondition unpacker for one `fmpq_mat_arena_alloc` call (OOM → `d = 0`,
non-null → `d = dWant` at `ar0.bufPtr + ar0.top`). Reused by `fmpq_mat_det` and `charpoly`. -/
theorem fmpq_mat_arena_alloc_step {arena p req : BitVec 64} {ar0 : ArenaState}
    {dWant : Nat} {P : Mem 64 → Prop} {m : Mem 64}
    (hwf0 : ar0.Wf)
    (hal : (((if req.toNat = 0 then 8 else req.toNat) + 7) / 8) * 8 = dWant)
    (hRes : (p = 0#64 ∧ (FlintArenaAt arena ar0 ⋆ P) m) ∨
      (p = ar0.bufPtr + BitVec.ofNat 64 ar0.top ∧ p ≠ 0#64 ∧
       (((if req.toNat = 0 then 8 else req.toNat) + 7) / 8) * 8 ≤ ar0.cap - ar0.top ∧
       (ar0.bump ((((if req.toNat = 0 then 8 else req.toNat) + 7) / 8) * 8)).Wf ∧
       ar0.Extends (ar0.bump ((((if req.toNat = 0 then 8 else req.toNat) + 7) / 8) * 8)) ∧
       (FlintArenaAt arena (ar0.bump ((((if req.toNat = 0 then 8 else req.toNat) + 7) / 8) * 8)) ⋆
         region p ((((if req.toNat = 0 then 8 else req.toNat) + 7) / 8) * 8) ⋆ P) m)) :
    ∃ (ar1 : ArenaState) (d : Nat), ar1.Wf ∧ ar1 = ar0.bump d ∧
      (p = 0#64 → d = 0) ∧
      (p ≠ 0#64 → d = dWant ∧ p = ar0.bufPtr + BitVec.ofNat 64 ar0.top) ∧
      (FlintArenaAt arena ar1 ⋆ region p d ⋆ P) m := by
  rcases hRes with ⟨h0, hm'⟩ | ⟨hEq, hNe, _, hwf1, _, hm'⟩
  · refine ⟨ar0, 0, hwf0, by simp [ArenaState.bump], fun _ => rfl, fun h => absurd h0 h, ?_⟩
    rw [region_zero]; fperm hm'
  · rw [hal] at hwf1 hm'
    exact ⟨ar0.bump dWant, dWant, hwf1, rfl, fun h => absurd h hNe, fun _ => ⟨rfl, hEq⟩, hm'⟩

/-- Copy one `BigRat` entry `dst->num = mat->entries[i].num; dst->den = mat->entries[i].den`. -/
theorem fmpq_mat_copy_entry_mem {st : PoolState} {dst mat i : BitVec 64} {M : FmpqMat}
    {P : Mem 64 → Prop} {m : Mem 64} (hi : i.toNat < M.entries.length)
    (hm : (BigRat.Slot dst ⋆ FmpqMatAt st mat M ⋆ P) m) :
    ∃ eMat en eMat1 ed1,
      loadVal m i64 mat = some eMat ∧
      loadVal m i64 (eMat + i * (16 : BitVec 64)) = some en ∧
      storeOk m i64 dst ∧
      loadVal (storeMem m i64 dst en) i64 mat = some eMat1 ∧
      loadVal (storeMem m i64 dst en) i64 (eMat1 + i * (16 : BitVec 64) + 8#64) = some ed1 ∧
      storeOk (storeMem m i64 dst en) i64 (dst + 8#64) ∧
      (BigRat.AtRat st dst (M.entries[i.toNat]'hi) ⋆ FmpqMatAt st mat M ⋆ P)
        (storeMem (storeMem m i64 dst en) i64 (dst + 8#64) ed1) := by
  obtain ⟨eMat, _, _, hmM⟩ := fmpqMatAt_unpack (fperm% hm : (FmpqMatAt st mat M ⋆ _) m)
  have hmFoc := bigRatArrayAt_focus (i := i.toNat) hi
    (fperm% hmM : (BigRatArrayAt st eMat M.entries ⋆ _) m)
  obtain ⟨en, _, hden, _, hmCE⟩ := bigRat_atRat_unpack hmFoc
  have hldEM : loadVal m i64 mat = some eMat := loadVal_cell64 (fperm% hmCE)
  have hldN : loadVal m i64 (eMat + i * (16 : BitVec 64)) = some en := by
    change loadVal m i64 (eMat + i * 16#64) = some en
    rw [bv64_ptr_add_mul16]; exact loadVal_cell64 (fperm% hmCE)
  have hmS : (BigRat.Slot dst ⋆ (FmpqMatAt st mat M ⋆ P)) m := fperm% hm
  rcases sep_iff.mp hmS with ⟨ma, mb, hu, hd, ⟨w0, w1, hma⟩, hmb⟩
  have hx0 : (cell64 dst w0 ⋆ (cell64 (dst + 8#64) w1 ⋆ (FmpqMatAt st mat M ⋆ P))) m := by
    have hy : ((cell64 _ w0 ⋆ cell64 _ w1) ⋆ _) m := sep_iff.mpr ⟨ma, mb, hu, hd, hma, hmb⟩
    fperm hy
  obtain ⟨hok1, hm1⟩ := store_cell64 en hx0
  obtain ⟨eMat1, _, _, hmM1⟩ := fmpqMatAt_unpack
    (fperm% hm1 : (FmpqMatAt st mat M ⋆ _) (storeMem m i64 dst en))
  have hmFoc1 := bigRatArrayAt_focus (i := i.toNat) hi
    (fperm% hmM1 : (BigRatArrayAt st eMat1 M.entries ⋆ _) (storeMem m i64 dst en))
  obtain ⟨_, ed1, _, hded1, hmCE1⟩ := bigRat_atRat_unpack hmFoc1
  have hldEM1 : loadVal (storeMem m i64 dst en) i64 mat = some eMat1 :=
    loadVal_cell64 (fperm% hmCE1)
  have hldD1 : loadVal (storeMem m i64 dst en) i64 (eMat1 + i * (16 : BitVec 64) + 8#64) =
      some ed1 := by
    change loadVal _ i64 (eMat1 + i * 16#64 + 8#64) = some ed1
    rw [bv64_ptr_add_mul16]; exact loadVal_cell64 (fperm% hmCE1)
  obtain ⟨hok2, hm2⟩ := store_cell64 ed1 (m := storeMem m i64 dst en)
    (fperm% hm1 : (cell64 (dst + 8#64) w1 ⋆ _) (storeMem m i64 dst en))
  have hbr := bigRat_atRat_pack (st := st) (q := M.entries[i.toNat]'hi)
    (m := storeMem (storeMem m i64 dst en) i64 (dst + 8#64) ed1) hden hded1 (fperm% hm2)
  exact ⟨eMat, en, eMat1, ed1, hldEM, hldN, hok1, hldEM1, hldD1, hok2, fperm% hbr⟩

/-- Reassemble a focused `BigRatArrayAt` after extending `stL` to `stX` without changing `xs[i]`. -/
theorem bigRatArrayAt_unfocus_mono {stL stX : PoolState} {p : BitVec 64} {xs : List Rat}
    {i : Nat} {P0 : Mem 64 → Prop} {m : Mem 64}
    (hExt : stL.Extends stX) (hi : i < xs.length)
    (hm : (BigRat.AtRat stX (p + BitVec.ofNat 64 (16 * i)) (xs[i]'hi) ⋆
           BigRatArrayAt stL p (xs.take i) ⋆
           BigRatArrayAt stL (p + BitVec.ofNat 64 (16 * (i + 1))) (xs.drop (i + 1)) ⋆ P0) m) :
    (BigRatArrayAt stX p xs ⋆ P0) m := by
  fsep_apply! [BigRatArrayAt.mono hExt] at hm
  have u1 := bigRatArrayAt_unfocus (xs := xs) (m := m) (i := i) (q' := xs[i]'hi) (R := P0) hi
    (fperm% hm)
  rwa [List.set_getElem_self] at u1

private theorem fmpq_mat_det_singular_mem {ctx pool arena det mat mPtr acc fac prod : BitVec 64}
    {stL : PoolState} {ar ar1 ar2 ar3 ar4 : ArenaState} {M : FmpqMat}
    {mVals : List Rat} {qAcc : Rat}
    {R : Mem 64 → Prop} {mp : Mem 64}
    (hwf4 : ar4.Wf) (hnLe : M.rows ≤ 0x00FFFFFF) (hmLen : mVals.length = M.rows * M.rows)
    (h1 : ar1 = ar.clearRetired.bump (16 * (M.rows * M.rows))) (h2 : ar2 = ar1.bump 16)
    (h3 : ar3 = ar2.bump 16) (h4 : ar4 = ar3.bump 16)
    (hmPtrEq : mPtr = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (haccEq : acc = ar.bufPtr + BitVec.ofNat 64 (ar.top + 16 * (M.rows * M.rows)))
    (hfacEq : fac = ar.bufPtr + BitVec.ofNat 64 (ar.top + 16 * (M.rows * M.rows) + 16))
    (hprodEq : prod = ar.bufPtr + BitVec.ofNat 64 (ar.top + 16 * (M.rows * M.rows) + 16 + 16))
    (hm : (BiPool.At pool stL ⋆ BigRatArrayAt stL mPtr mVals ⋆
           BigRat.AtRat stL acc qAcc ⋆ BigRat.Slot fac ⋆ BigRat.Slot prod ⋆
           DetTail ctx pool arena det mat ar ar4 M R stL) mp) :
    storeOk mp i64 det ∧
    storeOk (storeMem mp i64 det 1#64) i64 (det + 8#64) ∧
    storeOk (storeMem (storeMem mp i64 det 1#64) i64 (det + 8#64) 3#64) i64 (arena + 8#64) ∧
    (FlintPolyCtxPtrs ctx pool arena stL ar ⋆ BigRat.AtRat stL det (0 : Rat) ⋆
      FmpqMatAt stL mat M ⋆ R)
      (storeMem (storeMem (storeMem mp i64 det 1#64) i64 (det + 8#64) 3#64)
        i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  unfold DetTail at hm
  obtain ⟨hokD1, hokD2, hmDet⟩ := bigRat_slot_store (hn := 1#64) (hd := 3#64)
    (fperm% hm : (BigRat.Slot det ⋆ _) mp)
  have hdet0 := bigRat_atRat_pack (st := stL) (q := (0 : Rat))
    (m := storeMem (storeMem mp i64 det 1#64) i64 (det + 8#64) 3#64)
    (BigInt.Denotes.zero stL) (BigInt.Denotes.one stL) hmDet
  have d1 := bigRatArrayAt_to_memDom_sep (hmLen ▸ fm_16_le64 (fm_nn_lt48 hnLe))
    (fperm% hdet0 :
      (BigRatArrayAt stL mPtr mVals ⋆
        _) (storeMem (storeMem mp i64 det 1#64) i64 (det + 8#64) 3#64))
  rw [hmLen] at d1
  have d2 := bigRatAtRat_to_memDom_sep
    (fperm% d1 :
      (BigRat.AtRat stL acc _ ⋆ _) (storeMem (storeMem mp i64 det 1#64) i64 (det + 8#64) 3#64))
  fsep_apply! [bigRatSlot_to_memDom_sep] at d2
  obtain ⟨hokRel, hmRel⟩ := fmpq_mat_det_release4 (mPtr := mPtr) (acc := acc)
    (fac := fac) (prod := prod)
    (m := storeMem (storeMem mp i64 det 1#64) i64 (det + 8#64) 3#64)
    hwf4 h1 h2 h3 h4 (fun _ => hmPtrEq) (fun _ => haccEq) (fun _ => hfacEq) (fun _ => hprodEq)
    (fperm% d2 :
      (FlintArenaAt arena ar4 ⋆ MemDom (inRange mPtr (16 * (M.rows * M.rows))) ⋆
       MemDom (inRange acc 16) ⋆ MemDom (inRange fac 16) ⋆ MemDom (inRange prod 16) ⋆
       MemDom ar.retired ⋆ _) (storeMem (storeMem mp i64 det 1#64) i64 (det + 8#64) 3#64))
  have hctxAt := fm_ctxPtrs_pack
    (m := storeMem (storeMem (storeMem mp i64 det 1#64) i64 (det + 8#64) 3#64)
      i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) (fperm% hmRel)
  exact ⟨hokD1, hokD2, hokRel, fperm% hctxAt⟩

private theorem fmpq_mat_det_oom4_mem {ctx pool arena mPtr acc fac prod : BitVec 64}
    {st : PoolState} {ar ar1 ar2 ar3 ar4 : ArenaState} {d1 d2 d3 d4 : Nat}
    {P : Mem 64 → Prop} {m4 : Mem 64} (hwf4 : ar4.Wf)
    (h1 : ar1 = ar.clearRetired.bump d1) (h2 : ar2 = ar1.bump d2)
    (h3 : ar3 = ar2.bump d3) (h4 : ar4 = ar3.bump d4)
    (hd1Z : mPtr = 0#64 → d1 = 0)
    (hd1Nz : mPtr ≠ 0#64 → mPtr = ar.clearRetired.bufPtr + BitVec.ofNat 64 ar.clearRetired.top)
    (hd2Z : acc = 0#64 → d2 = 0) (hd2Nz : acc ≠ 0#64 → acc = ar1.bufPtr + BitVec.ofNat 64 ar1.top)
    (hd3Z : fac = 0#64 → d3 = 0) (hd3Nz : fac ≠ 0#64 → fac = ar2.bufPtr + BitVec.ofNat 64 ar2.top)
    (hd4Z : prod = 0#64 → d4 = 0) (hd4Nz : prod ≠ 0#64 → prod =
      ar3.bufPtr + BitVec.ofNat 64 ar3.top)
    (hm : (FlintArenaAt arena ar4 ⋆ region mPtr d1 ⋆ region acc d2 ⋆ region fac d3 ⋆
      region prod d4 ⋆ MemDom ar.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      BiPool.At pool st ⋆ P) m4) :
    storeOk m4 i64 (arena + 8#64) ∧
    (FlintPolyCtxPtrs ctx pool arena st ar ⋆ P)
      (storeMem m4 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have htop4 : ar.top + d1 + d2 + d3 + d4 < 2 ^ 64 := by
    have hlt := Nat.lt_trans (Nat.lt_of_le_of_lt hwf4.1 hwf4.2.1) (by decide : 2 ^ 58 < 2 ^ 64)
    rw [h4, h3, h2, h1] at hlt
    simpa [ArenaState.bump, ArenaState.clearRetired, Nat.add_assoc] using hlt
  have hle4 : d4 ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left d4 _) htop4)
  have h3lt : ar.top + d1 + d2 + d3 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ d4) htop4
  have hle3 : d3 ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left d3 _) h3lt)
  have h2lt : ar.top + d1 + d2 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ d3) h3lt
  have hle2 : d2 ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left d2 _) h2lt)
  have h1lt : ar.top + d1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ d2) h2lt
  have hle1 : d1 ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left d1 _) h1lt)
  rw [region_eq_memDom hle1, region_eq_memDom hle2, region_eq_memDom hle3,
    region_eq_memDom hle4] at hm
  obtain ⟨hokRel, hmRel⟩ := fmpq_mat_det_release4 (mPtr := mPtr) (acc := acc) (fac := fac)
    (prod := prod) (m := m4) hwf4 h1 h2 h3 h4
    (fun h => if h0 : mPtr = 0#64 then absurd (hd1Z h0) (Nat.ne_of_gt h) else hd1Nz h0)
    (fun h => if h0 : acc = 0#64 then absurd (hd2Z h0) (Nat.ne_of_gt h)
      else by rw [hd2Nz h0, h1]; rfl)
    (fun h => if h0 : fac = 0#64 then absurd (hd3Z h0) (Nat.ne_of_gt h) else by
      rw [hd3Nz h0, h2, h1]; simp [ArenaState.bump, ArenaState.clearRetired, Nat.add_assoc])
    (fun h => if h0 : prod = 0#64 then absurd (hd4Z h0) (Nat.ne_of_gt h) else by
      rw [hd4Nz h0, h3, h2, h1]; simp [ArenaState.bump, ArenaState.clearRetired, Nat.add_assoc])
    (fperm% hm)
  have hctxAt := fm_ctxPtrs_pack
    (m := storeMem m4 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) (fperm% hmRel)
  exact ⟨hokRel, fperm% hctxAt⟩

private theorem fmpq_mat_det_oom_loop_mem {ctx pool arena det mat mPtr acc fac prod : BitVec 64}
    {stF : PoolState} {ar ar1 ar2 ar3 ar4 : ArenaState} {M : FmpqMat}
    {R : Mem 64 → Prop} {mF : Mem 64} (hwf4 : ar4.Wf) (hnnLt : M.rows * M.rows < 2 ^ 48)
    (h1 : ar1 = ar.clearRetired.bump (16 * (M.rows * M.rows))) (h2 : ar2 = ar1.bump 16)
    (h3 : ar3 = ar2.bump 16) (h4 : ar4 = ar3.bump 16)
    (hmPtrEq : mPtr = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (haccEq : acc = ar.bufPtr + BitVec.ofNat 64 (ar.top + 16 * (M.rows * M.rows)))
    (hfacEq : fac = ar.bufPtr + BitVec.ofNat 64 (ar.top + 16 * (M.rows * M.rows) + 16))
    (hprodEq : prod = ar.bufPtr + BitVec.ofNat 64 (ar.top + 16 * (M.rows * M.rows) + 16 + 16))
    (hm : (BiPool.At pool stF ⋆ BigRatSlotsAt mPtr (M.rows * M.rows) ⋆ BigRat.Slot acc ⋆
      BigRat.Slot fac ⋆ BigRat.Slot prod ⋆ DetTail ctx pool arena det mat ar ar4 M R stF) mF) :
    storeOk mF i64 (arena + 8#64) ∧
    (FlintPolyCtxPtrs ctx pool arena stF ar ⋆ BigRat.Slot det ⋆ FmpqMatAt stF mat M ⋆ R)
      (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  unfold DetTail at hm
  have d1 := bigRatSlotsAt_to_memDom_sep (fm_16_le64 hnnLt)
    (fperm% hm : (BigRatSlotsAt mPtr (M.rows * M.rows) ⋆ _) mF)
  have d2 := bigRatSlot_to_memDom_sep (fperm% d1 : (BigRat.Slot acc ⋆ _) mF)
  have d3 := bigRatSlot_to_memDom_sep (fperm% d2 : (BigRat.Slot fac ⋆ _) mF)
  have d4 := bigRatSlot_to_memDom_sep (fperm% d3 : (BigRat.Slot prod ⋆ _) mF)
  obtain ⟨hokRel, hmRel⟩ := fmpq_mat_det_release4 (mPtr := mPtr) (acc := acc) (fac := fac)
    (prod := prod) (m := mF) hwf4 h1 h2 h3 h4
    (fun _ => hmPtrEq) (fun _ => haccEq) (fun _ => hfacEq) (fun _ => hprodEq) (fperm% d4)
  have hctxAt := fm_ctxPtrs_pack
    (m := storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) (fperm% hmRel)
  exact ⟨hokRel, fperm% hctxAt⟩

private theorem fmpq_mat_det_copy_step_mem {st : PoolState} {mPtr mat i : BitVec 64}
    {M : FmpqMat} {cnt : Nat} {P : Mem 64 → Prop} {mi : Mem 64}
    (hMlen : M.entries.length = cnt) (hilt : i.toNat < cnt)
    (hm : (BigRatArrayAt st mPtr (M.entries.take i.toNat) ⋆
           BigRatSlotsAt (mPtr + BitVec.ofNat 64 (16 * i.toNat)) (cnt - i.toNat) ⋆
           FmpqMatAt st mat M ⋆ P) mi) :
    ∃ eMatI en eMatI1 ed1,
      loadVal mi i64 mat = some eMatI ∧
      loadVal mi i64 (eMatI + i * (16 : BitVec 64)) = some en ∧
      storeOk mi i64 (mPtr + i * (16 : BitVec 64)) ∧
      loadVal (storeMem mi i64 (mPtr + i * (16 : BitVec 64)) en) i64 mat = some eMatI1 ∧
      loadVal (storeMem mi i64 (mPtr + i * (16 : BitVec 64)) en)
        i64 (eMatI1 + i * (16 : BitVec 64) + 8#64) = some ed1 ∧
      storeOk (storeMem mi i64 (mPtr + i * (16 : BitVec 64)) en)
        i64 (mPtr + i * (16 : BitVec 64) + 8#64) ∧
      (BigRatArrayAt st mPtr (M.entries.take (i.toNat + 1)) ⋆
       BigRatSlotsAt (mPtr + BitVec.ofNat 64 (16 * (i.toNat + 1))) (cnt - (i.toNat + 1)) ⋆
       FmpqMatAt st mat M ⋆ P)
        (storeMem (storeMem mi i64 (mPtr + i * (16 : BitVec 64)) en)
          i64 (mPtr + i * (16 : BitVec 64) + 8#64) ed1) := by
  have hiLen : i.toNat < M.entries.length := hMlen.symm ▸ hilt
  have hsub : cnt - i.toNat = 1 + (cnt - (i.toNat + 1)) := by
    rw [Nat.add_comm, Nat.sub_add_eq]
    exact (Nat.sub_add_cancel (Nat.sub_pos_of_lt hilt)).symm
  have hsp : BigRatSlotsAt (mPtr + BitVec.ofNat 64 (16 * i.toNat)) (cnt - i.toNat) =
      (BigRat.Slot (mPtr + BitVec.ofNat 64 (16 * i.toNat)) ⋆
       BigRatSlotsAt (mPtr + BitVec.ofNat 64 (16 * (i.toNat + 1))) (cnt - (i.toNat + 1))) := by
    rw [hsub, bigRatSlotsAt_add]
    simp only [BigRatSlotsAt, sep_emp, Nat.mul_one]
    congr 2; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
  rw [hsp] at hm
  obtain ⟨eMatI, en, eMatI1, ed1, l1, l2, ok1, l3, l4, ok2, hbr⟩ :=
    fmpq_mat_copy_entry_mem (dst := mPtr + BitVec.ofNat 64 (16 * i.toNat)) (i := i) hiLen
      (fperm% hm :
        (BigRat.Slot (mPtr + BitVec.ofNat 64 (16 * i.toNat)) ⋆ FmpqMatAt st mat M ⋆ _) mi)
  have hptrM : mPtr + i * (16 : BitVec 64) = mPtr + BitVec.ofNat 64 (16 * i.toNat) :=
    bv64_ptr_add_mul16 mPtr i
  rw [← hptrM] at ok1 l3 l4 ok2
  refine ⟨eMatI, en, eMatI1, ed1, l1, l2, ok1, l3, l4, ok2, ?_⟩
  have htake : M.entries.take (i.toNat + 1) =
      M.entries.take i.toNat ++ [M.entries[i.toNat]'hiLen] :=
    List.take_succ_eq_append_getElem hiLen
  have htLen : (M.entries.take i.toNat).length = i.toNat :=
    List.length_take_of_le (Nat.le_of_lt hiLen)
  rw [htake, bigRatArrayAt_append, htLen, hptrM]; simp only [BigRatArrayAt, sep_emp]
  fperm hbr

private theorem fmpq_mat_det_align16_mul {k : Nat} (hkPos : 0 < k) (hkLt : k < 2 ^ 48) :
    (((if (BitVec.ofNat 64 k * (16 : BitVec 64)).toNat = 0 then 8
      else (BitVec.ofNat 64 k * (16 : BitVec 64)).toNat) + 7) / 8) * 8 = 16 * k := by
  have hb : (BitVec.ofNat 64 k * (16 : BitVec 64)).toNat = 16 * k := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (16 : BitVec 64).toNat = 16 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans hkLt (by decide)), Nat.mul_comm,
      Nat.mod_eq_of_lt (fm_16_lt64 hkLt)]
  rw [hb]; simp only [Nat.ne_of_gt (Nat.mul_pos (by decide : 0 < 16) hkPos), ↓reduceIte]
  rw [show 16 * k = 8 * (2 * k) by rw [← Nat.mul_assoc],
    Nat.mul_add_div (by decide : 0 < 8), show 7 / 8 = 0 from rfl, Nat.add_zero,
    Nat.mul_comm (2 * k) 8, ← Nat.mul_assoc]

private theorem fmpq_mat_det_regions4_to_slots {mPtr acc fac prod : BitVec 64} {cnt : Nat}
    {P : Mem 64 → Prop} {m4 : Mem 64} (hcntLt : cnt < 2 ^ 48)
    (hm : (region mPtr (16 * cnt) ⋆ region acc 16 ⋆ region fac 16 ⋆ region prod 16 ⋆ P) m4) :
    (BigRatSlotsAt mPtr cnt ⋆ BigRat.Slot acc ⋆ BigRat.Slot fac ⋆ BigRat.Slot prod ⋆ P) m4 := by
  have hmMS := region_to_bigRatSlotsAt_sep (n := cnt) (fm_16_le64 hcntLt)
    (fperm% hm : (region mPtr (16 * cnt) ⋆ _) m4)
  have hmAccS := region_to_bigRatSlotsAt_sep (n := 1) (by decide)
    (fperm% hmMS : (region acc 16 ⋆ _) m4)
  have hmFacS := region_to_bigRatSlotsAt_sep (n := 1) (by decide)
    (fperm% hmAccS : (region fac 16 ⋆ _) m4)
  have hmProdS := region_to_bigRatSlotsAt_sep (n := 1) (by decide)
    (fperm% hmFacS : (region prod 16 ⋆ _) m4)
  rw [show BigRatSlotsAt acc 1 = (BigRat.Slot acc ⋆ emp) from rfl,
    show BigRatSlotsAt fac 1 = (BigRat.Slot fac ⋆ emp) from rfl,
    show BigRatSlotsAt prod 1 = (BigRat.Slot prod ⋆ emp) from rfl] at hmProdS
  simp only [sep_emp] at hmProdS
  fperm hmProdS

private theorem fmpq_mat_det_piv_load_num {stL : PoolState} {mPtr piv col : BitVec 64}
    {n : Nat} {mVals : List Rat} {P : Mem 64 → Prop} {mp : Mem 64}
    (hnLt : n < 2 ^ 28) (hnnLt : n * n < 2 ^ 48)
    (hpivLt : piv.toNat < n) (hcolLt : col.toNat < n) (hmLen : mVals.length = n * n)
    (hm : (BigRatArrayAt stL mPtr mVals ⋆ P) mp) :
    ∃ pn : BitVec 64,
      BigInt.Denotes stL pn
        (BigRat.ofRat (mVals[piv.toNat * n + col.toNat]'(by
          rw [hmLen]; exact nat_row_col_lt hpivLt hcolLt))).num ∧
      loadVal mp i64 (mPtr + (piv * BitVec.ofNat 64 n + col) * (16 : BitVec 64)) = some pn := by
  have hnNat : (BitVec.ofNat 64 n).toNat = n := fk_ofNat64 (Nat.lt_trans hnLt (by decide))
  have hmFoc := bigRatArrayAt_focus (i := piv.toNat * n + col.toNat)
    (by rw [hmLen]; exact nat_row_col_lt hpivLt hcolLt) hm
  obtain ⟨pn, _, hdpn, _, hmCP⟩ := bigRat_atRat_unpack hmFoc
  refine ⟨pn, hdpn, ?_⟩
  rw [fm_ptr_rc (mPtr := mPtr) hnNat hnnLt hpivLt hcolLt]
  exact loadVal_cell64 (fperm% hmCP)

private theorem fmpq_mat_det_mul_ok_mem {stL stM : PoolState}
    {ctx pool arena det mat mPtr acc : BitVec 64} {ar ar4 : ArenaState}
    {mVals1 : List Rat} {qAcc qPiv : Rat} {M : FmpqMat} {i : Nat}
    {R P : Mem 64 → Prop} {mM : Mem 64}
    (hExtLM : stL.Extends stM) (hi : i < mVals1.length)
    (hneAP : acc ≠ mPtr + BitVec.ofNat 64 (16 * i)) (hqEq : qPiv = mVals1[i]'hi)
    (hmM : (BigRatBinPost stM acc acc (mPtr + BitVec.ofNat 64 (16 * i)) qAcc qPiv (qAcc * qPiv) ⋆
      BigRatArrayAt stL mPtr (mVals1.take i) ⋆
      BigRatArrayAt stL (mPtr + BitVec.ofNat 64 (16 * (i + 1))) (mVals1.drop (i + 1)) ⋆
      DetTail ctx pool arena det mat ar ar4 M R stL ⋆ P) mM) :
    (BigRatArrayAt stM mPtr mVals1 ⋆ BigRat.AtRat stM acc (qAcc * qPiv) ⋆
      DetTail ctx pool arena det mat ar ar4 M R stM ⋆ P) mM := by
  subst hqEq
  have hmPost := bigRatBinPost_inplace_l (m := mM) hneAP (fperm% hmM)
  have hmM0 := bigRatArrayAt_unfocus_mono (p := mPtr) (m := mM)
    (P0 := BigRat.AtRat stM acc (qAcc * mVals1[i]'hi) ⋆
      DetTail ctx pool arena det mat ar ar4 M R stL ⋆ P)
    hExtLM hi (fperm% hmPost)
  have hmM1 : (DetTail ctx pool arena det mat ar ar4 M R stM ⋆ _) mM :=
    sep_mono (fun _ h => DetTail.mono hExtLM h)
      (fperm% hmM0 : (DetTail ctx pool arena det mat ar ar4 M R stL ⋆ _) mM)
  fperm hmM1

private theorem fmpq_mat_det_mul_fail_mem {stL stM : PoolState}
    {ctx pool arena det mat mPtr acc : BitVec 64} {ar ar4 : ArenaState}
    {mVals1 : List Rat} {qAcc qPiv : Rat} {M : FmpqMat} {i : Nat}
    {R P : Mem 64 → Prop} {mM : Mem 64}
    (hExtLM : stL.Extends stM) (hi : i < mVals1.length)
    (hneAP : acc ≠ mPtr + BitVec.ofNat 64 (16 * i)) (hqEq : qPiv = mVals1[i]'hi)
    (hmM : (BigRatBinFail stM acc acc (mPtr + BitVec.ofNat 64 (16 * i)) qAcc qPiv ⋆
      BigRatArrayAt stL mPtr (mVals1.take i) ⋆
      BigRatArrayAt stL (mPtr + BitVec.ofNat 64 (16 * (i + 1))) (mVals1.drop (i + 1)) ⋆
      DetTail ctx pool arena det mat ar ar4 M R stL ⋆ P) mM) :
    (BigRatSlotsAt mPtr mVals1.length ⋆ BigRat.Slot acc ⋆
      DetTail ctx pool arena det mat ar ar4 M R stM ⋆ P) mM := by
  subst hqEq
  have hmFail := bigRatBinFail_inplace_l (m := mM) hneAP (fperm% hmM)
  have hmM0 := bigRatArrayAt_unfocus_mono (p := mPtr) (m := mM)
    (P0 := BigRat.Slot acc ⋆ DetTail ctx pool arena det mat ar ar4 M R stL ⋆ P)
    hExtLM hi (fperm% hmFail)
  fsep_apply [bigRatArrayAt_to_slotsAt_sep] at hmM0
  have hmM1 : (DetTail ctx pool arena det mat ar ar4 M R stM ⋆ _) mM :=
    sep_mono (fun _ h => DetTail.mono hExtLM h)
      (fperm% hmM0 : (DetTail ctx pool arena det mat ar ar4 M R stL ⋆ _) mM)
  fperm hmM1

/-- Explicit-pointer Gaussian-elimination determinant WP core (`FlintPolyCtxPtrs`-preserving). -/
private theorem fmpq_mat_det_ptrs_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpq_mat_arena_alloc" fmpqMatArenaAllocSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    (hBrSub : Γ.Has "br_sub" brSubOomAliasSpec)
    (hBrMul : Γ.Has "br_mul" brMulOomAliasSpec)
    (hBrDiv : Γ.Has "br_div" brDivOomAliasSpec)
    {ctx det mat pool arena : BitVec 64} {st : PoolState} {ar : ArenaState}
    {M : FmpqMat} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (harWf : ar.Wf) (hsq : M.rows = M.cols)
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ BigRat.Slot det ⋆ FmpqMatAt st mat M ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (rc = 1#64 → (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ BigRat.AtRat st' det (qMatDet M) ⋆
        FmpqMatAt st' mat M ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ BigRat.Slot det ⋆
        FmpqMatAt st' mat M ⋆ R) m' → Q (0#64, ()) m')) :
    Func.wp Γ fmpq_mat_det.body (ctx, det, mat, ()) m Q X := by
  have hmP : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ BigRat.Slot det ⋆
      FmpqMatAt st mat M ⋆ R) m := hm
  obtain ⟨eMat, hMwf, hltM, hmM⟩ := fmpqMatAt_unpack (fperm% hmP : (FmpqMatAt st mat M ⋆ _) m)
  have hctxFlat := fm_ctxPtrs_unpack (fperm% hmM : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  have hnLt : M.rows < 2 ^ 28 := fm_qMat_rows_lt_of_sq hsq hltM
  have hnNat : (BitVec.ofNat 64 M.rows).toNat = M.rows :=
    fk_ofNat64 (Nat.lt_trans hnLt (by decide))
  have hldR : loadVal m i64 (mat + 8#64) = some (BitVec.ofNat 64 M.rows) :=
    loadVal_cell64 (fperm% hctxFlat)
  have hldC : loadVal m i64 (mat + 16#64) = some (BitVec.ofNat 64 M.cols) :=
    loadVal_cell64 (fperm% hctxFlat)
  dsimp only [Func.wp, fmpq_mat_det, fmpq_mat_det_body]
  fsteps_straight; refine wp_ld hldR ?_; fsteps_straight; refine wp_ld hldC ?_; fsteps_straight
  fbranch hneRC heqRC
  · exact absurd (by rw [hsq]) hneRC
  fsteps_straight; refine wp_ld hldR ?_; fsteps_straight
  fbranch hn0 hnNz
  · have h0 : M.rows = 0 := by have := bv64_eq_zero_toNat hn0; rwa [hnNat] at this
    obtain ⟨hok1, hok2, hm2⟩ := bigRat_slot_store (hn := 3#64) (hd := 3#64)
      (fperm% hm : (BigRat.Slot det ⋆ _) m)
    have hbr := bigRat_atRat_pack (st := st) (q := qMatDet M)
      (by unfold qMatDet; rw [h0]; exact BigInt.Denotes.one st)
      (by unfold qMatDet; rw [h0]; exact BigInt.Denotes.one st) hm2
    refine wp_st_imm hok1 ?_; fsteps_straight; refine wp_st_imm hok2 ?_; fsteps_straight
    exact (hQ 1#64 st ar _ (Or.inr rfl) hwf (PoolState.Extends.refl st) harWf
      (ArenaState.Extends.refl ar)).1 rfl (fperm% hbr)
  fbranch hn1 hnNe1
  · have h1 : M.rows = 1 := by have := congrArg BitVec.toNat hn1; rwa [hnNat] at this
    have hM1 : M.entries.length = 1 := by rw [hMwf, ← hsq, h1]
    obtain ⟨e0, en, e1, ed, l1, l2, ok1, l3, l4, ok2, hm2⟩ :=
      fmpq_mat_copy_entry_mem (i := 0#64) (by simp [hM1])
        (fperm% hm : (BigRat.Slot det ⋆ FmpqMatAt st mat M ⋆ _) m)
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hm2
    rw [← qMatDet_one h1 (hsq ▸ h1) hMwf] at hm2
    refine wp_ld l1 ?_; fsteps_straight; refine wp_ld l2 ?_; refine wp_st ok1 ?_
    fsteps_straight; refine wp_ld l3 ?_; fsteps_straight; refine wp_ld l4 ?_
    fsteps_straight; refine wp_st ok2 ?_; fsteps_straight
    exact (hQ 1#64 st ar _ (Or.inr rfl) hwf (PoolState.Extends.refl st) harWf
      (ArenaState.Extends.refl ar)).1 rfl (fperm% hm2)
  fbranch hnBig hnSmall
  · fsteps_straight
    exact (hQ 0#64 st ar m (Or.inl rfl) hwf (PoolState.Extends.refl st) harWf
      (ArenaState.Extends.refl ar)).2 rfl hm
  have hnLe : M.rows ≤ 0x00FFFFFF := by rw [hnNat] at hnSmall; exact hnSmall
  have hnPos : 0 < M.rows := Nat.pos_of_ne_zero (fun h => hnNz (by rw [h]; rfl))
  have hnnPos : 0 < M.rows * M.rows := Nat.mul_pos hnPos hnPos
  have hnnLt : M.rows * M.rows < 2 ^ 48 := fm_nn_lt48 hnLe
  have hcntEq : BitVec.ofNat 64 M.rows * BitVec.ofNat 64 M.rows =
      BitVec.ofNat 64 (M.rows * M.rows) := (BitVec.ofNat_mul ..).symm
  have hcntNat : (BitVec.ofNat 64 M.rows * BitVec.ofNat 64 M.rows).toNat = M.rows * M.rows := by
    rw [hcntEq, fk_ofNat64 (fm_nn_lt64 hnLe)]
  have hldPool : loadVal m i64 ctx = some pool := loadVal_cell64 (fperm% hctxFlat)
  have hldArena : loadVal m i64 (ctx + 8#64) = some arena := loadVal_cell64 (fperm% hctxFlat)
  have hldTop : loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
    loadVal_cell64 (fperm% [FlintArenaAt] hctxFlat)
  fsteps_straight; refine wp_ld hldArena ?_; fsteps_straight; refine wp_ld hldPool ?_
  fsteps_straight; refine wp_ld hldTop ?_; fsteps_straight
  have hal1 : (((if (BitVec.ofNat 64 M.rows * BitVec.ofNat 64 M.rows * (16 : BitVec 64)).toNat = 0
      then 8
      else (BitVec.ofNat 64 M.rows * BitVec.ofNat 64 M.rows * (16 : BitVec 64)).toNat) + 7) / 8) *
      8 = 16 * (M.rows * M.rows) := by
    rw [hcntEq]; exact fmpq_mat_det_align16_mul hnnPos hnnLt
  have hal16 : (((if (16 : BitVec 64).toNat = 0 then 8 else (16 : BitVec 64).toNat) + 7) / 8) * 8 =
      16 := by decide
  have hmCtx := fm_ctxPtrs_unpack (fperm% hmP : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  have hmFrame := arena_enter_frame (fperm% hmCtx : (FlintArenaAt arena ar ⋆ _) m)
  -- 4 bump allocations (`mPtr`, `acc`, `fac`, `prod`)
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar.clearRetired, _, ArenaState.Wf.clearRetired harWf, fperm% hmFrame, ?_⟩
  dsimp only; intro mPtr m1 hRes1
  obtain ⟨ar1, d1, hwf1, har1Eq, hd1Z, hd1Nz, hmS1⟩ :=
    fmpq_mat_arena_alloc_step (ArenaState.Wf.clearRetired harWf) hal1 hRes1
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar1, _, hwf1, fperm% hmS1, ?_⟩
  dsimp only; intro acc m2 hRes2
  obtain ⟨ar2, d2, hwf2, har2Eq, hd2Z, hd2Nz, hmS2⟩ := fmpq_mat_arena_alloc_step hwf1 hal16 hRes2
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar2, _, hwf2, fperm% hmS2, ?_⟩
  dsimp only; intro fac m3 hRes3
  obtain ⟨ar3, d3, hwf3, har3Eq, hd3Z, hd3Nz, hmS3⟩ := fmpq_mat_arena_alloc_step hwf2 hal16 hRes3
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar3, _, hwf3, fperm% hmS3, ?_⟩
  dsimp only; intro prod m4 hRes4
  obtain ⟨ar4, d4, hwf4, har4Eq, hd4Z, hd4Nz, hmS4⟩ := fmpq_mat_arena_alloc_step hwf3 hal16 hRes4
  have hOom4 : wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
       Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 ar.top)) (Arg.var p.fst)
         (Expr.ret (Arg.imm 0, ()))) m4 := by
    obtain ⟨hokRel, hctxAt⟩ := fmpq_mat_det_oom4_mem (ctx := ctx) (pool := pool) (arena := arena)
      (st := st) (P := BigRat.Slot det ⋆ FmpqMatAt st mat M ⋆ R) (m4 := m4)
      hwf4 har1Eq har2Eq har3Eq har4Eq hd1Z (fun h => (hd1Nz h).2) hd2Z (fun h => (hd2Nz h).2)
      hd3Z (fun h => (hd3Nz h).2) hd4Z (fun h => (hd4Nz h).2) (fperm% hmS4)
    exact wp_ret_store_off hokRel <|
      (hQ 0#64 st ar _ (Or.inl rfl) hwf (PoolState.Extends.refl st) harWf
        (ArenaState.Extends.refl ar)).2 rfl (fperm% hctxAt)
  refine wp_join_group (ts := []) (fun _ m' => m' = m4)
    (fun _ _ m' hm' => by subst hm'; dsimp only [Blocks.get_here]; exact hOom4)
    (fun Joom hJoom => ?_)
  fbranch hmNull hmNn; · exact hJoom () m4 rfl
  fbranch haNull haNn; · exact hJoom () m4 rfl
  fbranch hfNull hfNn; · exact hJoom () m4 rfl
  fbranch hpNull hpNn; · exact hJoom () m4 rfl
  obtain ⟨hd1Eq, hmPtrEq⟩ := hd1Nz hmNn
  obtain ⟨hd2Eq, haccEq0⟩ := hd2Nz haNn
  obtain ⟨hd3Eq, hfacEq0⟩ := hd3Nz hfNn
  obtain ⟨hd4Eq, hprodEq0⟩ := hd4Nz hpNn
  subst hd1Eq; subst hd2Eq; subst hd3Eq; subst hd4Eq
  have haccEq : acc = ar.bufPtr + BitVec.ofNat 64 (ar.top + 16 * (M.rows * M.rows)) := by
    rw [haccEq0, har1Eq]; rfl
  have hfacEq : fac = ar.bufPtr + BitVec.ofNat 64 (ar.top + 16 * (M.rows * M.rows) + 16) := by
    rw [hfacEq0, har2Eq, har1Eq]; simp [ArenaState.bump, ArenaState.clearRetired, Nat.add_assoc]
  have hprodEq :
      prod = ar.bufPtr + BitVec.ofNat 64 (ar.top + 16 * (M.rows * M.rows) + 16 + 16) := by
    rw [hprodEq0, har3Eq, har2Eq, har1Eq]
    simp [ArenaState.bump, ArenaState.clearRetired, Nat.add_assoc]
  have hmProdS := fmpq_mat_det_regions4_to_slots (mPtr := mPtr) (acc := acc) (fac := fac)
    (prod := prod) (cnt := M.rows * M.rows) (m4 := m4) hnnLt (fperm% hmS4)
  have hmProdSB : (BiPool.At pool st ⋆ BigRatSlotsAt mPtr (M.rows * M.rows) ⋆
      BigRat.Slot acc ⋆ BigRat.Slot fac ⋆ BigRat.Slot prod ⋆
      DetTail ctx pool arena det mat ar ar4 M R st) m4 := by
    unfold DetTail; fperm hmProdS
  have hOomLoop : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st.Extends stF →
      (BiPool.At pool stF ⋆ BigRatSlotsAt mPtr (M.rows * M.rows) ⋆
       BigRat.Slot acc ⋆ BigRat.Slot fac ⋆ BigRat.Slot prod ⋆
       DetTail ctx pool arena det mat ar ar4 M R stF) mF →
      wp Γ Q X
        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
         Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 ar.top)) (Arg.var p.fst)
           (Expr.ret (Arg.imm 0, ()))) mF := by
    intro stF mF hwfF hExtF hmF
    obtain ⟨hokRel, hctxAt⟩ := fmpq_mat_det_oom_loop_mem (ctx := ctx) (pool := pool)
      (arena := arena) (det := det) (mat := mat) (M := M) (stF := stF) (R := R) (mF := mF)
      hwf4 hnnLt har1Eq har2Eq har3Eq har4Eq hmPtrEq haccEq hfacEq hprodEq hmF
    exact wp_ret_store_off hokRel <|
      (hQ 0#64 stF ar _ (Or.inl rfl) hwfF hExtF harWf (ArenaState.Extends.refl ar)).2 rfl
        (fperm% hctxAt)
  -- Copy loop `m[0..cnt-1] = mat->entries[0..cnt-1]`
  have hMlen : M.entries.length = M.rows * M.rows := by rw [hMwf, ← hsq]
  fwhile_vars (μ := fun i => M.rows * M.rows - i.toNat)
    (inv := fun i mi =>
      i.toNat ≤ M.rows * M.rows ∧
      (BiPool.At pool st ⋆ BigRatArrayAt st mPtr (M.entries.take i.toNat) ⋆
       BigRatSlotsAt (mPtr + BitVec.ofNat 64 (16 * i.toNat)) (M.rows * M.rows - i.toNat) ⋆
       BigRat.Slot acc ⋆ BigRat.Slot fac ⋆ BigRat.Slot prod ⋆
       DetTail ctx pool arena det mat ar ar4 M R st) mi)
  · rintro ⟨hile, hmi⟩
    fbranch hilt hige
    · rw [hcntNat] at hilt
      unfold DetTail at hmi
      obtain ⟨eMatI, en, eMatI1, ed1, l1, l2, ok1, l3, l4, ok2, hbr⟩ :=
        fmpq_mat_det_copy_step_mem (st := st) (mPtr := mPtr) (mat := mat) (i := i) (mi := mi)
          hMlen hilt (fperm% hmi)
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := fm_add1_lt48 hilt hnnLt
      fsteps_straight; refine wp_ld l1 ?_; fsteps_straight; refine wp_ld l2 ?_
      fsteps_straight; refine wp_st ok1 ?_; fsteps_straight; refine wp_ld l3 ?_
      fsteps_straight; refine wp_ld l4 ?_; fsteps_straight; refine wp_st ok2 ?_
      fsteps_straight
      refine hBack (i + 1#64) _ (hi1 ▸ fk_sub_dec' hilt) ⟨hi1 ▸ Nat.succ_le_of_lt hilt, ?_⟩
      rw [hi1]; unfold DetTail; fperm hbr
    · rw [hcntNat] at hige
      have hiEq : i.toNat = M.rows * M.rows := Nat.le_antisymm hile hige
      rw [hiEq, Nat.sub_self, List.take_of_length_le (by rw [hMlen]; exact Nat.le_refl _)] at hmi
      simp only [BigRatSlotsAt, sep_emp] at hmi
      obtain ⟨hokA1, hokA2, hmiAcc⟩ := bigRat_slot_store (hn := 3#64) (hd := 3#64)
        (fperm% hmi : (BigRat.Slot acc ⋆ _) mi)
      have hacc1 := bigRat_atRat_pack (st := st) (q := (1 : Rat))
        (m := storeMem (storeMem mi i64 acc 3#64) i64 (acc + 8#64) 3#64)
        (BigInt.Denotes.one st) (BigInt.Denotes.one st) hmiAcc
      refine wp_st_imm hokA1 ?_; fsteps_straight; refine wp_st_imm hokA2 ?_; fsteps_straight
      -- Outer Gaussian elimination loop over `(neg_sign, col)`
      fwhile_vars (μ := fun _ col => M.rows - col.toNat)
        (inv := fun negSign col ml =>
          ∃ (stL : PoolState) (mVals : List Rat) (qAcc : Rat),
            stL.Wf ∧ st.Extends stL ∧
            (negSign = 0#64 ∨ negSign = 1#64) ∧ col.toNat ≤ M.rows ∧
            mVals.length = M.rows * M.rows ∧
            (if negSign = 0#64 then (1 : Rat) else -1) * qAcc *
              qMatDetFn (M.rows - col.toNat) (detSubMat mVals M.rows col.toNat) = qMatDet M ∧
            (BiPool.At pool stL ⋆ BigRatArrayAt stL mPtr mVals ⋆
             BigRat.AtRat stL acc qAcc ⋆ BigRat.Slot fac ⋆ BigRat.Slot prod ⋆
             DetTail ctx pool arena det mat ar ar4 M R stL) ml)
      · rintro ⟨stL, mVals, qAcc, hwfL, hExtL, hnegBit, hcolLe, hmLen, hDetInv, hml⟩
        fbranch hcolLt hcolGe
        · rw [hnNat] at hcolLt
          have hBackCol := hBack
          -- Step A: Pivot search `while (piv < n && m[piv * n + col].num == BI_ZERO)`
          fwhile_vars (μ := fun piv => M.rows - piv.toNat)
            (inv := fun piv mp =>
              mp = ml ∧ col.toNat ≤ piv.toNat ∧ piv.toNat ≤ M.rows ∧
              ∀ r (hr : r < M.rows), col.toNat ≤ r → r < piv.toNat →
                mVals[r * M.rows + col.toNat]'(by rw [hmLen]; exact nat_row_col_lt hr hcolLt) = 0)
          · rintro ⟨rfl, hpivGe, hpivLe, hzerosP⟩
            refine wp_join_state0 (α := Unit) (fun _ mp' =>
              mp' = mp ∧ (piv.toNat = M.rows ∨
                ∃ (hp : piv.toNat < M.rows),
                  mVals[piv.toNat * M.rows + col.toNat]'(by
                    rw [hmLen]; exact nat_row_col_lt hp hcolLt) ≠ 0))
              (fun _ _ mp' hExit => ?_) (fun Jp hJp => ?_)
            · rcases hExit with ⟨hmpEq, hPivExit⟩; subst mp'
              fbranch hpivEnd hpivOk
              · -- Singular matrix (`piv == n`): det = 0
                have hpivN : piv.toNat = M.rows := by
                  have := congrArg BitVec.toNat hpivEnd; rwa [hnNat] at this
                have hdetZero : qMatDet M = 0 := by
                  have hsub0 : qMatDetFn (M.rows - col.toNat) (detSubMat mVals M.rows col.toNat) =
                    0 := by
                    apply qMatDetFn_zero_col0 (Nat.sub_pos_of_lt hcolLt)
                    intro r hr; unfold detSubMat; rw [Nat.add_zero]
                    have hcr : col.toNat + r < M.rows := fm_add_sub_lt hcolLt hr
                    rw [list_getD_lt (by rw [hmLen]; exact nat_row_col_lt hcr hcolLt)]
                    exact hzerosP (col.toNat + r) hcr (Nat.le_add_right _ r) (hpivN.symm ▸ hcr)
                  rw [← hDetInv, hsub0, Rat.mul_zero]
                obtain ⟨hokD1, hokD2, hokRel, hmSing⟩ := fmpq_mat_det_singular_mem
                  (ctx := ctx) (pool := pool) (arena := arena) (det := det) (mat := mat)
                  (stL := stL) (M := M) (qAcc := qAcc) (mp := mp) (R := R) hwf4 hnLe hmLen
                  har1Eq har2Eq har3Eq har4Eq hmPtrEq haccEq hfacEq hprodEq hml
                rw [← hdetZero] at hmSing
                refine wp_st_imm hokD1 ?_; fsteps_straight; refine wp_st_imm hokD2 ?_
                exact wp_ret_store_off hokRel <|
                  (hQ 1#64 stL ar _ (Or.inr rfl) hwfL hExtL harWf
                    (ArenaState.Extends.refl ar)).1 rfl (fperm% hmSing)
              · have hpivLt : piv.toNat < M.rows := by
                  rcases hPivExit with hEqN | ⟨hlt, _⟩
                  · exact absurd (BitVec.eq_of_toNat_eq (by rw [hEqN, hnNat])) hpivOk
                  · exact hlt
                have hpivNz : mVals.getD (piv.toNat * M.rows + col.toNat) 0 ≠ 0 := by
                  rw [list_getD_lt (by rw [hmLen]; exact nat_row_col_lt hpivLt hcolLt)]
                  rcases hPivExit with hEqN | ⟨_, hnz⟩
                  · exact absurd hEqN (Nat.ne_of_lt hpivLt)
                  · exact hnz
                -- Step B: Join after optional row swap (`negSign1`, `mVals1`)
                fjoin_vars (inv := fun negSign1 mSw =>
                  ∃ mVals1 : List Rat,
                    (negSign1 = 0#64 ∨ negSign1 = 1#64) ∧ mVals1.length = M.rows * M.rows ∧
                    mVals1.getD (col.toNat * M.rows + col.toNat) 0 ≠ 0 ∧
                    (if negSign1 = 0#64 then (1 : Rat) else -1) * qAcc *
                      qMatDetFn (M.rows - col.toNat) (detSubMat mVals1 M.rows col.toNat) =
                      qMatDet M ∧
                    (BiPool.At pool stL ⋆ BigRatArrayAt stL mPtr mVals1 ⋆
                     BigRat.AtRat stL acc qAcc ⋆ BigRat.Slot fac ⋆ BigRat.Slot prod ⋆
                     DetTail ctx pool arena det mat ar ar4 M R stL) mSw)
                · rintro ⟨mVals1, hnegBit1, hmLen1, hpivElNz, hDetInv1, hmSw⟩
                  -- Step C: `br_mul(pool, acc, acc, &m[col * n + col])`
                  have hdiagIdx : col.toNat * M.rows + col.toNat < mVals1.length :=
                    hmLen1.symm ▸ nat_row_col_lt hcolLt hcolLt
                  have hptrPiv := fm_ptr_rc (mPtr := mPtr) hnNat hnnLt hcolLt hcolLt
                  let qPiv := mVals1[col.toNat * M.rows + col.toNat]'hdiagIdx
                  have hqPivGetD : mVals1.getD (col.toNat * M.rows + col.toNat) 0 = qPiv :=
                    list_getD_lt hdiagIdx
                  have hqPivNz : qPiv ≠ 0 := by rwa [← hqPivGetD]
                  have hmFocP := bigRatArrayAt_focus (i := col.toNat * M.rows + col.toNat)
                    hdiagIdx (fperm% hmSw : (BigRatArrayAt stL mPtr mVals1 ⋆ _) mSw)
                  obtain ⟨hneAP, hmMulPre⟩ := bigRatBinPre_inplace_l
                    (fperm% hmFocP :
                      (BigRat.AtRat stL acc qAcc ⋆
                       BigRat.AtRat stL
                         (mPtr + BitVec.ofNat 64 (16 * (col.toNat * M.rows + col.toNat)))
                         qPiv ⋆ _) mSw)
                  rw [← hptrPiv] at hmMulPre
                  fsteps_straight
                  refine wp_call_spec hBrMul ?_; dsimp only [vals, Arg.val]
                  refine ⟨stL, qAcc, qPiv, _, hwfL, fperm% hmMulPre, ?_⟩
                  dsimp only; intro rcM stM mM hrcM hwfM hExtLM
                  have hExt0M := PoolState.Extends.trans hExtL hExtLM
                  constructor
                  · intro hrc1 hmM; subst hrc1
                    rw [hptrPiv] at hmM
                    have hmM' := fmpq_mat_det_mul_ok_mem (ctx := ctx) (pool := pool)
                      (arena := arena) (det := det) (mat := mat) (ar := ar) (ar4 := ar4)
                      (M := M) (qAcc := qAcc) (qPiv := qPiv) (R := R) (mM := mM)
                      hExtLM hdiagIdx hneAP rfl (fperm% hmM)
                    fguard
                    have hcol1 : (col + 1#64).toNat = col.toNat + 1 := fm_add1_le24 hcolLt hnLe
                    refine fmpq_mat_det_elim_rows_wp hBrSub hBrMul hBrDiv
                      (st := stM) (savedTop := BitVec.ofNat 64 ar.top) (n := M.rows)
                      (mVals1 := mVals1) (qPiv := qPiv) (negSign1 := negSign1)
                      (R := BigRat.AtRat stM acc (qAcc * qPiv) ⋆
                        DetTail ctx pool arena det mat ar ar4 M R stM)
                      hwfM (PoolState.Extends.refl stM) hnLe hcolLt hptrPiv hmLen1 hqPivNz hqPivGetD
                      (fun stF mF hwfF hExtMF hmF => by
                        have hExt0F := PoolState.Extends.trans hExt0M hExtMF
                        fsep_apply [bigRat_atRat_to_slot_sep] at hmF
                        have hmFT : (DetTail ctx pool arena det mat ar ar4 M R stF ⋆ _) mF :=
                          sep_mono (fun _ h => DetTail.mono hExtMF h)
                            (fperm% hmF : (DetTail ctx pool arena det mat ar ar4 M R stM ⋆ _) mF)
                        exact hOomLoop stF mF hwfF hExt0F (fperm% hmFT))
                      (fun stR mValsR mr hwfR hExtMR hmLenR hexp hmr => by
                        have hExt0R := PoolState.Extends.trans hExt0M hExtMR
                        fsep_apply [BigRat.AtRat.mono hExtMR] at hmr
                        have hmrT : (DetTail ctx pool arena det mat ar ar4 M R stR ⋆ _) mr :=
                          sep_mono (fun _ h => DetTail.mono hExtMR h)
                            (fperm% hmr : (DetTail ctx pool arena det mat ar ar4 M R stM ⋆ _) mr)
                        have hdetNext : (if negSign1 = 0#64 then (1 : Rat) else -1) *
                            (qAcc * qPiv) *
                            qMatDetFn (M.rows - (col.toNat + 1))
                              (detSubMat mValsR M.rows (col.toNat + 1)) = qMatDet M := by
                          rw [← hDetInv1, hexp, Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc]
                        exact hBackCol negSign1 (col + 1#64) mr (hcol1 ▸ fk_sub_dec' hcolLt)
                          ⟨stR, mValsR, qAcc * qPiv, hwfR, hExt0R, hnegBit1,
                           hcol1 ▸ Nat.succ_le_of_lt hcolLt, hmLenR,
                           by rw [hcol1]; exact hdetNext, fperm% hmrT⟩)
                      (fperm% hmM')
                  · intro hrc0 hmM; subst hrc0
                    rw [hptrPiv] at hmM
                    have hmMSlots := fmpq_mat_det_mul_fail_mem (ctx := ctx) (pool := pool)
                      (arena := arena) (det := det) (mat := mat) (ar := ar) (ar4 := ar4)
                      (M := M) (qAcc := qAcc) (qPiv := qPiv) (R := R) (mM := mM)
                      hExtLM hdiagIdx hneAP rfl (fperm% hmM)
                    rw [hmLen1] at hmMSlots
                    fguard; exact hOomLoop stM mM hwfM hExt0M (fperm% hmMSlots)
                · -- Optional row swap via `fmpq_mat_det_swap_wp`
                  fbranch hpivNeCol hpivEqCol
                  · have hpivGt : col.toNat < piv.toNat :=
                      Nat.lt_of_le_of_ne hpivGe (fun h => hpivNeCol (BitVec.eq_of_toNat_eq h.symm))
                    dsimp only
                    refine fmpq_mat_det_swap_wp (negSign := negSign) (Jdone := J) (n := M.rows)
                      hnLe hcolLt hpivGt hpivLt hmLen
                      (fun mValsK mk hmLenK hSwInv hmk => ?_)
                      (fperm% hml : (BigRatArrayAt stL mPtr mVals ⋆ _) mp)
                    have hdetSw := det_swap_preserves hcolLt hpivGt hpivLt hSwInv
                    have hnegBit' : negSign ^^^ 1#64 = 0#64 ∨ negSign ^^^ 1#64 = 1#64 := by
                      rcases hnegBit with rfl | rfl <;> decide
                    have hsgnFlip : (if negSign ^^^ 1#64 = 0#64 then (1 : Rat) else -1) =
                        -(if negSign = 0#64 then (1 : Rat) else -1) := by
                      rcases hnegBit with rfl | rfl <;> decide
                    have hpivK : mValsK.getD (col.toNat * M.rows + col.toNat) 0 ≠ 0 := by
                      have h := hSwInv col.toNat col.toNat hcolLt hcolLt
                      simp only [Nat.le_refl, and_self, ↓reduceIte] at h
                      rw [h]; exact hpivNz
                    refine hJ (negSign ^^^ 1#64) mk ⟨mValsK, hnegBit', hmLenK, hpivK, ?_,
                      fperm% hmk⟩
                    rw [hsgnFlip, hdetSw, ← hDetInv, Rat.neg_mul, Rat.neg_mul, Rat.mul_neg,
                      Rat.neg_neg]
                  · subst hpivEqCol
                    fsteps_straight
                    exact hJ negSign mp ⟨mVals, hnegBit, hmLen, hpivNz, hDetInv, hml⟩
            · -- Pivot loop condition `piv < n && m[piv * n + col].num == BI_ZERO`
              fbranch hpivLt hpivGeN
              · rw [hnNat] at hpivLt
                obtain ⟨pn, hdpn, hldPN⟩ := fmpq_mat_det_piv_load_num hnLt hnnLt hpivLt hcolLt hmLen
                  (fperm% hml : (BigRatArrayAt stL mPtr mVals ⋆ _) mp)
                fsteps_straight; refine wp_ld hldPN ?_
                fbranch hpn0 hpnNz
                · have hq0 : mVals[piv.toNat * M.rows + col.toNat]'(by
                      rw [hmLen]; exact nat_row_col_lt hpivLt hcolLt) = 0 :=
                    (bigRat_ofRat_num_eq_zero_iff _).mp ((BigInt.Denotes.eq_one_iff hdpn).mp hpn0)
                  have hp1 : (piv + 1#64).toNat = piv.toNat + 1 := fm_add1_le24 hpivLt hnLe
                  fsteps_straight
                  refine hBack (piv + 1#64) mp (hp1 ▸ fk_sub_dec' hpivLt)
                    ⟨rfl, hp1 ▸ Nat.le_succ_of_le hpivGe, hp1 ▸ Nat.succ_le_of_lt hpivLt,
                    fun r hr hr1 hr2 => ?_⟩
                  rw [hp1] at hr2
                  by_cases hrp : r = piv.toNat
                  · subst hrp; exact hq0
                  · exact hzerosP r hr hr1 (fk_lt_succ_ne hr2 hrp)
                · have hqNz : mVals[piv.toNat * M.rows + col.toNat]'(by
                      rw [hmLen]; exact nat_row_col_lt hpivLt hcolLt) ≠ 0 := fun h0 =>
                    hpnNz ((BigInt.Denotes.eq_one_iff hdpn).mpr ((bigRat_ofRat_num_eq_zero_iff
                      _).mpr h0))
                  fsteps_straight; exact hJp () mp ⟨rfl, Or.inr ⟨hpivLt, hqNz⟩⟩
              · rw [hnNat] at hpivGeN
                fsteps_straight; exact hJp () mp ⟨rfl, Or.inl (Nat.le_antisymm hpivLe hpivGeN)⟩
          · fsteps_straight
            exact hJ col ml ⟨rfl, Nat.le_refl _, Nat.le_of_lt hcolLt,
              fun _ _ h1 h2 => absurd h2 (Nat.not_lt_of_ge h1)⟩
        · rw [hnNat] at hcolGe
          have hcolN : col.toNat = M.rows := Nat.le_antisymm hcolLe hcolGe
          rw [hcolN, Nat.sub_self] at hDetInv
          simp only [qMatDetFn, Rat.mul_one] at hDetInv
          have hmSlots := bigRatArrayAt_to_slotsAt_sep
            (fperm% hml : (BigRatArrayAt stL mPtr mVals ⋆ _) ml)
          rw [hmLen] at hmSlots
          exact fmpq_mat_det_finish_wp hNegOom hwfL hExtL harWf hwf4 hnLe
            har1Eq har2Eq har3Eq har4Eq hmPtrEq haccEq hfacEq hprodEq
            hnegBit hDetInv (fperm% hmSlots) hQ
      · fsteps_straight
        refine hJ 0#64 0#64 _ ⟨st, M.entries, 1, hwf, PoolState.Extends.refl st,
          Or.inl rfl, Nat.zero_le _, hMlen, ?_, fperm% hacc1⟩
        simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.sub_zero, ↓reduceIte, Rat.one_mul]
        unfold qMatDet
        apply qMatDetFn_congr; intro r c hr hc
        unfold detSubMat FmpqMat.get; simp [hsq]
  · fsteps_straight
    refine hJ 0#64 m4 ⟨Nat.zero_le _, ?_⟩
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.take_zero, BigRatArrayAt, Nat.mul_zero,
      BitVec.add_zero, Nat.sub_zero, sep_emp]
    fperm hmProdSB

/-- Exact Gaussian-elimination determinant WP soundness (`fmpq_mat_det`). -/
theorem fmpq_mat_det_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpq_mat_arena_alloc" fmpqMatArenaAllocSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    (hBrSub : Γ.Has "br_sub" brSubOomAliasSpec)
    (hBrMul : Γ.Has "br_mul" brMulOomAliasSpec)
    (hBrDiv : Γ.Has "br_div" brDivOomAliasSpec) :
    ∀ xs m Q X, fmpqMatDetSpec xs m Q X → Func.wp Γ fmpq_mat_det.body xs m Q X := by
  rintro ⟨ctx, det, mat, ⟨⟩⟩ m Q X ⟨st, ar, M, R, hwf, harWf, hsq, hm, hQ⟩
  obtain ⟨pool, arena, hmP⟩ := fm_ctxAt_to_ptrs (fperm% hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  refine fmpq_mat_det_ptrs_wp Γ hAlloc hNegOom hBrSub hBrMul hBrDiv
    (pool := pool) (arena := arena) (R := R) hwf harWf hsq (fperm% hmP) ?_
  intro rc st' ar' m' hrc hwf' hExt har' hExtAr
  refine ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩
  · have h := fm_ctxPtrs_to_at (fperm% hm' :
      (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆
        (BigRat.AtRat st' det (qMatDet M) ⋆ FmpqMatAt st' mat M ⋆ R)) m')
    exact (hQ rc st' ar' m' hrc hwf' hExt har' hExtAr).1 h1 (fperm% h)
  · have h := fm_ctxPtrs_to_at (fperm% hm' :
      (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ (BigRat.Slot det ⋆ FmpqMatAt st' mat M ⋆ R)) m')
    exact (hQ rc st' ar' m' hrc hwf' hExt har' hExtAr).2 h0 (fperm% h)

/-- Calcium-dependency `CaPolyCtxPtrs`-preserving WP soundness for `fmpq_mat_det`. -/
theorem fmpq_mat_det_ca_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpq_mat_arena_alloc" fmpqMatArenaAllocSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    (hBrSub : Γ.Has "br_sub" brSubOomAliasSpec)
    (hBrMul : Γ.Has "br_mul" brMulOomAliasSpec)
    (hBrDiv : Γ.Has "br_div" brDivOomAliasSpec) :
    ∀ xs m Q X, CaDeps.fmpqMatDetCtxSpec xs m Q X → Func.wp Γ fmpq_mat_det.body xs m Q X := by
  rintro ⟨ctx, det, mat, ⟨⟩⟩ m Q X ⟨pool, arena, st, ar, M, R, hwf, harWf, _hMwf, hsq, hm, hQ⟩
  refine fmpq_mat_det_ptrs_wp Γ hAlloc hNegOom hBrSub hBrMul hBrDiv hwf harWf hsq hm
    fun rc st' ar' m' hrc hwf' hExt har' hExtAr =>
      ⟨fun h1 hm' => (hQ rc st' ar' (qMatDet M) m' hrc ⟨hwf', hExt, har', hExtAr⟩).1 h1 rfl hm',
       fun h0 hm' => (hQ rc st' ar' 0 m' hrc ⟨hwf', hExt, har', hExtAr⟩).2 h0 hm'⟩

#assert_std3 fmpq_mat_det_wp
#assert_std3 fmpq_mat_det_ca_wp

end

end LeanQbe.T.Examples.Flint.Proofs
