/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.CaMat
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaTailKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Soundness Proof for `ca_mat_det` (`Flint/Proofs/CaMatDet.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `ca_mat_det` (Fn 105) of `Flint/Src/CaMat.lean`, including general all-`n` complex matrix
determinant soundness (`caMatDetC`) via pivoted Gaussian elimination over `CComplex`.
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
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.CaMat
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Pure Complex Determinant & `caDen` Gaussian-Elimination Lemmas -/

private theorem qMatDet_zero (es : List CaElemRef) : qMatDet (caMatAsFmpq 0 0 es) = 1 := rfl

private theorem qMatDet_one_rat (q : Rat) : qMatDet (caMatAsFmpq 1 1 [.rat q]) = q := by
  simp only [qMatDet, caMatAsFmpq, qMatDetFn, polyRatSum, FmpqMat.get, List.map_cons, List.map_nil]
  simp [List.getD, Rat.zero_add]

private theorem nat_row_col_lt {n r c : Nat} (hr : r < n) (hc : c < n) : r * n + c < n * n := by
  have h1 : (r + 1) * n ≤ n * n := Nat.mul_le_mul_right n hr
  rw [Nat.add_mul, Nat.one_mul] at h1; omega

private theorem nat_row_col_inj {n r1 r2 c1 c2 : Nat} (hc1 : c1 < n) (hc2 : c2 < n)
    (h : r1 * n + c1 = r2 * n + c2) : r1 = r2 ∧ c1 = c2 := by
  have hlt : ∀ a b, a < b → a * n + c1 < b * n + c2 := fun a b hab => by
    have h1 : (a + 1) * n ≤ b * n := Nat.mul_le_mul_right n hab
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hr : r1 = r2 := by
    by_cases h1 : r1 < r2
    · exact absurd h (Nat.ne_of_lt (hlt r1 r2 h1))
    · by_cases h2 : r2 < r1
      · have h3 : r2 * n + c2 < r1 * n + c1 := by
          have ha : (r2 + 1) * n ≤ r1 * n := Nat.mul_le_mul_right n h2
          rw [Nat.add_mul, Nat.one_mul] at ha; omega
        exact absurd h.symm (Nat.ne_of_lt h3)
      · omega
  subst hr; exact ⟨rfl, by omega⟩

private theorem list_getD_lt_ca {xs : List CaElemRef} {i : Nat} (hi : i < xs.length) :
    xs.getD i (.rat 0) = xs[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem list_getD_set_ca (xs : List CaElemRef) (i j : Nat) (v : CaElemRef)
    (hi : i < xs.length) :
    (xs.set i v).getD j (.rat 0) = if j = i then v else xs.getD j (.rat 0) := by
  by_cases hj : j < xs.length
  · rw [list_getD_lt_ca (by simp [hj]), list_getD_lt_ca hj]
    by_cases hji : j = i
    · subst hji; simp [List.getElem_set_self]
    · simp [hji, List.getElem_set_ne (Ne.symm hji)]
  · have hne : j ≠ i := by omega
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp; omega : (xs.set i v).length ≤ j),
      List.getElem?_eq_none (by omega : xs.length ≤ j), Option.getD_none, hne, ↓reduceIte]

private theorem caCSum_eq_cSum (f : Nat → CComplex) (n : Nat) : caCSum f n = cSum f n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [caCSum, cSum, ih]; rfl

private theorem caMatDetC_eq_detC (n : Nat) (A : Nat → Nat → CComplex) :
    caMatDetC n A = detC n A := by
  induction n generalizing A with
  | zero => rfl
  | succ m ih =>
    simp only [caMatDetC, detC, caCSum_eq_cSum]
    apply cSum_congr; intro j _
    have hs : (if j % 2 = 0 then ((1 : CReal), (0 : CReal)) else (-1, 0)) = cSign j := by
      unfold cSign; split
      · rfl
      · apply CComplex.ext
        · rfl
        · change (0 : CReal) = -(0 : CReal); grind
    rw [hs, ih]
    exact congrArg (cSign j * A 0 j * ·)
      (detC_congr fun r c _ _ => by simp [matMinor])

private theorem caMatDetC_one (A : Nat → Nat → CComplex) : caMatDetC 1 A = A 0 0 := by
  rw [caMatDetC_eq_detC]
  simp only [detC, cSum, cSign, Nat.zero_mod, ↓reduceIte]
  change (0 : CComplex) + 1 * A 0 0 * 1 = A 0 0
  grind

private theorem detC_ofRat_eq_qMatDetFn_local (n : Nat) (A : Nat → Nat → Rat) :
    detC n (fun i j => CComplex.ofRat (A i j)) = CComplex.ofRat (qMatDetFn n A) := by
  induction n generalizing A with
  | zero => rfl
  | succ m ih =>
    simp only [detC, qMatDetFn]
    have hsum : ∀ (f : Nat → Rat) (k : Nat),
        cSum (fun j => CComplex.ofRat (f j)) k = CComplex.ofRat (polyRatSum f k) := fun f k => by
      induction k with
      | zero => rfl
      | succ t iht => simp only [cSum, polyRatSum, iht, CComplex.ofRat_add_grind]
    rw [← hsum]
    apply cSum_congr; intro j _
    have hmin : detC m (matMinor (fun i j => CComplex.ofRat (A i j)) 0 j) =
        CComplex.ofRat (qMatDetFn m (qMatMinorFn A 0 j)) := by
      rw [← ih (qMatMinorFn A 0 j)]
      exact detC_congr fun r c _ _ => by simp [matMinor, qMatMinorFn]
    have hs : CComplex.ofRat (if j % 2 = 0 then 1 else -1) = cSign j := by
      unfold cSign; split
      · rfl
      · exact CComplex.ofRat_neg 1
    rw [hmin, CComplex.ofRat_mul_grind, CComplex.ofRat_mul_grind, hs]

private theorem caMatDetC_of_allRat {cs : CaCtxState} {n : Nat} {es : List CaElemRef}
    (hlen : es.length = n * n) (hAllRat : caListAllRat es = true) :
    caMatDetC n (fun i j => (caDen cs.toRef (es.getD (i * n + j) (.rat 0))).getD (0, 0)) =
      (CReal.ofRat (qMatDet (caMatAsFmpq n n es)), 0) := by
  rw [caMatDetC_eq_detC]
  have hcongr : detC n (fun i j => (caDen cs.toRef (es.getD (i * n + j) (.rat 0))).getD (0, 0)) =
      detC n (fun i j => CComplex.ofRat ((caMatAsFmpq n n es).get i j)) := by
    apply detC_congr; intro i j hi hj
    have hidx : i * n + j < es.length := by rw [hlen]; exact nat_row_col_lt hi hj
    have hall := List.all_eq_true.mp hAllRat (es[i * n + j]'hidx) (List.getElem_mem hidx)
    rw [list_getD_lt_ca hidx]
    unfold FmpqMat.get caMatAsFmpq
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx,
      Option.map_some, Option.getD_some]
    cases he : es[i * n + j]'hidx with
    | rat q => rfl
    | nf _ _ | mpolyQ _ _ _ | special _ => simp [he] at hall
  rw [hcongr, detC_ofRat_eq_qMatDetFn_local]
  rfl

private theorem detC_col0_single_local {m : Nat} (A : Nat → Nat → CComplex)
    (hcol : ∀ i, 1 ≤ i → i < m + 1 → A i 0 = 0) :
    detC (m + 1) A = A 0 0 * detC m (matMinor A 0 0) := by
  simp only [detC]
  rw [cSum_single (fun j => cSign j * A 0 j * detC m (matMinor A 0 j)) (idx := 0) (by omega)]
  · have hs0 : cSign 0 = 1 := rfl
    rw [hs0]; grind
  · intro j hj hne
    cases m with
    | zero => omega
    | succ m' =>
      have hsub : detC (m' + 1) (matMinor A 0 j) = 0 := by
        apply detC_zero_col0 (by omega)
        intro i hi; unfold matMinor
        have hjpos : 0 < j := by omega
        simp only [Nat.not_lt_zero, ↓reduceIte, hjpos]
        exact hcol (i + 1) (by omega) (by omega)
      rw [hsub]; grind

private noncomputable def caVal (cs : CaCtxState) (x : CaElemRef) : CComplex :=
  (caDen cs.toRef x).getD (0, 0)

private noncomputable def caDetSubMat (cs : CaCtxState) (mEs : List CaElemRef)
    (n col i j : Nat) : CComplex :=
  caVal cs (mEs.getD ((col + i) * n + (col + j)) (.rat 0))

private def CaAllFin (cs : CaCtxState) (xs : List CaElemRef) : Prop :=
  ∀ e ∈ xs, ∃ v : CComplex, caDen cs.toRef e = some v

private theorem caDen_eq_some_caVal {cs : CaCtxState} {e : CaElemRef}
    (h : ∃ v, caDen cs.toRef e = some v) : caDen cs.toRef e = some (caVal cs e) := by
  obtain ⟨v, hv⟩ := h; simp only [caVal, hv, Option.getD_some]

private theorem caVal_of_caDen {cs : CaCtxState} {e : CaElemRef} {v : CComplex}
    (h : caDen cs.toRef e = some v) : caVal cs e = v := by
  simp only [caVal, h, Option.getD_some]

private theorem caAllFin_mono_ctx {L : CaCtxLayout} {c c' : CaCtxState} {xs : List CaElemRef}
    (hwf : c.Wf L) (hExt : c.Extends c') (hFin : CaAllFin c xs) : CaAllFin c' xs :=
  fun e he =>
    let ⟨v, hv⟩ := hFin e he
    ⟨v, caDen_mono_ctx hwf hExt hv⟩

private theorem caAllFin_getD {cs : CaCtxState} {xs : List CaElemRef} {k : Nat}
    (hFin : CaAllFin cs xs) (hk : k < xs.length) :
    caDen cs.toRef (xs.getD k (.rat 0)) = some (caVal cs (xs.getD k (.rat 0))) := by
  rw [list_getD_lt_ca hk]
  exact caDen_eq_some_caVal (hFin _ (List.getElem_mem hk))

private theorem caVal_mono_ctx {L : CaCtxLayout} {c c' : CaCtxState} {x : CaElemRef}
    (hwf : c.Wf L) (hExt : c.Extends c') (hfin : ∃ v, caDen c.toRef x = some v) :
    caVal c' x = caVal c x := by
  obtain ⟨v, hv⟩ := hfin
  rw [caVal_of_caDen (caDen_mono_ctx hwf hExt hv), caVal_of_caDen hv]

private theorem caDetSubMat_detC_mono_ctx {L : CaCtxLayout} {c c' : CaCtxState}
    {mEs : List CaElemRef} {n col : Nat} (hwf : c.Wf L) (hExt : c.Extends c')
    (hlen : mEs.length = n * n) (hcol : col ≤ n) (hFin : CaAllFin c mEs) :
    detC (n - col) (caDetSubMat c' mEs n col) = detC (n - col) (caDetSubMat c mEs n col) := by
  apply detC_congr; intro i j hi hj
  unfold caDetSubMat
  have hidx : (col + i) * n + (col + j) < mEs.length := by
    rw [hlen]; exact nat_row_col_lt (by omega) (by omega)
  rw [list_getD_lt_ca hidx]
  exact caVal_mono_ctx hwf hExt (hFin _ (List.getElem_mem hidx))

private theorem caAllFin_set {L : CaCtxLayout} {c c' : CaCtxState} {xs : List CaElemRef}
    {idx : Nat} {e' : CaElemRef} (hwf : c.Wf L) (hExt : c.Extends c')
    (hFin : CaAllFin c xs) (hFinE : ∃ v, caDen c'.toRef e' = some v) :
    CaAllFin c' (xs.set idx e') := fun e he => by
  rcases List.mem_iff_getElem.mp he with ⟨k, hk, rfl⟩
  by_cases hkeq : k = idx
  · subst hkeq; rw [List.getElem_set_self]; exact hFinE
  · rw [List.getElem_set_ne (by omega)]
    obtain ⟨v, hv⟩ := hFin _ (List.getElem_mem (by simp at hk; omega))
    exact ⟨v, caDen_mono_ctx hwf hExt hv⟩

private theorem caAllFin_of_perm_grid {cs : CaCtxState} {n : Nat} {mEs mEs' : List CaElemRef}
    (hlen : mEs.length = n * n) (hlen' : mEs'.length = n * n)
    (hmem : ∀ r c, r < n → c < n → mEs'.getD (r * n + c) (.rat 0) ∈ mEs)
    (hFin : CaAllFin cs mEs) : CaAllFin cs mEs' := fun e he => by
  rcases List.mem_iff_getElem.mp he with ⟨k, hk, rfl⟩
  have hnpos : 0 < n := by
    cases n with
    | zero => simp [hlen'] at hk
    | succ _ => exact Nat.zero_lt_succ _
  have hr : k / n < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have hc : k % n < n := Nat.mod_lt k hnpos
  have hkEq : (k / n) * n + k % n = k := by
    have := Nat.div_add_mod k n; rw [Nat.mul_comm] at this; exact this
  have hget := hmem (k / n) (k % n) hr hc
  rw [hkEq, list_getD_lt_ca hk] at hget
  exact hFin _ hget

private theorem caDet_swap_preserves {cs : CaCtxState} {n col piv : Nat}
    {mEs mEs' : List CaElemRef} (hcol : col < n) (hpiv : col < piv) (hpivLt : piv < n)
    (hswap : ∀ r c, r < n → c < n →
      mEs'.getD (r * n + c) (.rat 0) =
        if col ≤ c ∧ r = col then mEs.getD (piv * n + c) (.rat 0)
        else if col ≤ c ∧ r = piv then mEs.getD (col * n + c) (.rat 0)
        else mEs.getD (r * n + c) (.rat 0)) :
    detC (n - col) (caDetSubMat cs mEs' n col) =
      -detC (n - col) (caDetSubMat cs mEs n col) := by
  have hEq : detC (n - col) (caDetSubMat cs mEs' n col) =
      detC (n - col) (swapRows (caDetSubMat cs mEs n col) 0 (piv - col)) := by
    apply detC_congr; intro i j hi hj
    unfold caDetSubMat swapRows
    rw [hswap (col + i) (col + j) (by omega) (by omega)]
    by_cases hi0 : i = 0
    · subst hi0
      have hc1 : col ≤ col + j ∧ col + 0 = col := by omega
      simp only [hc1, and_self, ↓reduceIte]
      rw [show col + (piv - col) = piv by omega]
    · by_cases hiP : i = piv - col
      · subst hiP
        have hrEq : col + (piv - col) = piv := by omega
        have hne : piv ≠ col := by omega
        have hle : col ≤ col + j := by omega
        simp only [hi0, hrEq, hne, hle, and_false, and_self, ↓reduceIte, Nat.add_zero]
      · have hne1 : col + i ≠ col := by omega
        have hne2 : col + i ≠ piv := by omega
        simp only [hi0, hiP, hne1, hne2, and_false, ↓reduceIte]
  rw [hEq]
  exact detC_swap_rows (by omega) (by omega) (by omega) (caDetSubMat cs mEs n col)

private theorem caDet_elim_row_preserves {cs cs' : CaCtxState} {n col row : Nat}
    {mEs mEs' : List CaElemRef} {zPiv zEl : CComplex}
    (hcol : col < n) (hrowGt : col < row) (hrowLt : row < n)
    (hpivNe : zPiv ≠ (0, 0))
    (hpivEq : caVal cs (mEs.getD (col * n + col) (.rat 0)) = zPiv)
    (helEq : caVal cs (mEs.getD (row * n + col) (.rat 0)) = zEl)
    (hstep : ∀ r c, r < n → c < n →
      caVal cs' (mEs'.getD (r * n + c) (.rat 0)) =
        if r = row ∧ c = col then (0, 0)
        else if r = row ∧ col + 1 ≤ c then
          caVal cs (mEs.getD (r * n + c) (.rat 0)) -
            caComplexDiv zEl zPiv * caVal cs (mEs.getD (col * n + c) (.rat 0))
        else caVal cs (mEs.getD (r * n + c) (.rat 0))) :
    detC (n - col) (caDetSubMat cs' mEs' n col) =
      detC (n - col) (caDetSubMat cs mEs n col) := by
  have hmul : caComplexDiv zEl zPiv * zPiv = zEl := cComplex_cDiv_mul_cancel hpivNe
  have hEq : detC (n - col) (caDetSubMat cs' mEs' n col) =
      detC (n - col) (replaceRow (caDetSubMat cs mEs n col) (row - col)
        (fun j => caDetSubMat cs mEs n col (row - col) j +
          (-(caComplexDiv zEl zPiv)) * caDetSubMat cs mEs n col 0 j)) := by
    apply detC_congr; intro i j hi hj
    unfold caDetSubMat replaceRow
    rw [hstep (col + i) (col + j) (by omega) (by omega)]
    by_cases hir : i = row - col
    · subst hir
      have hrEq : col + (row - col) = row := by omega
      simp only [↓reduceIte, hrEq]
      by_cases hj0 : j = 0
      · subst hj0
        simp only [Nat.add_zero, and_self, ↓reduceIte]
        rw [hpivEq, helEq]
        change (0 : CComplex) = zEl + -(caComplexDiv zEl zPiv) * zPiv
        grind
      · have hne : col + j ≠ col := by omega
        have hge : col + 1 ≤ col + j := by omega
        simp only [hne, hge, and_false, and_true, ↓reduceIte, Nat.add_zero]
        grind
    · have hne : col + i ≠ row := by omega
      simp only [hir, hne, false_and, ↓reduceIte]
  rw [hEq]
  exact detC_add_row_mul (by omega) (by omega) (by omega)
    (-(caComplexDiv zEl zPiv)) (caDetSubMat cs mEs n col)

private theorem caDet_col_step_expand {cs : CaCtxState} {n col : Nat} {mEs : List CaElemRef}
    (hcol : col < n)
    (hzeros : ∀ r, col + 1 ≤ r → r < n →
      caVal cs (mEs.getD (r * n + col) (.rat 0)) = (0, 0)) :
    detC (n - col) (caDetSubMat cs mEs n col) =
      caVal cs (mEs.getD (col * n + col) (.rat 0)) *
        detC (n - (col + 1)) (caDetSubMat cs mEs n (col + 1)) := by
  have hsub : n - col = (n - (col + 1)) + 1 := by omega
  rw [hsub, detC_col0_single_local]
  · rw [show caDetSubMat cs mEs n col 0 0 = caVal cs (mEs.getD (col * n + col) (.rat 0)) from by
      unfold caDetSubMat; simp]
    congr 1
    apply detC_congr; intro i j hi hj
    unfold matMinor caDetSubMat; simp only [Nat.not_lt_zero, ↓reduceIte]
    rw [show col + 1 + i = col + (i + 1) by omega, show col + 1 + j = col + (j + 1) by omega]
  · intro i hi1 hiLt
    unfold caDetSubMat; rw [Nat.add_zero]
    exact hzeros (col + i) (by omega) (by omega)

private theorem caMatDet_negSign_flip {ns : BitVec 64} (hns : ns = 0#64 ∨ ns = 1#64)
    (z : CComplex) :
    ((ns ^^^ 1#64) = 0#64 ∨ (ns ^^^ 1#64) = 1#64) ∧
    (if (ns ^^^ 1#64) = 1#64 then -z else z) = -(if ns = 1#64 then -z else z) := by
  rcases hns with rfl | rfl
  · refine ⟨Or.inr (by decide), ?_⟩
    simp only [show (0#64 ^^^ 1#64) = 1#64 by decide, show (0#64 : BitVec 64) ≠ 1#64 by decide,
      ↓reduceIte]
  · refine ⟨Or.inl (by decide), ?_⟩
    simp only [show (1#64 ^^^ 1#64) = 0#64 by decide, show (0#64 : BitVec 64) ≠ 1#64 by decide,
      ↓reduceIte]
    grind

private theorem caMatDet_col_advance_det {L : CaCtxLayout} {csc csP csM csR : CaCtxState}
    {n col piv : Nat} {mEs mEsSw mEsR : List CaElemRef} {accE accM : CaElemRef}
    {negSign ns' : BitVec 64} {origA : Nat → Nat → CComplex} {zAcc zPiv : CComplex}
    (hcscWf : csc.Wf L) (hcsPWf : csP.Wf L) (hcsMWf : csM.Wf L)
    (hcsCP : csc.Extends csP) (hcsPM : csP.Extends csM) (hcsMR : csM.Extends csR)
    (hcolLtN : col < n) (hpivCol : col ≤ piv) (hpivLtN : piv < n)
    (hmLen : mEs.length = n * n) (hmSwLen : mEsSw.length = n * n)
    (hns : negSign = 0#64 ∨ negSign = 1#64)
    (hnsEq : ns' = if piv = col then negSign else negSign ^^^ 1#64)
    (hSwapGrid : ∀ r c, r < n → c < n →
      mEsSw.getD (r * n + c) (.rat 0) =
        if piv = col then mEs.getD (r * n + c) (.rat 0)
        else if col ≤ c ∧ r = col then mEs.getD (piv * n + c) (.rat 0)
        else if col ≤ c ∧ r = piv then mEs.getD (col * n + c) (.rat 0)
        else mEs.getD (r * n + c) (.rat 0))
    (hFinM : CaAllFin csc mEs) (hzAccC : caDen csc.toRef accE = some zAcc)
    (hDetEq : detC n origA = (if negSign = 1#64 then -zAcc else zAcc) *
      detC (n - col) (caDetSubMat csc mEs n col))
    (hPivSw : caDen csP.toRef (mEsSw.getD (col * n + col) (.rat 0)) = some zPiv)
    (hMulDen : ∀ zx zy : CComplex, caDen csP.toRef accE = some zx →
      caDen csP.toRef
        (mEsSw[col * n + col]'(by rw [hmSwLen]; exact nat_row_col_lt hcolLtN hcolLtN)) =
        some zy → caDen csM.toRef accM = some (CComplex.cMul zx zy))
    (hPivEqR : mEsR.getD (col * n + col) (.rat 0) = mEsSw.getD (col * n + col) (.rat 0))
    (hZerosR : ∀ r, col + 1 ≤ r → r < n →
      caDen csR.toRef (mEsR.getD (r * n + col) (.rat 0)) = some (0, 0))
    (hDetR : CaAllFin csM mEsSw → CaAllFin csR mEsR ∧
      detC (n - col) (caDetSubMat csR mEsR n col) =
        detC (n - col) (caDetSubMat csM mEsSw n col)) :
    CaAllFin csR mEsR ∧ ∃ zAcc' : CComplex, caDen csR.toRef accM = some zAcc' ∧
      detC n origA = (if ns' = 1#64 then -zAcc' else zAcc') *
        detC (n - (col + 1)) (caDetSubMat csR mEsR n (col + 1)) := by
  have hSwMem : ∀ r c, r < n → c < n → mEsSw.getD (r * n + c) (.rat 0) ∈ mEs :=
    fun r c hr hc => by
      rw [hSwapGrid r c hr hc]
      split
      · rw [list_getD_lt_ca (by rw [hmLen]; exact nat_row_col_lt hr hc)]; exact List.getElem_mem _
      · split
        · rw [list_getD_lt_ca (by rw [hmLen]; exact nat_row_col_lt hpivLtN hc)]
          exact List.getElem_mem _
        · split
          · rw [list_getD_lt_ca (by rw [hmLen]; exact nat_row_col_lt hcolLtN hc)]
            exact List.getElem_mem _
          · rw [list_getD_lt_ca (by rw [hmLen]; exact nat_row_col_lt hr hc)]
            exact List.getElem_mem _
  have hFinP : CaAllFin csP mEs := caAllFin_mono_ctx hcscWf hcsCP hFinM
  have hFinSwP : CaAllFin csP mEsSw := caAllFin_of_perm_grid hmLen hmSwLen hSwMem hFinP
  have hFinSwM : CaAllFin csM mEsSw := caAllFin_mono_ctx hcsPWf hcsPM hFinSwP
  obtain ⟨hFinR, hDetRM⟩ := hDetR hFinSwM
  have hzAccP : caDen csP.toRef accE = some zAcc := caDen_mono_ctx hcscWf hcsCP hzAccC
  have hccLt : col * n + col < mEsSw.length := by rw [hmSwLen]; exact nat_row_col_lt hcolLtN hcolLtN
  have hPivElemP : caDen csP.toRef (mEsSw[col * n + col]'hccLt) = some zPiv := by
    rwa [← list_getD_lt_ca hccLt]
  have hAccR : caDen csR.toRef accM = some (zAcc * zPiv) :=
    caDen_mono_ctx hcsMWf hcsMR (hMulDen _ _ hzAccP hPivElemP)
  have hDetSw :
      (if ns' = 1#64 then -zAcc else zAcc) * detC (n - col) (caDetSubMat csP mEsSw n col) =
      (if negSign = 1#64 then -zAcc else zAcc) * detC (n - col) (caDetSubMat csP mEs n col) := by
    rw [hnsEq]
    by_cases hpc : piv = col
    · simp only [hpc, ↓reduceIte]; congr 1
      exact detC_congr fun i j hi hj => by
        unfold caDetSubMat; rw [hSwapGrid (col + i) (col + j) (by omega) (by omega)]; simp [hpc]
    · simp only [hpc, ↓reduceIte]
      have hfl := (caMatDet_negSign_flip hns zAcc).2
      have hsw := caDet_swap_preserves (cs := csP) (mEs := mEs) (mEs' := mEsSw)
        hcolLtN (by omega) hpivLtN (fun r c hr hc => by simpa [hpc] using hSwapGrid r c hr hc)
      rw [hfl, hsw]; grind
  have hDetCol : detC n origA =
      (if ns' = 1#64 then -zAcc else zAcc) * detC (n - col) (caDetSubMat csR mEsR n col) := by
    rw [hDetEq, ← caDetSubMat_detC_mono_ctx hcscWf hcsCP hmLen (by omega) hFinM, ← hDetSw,
      ← caDetSubMat_detC_mono_ctx hcsPWf hcsPM hmSwLen (by omega) hFinSwP, ← hDetRM]
  have hExp : detC (n - col) (caDetSubMat csR mEsR n col) =
      zPiv * detC (n - (col + 1)) (caDetSubMat csR mEsR n (col + 1)) := by
    have h := caDet_col_step_expand (cs := csR) (mEs := mEsR) hcolLtN
      (fun r hr1 hr2 => caVal_of_caDen (hZerosR r hr1 hr2))
    have hpR : caVal csR (mEsR.getD (col * n + col) (.rat 0)) = zPiv :=
      caVal_of_caDen (by
        rw [hPivEqR]; exact caDen_mono_ctx hcsPWf (CaCtxState.Extends.trans hcsPM hcsMR) hPivSw)
    rwa [hpR] at h
  refine ⟨hFinR, zAcc * zPiv, hAccR, ?_⟩
  rw [hDetCol, hExp]
  by_cases h1 : ns' = 1#64 <;> (simp only [h1, ↓reduceIte]; grind)

/-! ## 2. Separation-Logic & Heap Framing Helpers -/

private theorem caMatDet_ctxWf {L : CaCtxLayout} {ctx : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ F) m) : cs.Wf L :=
  (caCtxFullAt_unpack hm).1

private theorem caMatDet_set_elem_pack {st0 st1 : PoolState} {p : BitVec 64}
    {mEs : List CaElemRef} {idx : Nat} {e' : CaElemRef} {F : Mem 64 → Prop} {m1 : Mem 64}
    (hExt : st0.Extends st1) (hidx : idx < mEs.length)
    (hm1 : (CaFullArrayAt st0 p (mEs.take idx) ⋆
      CaFullAt st1 (p + BitVec.ofNat 64 (144 * idx)) e' ⋆
      CaFullArrayAt st0 (p + BitVec.ofNat 64 (144 * (idx + 1))) (mEs.drop (idx + 1)) ⋆ F) m1) :
    (CaFullArrayAt st1 p (mEs.set idx e') ⋆ F) m1 := by
  have h1 := sep_mono (P' := CaFullArrayAt st1 p (mEs.take idx))
    (fun _ h => CaFullArrayAt.mono hExt h)
    (by framecalc using hm1 : (CaFullArrayAt st0 p (mEs.take idx) ⋆ _) m1)
  have h2 := sep_mono (P' := CaFullArrayAt st1 (p + BitVec.ofNat 64 (144 * (idx + 1)))
      (mEs.drop (idx + 1)))
    (fun _ h => CaFullArrayAt.mono hExt h)
    (by framecalc using h1 :
      (CaFullArrayAt st0 (p + BitVec.ofNat 64 (144 * (idx + 1))) (mEs.drop (idx + 1)) ⋆ _) m1)
  obtain ⟨mA, mO, hu, hd, hA, hO⟩ := sep_iff.mp
    (by framecalc using h2 :
      ((CaFullArrayAt st1 p (mEs.take idx) ⋆ CaFullAt st1 (p + BitVec.ofNat 64 (144 * idx)) e' ⋆
        CaFullArrayAt st1 (p + BitVec.ofNat 64 (144 * (idx + 1))) (mEs.drop (idx + 1))) ⋆ F) m1)
  exact sep_iff.mpr ⟨mA, mO, hu, hd, caFullArrayAt_set hidx e' hA, hO⟩

private theorem caMatDet_set_elem_wf {cs0 cs1 : CaCtxState} (hExt : cs0.Extends cs1)
    {mEs : List CaElemRef} {idx : Nat} {e' : CaElemRef}
    (hwf : ∀ e ∈ mEs, CaElemWf cs0 e) (hwfE : CaElemWf cs1 e') :
    ∀ e ∈ mEs.set idx e', CaElemWf cs1 e := fun e he => by
  rcases List.mem_iff_getElem.mp he with ⟨k, hk, rfl⟩
  by_cases hkeq : k = idx
  · subst hkeq; rw [List.getElem_set_self]; exact hwfE
  · rw [List.getElem_set_ne (by omega)]
    exact caElemWf_mono_ctx hExt (hwf _ (List.getElem_mem (by simp at hk; omega)))

private theorem caMatDet_binPre_self_full {L : CaCtxLayout} {ctx p q : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {e1 e2 : CaElemRef}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st p e1 ⋆ CaFullAt st q e2 ⋆ F) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ CaBinPre L st cs p p q e1 e2 (CaFullAt st q e2 ⋆ F)) m := by
  obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullAt st p e1 ⋆ _)) m)
  exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
    caFullAt_caReads_to_binPre_self (L := L) (st := st) (cs := cs) (by framecalc using hB)
      (fun _ hR => caFullAt_to_caReads (R := F) (by framecalc using hR))⟩

private theorem caMatDet_binPre_self_arr {L : CaCtxLayout} {ctx p mBuf : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {e1 : CaElemRef}
    {mEs : List CaElemRef} {idx : Nat} {F : Mem 64 → Prop} {m : Mem 64} (hidx : idx < mEs.length)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st p e1 ⋆ CaFullArrayAt st mBuf mEs ⋆ F) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ CaBinPre L st cs p p (mBuf + BitVec.ofNat 64 (144 * idx))
      e1 (mEs[idx]'hidx) (CaFullArrayAt st mBuf mEs ⋆ F)) m := by
  obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullAt st p e1 ⋆ _)) m)
  exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
    caFullAt_caReads_to_binPre_self (L := L) (st := st) (cs := cs) (by framecalc using hB)
      (fun _ hR => caFullArrayAt_getElem_reads hidx (R := F) (by framecalc using hR))⟩

private theorem caMatDet_unaryPre_self {L : CaCtxLayout} {ctx p : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {e : CaElemRef}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st p e ⋆ F) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs p p e F) m := by
  obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullAt st p e ⋆ F)) m)
  obtain ⟨m1, m2, hu1, hd1, h1, h2⟩ := sep_iff.mp hB
  exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx, by
    unfold CaUnaryPre; simp only [↓reduceIte]
    exact sep_iff.mpr ⟨m1, m2, hu1, hd1, h1, ⟨fun h => absurd rfl h, by framecalc using h2⟩⟩⟩

private theorem caMatDet_unaryPre_dst {L : CaCtxLayout} {ctx dst src : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {e : CaElemRef}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot dst ⋆ CaFullAt st src e ⋆ F) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs dst src e (CaFullAt st src e ⋆ F)) m := by
  obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullSlot dst ⋆ _)) m)
  exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
    caFullSlot_caReads_to_unaryPre (L := L) (st := st) (cs := cs) (by framecalc using hB)
      (fun _ hR => caFullAt_to_caReads (R := F) (by framecalc using hR))⟩

private theorem caMatDet_unaryPre_mat {L : CaCtxLayout} {ctx dst matPtr ePtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {n i : Nat} {es : List CaElemRef}
    {F : Mem 64 → Prop} {m : Mem 64} (hi : i < es.length)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot dst ⋆ CaMatRaw st matPtr ePtr n n es ⋆ F) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs dst (ePtr + BitVec.ofNat 64 (144 * i))
      (es[i]'hi) (CaMatRaw st matPtr ePtr n n es ⋆ F)) m := by
  obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullSlot dst ⋆ _)) m)
  exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
    caFullSlot_caReads_to_unaryPre (L := L) (st := st) (cs := cs) (by framecalc using hB)
      (fun _ hR => caMatRaw_getElem_reads st matPtr ePtr n n es hi (R := F)
        (by framecalc using hR))⟩

private theorem caMatDet_alloc4_slots {acc fac prod sw : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region acc 144 ⋆ region fac 144 ⋆ region prod 144 ⋆ region sw 144 ⋆ F) m) :
    (CaFullSlot acc ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆ F) m := by
  have h1 := sep_mono (P' := CaFullSlot acc) (fun _ h => caHdrSlot_to_caFullSlot h)
    (by framecalc using hm : (region acc 144 ⋆ _) m)
  have h2 := sep_mono (P' := CaFullSlot fac) (fun _ h => caHdrSlot_to_caFullSlot h)
    (by framecalc using h1 : (region fac 144 ⋆ _) m)
  have h3 := sep_mono (P' := CaFullSlot prod) (fun _ h => caHdrSlot_to_caFullSlot h)
    (by framecalc using h2 : (region prod 144 ⋆ _) m)
  have h4 := sep_mono (P' := CaFullSlot sw) (fun _ h => caHdrSlot_to_caFullSlot h)
    (by framecalc using h3 : (region sw 144 ⋆ _) m)
  framecalc using h4

private theorem caMatDet_mono_arr_mat {st0 st1 : PoolState} {mBuf matPtr ePtr : BitVec 64}
    {n : Nat} {mEs es : List CaElemRef} {F : Mem 64 → Prop} {m : Mem 64} (hExt : st0.Extends st1)
    (hm : (CaFullArrayAt st0 mBuf mEs ⋆ CaMatRaw st0 matPtr ePtr n n es ⋆ F) m) :
    (CaFullArrayAt st1 mBuf mEs ⋆ CaMatRaw st1 matPtr ePtr n n es ⋆ F) m := by
  have h1 := sep_mono (P' := CaFullArrayAt st1 mBuf mEs) (fun _ h => CaFullArrayAt.mono hExt h)
    (by framecalc using hm : (CaFullArrayAt st0 mBuf mEs ⋆ _) m)
  have h2 := sep_mono (P' := CaMatRaw st1 matPtr ePtr n n es) (fun _ h => CaMatRaw.mono hExt h)
    (by framecalc using h1 : (CaMatRaw st0 matPtr ePtr n n es ⋆ _) m)
  framecalc using h2

private theorem caMatDet_mono_arr_acc_mat {st0 st1 : PoolState} {mBuf acc matPtr ePtr : BitVec 64}
    {n : Nat} {mEs es : List CaElemRef} {accE : CaElemRef} {F : Mem 64 → Prop} {m : Mem 64}
    (hExt : st0.Extends st1)
    (hm : (CaFullArrayAt st0 mBuf mEs ⋆ CaFullAt st0 acc accE ⋆
      CaMatRaw st0 matPtr ePtr n n es ⋆ F) m) :
    (CaFullArrayAt st1 mBuf mEs ⋆ CaFullAt st1 acc accE ⋆
      CaMatRaw st1 matPtr ePtr n n es ⋆ F) m := by
  have h1 := caMatDet_mono_arr_mat (m := m) hExt (F := CaFullAt st0 acc accE ⋆ F)
    (by framecalc using hm)
  have h2 := sep_mono (P' := CaFullAt st1 acc accE) (fun _ h => CaFullAt.mono hExt h)
    (by framecalc using h1 : (CaFullAt st0 acc accE ⋆ _) m)
  framecalc using h2

private theorem caMatDet_pack_div {L : CaCtxLayout}
    {ctx fac mBuf acc prod sw detPtr matPtr ePtr : BitVec 64}
    {stZ stD : PoolState} {arD : ArenaState} {csD : CaCtxState}
    {n : Nat} {mEsR es : List CaElemRef} {facE accM : CaElemRef}
    {R : Mem 64 → Prop} {mD : Mem 64} (hExt : stZ.Extends stD)
    (hmD : (CaCtxFullAt L ctx stD arD csD ⋆ CaFullAt stD fac facE ⋆
      (CaFullArrayAt stZ mBuf mEsR ⋆ CaFullAt stZ acc accM ⋆ CaFullSlot prod ⋆
       CaFullSlot sw ⋆ CaFullSlot detPtr ⋆ CaMatRaw stZ matPtr ePtr n n es ⋆ R)) mD) :
    (CaCtxFullAt L ctx stD arD csD ⋆ CaFullAt stD fac facE ⋆
      CaFullArrayAt stD mBuf mEsR ⋆ CaFullAt stD acc accM ⋆ CaFullSlot prod ⋆
      CaFullSlot sw ⋆ CaFullSlot detPtr ⋆ CaMatRaw stD matPtr ePtr n n es ⋆ R) mD := by
  have h1 := caMatDet_mono_arr_acc_mat (m := mD) hExt
    (F := CaCtxFullAt L ctx stD arD csD ⋆ CaFullAt stD fac facE ⋆
      CaFullSlot prod ⋆ CaFullSlot sw ⋆ CaFullSlot detPtr ⋆ R) (by framecalc using hmD)
  framecalc using h1

/-! ## 3. Modular WP Helpers (`fast_rat`, `elim_k`, `elim_rows`, `swap`, `pivot`, `finish`) -/

private theorem caMatDet_fast_rat_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hToQ : Γ.Has "ca_mat_to_fmpq_mat" caMatToFmpqMatFullSpec)
    (hQDet : Γ.Has "fmpq_mat_det" fmpqMatDetCtxSpec)
    (hSetQ : Γ.Has "ca_set_fmpq" caSetFmpqFullSpec)
    {L : CaCtxLayout} {ctx detPtr matPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {n : Nat} {es : List CaElemRef}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hst : st.Wf) (har : ar.Wf) (hnGe2 : 2 ≤ n) (hlen : es.length = n * n)
    (hAllRat : caListAllRat es = true)
    (hMatM : (CaMatFullAt st matPtr n n es ⋆
      (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot detPtr ⋆ R)) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
      (xr : CaElemRef) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
      (rc = 1#64 → CaElemWf cs' xr →
        ((∀ e ∈ es, ∃ v, caDen cs.toRef e = some v) →
          caDen cs'.toRef xr = some (caMatDetC n (fun i j =>
            (caDen cs.toRef (es.getD (i * n + j) (.rat 0))).getD (0, 0)))) →
        (caListAllRat es = true →
          caDen cs'.toRef xr = some (CReal.ofRat (qMatDet (caMatAsFmpq n n es)), 0)) →
        (n = 0 → caDen cs'.toRef xr = some (1, 0)) →
        (n = 1 → ∀ z, caDen cs.toRef (es.getD 0 (.rat 0)) = some z → caDen cs'.toRef xr = some z) →
        (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullAt st' detPtr xr ⋆
          CaMatFullAt st' matPtr n n es ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullSlot detPtr ⋆
        CaMatFullAt st' matPtr n n es ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X
      (.call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
         (Arg.var L.arenaPtr, Arg.imm 24, ()) fun pQm =>
       .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
         (Arg.var L.arenaPtr, Arg.imm 16, ()) fun pDq =>
       .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var pQm.1, Arg.imm 0, ()) } fun bQm =>
       .jnz (Arg.var bQm.1) (.ret (Arg.imm 0, ()))
         (.let_
            { code := .cmp .eq i64 .bool rfl, args := (Arg.var pDq.1, Arg.imm 0, ()) } fun bDq =>
          .jnz (Arg.var bDq.1) (.ret (Arg.imm 0, ()))
            (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_mat_to_fmpq_mat"
               (Arg.var ctx, Arg.var pQm.1, Arg.var matPtr, ()) fun pToQ =>
             .let_
               { code := .cmp .eq i64 .bool rfl, args := (Arg.var pToQ.1, Arg.imm 0, ()) }
               fun bToQ =>
             .jnz (Arg.var bToQ.1) (.ret (Arg.imm 0, ()))
               (.load i64 (Arg.var ctx) fun ldPoly =>
                .call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_mat_det"
                  (Arg.var ldPoly, Arg.var pDq.1, Arg.var pQm.1, ()) fun pDet =>
                .let_
                  { code := .cmp .eq i64 .bool rfl, args := (Arg.var pDet.1, Arg.imm 0, ()) }
                  fun bDet =>
                .jnz (Arg.var bDet.1) (.ret (Arg.imm 0, ()))
                  (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_set_fmpq"
                     (Arg.var ctx, Arg.var detPtr, Arg.var pDq.1, ()) fun pRes =>
                   .ret (Arg.var pRes.1, ())))))) m := by
  refine wp_ca_arena_alloc_opt (al := 24) hAlloc har rfl 24#64 rfl (by decide)
    (by framecalc using hMatM) (fun qm ar1 m1 har1 hExt1 hm1 => ?_)
  refine wp_ca_arena_alloc_opt (al := 16) hAlloc har1 rfl 16#64 rfl (by decide)
    (by framecalc using hm1) (fun dq ar2 m2 har2 hExt2 hm2 => ?_)
  have hExt02 := ArenaState.Extends.trans hExt1 hExt2
  have hFailQ : Q (0#64, ()) m2 := by
    obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := m2)
      (P := (if qm = 0#64 then emp else region qm 24) ⋆
            (if dq = 0#64 then emp else region dq 16)) har2 (by framecalc using hm2)
    exact (hQ 0#64 st arF cs (.rat 0) m2 (Or.inl rfl)
      (CaStep.of_arena hst harF (ArenaState.Extends.trans hExt02 hExtF))).2 rfl
        (by framecalc using hmF)
  fbranch hqm0 hqmNz; · exact hFailQ
  fbranch hdq0 hdqNz; · exact hFailQ
  simp only [show qm ≠ 0#64 from hqmNz, show dq ≠ 0#64 from hdqNz, ↓reduceIte] at hm2
  refine wp_call_spec hToQ ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar2, cs, n, n, es, region dq 16 ⋆ CaFullSlot detPtr ⋆ R,
    hst, har2, hAllRat, by framecalc using hm2, fun rcQ ar3 m3 hrcQ har3 hExt3 => ?_⟩
  dsimp only; refine ⟨fun h1Q hm3 => ?_, fun h0Q hm3 => ?_⟩
  · subst h1Q; fbranch hbad _hok; · exact absurd hbad (by decide)
    wp_unfold
    refine ⟨L.polyPtr, caCtxFullAt_load_poly (m := m3) (by framecalc using hm3), ?_⟩
    have hDqSl := sep_mono (P' := BigRat.Slot dq) (fun _ h => region16_to_bigRatSlot h)
      (by framecalc using hm3 : (region dq 16 ⋆ _) m3)
    obtain ⟨Fp, hSpP, hMonoP, hReP⟩ := caCtxFullAt_split_poly
      (by framecalc using hDqSl : (CaCtxFullAt L ctx st ar3 cs ⋆ _) m3)
    refine wp_call_spec hQDet ?_; dsimp only [vals, Arg.val]
    refine ⟨L.poolPtr, L.arenaPtr, st, ar3, caMatAsFmpq n n es, _, hst, har3,
      by simp [FmpqMat.Wf, caMatAsFmpq, hlen], rfl, by framecalc using hSpP,
      fun rcD stD arD dVal m4 hrcD hPSD => ?_⟩
    dsimp only
    have hPack4 : ∀ (PD : Mem 64 → Prop),
        (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr stD arD ⋆ PD ⋆
         FmpqMatAt stD qm (caMatAsFmpq n n es) ⋆ Fp st ⋆
         (CaMatFullAt st matPtr n n es ⋆ CaFullSlot detPtr ⋆ R)) m4 →
        (CaCtxFullAt L ctx stD arD cs ⋆ PD ⋆ FmpqMatAt stD qm (caMatAsFmpq n n es) ⋆
         CaMatFullAt stD matPtr n n es ⋆ CaFullSlot detPtr ⋆ R) m4 := fun PD h => by
      have h1 := sep_mono (P' := Fp stD) (fun _ hx => hMonoP st stD _ hPSD.2.1 hx)
        (by framecalc using h : (Fp st ⋆ _) m4)
      have h2 := hReP stD arD _ m4 (by framecalc using h1)
      have h3 := sep_mono (P' := CaMatFullAt stD matPtr n n es)
        (fun _ hx => CaMatFullAt.mono hPSD.2.1 hx)
        (by framecalc using h2 : (CaMatFullAt st matPtr n n es ⋆ _) m4)
      framecalc using h3
    refine ⟨fun h1D hdEq hm4 => ?_, fun h0D hm4 => ?_⟩
    · subst h1D; fbranch hbadD _hokD; · exact absurd hbadD (by decide)
      have hm4' := hPack4 _ (by framecalc using hm4)
      refine wp_call_spec hSetQ ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stD, arD, cs, dVal,
        BigRat.AtRat stD dq dVal ⋆ FmpqMatAt stD qm (caMatAsFmpq n n es) ⋆
        CaMatFullAt stD matPtr n n es ⋆ R, hPSD.1, hPSD.2.2.1, ?_,
        fun ar5 m5 har5 hExt5 hm5 => ?_⟩
      · obtain ⟨mCtx, mR, hu, hd, hCtx, hR⟩ := sep_iff.mp
          (by framecalc using hm4' : ((CaCtxFullAt L ctx stD arD cs ⋆ CaFullSlot detPtr) ⋆
            (BigRat.AtRat stD dq dVal ⋆ FmpqMatAt stD qm (caMatAsFmpq n n es) ⋆
             CaMatFullAt stD matPtr n n es ⋆ R)) m4)
        have hRd : BigRatReads stD mR dq dVal := by
          obtain ⟨mB, _, rfl, hdB, hB, _⟩ :=
            sep_iff.mp (by framecalc using hR : (BigRat.AtRat stD dq dVal ⋆ _) mR)
          exact ⟨mB, memSub_union_left hdB, hB⟩
        exact sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, ⟨hRd, hR⟩⟩
      · dsimp only; wp_unfold
        obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := m5)
          (P := BigRat.AtRat stD dq dVal ⋆ FmpqMatAt stD qm (caMatAsFmpq n n es))
          har5 (by framecalc using hm5)
        have hStep05 : CaStep st stD ar arF cs cs :=
          CaStep.of_poly ⟨hPSD.1, hPSD.2.1, harF,
            ArenaState.Extends.trans hExt02 (ArenaState.Extends.trans hExt3
              (ArenaState.Extends.trans hPSD.2.2.2 (ArenaState.Extends.trans hExt5 hExtF)))⟩
        exact (hQ 1#64 stD arF cs (.rat dVal) m5 (Or.inr rfl) hStep05).1 rfl trivial
          (fun _ => by rw [caMatDetC_of_allRat hlen hAllRat, hdEq]; rfl)
          (fun _ => by rw [hdEq]; rfl) (fun h => by omega) (fun h => by omega)
          (by framecalc using hmF)
    · subst h0D; fbranch _hokD hbadD
      · wp_unfold
        have hm4' := hPack4 _ (by framecalc using hm4)
        obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := m4)
          (P := BigRat.Slot dq ⋆ FmpqMatAt stD qm (caMatAsFmpq n n es))
          hPSD.2.2.1 (by framecalc using hm4')
        exact (hQ 0#64 stD arF cs (.rat 0) m4 (Or.inl rfl)
          (CaStep.of_poly ⟨hPSD.1, hPSD.2.1, harF,
            ArenaState.Extends.trans hExt02 (ArenaState.Extends.trans hExt3
              (ArenaState.Extends.trans hPSD.2.2.2 hExtF))⟩)).2 rfl (by framecalc using hmF)
      · exact absurd rfl hbadD
  · subst h0Q; fbranch _hok hbad
    · wp_unfold
      obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := m3)
        (P := region qm 24 ⋆ region dq 16) har3 (by framecalc using hm3)
      exact (hQ 0#64 st arF cs (.rat 0) m3 (Or.inl rfl)
        (CaStep.of_arena hst harF
          (ArenaState.Extends.trans hExt02 (ArenaState.Extends.trans hExt3 hExtF)))).2 rfl
        (by framecalc using hmF)
    · exact absurd rfl hbad

/-- Inner `k = col + 1 .. n` elimination loop subtracting `fac * m[col, k]` from `m[row, k]`. -/
private theorem caMatDet_elim_k_wp (Γ : Env)
    (hSub : Γ.Has "ca_sub" caSubFullSpec) (hMul : Γ.Has "ca_mul" caMulFullSpec)
    {L : CaCtxLayout} {ctx detPtr matPtr ePtr mBuf acc fac prod sw : BitVec 64}
    {st stD : PoolState} {ar ar0 : ArenaState} {cs csM csZ csD : CaCtxState}
    {n col row : Nat} {es mEsR : List CaElemRef} {accM facE : CaElemRef} {zFac : CComplex}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {JskipR : Cont []} {m0 : Mem 64}
    (hn : n < 2 ^ 16) (hcolLtR : col < row) (hrowLtN : row < n) (hmRLen : mEsR.length = n * n)
    (hStep00 : CaStep st stD ar ar0 cs csD) (hcsMD : csM.Extends csD) (hcsZD : csZ.Extends csD)
    (hcsZWf : csZ.Wf L) (hwfM0 : ∀ e ∈ mEsR.set (row * n + col) (.rat 0), CaElemWf csD e)
    (hwfFac : CaElemWf csD facE)
    (hFinFac : CaAllFin csZ mEsR → caDen csD.toRef facE = some zFac)
    (hm0' : (CaCtxFullAt L ctx stD ar0 csD ⋆
      CaFullArrayAt stD mBuf (mEsR.set (row * n + col) (.rat 0)) ⋆
      CaFullAt stD fac facE ⋆ CaFullAt stD acc accM ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆
      CaFullSlot detPtr ⋆ CaMatRaw stD matPtr ePtr n n es ⋆ R) m0)
    (hFail0 : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot detPtr ⋆
       CaMatRaw st' matPtr ePtr n n es ⋆ R) m' → Q (0#64, ()) m')
    (hDone : ∀ (stK : PoolState) (arK : ArenaState) (csK : CaCtxState) (mEsK : List CaElemRef)
      (mlK : Mem 64), mEsK.length = n * n → CaStep st stK ar arK cs csK → csM.Extends csK →
      csZ.Extends csK → (∀ e ∈ mEsK, CaElemWf csK e) →
      (∀ r c, r < n → c < n → ¬(r = row ∧ col ≤ c) →
        mEsK.getD (r * n + c) (.rat 0) = mEsR.getD (r * n + c) (.rat 0)) →
      mEsK.getD (row * n + col) (.rat 0) = .rat 0 →
      (CaAllFin csZ mEsR → CaAllFin csK mEsK ∧ ∀ c, col + 1 ≤ c → c < n →
        caVal csK (mEsK.getD (row * n + c) (.rat 0)) =
          caVal csZ (mEsR.getD (row * n + c) (.rat 0)) -
            zFac * caVal csZ (mEsR.getD (col * n + c) (.rat 0))) →
      (CaCtxFullAt L ctx stK arK csK ⋆ CaFullArrayAt stK mBuf mEsK ⋆
       CaFullAt stK acc accM ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆
       CaFullSlot detPtr ⋆ CaMatRaw stK matPtr ePtr n n es ⋆ R) mlK → JskipR () mlK) :
    wp Γ Q X
      (.let_ { code := .add i64, args := (Arg.var (BitVec.ofNat 64 col), Arg.imm 1, ()) }
         fun p60 =>
       .group (sig := [[i64]]) (fun Js4 => Blocks.cons (fun p61 =>
         .let_
           { code := .cmp .ult i64 .bool rfl,
             args := (Arg.var p61.1, Arg.var (BitVec.ofNat 64 n), ()) } fun p62 =>
         .jnz (Arg.var p62.1)
           (.let_
              { code := .mul i64,
                args := (Arg.var (BitVec.ofNat 64 col), Arg.var (BitVec.ofNat 64 n), ()) }
              fun p63 =>
            .let_ { code := .add i64, args := (Arg.var p63.1, Arg.var p61.1, ()) } fun p64 =>
            .let_ { code := .mul i64, args := (Arg.var p64.1, Arg.imm 144, ()) } fun p65 =>
            .let_ { code := .add i64, args := (Arg.var mBuf, Arg.var p65.1, ()) } fun p66 =>
            .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul"
              (Arg.var ctx, Arg.var prod, Arg.var fac, Arg.var p66.1, ()) fun p67 =>
            .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p67.1, Arg.imm 0, ()) }
              fun p68 =>
            .jnz (Arg.var p68.1) (.ret (Arg.imm 0, ()))
              (.let_
                 { code := .mul i64,
                   args := (Arg.var (BitVec.ofNat 64 row), Arg.var (BitVec.ofNat 64 n), ()) }
                 fun p69 =>
               .let_ { code := .add i64, args := (Arg.var p69.1, Arg.var p61.1, ()) } fun p70 =>
               .let_ { code := .mul i64, args := (Arg.var p70.1, Arg.imm 144, ()) } fun p71 =>
               .let_ { code := .add i64, args := (Arg.var mBuf, Arg.var p71.1, ()) } fun p72 =>
               .let_
                 { code := .mul i64,
                   args := (Arg.var (BitVec.ofNat 64 row), Arg.var (BitVec.ofNat 64 n), ()) }
                 fun p73 =>
               .let_ { code := .add i64, args := (Arg.var p73.1, Arg.var p61.1, ()) } fun p74 =>
               .let_ { code := .mul i64, args := (Arg.var p74.1, Arg.imm 144, ()) } fun p75 =>
               .let_ { code := .add i64, args := (Arg.var mBuf, Arg.var p75.1, ()) } fun p76 =>
               .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_sub"
                 (Arg.var ctx, Arg.var p72.1, Arg.var p76.1, Arg.var prod, ()) fun p =>
               .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p.1, Arg.imm 0, ()) }
                 fun p =>
               .jnz (Arg.var p.1) (.ret (Arg.imm 0, ()))
                 (.let_ { code := .add i64, args := (Arg.var p61.1, Arg.imm 1, ()) } fun p =>
                  .jump Js4.1 (Arg.var p.1, ()))))
           (.jump JskipR ())) Blocks.nil) fun Js4 => .jump Js4.1 (Arg.var p60.1, ())) m0 := by
  have hnNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrcIdx : row * n + col < n * n := nat_row_col_lt hrowLtN (by omega)
  let InvK : Nat × PoolState × ArenaState × CaCtxState × List CaElemRef → Prop :=
    fun ⟨kk, stK, arK, csK, mEsK⟩ =>
      col < kk ∧ kk ≤ n ∧ mEsK.length = n * n ∧ CaStep st stK ar arK cs csK ∧
      csM.Extends csK ∧ csZ.Extends csK ∧ csD.Extends csK ∧ (∀ e ∈ mEsK, CaElemWf csK e) ∧
      (∀ r c, r < n → c < n → ¬(r = row ∧ col ≤ c ∧ c < kk) →
        mEsK.getD (r * n + c) (.rat 0) = mEsR.getD (r * n + c) (.rat 0)) ∧
      mEsK.getD (row * n + col) (.rat 0) = .rat 0 ∧
      (CaAllFin csZ mEsR → CaAllFin csK mEsK ∧ ∀ c, col + 1 ≤ c → c < kk →
        caVal csK (mEsK.getD (row * n + c) (.rat 0)) =
          caVal csZ (mEsR.getD (row * n + c) (.rat 0)) -
            zFac * caVal csZ (mEsR.getD (col * n + c) (.rat 0)))
  let MemK : Nat × PoolState × ArenaState × CaCtxState × List CaElemRef → Mem 64 → Prop :=
    fun ⟨_, stK, arK, csK, mEsK⟩ =>
      CaCtxFullAt L ctx stK arK csK ⋆ CaFullArrayAt stK mBuf mEsK ⋆
      CaFullAt stK fac facE ⋆ CaFullAt stK acc accM ⋆ CaFullSlot prod ⋆
      CaFullSlot sw ⋆ CaFullSlot detPtr ⋆ CaMatRaw stK matPtr ePtr n n es ⋆ R
  wp_unfold
  refine wp_while_record
    (α := Nat × PoolState × ArenaState × CaCtxState × List CaElemRef)
    (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => n - s.1) InvK MemK emp
    (fun Jk hJk => by
      wp_unfold; rw [bv64_ofNat_add_one (by omega)]
      refine hJk (col + 1, stD, ar0, csD, mEsR.set (row * n + col) (.rat 0)) m0
        ⟨Nat.lt_succ_self _, by omega, by simp [hmRLen], hStep00, hcsMD, hcsZD,
         CaCtxState.Extends.refl csD, hwfM0, ?_, ?_, ?_⟩
        (by dsimp only [MemK]; framecalc using hm0')
      · intro r c hr hc hnot
        rw [list_getD_set_ca _ _ _ _ (by omega)]
        have hne : r * n + c ≠ row * n + col := fun heq => by
          have ⟨h1, h2⟩ := nat_row_col_inj hc (by omega) heq
          exact hnot ⟨h1, by omega, by omega⟩
        simp only [hne, ↓reduceIte]
      · rw [list_getD_set_ca _ _ _ _ (by omega)]; simp
      · intro hFinZ
        refine ⟨caAllFin_set hcsZWf hcsZD hFinZ ⟨(0, 0), rfl⟩, fun c hc1 hc2 => by omega⟩)
    (fun Jk ⟨kk, stK, arK, csK, mEsK⟩ mlK
      ⟨hcolLtK, hkkLe, hmKLen, hStepK, hcsMK, hcsZK, hcsDK, hwfMK, hUntouch, hZeroRC, hFinK⟩
      hmlK ihK => ?_)
  have hkkNat : (BitVec.ofNat 64 kk).toNat = kk := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [Blocks.get]; wp_unfold; fbranch hkkLt hkkGe
  · have hkkLtN : kk < n := by rw [hkkNat, hnNat] at hkkLt; exact hkkLt
    have hckIdx : col * n + kk < n * n := nat_row_col_lt (by omega) hkkLtN
    have hrkIdx : row * n + kk < n * n := nat_row_col_lt hrowLtN hkkLtN
    rw [caTail_bv64_mul_add_nat (by omega) hn (by omega),
      show BitVec.ofNat 64 (col * n + kk) * 144 =
        BitVec.ofNat 64 (144 * (col * n + kk)) from bv64_mul_144_eq _]
    dsimp only [MemK] at hmlK
    have hcsKWf : csK.Wf L := caMatDet_ctxWf (m := mlK) (by framecalc using hmlK)
    have hMPre : (CaCtxFullAt L ctx stK arK csK ⋆
        CaBinPre L stK csK prod fac (mBuf + BitVec.ofNat 64 (144 * (col * n + kk)))
          facE (mEsK[col * n + kk]'(by omega))
          (CaFullArrayAt stK mBuf mEsK ⋆ CaFullAt stK fac facE ⋆ CaFullAt stK acc accM ⋆
           CaFullSlot sw ⋆ CaFullSlot detPtr ⋆ CaMatRaw stK matPtr ePtr n n es ⋆ R)) mlK := by
      obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
        (by framecalc using hmlK : (CaCtxFullAt L ctx stK arK csK ⋆ (CaFullSlot prod ⋆ _)) mlK)
      exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
        caFullSlot_caReads_to_binPre_disj (L := L) (st := stK) (cs := csK) (by framecalc using hB)
          (fun mR hR => caFullAt_to_caReads
            (R := CaFullArrayAt stK mBuf mEsK ⋆ CaFullAt stK acc accM ⋆ CaFullSlot sw ⋆
              CaFullSlot detPtr ⋆ CaMatRaw stK matPtr ePtr n n es ⋆ R) (by framecalc using hR))
          (fun mR hR => caFullArrayAt_getElem_reads (by omega)
            (R := CaFullAt stK fac facE ⋆ CaFullAt stK acc accM ⋆ CaFullSlot sw ⋆
              CaFullSlot detPtr ⋆ CaMatRaw stK matPtr ePtr n n es ⋆ R) (by framecalc using hR))⟩
    refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stK, arK, csK, facE, mEsK[col * n + kk]'(by omega), _, hStepK.1, hStepK.2.2.1,
      caElemWf_mono_ctx hcsDK hwfFac,
      hwfMK _ (List.getElem_mem (l := mEsK) (n := col * n + kk) (by omega)),
      hMPre, fun rc1 st1 ar1 cs1 pe m1 hrc1 hStep1 => ?_⟩
    dsimp only; refine ⟨fun h11 hwfPe _ hMulDen _ _ hm1 => ?_, fun h01 hm1 => ?_⟩
    · subst h11; fbranch hbad1 _hok1; · exact absurd hbad1 (by decide)
      wp_unfold
      rw [caTail_bv64_mul_add_nat (by omega) hn (by omega),
        show BitVec.ofNat 64 (row * n + kk) * 144 =
          BitVec.ofNat 64 (144 * (row * n + kk)) from bv64_mul_144_eq _]
      have hm1' : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ CaFullAt st1 prod pe ⋆
          CaFullArrayAt st1 mBuf mEsK ⋆ CaFullAt st1 fac facE ⋆ CaFullAt st1 acc accM ⋆
          CaFullSlot sw ⋆ CaFullSlot detPtr ⋆ CaMatRaw st1 matPtr ePtr n n es ⋆ R) m1 := by
        have h1 := caMatDet_mono_arr_mat (m := m1) hStep1.2.1 (by framecalc using hm1)
        have h2 := sep_mono (P' := CaFullAt st1 fac facE) (fun _ h => CaFullAt.mono hStep1.2.1 h)
          (by framecalc using h1 : (CaFullAt stK fac facE ⋆ _) m1)
        have h3 := sep_mono (P' := CaFullAt st1 acc accM) (fun _ h => CaFullAt.mono hStep1.2.1 h)
          (by framecalc using h2 : (CaFullAt stK acc accM ⋆ _) m1)
        framecalc using h3
      have hcs1Wf : cs1.Wf L := caMatDet_ctxWf (m := m1) (by framecalc using hm1')
      rw [caFullArrayAt_split_elem (by omega : row * n + kk < mEsK.length)] at hm1'
      have hSubPre := caMatDet_binPre_self_full (m := m1)
        (p := mBuf + BitVec.ofNat 64 (144 * (row * n + kk))) (q := prod)
        (F := CaFullArrayAt st1 mBuf (mEsK.take (row * n + kk)) ⋆
          CaFullArrayAt st1 (mBuf + BitVec.ofNat 64 (144 * (row * n + kk + 1)))
            (mEsK.drop (row * n + kk + 1)) ⋆
          CaFullAt st1 fac facE ⋆ CaFullAt st1 acc accM ⋆ CaFullSlot sw ⋆
          CaFullSlot detPtr ⋆ CaMatRaw st1 matPtr ePtr n n es ⋆ R) (by framecalc using hm1')
      refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st1, ar1, cs1, mEsK[row * n + kk]'(by omega), pe, _, hStep1.1, hStep1.2.2.1,
        caElemWf_mono_ctx hStep1.2.2.2.2.1
          (hwfMK _ (List.getElem_mem (l := mEsK) (n := row * n + kk) (by omega))),
        hwfPe, hSubPre, fun rc2 st2 ar2 cs2 subE m2 hrc2 hStep2 => ?_⟩
      dsimp only; refine ⟨fun h12 hwfSub _ hSubDen _ hm2 => ?_, fun h02 hm2 => ?_⟩
      · subst h12; fbranch hbad2 _hok2; · exact absurd hbad2 (by decide)
        wp_unfold; rw [bv64_ofNat_add_one (by omega)]
        have hStep12 := CaStep.trans hStep1 hStep2
        have hm2' : (MemK (kk + 1, st2, ar2, cs2, mEsK.set (row * n + kk) subE) ⋆ emp) m2 := by
          have h1 := caMatDet_set_elem_pack (m1 := m2) hStep2.2.1
            (by omega : row * n + kk < mEsK.length) (by framecalc using hm2)
          have h2 := sep_mono (P' := CaFullSlot prod) (fun _ h => caFullAt_to_caFullSlot h)
            (by framecalc using h1 : (CaFullAt st1 prod pe ⋆ _) m2)
          have h3 := sep_mono (P' := CaFullAt st2 fac facE) (fun _ h => CaFullAt.mono hStep2.2.1 h)
            (by framecalc using h2 : (CaFullAt st1 fac facE ⋆ _) m2)
          have h4 := sep_mono (P' := CaFullAt st2 acc accM) (fun _ h => CaFullAt.mono hStep2.2.1 h)
            (by framecalc using h3 : (CaFullAt st1 acc accM ⋆ _) m2)
          have h5 := sep_mono (P' := CaMatRaw st2 matPtr ePtr n n es)
            (fun _ h => CaMatRaw.mono hStep2.2.1 h)
            (by framecalc using h4 : (CaMatRaw st1 matPtr ePtr n n es ⋆ _) m2)
          dsimp only [MemK]; framecalc using h5
        have hcsDWf : csD.Wf L := caMatDet_ctxWf (m := m0) (by framecalc using hm0')
        refine ihK (kk + 1, st2, ar2, cs2, mEsK.set (row * n + kk) subE) m2 (by omega)
          ⟨by omega, by omega, by simp [hmKLen], CaStep.trans hStepK hStep12,
           CaCtxState.Extends.trans hcsMK hStep12.2.2.2.2.1,
           CaCtxState.Extends.trans hcsZK hStep12.2.2.2.2.1,
           CaCtxState.Extends.trans hcsDK hStep12.2.2.2.2.1,
           caMatDet_set_elem_wf hStep12.2.2.2.2.1 hwfMK hwfSub, ?_, ?_, ?_⟩ hm2'
        · intro r c hr hc hnot
          rw [list_getD_set_ca _ _ _ _ (by omega)]
          have hne : r * n + c ≠ row * n + kk := fun heq => by
            have ⟨h1, h2⟩ := nat_row_col_inj hc hkkLtN heq
            exact hnot ⟨h1, by omega, by omega⟩
          simp only [hne, ↓reduceIte]
          exact hUntouch r c hr hc fun h => hnot ⟨h.1, h.2.1, by omega⟩
        · rw [list_getD_set_ca _ _ _ _ (by omega)]
          have hne : row * n + col ≠ row * n + kk := by omega
          simp only [hne, ↓reduceIte]; exact hZeroRC
        · intro hFinZ
          obtain ⟨hFinMK, hValsK⟩ := hFinK hFinZ
          have hckEq : mEsK[col * n + kk]'(by omega) = mEsR.getD (col * n + kk) (.rat 0) := by
            rw [← list_getD_lt_ca (by omega : col * n + kk < mEsK.length)]
            exact hUntouch col kk (by omega) hkkLtN (fun h => by omega)
          have hrkEq : mEsK[row * n + kk]'(by omega) = mEsR.getD (row * n + kk) (.rat 0) := by
            rw [← list_getD_lt_ca (by omega : row * n + kk < mEsK.length)]
            exact hUntouch row kk hrowLtN hkkLtN (fun h => by omega)
          have hFacK : caDen csK.toRef facE = some zFac :=
            caDen_mono_ctx hcsDWf hcsDK (hFinFac hFinZ)
          have hCkK : caDen csK.toRef (mEsK[col * n + kk]'(by omega)) =
              some (caVal csZ (mEsR.getD (col * n + kk) (.rat 0))) := by
            rw [hckEq]; exact caDen_mono_ctx hcsZWf hcsZK (caAllFin_getD hFinZ (by omega))
          have hPe1 : caDen cs1.toRef pe =
              some (zFac * caVal csZ (mEsR.getD (col * n + kk) (.rat 0))) :=
            hMulDen _ _ hFacK hCkK
          have hRk1 : caDen cs1.toRef (mEsK[row * n + kk]'(by omega)) =
              some (caVal csZ (mEsR.getD (row * n + kk) (.rat 0))) := by
            rw [hrkEq]
            exact caDen_mono_ctx hcsZWf (CaCtxState.Extends.trans hcsZK hStep1.2.2.2.2.1)
              (caAllFin_getD hFinZ (by omega))
          have hSub2 : caDen cs2.toRef subE =
              some (caVal csZ (mEsR.getD (row * n + kk) (.rat 0)) -
                zFac * caVal csZ (mEsR.getD (col * n + kk) (.rat 0))) :=
            hSubDen _ _ hRk1 hPe1 trivial
          refine ⟨caAllFin_set hcsKWf hStep12.2.2.2.2.1 hFinMK ⟨_, hSub2⟩, fun c hc1 hc2 => ?_⟩
          rw [list_getD_set_ca _ _ _ _ (by omega)]
          by_cases hck : c = kk
          · subst hck; simp only [↓reduceIte]; exact caVal_of_caDen hSub2
          · have hne : row * n + c ≠ row * n + kk := by omega
            simp only [hne, ↓reduceIte]
            have hcLt : c < kk := by omega
            have hidxC : row * n + c < mEsK.length := by
              rw [hmKLen]; exact nat_row_col_lt hrowLtN (by omega)
            rw [caVal_mono_ctx hcsKWf hStep12.2.2.2.2.1 ⟨_, caAllFin_getD hFinMK hidxC⟩]
            exact hValsK c hc1 hcLt
      · subst h02; fbranch _hok2 hbad2
        · wp_unfold
          have hM := sep_mono (P' := CaMatRaw st2 matPtr ePtr n n es)
            (fun _ h => CaMatRaw.mono hStep2.2.1 h)
            (by framecalc using hm2 : (CaMatRaw st1 matPtr ePtr n n es ⋆ _) m2)
          exact hFail0 st2 ar2 cs2 _ m2 (CaStep.trans hStepK (CaStep.trans hStep1 hStep2))
            (by framecalc using hM)
        · exact absurd rfl hbad2
    · subst h01; fbranch _hok1 hbad1
      · wp_unfold
        have hM := sep_mono (P' := CaMatRaw st1 matPtr ePtr n n es)
          (fun _ h => CaMatRaw.mono hStep1.2.1 h)
          (by framecalc using hm1 : (CaMatRaw stK matPtr ePtr n n es ⋆ _) m1)
        exact hFail0 st1 ar1 cs1 _ m1 (CaStep.trans hStepK hStep1) (by framecalc using hM)
      · exact absurd rfl hbad1
  · have hkkEq : kk = n := by rw [hkkNat, hnNat] at hkkGe; omega
    subst kk; dsimp only [MemK] at hmlK
    have hFSl := sep_mono (P' := CaFullSlot fac) (fun _ h => caFullAt_to_caFullSlot h)
      (by framecalc using hmlK : (CaFullAt stK fac facE ⋆ _) mlK)
    exact hDone stK arK csK mEsK mlK hmKLen hStepK hcsMK hcsZK hwfMK
      (fun r c hr hc hnot => hUntouch r c hr hc fun h => hnot ⟨h.1, h.2.1⟩)
      hZeroRC hFinK (by framecalc using hFSl)

/-- Gaussian row elimination `row = col + 1 .. n` after updating `acc`. -/
private theorem caMatDet_elim_rows (Γ : Env)
    (hZero : Γ.Has "ca_zero" caZeroFullSpec) (hSub : Γ.Has "ca_sub" caSubFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec) (hDiv : Γ.Has "ca_div" caDivFullSpec)
    (hIsZero : Γ.Has "ca_check_is_zero" caCheckIsZeroFullSpec)
    {L : CaCtxLayout} {ctx detPtr matPtr ePtr mBuf acc fac prod sw ns' : BitVec 64}
    {st stM : PoolState} {ar arM : ArenaState} {cs csM : CaCtxState}
    {n col : Nat} {es mEsSw : List CaElemRef} {accM : CaElemRef} {zPiv : CComplex}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {Jcol : Cont [i64, i64]} {mM : Mem 64}
    (hn : n < 2 ^ 16) (hcolLtN : col < n) (hmSwLen : mEsSw.length = n * n)
    (hLN : cs.LogNonzero) (hStep0M : CaStep st stM ar arM cs csM)
    (hwfSwM : ∀ e ∈ mEsSw, CaElemWf csM e) (hwfAccM : CaElemWf csM accM)
    (hzPiv : caDen csM.toRef (mEsSw.getD (col * n + col) (.rat 0)) = some zPiv)
    (hzPivNe : zPiv ≠ (0, 0))
    (hmM' : (CaCtxFullAt L ctx stM arM csM ⋆ CaFullArrayAt stM mBuf mEsSw ⋆
      CaFullAt stM acc accM ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆
      CaFullSlot detPtr ⋆ CaMatRaw stM matPtr ePtr n n es ⋆ R) mM)
    (hFail0 : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot detPtr ⋆
       CaMatRaw st' matPtr ePtr n n es ⋆ R) m' → Q (0#64, ()) m')
    (hNextCol : ∀ (stR : PoolState) (arR : ArenaState) (csR : CaCtxState) (mEsR : List CaElemRef)
      (mlR : Mem 64), mEsR.length = n * n → CaStep st stR ar arR cs csR → csM.Extends csR →
      (∀ e ∈ mEsR, CaElemWf csR e) → CaElemWf csR accM →
      mEsR.getD (col * n + col) (.rat 0) = mEsSw.getD (col * n + col) (.rat 0) →
      (∀ r, col + 1 ≤ r → r < n →
        caDen csR.toRef (mEsR.getD (r * n + col) (.rat 0)) = some (0, 0)) →
      (CaAllFin csM mEsSw → CaAllFin csR mEsR ∧
        detC (n - col) (caDetSubMat csR mEsR n col) =
          detC (n - col) (caDetSubMat csM mEsSw n col)) →
      (CaCtxFullAt L ctx stR arR csR ⋆ CaFullArrayAt stR mBuf mEsR ⋆
       CaFullAt stR acc accM ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆
       CaFullSlot detPtr ⋆ CaMatRaw stR matPtr ePtr n n es ⋆ R) mlR →
      Jcol (ns', BitVec.ofNat 64 (col + 1), ()) mlR) :
    wp Γ Q X
      (.let_ { code := .add i64, args := (Arg.var (BitVec.ofNat 64 col), Arg.imm 1, ()) } fun p36 =>
      .group (sig := [[i64]]) (fun Js3 => Blocks.cons (fun p37 =>
        .let_
          { code := .cmp .ult i64 .bool rfl, args :=
            (Arg.var p37.1, Arg.var (BitVec.ofNat 64 n), ()) } fun p38 =>
        .jnz (Arg.var p38.1)
          (.group (sig := [[]]) (fun _Js => Blocks.cons (fun _ =>
            .let_ { code := .add i64, args := (Arg.var p37.1, Arg.imm 1, ()) } fun p =>
            .jump Js3.1 (Arg.var p.1, ())) Blocks.nil) fun Js =>
           .let_
             { code := .mul i64, args := (Arg.var p37.1, Arg.var (BitVec.ofNat 64 n), ()) }
               fun p39 =>
           .let_
             { code := .add i64, args := (Arg.var p39.1, Arg.var (BitVec.ofNat 64 col), ()) }
               fun p40 =>
           .let_ { code := .mul i64, args := (Arg.var p40.1, Arg.imm 144, ()) } fun p41 =>
           .let_ { code := .add i64, args := (Arg.var mBuf, Arg.var p41.1, ()) } fun p42 =>
           .call (as := [i64, i64]) (bs := [i64]) "ca_check_is_zero"
             (Arg.var ctx, Arg.var p42.1, ()) fun p43 =>
           .let_
             { code := .cmp .ne i64 .bool rfl, args := (Arg.var p43.1, Arg.imm 0, ()) } fun p44 =>
           .jnz (Arg.var p44.1)
             (.let_
               { code := .mul i64, args := (Arg.var p37.1, Arg.var (BitVec.ofNat 64 n), ()) }
                 fun p45 =>
              .let_
                { code := .add i64, args := (Arg.var p45.1, Arg.var (BitVec.ofNat 64 col), ()) }
                  fun p46 =>
              .let_ { code := .mul i64, args := (Arg.var p46.1, Arg.imm 144, ()) } fun p47 =>
              .let_ { code := .add i64, args := (Arg.var mBuf, Arg.var p47.1, ()) } fun p48 =>
              .let_
                { code := .mul i64, args :=
                  (Arg.var (BitVec.ofNat 64 col), Arg.var (BitVec.ofNat 64 n), ()) } fun p49 =>
              .let_
                { code := .add i64, args := (Arg.var p49.1, Arg.var (BitVec.ofNat 64 col), ()) }
                  fun p50 =>
              .let_ { code := .mul i64, args := (Arg.var p50.1, Arg.imm 144, ()) } fun p51 =>
              .let_ { code := .add i64, args := (Arg.var mBuf, Arg.var p51.1, ()) } fun p52 =>
              .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_div"
                (Arg.var ctx, Arg.var fac, Arg.var p48.1, Arg.var p52.1, ()) fun p53 =>
              .let_
                { code := .cmp .eq i64 .bool rfl, args := (Arg.var p53.1, Arg.imm 0, ()) }
                  fun p54 =>
              .jnz (Arg.var p54.1) (.ret (Arg.imm 0, ()))
                (.let_
                  { code := .mul i64, args := (Arg.var p37.1, Arg.var (BitVec.ofNat 64 n), ()) }
                    fun p55 =>
                 .let_
                   { code := .add i64, args := (Arg.var p55.1, Arg.var (BitVec.ofNat 64 col), ()) }
                     fun p56 =>
                 .let_ { code := .mul i64, args := (Arg.var p56.1, Arg.imm 144, ()) } fun p57 =>
                 .let_ { code := .add i64, args := (Arg.var mBuf, Arg.var p57.1, ()) } fun p58 =>
                 .call (as := [i64, i64]) (bs := []) "ca_zero"
                   (Arg.var ctx, Arg.var p58.1, ()) fun _ =>
                 .let_
                   { code := .add i64, args := (Arg.var (BitVec.ofNat 64 col), Arg.imm 1, ()) }
                     fun p60 =>
                 .group (sig := [[i64]]) (fun Js4 => Blocks.cons (fun p61 =>
                   .let_
                     { code := .cmp .ult i64 .bool rfl, args :=
                       (Arg.var p61.1, Arg.var (BitVec.ofNat 64 n), ()) } fun p62 =>
                   .jnz (Arg.var p62.1)
                     (.let_
                       { code := .mul i64, args :=
                         (Arg.var (BitVec.ofNat 64 col), Arg.var (BitVec.ofNat 64 n), ()) }
                           fun p63 =>
                      .let_
                        { code := .add i64, args := (Arg.var p63.1, Arg.var p61.1, ()) } fun p64 =>
                      .let_
                        { code := .mul i64, args := (Arg.var p64.1, Arg.imm 144, ()) } fun p65 =>
                      .let_
                        { code := .add i64, args := (Arg.var mBuf, Arg.var p65.1, ()) } fun p66 =>
                      .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul"
                        (Arg.var ctx, Arg.var prod, Arg.var fac, Arg.var p66.1, ()) fun p67 =>
                      .let_
                        { code := .cmp .eq i64 .bool rfl, args := (Arg.var p67.1, Arg.imm 0, ()) }
                          fun p68 =>
                      .jnz (Arg.var p68.1) (.ret (Arg.imm 0, ()))
                        (.let_
                          { code := .mul i64, args :=
                            (Arg.var p37.1, Arg.var (BitVec.ofNat 64 n), ()) } fun p69 =>
                         .let_
                           { code := .add i64, args := (Arg.var p69.1, Arg.var p61.1, ()) }
                             fun p70 =>
                         .let_
                           { code := .mul i64, args := (Arg.var p70.1, Arg.imm 144, ()) } fun p71 =>
                         .let_
                           { code := .add i64, args := (Arg.var mBuf, Arg.var p71.1, ()) }
                             fun p72 =>
                         .let_
                           { code := .mul i64, args :=
                             (Arg.var p37.1, Arg.var (BitVec.ofNat 64 n), ()) } fun p73 =>
                         .let_
                           { code := .add i64, args := (Arg.var p73.1, Arg.var p61.1, ()) }
                             fun p74 =>
                         .let_
                           { code := .mul i64, args := (Arg.var p74.1, Arg.imm 144, ()) } fun p75 =>
                         .let_
                           { code := .add i64, args := (Arg.var mBuf, Arg.var p75.1, ()) }
                             fun p76 =>
                         .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_sub"
                           (Arg.var ctx, Arg.var p72.1, Arg.var p76.1, Arg.var prod, ()) fun p =>
                         .let_
                           { code := .cmp .eq i64 .bool rfl, args := (Arg.var p.1, Arg.imm 0, ()) }
                             fun p =>
                         .jnz (Arg.var p.1) (.ret (Arg.imm 0, ()))
                           (.let_
                             { code := .add i64, args := (Arg.var p61.1, Arg.imm 1, ()) } fun p =>
                            .jump Js4.1 (Arg.var p.1, ()))))
                     (.jump Js.1 ())) Blocks.nil) fun Js4 => .jump Js4.1 (Arg.var p60.1, ())))
             (.jump Js.1 ()))
          (.let_
            { code := .add i64, args := (Arg.var (BitVec.ofNat 64 col), Arg.imm 1, ()) } fun p =>
           .jump Jcol (Arg.var ns', Arg.var p.1, ()))) Blocks.nil)
        fun Js3 => .jump Js3.1 (Arg.var p36.1, ())) mM := by
  have hnNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hccLt : col * n + col < n * n := nat_row_col_lt hcolLtN hcolLtN
  have hcsMWf : csM.Wf L := caMatDet_ctxWf (m := mM) (by framecalc using hmM')
  let InvRow : Nat × PoolState × ArenaState × CaCtxState × List CaElemRef → Prop :=
    fun ⟨row, stR, arR, csR, mEsR⟩ =>
      col < row ∧ row ≤ n ∧ mEsR.length = n * n ∧ CaStep st stR ar arR cs csR ∧
      csM.Extends csR ∧ (∀ e ∈ mEsR, CaElemWf csR e) ∧
      mEsR.getD (col * n + col) (.rat 0) = mEsSw.getD (col * n + col) (.rat 0) ∧
      (∀ r, col + 1 ≤ r → r < row →
        caDen csR.toRef (mEsR.getD (r * n + col) (.rat 0)) = some (0, 0)) ∧
      (CaAllFin csM mEsSw → CaAllFin csR mEsR ∧
        detC (n - col) (caDetSubMat csR mEsR n col) =
          detC (n - col) (caDetSubMat csM mEsSw n col))
  let MemRow : Nat × PoolState × ArenaState × CaCtxState × List CaElemRef → Mem 64 → Prop :=
    fun ⟨_, stR, arR, csR, mEsR⟩ =>
      CaCtxFullAt L ctx stR arR csR ⋆ CaFullArrayAt stR mBuf mEsR ⋆
      CaFullAt stR acc accM ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆
      CaFullSlot detPtr ⋆ CaMatRaw stR matPtr ePtr n n es ⋆ R
  wp_unfold
  refine wp_while_record
    (α := Nat × PoolState × ArenaState × CaCtxState × List CaElemRef)
    (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => n - s.1)
    InvRow MemRow emp
    (fun Jrow hJrow => by
      wp_unfold; rw [bv64_ofNat_add_one (by omega)]
      exact hJrow (col + 1, stM, arM, csM, mEsSw) mM
        ⟨Nat.lt_succ_self _, by omega, hmSwLen, hStep0M, CaCtxState.Extends.refl csM, hwfSwM,
         rfl, fun _ h1 h2 => by omega, fun h => ⟨h, rfl⟩⟩
        (by dsimp only [MemRow]; framecalc using hmM'))
    (fun Jrow ⟨row, stR, arR, csR, mEsR⟩ mlR
      ⟨hcolLtR, hrowLe, hmRLen, hStepR, hcsMR, hwfMR, hPivEq, hZerosR, hDetR⟩ hmlR ihRow => ?_)
  have hrowNat : (BitVec.ofNat 64 row).toNat = row := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [Blocks.get]; wp_unfold; fbranch hrowLt hrowGe
  · have hrowLtN : row < n := by rw [hrowNat, hnNat] at hrowLt; exact hrowLt
    have hrcIdx : row * n + col < n * n := nat_row_col_lt hrowLtN hcolLtN
    refine wp_join0 (fun m1 => ∃ st1 ar1 cs1 mEs1,
        InvRow (row + 1, st1, ar1, cs1, mEs1) ∧ (MemRow (row + 1, st1, ar1, cs1, mEs1) ⋆ emp) m1)
      (fun _ m1 ⟨st1, ar1, cs1, mEs1, hInv1, hMem1⟩ => by
        simp only [Blocks.get]; wp_unfold; rw [bv64_ofNat_add_one (by omega)]
        exact ihRow (row + 1, st1, ar1, cs1, mEs1) m1 (by omega) hInv1 hMem1)
      (fun JskipR hJskipR => ?_)
    wp_unfold
    rw [caTail_bv64_mul_add_nat (by omega) hn (by omega),
      show BitVec.ofNat 64 (row * n + col) * 144 =
        BitVec.ofNat 64 (144 * (row * n + col)) from bv64_mul_144_eq _]
    dsimp only [MemRow] at hmlR
    have hcsRWf : csR.Wf L := caMatDet_ctxWf (m := mlR) (by framecalc using hmlR)
    have hRdPre : (CaCtxFullAt L ctx stR arR csR ⋆
        CaReadPre L stR csR (mBuf + BitVec.ofNat 64 (144 * (row * n + col)))
          (mEsR[row * n + col]'(by omega))
          (CaFullArrayAt stR mBuf mEsR ⋆ CaFullAt stR acc accM ⋆ CaFullSlot fac ⋆
           CaFullSlot prod ⋆ CaFullSlot sw ⋆ CaFullSlot detPtr ⋆ CaMatRaw stR matPtr ePtr n n es ⋆
             R)) mlR := by
      obtain ⟨mCtx, mO, hu, hd, hCtx, hO⟩ := sep_iff.mp
        (by framecalc using hmlR : (CaCtxFullAt L ctx stR arR csR ⋆ _) mlR)
      exact sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx,
        ⟨Or.inl (caFullArrayAt_getElem_reads (by omega) (by framecalc using hO)), by
            framecalc using hO⟩⟩
    refine wp_call_spec hIsZero ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stR, arR, csR, mEsR[row * n + col]'(by omega), _, hStepR.1, hStepR.2.2.1,
      hwfMR _ (List.getElem_mem (l := mEsR) (n := row * n + col) (by omega)),
      hStepR.2.2.2.2.2.2 hLN, hRdPre, fun rcZ stZ arZ csZ mZ hrcZ hStepZ hSound hmZ => ?_⟩
    dsimp only
    have hStep0Z := CaStep.trans hStepR hStepZ
    have hcsMZ := CaCtxState.Extends.trans hcsMR hStepZ.2.2.2.2.1
    have hwfMZ : ∀ e ∈ mEsR, CaElemWf csZ e := fun e he =>
      caElemWf_mono_ctx hStepZ.2.2.2.2.1 (hwfMR e he)
    have hmZ' : (MemRow (row + 1, stZ, arZ, csZ, mEsR) ⋆ emp) mZ := by
      have h1 :=
        sep_mono (P' := CaFullArrayAt stZ mBuf mEsR) (fun _ h => CaFullArrayAt.mono hStepZ.2.1 h)
        (by framecalc using hmZ : (CaFullArrayAt stR mBuf mEsR ⋆ _) mZ)
      have h2 := sep_mono (P' := CaFullAt stZ acc accM) (fun _ h => CaFullAt.mono hStepZ.2.1 h)
        (by framecalc using h1 : (CaFullAt stR acc accM ⋆ _) mZ)
      have h3 :=
        sep_mono (P' := CaMatRaw stZ matPtr ePtr n n es) (fun _ h => CaMatRaw.mono hStepZ.2.1 h)
        (by framecalc using h2 : (CaMatRaw stR matPtr ePtr n n es ⋆ _) mZ)
      dsimp only [MemRow]; framecalc using h3
    have hcsZWf : csZ.Wf L :=
      caMatDet_ctxWf (m := mZ) (by dsimp only [MemRow] at hmZ'; framecalc using hmZ')
    have hDetZ : CaAllFin csM mEsSw → CaAllFin csZ mEsR ∧
        detC (n - col) (caDetSubMat csZ mEsR n col) =
          detC (n - col) (caDetSubMat csM mEsSw n col) := fun hFinM => by
      obtain ⟨hFinR, hDR⟩ := hDetR hFinM
      exact ⟨caAllFin_mono_ctx hcsRWf hStepZ.2.2.2.2.1 hFinR,
        (caDetSubMat_detC_mono_ctx hcsRWf hStepZ.2.2.2.2.1 hmRLen (by omega) hFinR).trans hDR⟩
    have hPivZ : caDen csZ.toRef (mEsR.getD (col * n + col) (.rat 0)) = some zPiv := by
      rw [hPivEq]; exact caDen_mono_ctx hcsMWf hcsMZ hzPiv
    fbranch hNotT hIsT
    · wp_unfold
      rw [caTail_bv64_mul_add_nat (by omega) hn (by omega),
        caTail_bv64_mul_add_nat (by omega) hn (by omega),
        show BitVec.ofNat 64 (row * n + col) * 144 =
          BitVec.ofNat 64 (144 * (row * n + col)) from bv64_mul_144_eq _,
        show BitVec.ofNat 64 (col * n + col) * 144 =
          BitVec.ofNat 64 (144 * (col * n + col)) from bv64_mul_144_eq _]
      dsimp only [MemRow] at hmZ'
      have hDivPre : (CaCtxFullAt L ctx stZ arZ csZ ⋆
          CaBinPre L stZ csZ fac (mBuf + BitVec.ofNat 64 (144 * (row * n + col)))
            (mBuf + BitVec.ofNat 64 (144 * (col * n + col)))
            (mEsR[row * n + col]'(by omega)) (mEsR[col * n + col]'(by omega))
            (CaFullArrayAt stZ mBuf mEsR ⋆ CaFullAt stZ acc accM ⋆ CaFullSlot prod ⋆
             CaFullSlot sw ⋆ CaFullSlot detPtr ⋆ CaMatRaw stZ matPtr ePtr n n es ⋆ R)) mZ := by
        obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
          (by framecalc using hmZ' : (CaCtxFullAt L ctx stZ arZ csZ ⋆ (CaFullSlot fac ⋆ _)) mZ)
        exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
          caFullSlot_caReads_to_binPre_disj (L := L) (st := stZ) (cs := csZ) (by framecalc using hB)
            (fun mR hR => caFullArrayAt_getElem_reads (by omega)
              (R := CaFullAt stZ acc accM ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆ CaFullSlot detPtr ⋆
                CaMatRaw stZ matPtr ePtr n n es ⋆ R) (by framecalc using hR))
            (fun mR hR => caFullArrayAt_getElem_reads (by omega)
              (R := CaFullAt stZ acc accM ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆ CaFullSlot detPtr ⋆
                CaMatRaw stZ matPtr ePtr n n es ⋆ R) (by framecalc using hR))⟩
      refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stZ, arZ, csZ, mEsR[row * n + col]'(by omega), mEsR[col * n + col]'(by omega), _,
        hStep0Z.1, hStep0Z.2.2.1,
        hwfMZ _ (List.getElem_mem (l := mEsR) (n := row * n + col) (by omega)),
        hwfMZ _ (List.getElem_mem (l := mEsR) (n := col * n + col) (by omega)),
        hDivPre, fun rcD stD arD csD facE mD hrcD hStepD => ?_⟩
      dsimp only; refine ⟨fun h1D hwfFac _ _ hDivDen _ _ hmD => ?_, fun h0D hmD => ?_⟩
      · subst h1D; fbranch hbadD _hokD; · exact absurd hbadD (by decide)
        have hStep0D := CaStep.trans hStep0Z hStepD
        have hmD' := caMatDet_pack_div hStepD.2.1 hmD
        wp_unfold
        rw [caTail_bv64_mul_add_nat (by omega) hn (by omega),
          show BitVec.ofNat 64 (row * n + col) * 144 =
            BitVec.ofNat 64 (144 * (row * n + col)) from bv64_mul_144_eq _]
        rw [caFullArrayAt_split_elem (by omega : row * n + col < mEsR.length)] at hmD'
        have hSlRC := sep_mono (P' := CaFullSlot (mBuf + BitVec.ofNat 64 (144 * (row * n + col))))
          (fun _ h => caFullAt_to_caFullSlot h)
          (by framecalc using hmD' :
            (CaFullAt stD (mBuf + BitVec.ofNat 64 (144 * (row * n + col))) _ ⋆ _) mD)
        refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
        refine ⟨L, stD, arD, csD, _, hStep0D.1, hStep0D.2.2.1, by framecalc using hSlRC,
          fun ar0 m0 har0 hExt0 hm0 => ?_⟩
        dsimp only
        have hm0' := caMatDet_set_elem_pack (m1 := m0) (PoolState.Extends.refl stD)
          (by omega : row * n + col < mEsR.length) (by framecalc using hm0)
        have hStep00 := CaStep.trans hStep0D (CaStep.of_arena hStep0D.1 har0 hExt0)
        let zEl := caVal csZ (mEsR.getD (row * n + col) (.rat 0))
        have hFinFac : CaAllFin csZ mEsR → caDen csD.toRef facE = some (caComplexDiv zEl zPiv) :=
          fun hFinZ => by
            have h1 : caDen csZ.toRef (mEsR[row * n + col]'(by omega)) = some zEl := by
              rw [← list_getD_lt_ca (by omega)]; exact caAllFin_getD hFinZ (by omega)
            have h2 : caDen csZ.toRef (mEsR[col * n + col]'(by omega)) = some zPiv := by
              rwa [← list_getD_lt_ca (by omega)]
            exact hDivDen _ _ h1 h2 hzPivNe
        exact caMatDet_elim_k_wp Γ hSub hMul hn hcolLtR hrowLtN hmRLen hStep00
          (CaCtxState.Extends.trans hcsMZ hStepD.2.2.2.2.1) hStepD.2.2.2.2.1 hcsZWf
          (caMatDet_set_elem_wf hStepD.2.2.2.2.1 hwfMZ trivial) hwfFac hFinFac
          (by framecalc using hm0') hFail0
          (fun stK arK csK mEsK mlK hmKLen hStepK hcsMK hcsZK hwfMK hUntouch hZeroRC hFinK hMemK =>
            hJskipR mlK ⟨stK, arK, csK, mEsK,
              ⟨by omega, by omega, hmKLen, hStepK, hcsMK, hwfMK,
               by rw [hUntouch col col hcolLtN hcolLtN (fun h => by omega), hPivEq],
               fun r hr1 hr2 => by
                 by_cases hrr : r = row
                 · subst hrr; rw [hZeroRC]; rfl
                 · rw [hUntouch r col (by omega) hcolLtN (fun h => hrr h.1)]
                   exact caDen_mono_ctx hcsRWf
                     (CaCtxState.Extends.trans hStepZ.2.2.2.2.1 hcsZK)
                     (hZerosR r hr1 (by omega)),
               fun hFinM => by
                 obtain ⟨hFinZ, hDZ⟩ := hDetZ hFinM
                 obtain ⟨hFinMK, hValsK⟩ := hFinK hFinZ
                 refine ⟨hFinMK, ?_⟩
                 rw [← hDZ]
                 refine caDet_elim_row_preserves (zPiv := zPiv) (zEl := zEl)
                   hcolLtN hcolLtR hrowLtN hzPivNe (caVal_of_caDen hPivZ) rfl
                   (fun r c hr hc => ?_)
                 by_cases hrc : r = row ∧ c = col
                 · rcases hrc with ⟨hrr, hcc⟩; subst r; subst c
                   simp only [and_self, ↓reduceIte, hZeroRC]; rfl
                 · by_cases hrgt : r = row ∧ col + 1 ≤ c
                   · rcases hrgt with ⟨hrr, hcge⟩; subst r
                     have hne : c ≠ col := by omega
                     simp only [hne, and_false, hcge, and_self, ↓reduceIte]
                     exact hValsK c hcge hc
                   · simp only [hrc, hrgt, ↓reduceIte]
                     have hnot : ¬(r = row ∧ col ≤ c) := fun h => by
                       by_cases hcEq : c = col
                       · exact hrc ⟨h.1, hcEq⟩
                       · exact hrgt ⟨h.1, by omega⟩
                     rw [hUntouch r c hr hc hnot]
                     exact caVal_mono_ctx hcsZWf hcsZK
                       ⟨_, caAllFin_getD hFinZ (by rw [hmRLen]; exact nat_row_col_lt hr hc)⟩⟩,
              by dsimp only [MemRow]; framecalc using hMemK⟩)
      · subst h0D; fbranch _hokD hbadD
        · wp_unfold
          have hM := sep_mono (P' := CaMatRaw stD matPtr ePtr n n es)
            (fun _ h => CaMatRaw.mono hStepD.2.1 h)
            (by framecalc using hmD : (CaMatRaw stZ matPtr ePtr n n es ⋆ _) mD)
          exact hFail0 stD arD csD _ mD (CaStep.trans hStep0Z hStepD) (by framecalc using hM)
        · exact absurd rfl hbadD
    · rw [hIsT] at hSound
      have hzRow : caDen csZ.toRef (mEsR.getD (row * n + col) (.rat 0)) = some (0, 0) := by
        rw [list_getD_lt_ca (by omega)]; exact hSound.1 rfl
      exact hJskipR mZ ⟨stZ, arZ, csZ, mEsR,
        ⟨by omega, by omega, hmRLen, hStep0Z, hcsMZ, hwfMZ, hPivEq,
         fun r hr1 hr2 => by
           by_cases hrr : r = row
           · subst hrr; exact hzRow
           · exact caDen_mono_ctx hcsRWf hStepZ.2.2.2.2.1 (hZerosR r hr1 (by omega)),
         hDetZ⟩, hmZ'⟩
  · have hrowEq : row = n := by rw [hrowNat, hnNat] at hrowGe; omega
    subst row; rw [bv64_ofNat_add_one (by omega)]
    exact hNextCol stR arR csR mEsR mlR hmRLen hStepR hcsMR hwfMR
      (caElemWf_mono_ctx hcsMR hwfAccM) hPivEq hZerosR hDetR
      (by dsimp only [MemRow] at hmlR; framecalc using hmlR)

/-- Conditional row swap `if (piv != col)` in `ca_mat_det`. -/
private theorem caMatDet_swap_rows (Γ : Env)
    (hInit : Γ.Has "ca_init" caInitFullSpec) (hSet : Γ.Has "ca_set" caSetFullSpec)
    {L : CaCtxLayout} {ctx detPtr matPtr ePtr mBuf acc fac prod sw negSign : BitVec 64}
    {st stP : PoolState} {ar arP : ArenaState} {cs csP : CaCtxState}
    {n col piv : Nat} {es mEs : List CaElemRef} {accE : CaElemRef}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {Jsw : Cont [i64]} {mP : Mem 64}
    (hn : n < 2 ^ 16) (hcolLtN : col < n) (hpivLtN : piv < n) (hpivCol : col ≤ piv)
    (hmLen : mEs.length = n * n) (hStepP : CaStep st stP ar arP cs csP)
    (hwfMP : ∀ e ∈ mEs, CaElemWf csP e)
    (hmP : (CaCtxFullAt L ctx stP arP csP ⋆ CaFullArrayAt stP mBuf mEs ⋆
      CaFullAt stP acc accE ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆
      CaFullSlot detPtr ⋆ CaMatRaw stP matPtr ePtr n n es ⋆ R) mP)
    (hFail0 : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot detPtr ⋆
       CaMatRaw st' matPtr ePtr n n es ⋆ R) m' → Q (0#64, ()) m')
    (hJsw : ∀ (ns' : BitVec 64) (arSw : ArenaState) (mEsSw : List CaElemRef) (mSw : Mem 64),
      ns' = (if piv = col then negSign else negSign ^^^ 1#64) →
      mEsSw.length = n * n → arSw.Wf → arP.Extends arSw → (∀ e ∈ mEsSw, CaElemWf csP e) →
      (∀ r c, r < n → c < n →
        mEsSw.getD (r * n + c) (.rat 0) =
          if piv = col then mEs.getD (r * n + c) (.rat 0)
          else if col ≤ c ∧ r = col then mEs.getD (piv * n + c) (.rat 0)
          else if col ≤ c ∧ r = piv then mEs.getD (col * n + c) (.rat 0)
          else mEs.getD (r * n + c) (.rat 0)) →
      (CaCtxFullAt L ctx stP arSw csP ⋆ CaFullArrayAt stP mBuf mEsSw ⋆
       CaFullAt stP acc accE ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆
       CaFullSlot detPtr ⋆ CaMatRaw stP matPtr ePtr n n es ⋆ R) mSw → Jsw (ns', ()) mSw) :
    wp Γ Q X
      (.let_
        { code := .cmp .ne i64 .bool rfl, args :=
          (Arg.var (BitVec.ofNat 64 piv), Arg.var (BitVec.ofNat 64 col), ()) } fun p29 =>
      .jnz (Arg.var p29.1)
        (.group (sig := [[i64]]) (fun Js2 => Blocks.cons (fun p30 =>
          .let_
            { code := .cmp .ult i64 .bool rfl, args :=
              (Arg.var p30.1, Arg.var (BitVec.ofNat 64 n), ()) } fun p31 =>
          .jnz (Arg.var p31.1)
            (.call (as := [i64]) (bs := []) "ca_init" (Arg.var sw, ()) fun _ =>
             .let_
               { code := .mul i64, args :=
                 (Arg.var (BitVec.ofNat 64 col), Arg.var (BitVec.ofNat 64 n), ()) } fun p33 =>
             .let_ { code := .add i64, args := (Arg.var p33.1, Arg.var p30.1, ()) } fun p34 =>
             .let_ { code := .mul i64, args := (Arg.var p34.1, Arg.imm 144, ()) } fun p35 =>
             .let_ { code := .add i64, args := (Arg.var mBuf, Arg.var p35.1, ()) } fun p36 =>
             .call (as := [i64, i64, i64]) (bs := [i64]) "ca_set"
               (Arg.var ctx, Arg.var sw, Arg.var p36.1, ()) fun p37 =>
             .let_
               { code := .cmp .eq i64 .bool rfl, args := (Arg.var p37.1, Arg.imm 0, ()) } fun p38 =>
             .jnz (Arg.var p38.1) (.ret (Arg.imm 0, ()))
               (.let_
                 { code := .mul i64, args :=
                   (Arg.var (BitVec.ofNat 64 col), Arg.var (BitVec.ofNat 64 n), ()) } fun p39 =>
                .let_ { code := .add i64, args := (Arg.var p39.1, Arg.var p30.1, ()) } fun p40 =>
                .let_ { code := .mul i64, args := (Arg.var p40.1, Arg.imm 144, ()) } fun p41 =>
                .let_ { code := .add i64, args := (Arg.var mBuf, Arg.var p41.1, ()) } fun p42 =>
                .let_
                  { code := .mul i64, args :=
                    (Arg.var (BitVec.ofNat 64 piv), Arg.var (BitVec.ofNat 64 n), ()) } fun p43 =>
                .let_ { code := .add i64, args := (Arg.var p43.1, Arg.var p30.1, ()) } fun p44 =>
                .let_ { code := .mul i64, args := (Arg.var p44.1, Arg.imm 144, ()) } fun p45 =>
                .let_ { code := .add i64, args := (Arg.var mBuf, Arg.var p45.1, ()) } fun p46 =>
                .call (as := [i64, i64, i64]) (bs := [i64]) "ca_set"
                  (Arg.var ctx, Arg.var p42.1, Arg.var p46.1, ()) fun p47 =>
                .let_
                  { code := .cmp .eq i64 .bool rfl, args := (Arg.var p47.1, Arg.imm 0, ()) }
                    fun p48 =>
                .jnz (Arg.var p48.1) (.ret (Arg.imm 0, ()))
                  (.let_
                    { code := .mul i64, args :=
                      (Arg.var (BitVec.ofNat 64 piv), Arg.var (BitVec.ofNat 64 n), ()) } fun p49 =>
                   .let_ { code := .add i64, args := (Arg.var p49.1, Arg.var p30.1, ()) } fun p50 =>
                   .let_ { code := .mul i64, args := (Arg.var p50.1, Arg.imm 144, ()) } fun p51 =>
                   .let_ { code := .add i64, args := (Arg.var mBuf, Arg.var p51.1, ()) } fun p52 =>
                   .call (as := [i64, i64, i64]) (bs := [i64]) "ca_set"
                     (Arg.var ctx, Arg.var p52.1, Arg.var sw, ()) fun p =>
                   .let_
                     { code := .cmp .eq i64 .bool rfl, args := (Arg.var p.1, Arg.imm 0, ()) }
                       fun p =>
                   .jnz (Arg.var p.1) (.ret (Arg.imm 0, ()))
                     (.let_ { code := .add i64, args := (Arg.var p30.1, Arg.imm 1, ()) } fun p =>
                      .jump Js2.1 (Arg.var p.1, ())))))
            (.let_ { code := .xor i64, args := (Arg.var negSign, Arg.imm 1, ()) } fun p =>
             .jump Jsw (Arg.var p.1, ()))) Blocks.nil) fun Js2 =>
               .jump Js2.1 (Arg.var (BitVec.ofNat 64 col), ()))
        (.jump Jsw (Arg.var negSign, ()))) mP := by
  have hnNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  wp_unfold; fbranch hpivNe hpivEq
  · have hpivNeN : piv ≠ col := fun h => hpivNe (by rw [h])
    have hpivGt : col < piv := by omega
    let InvSw : Nat × ArenaState × List CaElemRef → Prop :=
      fun ⟨kk, arK, mEsK⟩ =>
        col ≤ kk ∧ kk ≤ n ∧ mEsK.length = n * n ∧ arK.Wf ∧ arP.Extends arK ∧
        (∀ e ∈ mEsK, CaElemWf csP e) ∧
        (∀ r c, r < n → c < n →
          mEsK.getD (r * n + c) (.rat 0) =
            if col ≤ c ∧ c < kk ∧ r = col then mEs.getD (piv * n + c) (.rat 0)
            else if col ≤ c ∧ c < kk ∧ r = piv then mEs.getD (col * n + c) (.rat 0)
            else mEs.getD (r * n + c) (.rat 0))
    let MemSw : Nat × ArenaState × List CaElemRef → Mem 64 → Prop :=
      fun ⟨_, arK, mEsK⟩ =>
        CaCtxFullAt L ctx stP arK csP ⋆ CaFullArrayAt stP mBuf mEsK ⋆
        CaFullAt stP acc accE ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆
        CaFullSlot detPtr ⋆ CaMatRaw stP matPtr ePtr n n es ⋆ R
    refine wp_while_record (α := Nat × ArenaState × List CaElemRef)
      (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => n - s.1) InvSw MemSw emp
      (fun Jk hJk => by
        wp_unfold
        refine hJk (col, arP, mEs) mP
          ⟨Nat.le_refl _, by omega, hmLen, hStepP.2.2.1, ArenaState.Extends.refl arP, hwfMP,
           fun r c _ _ => ?_⟩
          (by dsimp only [MemSw]; framecalc using hmP)
        have h1 : ¬(col ≤ c ∧ c < col ∧ r = col) := by omega
        have h2 : ¬(col ≤ c ∧ c < col ∧ r = piv) := by omega
        simp only [h1, h2, ↓reduceIte])
      (fun Jk ⟨kk, arK, mEsK⟩ mlK ⟨hckLe, hkkLe, hmKLen, harK, hExtPK, hwfMK, hSwInv⟩ hmlK ihK =>
        ?_)
    have hkkNat : (BitVec.ofNat 64 kk).toNat = kk := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [Blocks.get]; wp_unfold; fbranch hkkLt hkkGe
    · have hkkLtN : kk < n := by rw [hkkNat, hnNat] at hkkLt; exact hkkLt
      have hckIdx : col * n + kk < n * n := nat_row_col_lt hcolLtN hkkLtN
      have hpkIdx : piv * n + kk < n * n := nat_row_col_lt hpivLtN hkkLtN
      have hStepK := CaStep.trans hStepP (CaStep.of_arena hStepP.1 harK hExtPK)
      dsimp only [MemSw] at hmlK
      obtain ⟨ar1, har1, hExt1, hm1Hdr⟩ := caCtxFullAt_retire_slot harK
        (by framecalc using hmlK : (CaCtxFullAt L ctx stP arK csP ⋆ CaFullSlot sw ⋆ _) mlK)
      refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
      refine ⟨stP, _, hStepP.1, by framecalc using hm1Hdr, fun mI hmI => ?_⟩
      dsimp only; wp_unfold
      rw [caTail_bv64_mul_add_nat (by omega) hn (by omega),
        show BitVec.ofNat 64 (col * n + kk) * 144 =
          BitVec.ofNat 64 (144 * (col * n + kk)) from bv64_mul_144_eq _]
      have hmISl :=
        sep_mono (P' := CaFullSlot sw) (fun _ h => caFullAt_to_caFullSlot (caInitAt_to_rat0 h))
        (by framecalc using hmI : (CaInitAt stP sw ⋆ _) mI)
      have hS1Pre : (CaCtxFullAt L ctx stP ar1 csP ⋆
          CaUnaryPre L stP csP sw (mBuf + BitVec.ofNat 64 (144 * (col * n + kk)))
            (mEsK[col * n + kk]'(by omega))
            (CaFullArrayAt stP mBuf mEsK ⋆ CaFullAt stP acc accE ⋆ CaFullSlot fac ⋆
             CaFullSlot prod ⋆ CaFullSlot detPtr ⋆ CaMatRaw stP matPtr ePtr n n es ⋆ R)) mI := by
        obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
          (by framecalc using hmISl : (CaCtxFullAt L ctx stP ar1 csP ⋆ (CaFullSlot sw ⋆ _)) mI)
        exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
          caFullSlot_caReads_to_unaryPre (L := L) (st := stP) (cs := csP) (by framecalc using hB)
            (fun mR hR => caFullArrayAt_getElem_reads (by omega)
              (R := CaFullAt stP acc accE ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot detPtr ⋆
                CaMatRaw stP matPtr ePtr n n es ⋆ R) (by framecalc using hR))⟩
      refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stP, ar1, csP, mEsK[col * n + kk]'(by omega), _, hStepP.1, har1,
        hwfMK _ (List.getElem_mem (l := mEsK) (n := col * n + kk) (by omega)),
        hS1Pre, fun rc1 ar2 m2 hrc1 har2 hExt2 => ?_⟩
      dsimp only; refine ⟨fun h11 hm2 => ?_, fun h01 hm2 => ?_⟩
      · subst h11; fbranch hbad1 _hok1; · exact absurd hbad1 (by decide)
        wp_unfold
        rw [caTail_bv64_mul_add_nat (by omega) hn (by omega),
          caTail_bv64_mul_add_nat (by omega) hn (by omega),
          show BitVec.ofNat 64 (col * n + kk) * 144 =
            BitVec.ofNat 64 (144 * (col * n + kk)) from bv64_mul_144_eq _,
          show BitVec.ofNat 64 (piv * n + kk) * 144 =
            BitVec.ofNat 64 (144 * (piv * n + kk)) from bv64_mul_144_eq _]
        have hckLtPk : col * n + kk < piv * n + kk := by
          have : (col + 1) * n ≤ piv * n := Nat.mul_le_mul_right n (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        rw [caFullArrayAt_split_elem (by omega : col * n + kk < mEsK.length)] at hm2
        have hSl2 := sep_mono (P' := CaFullSlot (mBuf + BitVec.ofNat 64 (144 * (col * n + kk))))
          (fun _ h => caFullAt_to_caFullSlot h)
          (by framecalc using hm2 :
            (CaFullAt stP (mBuf + BitVec.ofNat 64 (144 * (col * n + kk))) _ ⋆ _) m2)
        have hS2Pre : (CaCtxFullAt L ctx stP ar2 csP ⋆
            CaUnaryPre L stP csP (mBuf + BitVec.ofNat 64 (144 * (col * n + kk)))
              (mBuf + BitVec.ofNat 64 (144 * (piv * n + kk))) (mEsK[piv * n + kk]'(by omega))
              (CaFullArrayAt stP mBuf (mEsK.take (col * n + kk)) ⋆
               CaFullArrayAt stP (mBuf + BitVec.ofNat 64 (144 * (col * n + kk + 1)))
                 (mEsK.drop (col * n + kk + 1)) ⋆
               CaFullAt stP sw (mEsK[col * n + kk]'(by omega)) ⋆ CaFullAt stP acc accE ⋆
               CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot detPtr ⋆
                 CaMatRaw stP matPtr ePtr n n es ⋆ R)) m2 := by
          obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
            (by framecalc using hSl2 : (CaCtxFullAt L ctx stP ar2 csP ⋆
              (CaFullSlot (mBuf + BitVec.ofNat 64 (144 * (col * n + kk))) ⋆ _)) m2)
          exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
            caFullSlot_caReads_to_unaryPre (L := L) (st := stP) (cs := csP) (by framecalc using hB)
              (fun mR hR => by
                have hDropIdx : piv * n + kk -
                  (col * n + kk + 1) < (mEsK.drop (col * n + kk + 1)).length := by
                  rw [List.length_drop]; omega
                have hRd := caFullArrayAt_getElem_reads hDropIdx (m := mR)
                  (R := CaFullArrayAt stP mBuf (mEsK.take (col * n + kk)) ⋆
                    CaFullAt stP sw (mEsK[col * n + kk]'(by omega)) ⋆ CaFullAt stP acc accE ⋆
                    CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot detPtr ⋆
                      CaMatRaw stP matPtr ePtr n n es ⋆ R)
                  (by framecalc using hR)
                rw [bv64_mul_144_add, show col * n + kk + 1 + (piv * n + kk - (col * n + kk + 1)) =
                  piv * n + kk by omega, List.getElem_drop] at hRd
                simpa only [show col * n + kk + 1 + (piv * n + kk - (col * n + kk + 1)) =
                  piv * n + kk by omega] using hRd)⟩
        refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
        refine ⟨L, stP, ar2, csP, mEsK[piv * n + kk]'(by omega), _, hStepP.1, har2,
          hwfMK _ (List.getElem_mem (l := mEsK) (n := piv * n + kk) (by omega)),
          hS2Pre, fun rc2 ar3 m3 hrc2 har3 hExt3 => ?_⟩
        dsimp only; refine ⟨fun h12 hm3 => ?_, fun h02 hm3 => ?_⟩
        · subst h12; fbranch hbad2 _hok2; · exact absurd hbad2 (by decide)
          wp_unfold
          rw [caTail_bv64_mul_add_nat (by omega) hn (by omega),
            show BitVec.ofNat 64 (piv * n + kk) * 144 =
              BitVec.ofNat 64 (144 * (piv * n + kk)) from bv64_mul_144_eq _]
          let mEs2 := mEsK.set (col * n + kk) (mEsK[piv * n + kk]'(by omega))
          have hm3Pack := caMatDet_set_elem_pack (m1 := m3) (PoolState.Extends.refl stP)
            (by omega : col * n + kk < mEsK.length) (by framecalc using hm3)
          rw [caFullArrayAt_split_elem (by simp [mEs2]; omega : piv * n + kk < mEs2.length)]
            at hm3Pack
          have hSl3 := sep_mono (P' := CaFullSlot (mBuf + BitVec.ofNat 64 (144 * (piv * n + kk))))
            (fun _ h => caFullAt_to_caFullSlot h)
            (by framecalc using hm3Pack :
              (CaFullAt stP (mBuf + BitVec.ofNat 64 (144 * (piv * n + kk))) _ ⋆ _) m3)
          have hS3Pre : (CaCtxFullAt L ctx stP ar3 csP ⋆
              CaUnaryPre L stP csP (mBuf + BitVec.ofNat 64 (144 * (piv * n + kk))) sw
                (mEsK[col * n + kk]'(by omega))
                (CaFullArrayAt stP mBuf (mEs2.take (piv * n + kk)) ⋆
                 CaFullArrayAt stP (mBuf + BitVec.ofNat 64 (144 * (piv * n + kk + 1)))
                   (mEs2.drop (piv * n + kk + 1)) ⋆
                 CaFullAt stP sw (mEsK[col * n + kk]'(by omega)) ⋆ CaFullAt stP acc accE ⋆
                 CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot detPtr ⋆
                   CaMatRaw stP matPtr ePtr n n es ⋆ R)) m3 := by
            obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
              (by framecalc using hSl3 : (CaCtxFullAt L ctx stP ar3 csP ⋆
                (CaFullSlot (mBuf + BitVec.ofNat 64 (144 * (piv * n + kk))) ⋆ _)) m3)
            exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
              caFullSlot_caReads_to_unaryPre (L := L) (st := stP) (cs := csP)
                (by framecalc using hB)
                (fun mR hR => caFullAt_to_caReads
                  (R := CaFullArrayAt stP mBuf (mEs2.take (piv * n + kk)) ⋆
                    CaFullArrayAt stP (mBuf + BitVec.ofNat 64 (144 * (piv * n + kk + 1)))
                      (mEs2.drop (piv * n + kk + 1)) ⋆
                    CaFullAt stP acc accE ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot detPtr ⋆
                    CaMatRaw stP matPtr ePtr n n es ⋆ R) (by framecalc using hR))⟩
          refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
          refine ⟨L, stP, ar3, csP, mEsK[col * n + kk]'(by omega), _, hStepP.1, har3,
            hwfMK _ (List.getElem_mem (l := mEsK) (n := col * n + kk) (by omega)),
            hS3Pre, fun rc3 ar4 m4 hrc3 har4 hExt4 => ?_⟩
          dsimp only; refine ⟨fun h13 hm4 => ?_, fun h03 hm4 => ?_⟩
          · subst h13; fbranch hbad3 _hok3; · exact absurd hbad3 (by decide)
            wp_unfold; rw [bv64_ofNat_add_one (by omega)]
            have hm4Pack := caMatDet_set_elem_pack (m1 := m4) (PoolState.Extends.refl stP)
              (by simp [mEs2]; omega : piv * n + kk < mEs2.length) (by framecalc using hm4)
            have hSwSl := sep_mono (P' := CaFullSlot sw) (fun _ h => caFullAt_to_caFullSlot h)
              (by framecalc using hm4Pack : (CaFullAt stP sw _ ⋆ _) m4)
            have hwf2 :=
              caMatDet_set_elem_wf (idx := col * n + kk) (CaCtxState.Extends.refl csP) hwfMK
              (hwfMK _ (List.getElem_mem (l := mEsK) (n := piv * n + kk) (by omega)))
            have hAEq : mEsK[col * n + kk]'(by omega) = mEs.getD (col * n + kk) (.rat 0) := by
              rw [← list_getD_lt_ca (by omega : col * n + kk < mEsK.length)]
              have h := hSwInv col kk hcolLtN hkkLtN
              simp only [Nat.lt_irrefl, false_and, and_false, ↓reduceIte] at h; exact h
            have hBEq : mEsK[piv * n + kk]'(by omega) = mEs.getD (piv * n + kk) (.rat 0) := by
              rw [← list_getD_lt_ca (by omega : piv * n + kk < mEsK.length)]
              have h := hSwInv piv kk hpivLtN hkkLtN
              simp only [Nat.lt_irrefl, false_and, and_false, ↓reduceIte] at h; exact h
            refine ihK (kk + 1, ar4, mEs2.set (piv * n + kk) (mEsK[col * n + kk]'(by omega))) m4
              (by omega)
              ⟨by omega, by omega, by simp [mEs2, hmKLen], har4,
               ArenaState.Extends.trans hExtPK (ArenaState.Extends.trans hExt1
                 (ArenaState.Extends.trans hExt2 (ArenaState.Extends.trans hExt3 hExt4))),
               caMatDet_set_elem_wf (CaCtxState.Extends.refl csP) hwf2
                 (hwfMK _ (List.getElem_mem (l := mEsK) (n := col * n + kk) (by omega))), ?_⟩
              (by dsimp only [MemSw]; framecalc using hSwSl)
            intro r c hr hc
            rw [list_getD_set_ca mEs2 (piv * n + kk) (r * n + c) _ (by simp [mEs2]; omega),
              list_getD_set_ca mEsK (col * n + kk) (r * n + c) _ (by omega)]
            by_cases hB : r = piv ∧ c = kk
            · rcases hB with ⟨hrP, hcK⟩; subst r; subst c
              have hlt : kk < kk + 1 := Nat.lt_succ_self _
              simp only [hAEq, hpivNeN, hckLe, hlt, and_false, and_self, ↓reduceIte]
            · have hneB : r * n + c ≠ piv * n + kk := fun heq => hB (nat_row_col_inj hc hkkLtN heq)
              simp only [hneB, ↓reduceIte]
              by_cases hA : r = col ∧ c = kk
              · rcases hA with ⟨hrC, hcK⟩; subst r; subst c
                have hlt : kk < kk + 1 := Nat.lt_succ_self _
                simp only [hBEq, hckLe, hlt, and_self, ↓reduceIte]
              · have hneA : r * n + c ≠ col * n + kk := fun heq =>
                  hA (nat_row_col_inj hc hkkLtN heq)
                simp only [hneA, ↓reduceIte]
                rw [hSwInv r c hr hc]
                have hiff1 : (col ≤ c ∧ c < kk ∧ r = col) ↔ (col ≤ c ∧ c < kk + 1 ∧ r = col) :=
                  ⟨fun h => ⟨h.1, by omega, h.2.2⟩,
                   fun h => ⟨h.1, by have : c ≠ kk := fun he => hA ⟨h.2.2, he⟩; omega, h.2.2⟩⟩
                have hiff2 : (col ≤ c ∧ c < kk ∧ r = piv) ↔ (col ≤ c ∧ c < kk + 1 ∧ r = piv) :=
                  ⟨fun h => ⟨h.1, by omega, h.2.2⟩,
                   fun h => ⟨h.1, by have : c ≠ kk := fun he => hB ⟨h.2.2, he⟩; omega, h.2.2⟩⟩
                simp only [hiff1, hiff2]
          · subst h03; fbranch _hok3 hbad3
            · wp_unfold
              exact hFail0 stP ar4 csP _ m4 (CaStep.trans hStepK (CaStep.of_arena hStepP.1 har4
                (ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hExt2
                  (ArenaState.Extends.trans hExt3 hExt4))))) (by framecalc using hm4)
            · exact absurd rfl hbad3
        · subst h02; fbranch _hok2 hbad2
          · wp_unfold
            exact hFail0 stP ar3 csP _ m3 (CaStep.trans hStepK (CaStep.of_arena hStepP.1 har3
              (ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hExt2 hExt3))))
                (by framecalc using hm3)
          · exact absurd rfl hbad2
      · subst h01; fbranch _hok1 hbad1
        · wp_unfold
          exact hFail0 stP ar2 csP _ m2 (CaStep.trans hStepK (CaStep.of_arena hStepP.1 har2
            (ArenaState.Extends.trans hExt1 hExt2))) (by framecalc using hm2)
        · exact absurd rfl hbad1
    · have hkkEq : kk = n := by rw [hkkNat, hnNat] at hkkGe; omega
      subst kk
      exact hJsw (negSign ^^^ 1#64) arK mEsK mlK (by simp [hpivNeN]) hmKLen harK hExtPK hwfMK
        (fun r c hr hc => by simpa [hpivNeN, hc] using hSwInv r c hr hc)
        (by dsimp only [MemSw] at hmlK; framecalc using hmlK)
  · have hpivEqN : piv = col := by
      have := congrArg BitVec.toNat hpivEq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at this
      exact this
    exact hJsw negSign arP mEs mP (by simp [hpivEqN]) hmLen hStepP.2.2.1
      (ArenaState.Extends.refl arP) hwfMP (fun r c _ _ => by simp [hpivEqN]) hmP

/-- Pivot search loop `while (row < n)` tracking `has_unk` and certifying non-zero / all-zero. -/
private theorem caMatDet_find_pivot_wp (Γ : Env)
    (hIsZero : Γ.Has "ca_check_is_zero" caCheckIsZeroFullSpec)
    {L : CaCtxLayout} {ctx detPtr matPtr ePtr mBuf acc fac prod sw : BitVec 64}
    {st stc : PoolState} {ar arc : ArenaState} {cs csc : CaCtxState}
    {n col : Nat} {es mEs : List CaElemRef} {accE : CaElemRef}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {Jbrk : Cont [i64, i64, i64]} {mlC : Mem 64}
    (hn : n < 2 ^ 16) (hcolLtN : col < n) (hmLen : mEs.length = n * n)
    (hLN : cs.LogNonzero) (hStepC : CaStep st stc ar arc cs csc)
    (hwfM : ∀ e ∈ mEs, CaElemWf csc e)
    (hmlC : (CaCtxFullAt L ctx stc arc csc ⋆ CaFullArrayAt stc mBuf mEs ⋆
      CaFullAt stc acc accE ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆
      CaFullSlot detPtr ⋆ CaMatRaw stc matPtr ePtr n n es ⋆ R) mlC)
    (hJbrk : ∀ (piv : Nat) (hasUnk : BitVec 64) (row : Nat) (stP : PoolState)
      (arP : ArenaState) (csP : CaCtxState) (mP : Mem 64),
      piv ≤ n →
      (piv < n → col ≤ piv ∧ ∃ z, caDen csP.toRef (mEs.getD (piv * n + col) (.rat 0)) = some z ∧
        z ≠ (0, 0)) →
      (piv = n → hasUnk = 0#64 → ∀ r, col ≤ r → r < n →
        caDen csP.toRef (mEs.getD (r * n + col) (.rat 0)) = some (0, 0)) →
      CaStep st stP ar arP cs csP → csc.Extends csP → stc.Extends stP →
      (CaCtxFullAt L ctx stP arP csP ⋆ CaFullArrayAt stP mBuf mEs ⋆
       CaFullAt stP acc accE ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆
       CaFullSlot detPtr ⋆ CaMatRaw stP matPtr ePtr n n es ⋆ R) mP →
      Jbrk (BitVec.ofNat 64 piv, hasUnk, BitVec.ofNat 64 row, ()) mP) :
    wp Γ Q X
      (.group (sig := [[i64, i64]]) (fun Js1 => Blocks.cons (fun p27 =>
        .let_
          { code := .cmp .ult i64 .bool rfl,
            args := (Arg.var p27.2.1, Arg.var (BitVec.ofNat 64 n), ()) } fun p28 =>
        .jnz (Arg.var p28.1)
          (.let_
             { code := .mul i64,
               args := (Arg.var p27.2.1, Arg.var (BitVec.ofNat 64 n), ()) } fun p29 =>
           .let_
             { code := .add i64,
               args := (Arg.var p29.1, Arg.var (BitVec.ofNat 64 col), ()) } fun p30 =>
           .let_ { code := .mul i64, args := (Arg.var p30.1, Arg.imm 144, ()) } fun p31 =>
           .let_ { code := .add i64, args := (Arg.var mBuf, Arg.var p31.1, ()) } fun p32 =>
           .call (as := [i64, i64]) (bs := [i64]) "ca_check_is_zero"
             (Arg.var ctx, Arg.var p32.1, ()) fun p =>
           .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p.1, Arg.imm 1, ()) }
             fun p33 =>
           .jnz (Arg.var p33.1)
             (.jump Jbrk (Arg.var p27.2.1, Arg.var p27.1, Arg.var p27.2.1, ()))
             (.group (sig := [[i64]]) (fun _Js => Blocks.cons (fun p =>
               .let_ { code := .add i64, args := (Arg.var p27.2.1, Arg.imm 1, ()) } fun p34 =>
               .jump Js1.1 (Arg.var p.1, Arg.var p34.1, ())) Blocks.nil) fun Js =>
              .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p.1, Arg.imm 2, ()) }
                fun p =>
              .jnz (Arg.var p.1)
                (.jump Js.1 (Arg.imm 1, ()))
                (.jump Js.1 (Arg.var p27.1, ()))))
          (.jump Jbrk (Arg.var (BitVec.ofNat 64 n), Arg.var p27.1, Arg.var p27.2.1, ())))
        Blocks.nil) fun Js1 =>
        .jump Js1.1 (Arg.imm 0, Arg.var (BitVec.ofNat 64 col), ())) mlC := by
  have hnNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let InvPiv : BitVec 64 × Nat × PoolState × ArenaState × CaCtxState → Prop :=
    fun ⟨hasUnk, row, stR, arR, csR⟩ =>
      col ≤ row ∧ row ≤ n ∧ CaStep st stR ar arR cs csR ∧
      csc.Extends csR ∧ stc.Extends stR ∧
      (hasUnk = 0#64 → ∀ r, col ≤ r → r < row →
        caDen csR.toRef (mEs.getD (r * n + col) (.rat 0)) = some (0, 0))
  let MemPiv : BitVec 64 × Nat × PoolState × ArenaState × CaCtxState → Mem 64 → Prop :=
    fun ⟨_, _, stR, arR, csR⟩ =>
      CaCtxFullAt L ctx stR arR csR ⋆ CaFullArrayAt stR mBuf mEs ⋆
      CaFullAt stR acc accE ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆
      CaFullSlot detPtr ⋆ CaMatRaw stR matPtr ePtr n n es ⋆ R
  refine wp_while_record (α := BitVec 64 × Nat × PoolState × ArenaState × CaCtxState)
    (proj := fun s => (s.1, BitVec.ofNat 64 s.2.1, ())) (μ := fun s => n - s.2.1)
    InvPiv MemPiv emp
    (fun Jp hJp => by
      wp_unfold
      exact hJp (0#64, col, stc, arc, csc) mlC
        ⟨Nat.le_refl _, by omega, hStepC, CaCtxState.Extends.refl csc,
         PoolState.Extends.refl stc, fun _ _ h1 h2 => by omega⟩
        (by dsimp only [MemPiv]; framecalc using hmlC))
    (fun Jp ⟨hasUnk, row, stR, arR, csR⟩ mlR
      ⟨hcolLeR, hrowLe, hStepR, hcsCR, hstCR, hAllZ⟩ hmlR ihP => ?_)
  have hrowNat : (BitVec.ofNat 64 row).toNat = row := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [Blocks.get]; wp_unfold; fbranch hrowLt hrowGe
  · have hrowLtN : row < n := by rw [hrowNat, hnNat] at hrowLt; exact hrowLt
    have hrcIdx : row * n + col < n * n := nat_row_col_lt hrowLtN hcolLtN
    rw [caTail_bv64_mul_add_nat (by omega) hn (by omega),
      show BitVec.ofNat 64 (row * n + col) * 144 =
        BitVec.ofNat 64 (144 * (row * n + col)) from bv64_mul_144_eq _]
    dsimp only [MemPiv] at hmlR
    have hcsRWf : csR.Wf L := caMatDet_ctxWf (m := mlR) (by framecalc using hmlR)
    have hRdPre : (CaCtxFullAt L ctx stR arR csR ⋆
        CaReadPre L stR csR (mBuf + BitVec.ofNat 64 (144 * (row * n + col)))
          (mEs[row * n + col]'(by omega))
          (CaFullArrayAt stR mBuf mEs ⋆ CaFullAt stR acc accE ⋆ CaFullSlot fac ⋆
           CaFullSlot prod ⋆ CaFullSlot sw ⋆ CaFullSlot detPtr ⋆
             CaMatRaw stR matPtr ePtr n n es ⋆ R)) mlR := by
      obtain ⟨mCtx, mO, hu, hd, hCtx, hO⟩ := sep_iff.mp
        (by framecalc using hmlR : (CaCtxFullAt L ctx stR arR csR ⋆ _) mlR)
      exact sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx,
        ⟨Or.inl (caFullArrayAt_getElem_reads (by omega) (by framecalc using hO)), by
            framecalc using hO⟩⟩
    refine wp_call_spec hIsZero ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stR, arR, csR, mEs[row * n + col]'(by omega), _, hStepR.1, hStepR.2.2.1,
      caElemWf_mono_ctx hcsCR
        (hwfM _ (List.getElem_mem (l := mEs) (n := row * n + col) (by omega))),
      hStepR.2.2.2.2.2.2 hLN, hRdPre, fun rcZ stZ arZ csZ mZ hrcZ hStepZ hSound hmZ => ?_⟩
    dsimp only
    have hmZ' : (MemPiv (hasUnk, row, stZ, arZ, csZ) ⋆ emp) mZ := by
      have h1 := caMatDet_mono_arr_mat (m := mZ) hStepZ.2.1 (by framecalc using hmZ)
      have h2 := sep_mono (P' := CaFullAt stZ acc accE)
        (fun _ h => CaFullAt.mono hStepZ.2.1 h)
        (by framecalc using h1 : (CaFullAt stR acc accE ⋆ _) mZ)
      dsimp only [MemPiv]; framecalc using h2
    fbranch hFound hNext
    · rw [hFound] at hSound
      obtain ⟨zPiv, hzPiv, hzNe⟩ := hSound.2 rfl
      refine hJbrk row hasUnk row stZ arZ csZ mZ (by omega)
        (fun _ => ⟨hcolLeR, zPiv, by rw [list_getD_lt_ca (by omega)]; exact hzPiv, hzNe⟩)
        (fun h => by omega) (CaStep.trans hStepR hStepZ)
        (CaCtxState.Extends.trans hcsCR hStepZ.2.2.2.2.1)
        (PoolState.Extends.trans hstCR hStepZ.2.1)
        (by dsimp only [MemPiv] at hmZ'; framecalc using hmZ')
    · refine wp_join_state_pure (α := BitVec 64) (proj := fun hu => (hu, ()))
        (fun hu => hu = 0#64 → ∀ r, col ≤ r → r < row + 1 →
          caDen csZ.toRef (mEs.getD (r * n + col) (.rat 0)) = some (0, 0))
        (fun _ hu' hAllZ' => by
          simp only [Blocks.get]; wp_unfold; rw [bv64_ofNat_add_one (by omega)]
          exact ihP (hu', row + 1, stZ, arZ, csZ) mZ (by dsimp only; omega)
            ⟨by omega, by omega, CaStep.trans hStepR hStepZ,
             CaCtxState.Extends.trans hcsCR hStepZ.2.2.2.2.1,
             PoolState.Extends.trans hstCR hStepZ.2.1, hAllZ'⟩ hmZ')
        (fun Jhu hJhu => ?_)
      wp_unfold; fbranch hUnk hNotUnk
      · exact hJhu 1#64 (fun h => absurd h (by decide))
      · have hrc0 : rcZ = 0#64 := by
          rcases hrcZ with h | h | h
          · exact h
          · exact absurd h hNext
          · exact absurd h hNotUnk
        rw [hrc0] at hSound
        have hzRow : caDen csZ.toRef (mEs.getD (row * n + col) (.rat 0)) = some (0, 0) := by
          rw [list_getD_lt_ca (by omega)]; exact hSound.1 rfl
        refine hJhu hasUnk fun hhu0 r hcr hrl => ?_
        by_cases hrr : r = row
        · subst hrr; exact hzRow
        · exact caDen_mono_ctx hcsRWf hStepZ.2.2.2.2.1 (hAllZ hhu0 r hcr (by omega))
  · have hrowEq : row = n := by rw [hrowNat, hnNat] at hrowGe; omega
    subst row
    exact hJbrk n hasUnk n stR arR csR mlR (Nat.le_refl _) (fun h => absurd h (Nat.lt_irrefl _))
      (fun _ => hAllZ) hStepR hcsCR hstCR (by dsimp only [MemPiv] at hmlR; framecalc using hmlR)

/-- Final sign negation and copy-out (`col = n`) at the end of `ca_mat_det`. -/
private theorem caMatDet_finish_wp (Γ : Env)
    (hSet : Γ.Has "ca_set" caSetFullSpec) (hNeg : Γ.Has "ca_neg" caNegFullSpec)
    {L : CaCtxLayout} {ctx detPtr matPtr ePtr mBuf acc fac prod sw negSign : BitVec 64}
    {st stc : PoolState} {ar arc : ArenaState} {cs csc : CaCtxState}
    {n : Nat} {es mEs : List CaElemRef} {accE : CaElemRef} {origA : Nat → Nat → CComplex}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mlC : Mem 64}
    (hStepC : CaStep st stc ar arc cs csc) (hwfAcc : CaElemWf csc accE)
    (hns : negSign = 0#64 ∨ negSign = 1#64)
    (hAccEq : CaAllFin cs es → ∃ zAcc : CComplex, caDen csc.toRef accE = some zAcc ∧
      detC n origA = if negSign = 1#64 then -zAcc else zAcc)
    (hmlC : (CaCtxFullAt L ctx stc arc csc ⋆ CaFullArrayAt stc mBuf mEs ⋆
      CaFullAt stc acc accE ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆
      CaFullSlot detPtr ⋆ CaMatRaw stc matPtr ePtr n n es ⋆ R) mlC)
    (hWin : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      (CaAllFin cs es → caDen cs'.toRef xr = some (detC n origA)) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' detPtr xr ⋆
       CaMatRaw st' matPtr ePtr n n es ⋆ R) m' → Q (1#64, ()) m')
    (hFail0 : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot detPtr ⋆
       CaMatRaw st' matPtr ePtr n n es ⋆ R) m' → Q (0#64, ()) m') :
    wp Γ Q X
      (.group (sig := [[]]) (fun _Js => Blocks.cons (fun _ =>
        .call (as := [i64, i64, i64]) (bs := [i64]) "ca_set"
          (Arg.var ctx, Arg.var detPtr, Arg.var acc, ()) fun p =>
        .ret (Arg.var p.1, ())) Blocks.nil) fun Js =>
       .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var negSign, Arg.imm 0, ()) }
         fun p27 =>
       .jnz (Arg.var p27.1)
         (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_neg"
            (Arg.var ctx, Arg.var acc, Arg.var acc, ()) fun p =>
          .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p.1, Arg.imm 0, ()) } fun p =>
          .jnz (Arg.var p.1) (.ret (Arg.imm 0, ())) (.jump Js.1 ()))
         (.jump Js.1 ())) mlC := by
  refine wp_join0 (fun mF => ∃ stF arF csF accF,
      CaStep st stF ar arF cs csF ∧ CaElemWf csF accF ∧
      (CaAllFin cs es → caDen csF.toRef accF = some (detC n origA)) ∧
      (CaCtxFullAt L ctx stF arF csF ⋆ CaFullArrayAt stF mBuf mEs ⋆
       CaFullAt stF acc accF ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆
       CaFullSlot detPtr ⋆ CaMatRaw stF matPtr ePtr n n es ⋆ R) mF)
    (fun _ mF ⟨stF, arF, csF, accF, hStepF, hwfAccF, hDenF, hmF⟩ => by
      simp only [Blocks.get]
      have hUp := caMatDet_unaryPre_dst (m := mF)
        (F := CaFullArrayAt stF mBuf mEs ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆
          CaFullSlot sw ⋆ CaMatRaw stF matPtr ePtr n n es ⋆ R) (by framecalc using hmF)
      refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stF, arF, csF, accF, _, hStepF.1, hStepF.2.2.1, hwfAccF, hUp,
        fun rcS arS mS hrcS harS hExtS => ?_⟩
      dsimp only; refine ⟨fun h1S hmS => ?_, fun h0S hmS => ?_⟩
      · subst h1S; wp_unfold
        exact hWin stF arS csF accF _ mS
          (CaStep.trans hStepF (CaStep.of_arena hStepF.1 harS hExtS))
          hwfAccF hDenF (by framecalc using hmS)
      · subst h0S; wp_unfold
        exact hFail0 stF arS csF _ mS
          (CaStep.trans hStepF (CaStep.of_arena hStepF.1 harS hExtS))
          (by framecalc using hmS))
    (fun Jneg hJneg => ?_)
  wp_unfold; fbranch hNegNz hNeg0
  · have hns1 : negSign = 1#64 := by
      rcases hns with h | h
      · exact absurd h hNegNz
      · exact h
    have hNegPre := caMatDet_unaryPre_self (m := mlC)
      (F := CaFullArrayAt stc mBuf mEs ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆
        CaFullSlot sw ⋆ CaFullSlot detPtr ⋆ CaMatRaw stc matPtr ePtr n n es ⋆ R)
      (by framecalc using hmlC)
    refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stc, arc, csc, accE, _, hStepC.1, hStepC.2.2.1, hwfAcc, hNegPre,
      fun rcN stN arN csN accN mN hrcN hStepN => ?_⟩
    dsimp only; refine ⟨fun h1N hwfN _ hNegDen _ hmN => ?_, fun h0N hmN => ?_⟩
    · subst h1N; fbranch hbadN _hokN; · exact absurd hbadN (by decide)
      have h2 := caMatDet_mono_arr_mat (m := mN) hStepN.2.1 (by framecalc using hmN)
      exact hJneg mN ⟨stN, arN, csN, accN, CaStep.trans hStepC hStepN, hwfN,
        fun hFin => by
          obtain ⟨zAcc, hzAcc, hDetEq⟩ := hAccEq hFin
          simp only [hns1, ↓reduceIte] at hDetEq
          rw [hDetEq]
          exact hNegDen zAcc hzAcc trivial,
        by framecalc using h2⟩
    · subst h0N; fbranch _hokN hbadN
      · wp_unfold
        have hM := sep_mono (P' := CaMatRaw stN matPtr ePtr n n es)
          (fun _ h => CaMatRaw.mono hStepN.2.1 h)
          (by framecalc using hmN : (CaMatRaw stc matPtr ePtr n n es ⋆ _) mN)
        exact hFail0 stN arN csN _ mN (CaStep.trans hStepC hStepN) (by framecalc using hM)
      · exact absurd rfl hbadN
  · exact hJneg mlC ⟨stc, arc, csc, accE, hStepC, hwfAcc,
      fun hFin => by
        obtain ⟨zAcc, hzAcc, hDetEq⟩ := hAccEq hFin
        rw [hNeg0] at hDetEq
        simp only [show (0 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hDetEq
        rwa [hDetEq],
      hmlC⟩

/-! ## 4. Main Soundness Theorem (`ca_mat_det_wp`) -/

/-- Main theorem: `ca_mat_det_wp` (Fn 105). -/
theorem ca_mat_det_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hZero : Γ.Has "ca_zero" caZeroFullSpec)
    (hOne : Γ.Has "ca_one" caOneFullSpec)
    (hSet : Γ.Has "ca_set" caSetFullSpec)
    (hSetQ : Γ.Has "ca_set_fmpq" caSetFmpqFullSpec)
    (hNeg : Γ.Has "ca_neg" caNegFullSpec)
    (hSub : Γ.Has "ca_sub" caSubFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hDiv : Γ.Has "ca_div" caDivFullSpec)
    (hIsZero : Γ.Has "ca_check_is_zero" caCheckIsZeroFullSpec)
    (hIsFmpq : Γ.Has "ca_mat_is_fmpq" caMatIsFmpqFullSpec)
    (hToQ : Γ.Has "ca_mat_to_fmpq_mat" caMatToFmpqMatFullSpec)
    (hQDet : Γ.Has "fmpq_mat_det" fmpqMatDetCtxSpec) :
    ∀ xs m Q X, caMatDetFullSpec xs m Q X → Func.wp Γ ca_mat_det.body xs m Q X := by
  rintro ⟨ctx, detPtr, matPtr, ⟨⟩⟩ m Q X
    ⟨L, st, ar, cs, n, es, R, hst, har, hLN, hwfEs, hm, hQ⟩
  have hcsWf : cs.Wf L := caMatDet_ctxWf (m := m) (by framecalc using hm)
  obtain ⟨ePtr, hlen, hn, _, hmRaw⟩ := caMatFullAt_to_raw
    (by framecalc using hm : (CaMatFullAt st matPtr n n es ⋆
      (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot detPtr ⋆ R)) m)
  have hnnLt : n * n < 2 ^ 32 := caTail_nat_mul_lt_pow32 hn hn
  have hnNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnnNat : (BitVec.ofNat 64 (n * n)).toNat = n * n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let origA : Nat → Nat → CComplex := fun i j => caVal cs (es.getD (i * n + j) (.rat 0))
  have hFail0 : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot detPtr ⋆
       CaMatRaw st' matPtr ePtr n n es ⋆ R) m' → Q (0#64, ()) m' :=
    fun st' ar' cs' P m' hSt' hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1
        (by framecalc using hm')
      have hMF := caMatRaw_to_full (m := m') hlen hn hn
        (by framecalc using hmF : (CaMatRaw st' matPtr ePtr n n es ⋆
          (CaCtxFullAt L ctx st' arF cs' ⋆ CaFullSlot detPtr ⋆ R)) m')
      exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl (by framecalc using hMF)
  dsimp only [Func.wp, ca_mat_det, ca_mat_det_body]
  wp_unfold
  refine ⟨BitVec.ofNat 64 n, caMatRaw_load_r _ _ _ _ _ _ hmRaw,
    BitVec.ofNat 64 n, caMatRaw_load_c _ _ _ _ _ _ hmRaw, ?_⟩
  fbranch hbad _hok; · exact absurd rfl hbad
  refine ⟨BitVec.ofNat 64 n, caMatRaw_load_r _ _ _ _ _ _ hmRaw, ?_⟩
  fbranch hn0 hnNz
  · have hnEq0 : n = 0 := by have := congrArg BitVec.toNat hn0; rwa [hnNat] at this
    subst n
    refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st, ar, cs, CaMatRaw st matPtr ePtr 0 0 es ⋆ R, hst, har,
      by framecalc using hmRaw, fun ar1 m1 har1 hExt1 hm1 => ?_⟩
    dsimp only; wp_unfold
    have hMF := caMatRaw_to_full (m := m1) hlen hn hn
      (by framecalc using hm1 : (CaMatRaw st matPtr ePtr 0 0 es ⋆
        (CaCtxFullAt L ctx st ar1 cs ⋆ CaFullAt st detPtr (.rat 1) ⋆ R)) m1)
    exact (hQ 1#64 st ar1 cs (.rat 1) m1 (Or.inr rfl) (CaStep.of_arena hst har1 hExt1)).1 rfl
      trivial (fun _ => by simp [caDen, CReal.ofRat_one, caMatDetC])
      (fun _ => by rw [qMatDet_zero]; simp [caDen])
      (fun _ => by simp [caDen, CReal.ofRat_one]) (fun h => by omega) (by framecalc using hMF)
  · fbranch hn1 hnNe1
    · have hnEq1 : n = 1 := by
        have := congrArg BitVec.toNat hn1
        rwa [hnNat, show (1 : BitVec 64).toNat = 1 from rfl] at this
      subst n
      refine ⟨ePtr, caMatRaw_load_entries _ _ _ _ _ _ hmRaw, ?_⟩
      rw [show ePtr + (0 : BitVec 64) * 144 = ePtr by bv_normalize]
      have hUp := caMatDet_unaryPre_mat (m := m) (i := 0) (by omega : 0 < es.length) (F := R)
        (by framecalc using hmRaw)
      rw [Nat.mul_zero, BitVec.add_zero] at hUp
      refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st, ar, cs, es[0]'(by omega), _, hst, har,
        hwfEs _ (List.getElem_mem (l := es) (n := 0) (by omega)), hUp,
        fun rcS arS mS hrcS harS hExtS => ?_⟩
      dsimp only; refine ⟨fun h1S hmS => ?_, fun h0S hmS => ?_⟩
      · subst h1S; wp_unfold
        have hMF := caMatRaw_to_full (m := mS) hlen hn hn
          (by framecalc using hmS : (CaMatRaw st matPtr ePtr 1 1 es ⋆
            (CaCtxFullAt L ctx st arS cs ⋆ CaFullAt st detPtr (es[0]'(by omega)) ⋆ R)) mS)
        refine (hQ 1#64 st arS cs (es[0]'(by omega)) mS (Or.inr rfl)
          (CaStep.of_arena hst harS hExtS)).1 rfl
          (hwfEs _ (List.getElem_mem (l := es) (n := 0) (by omega)))
          (fun hFin => ?_) (fun hAllR => ?_) (fun h => by omega) (fun _ z hz => ?_)
          (by framecalc using hMF)
        · rw [caMatDetC_one, Nat.zero_mul, Nat.add_zero]
          have h0 := caAllFin_getD hFin (k := 0) (by omega)
          rw [list_getD_lt_ca (by omega : 0 < es.length)] at h0 ⊢
          exact h0
        · cases es with
          | nil => simp at hlen
          | cons e0 et =>
            have het : et = [] := by simp at hlen; exact hlen
            subst het; simp only [caListAllRat, List.all_cons, List.all_nil, Bool.and_true] at hAllR
            cases e0 with
            | rat q => rw [qMatDet_one_rat]; rfl
            | nf _ _ | mpolyQ _ _ _ | special _ => simp at hAllR
        · rwa [list_getD_lt_ca (by omega : 0 < es.length)] at hz
      · subst h0S; wp_unfold
        exact hFail0 st arS cs emp mS (CaStep.of_arena hst harS hExtS) (by framecalc using hmS)
    · have hnGe2 : 2 ≤ n := by
        have h0 : n ≠ 0 := fun h => hnNz (by rw [h]; rfl)
        have h1 : n ≠ 1 := fun h => hnNe1 (by rw [h]; rfl)
        omega
      have hCtx0 : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot detPtr ⋆
          CaMatRaw st matPtr ePtr n n es ⋆ R) m := by framecalc using hmRaw
      refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hCtx0),
        L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hCtx0), ?_⟩
      have hMatM : (CaMatFullAt st matPtr n n es ⋆
          (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot detPtr ⋆ R)) m :=
        caMatRaw_to_full (m := m) hlen hn hn (by framecalc using hCtx0)
      refine wp_call_spec hIsFmpq ?_; dsimp only [vals, Arg.val]
      refine ⟨st, n, n, es, CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot detPtr ⋆ R,
        hst, fun e he => by
          have h := caTail_elemWf_to_isFmpq_bound hcsWf e (hwfEs e he)
          cases e <;> exact h, hMatM, ?_⟩
      dsimp only; wp_unfold; fbranch hFmpqNz hFmpq0
      · have hAllRat : caListAllRat es = true := by
          cases h : caListAllRat es <;> simp_all
        exact caMatDet_fast_rat_wp Γ hAlloc hToQ hQDet hSetQ hst har hnGe2 hlen hAllRat hMatM hQ
      · have hNotRat : caListAllRat es = false := by
          cases h : caListAllRat es <;> simp_all
        have hWin : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
            (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
            (CaAllFin cs es → caDen cs'.toRef xr = some (detC n origA)) →
            (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' detPtr xr ⋆
             CaMatRaw st' matPtr ePtr n n es ⋆ R) m' → Q (1#64, ()) m' :=
          fun st' ar' cs' xr P m' hSt' hwfX hDetX hm' => by
            obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1
              (by framecalc using hm')
            have hMF := caMatRaw_to_full (m := m') hlen hn hn
              (by framecalc using hmF : (CaMatRaw st' matPtr ePtr n n es ⋆
                (CaCtxFullAt L ctx st' arF cs' ⋆ CaFullAt st' detPtr xr ⋆ R)) m')
            exact (hQ 1#64 st' arF cs' xr m' (Or.inr rfl)
              (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).1 rfl hwfX
              (fun hFin => by rw [caMatDetC_eq_detC]; exact hDetX hFin)
              (fun h => by rw [hNotRat] at h; cases h) (fun h => by omega) (fun h => by omega)
              (by framecalc using hMF)
        rw [caTail_bv64_mul_nat hn hn, show BitVec.ofNat 64 (n * n) * 144 =
          BitVec.ofNat 64 (144 * (n * n)) from bv64_mul_144_eq _]
        have halM : ((if (BitVec.ofNat 64 (144 * (n * n))).toNat = 0 then 8
            else (BitVec.ofNat 64 (144 * (n * n))).toNat) + 7) / 8 * 8 = 144 * (n * n) := by
          have hpos : 0 < n * n := Nat.mul_pos (by omega) (by omega)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; split <;> omega
        refine wp_ca_arena_alloc_opt (al := 144 * (n * n)) hAlloc har rfl
          (BitVec.ofNat 64 (144 * (n * n))) rfl halM (by framecalc using hCtx0)
          (fun mBuf ar1 m1 har1 hExt1 hm1 => ?_)
        refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
          (by framecalc using hm1) (fun acc ar2 m2 har2 hExt2 hm2 => ?_)
        refine wp_ca_arena_alloc_opt (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
          (by framecalc using hm2) (fun fac ar3 m3 har3 hExt3 hm3 => ?_)
        refine wp_ca_arena_alloc_opt (al := 144) hAlloc har3 rfl 144#64 rfl (by decide)
          (by framecalc using hm3) (fun prod ar4 m4 har4 hExt4 hm4 => ?_)
        refine wp_ca_arena_alloc_opt (al := 144) hAlloc har4 rfl 144#64 rfl (by decide)
          (by framecalc using hm4) (fun sw ar5 m5 har5 hExt5 hm5 => ?_)
        have hExt05 := ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hExt2
          (ArenaState.Extends.trans hExt3 (ArenaState.Extends.trans hExt4 hExt5)))
        have hFailA : Q (0#64, ()) m5 :=
          hFail0 st ar5 cs _ m5 (CaStep.of_arena hst har5 hExt05) (by framecalc using hm5)
        fbranch hm0 hmNz; · exact hFailA
        fbranch ha0 haNz; · exact hFailA
        fbranch hf0 hfNz; · exact hFailA
        fbranch hp0 hpNz; · exact hFailA
        fbranch hs0 hsNz; · exact hFailA
        simp only [show mBuf ≠ 0#64 from hmNz, show acc ≠ 0#64 from haNz,
          show fac ≠ 0#64 from hfNz, show prod ≠ 0#64 from hpNz, show sw ≠ 0#64 from hsNz,
          ↓reduceIte] at hm5
        have hm5Sl := caMatDet_alloc4_slots (m := m5) (by framecalc using hm5)
        let InvCp : Nat × ArenaState → Prop := fun ⟨i, ari⟩ => i ≤ n * n ∧ ari.Wf ∧ ar.Extends ari
        let MemCp : Nat × ArenaState → Mem 64 → Prop := fun ⟨i, ari⟩ =>
          CaCtxFullAt L ctx st ari cs ⋆ CaFullArrayAt st mBuf (es.take i) ⋆
          region (mBuf + BitVec.ofNat 64 (144 * i)) (144 * (n * n - i)) ⋆
          CaFullSlot acc ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆
          CaFullSlot detPtr ⋆ CaMatRaw st matPtr ePtr n n es ⋆ R
        refine wp_while_record (α := Nat × ArenaState)
          (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => n * n - s.1) InvCp MemCp emp
          (fun Jc hJc => by
            wp_unfold; refine hJc (0, ar5) m5 ⟨Nat.zero_le _, har5, hExt05⟩ ?_
            dsimp only [MemCp]
            simp only [List.take_zero, CaFullArrayAt, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero]
            framecalc using hm5Sl)
          (fun Jc ⟨i, ari⟩ mlc ⟨hiLe, hari, hExtI⟩ hmlc ihc => ?_)
        have hiNat : (BitVec.ofNat 64 i).toNat = i := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp only [Blocks.get]; wp_unfold; fbranch hiLt hiGe
        · have hiLtN : i < n * n := by rw [hiNat, hnnNat] at hiLt; exact hiLt
          rw [show BitVec.ofNat 64 i * 144 = BitVec.ofNat 64 (144 * i) from bv64_mul_144_eq i]
          dsimp only [MemCp] at hmlc
          rw [show 144 * (n * n - i) = 144 + 144 * (n * n - (i + 1)) by omega,
            region_split (by omega), bv64_mul_144_succ] at hmlc
          refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
          refine ⟨st, _, hst, by unfold CaHdrSlot; framecalc using hmlc, fun mI hmI => ?_⟩
          dsimp only; wp_unfold
          refine ⟨ePtr, caMatRaw_load_entries _ _ _ _ _ _ (by framecalc using hmI), ?_⟩
          rw [show BitVec.ofNat 64 i * 144 = BitVec.ofNat 64 (144 * i) from bv64_mul_144_eq i]
          have hmISl := sep_mono (P' := CaFullSlot (mBuf + BitVec.ofNat 64 (144 * i)))
            (fun _ h => caFullAt_to_caFullSlot (caInitAt_to_rat0 h))
            (by framecalc using hmI : (CaInitAt st (mBuf + BitVec.ofNat 64 (144 * i)) ⋆ _) mI)
          have hUp := caMatDet_unaryPre_mat (m := mI) (by omega : i < es.length)
            (F := CaFullArrayAt st mBuf (es.take i) ⋆
              region (mBuf + BitVec.ofNat 64 (144 * (i + 1))) (144 * (n * n - (i + 1))) ⋆
              CaFullSlot acc ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆
              CaFullSlot detPtr ⋆ R) (by framecalc using hmISl)
          refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st, ari, cs, es[i]'(by omega), _, hst, hari,
            hwfEs _ (List.getElem_mem (l := es) (n := i) (by omega)), hUp,
            fun rcS arS mS hrcS harS hExtS => ?_⟩
          dsimp only; refine ⟨fun h1S hmS => ?_, fun h0S hmS => ?_⟩
          · subst h1S; fbranch hbadS _hokS; · exact absurd hbadS (by decide)
            wp_unfold; rw [bv64_ofNat_add_one (by omega)]
            refine ihc (i + 1, arS) mS (by omega)
              ⟨by omega, harS, ArenaState.Extends.trans hExtI hExtS⟩ ?_
            dsimp only [MemCp]
            rw [List.take_succ_eq_append_getElem (by omega : i < es.length),
              caFullArrayAt_append_eq, List.length_take_of_le (by omega)]
            simp only [CaFullArrayAt]; framecalc using hmS
          · subst h0S; fbranch _hokS hbadS
            · wp_unfold
              exact hFail0 st arS cs _ mS
                (CaStep.of_arena hst harS (ArenaState.Extends.trans hExtI hExtS))
                (by framecalc using hmS)
            · exact absurd rfl hbadS
        · have hiEq : i = n * n := by rw [hiNat, hnnNat] at hiGe; omega
          subst i; dsimp only [MemCp] at hmlc
          simp only [Nat.sub_self, Nat.mul_zero, region_zero] at hmlc
          rw [show es.take (n * n) = es by rw [← hlen, List.take_length]] at hmlc
          refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st, ari, cs, _, hst, hari, by framecalc using hmlc,
            fun arO mO harO hExtO hmO => ?_⟩
          dsimp only
          let InvCol : BitVec 64 × Nat × PoolState × ArenaState × CaCtxState × List CaElemRef ×
            CaElemRef → Prop :=
            fun ⟨negSign, col, stc, arc, csc, mEs, accE⟩ =>
              (negSign = 0#64 ∨ negSign = 1#64) ∧ col ≤ n ∧ mEs.length = n * n ∧
              CaStep st stc ar arc cs csc ∧ (∀ e ∈ mEs, CaElemWf csc e) ∧ CaElemWf csc accE ∧
              (CaAllFin cs es → CaAllFin csc mEs ∧ ∃ zAcc : CComplex,
                caDen csc.toRef accE = some zAcc ∧
                detC n origA = (if negSign = 1#64 then -zAcc else zAcc) *
                  detC (n - col) (caDetSubMat csc mEs n col))
          let MemCol : BitVec 64 × Nat × PoolState × ArenaState × CaCtxState × List CaElemRef ×
            CaElemRef → Mem 64 → Prop :=
            fun ⟨_, _, stc, arc, csc, mEs, accE⟩ =>
              CaCtxFullAt L ctx stc arc csc ⋆ CaFullArrayAt stc mBuf mEs ⋆
              CaFullAt stc acc accE ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆
              CaFullSlot detPtr ⋆ CaMatRaw stc matPtr ePtr n n es ⋆ R
          refine wp_while_record
            (α :=
              BitVec 64 × Nat × PoolState × ArenaState × CaCtxState × List CaElemRef × CaElemRef)
            (proj := fun s => (s.1, BitVec.ofNat 64 s.2.1, ()))
              (μ := fun s => n - s.2.1) InvCol MemCol emp
            (fun Jcol hJcol => by
              wp_unfold
              refine hJcol (0#64, 0, st, arO, cs, es, .rat 1) mO
                ⟨Or.inl rfl, Nat.zero_le _, hlen,
                 CaStep.of_arena hst harO (ArenaState.Extends.trans hExtI hExtO),
                 hwfEs, trivial, fun hFin => ⟨hFin, (1, 0), rfl, ?_⟩⟩
                (by dsimp only [MemCol]; framecalc using hmO)
              simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte, Nat.sub_zero]
              have hEq : detC n (caDetSubMat cs es n 0) = detC n origA :=
                detC_congr fun i j _ _ => by simp [caDetSubMat, origA]
              rw [hEq]; change detC n origA = (1 : CComplex) * detC n origA; grind)
            (fun Jcol ⟨negSign, col, stc, arc, csc, mEs, accE⟩ mlC
              ⟨hns, hcolLe, hmLen, hStepC, hwfM, hwfAcc, hInvDet⟩ hmlC ihCol => ?_)
          have hcolNat : (BitVec.ofNat 64 col).toNat = col := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hcscWf : csc.Wf L :=
            caMatDet_ctxWf (m := mlC) (by dsimp only [MemCol] at hmlC; framecalc using hmlC)
          simp only [Blocks.get]; wp_unfold; fbranch hcolLt hcolGe
          · have hcolLtN : col < n := by rw [hcolNat, hnNat] at hcolLt; exact hcolLt
            refine wp_join_state
              (α := Nat × BitVec 64 × Nat × PoolState × ArenaState × CaCtxState)
              (proj := fun s => (BitVec.ofNat 64 s.1, s.2.1, BitVec.ofNat 64 s.2.2.1, ()))
              (fun ⟨piv, hasUnk, _, stP, arP, csP⟩ mP =>
                piv ≤ n ∧
                (piv < n → col ≤ piv ∧ ∃ z,
                  caDen csP.toRef (mEs.getD (piv * n + col) (.rat 0)) = some z ∧ z ≠ (0, 0)) ∧
                (piv = n → hasUnk = 0#64 → ∀ r, col ≤ r → r < n →
                  caDen csP.toRef (mEs.getD (r * n + col) (.rat 0)) = some (0, 0)) ∧
                CaStep st stP ar arP cs csP ∧ csc.Extends csP ∧ stc.Extends stP ∧
                (MemCol (negSign, col, stP, arP, csP, mEs, accE) ⋆ emp) mP)
              (fun _ ⟨piv, hasUnk, _, stP, arP, csP⟩ mP
                ⟨hpivLe, hpivNz, hallZero, hStepP, hcsCP, hstCP, hmP⟩ => ?_)
              (fun Jbrk hJbrk =>
                caMatDet_find_pivot_wp (L := L) (detPtr := detPtr) (matPtr := matPtr)
                  (ePtr := ePtr) (es := es) (R := R) (acc := acc) (accE := accE) (fac := fac)
                  (prod := prod) (sw := sw) Γ hIsZero hn hcolLtN hmLen hLN hStepC hwfM
                  (by dsimp only [MemCol] at hmlC; framecalc using hmlC)
                  (fun piv hasUnk row stP arP csP mP h1 h2 h3 h4 h5 h6 h7 =>
                    hJbrk (piv, hasUnk, row, stP, arP, csP) mP
                      ⟨h1, h2, h3, h4, h5, h6, by dsimp only [MemCol]; framecalc using h7⟩))
            have hwfMP : ∀ e ∈ mEs, CaElemWf csP e := fun e he =>
              caElemWf_mono_ctx hcsCP (hwfM e he)
            have hwfAccP : CaElemWf csP accE := caElemWf_mono_ctx hcsCP hwfAcc
            have hcsPWf : csP.Wf L :=
              caMatDet_ctxWf (m := mP) (by dsimp only [MemCol] at hmP; framecalc using hmP)
            simp only [Blocks.get]; wp_unfold; fbranch hpivN hpivLt
            · have hpivEqN : piv = n := by
                have := congrArg BitVec.toNat hpivN
                rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hnNat] at this
              fbranch hUnkNz hUnk0
              · exact hFail0 stP arP csP _ mP hStepP
                  (by dsimp only [MemCol] at hmP; framecalc using hmP)
              · dsimp only [MemCol] at hmP
                refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
                refine ⟨L, stP, arP, csP, _, hStepP.1, hStepP.2.2.1, by framecalc using hmP,
                  fun arZ mZ harZ hExtZ hmZ => ?_⟩
                dsimp only; wp_unfold
                refine hWin stP arZ csP (.rat 0) _ mZ
                  (CaStep.trans hStepP (CaStep.of_arena hStepP.1 harZ hExtZ))
                  trivial (fun hFin => ?_) (by framecalc using hmZ)
                obtain ⟨hFinM, zAcc, _, hDetEq⟩ := hInvDet hFin
                have hDet0 : detC (n - col) (caDetSubMat csP mEs n col) = 0 := by
                  apply detC_zero_col0 (by omega)
                  intro i hi; unfold caDetSubMat; rw [Nat.add_zero]
                  exact caVal_of_caDen (hallZero hpivEqN hUnk0 (col + i) (by omega) (by omega))
                rw [← caDetSubMat_detC_mono_ctx hcscWf hcsCP hmLen (by omega) hFinM, hDet0]
                  at hDetEq
                rw [hDetEq]
                change some (0 : CComplex) = some ((if negSign = 1#64 then -zAcc else zAcc) * 0)
                congr 1; grind
            · have hpivLtN : piv < n := by
                have hne : piv ≠ n := fun h => hpivLt (by rw [h])
                omega
              obtain ⟨hpivCol, zPiv, hzPivP, hzPivNe⟩ := hpivNz hpivLtN
              refine wp_join_state1 (α := BitVec 64 × ArenaState × List CaElemRef)
                (proj := fun s => s.1)
                (fun ⟨ns', arSw, mEsSw⟩ mSw =>
                  ns' = (if piv = col then negSign else negSign ^^^ 1#64) ∧
                  mEsSw.length = n * n ∧ arSw.Wf ∧ arP.Extends arSw ∧
                  (∀ e ∈ mEsSw, CaElemWf csP e) ∧
                  (∀ r c, r < n → c < n →
                    mEsSw.getD (r * n + c) (.rat 0) =
                      if piv = col then mEs.getD (r * n + c) (.rat 0)
                      else if col ≤ c ∧ r = col then mEs.getD (piv * n + c) (.rat 0)
                      else if col ≤ c ∧ r = piv then mEs.getD (col * n + c) (.rat 0)
                      else mEs.getD (r * n + c) (.rat 0)) ∧
                  (MemCol (ns', col, stP, arSw, csP, mEsSw, accE) ⋆ emp) mSw)
                (fun _ ⟨ns', arSw, mEsSw⟩ mSw
                  ⟨hnsEq, hmSwLen, harSw, hExtSw, hwfSw, hSwapGrid, hmSw⟩ => ?_)
                (fun Jsw hJsw =>
                  caMatDet_swap_rows (acc := acc) (accE := accE) (fac := fac) (prod := prod)
                    Γ hInit hSet hn hcolLtN hpivLtN hpivCol hmLen hStepP hwfMP
                    (by dsimp only [MemCol] at hmP; framecalc using hmP) hFail0
                    (fun ns' arSw mEsSw mSw h1 h2 h3 h4 h5 h6 h7 =>
                      hJsw (ns', arSw, mEsSw) mSw
                        ⟨h1, h2, h3, h4, h5, h6, by dsimp only [MemCol]; framecalc using h7⟩))
              simp only [Blocks.get]; wp_unfold
              have hStepSw := CaStep.trans hStepP (CaStep.of_arena hStepP.1 harSw hExtSw)
              have hccLt : col * n + col < n * n := nat_row_col_lt hcolLtN hcolLtN
              have hns' : ns' = 0#64 ∨ ns' = 1#64 := by
                rw [hnsEq]; split
                · exact hns
                · exact (caMatDet_negSign_flip hns (0, 0)).1
              have hPivSw : caDen csP.toRef (mEsSw.getD (col * n + col) (.rat 0)) = some zPiv := by
                rw [hSwapGrid col col hcolLtN hcolLtN]
                by_cases hpc : piv = col
                · subst hpc; simpa using hzPivP
                · simpa [hpc] using hzPivP
              rw [caTail_bv64_mul_add_nat (by omega) hn (by omega),
                show BitVec.ofNat 64 (col * n + col) * 144 =
                  BitVec.ofNat 64 (144 * (col * n + col)) from bv64_mul_144_eq _]
              dsimp only [MemCol] at hmSw
              have hMulPre := caMatDet_binPre_self_arr (m := mSw)
                (by omega : col * n + col < mEsSw.length)
                (F := CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆
                  CaFullSlot detPtr ⋆ CaMatRaw stP matPtr ePtr n n es ⋆ R)
                (by framecalc using hmSw)
              refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
              refine ⟨L, stP, arSw, csP, accE, mEsSw[col * n + col]'(by omega), _,
                hStepSw.1, hStepSw.2.2.1, hwfAccP,
                hwfSw _ (List.getElem_mem (l := mEsSw) (n := col * n + col) (by omega)),
                hMulPre, fun rcM stM arM csM accM mM hrcM hStepM => ?_⟩
              dsimp only; refine ⟨fun h1M hwfAccM _ hMulDen _ _ hmM => ?_, fun h0M hmM => ?_⟩
              · subst h1M; fbranch hbadM _hokM; · exact absurd hbadM (by decide)
                have hStep0M := CaStep.trans hStepSw hStepM
                have hmM' := caMatDet_mono_arr_mat (m := mM) hStepM.2.1 (by framecalc using hmM)
                have hcsMWf : csM.Wf L := caMatDet_ctxWf (m := mM) (by framecalc using hmM')
                have hzPivM : caDen csM.toRef (mEsSw.getD (col * n + col) (.rat 0)) = some zPiv :=
                  caDen_mono_ctx hcsPWf hStepM.2.2.2.2.1 hPivSw
                exact caMatDet_elim_rows Γ hZero hSub hMul hDiv hIsZero hn hcolLtN hmSwLen hLN
                  hStep0M (fun e he => caElemWf_mono_ctx hStepM.2.2.2.2.1 (hwfSw e he)) hwfAccM
                  hzPivM hzPivNe (by framecalc using hmM') hFail0
                  (fun stR arR csR mEsR mlR hmRLen hStepR hcsMR hwfMR hwfAccR hPivEqR hZerosR
                      hDetR hMemR =>
                    ihCol (ns', col + 1, stR, arR, csR, mEsR, accM) mlR (by dsimp only; omega)
                      ⟨hns', by omega, hmRLen, hStepR, hwfMR, hwfAccR, fun hFin => by
                        obtain ⟨hFinM, zAcc, hzAccC, hDetEq⟩ := hInvDet hFin
                        exact caMatDet_col_advance_det hcscWf hcsPWf hcsMWf hcsCP
                          hStepM.2.2.2.2.1 hcsMR hcolLtN hpivCol hpivLtN hmLen hmSwLen hns hnsEq
                          hSwapGrid hFinM hzAccC hDetEq hPivSw hMulDen hPivEqR hZerosR hDetR⟩
                      (by dsimp only [MemCol]; framecalc using hMemR))
              · subst h0M; fbranch _hokM hbadM
                · wp_unfold
                  have hM := sep_mono (P' := CaMatRaw stM matPtr ePtr n n es)
                    (fun _ h => CaMatRaw.mono hStepM.2.1 h)
                    (by framecalc using hmM : (CaMatRaw stP matPtr ePtr n n es ⋆ _) mM)
                  exact hFail0 stM arM csM _ mM (CaStep.trans hStepSw hStepM)
                    (by framecalc using hM)
                · exact absurd rfl hbadM
          · have hcolEq : col = n := by rw [hcolNat, hnNat] at hcolGe; omega
            subst col
            exact caMatDet_finish_wp Γ hSet hNeg hStepC hwfAcc hns
              (fun hFin => by
                obtain ⟨_, zAcc, hzAcc, hDetEq⟩ := hInvDet hFin
                simp only [Nat.sub_self, detC] at hDetEq
                exact ⟨zAcc, hzAcc, by rw [hDetEq]; grind⟩)
              (by dsimp only [MemCol] at hmlC; framecalc using hmlC) hWin hFail0

#assert_std3 ca_mat_det_wp

end

end LeanQbe.T.Examples.Flint.Proofs
