/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import Init.Grind

/-!
# `NumOpt.Proofs.Spectral.Helpers`: Shared Pure Math & Wire-Split Lemmas (`<= std3`)

Reusable pure mathematical and memory-framing lemmas shared across all `Proofs/Spectral/*` leaves:
1. Banded Cholesky inner-product & Frobenius sum decompositions (`lowerBand_gram_eq_band_foldl`,
   `frobSq_sym_banded_eq_lower_sum`).
2. Banded `L^T diag(w)` inner-loop decomposition (`applyLTDiag_eq_band_foldl`), signed interval
   product enclosure (`signed_iv_mul_enclose`), and RN-even entry-error bound
   (`apply_entry_err_bound`).
3. `BWN1` verbatim-tail decode/copy soundness (`decodeProbWords_of_copied_tail`) yielding both
   `decodeProbWords outPws = some Ptilde` and `SameRegAndBox P Ptilde`!
4. `SPC1` & `BWN1` byte-slice / `array64` framing helpers.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Helpers

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
open LeanQbe.T.Examples.GrindCheckers.Common

public section

/-! ## 1. `List.range` / `finSum` Indexing & Banded Sum Lemmas -/

public theorem foldl_range_add_step (f : Nat → Rat) (k : Nat) :
    (List.range (k + 1)).foldl (fun acc t => acc + f t) 0 =
      (List.range k).foldl (fun acc t => acc + f t) 0 + f k := by
  rw [List.range_succ, List.foldl_append]; rfl

public theorem finSum_eq_foldl_range {n : Nat} (f : Fin n → Rat) (g : Nat → Rat)
    (h : ∀ i : Fin n, f i = g i.val) :
    finSum f = (List.range n).foldl (fun acc t => acc + g t) 0 := by
  have hgen : ∀ (m : Nat) (hm : m ≤ n) (init : Rat),
      ((List.finRange n).take m).foldl (fun acc i => acc + f i) init =
        (List.range m).foldl (fun acc t => acc + g t) init := by
    intro m
    induction m with
    | zero => intro _ init; rfl
    | succ k ih =>
      intro hk init
      have htk : (List.finRange n).take (k + 1) =
          (List.finRange n).take k ++ [⟨k, by omega⟩] := by
        refine List.ext_getElem ?_ ?_
        · simp only [List.length_take, List.length_finRange, List.length_append,
            List.length_singleton]; omega
        · intro idx hi1 hi2
          by_cases hlt : idx < k
          · rw [List.getElem_take, List.getElem_append_left (by simp; omega),
              List.getElem_take]
          · have heq : idx = k := by
              simp only [List.length_take, List.length_finRange] at hi1; omega
            subst heq
            rw [List.getElem_take, List.getElem_finRange,
              List.getElem_append_right (by simp; omega)]
            simp only [List.length_take, List.length_finRange, Nat.min_eq_left (by omega : idx ≤ n),
              Nat.sub_self, List.getElem_singleton]
            rfl
      rw [htk, List.foldl_append, List.range_succ, List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil, h ⟨k, by omega⟩]
  have hfull := hgen n (Nat.le_refl n) 0
  rw [List.take_of_length_le (by simp)] at hfull
  exact hfull

public theorem foldl_range_shift (f : Nat → Rat) (a b : Nat) (hab : a ≤ b) :
    (List.range b).foldl (fun acc t => acc + (if a ≤ t then f t else 0)) 0 =
      (List.range (b - a)).foldl (fun acc t => acc + f (a + t)) 0 := by
  have hstep : ∀ m : Nat,
      (List.range (a + m)).foldl (fun acc t => acc + (if a ≤ t then f t else 0)) 0 =
        (List.range m).foldl (fun acc t => acc + f (a + t)) 0 := by
    intro m
    induction m with
    | zero =>
      rw [Nat.add_zero]
      have hz : ∀ k : Nat, k ≤ a →
          (List.range k).foldl (fun acc t => acc + (if a ≤ t then f t else 0)) 0 = 0 := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k' ih =>
          intro hk'
          rw [foldl_range_add_step, ih (by omega), ite_eq_right (by omega : ¬(a ≤ k'))]
          grind
      exact hz a (Nat.le_refl a)
    | succ k ih =>
      rw [show a + (k + 1) = (a + k) + 1 by omega, foldl_range_add_step, foldl_range_add_step,
        ih, ite_eq_left (by omega : a ≤ a + k)]
  have hres := hstep (b - a)
  rwa [show a + (b - a) = b by omega] at hres

/-- Exact inner-loop representation of `(L.gram) (j + d) j` matching `bwen_sc_check_chol_banded`. -/
public theorem lowerBand_gram_eq_band_foldl {n b : Nat} (L : LowerBand n b)
    (j : Fin n) (d : Nat) (hd : d ≤ b) (hjd : j.val + d < n) :
    let rowI : Nat := j.val + d
    let k0 : Nat := if b < rowI then rowI - b else 0
    L.gram ⟨rowI, hjd⟩ j =
      (List.range (j.val + 1 - k0)).foldl
        (fun acc t =>
          let k := k0 + t
          acc + L.band (rowI - k) k * L.band (j.val - k) k) 0 := by
  intro rowI k0
  unfold LowerBand.gram matMul LowerBand.toMat matTranspose
  have h1 : finSum (fun k : Fin n =>
        (if k.val ≤ rowI ∧ rowI - k.val ≤ b then L.band (rowI - k.val) k.val else 0) *
        (if k.val ≤ j.val ∧ j.val - k.val ≤ b then L.band (j.val - k.val) k.val else 0)) =
      (List.range n).foldl (fun acc k =>
        acc + (if k0 ≤ k ∧ k ≤ j.val then
          L.band (rowI - k) k * L.band (j.val - k) k else 0)) 0 := by
    refine finSum_eq_foldl_range _ _ fun k => ?_
    by_cases hk : k0 ≤ k.val ∧ k.val ≤ j.val
    · have hci : k.val ≤ rowI ∧ rowI - k.val ≤ b := by
        dsimp only [rowI, k0] at hk ⊢; split at hk <;> omega
      have hcj : k.val ≤ j.val ∧ j.val - k.val ≤ b := by
        dsimp only [rowI, k0] at hk ⊢; split at hk <;> omega
      rw [ite_eq_left hci, ite_eq_left hcj, ite_eq_left hk]
    · rw [ite_eq_right hk]
      by_cases hci : k.val ≤ rowI ∧ rowI - k.val ≤ b
      · have hncj : ¬(k.val ≤ j.val ∧ j.val - k.val ≤ b) := by
          dsimp only [rowI, k0] at hk ⊢; split at hk <;> omega
        rw [ite_eq_right hncj]; grind
      · rw [ite_eq_right hci]; grind
  rw [h1]
  have htrunc : ∀ m : Nat, j.val + 1 ≤ m →
      (List.range m).foldl (fun acc k =>
        acc + (if k0 ≤ k ∧ k ≤ j.val then L.band (rowI - k) k * L.band (j.val - k) k else 0)) 0 =
      (List.range (j.val + 1)).foldl (fun acc k =>
        acc + (if k0 ≤ k then L.band (rowI - k) k * L.band (j.val - k) k else 0)) 0 := by
    intro m
    induction m with
    | zero => intro h0; omega
    | succ m' ih =>
      intro hm
      by_cases heq : m' = j.val
      · subst heq
        have hcongr : ∀ r : Nat, r ≤ j.val + 1 →
            (List.range r).foldl (fun acc k =>
              acc + (if k0 ≤ k ∧ k ≤ j.val then
                L.band (rowI - k) k * L.band (j.val - k) k else 0)) 0 =
            (List.range r).foldl (fun acc k =>
              acc + (if k0 ≤ k then L.band (rowI - k) k * L.band (j.val - k) k else 0)) 0 := by
          intro r
          induction r with
          | zero => intro _; rfl
          | succ r' ihr =>
            intro hr'
            rw [foldl_range_add_step, foldl_range_add_step, ihr (by omega)]
            congr 1
            have hrle : r' ≤ j.val := by omega
            by_cases hk0 : k0 ≤ r'
            · rw [ite_eq_left ⟨hk0, hrle⟩, ite_eq_left hk0]
            · rw [ite_eq_right (fun h => hk0 h.1), ite_eq_right hk0]
        exact hcongr (j.val + 1) (Nat.le_refl _)
      · rw [foldl_range_add_step, ih (by omega)]
        have hgt : ¬(k0 ≤ m' ∧ m' ≤ j.val) := by omega
        rw [ite_eq_right hgt]; grind
  rw [htrunc n (by omega),
    foldl_range_shift _ k0 (j.val + 1) (by dsimp only [rowI, k0]; split <;> omega)]

/-- Exact double-loop Frobenius decomposition for any symmetric banded matrix `E` (`E i j = 0` for
`|i - j| > b`): sums diagonal once and strictly lower entries twice. -/
public theorem frobSq_sym_banded_eq_lower_sum {n b : Nat} (E : Mat n n)
    (hsym : ∀ i j : Fin n, E i j = E j i)
    (hband : ∀ i j : Fin n, b < i.val - j.val ∨ b < j.val - i.val → E i j = 0) :
    frobSq E =
      (List.range n).foldl (fun acc j =>
        acc +
          (List.range (min b (n - 1 - j) + 1)).foldl (fun dacc d =>
            dacc +
              if hj : j + d < n then
                (if d = 0 then 1 else 2) * ratSq (E ⟨j + d, hj⟩ ⟨j, by omega⟩)
              else 0) 0) 0 := by
  -- Split `frobSq E` into diagonal (`i = j`) + lower (`j < i`) + upper (`i < j`).
  have hdiag : finSum (fun i : Fin n => finSum (fun j : Fin n =>
        if i.val = j.val then ratSq (E i j) else 0)) =
      finSum (fun j : Fin n => ratSq (E j j)) := by
    refine finSum_congr fun i => ?_
    have hEq : (fun j : Fin n => if i.val = j.val then ratSq (E i j) else 0) =
        (fun j : Fin n => if j = i then ratSq (E i i) else 0) :=
      funext fun j => by
        by_cases h : j = i
        · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
        · have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv.symm)
          rw [ite_eq_right hne, ite_eq_right h]
    rw [hEq, finSum_ite_eq]
  have hupper_eq_lower :
      finSum (fun i : Fin n => finSum (fun j : Fin n =>
        if i.val < j.val then ratSq (E i j) else 0)) =
      finSum (fun j : Fin n => finSum (fun i : Fin n =>
        if j.val < i.val then ratSq (E i j) else 0)) := by
    refine finSum_congr fun a => finSum_congr fun b => ?_
    by_cases h : a.val < b.val
    · rw [ite_eq_left h, ite_eq_left h, hsym a b]
    · rw [ite_eq_right h, ite_eq_right h]
  have hpart : frobSq E =
      finSum (fun j : Fin n =>
        ratSq (E j j) + 2 * finSum (fun i : Fin n =>
          if j.val < i.val then ratSq (E i j) else 0)) := by
    unfold frobSq
    have hsplit : ∀ i j : Fin n, ratSq (E i j) =
        (if i.val = j.val then ratSq (E i j) else 0) +
        (if j.val < i.val then ratSq (E i j) else 0) +
        (if i.val < j.val then ratSq (E i j) else 0) := fun i j => by
      by_cases h1 : i.val = j.val
      · have hn2 : ¬(j.val < i.val) := by omega
        have hn3 : ¬(i.val < j.val) := by omega
        rw [ite_eq_left h1, ite_eq_right hn2, ite_eq_right hn3]; grind
      · by_cases h2 : j.val < i.val
        · have hn3 : ¬(i.val < j.val) := by omega
          rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right hn3]; grind
        · have h3 : i.val < j.val := by omega
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]; grind
    have hsum3 : finSum (fun i : Fin n => finSum (fun j : Fin n => ratSq (E i j))) =
        finSum (fun i : Fin n => finSum (fun j : Fin n =>
          if i.val = j.val then ratSq (E i j) else 0)) +
        finSum (fun i : Fin n => finSum (fun j : Fin n =>
          if j.val < i.val then ratSq (E i j) else 0)) +
        finSum (fun i : Fin n => finSum (fun j : Fin n =>
          if i.val < j.val then ratSq (E i j) else 0)) := by
      rw [← finSum_add, ← finSum_add]
      refine finSum_congr fun i => ?_
      rw [← finSum_add, ← finSum_add]
      exact finSum_congr fun j => hsplit i j
    rw [hsum3, hdiag, hupper_eq_lower, finSum_comm (f := fun i j : Fin n =>
      if j.val < i.val then ratSq (E i j) else 0)]
    rw [finSum_add]
    have h2 : finSum (fun j : Fin n => 2 * finSum (fun i : Fin n =>
        if j.val < i.val then ratSq (E i j) else 0)) =
      finSum (fun j : Fin n => finSum (fun i : Fin n =>
        if j.val < i.val then ratSq (E i j) else 0)) +
      finSum (fun j : Fin n => finSum (fun i : Fin n =>
        if j.val < i.val then ratSq (E i j) else 0)) := by
      rw [finSum_mul_left]; grind
    rw [h2]; grind
  rw [hpart]
  refine finSum_eq_foldl_range _ _ fun j => ?_
  -- Match the inner sum over `i : Fin n` with `d = 0..min(b, n-1-j)`.
  let dm := min b (n - 1 - j.val)
  have hinner : ratSq (E j j) + 2 * finSum (fun i : Fin n =>
        if j.val < i.val then ratSq (E i j) else 0) =
      (List.range (dm + 1)).foldl (fun dacc d =>
        dacc + if hj : j.val + d < n then
          (if d = 0 then 1 else 2) * ratSq (E ⟨j.val + d, hj⟩ ⟨j.val, j.isLt⟩) else 0) 0 := by
    have hcol : finSum (fun i : Fin n => if j.val < i.val then ratSq (E i j) else 0) =
        (List.range dm).foldl (fun acc t =>
          acc + if hj : j.val + (t + 1) < n then
            ratSq (E ⟨j.val + (t + 1), hj⟩ j) else 0) 0 := by
      have h1 : finSum (fun i : Fin n => if j.val < i.val then ratSq (E i j) else 0) =
          (List.range n).foldl (fun acc i =>
            acc + if hi : j.val + 1 ≤ i ∧ i < j.val + 1 + dm then
              ratSq (E ⟨i, by omega⟩ j) else 0) 0 := by
        refine finSum_eq_foldl_range _ _ fun i => ?_
        by_cases hlt : j.val < i.val
        · rw [ite_eq_left hlt]
          by_cases hbd : i.val < j.val + 1 + dm
          · rw [dite_eq_left ⟨by omega, hbd⟩]
          · rw [dite_eq_right (fun h => hbd h.2)]
            have hgt : b < i.val - j.val := by dsimp only [dm] at hbd; omega
            rw [hband i j (Or.inl hgt)]; unfold ratSq; grind
        · rw [ite_eq_right hlt, dite_eq_right (by omega)]
      rw [h1]
      have htrunc : ∀ m : Nat, j.val + 1 + dm ≤ m →
          (List.range m).foldl (fun acc i =>
            acc + if hi : j.val + 1 ≤ i ∧ i < j.val + 1 + dm then
              ratSq (E ⟨i, by omega⟩ j) else 0) 0 =
          (List.range (j.val + 1 + dm)).foldl (fun acc i =>
            acc + if j.val + 1 ≤ i then
              (if hi : i < n then ratSq (E ⟨i, hi⟩ j) else 0) else 0) 0 := by
        intro m
        induction m with
        | zero => intro h0; omega
        | succ m' ih =>
          intro hm
          by_cases heq : m' + 1 = j.val + 1 + dm
          · rw [heq]
            have hcongr : ∀ r : Nat, r ≤ j.val + 1 + dm →
                (List.range r).foldl (fun acc i =>
                  acc + if hi : j.val + 1 ≤ i ∧ i < j.val + 1 + dm then
                    ratSq (E ⟨i, by omega⟩ j) else 0) 0 =
                (List.range r).foldl (fun acc i =>
                  acc + if j.val + 1 ≤ i then
                    (if hi : i < n then ratSq (E ⟨i, hi⟩ j) else 0) else 0) 0 := by
              intro r
              induction r with
              | zero => intro _; rfl
              | succ r' ihr =>
                intro hr'
                rw [foldl_range_add_step, foldl_range_add_step, ihr (by omega)]
                congr 1
                by_cases hge : j.val + 1 ≤ r'
                · have hlt2 : r' < j.val + 1 + dm := by omega
                  have hltn : r' < n := by dsimp only [dm] at hlt2; omega
                  rw [dite_eq_left ⟨hge, hlt2⟩, ite_eq_left hge, dite_eq_left hltn]
                · rw [dite_eq_right (fun h => hge h.1), ite_eq_right hge]
            exact hcongr (j.val + 1 + dm) (Nat.le_refl _)
          · rw [foldl_range_add_step, ih (by omega)]
            rw [dite_eq_right (by omega)]; grind
      rw [htrunc n (by dsimp only [dm]; omega),
        foldl_range_shift _ (j.val + 1) (j.val + 1 + dm) (by omega)]
      have hsub : j.val + 1 + dm - (j.val + 1) = dm := by omega
      rw [hsub]
      have hcongr2 : ∀ k : Nat,
          (List.range k).foldl (fun acc t =>
            acc + if hi : j.val + 1 + t < n then ratSq (E ⟨j.val + 1 + t, hi⟩ j) else 0) 0 =
          (List.range k).foldl (fun acc t =>
            acc + if hj : j.val + (t + 1) < n then ratSq (E ⟨j.val + (t + 1), hj⟩ j) else 0) 0 := by
        intro k
        induction k with
        | zero => rfl
        | succ k' ihk =>
          rw [foldl_range_add_step, foldl_range_add_step, ihk]; congr 1
          by_cases hlt : j.val + (k' + 1) < n
          · have hlt' : j.val + 1 + k' < n := by omega
            rw [dite_eq_left hlt', dite_eq_left hlt]
            congr 2; apply Fin.ext; dsimp only; omega
          · rw [dite_eq_right (by omega), dite_eq_right hlt]
      exact hcongr2 dm
    rw [hcol]
    -- Peel `d = 0` from the `List.range (dm + 1)` foldl on RHS.
    have hpeel : ∀ k : Nat,
        (List.range (k + 1)).foldl (fun dacc d =>
          dacc + if hj : j.val + d < n then
            (if d = 0 then 1 else 2) * ratSq (E ⟨j.val + d, hj⟩ ⟨j.val, j.isLt⟩) else 0) 0 =
        ratSq (E j j) + 2 * (List.range k).foldl (fun acc t =>
          acc + if hj : j.val + (t + 1) < n then
            ratSq (E ⟨j.val + (t + 1), hj⟩ j) else 0) 0 := by
      intro k
      induction k with
      | zero =>
        simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_cons,
          List.foldl_nil, Nat.add_zero]
        have hlt : j.val < n := j.isLt
        rw [dite_eq_left hlt]; simp only [↓reduceIte]; grind
      | succ k' ihk =>
        rw [foldl_range_add_step, ihk, foldl_range_add_step]
        have hne0 : k' + 1 ≠ 0 := by omega
        by_cases hlt : j.val + (k' + 1) < n
        · rw [dite_eq_left hlt, ite_eq_right hne0, dite_eq_left hlt]; grind
        · rw [dite_eq_right hlt, dite_eq_right hlt]; grind
    exact (hpeel dm).symm
  exact hinner

/-- Exact inner-loop view of `(L.applyLTDiag w v) i` matching `bwen_sc_apply_vec_banded`. -/
public theorem applyLTDiag_eq_band_foldl {n b : Nat} (L : LowerBand n b) (w v : RVec n)
    (i : Fin n) :
    L.applyLTDiag w v i =
      (List.range (min b (n - 1 - i.val) + 1)).foldl
        (fun acc d =>
          acc + if h : i.val + d < n then
            L.band d i.val * (w ⟨i.val + d, h⟩ * v ⟨i.val + d, h⟩) else 0) 0 := by
  unfold LowerBand.applyLTDiag LowerBand.applyLT matMulVec matTranspose LowerBand.toMat
  let dm := min b (n - 1 - i.val)
  have h1 : finSum (fun r : Fin n =>
        (if i.val ≤ r.val ∧ r.val - i.val ≤ b then L.band (r.val - i.val) i.val else 0) *
          (w r * v r)) =
      (List.range n).foldl (fun acc r =>
        acc + if hr : i.val ≤ r ∧ r < i.val + (dm + 1) then
          L.band (r - i.val) i.val * (w ⟨r, by omega⟩ * v ⟨r, by omega⟩) else 0) 0 := by
    refine finSum_eq_foldl_range _ _ fun r => ?_
    by_cases hc : i.val ≤ r.val ∧ r.val - i.val ≤ b
    · have h2 : i.val ≤ r.val ∧ r.val < i.val + (dm + 1) := by dsimp only [dm]; omega
      rw [ite_eq_left hc, dite_eq_left h2]
    · have h2 : ¬(i.val ≤ r.val ∧ r.val < i.val + (dm + 1)) := by dsimp only [dm]; omega
      rw [ite_eq_right hc, dite_eq_right h2]; grind
  rw [h1]
  have htrunc : ∀ m : Nat, i.val + (dm + 1) ≤ m →
      (List.range m).foldl (fun acc r =>
        acc + if hr : i.val ≤ r ∧ r < i.val + (dm + 1) then
          L.band (r - i.val) i.val * (w ⟨r, by omega⟩ * v ⟨r, by omega⟩) else 0) 0 =
      (List.range (i.val + (dm + 1))).foldl (fun acc r =>
        acc + if i.val ≤ r then
          (if hr : r < n then L.band (r - i.val) i.val * (w ⟨r, hr⟩ * v ⟨r, hr⟩) else 0)
        else 0) 0 := by
    intro m
    induction m with
    | zero => intro h0; omega
    | succ m' ih =>
      intro hm
      by_cases heq : m' + 1 = i.val + (dm + 1)
      · rw [heq]
        have hcongr : ∀ k : Nat, k ≤ i.val + (dm + 1) →
            (List.range k).foldl (fun acc r =>
              acc + if hr : i.val ≤ r ∧ r < i.val + (dm + 1) then
                L.band (r - i.val) i.val * (w ⟨r, by omega⟩ * v ⟨r, by omega⟩) else 0) 0 =
            (List.range k).foldl (fun acc r =>
              acc + if i.val ≤ r then
                (if hr : r < n then L.band (r - i.val) i.val * (w ⟨r, hr⟩ * v ⟨r, hr⟩) else 0)
              else 0) 0 := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ k' ihk =>
            intro hk'
            rw [foldl_range_add_step, foldl_range_add_step, ihk (by omega)]
            congr 1
            by_cases hge : i.val ≤ k'
            · have hlt : k' < i.val + (dm + 1) := by omega
              have hltn : k' < n := by dsimp only [dm] at hlt; omega
              rw [dite_eq_left ⟨hge, hlt⟩, ite_eq_left hge, dite_eq_left hltn]
            · rw [dite_eq_right (fun h => hge h.1), ite_eq_right hge]
        exact hcongr (i.val + (dm + 1)) (Nat.le_refl _)
      · rw [foldl_range_add_step, ih (by omega), dite_eq_right (by omega)]; grind
  rw [htrunc n (by dsimp only [dm]; omega),
    foldl_range_shift _ i.val (i.val + (dm + 1)) (by omega)]
  have hsub : i.val + (dm + 1) - i.val = dm + 1 := by omega
  rw [hsub]
  have hcongr2 : ∀ k : Nat,
      (List.range k).foldl (fun acc d =>
        acc + if hr : i.val + d < n then
          L.band (i.val + d - i.val) i.val * (w ⟨i.val + d, hr⟩ * v ⟨i.val + d, hr⟩) else 0) 0 =
      (List.range k).foldl (fun acc d =>
        acc + if hr : i.val + d < n then
          L.band d i.val * (w ⟨i.val + d, hr⟩ * v ⟨i.val + d, hr⟩) else 0) 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k' ihk =>
      rw [foldl_range_add_step, foldl_range_add_step, ihk]; congr 1
      by_cases hlt : i.val + k' < n
      · rw [dite_eq_left hlt, dite_eq_left hlt, Nat.add_sub_cancel_left]
      · rw [dite_eq_right hlt, dite_eq_right hlt]
  exact hcongr2 (dm + 1)

/-! ## 2. Outward-Rounded Interval Product & Entry-Error Lemmas -/

public theorem signed_iv_mul_enclose {lv wv xv wxLo wxHi pLo pHi : Rat}
    (hwxLo : wxLo ≤ wv * xv) (hwxHi : wv * xv ≤ wxHi)
    (hpos : 0 ≤ lv → pLo ≤ lv * wxLo ∧ lv * wxHi ≤ pHi)
    (hneg : ¬(0 ≤ lv) → pLo ≤ lv * wxHi ∧ lv * wxLo ≤ pHi) :
    pLo ≤ lv * (wv * xv) ∧ lv * (wv * xv) ≤ pHi := by
  by_cases hl : 0 ≤ lv
  · obtain ⟨h1, h2⟩ := hpos hl
    have hm1 : lv * wxLo ≤ lv * (wv * xv) := Rat.mul_le_mul_of_nonneg_left hwxLo hl
    have hm2 : lv * (wv * xv) ≤ lv * wxHi := Rat.mul_le_mul_of_nonneg_left hwxHi hl
    exact ⟨Rat.le_trans h1 hm1, Rat.le_trans hm2 h2⟩
  · obtain ⟨h1, h2⟩ := hneg hl
    have hnl : 0 ≤ -lv := by grind
    have hm1 : (-lv) * (wv * xv) ≤ (-lv) * wxHi := Rat.mul_le_mul_of_nonneg_left hwxHi hnl
    have hm2 : (-lv) * wxLo ≤ (-lv) * (wv * xv) := Rat.mul_le_mul_of_nonneg_left hwxLo hnl
    grind

public theorem apply_entry_err_bound {sRn sLo sHi exact e1 e2 ei : Rat}
    (hlo : sLo ≤ exact) (hhi : exact ≤ sHi)
    (he1 : sRn - sLo ≤ e1) (he2 : sHi - sRn ≤ e2)
    (hei1 : e1 ≤ ei) (hei2 : e2 ≤ ei) :
    (sRn - exact).abs ≤ ei ∧ 0 ≤ ei := by
  have h1 : sRn - exact ≤ ei := by grind
  have h2 : exact - sRn ≤ ei := by grind
  have hnn : 0 ≤ ei := by grind
  refine ⟨?_, hnn⟩
  unfold Rat.abs; split <;> grind

/-! ## 3. `BWN1` Verbatim-Tail Decoding & `SameRegAndBox` Bridge -/

private theorem buildUnifiedProbFromValidated_cast
    (ws : List (BitVec 64)) {n n' p p' ng ng' : Nat} (hnEq : n' = n) (hpEq : p' = p)
    (hngEq : ng' = ng)
    (hn : 1 ≤ n ∧ n ≤ bwenMaxDim) (hp : 1 ≤ p ∧ p ≤ bwenMaxDim) (hng : ng ≤ p)
    (hn' : 1 ≤ n' ∧ n' ≤ bwenMaxDim) (hp' : 1 ≤ p' ∧ p' ≤ bwenMaxDim) (hng' : ng' ≤ p') :
    buildUnifiedProbFromValidated ws n' p' ng' (8 + n' * p') hn' hp' hng'
      (fun i j => f64ValRat (ws.getD (8 + j.val * n' + i.val) 0#64))
      ((List.finRange n').all fun i =>
        (List.finRange p').all fun j => f64IsFinite (ws.getD (8 + j.val * n' + i.val) 0#64)) =
    buildUnifiedProbFromValidated ws n p ng (8 + n * p) hn hp hng
      (fun i j => f64ValRat (ws.getD (8 + j.val * n + i.val) 0#64))
      ((List.finRange n).all fun i =>
        (List.finRange p).all fun j => f64IsFinite (ws.getD (8 + j.val * n + i.val) 0#64)) := by
  subst hnEq hpEq hngEq; rfl

public theorem decodeProbWords_of_copied_tail {pws outPws : List (BitVec 64)}
    {n p ng : Nat}
    (hlen : pws.length * 8 = bwenProbBytesSize n p ng)
    (houtLen : outPws.length = pws.length)
    (hn : 1 ≤ n ∧ n ≤ bwenMaxDim) (hp : 1 ≤ p ∧ p ≤ bwenMaxDim) (hng : ng ≤ p)
    (hmag : pws.getD 0 0#64 = bwenWireMagic)
    (hver : pws.getD 1 0#64 = bwenWireVersion)
    (hnW : (pws.getD 2 0#64).toNat = n)
    (hpW : (pws.getD 3 0#64).toNat = p)
    (hngW : (pws.getD 4 0#64).toNat = ng)
    (hfl : pws.getD 5 0#64 = 0#64)
    (htot : (pws.getD 7 0#64).toNat = bwenProbBytesSize n p ng)
    (hxIn : ∀ (i : Fin n) (j : Fin p), f64IsFinite (pws.getD (8 + j.val * n + i.val) 0#64) = true)
    (hyIn : ∀ i : Fin n, f64IsFinite (pws.getD (8 + n * p + i.val) 0#64) = true)
    (hxOut : ∀ (i : Fin n) (j : Fin p),
      f64IsFinite (outPws.getD (8 + j.val * n + i.val) 0#64) = true)
    (hyOut : ∀ i : Fin n, f64IsFinite (outPws.getD (8 + n * p + i.val) 0#64) = true)
    (htailLp : probNonnegVecOk pws p (8 + n * p + n) = true)
    (htailLn : probNonnegVecOk pws p (8 + n * p + n + p) = true)
    (htailRho : probNonnegVecOk pws p (8 + n * p + n + p + p) = true)
    (htailBox : probBoxOk pws p (8 + n * p + n + p + p + p)
      (8 + n * p + n + p + p + p + p) = true)
    (htailGrp : probGrpOk pws p ng
      (8 + n * p + n + p + p + p + p + p)
      (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8)
      (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8 +
        bwenAlign8 (ng * 4) / 8) = true)
    (hhdrCopy : outPws.take 8 = pws.take 8)
    (htailCopy : outPws.drop (8 + n * p + n) = pws.drop (8 + n * p + n)) :
    ∃ (P Ptilde : UnifiedProb) (hPn : P.n = n) (hPp : P.p = p) (_hPng : P.ng = ng)
      (hN : Ptilde.n = P.n) (hsame : SameRegAndBox P Ptilde),
      decodeProbWords pws = some P ∧
      decodeProbWords outPws = some Ptilde ∧
      (∀ (i : Fin n) (j : Fin p),
        P.X ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
          f64ValRat (pws.getD (8 + j.val * n + i.val) 0#64) ∧
        Ptilde.X ⟨i.val, by omega⟩ ⟨j.val, by have := hsame.hp; omega⟩ =
          f64ValRat (outPws.getD (8 + j.val * n + i.val) 0#64)) ∧
      (∀ i : Fin n,
        P.y ⟨i.val, by omega⟩ = f64ValRat (pws.getD (8 + n * p + i.val) 0#64) ∧
        Ptilde.y ⟨i.val, by omega⟩ = f64ValRat (outPws.getD (8 + n * p + i.val) 0#64)) := by
  have hsz := bwenProbBytesSize_eq_of_valid hn.1 hn.2 hp.1 hp.2 hng
  have hszNe : bwenProbBytesSize n p ng ≠ 0 := by
    rw [hsz]; unfold bwenWireHdrBytes; split <;> omega
  have hpLen8 : 8 ≤ pws.length := by
    rw [hsz] at hlen; unfold bwenWireHdrBytes at hlen; split at hlen <;> omega
  have hgetHdr : ∀ k : Nat, k < 8 → outPws.getD k 0#64 = pws.getD k 0#64 := fun k hk => by
    have h1 := congrArg (fun l => l.getD k 0#64) hhdrCopy
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk] using h1
  have hgetTail : ∀ k : Nat, 8 + n * p + n ≤ k →
      outPws.getD k 0#64 = pws.getD k 0#64 := fun k hk => by
    have h1 := congrArg (fun l => l.getD (k - (8 + n * p + n)) 0#64) htailCopy
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop] at h1
    have hadd : 8 + n * p + n + (k - (8 + n * p + n)) = k := by omega
    rwa [hadd] at h1
  have hmkP : ∀ (ws : List (BitVec 64)),
      ws.length = pws.length →
      (∀ k < 8, ws.getD k 0#64 = pws.getD k 0#64) →
      (∀ k, 8 + n * p + n ≤ k → ws.getD k 0#64 = pws.getD k 0#64) →
      (∀ (i : Fin n) (j : Fin p), f64IsFinite (ws.getD (8 + j.val * n + i.val) 0#64) = true) →
      (∀ i : Fin n, f64IsFinite (ws.getD (8 + n * p + i.val) 0#64) = true) →
      ∃ (Q : UnifiedProb) (hQn : Q.n = n) (hQp : Q.p = p) (hQng : Q.ng = ng),
        decodeProbWords ws = some Q ∧
        (∀ (i : Fin n) (j : Fin p),
          Q.X ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
            f64ValRat (ws.getD (8 + j.val * n + i.val) 0#64)) ∧
        (∀ i : Fin n, Q.y ⟨i.val, by omega⟩ = f64ValRat (ws.getD (8 + n * p + i.val) 0#64)) ∧
        (∀ j : Fin p,
          Q.lamPos ⟨j.val, by omega⟩ = f64ValRat (pws.getD (8 + n * p + n + j.val) 0#64) ∧
          Q.lamNeg ⟨j.val, by omega⟩ = f64ValRat (pws.getD (8 + n * p + n + p + j.val) 0#64) ∧
          Q.rho ⟨j.val, by omega⟩ = f64ValRat (pws.getD (8 + n * p + n + p + p + j.val) 0#64) ∧
          Q.lo ⟨j.val, by omega⟩ =
            (decodeLoBound (pws.getD (8 + n * p + n + p + p + p + j.val) 0#64)).getD none ∧
          Q.hi ⟨j.val, by omega⟩ =
            (decodeHiBound (pws.getD (8 + n * p + n + p + p + p + p + j.val) 0#64)).getD none) ∧
        (∀ k : Fin ((if ng == 0 then 1 else ng) + 1),
          Q.gPtr ⟨k.val, by rw [hQng]; exact k.isLt⟩ =
            probGPtrFn pws p ng (8 + n * p + n + p + p + p + p + p) k) ∧
        (∀ g : Fin (if ng == 0 then 1 else ng),
          Q.gKind ⟨g.val, by rw [hQng]; exact g.isLt⟩ =
            (probGKindOpt pws ng
              (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8) g).getD .bwen ∧
          Q.gWeight ⟨g.val, by rw [hQng]; exact g.isLt⟩ =
            probGWFn pws ng
              (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8 +
                bwenAlign8 (ng * 4) / 8) g) := by
    intro ws hwl hwh hwt hwx hwy
    have hhdr : ws.getD 0 0#64 = bwenWireMagic ∧ ws.getD 1 0#64 = bwenWireVersion ∧
        ws.getD 5 0#64 = 0#64 ∧
        1 ≤ (ws.getD 2 0#64).toNat ∧ (ws.getD 2 0#64).toNat ≤ bwenMaxDim ∧
        1 ≤ (ws.getD 3 0#64).toNat ∧ (ws.getD 3 0#64).toNat ≤ bwenMaxDim ∧
        (ws.getD 4 0#64).toNat ≤ (ws.getD 3 0#64).toNat ∧
        bwenProbBytesSize (ws.getD 2 0#64).toNat (ws.getD 3 0#64).toNat
          (ws.getD 4 0#64).toNat ≠ 0 ∧
        (ws.getD 7 0#64).toNat =
          bwenProbBytesSize (ws.getD 2 0#64).toNat (ws.getD 3 0#64).toNat
            (ws.getD 4 0#64).toNat ∧
        ws.length * 8 =
          bwenProbBytesSize (ws.getD 2 0#64).toNat (ws.getD 3 0#64).toNat
            (ws.getD 4 0#64).toNat := by
      rw [hwh 0 (by omega), hwh 1 (by omega), hwh 2 (by omega), hwh 3 (by omega),
        hwh 4 (by omega), hwh 5 (by omega), hwh 7 (by omega), hnW, hpW, hngW, hwl]
      exact ⟨hmag, hver, hfl, hn.1, hn.2, hp.1, hp.2, hng, hszNe, htot, hlen⟩
    have hxOk : ((List.finRange n).all fun i =>
        (List.finRange p).all fun j =>
          f64IsFinite (ws.getD (8 + j.val * n + i.val) 0#64)) = true :=
      List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => hwx i j
    have hyOk : probYOk ws n (8 + n * p) = true :=
      List.all_eq_true.mpr fun i _ => hwy i
    have hnnEq : ∀ off, 8 + n * p + n ≤ off →
        probNonnegVecOk ws p off = probNonnegVecOk pws p off := fun off ho => by
      unfold probNonnegVecOk; congr 1; funext j; rw [hwt (off + j.val) (by omega)]
    have hboxEq : probBoxOk ws p (8 + n * p + n + p + p + p) (8 + n * p + n + p + p + p + p) =
        probBoxOk pws p (8 + n * p + n + p + p + p) (8 + n * p + n + p + p + p + p) := by
      unfold probBoxOk; congr 1; funext j
      rw [hwt (8 + n * p + n + p + p + p + j.val) (by omega),
        hwt (8 + n * p + n + p + p + p + p + j.val) (by omega)]
    have hgpEq : probGPtrFn ws p ng (8 + n * p + n + p + p + p + p + p) =
        probGPtrFn pws p ng (8 + n * p + n + p + p + p + p + p) := by
      funext k; unfold probGPtrFn
      by_cases h0 : (ng == 0) = true
      · simp only [h0, ↓reduceIte]
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        unfold getU32Word; rw [hwt _ (by omega)]
    have hgkEq : probGKindOpt ws ng
          (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8) =
        probGKindOpt pws ng
          (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8) := by
      funext g; unfold probGKindOpt
      by_cases h0 : (ng == 0) = true
      · simp only [h0, ↓reduceIte]
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        unfold getU32Word; rw [hwt _ (by omega)]
    have hgwEq : probGWFn ws ng
          (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8 +
            bwenAlign8 (ng * 4) / 8) =
        probGWFn pws ng
          (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8 +
            bwenAlign8 (ng * 4) / 8) := by
      funext g; unfold probGWFn
      by_cases h0 : (ng == 0) = true
      · simp only [h0, ↓reduceIte]
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]; rw [hwt _ (by omega)]
    have hgrpEq : probGrpOk ws p ng
          (8 + n * p + n + p + p + p + p + p)
          (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8)
          (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8 +
            bwenAlign8 (ng * 4) / 8) = true := by
      unfold probGrpOk at htailGrp ⊢
      dsimp only at htailGrp ⊢
      rw [hgpEq, hgkEq]
      have hall : (fun g : Fin (if ng == 0 then 1 else ng) =>
            decide (probGPtrFn pws p ng (8 + n * p + n + p + p + p + p + p) g.castSucc <
              probGPtrFn pws p ng (8 + n * p + n + p + p + p + p + p) g.succ) &&
            (probGKindOpt pws ng
              (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8) g).isSome &&
            (if ng == 0 then true else
              let w := ws.getD (8 + n * p + n + p + p + p + p + p +
                bwenAlign8 ((ng + 1) * 4) / 8 + bwenAlign8 (ng * 4) / 8 + g.val) 0#64
              f64IsFinite w && decide (0 ≤ f64ValRat w))) =
          (fun g : Fin (if ng == 0 then 1 else ng) =>
            decide (probGPtrFn pws p ng (8 + n * p + n + p + p + p + p + p) g.castSucc <
              probGPtrFn pws p ng (8 + n * p + n + p + p + p + p + p) g.succ) &&
            (probGKindOpt pws ng
              (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8) g).isSome &&
            (if ng == 0 then true else
              let w := pws.getD (8 + n * p + n + p + p + p + p + p +
                bwenAlign8 ((ng + 1) * 4) / 8 + bwenAlign8 (ng * 4) / 8 + g.val) 0#64
              f64IsFinite w && decide (0 ≤ f64ValRat w))) := by
        funext g; by_cases h0 : (ng == 0) = true
        · simp only [h0, ↓reduceIte]
        · simp only [h0, Bool.false_eq_true, ↓reduceIte]; rw [hwt _ (by omega)]
      rw [hall]; exact htailGrp
    have hlpW : probNonnegVecOk ws p (8 + n * p + n) = true := by
      rw [hnnEq _ (by omega)]; exact htailLp
    have hlnW : probNonnegVecOk ws p (8 + n * p + n + p) = true := by
      rw [hnnEq _ (by omega)]; exact htailLn
    have hrhoW : probNonnegVecOk ws p (8 + n * p + n + p + p) = true := by
      rw [hnnEq _ (by omega)]; exact htailRho
    have hboxW : probBoxOk ws p (8 + n * p + n + p + p + p)
        (8 + n * p + n + p + p + p + p) = true := by
      rw [hboxEq]; exact htailBox
    have hdec : decodeProbWords ws =
        buildUnifiedProbFromValidated ws n p ng (8 + n * p) hn hp hng
          (fun i j => f64ValRat (ws.getD (8 + j.val * n + i.val) 0#64))
          ((List.finRange n).all fun i =>
            (List.finRange p).all fun j =>
              f64IsFinite (ws.getD (8 + j.val * n + i.val) 0#64)) := by
      unfold decodeProbWords
      rw [ite_eq_right (by omega : ¬(ws.length < 8)), dite_eq_left hhdr]
      have hn' : (ws.getD 2 0#64).toNat = n := by rw [hwh 2 (by omega), hnW]
      have hp' : (ws.getD 3 0#64).toNat = p := by rw [hwh 3 (by omega), hpW]
      have hng' : (ws.getD 4 0#64).toNat = ng := by rw [hwh 4 (by omega), hngW]
      exact buildUnifiedProbFromValidated_cast ws hn' hp' hng' hn hp hng _ _ _
    have hbuild : buildUnifiedProbFromValidated ws n p ng (8 + n * p) hn hp hng
        (fun i j => f64ValRat (ws.getD (8 + j.val * n + i.val) 0#64))
        ((List.finRange n).all fun i =>
          (List.finRange p).all fun j => f64IsFinite (ws.getD (8 + j.val * n + i.val) 0#64)) =
        some {
          n := n, p := p, ng := ng, hn := hn, hp := hp, hng := hng,
          X := fun i j => f64ValRat (ws.getD (8 + j.val * n + i.val) 0#64),
          y := fun i => f64ValRat (ws.getD (8 + n * p + i.val) 0#64),
          lamPos := fun j => f64ValRat (ws.getD (8 + n * p + n + j.val) 0#64),
          lamNeg := fun j => f64ValRat (ws.getD (8 + n * p + n + p + j.val) 0#64),
          rho := fun j => f64ValRat (ws.getD (8 + n * p + n + p + p + j.val) 0#64),
          lo := fun j =>
            (decodeLoBound (ws.getD (8 + n * p + n + p + p + p + j.val) 0#64)).getD none,
          hi := fun j =>
            (decodeHiBound (ws.getD (8 + n * p + n + p + p + p + p + j.val) 0#64)).getD none,
          hlamPos := probNonnegVec_sound hlpW,
          hlamNeg := probNonnegVec_sound hlnW,
          hrho := probNonnegVec_sound hrhoW,
          hbox := probBox_sound hboxW,
          gPtr := probGPtrFn ws p ng (8 + n * p + n + p + p + p + p + p),
          gKind := fun g => (probGKindOpt ws ng
            (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8) g).getD .bwen,
          gWeight := probGWFn ws ng
            (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8 +
              bwenAlign8 (ng * 4) / 8),
          hgPtr0 := probGrp_gPtr0 hgrpEq,
          hgPtrLast := probGrp_gPtrLast hgrpEq,
          hgPtrMono := probGrp_gPtrMono hgrpEq,
          hgWeight := probGrp_gWeight hgrpEq } := by
      unfold buildUnifiedProbFromValidated; dsimp only
      exact dite_eq_left ⟨hxOk, hyOk, hlpW, hlnW, hrhoW, hboxW, hgrpEq⟩
    refine ⟨_, rfl, rfl, rfl, hdec.trans hbuild, fun _ _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
    · intro j; dsimp only
      exact ⟨by rw [hwt _ (by omega)], by rw [hwt _ (by omega)], by rw [hwt _ (by omega)],
        by rw [hwt _ (by omega)], by rw [hwt _ (by omega)]⟩
    · intro k; dsimp only; exact congrFun hgpEq k
    · intro g; dsimp only; exact ⟨congrArg (·.getD .bwen) (congrFun hgkEq g), congrFun hgwEq g⟩
  obtain ⟨P, hPn, hPp, hPng, hdecP, hPX, hPy, hPreg, hPgp, hPgk⟩ :=
    hmkP pws rfl (fun _ _ => rfl) (fun _ _ => rfl) hxIn hyIn
  obtain ⟨Pt, hPtn, hPtp, hPtng, hdecPt, hPtX, hPty, hPtreg, hPtgp, hPtgk⟩ :=
    hmkP outPws houtLen hgetHdr hgetTail hxOut hyOut
  have hsame : SameRegAndBox P Pt := by
    refine ⟨hPtp.trans hPp.symm, hPtng.trans hPng.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; exact (hPtreg ⟨j.val, by omega⟩).1.trans (hPreg ⟨j.val, by omega⟩).1.symm
    · intro j; exact (hPtreg ⟨j.val, by omega⟩).2.1.trans (hPreg ⟨j.val, by omega⟩).2.1.symm
    · intro j; exact (hPtreg ⟨j.val, by omega⟩).2.2.1.trans (hPreg ⟨j.val, by omega⟩).2.2.1.symm
    · intro j
      exact (hPtreg ⟨j.val, by omega⟩).2.2.2.1.trans (hPreg ⟨j.val, by omega⟩).2.2.2.1.symm
    · intro j
      exact (hPtreg ⟨j.val, by omega⟩).2.2.2.2.trans (hPreg ⟨j.val, by omega⟩).2.2.2.2.symm
    · intro k
      have hk : k.val < (if ng == 0 then 1 else ng) + 1 := by
        dsimp only [UnifiedProb.effNg] at k; rw [← hPng]; exact k.isLt
      exact (hPtgp ⟨k.val, hk⟩).trans (hPgp ⟨k.val, hk⟩).symm
    · intro g
      have hg : g.val < if ng == 0 then 1 else ng := by
        dsimp only [UnifiedProb.effNg] at g; rw [← hPng]; exact g.isLt
      exact (hPtgk ⟨g.val, hg⟩).1.trans (hPgk ⟨g.val, hg⟩).1.symm
    · intro g
      have hg : g.val < if ng == 0 then 1 else ng := by
        dsimp only [UnifiedProb.effNg] at g; rw [← hPng]; exact g.isLt
      exact (hPtgk ⟨g.val, hg⟩).2.trans (hPgk ⟨g.val, hg⟩).2.symm
  exact ⟨P, Pt, hPn, hPp, hPng, hPtn.trans hPn.symm, hsame, hdecP, hdecPt,
    fun i j => ⟨hPX i j, hPtX i j⟩, fun i => ⟨hPy i, hPty i⟩⟩

end

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Helpers
