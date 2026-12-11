/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.QqbarRoots
public import LeanQbe.T.Examples.Flint.Spec.QqbarRootsFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsHeap
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsSturmCore
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.Repack
meta import LeanQbe.T.Logic.C0Grind
meta import LeanQbe.T.Logic.FrameCalcExt.MonoPool

/-!
# FrameCalc WP Proof for `qqbar_sturm_isolate_dfs` (Fn 11) Helpers
(`Proofs/QqbarRootsDfsHelpers.lean`)

Verified FrameCalc WP proof (`set_option framecalc.check true`, `<= std3`, `0` `sorry`) for:
- Fn 11: `qqbar_sturm_isolate_dfs` (`qqbarSturmIsolateDfsSpec`)

Proves total termination via `wp_loop_group` with an exact Sturm variation + halving-steps
measure, strictly ascending disjoint IVT isolating intervals, unique real roots, refined
`AcbAt` enclosures, completeness over all real roots via `sturm_roots_complete`, and complete
arena/scratch frame reclamation.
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
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.QqbarRootsDeps
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## Private DFS Stack Representation, Measure, & Transition Lemmas -/

structure DfsItem where
  lo : Rat
  hi : Rat
  vlo : Nat
  vhi : Nat

@[expose] def dfsSumVar (stk : List DfsItem) : Nat :=
  (stk.map fun e => e.vlo - e.vhi).sum

@[expose] noncomputable def dfsSumSteps (δ : Rat) (hδ : 0 < δ) (stk : List DfsItem) : Nat :=
  (stk.map fun e => ratHalvingSteps δ hδ (e.hi - e.lo)).sum

@[expose] noncomputable def dfsMeasure (δ : Rat) (hδ : 0 <
  δ) (W : Nat) (stk : List DfsItem) : Nat :=
  (2 * dfsSumVar stk - stk.length) * (3 * W + 4) + dfsSumSteps δ hδ stk + 1

@[expose] def DfsItemWf (P : FmpzPoly) (S : List FmpzPoly) (B : Int) (e : DfsItem) : Prop :=
  ((-B : Int) : Rat) ≤ e.lo ∧ e.lo < e.hi ∧ e.hi ≤ (B : Rat) ∧
  evalZPoly P e.lo ≠ 0 ∧ evalZPoly P e.hi ≠ 0 ∧
  e.vlo = sturmVarList S e.lo ∧ e.vhi = sturmVarList S e.hi ∧
  e.vhi < e.vlo

@[expose] def DfsStackWf (P : FmpzPoly) (S : List FmpzPoly) (B : Int) (stk : List DfsItem) : Prop :=
  (∀ e ∈ stk, DfsItemWf P S B e) ∧
  (∀ (i j : Nat) (hi : i < stk.length) (hj : j < stk.length),
    i < j → (stk[j]'hj).hi ≤ (stk[i]'hi).lo)

@[expose] def DfsOutWf (P : FmpzPoly) (ivals : List (Rat × Rat)) (encs : List AcbVal)
    (rs : List CReal) : Prop :=
  ∃ (_ : ivals.length = rs.length) (_ : encs.length = rs.length),
    (∀ (i : Nat) (hi : i < rs.length),
      let iv := ivals[i]'(by omega)
      let r := rs[i]'hi
      let enc := encs[i]'(by omega)
      iv.1 < iv.2 ∧ evalZPoly P iv.1 * evalZPoly P iv.2 < 0 ∧
      CReal.ofRat iv.1 < r ∧ r < CReal.ofRat iv.2 ∧ evalZPolyC P (r, 0) = (0, 0) ∧
      (∀ r2 : CReal, CReal.ofRat iv.1 ≤ r2 → r2 ≤ CReal.ofRat iv.2 →
        evalZPolyC P (r2, 0) = (0, 0) → r2 = r) ∧
      enc.contains (r, 0) ∧
      (∀ w : CComplex, enc.contains w → evalZPolyC P w = (0, 0) → w = (r, 0))) ∧
    (∀ (i j : Nat) (hi : i < ivals.length) (hj : j < ivals.length),
      i < j → (ivals[i]'hi).2 < (ivals[j]'hj).1)

@[expose] def DfsOutLeftOfStack (ivals : List (Rat × Rat)) (stk : List DfsItem) : Prop :=
  ∀ (i : Nat) (hi : i < ivals.length) (k : Nat) (hk : k < stk.length),
    (ivals[i]'hi).2 < (stk[k]'hk).lo

@[expose] def DfsVStackWf (stk : List DfsItem) (wsV : List (BitVec 64)) : Prop :=
  ∀ (k : Nat) (hk : k < stk.length) (h2 : 2 * k + 1 < wsV.length),
    wsV[2 * k]'(by omega) = BitVec.ofNat 64 (stk[k]'hk).vlo ∧
    wsV[2 * k + 1]'h2 = BitVec.ofNat 64 (stk[k]'hk).vhi

theorem dfsSumVar_ge_len {P : FmpzPoly} {S : List FmpzPoly} {B : Int}
    {stk : List DfsItem} (hwf : ∀ e ∈ stk, DfsItemWf P S B e) :
    stk.length ≤ dfsSumVar stk := by
  induction stk with
  | nil => simp [dfsSumVar]
  | cons e rest ih =>
    have he := hwf e (List.mem_cons_self ..)
    have hr := ih fun x hx => hwf x (List.mem_cons_of_mem e hx)
    simp only [dfsSumVar, List.map_cons, List.sum_cons, List.length_cons] at *
    have : 1 ≤ e.vlo - e.vhi := by have := he.2.2.2.2.2.2.2; omega
    omega

theorem dfsSumVar_append (a b : List DfsItem) :
    dfsSumVar (a ++ b) = dfsSumVar a + dfsSumVar b := by
  simp [dfsSumVar, List.map_append, List.sum_append]

theorem dfsSumSteps_append (δ : Rat) (hδ : 0 < δ) (a b : List DfsItem) :
    dfsSumSteps δ hδ (a ++ b) = dfsSumSteps δ hδ a + dfsSumSteps δ hδ b := by
  simp [dfsSumSteps, List.map_append, List.sum_append]

theorem dfs_item_steps_le {P : FmpzPoly} {S : List FmpzPoly} {B : Int}
    {δ : Rat} (hδ : 0 < δ) {e : DfsItem} (he : DfsItemWf P S B e) :
    ratHalvingSteps δ hδ (e.hi - e.lo) ≤ ratHalvingSteps δ hδ ((2 * B : Int) : Rat) := by
  apply ratHalvingSteps_mono δ hδ
  have h1 := he.1; have h2 := he.2.2.1
  have hcast : ((2 * B : Int) : Rat) = (B : Rat) - ((-B : Int) : Rat) := by
    rw [Rat.intCast_mul, Rat.intCast_neg]; grind
  rw [hcast]; grind

theorem dfs_measure_pop_leaf {P : FmpzPoly} {S : List FmpzPoly} {B : Int}
    {δ : Rat} (hδ : 0 < δ) {W : Nat} {rest : List DfsItem} {top : DfsItem}
    (hrest : ∀ e ∈ rest, DfsItemWf P S B e) (htop : top.vlo - top.vhi = 1) :
    dfsMeasure δ hδ W rest < dfsMeasure δ hδ W (rest ++ [top]) := by
  have hge := dfsSumVar_ge_len hrest
  unfold dfsMeasure
  rw [dfsSumVar_append, dfsSumSteps_append, List.length_append, List.length_singleton]
  have hv1 : dfsSumVar [top] = 1 := by simp [dfsSumVar, htop]
  rw [hv1]
  have hsub : (2 * dfsSumVar rest - rest.length) + 1 =
      2 * (dfsSumVar rest + 1) - (rest.length + 1) := by omega
  rw [← hsub, Nat.add_mul, Nat.one_mul]; omega

theorem dfs_measure_split_one {P : FmpzPoly} {S : List FmpzPoly} {B : Int}
    {δ : Rat} (hδ : 0 < δ) {W : Nat} {rest : List DfsItem} {top n1 : DfsItem}
    (_ : ∀ e ∈ rest, DfsItemWf P S B e)
    (hvar : n1.vlo - n1.vhi = top.vlo - top.vhi)
    (hgt : δ < top.hi - top.lo)
    (hhalf : n1.hi - n1.lo ≤ (top.hi - top.lo) / 2) :
    dfsMeasure δ hδ W (rest ++ [n1]) < dfsMeasure δ hδ W (rest ++ [top]) := by
  have hlt := ratHalvingSteps_half_lt δ hδ hgt hhalf
  unfold dfsMeasure
  rw [dfsSumVar_append, dfsSumVar_append, dfsSumSteps_append, dfsSumSteps_append,
    List.length_append, List.length_append, List.length_singleton, List.length_singleton]
  have hvEq : dfsSumVar [n1] = dfsSumVar [top] := by simp [dfsSumVar, hvar]
  have hsLt : dfsSumSteps δ hδ [n1] < dfsSumSteps δ hδ [top] := by simp [dfsSumSteps]; exact hlt
  rw [hvEq]; omega

theorem dfs_measure_split_two {P : FmpzPoly} {S : List FmpzPoly} {B : Int}
    {δ : Rat} (hδ : 0 < δ) {rest : List DfsItem} {top n1 n2 : DfsItem}
    (hrest : ∀ e ∈ rest, DfsItemWf P S B e)
    (hn1 : DfsItemWf P S B n1) (hn2 : DfsItemWf P S B n2)
    (hvar : (n1.vlo - n1.vhi) + (n2.vlo - n2.vhi) = top.vlo - top.vhi) :
    let W := ratHalvingSteps δ hδ ((2 * B : Int) : Rat)
    dfsMeasure δ hδ W (rest ++ [n1, n2]) < dfsMeasure δ hδ W (rest ++ [top]) := by
  intro W
  have hge := dfsSumVar_ge_len hrest
  have hs1 : ratHalvingSteps δ hδ (n1.hi - n1.lo) ≤ W := dfs_item_steps_le hδ hn1
  have hs2 : ratHalvingSteps δ hδ (n2.hi - n2.lo) ≤ W := dfs_item_steps_le hδ hn2
  have hv1 : 1 ≤ n1.vlo - n1.vhi := by have := hn1.2.2.2.2.2.2.2; omega
  have hv2 : 1 ≤ n2.vlo - n2.vhi := by have := hn2.2.2.2.2.2.2.2; omega
  unfold dfsMeasure
  rw [dfsSumVar_append, dfsSumVar_append, dfsSumSteps_append, dfsSumSteps_append,
    List.length_append, List.length_append]
  have hvEq : dfsSumVar [n1, n2] = dfsSumVar [top] := by simp [dfsSumVar]; omega
  have hstLe : dfsSumSteps δ hδ [n1, n2] ≤ 2 * W := by simp [dfsSumSteps]; omega
  have htopV : 2 ≤ dfsSumVar [top] := by simp [dfsSumVar]; omega
  have hl1 : [n1, n2].length = 2 := rfl
  have hl2 : [top].length = 1 := rfl
  rw [hvEq, hl1, hl2]
  have hsum : (2 * (dfsSumVar rest + dfsSumVar [top]) - (rest.length + 2)) + 1 =
      2 * (dfsSumVar rest + dfsSumVar [top]) - (rest.length + 1) := by omega
  have hmul : (2 * (dfsSumVar rest + dfsSumVar [top]) - (rest.length + 2)) * (3 * W + 4) +
      (3 * W + 4) =
      (2 * (dfsSumVar rest + dfsSumVar [top]) - (rest.length + 1)) * (3 * W + 4) := by
    rw [← hsum, Nat.add_mul, Nat.one_mul]
  omega

theorem dfs_measure_split_three {P : FmpzPoly} {S : List FmpzPoly} {B : Int}
    {δ : Rat} (hδ : 0 < δ) {rest : List DfsItem} {top n1 n2 n3 : DfsItem}
    (hrest : ∀ e ∈ rest, DfsItemWf P S B e)
    (hn1 : DfsItemWf P S B n1) (hn2 : DfsItemWf P S B n2) (hn3 : DfsItemWf P S B n3)
    (hvar : (n1.vlo - n1.vhi) + (n2.vlo - n2.vhi) + (n3.vlo - n3.vhi) = top.vlo - top.vhi) :
    let W := ratHalvingSteps δ hδ ((2 * B : Int) : Rat)
    dfsMeasure δ hδ W (rest ++ [n1, n2, n3]) < dfsMeasure δ hδ W (rest ++ [top]) := by
  intro W
  have hge := dfsSumVar_ge_len hrest
  have hs1 : ratHalvingSteps δ hδ (n1.hi - n1.lo) ≤ W := dfs_item_steps_le hδ hn1
  have hs2 : ratHalvingSteps δ hδ (n2.hi - n2.lo) ≤ W := dfs_item_steps_le hδ hn2
  have hs3 : ratHalvingSteps δ hδ (n3.hi - n3.lo) ≤ W := dfs_item_steps_le hδ hn3
  have hv1 : 1 ≤ n1.vlo - n1.vhi := by have := hn1.2.2.2.2.2.2.2; omega
  have hv2 : 1 ≤ n2.vlo - n2.vhi := by have := hn2.2.2.2.2.2.2; omega
  have hv3 : 1 ≤ n3.vlo - n3.vhi := by have := hn3.2.2.2.2.2.2.2; omega
  unfold dfsMeasure
  rw [dfsSumVar_append, dfsSumVar_append, dfsSumSteps_append, dfsSumSteps_append,
    List.length_append, List.length_append]
  have hvEq : dfsSumVar [n1, n2, n3] = dfsSumVar [top] := by simp [dfsSumVar]; omega
  have hstLe : dfsSumSteps δ hδ [n1, n2, n3] ≤ 3 * W := by simp [dfsSumSteps]; omega
  have htopV : 3 ≤ dfsSumVar [top] := by simp [dfsSumVar]; omega
  have hl1 : [n1, n2, n3].length = 3 := rfl
  have hl2 : [top].length = 1 := rfl
  rw [hvEq, hl1, hl2]
  have hsum : (2 * (dfsSumVar rest + dfsSumVar [top]) - (rest.length + 3)) + 2 =
      2 * (dfsSumVar rest + dfsSumVar [top]) - (rest.length + 1) := by omega
  have hmul : (2 * (dfsSumVar rest + dfsSumVar [top]) - (rest.length + 3)) * (3 * W + 4) +
      2 * (3 * W + 4) =
      (2 * (dfsSumVar rest + dfsSumVar [top]) - (rest.length + 1)) * (3 * W + 4) := by
    rw [← hsum, Nat.add_mul]
  omega

theorem dfs_out_nodup {P : FmpzPoly} {ivals : List (Rat × Rat)} {encs : List AcbVal}
    {rs : List CReal} (h : DfsOutWf P ivals encs rs) : rs.Nodup := by
  obtain ⟨hivL, _, hEach, hAsc⟩ := h
  have hdist : ∀ (i j : Nat) (hi : i < rs.length) (hj : j < rs.length),
      i ≠ j → rs[i]'hi ≠ rs[j]'hj := by
    intro i j hi hj hne heq
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := (hEach i hi).2.2.2.1
      have h2 := (hEach j hj).2.2.1
      have h3 : CReal.ofRat (ivals[i]'(by omega)).2 < CReal.ofRat (ivals[j]'(by omega)).1 :=
        (CReal.ofRat_lt_iff _ _).mpr (hAsc i j (by omega) (by omega) hlt)
      rw [heq] at h1; grind
    · have h1 := (hEach j hj).2.2.2.1
      have h2 := (hEach i hi).2.2.1
      have h3 : CReal.ofRat (ivals[j]'(by omega)).2 < CReal.ofRat (ivals[i]'(by omega)).1 :=
        (CReal.ofRat_lt_iff _ _).mpr (hAsc j i (by omega) (by omega) hgt)
      rw [← heq] at h1; grind
  have haux : ∀ (l : List CReal),
      (∀ i j (hi : i < l.length) (hj : j < l.length), i ≠ j → l[i]'hi ≠ l[j]'hj) → l.Nodup := by
    intro l; induction l with
    | nil => intro _; exact List.nodup_nil
    | cons a as ih =>
      intro hd
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih fun i j hi hj hne =>
        hd (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)⟩
      obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hm
      exact hd 0 (k + 1) (by simp) (by simp; omega) (by omega) heq.symm
  exact haux rs hdist

theorem dfs_region128_to_bigRatSlots8 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 128 ⋆ R) m) :
    (BigRat.Slot p ⋆ BigRat.Slot (p + 16#64) ⋆ BigRat.Slot (p + 32#64) ⋆
     BigRat.Slot (p + 48#64) ⋆ BigRat.Slot (p + 64#64) ⋆ BigRat.Slot (p + 80#64) ⋆
     BigRat.Slot (p + 96#64) ⋆ BigRat.Slot (p + 112#64) ⋆ R) m := by
  have h1 := region_to_bigRatSlotsAt 8 p (by decide)
    (by framecalc using hm : (region p (16 * 8) ⋆ R) m)
  simp only [BigRatSlotsAt] at h1
  have a2 : p + 16#64 + 16#64 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : p + 32#64 + 16#64 = p + 48#64 := by rw [BitVec.add_assoc]; rfl
  have a4 : p + 48#64 + 16#64 = p + 64#64 := by rw [BitVec.add_assoc]; rfl
  have a5 : p + 64#64 + 16#64 = p + 80#64 := by rw [BitVec.add_assoc]; rfl
  have a6 : p + 80#64 + 16#64 = p + 96#64 := by rw [BitVec.add_assoc]; rfl
  have a7 : p + 96#64 + 16#64 = p + 112#64 := by rw [BitVec.add_assoc]; rfl
  rw [a2, a3, a4, a5, a6, a7] at h1; framecalc using h1

theorem dfs_bigRatSlots8_to_region128 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.Slot p ⋆ BigRat.Slot (p + 16#64) ⋆ BigRat.Slot (p + 32#64) ⋆
     BigRat.Slot (p + 48#64) ⋆ BigRat.Slot (p + 64#64) ⋆ BigRat.Slot (p + 80#64) ⋆
     BigRat.Slot (p + 96#64) ⋆ BigRat.Slot (p + 112#64) ⋆ R) m) : (region p 128 ⋆ R) m := by
  have a2 : p + 16#64 + 16#64 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : p + 32#64 + 16#64 = p + 48#64 := by rw [BitVec.add_assoc]; rfl
  have a4 : p + 48#64 + 16#64 = p + 64#64 := by rw [BitVec.add_assoc]; rfl
  have a5 : p + 64#64 + 16#64 = p + 80#64 := by rw [BitVec.add_assoc]; rfl
  have a6 : p + 80#64 + 16#64 = p + 96#64 := by rw [BitVec.add_assoc]; rfl
  have a7 : p + 96#64 + 16#64 = p + 112#64 := by rw [BitVec.add_assoc]; rfl
  have h1 : (BigRatSlotsAt p 8 ⋆ R) m := by
    simp only [BigRatSlotsAt]; rw [a2, a3, a4, a5, a6, a7]; framecalc using hm
  exact bigRatSlotsAt_to_region 8 p (by decide) h1

theorem dfs_v_st_split2 {vStPtr : BitVec 64} {wsV : List (BitVec 64)} {k : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hk : 2 * k + 1 < wsV.length)
    (hm : (array64 vStPtr wsV ⋆ R) m) :
    (array64 vStPtr (wsV.take (2 * k)) ⋆
     cell64 (vStPtr + BitVec.ofNat 64 (16 * k)) (wsV[2 * k]'(by omega)) ⋆
     cell64 (vStPtr + BitVec.ofNat 64 (16 * k + 8)) (wsV[2 * k + 1]'hk) ⋆
     array64 (vStPtr + BitVec.ofNat 64 (16 * k + 16)) (wsV.drop (2 * k + 2)) ⋆ R) m := by
  have h1 : wsV = wsV.take (2 * k) ++ [wsV[2 * k]'(by
    omega), wsV[2 * k + 1]'hk] ++ wsV.drop (2 * k + 2) := by
    have hD : wsV.drop (2 * k) = wsV[2 * k]'(by
      omega) :: wsV[2 * k + 1]'hk :: wsV.drop (2 * k + 2) := by
      rw [List.drop_eq_getElem_cons (by omega : 2 * k < wsV.length), List.drop_eq_getElem_cons hk]
    calc wsV = wsV.take (2 * k) ++ wsV.drop (2 * k) := (List.take_append_drop (2 * k) wsV).symm
      _ = wsV.take (2 * k) ++ [wsV[2 * k]'(by omega), wsV[2 * k + 1]'hk] ++ wsV.drop (2 * k + 2) :=
        by
        rw [hD]; simp [List.append_assoc]
  rw [h1, array64_append, array64_append] at hm
  simp only [array64] at hm
  have ht : (wsV.take (2 * k)).length = 2 * k := by simp; omega
  have h8 : 8 * (2 * k) = 16 * k := by omega
  have ha1 : vStPtr + BitVec.ofNat 64 (16 * k) + 8 = vStPtr + BitVec.ofNat 64 (16 * k + 8) := by
    rw [BitVec.add_assoc, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  have ha2 : 8 * (wsV.take (2 * k) ++ [wsV[2 * k]'(by
    omega), wsV[2 * k + 1]'hk]).length = 16 * k + 16 := by
    simp [ht]; omega
  rw [ha2, ht, h8, ha1] at hm
  framecalc using hm

theorem dfs_v_st_merge2 {vStPtr : BitVec 64} {wsV : List (BitVec 64)} {k : Nat}
    {v0 v1 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} (hk : 2 * k + 1 < wsV.length)
    (hm : (array64 vStPtr (wsV.take (2 * k)) ⋆
      cell64 (vStPtr + BitVec.ofNat 64 (16 * k)) v0 ⋆
      cell64 (vStPtr + BitVec.ofNat 64 (16 * k + 8)) v1 ⋆
      array64 (vStPtr + BitVec.ofNat 64 (16 * k + 16)) (wsV.drop (2 * k + 2)) ⋆ R) m) :
    let wsV' := (wsV.set (2 * k) v0).set (2 * k + 1) v1
    wsV'.length = wsV.length ∧ (array64 vStPtr wsV' ⋆ R) m := by
  intro wsV'
  have hlen : wsV'.length = wsV.length := by simp [wsV']
  refine ⟨hlen, ?_⟩
  have heq : wsV' = wsV.take (2 * k) ++ [v0, v1] ++ wsV.drop (2 * k + 2) := by
    apply List.ext_getElem
    · simp [wsV']; omega
    · intro idx hi1 hi2
      have hiL : idx < wsV.length := by simp [wsV'] at hi1; exact hi1
      by_cases hlt : idx < 2 * k
      · simp only [wsV', List.getElem_set, show 2 * k + 1 ≠ idx by omega,
          show 2 * k ≠ idx by omega, ↓reduceIte]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_take]
      · by_cases he0 : idx = 2 * k
        · subst he0
          simp only [wsV', List.getElem_set, show 2 * k + 1 ≠ 2 * k by omega, ↓reduceIte]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp [show 2 * k - min (2 * k) wsV.length = 0 by omega]
        · by_cases he1 : idx = 2 * k + 1
          · subst he1
            simp only [wsV', List.getElem_set, ↓reduceIte]
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by
              simp; omega)]
            simp [show 2 * k + 1 - min (2 * k) wsV.length = 1 by omega]
          · simp only [wsV', List.getElem_set, show 2 * k + 1 ≠ idx by omega,
              show 2 * k ≠ idx by omega, ↓reduceIte]
            rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
            congr 1; simp; omega
  rw [heq, array64_append, array64_append]
  simp only [array64]
  have ht : (wsV.take (2 * k)).length = 2 * k := by simp; omega
  have ha1 : vStPtr + BitVec.ofNat 64 (8 * (2 * k)) + 8 = vStPtr + BitVec.ofNat 64 (16 * k + 8) :=
    by
    rw [show 8 * (2 * k) = 16 * k by omega, BitVec.add_assoc,
      show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  have ha2 : 8 * ((wsV.take (2 * k) ++ [v0, v1]).length) = 16 * k + 16 := by simp [ht]; omega
  rw [ha2, ht, ha1, show 8 * (2 * k) = 16 * k by omega]
  framecalc using hm

theorem dfs_vStackWf_push {stk : List DfsItem} {wsV : List (BitVec 64)}
    {e : DfsItem} (hWf : DfsVStackWf stk wsV) (hlen : 2 * stk.length + 1 < wsV.length) :
    DfsVStackWf (stk ++ [e]) ((wsV.set (2 * stk.length) (BitVec.ofNat 64 e.vlo)).set
      (2 * stk.length + 1) (BitVec.ofNat 64 e.vhi)) := by
  intro k hk h2
  simp only [List.length_append, List.length_singleton] at hk
  by_cases hlt : k < stk.length
  · have h2old : 2 * k + 1 < wsV.length := by omega
    have hOld := hWf k hlt h2old
    rw [List.getElem_append_left hlt]
    simp only [List.getElem_set, show 2 * stk.length + 1 ≠ 2 * k by omega,
      show 2 * stk.length ≠ 2 * k by omega, show 2 * stk.length + 1 ≠ 2 * k + 1 by omega,
      show 2 * stk.length ≠ 2 * k + 1 by omega, ↓reduceIte]
    exact hOld
  · have heq : k = stk.length := by omega
    subst heq
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp

theorem dfs_push_call {rs : List Ty} {Γ : Env}
    (hPush : Γ.Has "qqbar_sturm_push" qqbarSturmPushSpec)
    {st : PoolState} {ivStPtr vStPtr loPtr hiPtr sp : BitVec 64}
    {stk : List DfsItem} {wsV : List (BitVec 64)} {stCap : Nat}
    {qLo qHi : Rat} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [] → Expr Val Cont rs}
    (hwf : st.Wf) (hspLen : stk.length = sp.toNat) (hspLt : sp.toNat < stCap)
    (hstCapLt : stCap < 2 ^ 56) (hwsLen : wsV.length = 2 * stCap)
    (hm : (QqbarIsoIntervalArrayAt st ivStPtr (stk.map fun e => (e.lo, e.hi)) ⋆
      QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * sp.toNat)) (stCap - sp.toNat) ⋆
      array64 vStPtr wsV ⋆ BigRat.AtRat st loPtr qLo ⋆ BigRat.AtRat st hiPtr qHi ⋆ R) m)
    (hK : ∀ m' : Mem 64,
      (QqbarIsoIntervalArrayAt st ivStPtr (stk.map (fun e => (e.lo, e.hi)) ++ [(qLo, qHi)]) ⋆
       QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * (sp.toNat + 1))) (stCap -
         (sp.toNat + 1)) ⋆
       array64 vStPtr (wsV.take (2 * sp.toNat)) ⋆
       cell64 (vStPtr + BitVec.ofNat 64 (16 * sp.toNat)) 0#64 ⋆
       cell64 (vStPtr + BitVec.ofNat 64 (16 * sp.toNat + 8)) 0#64 ⋆
       array64 (vStPtr + BitVec.ofNat 64 (16 * sp.toNat + 16)) (wsV.drop (2 * sp.toNat + 2)) ⋆
       BigRat.AtRat st loPtr qLo ⋆ BigRat.AtRat st hiPtr qHi ⋆ R) m' →
        wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := []) "qqbar_sturm_push"
      (Arg.var ivStPtr, Arg.var vStPtr, Arg.var sp, Arg.var loPtr, Arg.var hiPtr, ()) k) m := by
  have h2k : 2 * sp.toNat + 1 < wsV.length := by omega
  have hIvSp : QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * sp.toNat)) (stCap -
    sp.toNat) =
      (QqbarIsoIntervalSlot (ivStPtr + BitVec.ofNat 64 (32 * sp.toNat)) ⋆
       QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * (sp.toNat + 1))) (stCap -
         (sp.toNat + 1))) := by
    have hn : stCap - sp.toNat = (stCap - (sp.toNat + 1)) + 1 := by omega
    conv => lhs; rw [hn]
    change QqbarIsoIntervalSlot (ivStPtr + BitVec.ofNat 64 (32 * sp.toNat)) ⋆
      QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * sp.toNat) + 32#64) (stCap -
        (sp.toNat + 1)) = _
    rw [BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
      ← BitVec.ofNat_add, show 32 * sp.toNat + 32 = 32 * (sp.toNat + 1) by omega]
  rw [hIvSp] at hm
  have hVsp := dfs_v_st_split2 h2k (by framecalc using hm : (array64 vStPtr wsV ⋆ _) m)
  refine wp_call_spec hPush ?_; dsimp only [vals, Arg.val]
  refine ⟨st, qLo, qHi, wsV[2 * sp.toNat]'(by omega), wsV[2 * sp.toNat + 1]'h2k, _,
    hwf, by omega, by framecalc using hVsp, fun m1 hm1 => ?_⟩
  have hIvApp :=
    (qqbarIsoIntervalArrayAt_append_one (st := st) (ivs := stk.map fun e => (e.lo, e.hi))
    (iv := (qLo, qHi)) (p := ivStPtr) (m := m1)).mp
    (by rw [List.length_map, hspLen]; framecalc using hm1)
  exact hK m1 (by framecalc using hIvApp)

theorem dfs_conserves_bump {ar0 : ArenaState} {al : Nat} {d : BitVec 64 → Prop}
    (hd : ∀ k, d k ↔ inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) al k) :
    ar0.Conserves (ar0.bump al) (fun _ => False) d := by
  intro k
  have hr1 : (ar0.bump al).retired k ↔ ar0.retired k := Iff.rfl
  have hdel : ar0.Delta (ar0.bump al) k ↔ inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) al k := by
    simp only [ArenaState.Delta, ArenaState.bump]; rw [show ar0.top + al - ar0.top = al by omega]
  have hdk := hd k; grind

theorem dfs_conserves_merge {ar0 ar1 ar2 : ArenaState} {d0 d1 d2 : BitVec 64 → Prop}
    (hwf2 : ar2.Wf) (h12 : ar0.Extends ar1) (h23 : ar1.Extends ar2)
    (hc1 : ar0.Conserves ar1 d0 d1)
    (hc2 : ar1.Conserves ar2 (fun _ => False) d2) :
    ar0.Conserves ar2 d0 (fun k => d1 k ∨ d2 k) := by
  intro k
  have h1 := hc1 k; have h2 := hc2 k
  have hcap2 : ar2.top < 2 ^ 58 := by have := hwf2.1; have := hwf2.2.1; omega
  have hd : ar0.Delta ar2 k ↔ ar0.Delta ar1 k ∨ ar1.Delta ar2 k := by
    unfold ArenaState.Delta
    have hbuf1 : ar1.bufPtr = ar0.bufPtr := h12.1
    have htop1 : ar0.top ≤ ar1.top := h12.2.2.1
    have htop2 : ar1.top ≤ ar2.top := h23.2.2.1
    rw [hbuf1]
    have hsum : ar2.top - ar0.top = (ar1.top - ar0.top) + (ar2.top - ar1.top) := by omega
    rw [hsum, inRange_add_iff (by omega)]
    have hadd : ar0.bufPtr + BitVec.ofNat 64 ar0.top + BitVec.ofNat 64 (ar1.top - ar0.top) =
        ar0.bufPtr + BitVec.ofNat 64 ar1.top := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    rw [hadd]
  grind

theorem dfs_qqbarCtx_enter_frame {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ R) m) :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar.clearRetired scrPtr scrCap ⋆
     MemDom ar.retired ⋆ R) m := by
  obtain ⟨h1, h2, h3, hu⟩ := qqbarCtxPtrs_unpack hm
  have hP : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar ⋆
      cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆
      cell64 (arbPtr + 8#64) scrPtr ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
      region scrPtr scrCap ⋆ R) m := by unfold FlintPolyCtxPtrs; framecalc using hu
  have hE := flintPolyCtxPtrs_enter_frame (by framecalc using hP :
    (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar ⋆ _) m)
  unfold FlintPolyCtxPtrs at hE
  have hPk := qqbarCtxPtrs_pack h1 h2 h3 (by framecalc using hE :
    (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
     cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st ⋆
     FlintArenaAt arenaPtr ar.clearRetired ⋆ region scrPtr scrCap ⋆ (MemDom ar.retired ⋆ R)) m)
  framecalc using hPk

theorem dfs_qqbarCtx_release_frame {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar0 ar1 : ArenaState} {dDead : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hwf1 : ar1.Wf) (hExt : ar0.clearRetired.Extends ar1)
    (hCons : ar0.clearRetired.Conserves ar1 (fun _ => False) dDead)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar1 scrPtr scrCap ⋆
      MemDom dDead ⋆ MemDom ar0.retired ⋆ R) m) :
    storeOk m i64 (arenaPtr + 8#64) ∧
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar0 scrPtr scrCap ⋆ R)
      (storeMem m i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar0.top)) := by
  obtain ⟨h1, h2, h3, hu⟩ := qqbarCtxPtrs_unpack (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar1 scrPtr scrCap ⋆ _) m)
  have hP : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar1 ⋆ MemDom dDead ⋆ MemDom ar0.retired ⋆
      cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆
      cell64 (arbPtr + 8#64) scrPtr ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
      region scrPtr scrCap ⋆ R) m := by unfold FlintPolyCtxPtrs; framecalc using hu
  have hcov : ∀ k, (dDead k ∨ ar1.retired k) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar1.top - ar0.top) k := fun k => by
    have hc := hCons k; unfold ArenaState.Delta ArenaState.clearRetired at hc
    simp only [false_or] at hc
    exact hc
  obtain ⟨hs, mRel⟩ := flintPolyCtxPtrs_release_frame (ctx := polyPtr) (pool := poolPtr)
    (arena := arenaPtr) (ar0 := ar0) (arF := ar1) hwf1
    hExt.1 hExt.2.1 hExt.2.2.1 hcov (by framecalc using hP :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar1 ⋆ MemDom dDead ⋆ MemDom ar0.retired ⋆
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆
         cell64 (arbPtr + 8#64) scrPtr ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
         region scrPtr scrCap ⋆ R)) m)
  unfold FlintPolyCtxPtrs at mRel
  exact ⟨hs, qqbarCtxPtrs_pack h1 h2 h3 (by framecalc using mRel :
    (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
     cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st ⋆
     FlintArenaAt arenaPtr ar0 ⋆ region scrPtr scrCap ⋆ _) _)⟩

theorem dfs_copy_bigRat_slot {st : PoolState} {dst src : BitVec 64} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.Slot dst ⋆ BigRat.AtRat st src q ⋆ R) m) :
    ∃ hn hd : BitVec 64,
      loadVal m i64 src = some hn ∧ storeOk m i64 dst ∧
      loadVal (storeMem m i64 dst hn) i64 (src + 8#64) = some hd ∧
      storeOk (storeMem m i64 dst hn) i64 (dst + 8#64) ∧
      (BigRat.AtRat st dst q ⋆ BigRat.AtRat st src q ⋆ R)
        (storeMem (storeMem m i64 dst hn) i64 (dst + 8#64) hd) := by
  obtain ⟨w0, w1, h1⟩ := bigRatSlot_unpack (by framecalc using hm : (BigRat.Slot dst ⋆ _) m)
  obtain ⟨hn, hd, hdn, hdd, h2⟩ :=
    bigRatAtRat_unpack (by framecalc using h1 : (BigRat.AtRat st src q ⋆ _) m)
  have hldN : loadVal m i64 src = some hn := loadVal_cell64 (by framecalc using h2)
  obtain ⟨hs1, m1⟩ := store_cell64 hn (by framecalc using h2 : (cell64 dst w0 ⋆ _) m)
  have hldD : loadVal (storeMem m i64 dst hn) i64 (src + 8#64) = some hd :=
    loadVal_cell64 (by framecalc using m1)
  obtain ⟨hs2, m2⟩ := store_cell64 hd
    (by framecalc using m1 : (cell64 (dst + 8#64) w1 ⋆ _) (storeMem m i64 dst hn))
  have hp1 := bigRatAtRat_pack hdn hdd (by framecalc using m2 :
    (cell64 dst hn ⋆ cell64 (dst + 8#64) hd ⋆ _)
      (storeMem (storeMem m i64 dst hn) i64 (dst + 8#64) hd))
  have hp2 := bigRatAtRat_pack hdn hdd (by framecalc using hp1 :
    (cell64 src hn ⋆ cell64 (src + 8#64) hd ⋆ _)
      (storeMem (storeMem m i64 dst hn) i64 (dst + 8#64) hd))
  exact ⟨hn, hd, hldN, hs1, hldD, hs2, by framecalc using hp2⟩

theorem dfs_sturm_head_unpack {st : PoolState} {sturmPtr : BitVec 64}
    {P : FmpzPoly} {S : List FmpzPoly} {dSturm : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hS0 : S[0]? = some P)
    (hm : (WithDom (FmpzPolyArrayAt st sturmPtr S) dSturm ⋆ R) m) :
    ∃ (alloc0 : Nat) (dP0 dRest : BitVec 64 → Prop),
      (∀ k, dSturm k ↔ dP0 k ∨ dRest k) ∧
      (WithDom (FmpzPolyAtCap st sturmPtr P alloc0) dP0 ⋆
       WithDom (FmpzPolyArrayAt st (sturmPtr + 24#64) S.tail) dRest ⋆ R) m := by
  cases hSc : S with
  | nil => rw [hSc] at hS0; simp at hS0
  | cons Q rest =>
    rw [hSc] at hS0; simp at hS0; subst hS0
    rw [hSc] at hm
    obtain ⟨m1, m2, hu12, hd12, ⟨hS, hdom⟩, hR⟩ := sep_iff.mp hm
    obtain ⟨mP, mT, huPT, hdPT, hAt, hT⟩ := sep_iff.mp hS
    obtain ⟨alloc0, hCap⟩ := fmpzPolyAt_to_atCap hAt
    refine ⟨alloc0, fun k => k ∈ mP, fun k => k ∈ mT, fun k => ?_, ?_⟩
    · rw [← hdom k, ← huPT, union_eq, mem_union_iff]
    · have h1 : (WithDom (FmpzPolyAtCap st sturmPtr Q alloc0) (fun k => k ∈ mP) ⋆
          WithDom (FmpzPolyArrayAt st (sturmPtr + 24#64) rest) (fun k => k ∈ mT)) m1 :=
        sep_iff.mpr ⟨mP, mT, huPT, hdPT, ⟨hCap, fun _ => Iff.rfl⟩, ⟨hT, fun _ => Iff.rfl⟩⟩
      have h2 := sep_iff.mpr ⟨m1, m2, hu12, hd12, h1, hR⟩
      simp only [List.tail_cons]; framecalc using h2

theorem dfs_sturm_head_pack {st : PoolState} {sturmPtr : BitVec 64}
    {P : FmpzPoly} {S : List FmpzPoly} {alloc0 : Nat}
    {dSturm dP0 dRest : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hS0 : S[0]? = some P) (hdEq : ∀ k, dSturm k ↔ dP0 k ∨ dRest k)
    (hm : (WithDom (FmpzPolyAtCap st sturmPtr P alloc0) dP0 ⋆
      WithDom (FmpzPolyArrayAt st (sturmPtr + 24#64) S.tail) dRest ⋆ R) m) :
    (WithDom (FmpzPolyArrayAt st sturmPtr S) dSturm ⋆ R) m := by
  cases hSc : S with
  | nil => rw [hSc] at hS0; simp at hS0
  | cons Q rest =>
    rw [hSc] at hS0; simp at hS0; subst hS0
    rw [hSc] at hm; simp only [List.tail_cons] at hm
    have h0 : ((WithDom (FmpzPolyAtCap st sturmPtr Q alloc0) dP0 ⋆
        WithDom (FmpzPolyArrayAt st (sturmPtr + 24#64) rest) dRest) ⋆ R) m := by framecalc using hm
    obtain ⟨m1, m2, hu, hd, h12, hR⟩ := sep_iff.mp h0
    obtain ⟨ma, mb, huab, hdab, ⟨hCap, hda⟩, ⟨hArr, hdb⟩⟩ := sep_iff.mp h12
    have hAll : FmpzPolyArrayAt st sturmPtr (Q :: rest) m1 :=
      sep_iff.mpr ⟨ma, mb, huab, hdab, fmpzPolyAtCap_to_at hCap, hArr⟩
    have hDom : MemDom dSturm m1 := fun k => by
      rw [hdEq k, ← huab, union_eq, mem_union_iff, hda k, hdb k]
    exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hAll, hDom⟩, hR⟩

theorem dfs_sturm_var_ctx_call {rs : List Ty} {Γ : Env}
    (hSturmVar : Γ.Has "qqbar_sturm_var" qqbarSturmVarSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr tmpPtr sturmPtr scnt xPtr : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar : ArenaState} {sturmPolys : List FmpzPoly}
    {dSturm : BitVec 64 → Prop} {x : Rat} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hscnt : scnt.toNat = sturmPolys.length) (hlenLt : sturmPolys.length < 2 ^ 54)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      BigRat.Slot tmpPtr ⋆ WithDom (FmpzPolyArrayAt st sturmPtr sturmPolys) dSturm ⋆
      BigRat.AtRat st xPtr x ⋆ R) m)
    (hK : ∀ (res : BitVec 64) (st' : PoolState) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (res = qqbarErrCount ∨ res = BitVec.ofNat 64 (sturmVarList sturmPolys x)) →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
        BigRat.Slot tmpPtr ⋆ WithDom (FmpzPolyArrayAt st' sturmPtr sturmPolys) dSturm ⋆
        BigRat.AtRat st' xPtr x ⋆ R) m' → wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "qqbar_sturm_var"
      (Arg.var poolPtr, Arg.var tmpPtr, Arg.var sturmPtr, Arg.var scnt, Arg.var xPtr, ()) k) m := by
  obtain ⟨h1, h2, h3, hu⟩ := qqbarCtxPtrs_unpack (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  refine wp_call_spec hSturmVar ?_; dsimp only [vals, Arg.val]
  refine ⟨st, sturmPolys, dSturm, x, _, hwf, hscnt, hlenLt, by framecalc using hu,
    fun res st' m' hwf' hExt' hres hm' => ?_⟩
  have hctx := qqbarCtxPtrs_pack h1 h2 h3 (by framecalc using hm' :
    (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
     cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st' ⋆
     FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆ _) m')
  exact hK res st' m' hwf' hExt' hres (by framecalc using hctx)

theorem dfs_eval_sgn_ctx_call {rs : List Ty} {Γ : Env}
    (hEvalSgn : Γ.Has "qqbar_eval_zpoly_sgn" qqbarEvalZpolySgnSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr tmpPtr sturmPtr xPtr : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar : ArenaState} {P : FmpzPoly} {S : List FmpzPoly}
    {dSturm : BitVec 64 → Prop} {x : Rat} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hS0 : S[0]? = some P)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      BigRat.Slot tmpPtr ⋆ WithDom (FmpzPolyArrayAt st sturmPtr S) dSturm ⋆
      BigRat.AtRat st xPtr x ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (rc = BitVec.ofInt 64 (-2) ∨ rc = BitVec.ofInt 64 (zPolySgnRat P x)) →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
        BigRat.Slot tmpPtr ⋆ WithDom (FmpzPolyArrayAt st' sturmPtr S) dSturm ⋆
        BigRat.AtRat st' xPtr x ⋆ R) m' → wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_eval_zpoly_sgn"
      (Arg.var poolPtr, Arg.var tmpPtr, Arg.var sturmPtr, Arg.var xPtr, ()) k) m := by
  obtain ⟨alloc0, dP0, dRest, hdEq, hmSp⟩ := dfs_sturm_head_unpack hS0
    (by framecalc using hm : (WithDom (FmpzPolyArrayAt st sturmPtr S) dSturm ⋆ _) m)
  obtain ⟨h1, h2, h3, hu⟩ := qqbarCtxPtrs_unpack (by framecalc using hmSp :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  refine wp_call_spec hEvalSgn ?_; dsimp only [vals, Arg.val]
  refine ⟨st, P, alloc0, dP0, x, _, hwf, by framecalc using hu,
    fun rc st' m' hwf' hExt' hres hm' => ?_⟩
  have hctx := qqbarCtxPtrs_pack h1 h2 h3 (by framecalc using hm' :
    (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
     cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st' ⋆
     FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆ _) m')
  have hRestM := sep_mono (P' := WithDom (FmpzPolyArrayAt st' (sturmPtr + 24#64) S.tail) dRest)
    (fun _ ⟨ha, hb⟩ => ⟨FmpzPolyArrayAt.mono hExt' ha, hb⟩)
    (by
      framecalc using hctx : (WithDom (FmpzPolyArrayAt st (sturmPtr + 24#64) S.tail) dRest ⋆ _) m')
  have hBack := dfs_sturm_head_pack hS0 hdEq (by framecalc using hRestM :
    (WithDom (FmpzPolyAtCap st' sturmPtr P alloc0) dP0 ⋆
     WithDom (FmpzPolyArrayAt st' (sturmPtr + 24#64) S.tail) dRest ⋆ _) m')
  exact hK rc st' m' hwf' hExt' hres (by framecalc using hBack)

theorem dfs_br_mid_ctx_call {rs : List Ty} {Γ : Env}
    (hBrMid : Γ.Has "qqbar_br_mid" qqbarBrMidSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr outPtr aPtr bPtr : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar : ArenaState} {qa qb : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      BigRat.Slot outPtr ⋆ BigRat.AtRat st aPtr qa ⋆ BigRat.AtRat st bPtr qb ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
        BigRat.AtRat st' outPtr ((qa + qb) / 2) ⋆ BigRat.AtRat st' aPtr qa ⋆
        BigRat.AtRat st' bPtr qb ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 → (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
        BigRat.Slot outPtr ⋆ BigRat.AtRat st' aPtr qa ⋆ BigRat.AtRat st' bPtr qb ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_br_mid"
      (Arg.var poolPtr, Arg.var outPtr, Arg.var aPtr, Arg.var bPtr, ()) k) m := by
  obtain ⟨h1, h2, h3, hu⟩ := qqbarCtxPtrs_unpack (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  obtain ⟨hne1, hne2, hne3, hPre⟩ := rootsBigRatBinPre_disj (by framecalc using hu :
    (BigRat.Slot outPtr ⋆ BigRat.AtRat st aPtr qa ⋆ BigRat.AtRat st bPtr qb ⋆ _) m)
  refine wp_call_spec hBrMid ?_; dsimp only [vals, Arg.val]
  refine ⟨st, qa, qb, _, hwf, by framecalc using hPre, fun rc st' m' h01 hwf' hExt' => ⟨?_, ?_⟩⟩
  · rintro rfl hm'
    unfold RootsBigRatBinPost RootsBigRatBinRest at hm'
    simp only [hne1, hne2, hne3, ↓reduceIte] at hm'
    have hctx := qqbarCtxPtrs_pack h1 h2 h3 (by framecalc using hm' :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st' ⋆
       FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆ _) m')
    exact (hK 1#64 st' m' h01 hwf' hExt').1 rfl (by framecalc using hctx)
  · rintro rfl hm'
    unfold RootsBigRatBinFail RootsBigRatBinRest at hm'
    simp only [hne1, hne2, hne3, ↓reduceIte] at hm'
    have hctx := qqbarCtxPtrs_pack h1 h2 h3 (by framecalc using hm' :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st' ⋆
       FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆ _) m')
    exact (hK 0#64 st' m' h01 hwf' hExt').2 rfl (by framecalc using hctx)

theorem dfs_bigRat_ne {st : PoolState} {p q : BitVec 64} {qp qq : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BigRat.AtRat st p qp ⋆ BigRat.AtRat st q qq ⋆ R) m) :
    p ≠ q := by
  intro heq; subst heq
  obtain ⟨hn1, _, _, _, h1⟩ :=
    bigRatAtRat_unpack (by framecalc using hm : (BigRat.AtRat st p qp ⋆ _) m)
  obtain ⟨hn2, _, _, _, h2⟩ :=
    bigRatAtRat_unpack (by framecalc using h1 : (BigRat.AtRat st p qq ⋆ _) m)
  exact cell64_sep_ne (by framecalc using h2 : (cell64 p hn1 ⋆ cell64 p hn2 ⋆ _) m) rfl

theorem dfs_bigRat_slot_at_ne {st : PoolState} {p q : BitVec 64} {qq : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BigRat.Slot p ⋆ BigRat.AtRat st q qq ⋆ R) m) :
    p ≠ q := by
  intro heq; subst heq
  obtain ⟨w0, _, h1⟩ := bigRatSlot_unpack (by framecalc using hm : (BigRat.Slot p ⋆ _) m)
  obtain ⟨hn, _, _, _, h2⟩ :=
    bigRatAtRat_unpack (by framecalc using h1 : (BigRat.AtRat st p qq ⋆ _) m)
  exact cell64_sep_ne (by framecalc using h2 : (cell64 p w0 ⋆ cell64 p hn ⋆ _) m) rfl

theorem dfs_br_bin_disj_call {rs : List Ty} {Γ : Env} {nm : Sym} {op : Rat → Rat → Rat}
    (hOp : Γ.Has (as := [i64, i64, i64, i64]) (bs := [i64]) nm (fun (pool, out, a, b, ()) m Q _ =>
      ∃ (st : PoolState) (qa qb : Rat) (R : Mem 64 → Prop),
        st.Wf ∧ (BiPool.At pool st ⋆ RootsBigRatBinPre st out a b qa qb ⋆ R) m ∧
        ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
          (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
          (rc = 1#64 → (BiPool.At pool st' ⋆ RootsBigRatBinPost st' out a b qa qb (op qa qb) ⋆
            R) m' → Q (1#64, ()) m') ∧
          (rc = 0#64 → (BiPool.At pool st' ⋆ RootsBigRatBinFail st' out a b qa qb ⋆
            R) m' → Q (0#64, ()) m')))
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr outPtr aPtr bPtr : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar : ArenaState} {qa qb : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      BigRat.Slot outPtr ⋆ BigRat.AtRat st aPtr qa ⋆ BigRat.AtRat st bPtr qb ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
        BigRat.AtRat st' outPtr (op qa qb) ⋆ BigRat.AtRat st' aPtr qa ⋆
        BigRat.AtRat st' bPtr qb ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 → (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
        BigRat.Slot outPtr ⋆ BigRat.AtRat st' aPtr qa ⋆ BigRat.AtRat st' bPtr qb ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) nm
      (Arg.var poolPtr, Arg.var outPtr, Arg.var aPtr, Arg.var bPtr, ()) k) m := by
  have h1 : outPtr ≠ aPtr :=
    dfs_bigRat_slot_at_ne (by
    framecalc using hm : (BigRat.Slot outPtr ⋆ BigRat.AtRat st aPtr qa ⋆ _) m)
  have h2 : outPtr ≠ bPtr :=
    dfs_bigRat_slot_at_ne (by
    framecalc using hm : (BigRat.Slot outPtr ⋆ BigRat.AtRat st bPtr qb ⋆ _) m)
  have h3 : aPtr ≠ bPtr :=
    dfs_bigRat_ne (by
    framecalc using hm : (BigRat.AtRat st aPtr qa ⋆ BigRat.AtRat st bPtr qb ⋆ _) m)
  obtain ⟨hc1, hc2, hc3, hu⟩ := qqbarCtxPtrs_unpack (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  refine wp_call_spec hOp ?_; dsimp only [vals, Arg.val]
  refine ⟨st, qa, qb, _, hwf, by
    unfold RootsBigRatBinPre; simp only [h1, h2, h3, ↓reduceIte]; framecalc using hu,
    fun rc st' m' h01 hwf' hExt' => ⟨?_, ?_⟩⟩
  · rintro rfl hm'
    unfold RootsBigRatBinPost RootsBigRatBinRest at hm'; simp only [h1, h2, h3, ↓reduceIte] at hm'
    have hctx := qqbarCtxPtrs_pack hc1 hc2 hc3 (by framecalc using hm' :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st' ⋆
       FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆ _) m')
    exact (hK 1#64 st' m' h01 hwf' hExt').1 rfl (by framecalc using hctx)
  · rintro rfl hm'
    unfold RootsBigRatBinFail RootsBigRatBinRest at hm'; simp only [h1, h2, h3, ↓reduceIte] at hm'
    have hctx := qqbarCtxPtrs_pack hc1 hc2 hc3 (by framecalc using hm' :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st' ⋆
       FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆ _) m')
    exact (hK 0#64 st' m' h01 hwf' hExt').2 rfl (by framecalc using hctx)

theorem dfs_br_bin_inplaceL_call {rs : List Ty} {Γ : Env} {nm : Sym} {op : Rat → Rat → Rat}
    (hOp : Γ.Has (as := [i64, i64, i64, i64]) (bs := [i64]) nm (fun (pool, out, a, b, ()) m Q _ =>
      ∃ (st : PoolState) (qa qb : Rat) (R : Mem 64 → Prop),
        st.Wf ∧ (BiPool.At pool st ⋆ RootsBigRatBinPre st out a b qa qb ⋆ R) m ∧
        ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
          (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
          (rc = 1#64 → (BiPool.At pool st' ⋆ RootsBigRatBinPost st' out a b qa qb (op qa qb) ⋆
            R) m' → Q (1#64, ()) m') ∧
          (rc = 0#64 → (BiPool.At pool st' ⋆ RootsBigRatBinFail st' out a b qa qb ⋆
            R) m' → Q (0#64, ()) m')))
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr aPtr bPtr : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar : ArenaState} {qa qb : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      BigRat.AtRat st aPtr qa ⋆ BigRat.AtRat st bPtr qb ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
        BigRat.AtRat st' aPtr (op qa qb) ⋆ BigRat.AtRat st' bPtr qb ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 → (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
        BigRat.Slot aPtr ⋆ BigRat.AtRat st' bPtr qb ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) nm
      (Arg.var poolPtr, Arg.var aPtr, Arg.var aPtr, Arg.var bPtr, ()) k) m := by
  have hne : aPtr ≠ bPtr :=
    dfs_bigRat_ne (by
    framecalc using hm : (BigRat.AtRat st aPtr qa ⋆ BigRat.AtRat st bPtr qb ⋆ _) m)
  obtain ⟨hc1, hc2, hc3, hu⟩ := qqbarCtxPtrs_unpack (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  refine wp_call_spec hOp ?_; dsimp only [vals, Arg.val]
  refine ⟨st, qa, qb, _, hwf, by
    unfold RootsBigRatBinPre; simp only [hne, ↓reduceIte]; framecalc using hu,
    fun rc st' m' h01 hwf' hExt' => ⟨?_, ?_⟩⟩
  · rintro rfl hm'
    unfold RootsBigRatBinPost RootsBigRatBinRest at hm'; simp only [hne, ↓reduceIte] at hm'
    have hctx := qqbarCtxPtrs_pack hc1 hc2 hc3 (by framecalc using hm' :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st' ⋆
       FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆ _) m')
    exact (hK 1#64 st' m' h01 hwf' hExt').1 rfl (by framecalc using hctx)
  · rintro rfl hm'
    unfold RootsBigRatBinFail RootsBigRatBinRest at hm'; simp only [hne, ↓reduceIte] at hm'
    have hctx := qqbarCtxPtrs_pack hc1 hc2 hc3 (by framecalc using hm' :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st' ⋆
       FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆ _) m')
    exact (hK 0#64 st' m' h01 hwf' hExt').2 rfl (by framecalc using hctx)

theorem dfs_sturm_var_lt_bound {S : List FmpzPoly} {x : Rat} :
    sturmVarList S x ≤ S.length := by
  have haux : ∀ (l : List Int) (last : Int), sturmVarAux last l ≤ l.length := by
    intro l; induction l with
    | nil => intro _; simp [sturmVarAux]
    | cons s ss ih =>
      intro last; simp only [sturmVarAux, List.length_cons]
      split
      · exact Nat.le_succ_of_le (ih last)
      · split <;> (have := ih s; omega)
  have h := haux (S.map fun p => zPolySgnRat p x) 0
  simp only [List.length_map] at h; exact h

theorem dfs_v_st_store2 {vStPtr : BitVec 64} {wsV : List (BitVec 64)}
    {stk : List DfsItem} {e : DfsItem} {R : Mem 64 → Prop} {m : Mem 64}
    (hWf : DfsVStackWf stk wsV) (hk : 2 * stk.length + 1 < wsV.length)
    (hm : (array64 vStPtr (wsV.take (2 * stk.length)) ⋆
      cell64 (vStPtr + BitVec.ofNat 64 (16 * stk.length)) 0#64 ⋆
      cell64 (vStPtr + BitVec.ofNat 64 (16 * stk.length + 8)) 0#64 ⋆
      array64 (vStPtr + BitVec.ofNat 64 (16 * stk.length + 16)) (wsV.drop (2 * stk.length + 2)) ⋆
        R) m) :
    let wsV' := (wsV.set (2 * stk.length) (BitVec.ofNat 64 e.vlo)).set
      (2 * stk.length + 1) (BitVec.ofNat 64 e.vhi)
    storeOk m i64 (vStPtr + BitVec.ofNat 64 (16 * stk.length)) ∧
    storeOk (storeMem m i64 (vStPtr + BitVec.ofNat 64 (16 * stk.length)) (BitVec.ofNat 64 e.vlo))
      i64 (vStPtr + BitVec.ofNat 64 (16 * stk.length + 8)) ∧
    wsV'.length = wsV.length ∧ DfsVStackWf (stk ++ [e]) wsV' ∧
    (array64 vStPtr wsV' ⋆ R)
      (storeMem (storeMem m i64 (vStPtr +
        BitVec.ofNat 64 (16 * stk.length)) (BitVec.ofNat 64 e.vlo))
        i64 (vStPtr + BitVec.ofNat 64 (16 * stk.length + 8)) (BitVec.ofNat 64 e.vhi)) := by
  intro wsV'
  obtain ⟨hs1, m1⟩ := store_cell64 (BitVec.ofNat 64 e.vlo)
    (by framecalc using hm : (cell64 (vStPtr + BitVec.ofNat 64 (16 * stk.length)) 0#64 ⋆ _) m)
  obtain ⟨hs2, m2⟩ := store_cell64 (BitVec.ofNat 64 e.vhi)
    (by framecalc using m1 : (cell64 (vStPtr + BitVec.ofNat 64 (16 * stk.length + 8)) 0#64 ⋆ _)
      (storeMem m i64 (vStPtr + BitVec.ofNat 64 (16 * stk.length)) (BitVec.ofNat 64 e.vlo)))
  obtain ⟨hlen, harr⟩ := dfs_v_st_merge2 hk (by framecalc using m2 :
    (array64 vStPtr (wsV.take (2 * stk.length)) ⋆
     cell64 (vStPtr + BitVec.ofNat 64 (16 * stk.length)) (BitVec.ofNat 64 e.vlo) ⋆
     cell64 (vStPtr + BitVec.ofNat 64 (16 * stk.length + 8)) (BitVec.ofNat 64 e.vhi) ⋆
     array64 (vStPtr + BitVec.ofNat 64 (16 * stk.length + 16)) (wsV.drop (2 * stk.length + 2)) ⋆ R)
      (storeMem (storeMem m i64 (vStPtr +
        BitVec.ofNat 64 (16 * stk.length)) (BitVec.ofNat 64 e.vlo))
        i64 (vStPtr + BitVec.ofNat 64 (16 * stk.length + 8)) (BitVec.ofNat 64 e.vhi)))
  exact ⟨hs1, hs2, hlen, dfs_vStackWf_push hWf hk, harr⟩

theorem dfs_stack_pop_mem {st : PoolState} {ivStPtr vStPtr curLoPtr curHiPtr : BitVec 64}
    {rest : List DfsItem} {top : DfsItem} {wsV : List (BitVec 64)} {stCap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hCap : rest.length + 1 ≤ stCap) (hwsLen : wsV.length = 2 * stCap)
    (hVWf : DfsVStackWf (rest ++ [top]) wsV)
    (hm : (QqbarIsoIntervalArrayAt st ivStPtr ((rest ++ [top]).map fun e => (e.lo, e.hi)) ⋆
      QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * (rest.length + 1)))
        (stCap - (rest.length + 1)) ⋆
      array64 vStPtr wsV ⋆ BigRat.Slot curLoPtr ⋆ BigRat.Slot curHiPtr ⋆ R) m) :
    ∃ hnL hdL hnH hdH : BitVec 64,
      let base := ivStPtr + BitVec.ofNat 64 (32 * rest.length)
      let m1 := storeMem m i64 curLoPtr hnL
      let m2 := storeMem m1 i64 (curLoPtr + 8#64) hdL
      let m3 := storeMem m2 i64 curHiPtr hnH
      let m4 := storeMem m3 i64 (curHiPtr + 8#64) hdH
      loadVal m i64 base = some hnL ∧ storeOk m i64 curLoPtr ∧
      loadVal m1 i64 (base + 8#64) = some hdL ∧ storeOk m1 i64 (curLoPtr + 8#64) ∧
      loadVal m2 i64 (base + 16#64) = some hnH ∧ storeOk m2 i64 curHiPtr ∧
      loadVal m3 i64 (base + 24#64) = some hdH ∧ storeOk m3 i64 (curHiPtr + 8#64) ∧
      loadVal m4 i64 (vStPtr + BitVec.ofNat 64 (16 * rest.length)) =
        some (BitVec.ofNat 64 top.vlo) ∧
      loadVal m4 i64 (vStPtr + BitVec.ofNat 64 (16 * rest.length + 8)) =
        some (BitVec.ofNat 64 top.vhi) ∧
      DfsVStackWf rest wsV ∧
      (QqbarIsoIntervalArrayAt st ivStPtr (rest.map fun e => (e.lo, e.hi)) ⋆
       QqbarIsoIntervalSlotsAt base (stCap - rest.length) ⋆
       array64 vStPtr wsV ⋆ BigRat.AtRat st curLoPtr top.lo ⋆ BigRat.AtRat st curHiPtr top.hi ⋆
         R) m4 := by
  have hMap : (rest ++ [top]).map (fun e => (e.lo, e.hi)) =
      (rest.map fun e => (e.lo, e.hi)) ++ [(top.lo, top.hi)] := by simp
  rw [hMap] at hm
  have hSp := (qqbarIsoIntervalArrayAt_append_one (st := st) (ivs := rest.map fun e => (e.lo, e.hi))
    (iv := (top.lo, top.hi)) (p := ivStPtr) (m := m)).mpr (by framecalc using hm)
  rw [List.length_map] at hSp
  unfold QqbarIsoIntervalAt at hSp
  obtain ⟨hnL, hdL, hld1, hs1, hld2, hs2, hm2⟩ := dfs_copy_bigRat_slot
    (by framecalc using hSp : (BigRat.Slot curLoPtr ⋆
      BigRat.AtRat st (ivStPtr + BitVec.ofNat 64 (32 * rest.length)) top.lo ⋆ _) m)
  obtain ⟨hnH, hdH, hld3, hs3, hld4, hs4, hm4⟩ := dfs_copy_bigRat_slot
    (by framecalc using hm2 : (BigRat.Slot curHiPtr ⋆
      BigRat.AtRat st (ivStPtr + BitVec.ofNat 64 (32 * rest.length) + 16#64) top.hi ⋆ _)
        (storeMem (storeMem m i64 curLoPtr hnL) i64 (curLoPtr + 8#64) hdL))
  let m4 := storeMem (storeMem (storeMem (storeMem m i64 curLoPtr hnL) i64 (curLoPtr + 8#64) hdL)
    i64 curHiPtr hnH) i64 (curHiPtr + 8#64) hdH
  rw [show storeMem (storeMem (storeMem (storeMem m i64 curLoPtr hnL) i64 (curLoPtr + 8#64) hdL)
    i64 curHiPtr hnH) i64 (curHiPtr + 8#64) hdH = m4 from rfl] at hm4
  have h2k : 2 * rest.length + 1 < wsV.length := by omega
  have hTopV := hVWf rest.length (by simp) h2k
  simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem_cons_zero] at hTopV
  have hldV0 : loadVal m4 i64 (vStPtr + BitVec.ofNat 64 (16 * rest.length)) =
      some (BitVec.ofNat 64 top.vlo) := by
    have h1 := loadVal_array64 (i := 2 * rest.length) (by omega)
      (by framecalc using hm4 : (array64 vStPtr wsV ⋆ _) m4)
    rw [show 8 * (2 * rest.length) = 16 * rest.length by omega, hTopV.1] at h1; exact h1
  have hldV1 : loadVal m4 i64 (vStPtr + BitVec.ofNat 64 (16 * rest.length + 8)) =
      some (BitVec.ofNat 64 top.vhi) := by
    have h1 := loadVal_array64 (i := 2 * rest.length + 1) h2k
      (by framecalc using hm4 : (array64 vStPtr wsV ⋆ _) m4)
    rw [show 8 * (2 * rest.length + 1) = 16 * rest.length + 8 by omega, hTopV.2] at h1; exact h1
  have hSlL := sep_mono (P := BigRat.AtRat st (ivStPtr + BitVec.ofNat 64 (32 * rest.length)) top.lo)
    (P' := BigRat.Slot (ivStPtr + BitVec.ofNat 64 (32 * rest.length)))
    (fun _ h => q_bigRatAtRat_to_slot h)
    (by
      framecalc using hm4 : (BigRat.AtRat st (ivStPtr +
      BitVec.ofNat 64 (32 * rest.length)) top.lo ⋆ _) m4)
  have hSlH :=
    sep_mono (P := BigRat.AtRat st (ivStPtr + BitVec.ofNat 64 (32 * rest.length) + 16#64) top.hi)
    (P' := BigRat.Slot (ivStPtr + BitVec.ofNat 64 (32 * rest.length) + 16#64))
    (fun _ h => q_bigRatAtRat_to_slot h)
    (by
      framecalc using hSlL : (BigRat.AtRat st (ivStPtr + BitVec.ofNat 64 (32 * rest.length) +
      16#64) top.hi ⋆ _) m4)
  have hIvSlot : (QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * rest.length))
      (stCap - rest.length) ⋆
      QqbarIsoIntervalArrayAt st ivStPtr (rest.map fun e => (e.lo, e.hi)) ⋆
      array64 vStPtr wsV ⋆ BigRat.AtRat st curLoPtr top.lo ⋆ BigRat.AtRat st curHiPtr top.hi ⋆
        R) m4 := by
    have hn : stCap - rest.length = (stCap - (rest.length + 1)) + 1 := by omega
    rw [hn]
    unfold QqbarIsoIntervalSlotsAt
    have ha32 : ivStPtr + BitVec.ofNat 64 (32 * rest.length) + 32#64 =
        ivStPtr + BitVec.ofNat 64 (32 * (rest.length + 1)) := by
      rw [BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
        ← BitVec.ofNat_add, show 32 * rest.length + 32 = 32 * (rest.length + 1) by omega]
    rw [ha32]; framecalc using hSlH
  have hVWfRest : DfsVStackWf rest wsV := fun k hk h2 => by
    have h0 := hVWf k (by simp; omega) h2
    rw [List.getElem_append_left hk] at h0; exact h0
  have ha24 : ivStPtr + BitVec.ofNat 64 (32 * rest.length) + 16#64 + 8#64 =
      ivStPtr + BitVec.ofNat 64 (32 * rest.length) + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha24] at hld4
  exact ⟨hnL, hdL, hnH, hdH, hld1, hs1, hld2, hs2, hld3, hs3, hld4, hs4, hldV0, hldV1,
    hVWfRest, by
      rw [show storeMem (storeMem (storeMem (storeMem m i64 curLoPtr hnL) i64 (curLoPtr + 8#64) hdL)
        i64 curHiPtr hnH) i64 (curHiPtr + 8#64) hdH = m4 from rfl]
      framecalc using hIvSlot⟩

theorem dfs_copy_iv_to_tmp {st : PoolState} {tmpIvPtr curLoPtr curHiPtr : BitVec 64}
    {ivals : List (Rat × Rat)} {deg : Nat} {lo' hi' : Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hlt : ivals.length < deg)
    (hm : (QqbarIsoIntervalArrayAt st tmpIvPtr ivals ⋆
      QqbarIsoIntervalSlotsAt (tmpIvPtr + BitVec.ofNat 64 (32 * ivals.length)) (deg -
        ivals.length) ⋆
      BigRat.AtRat st curLoPtr lo' ⋆ BigRat.AtRat st curHiPtr hi' ⋆ R) m) :
    ∃ hnL hdL hnH hdH : BitVec 64,
      let dst := tmpIvPtr + BitVec.ofNat 64 (32 * ivals.length)
      let m1 := storeMem m i64 dst hnL
      let m2 := storeMem m1 i64 (dst + 8#64) hdL
      let m3 := storeMem m2 i64 (dst + 16#64) hnH
      let m4 := storeMem m3 i64 (dst + 24#64) hdH
      loadVal m i64 curLoPtr = some hnL ∧ storeOk m i64 dst ∧
      loadVal m1 i64 (curLoPtr + 8#64) = some hdL ∧ storeOk m1 i64 (dst + 8#64) ∧
      loadVal m2 i64 curHiPtr = some hnH ∧ storeOk m2 i64 (dst + 16#64) ∧
      loadVal m3 i64 (curHiPtr + 8#64) = some hdH ∧ storeOk m3 i64 (dst + 24#64) ∧
      (QqbarIsoIntervalArrayAt st tmpIvPtr (ivals ++ [(lo', hi')]) ⋆
       QqbarIsoIntervalSlotsAt (tmpIvPtr + BitVec.ofNat 64 (32 * (ivals.length + 1)))
         (deg - (ivals.length + 1)) ⋆
       BigRat.Slot curLoPtr ⋆ BigRat.Slot curHiPtr ⋆ R) m4 := by
  have hIvSp : QqbarIsoIntervalSlotsAt (tmpIvPtr + BitVec.ofNat 64 (32 * ivals.length)) (deg -
    ivals.length) =
      (BigRat.Slot (tmpIvPtr + BitVec.ofNat 64 (32 * ivals.length)) ⋆
       BigRat.Slot (tmpIvPtr + BitVec.ofNat 64 (32 * ivals.length) + 16#64) ⋆
       QqbarIsoIntervalSlotsAt (tmpIvPtr + BitVec.ofNat 64 (32 * (ivals.length + 1)))
         (deg - (ivals.length + 1))) := by
    have hn : deg - ivals.length = (deg - (ivals.length + 1)) + 1 := by omega
    conv => lhs; rw [hn]
    change QqbarIsoIntervalSlot (tmpIvPtr + BitVec.ofNat 64 (32 * ivals.length)) ⋆
      QqbarIsoIntervalSlotsAt (tmpIvPtr + BitVec.ofNat 64 (32 * ivals.length) + 32#64)
        (deg - (ivals.length + 1)) = _
    have ha32 : tmpIvPtr + BitVec.ofNat 64 (32 * ivals.length) + 32#64 =
        tmpIvPtr + BitVec.ofNat 64 (32 * (ivals.length + 1)) := by
      rw [BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
        ← BitVec.ofNat_add, show 32 * ivals.length + 32 = 32 * (ivals.length + 1) by omega]
    rw [ha32]; unfold QqbarIsoIntervalSlot; rfl
  rw [hIvSp] at hm
  obtain ⟨hnL, hdL, hld1, hs1, hld2, hs2, hm2⟩ := dfs_copy_bigRat_slot
    (by framecalc using hm : (BigRat.Slot (tmpIvPtr + BitVec.ofNat 64 (32 * ivals.length)) ⋆
      BigRat.AtRat st curLoPtr lo' ⋆ _) m)
  obtain ⟨hnH, hdH, hld3, hs3, hld4, hs4, hm4⟩ := dfs_copy_bigRat_slot
    (by
      framecalc using hm2 : (BigRat.Slot (tmpIvPtr + BitVec.ofNat 64 (32 * ivals.length) + 16#64) ⋆
      BigRat.AtRat st curHiPtr hi' ⋆ _)
        (storeMem (storeMem m i64 (tmpIvPtr + BitVec.ofNat 64 (32 * ivals.length)) hnL)
          i64 (tmpIvPtr + BitVec.ofNat 64 (32 * ivals.length) + 8#64) hdL))
  let m4 :=
    storeMem (storeMem (storeMem (storeMem m i64 (tmpIvPtr +
    BitVec.ofNat 64 (32 * ivals.length)) hnL)
    i64 (tmpIvPtr + BitVec.ofNat 64 (32 * ivals.length) + 8#64) hdL)
    i64 (tmpIvPtr + BitVec.ofNat 64 (32 * ivals.length) + 16#64) hnH)
    i64 (tmpIvPtr + BitVec.ofNat 64 (32 * ivals.length) + 16#64 + 8#64) hdH
  rw [show storeMem (storeMem (storeMem (storeMem m i64 (tmpIvPtr +
    BitVec.ofNat 64 (32 * ivals.length)) hnL)
    i64 (tmpIvPtr + BitVec.ofNat 64 (32 * ivals.length) + 8#64) hdL)
    i64 (tmpIvPtr + BitVec.ofNat 64 (32 * ivals.length) + 16#64) hnH)
    i64 (tmpIvPtr + BitVec.ofNat 64 (32 * ivals.length) + 16#64 + 8#64) hdH = m4 from rfl] at hm4
  have hAt : (QqbarIsoIntervalAt st (tmpIvPtr + BitVec.ofNat 64 (32 * ivals.length)) lo' hi' ⋆
      (QqbarIsoIntervalArrayAt st tmpIvPtr ivals ⋆
       QqbarIsoIntervalSlotsAt (tmpIvPtr + BitVec.ofNat 64 (32 * (ivals.length + 1))) (deg -
         (ivals.length + 1)) ⋆
       BigRat.AtRat st curLoPtr lo' ⋆ BigRat.AtRat st curHiPtr hi' ⋆ R)) m4 := by
    unfold QqbarIsoIntervalAt; framecalc using hm4
  have hApp := (qqbarIsoIntervalArrayAt_append_one (st := st) (ivs := ivals) (iv := (lo', hi'))
    (p := tmpIvPtr) (m := m4)).mp (by framecalc using hAt)
  have hSl1 := sep_mono (P := BigRat.AtRat st curLoPtr lo') (P' := BigRat.Slot curLoPtr)
    (fun _ h => q_bigRatAtRat_to_slot h) (by
      framecalc using hApp : (BigRat.AtRat st curLoPtr lo' ⋆ _) m4)
  have hSl2 := sep_mono (P := BigRat.AtRat st curHiPtr hi') (P' := BigRat.Slot curHiPtr)
    (fun _ h => q_bigRatAtRat_to_slot h) (by
      framecalc using hSl1 : (BigRat.AtRat st curHiPtr hi' ⋆ _) m4)
  have ha24 : tmpIvPtr + BitVec.ofNat 64 (32 * ivals.length) + 16#64 + 8#64 =
      tmpIvPtr + BitVec.ofNat 64 (32 * ivals.length) + 24#64 := by rw [BitVec.add_assoc]; rfl
  dsimp only [m4] at hSl2
  rw [ha24] at hs4 hSl2
  exact ⟨hnL, hdL, hnH, hdH, hld1, hs1, hld2, hs2, hld3, hs3, hld4, hs4, by framecalc using hSl2⟩

theorem dfs_leaf_post {P : FmpzPoly} {S : List FmpzPoly} {B : Int}
    {ivals : List (Rat × Rat)} {encs : List AcbVal} {rs : List CReal}
    {rest : List DfsItem} {top : DfsItem} {lo' hi' : Rat} {enc : AcbVal} {r : CReal}
    (hOut : DfsOutWf P ivals encs rs) (hStk : DfsStackWf P S B (rest ++ [top]))
    (hLeft : DfsOutLeftOfStack ivals (rest ++ [top]))
    (hLo : top.lo < lo') (hLH : lo' < hi') (hHi : hi' < top.hi)
    (hIvt : evalZPoly P lo' * evalZPoly P hi' < 0)
    (hr : CReal.ofRat lo' < r ∧ r < CReal.ofRat hi' ∧ evalZPolyC P (r, 0) = (0, 0) ∧
      (∀ r2 : CReal, CReal.ofRat lo' ≤ r2 → r2 ≤ CReal.ofRat hi' →
        evalZPolyC P (r2, 0) = (0, 0) → r2 = r) ∧
      enc.contains (r, 0) ∧
      (∀ w : CComplex, enc.contains w → evalZPolyC P w = (0, 0) → w = (r, 0))) :
    DfsOutWf P (ivals ++ [(lo', hi')]) (encs ++ [enc]) (rs ++ [r]) ∧
    DfsStackWf P S B rest ∧
    DfsOutLeftOfStack (ivals ++ [(lo', hi')]) rest := by
  obtain ⟨hivL, hencL, hEach, hAsc⟩ := hOut
  refine ⟨⟨by simp [hivL], by simp [hencL], fun i hi => ?_, fun i j hi hj hij => ?_⟩,
    ⟨fun e he => hStk.1 e (by simp [he]), fun i j hi hj hij => by
      have h0 := hStk.2 i j (by simp; omega) (by simp; omega) hij
      rw [List.getElem_append_left hi, List.getElem_append_left hj] at h0; exact h0⟩,
    fun i hi k hk => ?_⟩
  · simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < rs.length
    · simp only [List.getElem_append_left (by omega : i < ivals.length),
        List.getElem_append_left (by omega : i < encs.length), List.getElem_append_left hlt]
      exact hEach i hlt
    · have heq : i = rs.length := by omega
      subst heq
      simp only [List.getElem_append_right (by omega : ivals.length ≤ rs.length),
        List.getElem_append_right (by omega : encs.length ≤ rs.length),
        List.getElem_append_right (Nat.le_refl _),
        show rs.length - ivals.length = 0 by omega, show rs.length - encs.length = 0 by omega,
        Nat.sub_self, List.getElem_cons_zero]
      exact ⟨hLH, hIvt, hr⟩
  · simp only [List.length_append, List.length_singleton] at hi hj
    by_cases hjL : j < ivals.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hjL]
      exact hAsc i j (by omega) hjL hij
    · have hjEq : j = ivals.length := by omega
      subst hjEq
      rw [List.getElem_append_left (by omega), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      have hL := hLeft i (by omega) rest.length (by simp)
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero] at hL
      grind
  · simp only [List.length_append, List.length_singleton] at hi
    by_cases hiL : i < ivals.length
    · rw [List.getElem_append_left hiL]
      have h0 := hLeft i hiL k (by simp; omega)
      rw [List.getElem_append_left hk] at h0; exact h0
    · have hiEq : i = ivals.length := by omega
      subst hiEq
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      have h0 := hStk.2 k rest.length (by simp; omega) (by simp) (by omega)
      rw [List.getElem_append_left hk, List.getElem_append_right (Nat.le_refl _)] at h0
      simp only [Nat.sub_self, List.getElem_cons_zero] at h0
      grind

theorem dfs_sm_nz_push_math {P : FmpzPoly} {S : List FmpzPoly} {B : Int}
    {δ : Rat} (hδ : 0 < δ) {ivals : List (Rat × Rat)} {rest : List DfsItem} {top : DfsItem}
    (hS : IsSturmChain S P) (hSimp : ZPolySimpleRoots P)
    (hGap : ∀ a b : Rat, a < b → evalZPoly P a ≠ 0 → evalZPoly P b ≠ 0 →
      2 ≤ sturmVarList S a - sturmVarList S b → δ < b - a)
    (hStk : DfsStackWf P S B (rest ++ [top]))
    (hLeft : DfsOutLeftOfStack ivals (rest ++ [top]))
    (hGe2 : 2 ≤ top.vlo - top.vhi)
    (hMidNe : evalZPoly P ((top.lo + top.hi) / 2) ≠ 0) :
    let mid := (top.lo + top.hi) / 2
    let vm := sturmVarList S mid
    let rItem : DfsItem := ⟨mid, top.hi, vm, top.vhi⟩
    let lItem : DfsItem := ⟨top.lo, mid, top.vlo, vm⟩
    let addR : List DfsItem := if top.vhi < vm then [rItem] else []
    let addL : List DfsItem := if vm < top.vlo then [lItem] else []
    let stk' := rest ++ addR ++ addL
    top.vhi ≤ vm ∧ vm ≤ top.vlo ∧
    DfsStackWf P S B stk' ∧ DfsOutLeftOfStack ivals stk' ∧
    dfsSumVar stk' = dfsSumVar (rest ++ [top]) ∧
    dfsMeasure δ hδ (ratHalvingSteps δ hδ ((2 * B : Int) : Rat)) stk' <
      dfsMeasure δ hδ (ratHalvingSteps δ hδ ((2 * B : Int) : Rat)) (rest ++ [top]) := by
  intro mid vm rItem lItem addR addL stk'
  have hTop := hStk.1 top (by simp)
  have hloM : top.lo < mid := by dsimp [mid]; have := hTop.2.1; grind
  have hMhi : mid < top.hi := by dsimp [mid]; have := hTop.2.1; grind
  have hvmLe : vm ≤ top.vlo := by
    rw [hTop.2.2.2.2.2.1]; exact sturm_var_mono hS hSimp hloM hTop.2.2.2.1 hMidNe
  have hvmGe : top.vhi ≤ vm := by
    rw [hTop.2.2.2.2.2.2.1]; exact sturm_var_mono hS hSimp hMhi hMidNe hTop.2.2.2.2.1
  have hRestMem : ∀ e ∈ rest, DfsItemWf P S B e := fun e he => hStk.1 e (by simp [he])
  have hRestRight : ∀ (k : Nat) (hk : k < rest.length), top.hi ≤ (rest[k]'hk).lo := fun k hk => by
    have h0 := hStk.2 k rest.length (by simp; omega) (by simp) (by omega)
    rw [List.getElem_append_left hk, List.getElem_append_right (Nat.le_refl _)] at h0
    simpa using h0
  have hOutLeft : ∀ (i : Nat) (hi : i < ivals.length), (ivals[i]'hi).2 < top.lo := fun i hi => by
    have h0 := hLeft i hi rest.length (by simp)
    simpa [List.getElem_append_right (Nat.le_refl _)] using h0
  have hrWf : top.vhi < vm → DfsItemWf P S B rItem := fun hlt =>
    ⟨Rat.le_trans hTop.1 (Rat.le_of_lt hloM), hMhi, hTop.2.2.1, hMidNe, hTop.2.2.2.2.1,
      rfl, hTop.2.2.2.2.2.2.1, hlt⟩
  have hlWf : vm < top.vlo → DfsItemWf P S B lItem := fun hlt =>
    ⟨hTop.1, hloM, Rat.le_trans (Rat.le_of_lt hMhi) hTop.2.2.1, hTop.2.2.2.1, hMidNe,
      hTop.2.2.2.2.2.1, rfl, hlt⟩
  have hGapTop : δ < top.hi - top.lo :=
    hGap top.lo top.hi hTop.2.1 hTop.2.2.2.1 hTop.2.2.2.2.1
      (by rw [← hTop.2.2.2.2.2.1, ← hTop.2.2.2.2.2.2.1]; exact hGe2)
  refine ⟨hvmGe, hvmLe, ?_⟩
  by_cases hr : top.vhi < vm
  · by_cases hl : vm < top.vlo
    · have hEq : stk' = rest ++ [rItem, lItem] := by simp [stk', addR, addL, hr, hl]
      rw [hEq]
      refine ⟨⟨fun e he => by
          rcases List.mem_append.mp he with h1 | h2
          · exact hRestMem e h1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with rfl | rfl; exact hrWf hr; exact hlWf hl,
        fun i j hi hj hij => by
          simp only [List.length_append, List.length_cons, List.length_nil] at hi hj
          by_cases hjR : j < rest.length
          · have hiR : i < rest.length := by omega
            rw [List.getElem_append_left hiR, List.getElem_append_left hjR]
            have h0 := hStk.2 i j (by simp; omega) (by simp; omega) hij
            rw [List.getElem_append_left hiR, List.getElem_append_left hjR] at h0; exact h0
          · by_cases hiR : i < rest.length
            · rw [List.getElem_append_left hiR, List.getElem_append_right (by omega)]
              have hhr := hRestRight i hiR
              have hidx : j - rest.length = 0 ∨ j - rest.length = 1 := by omega
              rcases hidx with h0 | h1
              · simp only [h0, List.getElem_cons_zero]; exact hhr
              · simp only [h1, List.getElem_cons_succ,
                  List.getElem_cons_zero]; exact Rat.le_trans (Rat.le_of_lt hMhi) hhr
            · have hiEq : i = rest.length := by omega
              have hjEq : j = rest.length + 1 := by omega
              subst hiEq; subst hjEq
              rw [List.getElem_append_right (Nat.le_refl _), List.getElem_append_right (by omega)]
              simp [rItem, lItem, show rest.length + 1 - rest.length = 1 by omega]⟩,
        fun i hi k hk => by
          simp only [List.length_append, List.length_cons, List.length_nil] at hk
          by_cases hkR : k < rest.length
          · rw [List.getElem_append_left hkR]
            have h0 := hLeft i hi k (by
              simp; omega); rw [List.getElem_append_left hkR] at h0; exact h0
          · rw [List.getElem_append_right (by omega)]
            have hidx : k - rest.length = 0 ∨ k - rest.length = 1 := by omega
            rcases hidx with h0 | h1
            · simp only [h0, List.getElem_cons_zero]; have := hOutLeft i hi; dsimp [rItem]; grind
            · simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero]; exact hOutLeft i hi,
        by rw [dfsSumVar_append, dfsSumVar_append]; simp [dfsSumVar, rItem, lItem]; omega,
        dfs_measure_split_two hδ hRestMem (hrWf hr) (hlWf hl) (by dsimp [rItem, lItem]; omega)⟩
    · have hvmEq : vm = top.vlo := by omega
      have hEq : stk' = rest ++ [rItem] := by simp [stk', addR, addL, hr, hl]
      rw [hEq]
      refine ⟨⟨fun e he => by
          rcases List.mem_append.mp he with h1 | h2
          · exact hRestMem e h1
          · simp at h2; subst h2; exact hrWf hr,
        fun i j hi hj hij => by
          simp only [List.length_append, List.length_singleton] at hi hj
          by_cases hjR : j < rest.length
          · have hiR : i < rest.length := by omega
            rw [List.getElem_append_left hiR, List.getElem_append_left hjR]
            have h0 := hStk.2 i j (by simp; omega) (by simp; omega) hij
            rw [List.getElem_append_left hiR, List.getElem_append_left hjR] at h0; exact h0
          · have hjEq : j = rest.length := by omega
            have hiR : i < rest.length := by omega
            subst hjEq; rw [List.getElem_append_left hiR, List.getElem_append_right (Nat.le_refl _)]
            simpa [rItem] using hRestRight i hiR⟩,
        fun i hi k hk => by
          simp only [List.length_append, List.length_singleton] at hk
          by_cases hkR : k < rest.length
          · rw [List.getElem_append_left hkR]
            have h0 := hLeft i hi k (by
              simp; omega); rw [List.getElem_append_left hkR] at h0; exact h0
          · have hkEq : k = rest.length := by omega
            subst hkEq; rw [List.getElem_append_right (Nat.le_refl _)]
            have := hOutLeft i hi; simp [rItem]; grind,
        by rw [dfsSumVar_append, dfsSumVar_append]; simp [dfsSumVar, rItem, hvmEq],
        dfs_measure_split_one hδ hRestMem (by dsimp [rItem]; omega) hGapTop
          (by dsimp [rItem, mid]; grind)⟩
  · have hl : vm < top.vlo := by omega
    have hEq : stk' = rest ++ [lItem] := by simp [stk', addR, addL, hr, hl]
    rw [hEq]
    refine ⟨⟨fun e he => by
        rcases List.mem_append.mp he with h1 | h2
        · exact hRestMem e h1
        · simp at h2; subst h2; exact hlWf hl,
      fun i j hi hj hij => by
        simp only [List.length_append, List.length_singleton] at hi hj
        by_cases hjR : j < rest.length
        · have hiR : i < rest.length := by omega
          rw [List.getElem_append_left hiR, List.getElem_append_left hjR]
          have h0 := hStk.2 i j (by simp; omega) (by simp; omega) hij
          rw [List.getElem_append_left hiR, List.getElem_append_left hjR] at h0; exact h0
        · have hjEq : j = rest.length := by omega
          have hiR : i < rest.length := by omega
          subst hjEq; rw [List.getElem_append_left hiR, List.getElem_append_right (Nat.le_refl _)]
          simpa [lItem] using Rat.le_trans (Rat.le_of_lt hMhi) (hRestRight i hiR)⟩,
      fun i hi k hk => by
        simp only [List.length_append, List.length_singleton] at hk
        by_cases hkR : k < rest.length
        · rw [List.getElem_append_left hkR]
          have h0 := hLeft i hi k (by
            simp; omega); rw [List.getElem_append_left hkR] at h0; exact h0
        · have hkEq : k = rest.length := by omega
          subst hkEq; rw [List.getElem_append_right (Nat.le_refl _)]
          simpa [lItem] using hOutLeft i hi,
      by rw [dfsSumVar_append, dfsSumVar_append]; simp [dfsSumVar, lItem]; omega,
      dfs_measure_split_one hδ hRestMem (by dsimp [lItem]; omega) hGapTop
        (by dsimp [lItem, mid]; grind)⟩

theorem dfs_sm_zero_push_math {P : FmpzPoly} {S : List FmpzPoly} {B : Int}
    {δ : Rat} (hδ : 0 < δ) {ivals : List (Rat × Rat)} {rest : List DfsItem} {top : DfsItem}
    {ml mr : Rat}
    (hS : IsSturmChain S P) (hSimp : ZPolySimpleRoots P)
    (hStk : DfsStackWf P S B (rest ++ [top]))
    (hLeft : DfsOutLeftOfStack ivals (rest ++ [top]))
    (hGe2 : 2 ≤ top.vlo - top.vhi)
    (hLoMl : top.lo < ml) (hMlMr : ml < mr) (hMrHi : mr < top.hi)
    (hMlNe : evalZPoly P ml ≠ 0) (hMrNe : evalZPoly P mr ≠ 0)
    (hDiff1 : sturmVarList S ml - sturmVarList S mr = 1) :
    let vml := sturmVarList S ml
    let vmr := sturmVarList S mr
    let rItem : DfsItem := ⟨mr, top.hi, vmr, top.vhi⟩
    let mItem : DfsItem := ⟨ml, mr, vml, vmr⟩
    let lItem : DfsItem := ⟨top.lo, ml, top.vlo, vml⟩
    let addR : List DfsItem := if top.vhi < vmr then [rItem] else []
    let addL : List DfsItem := if vml < top.vlo then [lItem] else []
    let stk' := rest ++ addR ++ [mItem] ++ addL
    top.vhi ≤ vmr ∧ vmr < vml ∧ vml ≤ top.vlo ∧
    DfsStackWf P S B stk' ∧ DfsOutLeftOfStack ivals stk' ∧
    dfsSumVar stk' = dfsSumVar (rest ++ [top]) ∧
    dfsMeasure δ hδ (ratHalvingSteps δ hδ ((2 * B : Int) : Rat)) stk' <
      dfsMeasure δ hδ (ratHalvingSteps δ hδ ((2 * B : Int) : Rat)) (rest ++ [top]) := by
  intro vml vmr rItem mItem lItem addR addL stk'
  have hTop := hStk.1 top (by simp)
  have hvmlLe : vml ≤ top.vlo := by
    rw [hTop.2.2.2.2.2.1]; exact sturm_var_mono hS hSimp hLoMl hTop.2.2.2.1 hMlNe
  have hvmrGe : top.vhi ≤ vmr := by
    rw [hTop.2.2.2.2.2.2.1]; exact sturm_var_mono hS hSimp hMrHi hMrNe hTop.2.2.2.2.1
  have hvmrLt : vmr < vml := by omega
  have hRestMem : ∀ e ∈ rest, DfsItemWf P S B e := fun e he => hStk.1 e (by simp [he])
  have hRestRight : ∀ (k : Nat) (hk : k < rest.length), top.hi ≤ (rest[k]'hk).lo := fun k hk => by
    have h0 := hStk.2 k rest.length (by simp; omega) (by simp) (by omega)
    rw [List.getElem_append_left hk, List.getElem_append_right (Nat.le_refl _)] at h0
    simpa using h0
  have hOutLeft : ∀ (i : Nat) (hi : i < ivals.length), (ivals[i]'hi).2 < top.lo := fun i hi => by
    have h0 := hLeft i hi rest.length (by simp)
    simpa [List.getElem_append_right (Nat.le_refl _)] using h0
  have hrWf : top.vhi < vmr → DfsItemWf P S B rItem := fun hlt =>
    ⟨by have := hTop.1; grind, hMrHi, hTop.2.2.1,
      hMrNe, hTop.2.2.2.2.1, rfl, hTop.2.2.2.2.2.2.1, hlt⟩
  have hmWf : DfsItemWf P S B mItem :=
    ⟨by have := hTop.1; grind, hMlMr,
      by have := hTop.2.2.1; grind, hMlNe, hMrNe, rfl, rfl, hvmrLt⟩
  have hlWf : vml < top.vlo → DfsItemWf P S B lItem := fun hlt =>
    ⟨hTop.1, hLoMl, by have := hTop.2.2.1; grind,
      hTop.2.2.2.1, hMlNe, hTop.2.2.2.2.2.1, rfl, hlt⟩
  have hOrd : ∀ (add : List DfsItem),
      (∀ e ∈ add, top.lo ≤ e.lo ∧ e.hi ≤ top.hi) →
      (∀ i j (hi : i < add.length) (hj : j < add.length), i < j → (add[j]'hj).hi ≤ (add[i]'hi).lo) →
      (∀ e ∈ add, DfsItemWf P S B e) →
      DfsStackWf P S B (rest ++ add) ∧ DfsOutLeftOfStack ivals (rest ++ add) := by
    intro add hBnd hAddOrd hAddWf
    refine ⟨⟨fun e he => by
        rcases List.mem_append.mp he with h1 | h2
        · exact hRestMem e h1
        · exact hAddWf e h2,
      fun i j hi hj hij => by
        simp only [List.length_append] at hi hj
        by_cases hjR : j < rest.length
        · have hiR : i < rest.length := by omega
          rw [List.getElem_append_left hiR, List.getElem_append_left hjR]
          have h0 := hStk.2 i j (by simp; omega) (by simp; omega) hij
          rw [List.getElem_append_left hiR, List.getElem_append_left hjR] at h0; exact h0
        · by_cases hiR : i < rest.length
          · rw [List.getElem_append_left hiR, List.getElem_append_right (by omega)]
            exact Rat.le_trans (hBnd _ (List.getElem_mem _)).2 (hRestRight i hiR)
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            exact hAddOrd (i - rest.length) (j - rest.length) (by omega) (by omega) (by omega)⟩,
      fun i hi k hk => by
        simp only [List.length_append] at hk
        by_cases hkR : k < rest.length
        · rw [List.getElem_append_left hkR]
          have h0 := hLeft i hi k (by
            simp; omega); rw [List.getElem_append_left hkR] at h0; exact h0
        · rw [List.getElem_append_right (by omega)]
          have h1 := hOutLeft i hi
          have h2 := (hBnd (add[k - rest.length]'(by omega)) (List.getElem_mem (by omega))).1
          grind⟩
  refine ⟨hvmrGe, hvmrLt, hvmlLe, ?_⟩
  by_cases hr : top.vhi < vmr
  · by_cases hl : vml < top.vlo
    · have hEq : stk' = rest ++ [rItem, mItem, lItem] := by simp [stk', addR, addL, hr, hl]
      rw [hEq]
      have hSO := hOrd [rItem, mItem, lItem]
        (fun e he => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl <;> dsimp [rItem, mItem, lItem] <;>
            exact ⟨by grind, by grind⟩)
        (fun i j hi hj hij => by
          simp only [List.length_cons, List.length_nil] at hi hj
          rcases (by omega : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2)) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Rat.le_refl
          · exact Rat.le_of_lt hMlMr
          · exact Rat.le_refl)
        (fun e he => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl; exact hrWf hr; exact hmWf; exact hlWf hl)
      exact ⟨hSO.1, hSO.2, by
        rw [dfsSumVar_append, dfsSumVar_append]; simp [dfsSumVar, rItem, mItem, lItem]; omega,
        dfs_measure_split_three hδ hRestMem (hrWf hr) hmWf (hlWf hl)
          (by dsimp [rItem, mItem, lItem]; omega)⟩
    · have hEq : stk' = rest ++ [rItem, mItem] := by simp [stk', addR, addL, hr, hl]
      rw [hEq]
      have hSO := hOrd [rItem, mItem]
        (fun e he => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> dsimp [rItem, mItem] <;> exact ⟨by grind, by grind⟩)
        (fun i j hi hj hij => by
          simp only [List.length_cons, List.length_nil] at hi hj
          have hi0 : i = 0 := by omega
          have hj1 : j = 1 := by omega
          subst hi0; subst hj1; exact Rat.le_refl)
        (fun e he => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl; exact hrWf hr; exact hmWf)
      exact ⟨hSO.1, hSO.2, by
        rw [dfsSumVar_append, dfsSumVar_append]; simp [dfsSumVar, rItem, mItem]; omega,
        dfs_measure_split_two hδ hRestMem (hrWf hr) hmWf (by dsimp [rItem, mItem]; omega)⟩
  · have hl : vml < top.vlo := by omega
    have hEq : stk' = rest ++ [mItem, lItem] := by simp [stk', addR, addL, hr, hl]
    rw [hEq]
    have hSO := hOrd [mItem, lItem]
      (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> dsimp [mItem, lItem] <;> exact ⟨by grind, by grind⟩)
      (fun i j hi hj hij => by
        simp only [List.length_cons, List.length_nil] at hi hj
        have hi0 : i = 0 := by omega
        have hj1 : j = 1 := by omega
        subst hi0; subst hj1; exact Rat.le_refl)
      (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl; exact hmWf; exact hlWf hl)
    exact ⟨hSO.1, hSO.2, by
      rw [dfsSumVar_append, dfsSumVar_append]; simp [dfsSumVar, mItem, lItem]; omega,
      dfs_measure_split_two hδ hRestMem hmWf (hlWf hl) (by dsimp [mItem, lItem]; omega)⟩

theorem dfs_cleanup_arena_scr
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rwPtr : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar0 ar2 : ArenaState} {dDead : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat) (hscrFit : scrPtr.toNat + scrCap <
      2 ^ 64)
    (h128le : 128 ≤ scrCap) (hrwEq : rwPtr = scrPtr)
    (har2 : ar2.Wf) (hExtAr : ar0.clearRetired.Extends ar2)
    (hCons : ar0.clearRetired.Conserves ar2 (fun _ => False) dDead)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar2
        (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆
      BigRat.Slot rwPtr ⋆ BigRat.Slot (rwPtr + 16#64) ⋆ BigRat.Slot (rwPtr + 32#64) ⋆
      BigRat.Slot (rwPtr + 48#64) ⋆ BigRat.Slot (rwPtr + 64#64) ⋆ BigRat.Slot (rwPtr + 80#64) ⋆
      BigRat.Slot (rwPtr + 96#64) ⋆ BigRat.Slot (rwPtr + 112#64) ⋆
      MemDom dDead ⋆ MemDom ar0.retired ⋆ R) m) :
    let m1 := storeMem m i64 (arbPtr + 8#64) scrPtr
    let m2 := storeMem m1 i64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap)
    let m3 := storeMem m2 i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar0.top)
    storeOk m i64 (arbPtr + 8#64) ∧ storeOk m1 i64 (arbPtr + 16#64) ∧
    storeOk m2 i64 (arenaPtr + 8#64) ∧
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar0 scrPtr scrCap ⋆ R) m3 := by
  have hReg := dfs_bigRatSlots8_to_region128 (by framecalc using hm :
    (BigRat.Slot rwPtr ⋆ BigRat.Slot (rwPtr + 16#64) ⋆ BigRat.Slot (rwPtr + 32#64) ⋆
     BigRat.Slot (rwPtr + 48#64) ⋆ BigRat.Slot (rwPtr + 64#64) ⋆ BigRat.Slot (rwPtr + 80#64) ⋆
     BigRat.Slot (rwPtr + 96#64) ⋆ BigRat.Slot (rwPtr + 112#64) ⋆ _) m)
  rw [hrwEq] at hReg
  have hArb := qqbarCtxPtrs_to_arbCtx (by framecalc using hReg :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar2
      (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆ _) m)
  obtain ⟨hs1, hs2, hmRest⟩ := arbCtxPtrs_restore_region hcap58 hscrPos hscrFit h128le
    (by framecalc using hArb :
      (ArbCtxPtrs arbPtr poolPtr st (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆
       region scrPtr 128 ⋆ _) m)
  have hCtx := qqbarCtxPtrs_of_arbCtx (by framecalc using hmRest :
    (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ _)
      (storeMem (storeMem m i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr +
        16#64) (BitVec.ofNat 64 scrCap)))
  obtain ⟨hs3, hmRel⟩ := dfs_qqbarCtx_release_frame har2 hExtAr hCons (by framecalc using hCtx :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar2 scrPtr scrCap ⋆
     MemDom dDead ⋆ MemDom ar0.retired ⋆ R)
      (storeMem (storeMem m i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr +
        16#64) (BitVec.ofNat 64 scrCap)))
  exact ⟨hs1, hs2, hs3, hmRel⟩

theorem dfs_collapse_to_err {st : PoolState}
    {tmpIvPtr tmpEncPtr ivStPtr vStPtr : BitVec 64}
    {deg stCap : Nat} {ivals : List (Rat × Rat)} {encs : List AcbVal}
    {stk : List DfsItem} {wsV : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hivLe : ivals.length ≤ deg) (hencLe : encs.length ≤ deg)
    (hstkLe : stk.length ≤ stCap) (hstCapLt : stCap < 2 ^ 56) (hwsLen : wsV.length = 2 * stCap)
    (hm : (QqbarIsoIntervalArrayAt st tmpIvPtr ivals ⋆
      QqbarIsoIntervalSlotsAt (tmpIvPtr + BitVec.ofNat 64 (32 * ivals.length)) (deg -
        ivals.length) ⋆
      AcbArrayAt st tmpEncPtr encs ⋆
      AcbSlotsAt (tmpEncPtr + BitVec.ofNat 64 (80 * encs.length)) (deg - encs.length) ⋆
      QqbarIsoIntervalArrayAt st ivStPtr (stk.map fun e => (e.lo, e.hi)) ⋆
      QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * stk.length)) (stCap - stk.length) ⋆
      array64 vStPtr wsV ⋆ R) m) :
    (QqbarIsoIntervalSlotsAt tmpIvPtr deg ⋆ AcbSlotsAt tmpEncPtr deg ⋆
     MemDom (inRange ivStPtr (32 * stCap)) ⋆ MemDom (inRange vStPtr (16 * stCap)) ⋆ R) m := by
  have h1 := sep_mono (P := QqbarIsoIntervalArrayAt st tmpIvPtr ivals)
    (P' := QqbarIsoIntervalSlotsAt tmpIvPtr ivals.length)
    (fun _ h => qqbarIsoIntervalArrayAt_to_slots h)
    (by framecalc using hm : (QqbarIsoIntervalArrayAt st tmpIvPtr ivals ⋆ _) m)
  have h2 := (qqbarIsoIntervalSlotsAt_append tmpIvPtr ivals.length (deg - ivals.length)
    (R := AcbArrayAt st tmpEncPtr encs ⋆
      AcbSlotsAt (tmpEncPtr + BitVec.ofNat 64 (80 * encs.length)) (deg - encs.length) ⋆
      QqbarIsoIntervalArrayAt st ivStPtr (stk.map fun e => (e.lo, e.hi)) ⋆
      QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * stk.length)) (stCap - stk.length) ⋆
      array64 vStPtr wsV ⋆ R) (m := m)).mp (by framecalc using h1)
  rw [show ivals.length + (deg - ivals.length) = deg by omega] at h2
  have h3 := sep_mono (P := AcbArrayAt st tmpEncPtr encs) (P' := AcbSlotsAt tmpEncPtr encs.length)
    (fun _ h => acbArrayAt_to_slots h) (by
      framecalc using h2 : (AcbArrayAt st tmpEncPtr encs ⋆ _) m)
  have h4 := (acbSlotsAt_append (p := tmpEncPtr) (n1 := encs.length) (n2 := deg - encs.length)
    (R := QqbarIsoIntervalSlotsAt tmpIvPtr deg ⋆
      QqbarIsoIntervalArrayAt st ivStPtr (stk.map fun e => (e.lo, e.hi)) ⋆
      QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * stk.length)) (stCap - stk.length) ⋆
      array64 vStPtr wsV ⋆ R) (m := m)).mp (by framecalc using h3)
  rw [show encs.length + (deg - encs.length) = deg by omega] at h4
  have h5 := sep_mono (P := QqbarIsoIntervalArrayAt st ivStPtr (stk.map fun e => (e.lo, e.hi)))
    (P' := QqbarIsoIntervalSlotsAt ivStPtr stk.length)
    (fun _ h => by have := qqbarIsoIntervalArrayAt_to_slots h; simp at this; exact this)
    (by framecalc using h4 :
      (QqbarIsoIntervalArrayAt st ivStPtr (stk.map fun e => (e.lo, e.hi)) ⋆ _) m)
  have h6 := (qqbarIsoIntervalSlotsAt_append ivStPtr stk.length (stCap - stk.length)
    (R := QqbarIsoIntervalSlotsAt tmpIvPtr deg ⋆ AcbSlotsAt tmpEncPtr deg ⋆
      array64 vStPtr wsV ⋆ R) (m := m)).mp (by framecalc using h5)
  rw [show stk.length + (stCap - stk.length) = stCap by omega] at h6
  have h7 := sep_mono (P := region ivStPtr (32 * stCap))
    (P' := MemDom (inRange ivStPtr (32 * stCap)))
    (fun _ h => region_to_memDom (by omega) h)
    (qqbarIsoIntervalSlotsAt_to_region stCap ivStPtr (by omega)
      (by framecalc using h6 : (QqbarIsoIntervalSlotsAt ivStPtr stCap ⋆ _) m))
  have h8 := sep_mono (P := array64 vStPtr wsV)
    (P' := MemDom (inRange vStPtr (16 * stCap)))
    (fun _ h => by
      have hr := array64_to_region (by omega) h
      rw [hwsLen, show 8 * (2 * stCap) = 16 * stCap by omega] at hr
      exact region_to_memDom (by omega) hr)
    (by framecalc using h7 : (array64 vStPtr wsV ⋆ _) m)
  framecalc using h8

@[expose] def DfsLoopInv (ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64)
    (tmpIvPtr tmpEncPtr sturmPtr ivStPtr vStPtr rwPtr : BitVec 64)
    (scrCap deg stCap total : Nat) (st : PoolState) (ar ar2 : ArenaState)
    (P : FmpzPoly) (S : List FmpzPoly) (B : Int) (δ : Rat) (hδ : 0 < δ)
    (dSturm : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (meas : Nat) (args : Tup Val [i64, i64, i64]) (mL : Mem 64) : Prop :=
  let sp := args.1; let found := args.2.1; let err := args.2.2.1
  ∃ stL : PoolState, (err = 0#64 ∨ err = 1#64) ∧ stL.Wf ∧ st.Extends stL ∧
    (err = 0#64 → ∃ (stk : List DfsItem) (ivals : List (Rat × Rat))
      (encs : List AcbVal) (rs : List CReal) (wsV : List (BitVec 64)),
      meas = dfsMeasure δ hδ (ratHalvingSteps δ hδ ((2 * B : Int) : Rat)) stk ∧
      stk.length = sp.toNat ∧ sp.toNat ≤ stCap ∧ found.toNat ≤ deg ∧
      ivals.length = found.toNat ∧ encs.length = found.toNat ∧ rs.length = found.toNat ∧
      wsV.length = 2 * stCap ∧ DfsVStackWf stk wsV ∧
      DfsStackWf P S B stk ∧ DfsOutWf P ivals encs rs ∧ DfsOutLeftOfStack ivals stk ∧
      found.toNat + dfsSumVar stk = total ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL ar2
        (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆
       QqbarIsoIntervalArrayAt stL tmpIvPtr ivals ⋆
       QqbarIsoIntervalSlotsAt (tmpIvPtr + BitVec.ofNat 64 (32 * found.toNat)) (deg - found.toNat) ⋆
       AcbArrayAt stL tmpEncPtr encs ⋆
       AcbSlotsAt (tmpEncPtr + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
       QqbarIsoIntervalArrayAt stL ivStPtr (stk.map fun e => (e.lo, e.hi)) ⋆
       QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * sp.toNat)) (stCap - sp.toNat) ⋆
       array64 vStPtr wsV ⋆
       BigRat.Slot rwPtr ⋆ BigRat.Slot (rwPtr + 16#64) ⋆ BigRat.Slot (rwPtr + 32#64) ⋆
       BigRat.Slot (rwPtr + 48#64) ⋆ BigRat.Slot (rwPtr + 64#64) ⋆ BigRat.Slot (rwPtr + 80#64) ⋆
       BigRat.Slot (rwPtr + 96#64) ⋆ BigRat.AtRat stL (rwPtr + 112#64) (1 / 2) ⋆
       MemDom ar.retired ⋆ WithDom (FmpzPolyArrayAt stL sturmPtr S) dSturm ⋆ R) mL) ∧
    (err = 1#64 →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL ar2
        (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆
       QqbarIsoIntervalSlotsAt tmpIvPtr deg ⋆ AcbSlotsAt tmpEncPtr deg ⋆
       MemDom (inRange ivStPtr (32 * stCap)) ⋆ MemDom (inRange vStPtr (16 * stCap)) ⋆
       BigRat.Slot rwPtr ⋆ BigRat.Slot (rwPtr + 16#64) ⋆ BigRat.Slot (rwPtr + 32#64) ⋆
       BigRat.Slot (rwPtr + 48#64) ⋆ BigRat.Slot (rwPtr + 64#64) ⋆ BigRat.Slot (rwPtr + 80#64) ⋆
       BigRat.Slot (rwPtr + 96#64) ⋆ BigRat.Slot (rwPtr + 112#64) ⋆
       MemDom ar.retired ⋆ WithDom (FmpzPolyArrayAt stL sturmPtr S) dSturm ⋆ R) mL)

theorem dfs_push_step_mem {st : PoolState} {ivStPtr vStPtr : BitVec 64}
    {stk : List DfsItem} {wsV : List (BitVec 64)} {stCap : Nat} {e : DfsItem}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hspLen : stk.length < stCap) (hwsLen : wsV.length = 2 * stCap)
    (hVWf : DfsVStackWf stk wsV)
    (hm : (QqbarIsoIntervalArrayAt st ivStPtr (stk.map (fun x => (x.lo, x.hi)) ++ [(e.lo, e.hi)]) ⋆
      QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * (stk.length + 1)))
        (stCap - (stk.length + 1)) ⋆
      array64 vStPtr (wsV.take (2 * stk.length)) ⋆
      cell64 (vStPtr + BitVec.ofNat 64 (16 * stk.length)) 0#64 ⋆
      cell64 (vStPtr + BitVec.ofNat 64 (16 * stk.length + 8)) 0#64 ⋆
      array64 (vStPtr + BitVec.ofNat 64 (16 * stk.length + 16)) (wsV.drop (2 * stk.length + 2)) ⋆
      R) m) :
    let wsV' := (wsV.set (2 * stk.length) (BitVec.ofNat 64 e.vlo)).set
      (2 * stk.length + 1) (BitVec.ofNat 64 e.vhi)
    storeOk m i64 (vStPtr + BitVec.ofNat 64 (16 * stk.length)) ∧
    storeOk (storeMem m i64 (vStPtr + BitVec.ofNat 64 (16 * stk.length)) (BitVec.ofNat 64 e.vlo))
      i64 (vStPtr + BitVec.ofNat 64 (16 * stk.length + 8)) ∧
    wsV'.length = 2 * stCap ∧ DfsVStackWf (stk ++ [e]) wsV' ∧
    (QqbarIsoIntervalArrayAt st ivStPtr ((stk ++ [e]).map fun x => (x.lo, x.hi)) ⋆
     QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * (stk ++ [e]).length))
       (stCap - (stk ++ [e]).length) ⋆
     array64 vStPtr wsV' ⋆ R)
      (storeMem (storeMem m i64 (vStPtr +
        BitVec.ofNat 64 (16 * stk.length)) (BitVec.ofNat 64 e.vlo))
        i64 (vStPtr + BitVec.ofNat 64 (16 * stk.length + 8)) (BitVec.ofNat 64 e.vhi)) := by
  intro wsV'
  have h2k : 2 * stk.length + 1 < wsV.length := by omega
  obtain ⟨hs1, hs2, hlen, hwf', harr⟩ := dfs_v_st_store2 (e := e) hVWf h2k (by framecalc using hm :
    (array64 vStPtr (wsV.take (2 * stk.length)) ⋆
     cell64 (vStPtr + BitVec.ofNat 64 (16 * stk.length)) 0#64 ⋆
     cell64 (vStPtr + BitVec.ofNat 64 (16 * stk.length + 8)) 0#64 ⋆
     array64 (vStPtr + BitVec.ofNat 64 (16 * stk.length + 16)) (wsV.drop (2 * stk.length + 2)) ⋆
     (QqbarIsoIntervalArrayAt st ivStPtr (stk.map (fun x => (x.lo, x.hi)) ++ [(e.lo, e.hi)]) ⋆
      QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * (stk.length + 1)))
        (stCap - (stk.length + 1)) ⋆ R)) m)
  refine ⟨hs1, hs2, hlen.trans hwsLen, hwf', ?_⟩
  simp only [List.map_append, List.map_singleton, List.length_append, List.length_singleton]
  framecalc using harr

theorem dfs_sm_nz_fail_cleanup {st : PoolState}
    {tmpIvPtr tmpEncPtr ivStPtr vStPtr rwPtr : BitVec 64}
    {deg stCap : Nat} {ivals : List (Rat × Rat)} {encs : List AcbVal}
    {rest : List DfsItem} {wsV : List (BitVec 64)} {qLo qHi qMid : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hivLe : ivals.length ≤ deg) (hencLe : encs.length ≤ deg)
    (hstkLe : rest.length ≤ stCap) (hstCapLt : stCap < 2 ^ 56) (hwsLen : wsV.length = 2 * stCap)
    (hm : (QqbarIsoIntervalArrayAt st tmpIvPtr ivals ⋆
      QqbarIsoIntervalSlotsAt (tmpIvPtr + BitVec.ofNat 64 (32 * ivals.length)) (deg -
        ivals.length) ⋆
      AcbArrayAt st tmpEncPtr encs ⋆
      AcbSlotsAt (tmpEncPtr + BitVec.ofNat 64 (80 * encs.length)) (deg - encs.length) ⋆
      QqbarIsoIntervalArrayAt st ivStPtr (rest.map fun e => (e.lo, e.hi)) ⋆
      QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * rest.length)) (stCap - rest.length) ⋆
      array64 vStPtr wsV ⋆
      BigRat.Slot rwPtr ⋆ BigRat.AtRat st (rwPtr + 16#64) qLo ⋆
      BigRat.AtRat st (rwPtr + 32#64) qHi ⋆ BigRat.AtRat st (rwPtr + 48#64) qMid ⋆
      BigRat.Slot (rwPtr + 64#64) ⋆ BigRat.Slot (rwPtr + 80#64) ⋆ BigRat.Slot (rwPtr + 96#64) ⋆
      BigRat.AtRat st (rwPtr + 112#64) (1 / 2) ⋆ R) m) :
    (QqbarIsoIntervalSlotsAt tmpIvPtr deg ⋆ AcbSlotsAt tmpEncPtr deg ⋆
     MemDom (inRange ivStPtr (32 * stCap)) ⋆ MemDom (inRange vStPtr (16 * stCap)) ⋆
     BigRat.Slot rwPtr ⋆ BigRat.Slot (rwPtr + 16#64) ⋆ BigRat.Slot (rwPtr + 32#64) ⋆
     BigRat.Slot (rwPtr + 48#64) ⋆ BigRat.Slot (rwPtr + 64#64) ⋆ BigRat.Slot (rwPtr + 80#64) ⋆
     BigRat.Slot (rwPtr + 96#64) ⋆ BigRat.Slot (rwPtr + 112#64) ⋆ R) m := by
  have h1 := sep_mono (P := BigRat.AtRat st (rwPtr + 16#64) qLo) (P' := BigRat.Slot (rwPtr + 16#64))
    (fun _ h => q_bigRatAtRat_to_slot h) (by
      framecalc using hm : (BigRat.AtRat st (rwPtr + 16#64) qLo ⋆ _) m)
  have h2 := sep_mono (P := BigRat.AtRat st (rwPtr + 32#64) qHi) (P' := BigRat.Slot (rwPtr + 32#64))
    (fun _ h => q_bigRatAtRat_to_slot h) (by
      framecalc using h1 : (BigRat.AtRat st (rwPtr + 32#64) qHi ⋆ _) m)
  have h3 :=
    sep_mono (P := BigRat.AtRat st (rwPtr + 48#64) qMid) (P' := BigRat.Slot (rwPtr + 48#64))
    (fun _ h => q_bigRatAtRat_to_slot h) (by
      framecalc using h2 : (BigRat.AtRat st (rwPtr + 48#64) qMid ⋆ _) m)
  have h4 :=
    sep_mono (P := BigRat.AtRat st (rwPtr + 112#64) (1 / 2)) (P' := BigRat.Slot (rwPtr + 112#64))
    (fun _ h => q_bigRatAtRat_to_slot h) (by
      framecalc using h3 : (BigRat.AtRat st (rwPtr + 112#64) (1 / 2) ⋆ _) m)
  have h5 := dfs_collapse_to_err hivLe hencLe hstkLe hstCapLt hwsLen (by framecalc using h4 :
    (QqbarIsoIntervalArrayAt st tmpIvPtr ivals ⋆
     QqbarIsoIntervalSlotsAt (tmpIvPtr + BitVec.ofNat 64 (32 * ivals.length)) (deg - ivals.length) ⋆
     AcbArrayAt st tmpEncPtr encs ⋆
     AcbSlotsAt (tmpEncPtr + BitVec.ofNat 64 (80 * encs.length)) (deg - encs.length) ⋆
     QqbarIsoIntervalArrayAt st ivStPtr (rest.map fun e => (e.lo, e.hi)) ⋆
     QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * rest.length)) (stCap - rest.length) ⋆
     array64 vStPtr wsV ⋆ _) m)
  framecalc using h5

theorem dfs_alloc_arena_call {rs : List Ty} {Γ : Env}
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64}
    {scrCap nBytes : Nat} {st : PoolState} {ar0 : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (har0 : ar0.Wf) (hnLt : nBytes < 2 ^ 62) (hMul8 : nBytes % 8 = 0) (hnPos : 0 < nBytes)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar0 scrPtr scrCap ⋆ R) m)
    (hK : ∀ (ptr : BitVec 64) (ar1 : ArenaState) (m1 : Mem 64),
      ar1.Wf → ar0.Extends ar1 →
      (ptr = 0#64 ∧ ar0.Conserves ar1 (fun _ => False) (fun _ => False) ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar1 scrPtr scrCap ⋆ R) m1) ∨
      (ptr ≠ 0#64 ∧ ptr = ar0.bufPtr + BitVec.ofNat 64 ar0.top ∧ ar1 = ar0.bump nBytes ∧
        ar0.Conserves ar1 (fun _ => False) (inRange ptr nBytes) ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar1 scrPtr scrCap ⋆
         region ptr nBytes ⋆ R) m1) →
      wp Γ Q X (k (ptr, ())) m1) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc"
      (Arg.var arenaPtr, Arg.var (BitVec.ofNat 64 nBytes), ()) k) m := by
  obtain ⟨h1, h2, h3, hu⟩ := qqbarCtxPtrs_unpack (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar0 scrPtr scrCap ⋆ R) m)
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar0, _, har0, by framecalc using hu, fun ptr m1 hRes => ?_⟩
  have hAl : (((if (BitVec.ofNat 64 nBytes).toNat = 0 then 8
      else (BitVec.ofNat 64 nBytes).toNat) + 7) / 8) * 8 = nBytes := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    split <;> omega
  rw [hAl] at hRes
  rcases hRes with ⟨h0, hm1⟩ | ⟨hptrEq, hne, _, har1, hExt, hm1⟩
  · have hctx := qqbarCtxPtrs_pack h1 h2 h3 (by framecalc using hm1 :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st ⋆
       FlintArenaAt arenaPtr ar0 ⋆ region scrPtr scrCap ⋆ _) m1)
    exact hK ptr ar0 m1 har0 (ArenaState.Extends.refl ar0)
      (Or.inl ⟨h0, ArenaState.Conserves.refl ar0 _, by framecalc using hctx⟩)
  · have hcons : ar0.Conserves (ar0.bump nBytes) (fun _ => False) (inRange ptr nBytes) :=
      dfs_conserves_bump (fun k => by rw [hptrEq])
    have hctx := qqbarCtxPtrs_pack h1 h2 h3 (by framecalc using hm1 :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st ⋆
       FlintArenaAt arenaPtr (ar0.bump nBytes) ⋆ region scrPtr scrCap ⋆ _) m1)
    exact hK ptr (ar0.bump nBytes) m1 har1 hExt
      (Or.inr ⟨hne, hptrEq, rfl, hcons, by framecalc using hctx⟩)

theorem dfs_region_to_array64_sep (n : Nat) (p : BitVec 64) (hlt : n < 2 ^ 58)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region p (8 * n) ⋆ R) m) :
    ∃ ws : List (BitVec 64), ws.length = n ∧ (array64 p ws ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨ws, hlen, harr⟩ := region_to_array64 (k := n) (by omega) h1
  exact ⟨ws, hlen, sep_iff.mpr ⟨m1, m2, hu, hd, harr, h2⟩⟩

theorem dfs_ivSlots_to_memDom {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : 32 * n ≤ 2 ^ 64) (hm : (QqbarIsoIntervalSlotsAt p n ⋆ R) m) :
    (MemDom (inRange p (32 * n)) ⋆ R) m :=
  sep_mono (P := region p (32 * n)) (P' := MemDom (inRange p (32 * n)))
    (fun _ h => region_to_memDom hfit h) (qqbarIsoIntervalSlotsAt_to_region n p hfit hm)

theorem wp_let_add64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64} :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (a, b, ()) } k) m =
      wp Γ Q X (k (a.val + b.val, ())) m := by rw [wp_let_add_eq]; rfl

theorem wp_let_sub64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64} :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (a, b, ()) } k) m =
      wp Γ Q X (k (a.val - b.val, ())) m := by rw [wp_let_sub_eq]; rfl

theorem wp_let_mul64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64} :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (a, b, ()) } k) m =
      wp Γ Q X (k (a.val * b.val, ())) m := by rw [wp_let_mul_eq]; rfl

theorem wp_let_sext64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {a : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64} :
    wp Γ Q X (Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (a, ()) } k) m =
      wp Γ Q X (k (BitVec.signExtend 64 a.val, ())) m := by rw [wp_let_sext_eq]; simp

theorem wp_store64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {v a : Arg Val i64} {k : Expr Val Cont rs} {m : Mem 64} :
    wp Γ Q X (Expr.store v a k) m =
      (storeOk m i64 a.val ∧ wp Γ Q X k (storeMem m i64 a.val v.val)) := wp_store v a k

theorem dfs_prod_fst {α β : Type} {a : α} {b : β} : (a, b).fst = a := rfl

theorem dfs_unbeta {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64} (h : wp Γ Q X e m) : wp Γ Q X e m := h

local macro "dfs_let_step" : tactic =>
  `(tactic| (
    try refine dfs_unbeta ?_
    repeat (first
      | rw [wp_let_sext64] | rw [wp_let_mul64] | rw [wp_let_add64]
      | rw [wp_let_sub64] | rw [Arg.val_var] | rw [Arg.val_imm] | rw [dfs_prod_fst])))

theorem dfs_half_eq : (1 / 2 : Rat) = ⟨1, 2, by decide, by decide⟩ := by
  have h := Rat.divInt_eq_div 1 2
  have h1 : ((1 : Int) : Rat) / ((2 : Int) : Rat) = (1 / 2 : Rat) := rfl
  rw [← h1, ← h]; rfl

theorem dfs_half_bigRatAtRat {st : PoolState} {p twoH : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hTwo : BigInt.Denotes st twoH 2)
    (hm : (cell64 p biOne ⋆ cell64 (p + 8#64) twoH ⋆ R) m) :
    (BigRat.AtRat st p (1 / 2 : Rat) ⋆ R) m := by
  rw [dfs_half_eq]
  exact bigRatAtRat_pack (q := ⟨1, 2, by decide, by decide⟩) (m := m)
    (BigInt.Denotes.one st) hTwo hm

theorem dfs_list_snoc {α : Type} :
    ∀ {l : List α}, l ≠ [] → ∃ (rest : List α) (top : α), l = rest ++ [top]
  | [], h => absurd rfl h
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: t, _ =>
    let ⟨r, x, hx⟩ := dfs_list_snoc (List.cons_ne_nil b t)
    ⟨a :: r, x, by rw [hx]; rfl⟩

/-! ## Fn 11: `qqbar_sturm_isolate_dfs` -/

/-! ## Shared Spec Postcondition & Tries-Exit Invariant -/

@[expose] def DfsSpecPost (ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr
    tmpIvPtr tmpEncPtr sturmPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (ar : ArenaState)
    (P : FmpzPoly) (S : List FmpzPoly) (dSturm : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (Q : Post [i64]) : Prop :=
  ∀ (found : BitVec 64) (st' : PoolState) (m' : Mem 64),
    st'.Wf → st.Extends st' →
    (found = qqbarErrCount →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
       QqbarIsoIntervalSlotsAt tmpIvPtr (P.length - 1) ⋆
       AcbSlotsAt tmpEncPtr (P.length - 1) ⋆
       WithDom (FmpzPolyArrayAt st' sturmPtr S) dSturm ⋆ R) m' →
        Q (qqbarErrCount, ()) m') ∧
    (found ≠ qqbarErrCount →
      ∀ (ivals : List (Rat × Rat)) (encs : List AcbVal) (rs : List CReal),
        (hIvLen : ivals.length = found.toNat) → (hEncLen : encs.length = found.toNat) →
        (hRsLen : rs.length = found.toNat) → found.toNat ≤ P.length - 1 →
        (∀ (i : Nat) (hi : i < found.toNat),
          let iv := ivals[i]'(by omega)
          let r := rs[i]'(by omega)
          let enc := encs[i]'(by omega)
          iv.1 < iv.2 ∧ evalZPoly P iv.1 * evalZPoly P iv.2 < 0 ∧
          CReal.ofRat iv.1 < r ∧ r < CReal.ofRat iv.2 ∧ evalZPolyC P (r, 0) = (0, 0) ∧
          (∀ r2 : CReal, CReal.ofRat iv.1 ≤ r2 → r2 ≤ CReal.ofRat iv.2 →
            evalZPolyC P (r2, 0) = (0, 0) → r2 = r) ∧
          enc.contains (r, 0) ∧
          (∀ w : CComplex, enc.contains w → evalZPolyC P w = (0, 0) → w = (r, 0))) →
        (∀ (i j : Nat) (hi : i < ivals.length) (hj : j < ivals.length),
          i < j → (ivals[i]'hi).2 < (ivals[j]'hj).1) →
        (∀ r : CReal, evalZPolyC P (r, 0) = (0, 0) →
          ∃ (i : Nat) (hi : i < rs.length), rs[i]'hi = r) →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         QqbarIsoIntervalArrayAt st' tmpIvPtr ivals ⋆
         QqbarIsoIntervalSlotsAt (tmpIvPtr + BitVec.ofNat 64 (32 * found.toNat))
           (P.length - 1 - found.toNat) ⋆
         AcbArrayAt st' tmpEncPtr encs ⋆
         AcbSlotsAt (tmpEncPtr + BitVec.ofNat 64 (80 * found.toNat))
           (P.length - 1 - found.toNat) ⋆
         WithDom (FmpzPolyArrayAt st' sturmPtr S) dSturm ⋆ R) m' →
          Q (found, ()) m')

@[expose] def DfsTriesExitInv (ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr
    tmpIvPtr tmpEncPtr sturmPtr ivStPtr vStPtr rwPtr found : BitVec 64)
    (scrCap deg stCap : Nat) (st : PoolState) (ar ar2 : ArenaState)
    (P : FmpzPoly) (S : List FmpzPoly) (dSturm : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (rest : List DfsItem) (top : DfsItem) (ivals : List (Rat × Rat)) (encs : List AcbVal)
    (wsV : List (BitVec 64)) (xs : Tup Val [i64, i64, i64, i64, i64]) (mT : Mem 64) : Prop :=
  let ⟨errT, vml, vmr, brk, _, ⟨⟩⟩ := xs
  ∃ stT : PoolState, stT.Wf ∧ st.Extends stT ∧
    (errT = 0#64 ∧ brk = 1#64 →
      ∃ ml mr : Rat,
        top.lo < ml ∧ ml < mr ∧ mr < top.hi ∧
        evalZPoly P ml ≠ 0 ∧ evalZPoly P mr ≠ 0 ∧
        vml = BitVec.ofNat 64 (sturmVarList S ml) ∧
        vmr = BitVec.ofNat 64 (sturmVarList S mr) ∧
        sturmVarList S ml - sturmVarList S mr = 1 ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stT ar2
          (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆
         QqbarIsoIntervalArrayAt stT tmpIvPtr ivals ⋆
         QqbarIsoIntervalSlotsAt (tmpIvPtr + BitVec.ofNat 64 (32 * found.toNat))
           (deg - found.toNat) ⋆
         AcbArrayAt stT tmpEncPtr encs ⋆
         AcbSlotsAt (tmpEncPtr + BitVec.ofNat 64 (80 * found.toNat))
           (deg - found.toNat) ⋆
         QqbarIsoIntervalArrayAt stT ivStPtr (rest.map fun e => (e.lo, e.hi)) ⋆
         QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * rest.length))
           (stCap - rest.length) ⋆
         array64 vStPtr wsV ⋆
         BigRat.Slot rwPtr ⋆ BigRat.AtRat stT (rwPtr + 16#64) top.lo ⋆
         BigRat.AtRat stT (rwPtr + 32#64) top.hi ⋆ BigRat.Slot (rwPtr + 48#64) ⋆
         BigRat.Slot (rwPtr + 64#64) ⋆ BigRat.AtRat stT (rwPtr + 80#64) ml ⋆
         BigRat.AtRat stT (rwPtr + 96#64) mr ⋆ BigRat.AtRat stT (rwPtr + 112#64) (1 / 2) ⋆
         MemDom ar.retired ⋆ WithDom (FmpzPolyArrayAt stT sturmPtr S) dSturm ⋆ R) mT) ∧
    ((errT ≠ 0#64 ∨ brk = 0#64) →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stT ar2
        (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆
       QqbarIsoIntervalSlotsAt tmpIvPtr deg ⋆ AcbSlotsAt tmpEncPtr deg ⋆
       MemDom (inRange ivStPtr (32 * stCap)) ⋆ MemDom (inRange vStPtr (16 * stCap)) ⋆
       BigRat.Slot rwPtr ⋆ BigRat.Slot (rwPtr + 16#64) ⋆ BigRat.Slot (rwPtr + 32#64) ⋆
       BigRat.Slot (rwPtr + 48#64) ⋆ BigRat.Slot (rwPtr + 64#64) ⋆ BigRat.Slot (rwPtr + 80#64) ⋆
       BigRat.Slot (rwPtr + 96#64) ⋆ BigRat.Slot (rwPtr + 112#64) ⋆
       MemDom ar.retired ⋆ WithDom (FmpzPolyArrayAt stT sturmPtr S) dSturm ⋆ R) mT) ∧
    (brk = 0#64 ∨ brk = 1#64)

end

end LeanQbe.T.Examples.Flint.Proofs
