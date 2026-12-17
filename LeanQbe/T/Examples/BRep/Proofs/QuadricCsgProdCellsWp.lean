/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Proofs.QuadricCsgProdSsiWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Track `T2a` (`P6-5`) Quadric/Torus CSG Producer Sector-Sort, 3-Cell, & Face-Extract WP
  (`QuadricCsgProdCellsWp.lean`)

FrameCalc V2.10 WP proofs for functions `8` (`brep_qcsg_sort_branch_sectors`), `9`
(`brep_qcsg_produce_bool_3cells`), and `10` (`brep_qcsg_extract_bool_faces`), `<= std3`,
`0` `sorry`, `0` `maxHeartbeats` overrides.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.QuadricCsgProd
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

local macro "ql " h:term : grind => `(grind| (fsteps_nogrp; ftactic => apply wp_load64_qc $h))
local macro "qs " h:term : grind => `(grind| (fsteps_nogrp; ftactic => apply wp_store64_qc $h))
local macro "qse " e:term:max h:term:max : grind =>
  `(grind| (fsteps_nogrp; ftactic => apply wp_store64_qc_eq $e $h))

private theorem qcsgListSwapAdj_genArrAt {base : BitVec 64} {ls : List QcsgSectorModel} {i : Nat}
  (hi : i + 1 < ls.length) {R : Mem 64 → Prop} {m : Mem 64}
  (hm : (QcsgGenArrAt QcsgSectorAt 64#64 base (ls.take i) ⋆
    QcsgSectorAt (base + BitVec.ofNat 64 (64 * i)) (ls[i + 1]'hi) ⋆
    QcsgSectorAt (base + BitVec.ofNat 64 (64 * (i + 1))) (ls[i]'(by omega)) ⋆
    QcsgGenArrAt QcsgSectorAt 64#64 (base + BitVec.ofNat 64 (64 * (i + 2))) (ls.drop (i + 2)) ⋆
      R) m) :
  (QcsgSectorArrayAt base (qcsgListSwapAdj ls i) ⋆ R) m := by
  rw [qcsgSectorArrayAt_eq_gen]
  have hEq : qcsgListSwapAdj ls i =
    ls.take i ++ [ls[i + 1]'hi, ls[i]'(by omega)] ++ ls.drop (i + 2) := by
    apply List.ext_getElem (by rw [qcsgListSwapAdj_length]; simp; omega)
    intro k hk1 hk2
    rw [qcsgListSwapAdj_getElem ls i k hi hk1]
    by_cases hlt : k < i
    · have hne1 : k ≠ i := by omega
      have hne2 : k ≠ i + 1 := by omega
      simp only [hne1, hne2, ↓reduceIte, List.append_assoc]
      rw [List.getElem_append_left (by simp; omega), List.getElem_take]
    · by_cases he1 : k = i
      · subst k; simp only [↓reduceIte, List.append_assoc]
        rw [List.getElem_append_right (by simp; omega)]
        simp [List.length_take_of_le (by omega : i ≤ ls.length)]
      · by_cases he2 : k = i + 1
        · subst k; simp only [show i + 1 ≠ i by omega, ↓reduceIte, List.append_assoc]
          rw [List.getElem_append_right (by simp; omega)]
          simp [List.length_take_of_le (by omega : i ≤ ls.length)]
        · simp only [he1, he2, ↓reduceIte]
          rw [List.getElem_append_right (by simp; omega)]
          have hL : (ls.take i ++ [ls[i + 1]'hi, ls[i]'(by omega)]).length = i + 2 := by
            simp [List.length_take_of_le (by omega : i ≤ ls.length)]
          simp only [hL, List.getElem_drop]; congr 1; omega
  rw [hEq, qcsg_genArrAt_append, qcsg_genArrAt_append]
  have hA : base + BitVec.ofNat 64 (64 * i) + 64#64 = base + BitVec.ofNat 64 (64 * (i + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
  simp only [List.length_take_of_le (by omega : i ≤ ls.length), List.length_append,
    List.length_cons, List.length_nil, QcsgGenArrAt, sep_emp, show (64#64 : BitVec 64).toNat =
      64 from rfl,
    hA]
  fperm hm

public theorem qcsgSectorJetCmp_cases_w (a b : QcsgSectorModel) :
  qcsgSectorJetCmp a b = -1 ∨ qcsgSectorJetCmp a b = 0 ∨ qcsgSectorJetCmp a b = 1 := by
  unfold qcsgSectorJetCmp; dsimp only; repeat (first | split | decide)

private theorem qcsg_sorted_implies_distinct {ls : List QcsgSectorModel}
  (hS : qcsgSectorSliceSorted ls) : qcsgSectorSliceDistinctJets ls := by
  intro i j hi hj hij h0
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · have := (qcsgSectorJetCmp_iff (ls[i]'hi) (ls[j]'hj)).1.mpr (hS i j hi hj hlt); omega
  · have := (qcsgSectorJetCmp_iff (ls[i]'hi) (ls[j]'hj)).2.1.mpr (hS j i hj hi hgt); omega

private theorem qcsgFaceOutBufAt_loads {p dst : BitVec 64} {cap cnt drop : Nat} {R : Mem 64 → Prop}
  {m : Mem 64} (hm : (QcsgFaceOutBufAt p dst cap cnt drop ⋆ R) m) :
  cap < 2 ^ 64 ∧ loadVal m i64 p = some dst ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 cap) := by
  obtain ⟨ma, mb, hu, hdj, ⟨hCap, _, _, harr⟩, hmb⟩ := sep_iff.mp hm
  have hA : (array64 p _ ⋆ R) m := sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
  have l0 := loadVal_array64 (i := 0) (by simp) hA; simp only [Nat.mul_zero, BitVec.add_zero] at l0
  exact ⟨hCap, l0, loadVal_array64 (i := 1) (by simp) hA⟩

private theorem qcsgFaceOutBufAt_store {p dst : BitVec 64} {cap cnt drop cnt' drop' : Nat}
  (hc' : cnt' < 2 ^ 64) (hd' : drop' < 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
  (hm : (QcsgFaceOutBufAt p dst cap cnt drop ⋆ R) m) :
  let m1 := storeMem m i64 (p + 16#64) (BitVec.ofNat 64 cnt')
  let m2 := storeMem m1 i64 (p + 24#64) (BitVec.ofNat 64 drop')
  storeOk m i64 (p + 16#64) ∧ storeOk m1 i64 (p + 24#64) ∧
  (QcsgFaceOutBufAt p dst cap cnt' drop' ⋆ R) m2 := by
  obtain ⟨ma, mb, hu, hdj, ⟨hCap, _, _, harr⟩, hmb⟩ := sep_iff.mp hm
  obtain ⟨ok2, hm1⟩ := store_array64 (i := 2) (BitVec.ofNat 64 cnt') (by simp)
    (sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩)
  obtain ⟨ok3, hm2⟩ := store_array64 (i := 3) (BitVec.ofNat 64 drop') (by simp) hm1
  obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp hm2
  exact ⟨ok2, ok3, sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨hCap, hc', hd', hA'⟩, hB'⟩⟩

public theorem qcsgTwinBufAt_loads {p dst : BitVec 64} {cap cnt br nC nF nB pad : Nat}
  {R : Mem 64 → Prop} {m : Mem 64}
  (hm : (QcsgTwinBufAt p dst cap cnt br nC nF nB pad ⋆ R) m) :
  cap < 2 ^ 64 ∧ br < 2 ^ 64 ∧ nC < 2 ^ 64 ∧ nF < 2 ^ 64 ∧
  loadVal m i64 p = some dst ∧ loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 cap) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 br) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 nC) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 nF) := by
  obtain ⟨ma, mb, hu, hdj, ⟨hCap, _, hBr, hNC, hNF, _, _, harr⟩, hmb⟩ := sep_iff.mp hm
  have hL := qcsg_array64_8_loads (sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩)
  exact ⟨hCap, hBr, hNC, hNF, hL.1, hL.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1⟩

public theorem qcsgTwinBufAt_store {p dst : BitVec 64} {cap cnt br nC nF nB pad cnt' nB' : Nat}
  (hc' : cnt' < 2 ^ 64) (hb' : nB' < 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
  (hm : (QcsgTwinBufAt p dst cap cnt br nC nF nB pad ⋆ R) m) :
  let m1 := storeMem m i64 (p + 16#64) (BitVec.ofNat 64 cnt')
  let m2 := storeMem m1 i64 (p + 48#64) (BitVec.ofNat 64 nB')
  storeOk m i64 (p + 16#64) ∧ storeOk m1 i64 (p + 48#64) ∧
  (QcsgTwinBufAt p dst cap cnt' br nC nF nB' pad ⋆ R) m2 := by
  obtain ⟨ma, mb, hu, hdj, ⟨hCap, _, hBr, hNC, hNF, _, hPad, harr⟩, hmb⟩ := sep_iff.mp hm
  obtain ⟨ok2, hm1⟩ := store_array64 (i := 2) (BitVec.ofNat 64 cnt') (by simp)
    (sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩)
  obtain ⟨ok6, hm2⟩ := store_array64 (i := 6) (BitVec.ofNat 64 nB') (by simp) hm1
  obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp hm2
  exact ⟨ok2, ok6, sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨hCap, hc', hBr, hNC, hNF, hb', hPad, hA'⟩, hB'⟩⟩

private theorem qcsgExtractOutFacesAux_append (cells : List QcsgCellModel)
  (xs ys : List QcsgFacePatchModel) (idx : Nat) :
  qcsgExtractOutFacesAux cells (xs ++ ys) idx = qcsgExtractOutFacesAux cells xs idx ++
      qcsgExtractOutFacesAux cells ys (idx + (qcsgExtractOutFacesAux cells xs idx).length) := by
  induction xs generalizing idx with
  | nil => simp [qcsgExtractOutFacesAux]
  | cons p rest ih =>
    simp only [List.cons_append, qcsgExtractOutFacesAux]
    split
    · exact ih idx
    · simp only [List.cons_append, List.length_cons]
      have hIdx : idx + ((qcsgExtractOutFacesAux cells rest (idx + 1)).length + 1) =
        idx + 1 + (qcsgExtractOutFacesAux cells rest (idx + 1)).length := by omega
      rw [hIdx]; exact congrArg _ (ih (idx + 1))

private theorem qcsgDroppedWallsCount_append (cells : List QcsgCellModel)
  (xs ys : List QcsgFacePatchModel) :
  qcsgDroppedWallsCount cells (xs ++ ys) =
    qcsgDroppedWallsCount cells xs + qcsgDroppedWallsCount cells ys := by
  induction xs with
  | nil => simp [qcsgDroppedWallsCount]
  | cons p rest ih => simp only [List.cons_append, qcsgDroppedWallsCount, ih, Nat.add_assoc]

/-! ## 4. Exact Sector Sorter (`8`), 3-Cell Producer (`9`), & Face Extractor (`10`) -/

/-- 8. FrameCalc V2.10 WP proof for `brep_qcsg_sort_branch_sectors`. -/
public theorem brep_qcsg_sort_branch_sectors_wp (Γ : Env)
  (hCmp : Γ.Has "brep_qcsg_sector_jet_cmp" brepQcsgSectorJetCmpSpec) :
  ∀ xs m Q X, brepQcsgSortBranchSectorsSpec xs m Q X →
    Func.wp Γ brep_qcsg_sort_branch_sectors.body xs m Q X := by
  dsimp [brep_qcsg_sort_branch_sectors]
  rintro ⟨secPtr, sfBv, degBv, brIdBv, ⟨⟩⟩ m Q X ⟨slice, R, hDeg, hRg, hm, hQ0⟩
  have hQ : QcHoldQ _ := ⟨hQ0⟩; clear hQ0
  let base := secPtr + BitVec.ofNat 64 (64 * sfBv.toNat)
  have failWith : ∀ cur ml, ¬ QcsgSortBranchInputOk sfBv.toNat brIdBv.toNat slice →
    List.Perm slice cur → (QcsgSectorArrayAt base cur ⋆ R) ml → Q (6#64, ()) ml :=
    fun cur ml hN hP hM => hQ.val 6#64 ml (Or.inr rfl) (fail6_iff_qc hN)
      (fun h => absurd h (by decide)) (fun _ => ⟨cur, hP, hM⟩)
  have h0N : (0 : BitVec 64).toNat = 0 := rfl; have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have h2N : (2 : BitVec 64).toNat = 2 := rfl
  have h16N : (16384 : BitVec 64).toNat = 16384 := rfl
  unfold Func.wp brep_qcsg_sort_branch_sectors_body
  sym =>
    fsteps_nogrp
    · ftactic => exact failWith slice m (fun h => by have := h.1; omega) (List.Perm.refl _) hm
    · ftactic =>
      exact failWith slice m
        (fun h => by have := h.2.1; unfold qcsgMaxSectors at this; omega) (List.Perm.refl _) hm
    · ftactic =>
      have hSub : ((16384 : BitVec 64) - degBv).toNat = 16384 - slice.length := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), h16N, hDeg]
      exact failWith slice m (fun h => by
        have := h.2.2.1; unfold qcsgMaxSectors at this; omega) (List.Perm.refl _) hm
    ftactic =>
      have hDeg2 : 2 ≤ slice.length := by omega
      have hDegMax : slice.length ≤ qcsgMaxSectors := by unfold qcsgMaxSectors; omega
      have hSfLe : sfBv.toNat + slice.length ≤ qcsgMaxSectors := by
        have hSub : ((16384 : BitVec 64) - degBv).toNat = 16384 - slice.length := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), h16N, hDeg]
        unfold qcsgMaxSectors; omega
      floop_inv (inv := fun (k, ()) ml => ml = m ∧ k.toNat ≤ slice.length ∧
          ∀ r (hr : r < slice.length), r < k.toNat →
            qcsgSectorEntryInputOk brIdBv.toNat (slice[r]'hr))
        (μ := fun (k, ()) => slice.length - k.toNat)
      · fjump; exact ⟨rfl, by omega, fun _ _ hr => by omega⟩
      · rename_i ih hkLe hPrev
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hkLt : k.toNat < slice.length := by omega
            have hmS := hm; rw [qcsgSectorArrayAt_eq_gen, qcsg_genArrAt_split hkLt] at hmS
            simp only [show (64#64 : BitVec 64).toNat = 64 from rfl] at hmS
            have hRo := qcsgSectorAt_to_ro (R := QcsgGenArrAt QcsgSectorAt 64#64 base
             (slice.take k.toNat) ⋆ QcsgGenArrAt QcsgSectorAt 64#64
             (base + BitVec.ofNat 64 (64 * (k.toNat + 1))) (slice.drop (k.toNat + 1)) ⋆ R)
             (fperm% hmS)
            rw [← qcsg_bv64_slice_idx64 secPtr sfBv k] at hRo
            rcases hRo with ⟨hBidL, _, hCwL, hCcwL, hOriL, hTxR, hTyR, hKpR,
             l0, _, l2, l3, l4, l5, l6, l7⟩
            let sk := slice[k.toNat]'hkLt
            sym =>
             ql l0; ql l2; ql l3; ql l4; ql l5; ql l6; ql l7
             fsteps_nogrp
             · ftactic =>
              exact failWith slice m (fun h => hc <| by
               rw [(h.2.2.2.1 k.toNat hkLt).1]; exact qcsg_bv64_ofNat_toNat_eq_w brIdBv)
               (List.Perm.refl _) hm
             · ftactic =>
              exact failWith slice m (fun h => (h.2.2.2.1 k.toNat hkLt).2.1 <|
               (bv64_ofNat_eq_iff_qc hCwL hCcwL).mp hc) (List.Perm.refl _) hm
             · ftactic =>
              exact failWith slice m (fun h => by
               have h1 := Nat.mod_eq_of_lt hOriL
               have := (h.2.2.2.1 k.toNat hkLt).2.2.1; omega) (List.Perm.refl _) hm
             · ftactic =>
              exact failWith slice m (fun h =>
               bv64_sec_fail_qc hTxR hc (h.2.2.2.1 k.toNat hkLt).2.2.2.1)
               (List.Perm.refl _) hm
             · ftactic =>
              exact failWith slice m (fun h =>
               bv64_sec_fail_qc hTyR hc (h.2.2.2.1 k.toNat hkLt).2.2.2.2.1)
               (List.Perm.refl _) hm
             · ftactic =>
              exact failWith slice m (fun h =>
               bv64_sec_fail_qc hKpR hc (h.2.2.2.1 k.toNat hkLt).2.2.2.2.2.1)
               (List.Perm.refl _) hm
             · ftactic =>
              obtain ⟨hx0, hy0⟩ := (bv64_or_eq_zero_iff_qc _ _).mp hc
              exact failWith slice m (fun h => (h.2.2.2.1 k.toNat hkLt).2.2.2.2.2.2.elim
               (· ((bv64_ofInt_eq_zero_iff_qc hTxR).mp hx0))
               (· ((bv64_ofInt_eq_zero_iff_qc hTyR).mp hy0))) (List.Perm.refl _) hm
             · ftactic =>
              have hk1 := bv64_add1_toNat_qc (x := k) (by omega)
              change slice.length - (k + (1 : BitVec 64)).toNat < slice.length - k.toNat
              omega
             · ftactic =>
              have hNz := hc; rename_i hBidB hCwNe hOriB hTxB hTyB hKpB
              have hSkOk : qcsgSectorEntryInputOk brIdBv.toNat sk := by
               refine ⟨(bv64_ofNat_eq_iff_qc hBidL brIdBv.isLt).mp (by
                rwa [qcsg_bv64_ofNat_toNat_eq_w]), fun he => hCwNe (congrArg _ he), by
                have h1 := Nat.mod_eq_of_lt hOriL; dsimp only [sk]; omega,
                bv64_sec_ok_qc hTxR hTxB, bv64_sec_ok_qc hTyR hTyB,
                bv64_sec_ok_qc hKpR hKpB, Classical.byContradiction fun h => hNz <|
                 (bv64_or_eq_zero_iff_qc _ _).mpr ⟨(bv64_ofInt_eq_zero_iff_qc hTxR).mpr
                  (Classical.byContradiction (h ∘ Or.inl)),
                  (bv64_ofInt_eq_zero_iff_qc hTyR).mpr (Classical.byContradiction (h ∘ Or.inr))⟩⟩
              have hk1 := bv64_add1_toNat_qc (x := k) (by omega)
              refine ⟨rfl, by omega, fun r hr hrl => ?_⟩
              by_cases hre : r = k.toNat
              · subst hre; exact hSkOk
              · exact hPrev r hr (by omega)
          · ftactic =>
            have hAllOk : ∀ r (hr : r < slice.length),
             qcsgSectorEntryInputOk brIdBv.toNat (slice[r]'hr) := fun r hr =>
             hPrev r hr (by omega)
            have hPermOk : ∀ cur, List.Perm slice cur →
             ∀ r (hr : r < cur.length), qcsgSectorEntryInputOk brIdBv.toNat (cur[r]'hr) := by
             intro cur hp r hr
             obtain ⟨q, hq, heq⟩ := List.getElem_of_mem (hp.mem_iff.mpr (List.getElem_mem hr))
             rw [← heq]; exact hAllOk q hq
            floop_inv (inv := fun (i, ()) ml => 1 ≤ i.toNat ∧ i.toNat ≤ slice.length ∧
              ∃ cur : List QcsgSectorModel, List.Perm slice cur ∧
               (QcsgSectorArrayAt base cur ⋆ R) ml ∧
               ∀ a b (ha : a < cur.length) (hb : b < cur.length),
                a < b → b < i.toNat → qcsgSectorJetLt (cur[a]'ha) (cur[b]'hb))
             (μ := fun (i, ()) => slice.length - i.toNat)
            · fjump
              exact ⟨by decide, by omega, slice, List.Perm.refl _, hm, fun _ _ _ _ h1 h2 => by
               omega⟩
            · rename_i ihO hi1 hiLe cur0 hP0 hm0 hSort0
              sym =>
               fsteps_nogrp
               · ftactic =>
                have hiLt : i.toNat < slice.length := by omega
                have hCurLen0 : cur0.length = slice.length := hP0.length_eq.symm
                floop_inv (inv := fun (j, dn, ()) ml => j.toNat ≤ i.toNat ∧
                  (dn = 0#64 ∨ dn = 1#64) ∧
                  ∃ cur : List QcsgSectorModel, List.Perm slice cur ∧
                   (QcsgSectorArrayAt base cur ⋆ R) ml ∧
                   qcsgInsertInnerInv cur i.toNat j.toNat ∧
                   (dn = 1#64 → ∃ (h1 : j.toNat - 1 < cur.length) (h2 : j.toNat < cur.length),
                    qcsgSectorJetLt (cur[j.toNat - 1]'h1) (cur[j.toNat]'h2)))
                 (μ := fun (j, dn, ()) => if dn = 0#64 then j.toNat + 1 else 0)
                · fjump
                  exact ⟨Nat.le_refl _, Or.inl rfl, cur0, hP0, hm0,
                   qcsg_sort_branch_sectors_sorted_perm.1 cur0 i.toNat hi1 (by omega) hSort0,
                   fun h => absurd h (by decide)⟩
                · rename_i ml ihI hjLe hDnC cur hPc hmC hInvC hDnLt
                  have hCL : cur.length = slice.length := hPc.length_eq.symm
                  apply wp_join_group (ts := []) (P := fun ⟨⟩ m2 =>
                   m2 = ml ∧ (j.toNat = 0 ∨ dn ≠ 0#64))
                  · rintro _Jex ⟨⟩ m2 ⟨rfl, hExit⟩
                    have hStop : j.toNat = 0 ∨ ∃ (h1 : j.toNat - 1 < cur.length)
                     (h2 : j.toNat < cur.length),
                     qcsgSectorJetLt (cur[j.toNat - 1]'h1) (cur[j.toNat]'h2) := by
                     rcases hDnC with rfl | rfl
                     · exact Or.inl (hExit.resolve_right (fun h => h rfl))
                     · exact Or.inr (hDnLt rfl)
                    have hSortedNext := qcsg_sort_branch_sectors_sorted_perm.2.2.1 cur
                     i.toNat j.toNat hInvC (fun k hk => (hPermOk cur hPc k hk).2.2.2) hStop
                    sym =>
                     fsteps_nogrp
                     · ftactic =>
                      have hi1 := bv64_add1_toNat_qc (x := i) (by omega)
                      change slice.length - (i + (1 : BitVec 64)).toNat <
                       slice.length - i.toNat; omega
                     · ftactic =>
                      have hi1N := bv64_add1_toNat_qc (x := i) (by omega)
                      exact ⟨by omega, by omega, cur, hPc, hmC,
                       fun a b ha hb hab hbi => hSortedNext a b ha hb hab (by omega)⟩
                  · intro _Jex _hJex; sym =>
                    fsteps_nogrp
                    · ftactic =>
                     have hDn0 := hc; rename_i hjPosB
                     have hjPos : 0 < j.toNat := by omega
                     have hjP : j.toNat - 1 + 1 < cur.length := by omega
                     have hjEq : j.toNat - 1 + 1 = j.toNat := by omega
                     have hmS := hmC
                     rw [qcsgSectorArrayAt_eq_gen, qcsg_genArrAt_split_adj hjP] at hmS
                     simp only [show (64#64 : BitVec 64).toNat = 64 from rfl] at hmS
                     have hRoP := qcsgSectorAt_to_ro (R := QcsgGenArrAt QcsgSectorAt 64#64
                      base (cur.take (j.toNat - 1)) ⋆
                      QcsgSectorAt (base + BitVec.ofNat 64 (64 * (j.toNat - 1 + 1)))
                       (cur[j.toNat - 1 + 1]'hjP) ⋆
                      QcsgGenArrAt QcsgSectorAt 64#64
                       (base + BitVec.ofNat 64 (64 * (j.toNat - 1 + 2)))
                       (cur.drop (j.toNat - 1 + 2)) ⋆ R) (fperm% hmS)
                     have hRoC := qcsgSectorAt_to_ro (R := QcsgGenArrAt QcsgSectorAt 64#64
                      base (cur.take (j.toNat - 1)) ⋆
                      QcsgSectorAt (base + BitVec.ofNat 64 (64 * (j.toNat - 1)))
                       (cur[j.toNat - 1]'(by omega)) ⋆
                      QcsgGenArrAt QcsgSectorAt 64#64
                       (base + BitVec.ofNat 64 (64 * (j.toNat - 1 + 2)))
                       (cur.drop (j.toNat - 1 + 2)) ⋆ R) (fperm% hmS)
                     rw [← qcsg_bv64_slice_sub1_idx64 (secPtr := secPtr) (sf := sfBv) hjPos] at hRoP
                     have hAddrC : base + BitVec.ofNat 64 (64 * (j.toNat - 1 + 1)) =
                      secPtr + (sfBv + j) * (64 : BitVec 64) := by
                      rw [hjEq, qcsg_bv64_slice_idx64]
                     rw [hAddrC] at hRoC
                     have hVp : qcsgSectorJetValid (cur[j.toNat - 1]'(by omega)) :=
                      (hPermOk cur hPc (j.toNat - 1) (by omega)).2.2.2
                     have hVc : qcsgSectorJetValid (cur[j.toNat - 1 + 1]'hjP) :=
                      (hPermOk cur hPc (j.toNat - 1 + 1) hjP).2.2.2
                     apply wp_call_of_spec; apply hCmp
                     dsimp only [vals, Arg.val, brepQcsgSectorJetCmpSpec]
                     refine ⟨cur[j.toNat - 1]'(by omega), cur[j.toNat - 1 + 1]'hjP,
                      hRoP, hRoC, fun rc hrc hne2 hval => ?_⟩
                     have hRne2 : rc ≠ 2#64 := hne2.mpr ⟨hVp, hVc⟩
                     have hRcEq := hval hRne2
                     sym =>
                      fsteps_nogrp
                      · ftactic =>
                       have hCmp0 : qcsgSectorJetCmp (cur[j.toNat - 1]'(by omega))
                        (cur[j.toNat - 1 + 1]'hjP) = 0 := by
                        have hC := qcsgSectorJetCmp_cases_w
                         (cur[j.toNat - 1]'(by omega)) (cur[j.toNat - 1 + 1]'hjP)
                        rcases hC with h | h | h
                        · rw [h] at hRcEq; rw [hRcEq] at hc
                          exact absurd hc (by decide)
                        · exact h
                        · rw [h] at hRcEq; rw [hRcEq] at hc
                          exact absurd hc (by decide)
                       exact failWith cur _ (fun hOk =>
                        (qcsg_sort_branch_sectors_sorted_perm.2.2.2 slice cur
                         brIdBv.toNat hPc hOk.2.2.2.1 hOk.2.2.2.2).2 (j.toNat - 1)
                         (j.toNat - 1 + 1) (by omega) hjP (by omega) hCmp0) hPc hmC
                      ftactic =>
                       rename_i hNe0
                       sym =>
                        fstep; fsteps_nogrp
                        · ftactic => simp [hDn0]
                        · ftactic =>
                         have hLt : qcsgSectorJetLt (cur[j.toNat - 1]'(by omega))
                          (cur[j.toNat]'(by omega)) := by
                          have hC := qcsgSectorJetCmp_cases_w (cur[j.toNat - 1]'(by omega))
                           (cur[j.toNat - 1 + 1]'hjP)
                          have hM1 : qcsgSectorJetCmp (cur[j.toNat - 1]'(by omega))
                           (cur[j.toNat - 1 + 1]'hjP) = -1 := by
                           rcases hC with h | h | h
                           · exact h
                           · rw [h] at hRcEq; rw [hRcEq] at hc
                             exact absurd hc (by decide)
                           · rw [h] at hRcEq; rw [hRcEq] at hc
                             exact absurd hc (by decide)
                          have hL := (qcsgSectorJetCmp_iff _ _).1.mp hM1
                          simpa only [hjEq] using hL
                         exact ⟨hjLe, Or.inr rfl, cur, hPc, hmC, hInvC,
                          fun _ => ⟨by omega, by omega, hLt⟩⟩
                        · ftactic =>
                         have hNlt := hc
                         have hSwapLt : qcsgSectorJetLt (cur[j.toNat]'(by omega))
                          (cur[j.toNat - 1]'(by omega)) := by
                          have hC := qcsgSectorJetCmp_cases_w (cur[j.toNat - 1]'(by omega))
                           (cur[j.toNat - 1 + 1]'hjP)
                          have hP1 : qcsgSectorJetCmp (cur[j.toNat - 1]'(by omega))
                           (cur[j.toNat - 1 + 1]'hjP) = 1 := by
                           rcases hC with h | h | h
                           · rw [h] at hRcEq; rw [hRcEq] at hNlt
                             exact absurd hNlt (by decide)
                           · rw [h] at hRcEq; exact absurd hRcEq hNe0
                           · exact h
                          have hL := (qcsgSectorJetCmp_iff _ _).2.1.mp hP1
                          simpa only [hjEq] using hL
                         have hAddrP : base + BitVec.ofNat 64 (64 * (j.toNat - 1))
                          = secPtr + (sfBv + j - (1 : BitVec 64)) * (64 : BitVec 64) :=
                          (qcsg_bv64_slice_sub1_idx64 hjPos).symm
                         have hmS1 : (QcsgSectorAt (secPtr + (sfBv + j - (1 : BitVec 64)) *
                           (64 : BitVec 64)) (cur[j.toNat - 1]'(by omega)) ⋆
                          QcsgSectorAt (secPtr + (sfBv + j) * (64 : BitVec 64))
                           (cur[j.toNat - 1 + 1]'hjP) ⋆
                          (QcsgGenArrAt QcsgSectorAt 64#64 base (cur.take (j.toNat - 1)) ⋆
                          QcsgGenArrAt QcsgSectorAt 64#64 (base + BitVec.ofNat 64
                           (64 * (j.toNat - 1 + 2)))
                           (cur.drop (j.toNat - 1 + 2)) ⋆ R)) ml := by
                          rw [← hAddrP, ← hAddrC]; exact fperm% hmS
                         obtain ⟨lp0, lp1, lp2, lp3, lp4, lp5, lp6, lp7,
                          lc0, sp0, lc1, sp1, lc2, sp2, lc3, sp3, lc4, sp4,
                          lc5, sp5, lc6, sp6, lc7, sp7, sc0, sc1, sc2, sc3,
                          sc4, sc5, sc6, sc7, hmP2⟩ := qcsgSectorAt_swap2 hmS1
                         sym =>
                          ql lp0; ql lp1; ql lp2; ql lp3; ql lp4; ql lp5; ql lp6; ql lp7; ql lc0
                          qs sp0; ql lc1; qs sp1; ql lc2; qs sp2; ql lc3; qs sp3; ql lc4; qs sp4
                          ql lc5; qs sp5; ql lc6; qs sp6; ql lc7; qs sp7; qs sc0; qs sc1; qs sc2
                          qs sc3; qs sc4; qs sc5; qs sc6; qs sc7
                          fsteps_nogrp
                          · ftactic =>
                           rw [hDn0, ite_eq_left (show (0 : BitVec 64) = 0#64 from rfl),
                            ite_eq_left (show (0 : BitVec 64) = 0#64 from rfl),
                            qcsg_bv64_sub1_toNat_w hjPos]; omega
                          · ftactic =>
                           rw [← hAddrP, ← hAddrC] at hmP2
                           have hmSw := qcsgListSwapAdj_genArrAt hjP (fperm% hmP2)
                           have hj1 := qcsg_bv64_sub1_toNat_w hjPos
                           refine ⟨by omega, Or.inl hDn0, qcsgListSwapAdj cur (j.toNat - 1),
                            hPc.trans (qcsgListSwapAdj_perm cur (j.toNat - 1)),
                            by rw [← hAddrP, ← hAddrC]; exact hmSw,
                            ?_, fun h => absurd (hDn0.symm.trans h) (by decide)⟩
                           rw [hj1]
                           exact qcsg_sort_branch_sectors_sorted_perm.2.1 cur
                            i.toNat j.toNat hjPos hInvC hSwapLt
                    · ftactic => exact ⟨rfl, Or.inr hc⟩
                    · ftactic => exact ⟨rfl, Or.inl (by omega)⟩
               · ftactic =>
                have hCL0 : cur0.length = slice.length := hP0.length_eq.symm
                have hSorted : qcsgSectorSliceSorted cur0 := fun a b ha hb hab =>
                 hSort0 a b ha hb hab (by omega)
                have hDist : qcsgSectorSliceDistinctJets slice :=
                 (qcsg_sort_branch_sectors_sorted_perm.2.2.2 cur0 slice brIdBv.toNat hP0.symm
                  (hPermOk cur0 hP0) (qcsg_sorted_implies_distinct hSorted)).2
                exact hQ.val 1#64 _ (Or.inl rfl)
                 ⟨fun _ => ⟨hDeg2, hDegMax, hSfLe, hAllOk, hDist⟩, fun _ => rfl⟩
                 (fun _ => ⟨cur0, hP0, hSorted, hPermOk cur0 hP0, hm0⟩)
                 (fun h => absurd h (by decide))

#assert_std3 brep_qcsg_sort_branch_sectors_wp

/-- 9. FrameCalc V2.10 WP proof for `brep_qcsg_produce_bool_3cells`. -/
public theorem brep_qcsg_produce_bool_3cells_wp (Γ : Env) :
  ∀ xs m Q X, brepQcsgProduceBool3CellsSpec xs m Q X →
    Func.wp Γ brep_qcsg_produce_bool_3cells.body xs m Q X := by
  dsimp [brep_qcsg_produce_bool_3cells]
  rintro ⟨cPtr, nCBv, opBv, ⟨⟩⟩ m Q X ⟨cells, R, hNC, hRg, hm, hQ0⟩
  have hQ : QcHoldQ _ := ⟨hQ0⟩; clear hQ0
  have h0N : (0 : BitVec 64).toNat = 0 := rfl; have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have h2N : (2 : BitVec 64).toNat = 2 := rfl; have h4096N : (4096 : BitVec 64).toNat = 4096 := rfl
  unfold Func.wp brep_qcsg_produce_bool_3cells_body
  sym =>
    fsteps_nogrp
    · ftactic => exact fail6_mut_post (fun h => by have := h.1; omega) hQ
    · ftactic =>
      exact fail6_mut_post (fun h => by have := h.2.1; unfold qcsgMaxCells at this; omega) hQ
    · ftactic => exact fail6_mut_post (fun h => by have := h.2.2.1; omega) hQ
    ftactic =>
      have hC2 : 2 ≤ cells.length := by omega
      have hCMax : cells.length ≤ qcsgMaxCells := by unfold qcsgMaxCells; omega
      have hOpLe : opBv.toNat ≤ 2 := by omega
      floop_inv (inv := fun (c, ()) ml => ml = m ∧ c.toNat ≤ cells.length ∧
          ∀ k (hk : k < cells.length), k < c.toNat →
            QcsgCellInputEntryOk cells.length k (cells[k]'hk))
        (μ := fun (c, ()) => cells.length - c.toNat)
      · fjump; exact ⟨rfl, by omega, fun _ _ hk => by omega⟩
      · rename_i ih hcLe hPrev
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hcLt : c.toNat < cells.length := by omega
            have hmS := hm; rw [qcsgCellArrayAt_eq_gen, qcsg_genArrAt_split hcLt] at hmS
            simp only [show (64#64 : BitVec 64).toNat = 64 from rfl] at hmS
            have hRo := qcsgCellAt_to_ro (R := QcsgGenArrAt QcsgCellAt 64#64 cPtr (cells.take
              c.toNat)
             ⋆ QcsgGenArrAt QcsgCellAt 64#64 (cPtr + BitVec.ofNat 64 (64 * (c.toNat + 1)))
              (cells.drop (c.toNat + 1)) ⋆ R) (fperm% hmS)
            rw [← bv64_mul64_qc] at hRo
            rcases hRo with ⟨hIdL, hAL, hBL, _, hUL, hCpL, hFlL, _, l0, l1, l2, _, l4, l5, l6, _⟩
            let cl := cells[c.toNat]'hcLt
            sym =>
             ql l0; ql l1; ql l2; ql l4; ql l5; ql l6
             fsteps_nogrp
             · ftactic =>
              exact fail6_mut_post (fun h => hc <| by
               rw [(h.2.2.2 c.toNat hcLt).1]; exact qcsg_bv64_ofNat_toNat_eq_w c) hQ
             · ftactic =>
              exact fail6_mut_post (fun h => by
               have h1 := Nat.mod_eq_of_lt hAL
               have := (h.2.2.2 c.toNat hcLt).2.1; omega) hQ
             · ftactic =>
              exact fail6_mut_post (fun h => by
               have h1 := Nat.mod_eq_of_lt hBL
               have := (h.2.2.2 c.toNat hcLt).2.2.1; omega) hQ
             · ftactic =>
              exact fail6_mut_post (fun h => by
               have h1 := Nat.mod_eq_of_lt hUL
               have := (h.2.2.2 c.toNat hcLt).2.2.2.1; omega) hQ
             · ftactic =>
              exact fail6_mut_post (fun h => by
               have h1 := Nat.mod_eq_of_lt hCpL
               have := (h.2.2.2 c.toNat hcLt).2.2.2.2.1; omega) hQ
             · ftactic =>
              exact fail6_mut_post (fun h => hc <| by
               rw [(h.2.2.2 c.toNat hcLt).2.2.2.2.2.1]; rfl) hQ
             ftactic =>
              have hFlB := hc; rename_i hIdB hAB hBB hUB hCpB
              apply wp_join_group (ts := []) (P := fun ⟨⟩ ml => ml = m ∧
               QcsgCellInputEntryOk cells.length c.toNat cl)
              · rintro _Jc ⟨⟩ ml ⟨rfl, hEntry⟩
                sym =>
                 fsteps_nogrp
                 · ftactic =>
                  have hc1 := bv64_add1_toNat_qc (x := c) (by omega)
                  change cells.length - (c + (1 : BitVec 64)).toNat < cells.length - c.toNat; omega
                 · ftactic =>
                  have hc1 := bv64_add1_toNat_qc (x := c) (by omega)
                  refine ⟨rfl, by omega, fun k hk hkl => ?_⟩
                  by_cases hke : k = c.toNat
                  · subst hke; exact hEntry
                  · exact hPrev k hk (by omega)
              · intro _Jc _hJc; sym =>
                fsteps_nogrp
                · ftactic =>
                 rename_i hc0
                 have hc0' : c.toNat = 0 := by have := congrArg BitVec.toNat hc0; simpa using this
                 exact fail6_mut_post (fun h => hc <| by
                  rw [((h.2.2.2 c.toNat hcLt).2.2.2.2.2.2.1 hc0').1]; rfl) hQ
                · ftactic =>
                 rename_i hc0 _
                 have hc0' : c.toNat = 0 := by have := congrArg BitVec.toNat hc0; simpa using this
                 exact fail6_mut_post (fun h => hc <| by
                  rw [((h.2.2.2 c.toNat hcLt).2.2.2.2.2.2.1 hc0').2.1]; rfl) hQ
                · ftactic =>
                 rename_i hc0 _ _
                 have hc0' : c.toNat = 0 := by have := congrArg BitVec.toNat hc0; simpa using this
                 exact fail6_mut_post (fun h => hc <| by
                  rw [((h.2.2.2 c.toNat hcLt).2.2.2.2.2.2.1 hc0').2.2]; rfl) hQ
                · ftactic =>
                 have hB0 := hc; rename_i hc0 hU1 hA0
                 have hc0' : c.toNat = 0 := by have := congrArg BitVec.toNat hc0; simpa using this
                 exact ⟨rfl,
                  (bv64_ofNat_eq_iff_qc hIdL c.isLt).mp (by rwa [qcsg_bv64_ofNat_toNat_eq_w]),
                  by have := Nat.mod_eq_of_lt hAL; dsimp only [cl]; omega,
                  by have := Nat.mod_eq_of_lt hBL; dsimp only [cl]; omega,
                  by have := Nat.mod_eq_of_lt hUL; dsimp only [cl]; omega,
                  by have := Nat.mod_eq_of_lt hCpL; dsimp only [cl]; omega,
                  (bv64_ofNat_eq_iff_qc hFlL (b := 1) (by decide)).mp hFlB,
                  fun _ => ⟨(bv64_ofNat_eq_iff_qc hUL (b := 1) (by decide)).mp hU1,
                   (bv64_ofNat_eq_iff_qc hAL (b := 0) (by decide)).mp hA0,
                   (bv64_ofNat_eq_iff_qc hBL (b := 0) (by decide)).mp hB0⟩,
                  fun hn => absurd hc0' hn⟩
                · ftactic =>
                 rename_i hcN0
                 have hcN : c.toNat ≠ 0 := fun h =>
                  hcN0 (BitVec.eq_of_toNat_eq (by simpa using h))
                 exact fail6_mut_post (fun h => hc <| by
                  rw [(h.2.2.2 c.toNat hcLt).2.2.2.2.2.2.2 hcN]; rfl) hQ
                · ftactic =>
                 have hU0 := hc; rename_i hcN0
                 have hcN : c.toNat ≠ 0 := fun h =>
                  hcN0 (BitVec.eq_of_toNat_eq (by simpa using h))
                 exact ⟨rfl,
                  (bv64_ofNat_eq_iff_qc hIdL c.isLt).mp (by rwa [qcsg_bv64_ofNat_toNat_eq_w]),
                  by have := Nat.mod_eq_of_lt hAL; dsimp only [cl]; omega,
                  by have := Nat.mod_eq_of_lt hBL; dsimp only [cl]; omega,
                  by have := Nat.mod_eq_of_lt hUL; dsimp only [cl]; omega,
                  by have := Nat.mod_eq_of_lt hCpL; dsimp only [cl]; omega,
                  (bv64_ofNat_eq_iff_qc hFlL (b := 1) (by decide)).mp hFlB,
                  fun h0 => absurd h0 hcN,
                  fun _ => (bv64_ofNat_eq_iff_qc hUL (b := 0) (by decide)).mp hU0⟩
          · ftactic =>
            have hInOk : QcsgCellsInputOk cells opBv.toNat :=
             ⟨hC2, hCMax, hOpLe, fun k hk => hPrev k hk (by omega)⟩
            floop_inv (inv := fun (c, ()) ml => c.toNat ≤ cells.length ∧
              (QcsgCellArrayAt cPtr ((cells.take c.toNat).map (qcsgProduceCell opBv.toNat) ++
               cells.drop c.toNat) ⋆ R) ml)
             (μ := fun (c, ()) => cells.length - c.toNat)
            · fjump; exact ⟨by omega, by simpa using hm⟩
            · rename_i ml ih2 hcLe2 hmC2
              sym =>
               fsteps_nogrp
               · ftactic =>
                have hcLt : c.toNat < cells.length := by omega
                have hPrefL : ((cells.take c.toNat).map (qcsgProduceCell opBv.toNat)).length =
                 c.toNat := by simp; omega
                have hDropEq : cells.drop c.toNat =
                 (cells[c.toNat]'hcLt) :: cells.drop (c.toNat + 1) :=
                 List.drop_eq_getElem_cons hcLt
                rw [qcsgCellArrayAt_eq_gen, hDropEq, qcsg_genArrAt_append, hPrefL, QcsgGenArrAt]
                 at hmC2
                simp only [show (64#64 : BitVec 64).toNat = 64 from rfl] at hmC2
                have hRo := qcsgCellAt_to_ro (R := QcsgGenArrAt QcsgCellAt 64#64 cPtr
                 ((cells.take c.toNat).map (qcsgProduceCell opBv.toNat)) ⋆
                 QcsgGenArrAt QcsgCellAt 64#64 (cPtr + BitVec.ofNat 64 (64 * c.toNat) + 64#64)
                  (cells.drop (c.toNat + 1)) ⋆ R) (fperm% hmC2)
                rw [← bv64_mul64_qc] at hRo
                rcases hRo with ⟨_, _, _, _, _, _, _, _, _, l1, l2, _, _, _, _, _⟩
                let cl := cells[c.toNat]'hcLt
                have hA1 : cl.inA ≤ 1 := (hInOk.2.2.2 c.toNat hcLt).2.1
                have hB1 : cl.inB ≤ 1 := (hInOk.2.2.2 c.toNat hcLt).2.2.1
                have hKpLt : qssiBoolOpBit opBv.toNat cl.inA cl.inB < 2 ^ 64 := by
                 unfold qssiBoolOpBit; repeat (first | split | decide)
                sym =>
                 ql l1; ql l2
                 fsteps_nogrp; ftactic =>
                  let Pkp : Tup Val [i64] → Mem 64 → Prop := fun (kpV, ()) m2 =>
                   ml = m2 ∧ kpV = BitVec.ofNat 64 (qssiBoolOpBit opBv.toNat cl.inA cl.inB)
                  apply wp_join_group (ts := [i64]) (P := Pkp)
                  · rintro _Jk ⟨kpV, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
                    obtain ⟨okSt, hmSt⟩ := qcsgCellAt_store_kept hKpLt (fperm% hmC2)
                    rw [← bv64_mul64_qc] at okSt
                    have hMemEq : storeMem ml i64 (cPtr + c * (64 : BitVec 64) + 24#64)
                     (BitVec.ofNat 64 (qssiBoolOpBit opBv.toNat cl.inA cl.inB)) =
                     storeMem ml i64 (cPtr + BitVec.ofNat 64 (64 * c.toNat) + 24#64)
                     (BitVec.ofNat 64 (qssiBoolOpBit opBv.toNat cl.inA cl.inB)) := by
                     rw [bv64_mul64_qc]
                    sym =>
                     qs okSt
                     fsteps_nogrp
                     · ftactic =>
                      have hc1 := bv64_add1_toNat_qc (x := c) (by omega)
                      change cells.length - (c + (1 : BitVec 64)).toNat <
                       cells.length - c.toNat; omega
                     · ftactic =>
                      have hc1 := bv64_add1_toNat_qc (x := c) (by omega)
                      refine ⟨by omega, ?_⟩
                      rw [qcsgCellArrayAt_eq_gen, hc1, hMemEq,
                       List.take_succ_eq_append_getElem hcLt, List.map_append,
                       List.map_cons, List.map_nil, List.append_assoc,
                       List.cons_append, List.nil_append, qcsg_genArrAt_append, hPrefL,
                       QcsgGenArrAt]
                      simp only [show (64#64 : BitVec 64).toNat = 64 from rfl]
                      exact fperm% hmSt
                  · intro _Jk _hJk; sym =>
                    fsteps
                    · ftactic =>
                     have h0 : opBv.toNat = 0 := by
                      have := congrArg BitVec.toNat hc; simpa using this
                     exact ⟨rfl, by rw [h0]; exact qcsg_bv64_bool_or_w hA1 hB1⟩
                    · ftactic =>
                     have h1 : opBv.toNat = 1 := by
                      have := congrArg BitVec.toNat hc; simpa using this
                     exact ⟨rfl, by rw [h1]; exact qcsg_bv64_bool_and_w hA1 hB1⟩
                    · ftactic =>
                     have h2 : opBv.toNat = 2 := by
                      rename_i hN0
                      have n0 : opBv.toNat ≠ 0 := fun h =>
                       hN0 (BitVec.eq_of_toNat_eq (by simpa using h))
                      have n1 : opBv.toNat ≠ 1 := fun h =>
                       hc (BitVec.eq_of_toNat_eq (by simpa using h))
                      omega
                     exact ⟨rfl, by rw [h2]; exact qcsg_bv64_bool_diff_w hA1 hB1⟩
               · ftactic =>
                have hcEq : c.toNat = cells.length := by omega
                rw [hcEq, List.take_length, List.drop_length, List.append_nil] at hmC2
                exact hQ.val 1#64 _ (Or.inl rfl) ⟨fun _ => hInOk, fun _ => rfl⟩
                 (fun _ => hmC2) (fun h => absurd h (by decide))

#assert_std3 brep_qcsg_produce_bool_3cells_wp

private theorem qcsg_extract_emit_mem {pPtr dstPtr outPtr : BitVec 64}
    {cells : List QcsgCellModel} {patches : List QcsgFacePatchModel} {f w : BitVec 64}
    {outPref : List QcsgOutFaceModel} {of : QcsgOutFaceModel} {cap initCnt initDrop rem : Nat}
    {ori : Int} {R : Mem 64 → Prop} {m : Mem 64} (hfLt : f.toNat < patches.length)
    (hPrefL : ((patches.take f.toNat).map (qcsgUpdateFacePatch cells)).length = f.toNat)
    (hOutEq : qcsgExtractOutFaces cells (patches.take (f.toNat + 1)) = outPref ++ [of])
    (hUpd : qcsgUpdateFacePatch cells (patches[f.toNat]'hfLt) =
      { patches[f.toNat]'hfLt with onBoundary := 1, outOrient := ori })
    (hRemS : cap - (outPref.length + 1) = rem)
    (hAddrF : pPtr + f * (64 : BitVec 64) = pPtr + BitVec.ofNat 64 (64 * f.toNat))
    (hAddrW : dstPtr + w * (64 : BitVec 64) = dstPtr + BitVec.ofNat 64 (64 * outPref.length))
    (hmO : (QcsgOutFaceAt (dstPtr + w * (64 : BitVec 64)) of ⋆
      QcsgOutFaceSlots (dstPtr + w * (64 : BitVec 64) + 64#64) rem ⋆
      QcsgFacePatchAt (pPtr + f * (64 : BitVec 64))
        { patches[f.toNat]'hfLt with onBoundary := 1, outOrient := ori } ⋆
      (QcsgGenArrAt QcsgFacePatchAt 64#64 pPtr
        ((patches.take f.toNat).map (qcsgUpdateFacePatch cells)) ⋆
      QcsgGenArrAt QcsgFacePatchAt 64#64 (pPtr + f * (64 : BitVec 64) + 64#64)
        (patches.drop (f.toNat + 1)) ⋆ QcsgOutFaceArrayAt dstPtr outPref ⋆
      QcsgFaceOutBufAt outPtr dstPtr cap initCnt initDrop ⋆ R)) m) :
    (QcsgFacePatchArrayAt pPtr ((patches.take (f.toNat + 1)).map (qcsgUpdateFacePatch cells) ++
      patches.drop (f.toNat + 1)) ⋆
      QcsgOutFaceArrayAt dstPtr (qcsgExtractOutFaces cells (patches.take (f.toNat + 1))) ⋆
      QcsgOutFaceSlots (dstPtr + BitVec.ofNat 64
        (64 * (qcsgExtractOutFaces cells (patches.take (f.toNat + 1))).length))
        (cap - (qcsgExtractOutFaces cells (patches.take (f.toNat + 1))).length) ⋆
      QcsgFaceOutBufAt outPtr dstPtr cap initCnt initDrop ⋆ R) m := by
  rw [hOutEq, List.length_append, List.length_cons, List.length_nil, qcsgFacePatchArrayAt_eq_gen,
    qcsgOutFaceArrayAt_eq_gen, List.take_succ_eq_append_getElem hfLt, List.map_append,
    List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append,
    qcsg_genArrAt_append, qcsg_genArrAt_append, hPrefL, QcsgGenArrAt, QcsgGenArrAt, hUpd]
  have hAdd64 : dstPtr + BitVec.ofNat 64 (64 * outPref.length) + 64#64 =
      dstPtr + BitVec.ofNat 64 (64 * (outPref.length + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
  rw [hRemS, ← hAdd64]
  simp only [show (64#64 : BitVec 64).toNat = 64 from rfl, ← qcsgOutFaceArrayAt_eq_gen]
  have hP1 : QcsgFacePatchAt (pPtr + BitVec.ofNat 64 (64 * f.toNat))
      { patches[f.toNat]'hfLt with onBoundary := 1, outOrient := ori } =
      QcsgFacePatchAt (pPtr + f * (64 : BitVec 64))
      { patches[f.toNat]'hfLt with onBoundary := 1, outOrient := ori } := by rw [hAddrF]
  have hP2 : QcsgGenArrAt QcsgFacePatchAt 64#64
      (pPtr + BitVec.ofNat 64 (64 * f.toNat) + 64#64) (patches.drop (f.toNat + 1)) =
      QcsgGenArrAt QcsgFacePatchAt 64#64
      (pPtr + f * (64 : BitVec 64) + 64#64) (patches.drop (f.toNat + 1)) := by rw [hAddrF]
  have hP3 : QcsgOutFaceAt (dstPtr + BitVec.ofNat 64 (64 * outPref.length)) of =
      QcsgOutFaceAt (dstPtr + w * (64 : BitVec 64)) of := by rw [hAddrW]
  have hP4 : QcsgOutFaceSlots (dstPtr + BitVec.ofNat 64 (64 * outPref.length) + 64#64) rem =
      QcsgOutFaceSlots (dstPtr + w * (64 : BitVec 64) + 64#64) rem := by rw [hAddrW]
  rw [hP1, hP2, hP3, hP4]; exact fperm% [QcsgOutFaceArrayAt] hmO

private theorem qcsg_extract_skip_mem
    {cells : List QcsgCellModel} {patches : List QcsgFacePatchModel}
    {pPtr dstPtr outPtr : BitVec 64} {cap initCnt initDrop : Nat} {R : Mem 64 → Prop}
    {f : BitVec 64} {ml : Mem 64}
    (hfLt : f.toNat < patches.length)
    (hPrefL : ((patches.take f.toNat).map (qcsgUpdateFacePatch cells)).length = f.toNat)
    (heq : qcsgCellKept cells (patches[f.toNat]'hfLt).cellPos =
      qcsgCellKept cells (patches[f.toNat]'hfLt).cellNeg)
    (hmU : (QcsgFacePatchAt (pPtr + BitVec.ofNat 64 (64 * f.toNat))
        { patches[f.toNat]'hfLt with onBoundary := 0, outOrient := 0 } ⋆
      (QcsgGenArrAt QcsgFacePatchAt 64#64 pPtr
          ((patches.take f.toNat).map (qcsgUpdateFacePatch cells)) ⋆
        (QcsgGenArrAt QcsgFacePatchAt 64#64
          (pPtr + BitVec.ofNat 64 (64 * f.toNat) + 64#64) (patches.drop (f.toNat + 1)) ⋆
        (QcsgOutFaceArrayAt dstPtr (qcsgExtractOutFaces cells (patches.take f.toNat)) ⋆
        (QcsgOutFaceSlots (dstPtr + BitVec.ofNat 64
          (64 * (qcsgExtractOutFaces cells (patches.take f.toNat)).length))
          (cap - (qcsgExtractOutFaces cells (patches.take f.toNat)).length) ⋆
        (QcsgFaceOutBufAt outPtr dstPtr cap initCnt initDrop ⋆ R))))))
      (storeMem (storeMem ml i64 (pPtr + BitVec.ofNat 64 (64 * f.toNat) + 48#64) 0#64)
        i64 (pPtr + BitVec.ofNat 64 (64 * f.toNat) + 56#64) (BitVec.ofInt 64 0))) :
    qcsgExtractOutFaces cells (patches.take (f.toNat + 1)) =
      qcsgExtractOutFaces cells (patches.take f.toNat) ∧
    (QcsgFacePatchArrayAt pPtr ((patches.take (f.toNat + 1)).map (qcsgUpdateFacePatch cells) ++
        patches.drop (f.toNat + 1)) ⋆
      QcsgOutFaceArrayAt dstPtr (qcsgExtractOutFaces cells (patches.take (f.toNat + 1))) ⋆
      QcsgOutFaceSlots (dstPtr + BitVec.ofNat 64
        (64 * (qcsgExtractOutFaces cells (patches.take (f.toNat + 1))).length))
        (cap - (qcsgExtractOutFaces cells (patches.take (f.toNat + 1))).length) ⋆
      QcsgFaceOutBufAt outPtr dstPtr cap initCnt initDrop ⋆ R)
      (storeMem (storeMem ml i64 (pPtr + f * (64 : BitVec 64) + 48#64) 0#64)
        i64 (pPtr + f * (64 : BitVec 64) + 56#64) (0 : BitVec 64)) := by
  have hOutEq : qcsgExtractOutFaces cells (patches.take (f.toNat + 1)) =
      qcsgExtractOutFaces cells (patches.take f.toNat) := by
    rw [List.take_succ_eq_append_getElem hfLt]; unfold qcsgExtractOutFaces
    rw [qcsgExtractOutFacesAux_append]; simp [qcsgExtractOutFacesAux, heq]
  have hUpd : qcsgUpdateFacePatch cells (patches[f.toNat]'hfLt) =
      { patches[f.toNat]'hfLt with onBoundary := 0, outOrient := 0 } := by
    unfold qcsgUpdateFacePatch; simp only [heq, ↓reduceIte]
  have hMU : storeMem (storeMem ml i64 (pPtr + f * (64 : BitVec 64) + 48#64) 0#64)
      i64 (pPtr + f * (64 : BitVec 64) + 56#64) (0 : BitVec 64) =
      storeMem (storeMem ml i64 (pPtr + BitVec.ofNat 64 (64 * f.toNat) + 48#64) 0#64)
      i64 (pPtr + BitVec.ofNat 64 (64 * f.toNat) + 56#64) (BitVec.ofInt 64 0) := by
    rw [bv64_mul64_qc]; rfl
  refine ⟨hOutEq, ?_⟩
  rw [hMU, hOutEq, qcsgFacePatchArrayAt_eq_gen, List.take_succ_eq_append_getElem hfLt,
    List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
    List.nil_append, qcsg_genArrAt_append, hPrefL, QcsgGenArrAt, hUpd]
  simp only [show (64#64 : BitVec 64).toNat = 64 from rfl]
  exact fperm% hmU

private theorem qcsg_extract_rem_succ
    {cells : List QcsgCellModel} {patches : List QcsgFacePatchModel} {f cap : Nat}
    (hfLt : f < patches.length)
    (hne : qcsgCellKept cells (patches[f]'hfLt).cellPos ≠
      qcsgCellKept cells (patches[f]'hfLt).cellNeg)
    (hOutStep : (qcsgExtractOutFaces cells (patches.take (f + 1))).length ≤ cap) :
    ∃ r, cap - (qcsgExtractOutFaces cells (patches.take f)).length = r + 1 := by
  rw [List.take_succ_eq_append_getElem hfLt] at hOutStep
  unfold qcsgExtractOutFaces at hOutStep
  rw [qcsgExtractOutFacesAux_append, List.length_append, Nat.zero_add] at hOutStep
  have hLen1 : (qcsgExtractOutFacesAux cells [patches[f]'hfLt]
      (qcsgExtractOutFacesAux cells (patches.take f) 0).length).length = 1 := by
    simp only [qcsgExtractOutFacesAux, hne, ↓reduceIte, List.length_cons, List.length_nil]
  rw [hLen1] at hOutStep
  exact ⟨cap - (qcsgExtractOutFaces cells (patches.take f)).length - 1, by
    unfold qcsgExtractOutFaces; omega⟩

private theorem qcsg_extract_emit_drop
    {cells : List QcsgCellModel} {patches : List QcsgFacePatchModel} {f drop : Nat}
    (hfLt : f < patches.length)
    (hne : qcsgCellKept cells (patches[f]'hfLt).cellPos ≠
      qcsgCellKept cells (patches[f]'hfLt).cellNeg)
    (hDrEq : drop = qcsgDroppedWallsCount cells (patches.take f)) :
    drop = qcsgDroppedWallsCount cells (patches.take (f + 1)) := by
  rw [hDrEq, List.take_succ_eq_append_getElem hfLt, qcsgDroppedWallsCount_append]
  simp only [qcsgDroppedWallsCount, show ¬ (qcsgCellKept cells (patches[f]'hfLt).cellPos = 1 ∧
    qcsgCellKept cells (patches[f]'hfLt).cellNeg = 1) by omega, ↓reduceIte, Nat.add_zero]

private theorem qcsg_extract_emit_prep
    {cells : List QcsgCellModel} {patches : List QcsgFacePatchModel}
    {pPtr dstPtr outPtr f w : BitVec 64} {cap initCnt initDrop rem : Nat}
    {R : Mem 64 → Prop} {ml : Mem 64} (ori : Int)
    (hfLt : f.toNat < patches.length)
    (hOri : -1 ≤ ori ∧ ori ≤ 1)
    (hRemEq : cap - (qcsgExtractOutFaces cells (patches.take f.toNat)).length = rem + 1)
    (hAddrF : pPtr + f * (64 : BitVec 64) = pPtr + BitVec.ofNat 64 (64 * f.toNat))
    (hAddrW : dstPtr + w * (64 : BitVec 64) =
      dstPtr + BitVec.ofNat 64 (64 * (qcsgExtractOutFaces cells (patches.take f.toNat)).length))
    (hmL : ((QcsgGenArrAt QcsgFacePatchAt 64#64 pPtr
        ((patches.take f.toNat).map (qcsgUpdateFacePatch cells)) ⋆
      (QcsgFacePatchAt (pPtr + BitVec.ofNat 64 (64 * f.toNat)) (patches[f.toNat]'hfLt) ⋆
       QcsgGenArrAt QcsgFacePatchAt 64#64 (pPtr + BitVec.ofNat 64 (64 * f.toNat) + 64#64)
        (patches.drop (f.toNat + 1)))) ⋆
      QcsgOutFaceArrayAt dstPtr (qcsgExtractOutFaces cells (patches.take f.toNat)) ⋆
      QcsgOutFaceSlots (dstPtr + BitVec.ofNat 64
        (64 * (qcsgExtractOutFaces cells (patches.take f.toNat)).length))
        (cap - (qcsgExtractOutFaces cells (patches.take f.toNat)).length) ⋆
      QcsgFaceOutBufAt outPtr dstPtr cap initCnt initDrop ⋆ R) ml) :
    let m1 := storeMem ml i64 (pPtr + f * (64 : BitVec 64) + 48#64) 1#64
    let m2 := storeMem m1 i64 (pPtr + f * (64 : BitVec 64) + 56#64) (BitVec.ofInt 64 ori)
    storeOk ml i64 (pPtr + f * (64 : BitVec 64) + 48#64) ∧
    storeOk m1 i64 (pPtr + f * (64 : BitVec 64) + 56#64) ∧
    (QcsgOutFaceSlots (dstPtr + w * (64 : BitVec 64)) (rem + 1) ⋆
      QcsgFacePatchAt (pPtr + f * (64 : BitVec 64))
        { patches[f.toNat]'hfLt with onBoundary := 1, outOrient := ori } ⋆
      (QcsgGenArrAt QcsgFacePatchAt 64#64 pPtr
        ((patches.take f.toNat).map (qcsgUpdateFacePatch cells)) ⋆
      QcsgGenArrAt QcsgFacePatchAt 64#64 (pPtr + f * (64 : BitVec 64) + 64#64)
        (patches.drop (f.toNat + 1)) ⋆
      QcsgOutFaceArrayAt dstPtr (qcsgExtractOutFaces cells (patches.take f.toNat)) ⋆
      QcsgFaceOutBufAt outPtr dstPtr cap initCnt initDrop ⋆ R)) m2 := by
  obtain ⟨ok6, ok7, hmU⟩ := qcsgFacePatchAt_store_bnd (ob := 1) (ori := ori) (by decide)
    (qcsg_qc_i64_sm (by omega) (by omega)) (fperm% hmL)
  rw [← hAddrF] at ok6 ok7 hmU
  refine ⟨ok6, ok7, ?_⟩
  rw [hAddrW, ← hRemEq]; exact fperm% hmU

private theorem qcsg_extract_take_le {cells : List QcsgCellModel}
    {patches : List QcsgFacePatchModel} {n cap : Nat}
    (hLe : (qcsgExtractOutFaces cells patches).length ≤ cap) :
    (qcsgExtractOutFaces cells (patches.take n)).length ≤ cap := by
  have hEq : (qcsgExtractOutFaces cells (patches.take n ++ patches.drop n)).length =
      (qcsgExtractOutFaces cells patches).length := by rw [List.take_append_drop]
  unfold qcsgExtractOutFaces at hEq hLe
  rw [qcsgExtractOutFacesAux_append, List.length_append] at hEq
  unfold qcsgExtractOutFaces; omega

private theorem qcsg_cellKept_getElem {cells : List QcsgCellModel} {i : Nat}
    (hi : i < cells.length) : qcsgCellKept cells i = (cells[i]'hi).kept := by
  unfold qcsgCellKept; rw [List.getElem?_eq_getElem hi]

/-- 10. FrameCalc V2.10 WP proof for `brep_qcsg_extract_bool_faces`. -/
public theorem brep_qcsg_extract_bool_faces_wp (Γ : Env) :
  ∀ xs m Q X, brepQcsgExtractBoolFacesSpec xs m Q X →
    Func.wp Γ brep_qcsg_extract_bool_faces.body xs m Q X := by
  dsimp [brep_qcsg_extract_bool_faces]
  rintro ⟨cPtr, nCBv, pPtr, nFBv, nSBv, outPtr, ⟨⟩⟩ m Q X
    ⟨cells, patches, dstPtr, cap, initCnt, initDrop, R, hNC, hNF, hPRg, hCapRg, hm, hRC, hQ0⟩
  dsimp only at hQ0; have hQ : QcHoldQ _ := ⟨hQ0⟩; clear hQ0
  have h0N : (0 : BitVec 64).toNat = 0 := rfl; have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have h2N : (2 : BitVec 64).toNat = 2 := rfl; have h4096N : (4096 : BitVec 64).toNat = 4096 := rfl
  have h8192N : (8192 : BitVec 64).toNat = 8192 := rfl
  have h16384N : (16384 : BitVec 64).toNat = 16384 := rfl
  have hCellsRo := qcsgCellRoArrayAt_frame (P := QcsgFacePatchArrayAt pPtr patches ⋆
    QcsgOutFaceSlots dstPtr cap ⋆ QcsgFaceOutBufAt outPtr dstPtr cap initCnt initDrop)
    (fperm% hm) hRC
  have fail6e : QcHoldQ (¬ QcsgFacePatchesInputOk cells patches nSBv.toNat → Q (6#64, ()) m) :=
    ⟨fun hN => qcsg_fail6_cap_post (fun h => hN h.1) (fun h => hN h.1) hQ⟩
  unfold Func.wp brep_qcsg_extract_bool_faces_body
  sym =>
    fsteps_nogrp
    · ftactic => exact fail6e.val (fun h => by have := h.1; omega)
    · ftactic => exact fail6e.val (fun h => by have := h.2.1; unfold qcsgMaxCells at this; omega)
    · ftactic =>
      have h0 : patches.length = 0 := by have := congrArg BitVec.toNat hc; omega
      exact fail6e.val (fun h => by have := h.2.2.1; omega)
    · ftactic =>
      exact fail6e.val (fun h => by have := h.2.2.2.1; unfold qcsgMaxFaces at this; omega)
    · ftactic => exact fail6e.val (fun h => by have := h.2.2.2.2.1; omega)
    · ftactic =>
      exact fail6e.val (fun h => by have := h.2.2.2.2.2.1; unfold qcsgMaxSurfs at this; omega)
    ftactic =>
      rename_i _ _ hFne0 _ _
      have hC2 : 2 ≤ cells.length := by omega
      have hCMax : cells.length ≤ qcsgMaxCells := by unfold qcsgMaxCells; omega
      have hF1 : 1 ≤ patches.length := Classical.byContradiction fun h =>
        hFne0 (BitVec.eq_of_toNat_eq (by rw [hNF, h0N]; omega))
      have hFMax : patches.length ≤ qcsgMaxFaces := by unfold qcsgMaxFaces; omega
      have hS2 : 2 ≤ nSBv.toNat := by omega
      have hSMax : nSBv.toNat ≤ qcsgMaxSurfs := by unfold qcsgMaxSurfs; omega
      floop_inv (inv := fun (c, ()) ml => ml = m ∧ c.toNat ≤ cells.length ∧
          ∀ k (hk : k < cells.length), k < c.toNat → (cells[k]'hk).kept ≤ 1)
        (μ := fun (c, ()) => cells.length - c.toNat)
      · fjump; exact ⟨rfl, by omega, fun _ _ hk => by omega⟩
      · rename_i ih1 hcLe hKPrev
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hcLt : c.toNat < cells.length := by omega
            have hCl := qcsgCellRoArrayAt_at_bv hCellsRo c hcLt
            have hKL := hCl.2.2.2.1; have lK := hCl.2.2.2.2.2.2.2.2.2.2.2.1
            sym =>
             ql lK
             fsteps_nogrp
             · ftactic =>
              exact fail6e.val (fun h => by
               have h1 := Nat.mod_eq_of_lt hKL
               have := h.2.2.2.2.2.2.1 c.toNat hcLt; omega)
             · ftactic =>
              have hc1 := bv64_add1_toNat_qc (x := c) (by omega)
              change cells.length - (c + (1 : BitVec 64)).toNat < cells.length - c.toNat
              omega
             · ftactic =>
              have hc1 := bv64_add1_toNat_qc (x := c) (by omega)
              refine ⟨rfl, by omega, fun k hk hkl => ?_⟩
              by_cases hke : k = c.toNat
              · subst hke; have h1 := Nat.mod_eq_of_lt hKL; omega
              · exact hKPrev k hk (by omega)
          · ftactic =>
            have hKeptAll : ∀ k (hk : k < cells.length), (cells[k]'hk).kept ≤ 1 := fun k hk =>
             hKPrev k hk (by omega)
            floop_inv (inv := fun (need, f, ()) ml => ml = m ∧ f.toNat ≤ patches.length ∧
              need.toNat = (qcsgExtractOutFaces cells (patches.take f.toNat)).length ∧
              need.toNat ≤ f.toNat ∧
              ∀ k (hk : k < patches.length), k < f.toNat →
               QcsgFacePatchInputEntryOk cells.length nSBv.toNat k (patches[k]'hk))
             (μ := fun (_, f, ()) => patches.length - f.toNat)
            · fjump; exact ⟨rfl, by omega, rfl, by omega, fun _ _ hk => by omega⟩
            · rename_i ih2 hfLe hNeedEq hNeedLe hPPrev
              sym =>
               fsteps_nogrp
               · ftactic =>
                have hfLt : f.toNat < patches.length := by omega
                have hmS := hm; rw [qcsgFacePatchArrayAt_eq_gen, qcsg_genArrAt_split hfLt] at hmS
                simp only [show (64#64 : BitVec 64).toNat = 64 from rfl] at hmS
                have hRo := qcsgFacePatchAt_to_ro (R := QcsgGenArrAt QcsgFacePatchAt 64#64 pPtr
                 (patches.take f.toNat) ⋆
                 QcsgGenArrAt QcsgFacePatchAt 64#64 (pPtr + BitVec.ofNat 64 (64 * (f.toNat + 1)))
                  (patches.drop (f.toNat + 1)) ⋆
                 QcsgOutFaceSlots dstPtr cap ⋆
                 QcsgFaceOutBufAt outPtr dstPtr cap initCnt initDrop ⋆ R) (fperm% hmS)
                rw [← bv64_mul64_qc] at hRo
                rcases hRo with ⟨hIdL, hSidL, hCpL, hCnL, hShL, hUvL, _, _,
                 l0, l1, l2, l3, l4, l5, _, _⟩
                let pf := patches[f.toNat]'hfLt
                sym =>
                 ql l0; ql l1; ql l2; ql l3; ql l4; ql l5
                 fsteps_nogrp
                 · ftactic =>
                  exact fail6e.val (fun h => hc <| by
                   rw [(h.2.2.2.2.2.2.2 f.toNat hfLt).1]; exact qcsg_bv64_ofNat_toNat_eq_w f)
                 · ftactic =>
                  exact fail6e.val (fun h => by
                   have h1 := Nat.mod_eq_of_lt hSidL
                   have := (h.2.2.2.2.2.2.2 f.toNat hfLt).2.1; omega)
                 · ftactic =>
                  exact fail6e.val (fun h => by
                   have h1 := Nat.mod_eq_of_lt hCpL
                   have := (h.2.2.2.2.2.2.2 f.toNat hfLt).2.2.1; omega)
                 · ftactic =>
                  exact fail6e.val (fun h => by
                   have h1 := Nat.mod_eq_of_lt hCnL
                   have := (h.2.2.2.2.2.2.2 f.toNat hfLt).2.2.2.1; omega)
                 · ftactic =>
                  exact fail6e.val (fun h =>
                   (h.2.2.2.2.2.2.2 f.toNat hfLt).2.2.2.2.1 <|
                    (bv64_ofNat_eq_iff_qc hCpL hCnL).mp hc)
                 · ftactic =>
                  exact fail6e.val (fun h => by
                   have h1 := Nat.mod_eq_of_lt hShL
                   have := (h.2.2.2.2.2.2.2 f.toNat hfLt).2.2.2.2.2.1; omega)
                 · ftactic =>
                  exact fail6e.val (fun h =>
                   (h.2.2.2.2.2.2.2 f.toNat hfLt).2.2.2.2.2.2 <|
                    (bv64_ofNat_eq_iff_qc hUvL (b := 0) (by decide)).mp hc)
                 ftactic =>
                  have hUvNz := hc; rename_i hIdB hSidB hCpB hCnB hNeB hShB
                  have hCpLt : pf.cellPos < cells.length := by
                   have := Nat.mod_eq_of_lt hCpL; dsimp only [pf]; omega
                  have hCnLt : pf.cellNeg < cells.length := by
                   have := Nat.mod_eq_of_lt hCnL; dsimp only [pf]; omega
                  have hEntry : QcsgFacePatchInputEntryOk cells.length nSBv.toNat f.toNat pf :=
                   ⟨(bv64_ofNat_eq_iff_qc hIdL f.isLt).mp (by rwa [qcsg_bv64_ofNat_toNat_eq_w]),
                    by have := Nat.mod_eq_of_lt hSidL; dsimp only [pf]; omega,
                    hCpLt, hCnLt, fun he => hNeB (congrArg _ he),
                    by have := Nat.mod_eq_of_lt hShL; dsimp only [pf]; omega,
                    fun h0 => hUvNz ((bv64_ofNat_eq_iff_qc hUvL (b := 0) (by decide)).mpr h0)⟩
                  have hClp := qcsgCellRoArrayAt_ofNat_bv hCellsRo hCpL hCpLt
                  have hCln := qcsgCellRoArrayAt_ofNat_bv hCellsRo hCnL hCnLt
                  have hKpLt := hClp.2.2.2.1; have hKnLt := hCln.2.2.2.1
                  have lKp := hClp.2.2.2.2.2.2.2.2.2.2.2.1
                  have lKn := hCln.2.2.2.2.2.2.2.2.2.2.2.1
                  have hKpEq := qcsg_cellKept_getElem hCpLt
                  have hKnEq := qcsg_cellKept_getElem hCnLt
                  let Pnd : Tup Val [i64] → Mem 64 → Prop := fun (nV, ()) m2 =>
                   m = m2 ∧ nV.toNat = (qcsgExtractOutFaces cells
                    (patches.take (f.toNat + 1))).length ∧ nV.toNat ≤ f.toNat + 1
                  apply wp_join_group (ts := [i64]) (P := Pnd)
                  · rintro _Jn ⟨nV, ⟨⟩⟩ m2 ⟨rfl, hNE, hNL⟩
                    sym =>
                     fsteps_nogrp
                     · ftactic =>
                      have hf1 := bv64_add1_toNat_qc (x := f) (by omega)
                      change patches.length - (f + (1 : BitVec 64)).toNat <
                       patches.length - f.toNat; omega
                     · ftactic =>
                      have hf1 := bv64_add1_toNat_qc (x := f) (by omega)
                      refine ⟨rfl, by omega, by rwa [hf1], by omega, fun k hk hkl => ?_⟩
                      by_cases hke : k = f.toNat
                      · subst hke; exact hEntry
                      · exact hPPrev k hk (by omega)
                  · intro _Jn _hJn
                    sym =>
                     ql lKp; ql lKn
                     fsteps_nogrp
                     · ftactic =>
                      have hne : qcsgCellKept cells pf.cellPos ≠
                       qcsgCellKept cells pf.cellNeg := fun he => hc <| by
                       rw [hKpEq, hKnEq] at he; exact congrArg _ he
                      have hN1 := bv64_add1_toNat_qc (x := need) (by omega)
                      refine ⟨rfl, ?_, by omega⟩
                      rw [hN1, hNeedEq, List.take_succ_eq_append_getElem hfLt]
                      unfold qcsgExtractOutFaces
                      rw [qcsgExtractOutFacesAux_append, List.length_append]
                      dsimp only [pf] at hne; simp [qcsgExtractOutFacesAux, hne]
                     · ftactic =>
                      have heq : qcsgCellKept cells pf.cellPos = qcsgCellKept cells pf.cellNeg := by
                       rw [hKpEq, hKnEq]
                       exact (bv64_ofNat_eq_iff_qc hKpLt hKnLt).mp hc
                      refine ⟨rfl, ?_, by omega⟩
                      rw [hNeedEq, List.take_succ_eq_append_getElem hfLt]
                      unfold qcsgExtractOutFaces
                      rw [qcsgExtractOutFacesAux_append, List.length_append]
                      dsimp only [pf] at heq; simp [qcsgExtractOutFacesAux, heq]
               · ftactic =>
                have hInOk : QcsgFacePatchesInputOk cells patches nSBv.toNat :=
                 ⟨hC2, hCMax, hF1, hFMax, hS2, hSMax, hKeptAll, fun k hk => hPPrev k hk (by omega)⟩
                have hfEq : f.toNat = patches.length := by omega
                rw [hfEq, List.take_length] at hNeedEq
                obtain ⟨hCap64, lDst, lCap⟩ := qcsgFaceOutBufAt_loads (fperm% hm)
                sym =>
                 ql lCap
                 fsteps_nogrp
                 · ftactic =>
                  have hGt : cap < (qcsgExtractOutFaces cells patches).length := by
                   have h1 := bv64_ofNat_toNat_qc hCap64; omega
                  exact qcsg_fail5_cap_post (fun h => by omega) ⟨hInOk, hGt⟩ hQ
                 ftactic =>
                  have hLeCap : (qcsgExtractOutFaces cells patches).length ≤ cap := by
                   have h1 := bv64_ofNat_toNat_qc hCap64; omega
                  sym =>
                   ql lDst
                   fsteps_nogrp; ftactic =>
                    floop_inv (inv := fun (f, w, drop, ()) ml => f.toNat ≤ patches.length ∧
                      let outPref := qcsgExtractOutFaces cells (patches.take f.toNat)
                      w.toNat = outPref.length ∧ outPref.length ≤ cap ∧
                      drop.toNat = qcsgDroppedWallsCount cells (patches.take f.toNat) ∧
                      drop.toNat ≤ f.toNat ∧
                      (QcsgFacePatchArrayAt pPtr
                       ((patches.take f.toNat).map (qcsgUpdateFacePatch cells) ++
                        patches.drop f.toNat) ⋆
                       QcsgOutFaceArrayAt dstPtr outPref ⋆
                       QcsgOutFaceSlots (dstPtr + BitVec.ofNat 64 (64 * outPref.length))
                        (cap - outPref.length) ⋆
                       QcsgFaceOutBufAt outPtr dstPtr cap initCnt initDrop ⋆ R) ml)
                     (μ := fun (f, _, _, ()) => patches.length - f.toNat)
                    · fjump
                      refine ⟨by omega, rfl, by simp [qcsgExtractOutFaces,
                       qcsgExtractOutFacesAux], rfl, by omega, ?_⟩
                      simp only [h0N, List.take_zero, List.map_nil, List.drop_zero,
                       List.nil_append, qcsgExtractOutFaces, qcsgExtractOutFacesAux,
                       List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero,
                       QcsgOutFaceArrayAt]
                      exact fperm% hm
                    · rename_i ml ih3 hfLe3 hwEq hOutLe hDrEq hDrLe hmL
                      sym =>
                       fsteps_nogrp
                       · ftactic =>
                        have hfLt : f.toNat < patches.length := by omega
                        let outPref := qcsgExtractOutFaces cells (patches.take f.toNat)
                        have hPrefL : ((patches.take f.toNat).map
                         (qcsgUpdateFacePatch cells)).length = f.toNat := by
                         simp; omega
                        have hDropEq : patches.drop f.toNat =
                         (patches[f.toNat]'hfLt) :: patches.drop (f.toNat + 1) :=
                         List.drop_eq_getElem_cons hfLt
                        have hCRoL := qcsgCellRoArrayAt_frame (P := QcsgFacePatchArrayAt pPtr
                          ((patches.take f.toNat).map (qcsgUpdateFacePatch cells) ++
                           patches.drop f.toNat) ⋆
                          QcsgOutFaceArrayAt dstPtr outPref ⋆
                          QcsgOutFaceSlots (dstPtr + BitVec.ofNat 64
                           (64 * outPref.length)) (cap - outPref.length) ⋆
                          QcsgFaceOutBufAt outPtr dstPtr cap initCnt initDrop)
                         (fperm% hmL) hRC
                        rw [qcsgFacePatchArrayAt_eq_gen, hDropEq, qcsg_genArrAt_append,
                         hPrefL, QcsgGenArrAt] at hmL
                        simp only [show (64#64 : BitVec 64).toNat = 64 from rfl] at hmL
                        have hPRo := qcsgFacePatchAt_to_ro
                         (R := QcsgGenArrAt QcsgFacePatchAt 64#64 pPtr
                          ((patches.take f.toNat).map (qcsgUpdateFacePatch cells)) ⋆
                          QcsgGenArrAt QcsgFacePatchAt 64#64
                           (pPtr + BitVec.ofNat 64 (64 * f.toNat) + 64#64)
                           (patches.drop (f.toNat + 1)) ⋆
                          QcsgOutFaceArrayAt dstPtr outPref ⋆
                          QcsgOutFaceSlots (dstPtr + BitVec.ofNat 64
                           (64 * outPref.length)) (cap - outPref.length) ⋆
                          QcsgFaceOutBufAt outPtr dstPtr cap initCnt initDrop ⋆ R)
                         (fperm% hmL)
                        rw [← bv64_mul64_qc] at hPRo
                        rcases hPRo with ⟨_, hSidL, hCpL, hCnL, hShL, hUvL, _, _,
                         _, l1, l2, l3, l4, l5, _, _⟩
                        let pf := patches[f.toNat]'hfLt
                        have hPF := hInOk.2.2.2.2.2.2.2 f.toNat hfLt
                        have hCpLt := hPF.2.2.1; have hCnLt := hPF.2.2.2.1
                        have hClp := qcsgCellRoArrayAt_ofNat_bv hCRoL hCpL hCpLt
                        have hCln := qcsgCellRoArrayAt_ofNat_bv hCRoL hCnL hCnLt
                        have hKpLt := hClp.2.2.2.1; have hKnLt := hCln.2.2.2.1
                        have lKp := hClp.2.2.2.2.2.2.2.2.2.2.2.1
                        have lKn := hCln.2.2.2.2.2.2.2.2.2.2.2.1
                        have hKpEq := qcsg_cellKept_getElem hCpLt
                        have hKnEq := qcsg_cellKept_getElem hCnLt
                        have hOutStep := qcsg_extract_take_le (n := f.toNat + 1) hLeCap
                        let Pstep : Tup Val [i64, i64] → Mem 64 → Prop := fun (wN, dN, ()) m2 =>
                         let oN := qcsgExtractOutFaces cells (patches.take (f.toNat + 1))
                         wN.toNat = oN.length ∧ oN.length ≤ cap ∧
                         dN.toNat = qcsgDroppedWallsCount cells (patches.take (f.toNat + 1)) ∧
                         dN.toNat ≤ f.toNat + 1 ∧
                         (QcsgFacePatchArrayAt pPtr ((patches.take (f.toNat + 1)).map
                           (qcsgUpdateFacePatch cells) ++
                           patches.drop (f.toNat + 1)) ⋆
                          QcsgOutFaceArrayAt dstPtr oN ⋆
                          QcsgOutFaceSlots (dstPtr + BitVec.ofNat 64
                           (64 * oN.length)) (cap - oN.length) ⋆
                          QcsgFaceOutBufAt outPtr dstPtr cap initCnt initDrop ⋆ R) m2
                        sym =>
                         ql l2; ql l3; ql lKp; ql lKn
                         fsteps_nogrp; ftactic =>
                          apply wp_join_group (ts := [i64, i64]) (P := Pstep)
                          · rintro _Js ⟨wN, dN, ⟨⟩⟩ m2 ⟨hwN, hoN, hdN, hdNL, hm2⟩
                            sym =>
                             fsteps_nogrp
                             · ftactic =>
                              have hf1 := bv64_add1_toNat_qc (x := f) (by omega)
                              change patches.length - (f + (1 : BitVec 64)).toNat <
                               patches.length - f.toNat; omega
                             · ftactic =>
                              have hf1 := bv64_add1_toNat_qc (x := f) (by omega)
                              rw [← hf1] at hwN hoN hdN hdNL hm2
                              exact ⟨by omega, hwN, hoN, hdN, hdNL, hm2⟩
                          · intro _Js _hJs; sym =>
                            fsteps_nogrp
                            · ftactic =>
                             have heq : qcsgCellKept cells pf.cellPos =
                              qcsgCellKept cells pf.cellNeg := by
                              rw [hKpEq, hKnEq]
                              exact (bv64_ofNat_eq_iff_qc hKpLt hKnLt).mp hc
                             obtain ⟨ok6, ok7, hmU⟩ := qcsgFacePatchAt_store_bnd
                              (ob := 0) (ori := 0) (by decide) qc_i64_zero (fperm% hmL)
                             rw [← bv64_mul64_qc] at ok6 ok7
                             obtain ⟨hOutEq, hRe⟩ := qcsg_extract_skip_mem hfLt hPrefL heq hmU
                             sym =>
                              qs ok6; qs ok7
                              fsteps
                              · ftactic =>
                               have h1 : qcsgCellKept cells pf.cellPos = 1 := by
                                rw [hKpEq]; exact (bv64_ofNat_eq_iff_qc
                                 hKpLt (b := 1) (by decide)).mp hc
                               have hd1 := bv64_add1_toNat_qc (x := drop) (by omega)
                               refine ⟨by rw [hOutEq]; exact hwEq, hOutStep, ?_, by omega, hRe⟩
                               rw [hd1, hDrEq, List.take_succ_eq_append_getElem hfLt,
                                qcsgDroppedWallsCount_append]
                               dsimp only [pf] at h1 heq
                               simp only [qcsgDroppedWallsCount, h1, ← heq,
                                and_self, ↓reduceIte, Nat.add_zero]
                              · ftactic =>
                               have hn1 : qcsgCellKept cells pf.cellPos ≠ 1 :=
                                fun h => hc <| by rw [hKpEq] at h; rw [h]; rfl
                               refine ⟨by rw [hOutEq]; exact hwEq, hOutStep, ?_, by omega, hRe⟩
                               rw [hDrEq, List.take_succ_eq_append_getElem hfLt,
                                qcsgDroppedWallsCount_append]
                               dsimp only [pf] at hn1
                               simp only [qcsgDroppedWallsCount, hn1,
                                false_and, ↓reduceIte, Nat.add_zero]
                            · ftactic =>
                             have hneB := hc
                             have hne : qcsgCellKept cells pf.cellPos ≠
                              qcsgCellKept cells pf.cellNeg := fun he =>
                              hneB <| by rw [hKpEq, hKnEq] at he; exact congrArg _ he
                             obtain ⟨rem, hRemEq⟩ := qcsg_extract_rem_succ hfLt hne hOutStep
                             have hAddrF : pPtr + f * (64 : BitVec 64) =
                              pPtr + BitVec.ofNat 64 (64 * f.toNat) := bv64_mul64_qc pPtr f
                             have hAddrW : dstPtr + w * (64 : BitVec 64) =
                              dstPtr + BitVec.ofNat 64 (64 * outPref.length) := by
                              rw [← hwEq]; exact bv64_mul64_qc dstPtr w
                             have hwOf0 : BitVec.ofNat 64 outPref.length = w := by
                              rw [← hwEq]; exact qcsg_bv64_ofNat_toNat_eq_w w
                             have hfOf0 := qcsg_bv64_ofNat_toNat_eq_w f
                             sym =>
                              fstep; fsteps_nogrp
                              · ftactic =>
                               have hkn1 : qcsgCellKept cells pf.cellNeg = 1 := by
                                rw [hKnEq]; exact (bv64_ofNat_eq_iff_qc
                                 hKnLt (b := 1) (by decide)).mp hc
                               obtain ⟨ok6, ok7, hmU'⟩ := qcsg_extract_emit_prep 1 hfLt
                                (by omega) hRemEq hAddrF hAddrW hmL
                               let of : QcsgOutFaceModel :=
                                ⟨outPref.length, f.toNat, pf.surfId, pf.origShell,
                                 pf.cellNeg, pf.cellPos, 1, pf.uvLoopId⟩
                               obtain ⟨s0, s1, l1', s2, l4', s3, s4, s5, s6, l5', s7, hmO⟩ :=
                                qcsgOutFaceSlot_store_with_patch of
                                 (by dsimp only [of]; rw [← hwEq]; exact w.isLt) f.isLt
                                 hSidL hShL hCnL hCpL (qcsg_qc_i64_sm (by dsimp only [of]; omega)
                                  (by dsimp only [of]; omega)) hUvL hmU'
                               sym =>
                                qs ok6; qs ok7; qse hwOf0.symm s0; qse hfOf0.symm s1; ql l1'; qs s2
                                ql l4'; qs s3; qs s4; qs s5; qs s6; ql l5'; qs s7
                                fsteps_nogrp; ftactic =>
                                 have hOutEq : qcsgExtractOutFaces cells
                                  (patches.take (f.toNat + 1)) = outPref ++ [of] := by
                                  rw [List.take_succ_eq_append_getElem hfLt]
                                  unfold outPref qcsgExtractOutFaces
                                  rw [qcsgExtractOutFacesAux_append]
                                  dsimp only [pf] at hne hkn1
                                  have hkpNe : qcsgCellKept cells
                                   (patches[f.toNat]'hfLt).cellPos ≠ 1 := by omega
                                  simp only [qcsgExtractOutFacesAux, hkn1, hkpNe, ↓reduceIte, of,
                                   hPF.1, Nat.zero_add]; rfl
                                 have hUpd : qcsgUpdateFacePatch cells pf =
                                  { pf with onBoundary := 1, outOrient := 1 } := by
                                  unfold qcsgUpdateFacePatch
                                  simp only [hne, ↓reduceIte]; simp only [hkn1, ↓reduceIte]
                                 have hw1 := bv64_add1_toNat_qc (x := w) (by omega)
                                 exact ⟨by rw [hOutEq, List.length_append, List.length_cons,
                                   List.length_nil, hw1, hwEq], hOutStep,
                                  qcsg_extract_emit_drop hfLt hne hDrEq, by omega,
                                  qcsg_extract_emit_mem hfLt hPrefL hOutEq hUpd
                                   (by dsimp only [outPref] at *; omega) hAddrF hAddrW hmO⟩
                              · ftactic =>
                               have hkn0 : qcsgCellKept cells pf.cellNeg ≠ 1 := fun h => hc <| by
                                rw [hKnEq] at h; rw [h]; rfl
                               obtain ⟨ok6, ok7, hmU'⟩ := qcsg_extract_emit_prep (-1) hfLt
                                (by omega) hRemEq hAddrF hAddrW hmL
                               let of : QcsgOutFaceModel :=
                                ⟨outPref.length, f.toNat, pf.surfId, pf.origShell,
                                 pf.cellPos, pf.cellNeg, -1, pf.uvLoopId⟩
                               obtain ⟨s0, s1, l1', s2, l4', s3, s4, s5, s6, l5', s7, hmO⟩ :=
                                qcsgOutFaceSlot_store_with_patch of
                                 (by dsimp only [of]; rw [← hwEq]; exact w.isLt) f.isLt
                                 hSidL hShL hCpL hCnL (qcsg_qc_i64_sm (by dsimp only [of]; omega)
                                  (by dsimp only [of]; omega)) hUvL hmU'
                               sym =>
                                qs ok6; qs ok7; qse hwOf0.symm s0; qse hfOf0.symm s1; ql l1'; qs s2
                                ql l4'; qs s3; qs s4; qs s5; qs s6; ql l5'; qs s7
                                fsteps_nogrp; ftactic =>
                                 have hOutEq : qcsgExtractOutFaces cells
                                  (patches.take (f.toNat + 1)) = outPref ++ [of] := by
                                  rw [List.take_succ_eq_append_getElem hfLt]
                                  unfold outPref qcsgExtractOutFaces
                                  rw [qcsgExtractOutFacesAux_append]
                                  dsimp only [pf] at hne hkn0
                                  simp only [qcsgExtractOutFacesAux, hne, hkn0, ↓reduceIte, of,
                                   hPF.1, Nat.zero_add]; rfl
                                 have hUpd : qcsgUpdateFacePatch cells pf =
                                  { pf with onBoundary := 1, outOrient := -1 } := by
                                  unfold qcsgUpdateFacePatch
                                  simp only [hne, ↓reduceIte]; simp only [hkn0, ↓reduceIte]
                                 have hw1 := bv64_add1_toNat_qc (x := w) (by omega)
                                 exact ⟨by rw [hOutEq, List.length_append, List.length_cons,
                                   List.length_nil, hw1, hwEq], hOutStep,
                                  qcsg_extract_emit_drop hfLt hne hDrEq, by omega,
                                  qcsg_extract_emit_mem hfLt hPrefL hOutEq hUpd
                                   (by dsimp only [outPref] at *; omega) hAddrF hAddrW hmO⟩
                       · ftactic =>
                        have hfEq3 : f.toNat = patches.length := by omega
                        rw [hfEq3, List.take_length] at hwEq hDrEq hmL
                        rw [List.drop_eq_nil_of_le (Nat.le_refl patches.length),
                         List.append_nil] at hmL
                        obtain ⟨okC, okD, hmFin⟩ := qcsgFaceOutBufAt_store
                         (cnt' := (qcsgExtractOutFaces cells patches).length)
                         (drop' := qcsgDroppedWallsCount cells patches)
                         (by omega) (by omega) (fperm% hmL)
                        have hwB : w = BitVec.ofNat 64
                         (qcsgExtractOutFaces cells patches).length := by
                         rw [← hwEq]; exact (qcsg_bv64_ofNat_toNat_eq_w w).symm
                        have hdB : drop = BitVec.ofNat 64
                         (qcsgDroppedWallsCount cells patches) := by
                         rw [← hDrEq]; exact (qcsg_bv64_ofNat_toNat_eq_w drop).symm
                        sym =>
                         qse hwB okC; qse hdB okD
                         fsteps_nogrp; ftactic =>
                          exact hQ.val 1#64 _ (Or.inl rfl) ⟨fun _ => ⟨hInOk, hLeCap⟩, fun _ => rfl⟩
                           ⟨fun h => absurd h (by decide), fun ⟨_, hgt⟩ => by omega⟩
                           (fun _ => fperm% hmFin) (fun h => absurd h (by decide))

#assert_std3 brep_qcsg_extract_bool_faces_wp


#assert_std3 qcsgSectorJetCmp_cases_w
#assert_std3 qcsgTwinBufAt_loads
#assert_std3 qcsgTwinBufAt_store

end LeanQbe.T.Examples.BRep.Proofs
