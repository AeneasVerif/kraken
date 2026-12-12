/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntArithProofs
public import LeanQbe.T.Examples.GrindCheckers.CommRing.RpnEvalStepKit
public import LeanQbe.T.Examples.GrindCheckers.CommRing.MonProofs
public import LeanQbe.T.Examples.GrindCheckers.CommRing.PolyLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `GrindCheckers.CommRing.IntCombineProofs`: Profile B Copy / Scan / Combine WP Proofs

Proves (`<= std3`, `0` sorry):
* Targeted workspace splitters for Profile B polynomial operations.
* `crp_int_copy_terms_wp`, `crp_int_scan_group_wp`, `crp_int_combine_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC

/-! ## 1. Targeted Workspace Splitters & Algebraic Helpers -/

public theorem zsmul_add_distrib {α : Type} [CommRing α] (a b : Int) (x : α) :
    (a + b) • x = a • x + b • x := by
  rw [Ring.zsmul_eq_intCast_mul, Ring.zsmul_eq_intCast_mul, Ring.zsmul_eq_intCast_mul,
    Ring.intCast_add, Semiring.right_distrib]

public theorem zsmul_neg_eq {α : Type} [CommRing α] (a : Int) (x : α) :
    (-a) • x = -(a • x) := by
  rw [Ring.zsmul_eq_intCast_mul, Ring.zsmul_eq_intCast_mul, Ring.intCast_neg, Ring.neg_mul]

public theorem zsmul_zero_eq {α : Type} [CommRing α] (x : α) : (0 : Int) • x = 0 := by
  rw [Ring.zsmul_eq_intCast_mul, Ring.intCast_zero, Semiring.zero_mul]

private theorem ic_sep_scan {A B C D P1 E P2 : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ P1 ⋆ E ⋆ P2) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ (P1 ⋆ P2)) m :=
  sep_cast h (by ac_rfl)

private theorem ic_sep_scan_inv {A B C D P1 E P2 : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ (P1 ⋆ P2)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ P1 ⋆ E ⋆ P2) m :=
  sep_cast h (by ac_rfl)

private theorem ic_sep_sort {A B C M G H P2 : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ M ⋆ G ⋆ H ⋆ P2) m) : (B ⋆ C ⋆ G ⋆ H ⋆ (A ⋆ M ⋆ P2)) m :=
  sep_cast h (by ac_rfl)

private theorem ic_sep_sort_inv {A B C M G H P2 : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ C ⋆ G ⋆ H ⋆ (A ⋆ M ⋆ P2)) m) : (A ⋆ B ⋆ C ⋆ M ⋆ G ⋆ H ⋆ P2) m :=
  sep_cast h (by ac_rfl)

private theorem ic_sep_hdr_tmp {A P1 E F P2 : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ P1 ⋆ E ⋆ F ⋆ P2) m) : (A ⋆ E ⋆ F ⋆ (P1 ⋆ P2)) m :=
  sep_cast h (by ac_rfl)

private theorem ic_sep_hdr_tmp_inv {A P1 E F P2 : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ E ⋆ F ⋆ (P1 ⋆ P2)) m) : (A ⋆ P1 ⋆ E ⋆ F ⋆ P2) m :=
  sep_cast h (by ac_rfl)

private theorem ic_sep_copy {P1 C D E F P2 : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ C ⋆ D ⋆ E ⋆ F ⋆ P2) m) : (C ⋆ D ⋆ E ⋆ F ⋆ (P1 ⋆ P2)) m :=
  sep_cast h (by ac_rfl)

private theorem ic_sep_copy_inv {P1 C D E F P2 : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ D ⋆ E ⋆ F ⋆ (P1 ⋆ P2)) m) : (P1 ⋆ C ⋆ D ⋆ E ⋆ F ⋆ P2) m :=
  sep_cast h (by ac_rfl)

private theorem ic_sep_tmc {P1 C D P2 : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ C ⋆ D ⋆ P2) m) : (C ⋆ D ⋆ (P1 ⋆ P2)) m :=
  sep_cast h (by ac_rfl)

private theorem ic_sep_tmc_inv {P1 C D P2 : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ D ⋆ (P1 ⋆ P2)) m) : (P1 ⋆ C ⋆ D ⋆ P2) m :=
  sep_cast h (by ac_rfl)

private theorem ic_sep_cmp {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (B ⋆ (A ⋆ C ⋆ D ⋆ E ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem ic_sep_combine_split {B C1 C2 G H R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (C1 ⋆ C2) ⋆ G ⋆ H ⋆ R) m) : (B ⋆ C2 ⋆ G ⋆ H ⋆ (C1 ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem ic_sep_combine_unsplit {B C1 C2 G H R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (C2 ⋆ (G ⋆ (H ⋆ (C1 ⋆ R))))) m) : (B ⋆ (C1 ⋆ C2) ⋆ G ⋆ H ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem ic_sep_emit_ht {A E F R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (E ⋆ (F ⋆ R))) m) : (A ⋆ E ⋆ F ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem ic_sep_copy_ret {C D E F R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (D ⋆ (E ⋆ (F ⋆ R)))) m) : (C ⋆ D ⋆ E ⋆ F ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem intWorkMem_split_scan {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m) :
    hdr.length = 2048 ∧ pool.length = 3 * unit.toNat ∧ tmon.length = unit.toNat ∧
    tcoef.length = unit.toNat ∧ ix.length = unit.toNat ∧ bnPool.length = 4 * unit.toNat ∧
    64 ≤ unit.toNat ∧ 2048 + 16 * unit.toNat < 2 ^ 58 ∧
    ∃ Rrest : Mem 64 → Prop,
      (array64 work hdr ⋆ array64 (intPtrPool work) pool ⋆
       array64 (intPtrTmon work unit) tmon ⋆ array64 (intPtrTcoef work unit) tcoef ⋆
       array64 (intPtrIx work unit) ix ⋆ Rrest) m ∧
      ∀ hdr' m', hdr'.length = 2048 →
        (array64 work hdr' ⋆ array64 (intPtrPool work) pool ⋆
         array64 (intPtrTmon work unit) tmon ⋆ array64 (intPtrTcoef work unit) tcoef ⋆
         array64 (intPtrIx work unit) ix ⋆ Rrest) m' →
        (IntWorkMem work unit.toNat hdr' pool tmon tcoef tmpMon tmpCoef ix ix2
          bnPool bnA bnB bnOut ⋆ R) m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hsep⟩ :=
    intWorkMem_to_sep hm
  let tmpP : Mem 64 → Prop :=
    array64 (intPtrTmpMon work unit) tmpMon ⋆ array64 (intPtrTmpCoef work unit) tmpCoef
  let endP : Mem 64 → Prop :=
    array64 (intPtrIx2 work unit) ix2 ⋆ array64 (intPtrBnPool work unit) bnPool ⋆
    array64 (intPtrBnA work unit) bnA ⋆ array64 (intPtrBnB work unit) bnB ⋆
    array64 (intPtrBnOut work unit) bnOut ⋆ R
  let Rrest : Mem 64 → Prop := tmpP ⋆ endP
  have h0 : (array64 work hdr ⋆ array64 (intPtrPool work) pool ⋆
      array64 (intPtrTmon work unit) tmon ⋆ array64 (intPtrTcoef work unit) tcoef ⋆
      array64 (intPtrIx work unit) ix ⋆ Rrest) m := by
    have ha : (array64 work hdr ⋆ array64 (intPtrPool work) pool ⋆
        array64 (intPtrTmon work unit) tmon ⋆ array64 (intPtrTcoef work unit) tcoef ⋆
        tmpP ⋆ array64 (intPtrIx work unit) ix ⋆ endP) m := by
      simp only [tmpP, endP, sep_assoc] at hsep ⊢; exact hsep
    dsimp only [Rrest]; exact ic_sep_scan ha
  refine ⟨h1, h2, h3, h4, h7, h9, h13, h14, Rrest, h0, fun hdr' m' hh' hm' => ?_⟩
  have ha' : (array64 work hdr' ⋆ array64 (intPtrPool work) pool ⋆
      array64 (intPtrTmon work unit) tmon ⋆ array64 (intPtrTcoef work unit) tcoef ⋆
      tmpP ⋆ array64 (intPtrIx work unit) ix ⋆ endP) m' := by
    dsimp only [Rrest] at hm'; exact ic_sep_scan_inv hm'
  refine intWorkMem_of_sep hh' h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ?_
  simp only [tmpP, endP, sep_assoc] at ha' ⊢; exact ha'

private theorem intWorkMem_split_sort {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m) :
    pool.length = 3 * unit.toNat ∧ tmon.length = unit.toNat ∧
    ix.length = unit.toNat ∧ ix2.length = unit.toNat ∧
    64 ≤ unit.toNat ∧ 2048 + 16 * unit.toNat < 2 ^ 58 ∧
    ∃ Rrest : Mem 64 → Prop,
      (array64 (intPtrPool work) pool ⋆ array64 (intPtrTmon work unit) tmon ⋆
       array64 (intPtrIx work unit) ix ⋆ array64 (intPtrIx2 work unit) ix2 ⋆ Rrest) m ∧
      ∀ ix' ix2' m', ix'.length = unit.toNat → ix2'.length = unit.toNat →
        (array64 (intPtrPool work) pool ⋆ array64 (intPtrTmon work unit) tmon ⋆
         array64 (intPtrIx work unit) ix' ⋆ array64 (intPtrIx2 work unit) ix2' ⋆ Rrest) m' →
        (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix' ix2'
          bnPool bnA bnB bnOut ⋆ R) m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hsep⟩ :=
    intWorkMem_to_sep hm
  let midP : Mem 64 → Prop :=
    array64 (intPtrTcoef work unit) tcoef ⋆ array64 (intPtrTmpMon work unit) tmpMon ⋆
    array64 (intPtrTmpCoef work unit) tmpCoef
  let endP : Mem 64 → Prop :=
    array64 (intPtrBnPool work unit) bnPool ⋆ array64 (intPtrBnA work unit) bnA ⋆
    array64 (intPtrBnB work unit) bnB ⋆ array64 (intPtrBnOut work unit) bnOut ⋆ R
  let Rrest : Mem 64 → Prop := array64 work hdr ⋆ midP ⋆ endP
  have h0 : (array64 (intPtrPool work) pool ⋆ array64 (intPtrTmon work unit) tmon ⋆
      array64 (intPtrIx work unit) ix ⋆ array64 (intPtrIx2 work unit) ix2 ⋆ Rrest) m := by
    have ha : (array64 work hdr ⋆ array64 (intPtrPool work) pool ⋆
        array64 (intPtrTmon work unit) tmon ⋆ midP ⋆
        array64 (intPtrIx work unit) ix ⋆ array64 (intPtrIx2 work unit) ix2 ⋆ endP) m := by
      simp only [midP, endP, sep_assoc] at hsep ⊢; exact hsep
    dsimp only [Rrest]; exact ic_sep_sort ha
  refine ⟨h2, h3, h7, h8, h13, h14, Rrest, h0, fun ix' ix2' m' hi' hi2' hm' => ?_⟩
  have ha' : (array64 work hdr ⋆ array64 (intPtrPool work) pool ⋆
      array64 (intPtrTmon work unit) tmon ⋆ midP ⋆
      array64 (intPtrIx work unit) ix' ⋆ array64 (intPtrIx2 work unit) ix2' ⋆ endP) m' := by
    dsimp only [Rrest] at hm'; exact ic_sep_sort_inv hm'
  refine intWorkMem_of_sep h1 h2 h3 h4 h5 h6 hi' hi2' h9 h10 h11 h12 h13 h14 ?_
  simp only [midP, endP, sep_assoc] at ha' ⊢; exact ha'

private theorem intWorkMem_split_hdr_tmp {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m) :
    hdr.length = 2048 ∧ tmpMon.length = unit.toNat ∧ tmpCoef.length = unit.toNat ∧
    64 ≤ unit.toNat ∧ 2048 + 16 * unit.toNat < 2 ^ 58 ∧
    ∃ Rrest : Mem 64 → Prop,
      (array64 work hdr ⋆ array64 (intPtrTmpMon work unit) tmpMon ⋆
       array64 (intPtrTmpCoef work unit) tmpCoef ⋆ Rrest) m ∧
      ∀ tmpMon' tmpCoef' m', tmpMon'.length = unit.toNat → tmpCoef'.length = unit.toNat →
        (array64 work hdr ⋆ array64 (intPtrTmpMon work unit) tmpMon' ⋆
         array64 (intPtrTmpCoef work unit) tmpCoef' ⋆ Rrest) m' →
        (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon' tmpCoef' ix ix2
          bnPool bnA bnB bnOut ⋆ R) m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hsep⟩ :=
    intWorkMem_to_sep hm
  let preP : Mem 64 → Prop :=
    array64 (intPtrPool work) pool ⋆ array64 (intPtrTmon work unit) tmon ⋆
    array64 (intPtrTcoef work unit) tcoef
  let endP : Mem 64 → Prop :=
    array64 (intPtrIx work unit) ix ⋆ array64 (intPtrIx2 work unit) ix2 ⋆
    array64 (intPtrBnPool work unit) bnPool ⋆ array64 (intPtrBnA work unit) bnA ⋆
    array64 (intPtrBnB work unit) bnB ⋆ array64 (intPtrBnOut work unit) bnOut ⋆ R
  let Rrest : Mem 64 → Prop := preP ⋆ endP
  have h0 : (array64 work hdr ⋆ array64 (intPtrTmpMon work unit) tmpMon ⋆
      array64 (intPtrTmpCoef work unit) tmpCoef ⋆ Rrest) m := by
    have ha : (array64 work hdr ⋆ preP ⋆ array64 (intPtrTmpMon work unit) tmpMon ⋆
        array64 (intPtrTmpCoef work unit) tmpCoef ⋆ endP) m := by
      simp only [preP, endP, sep_assoc] at hsep ⊢; exact hsep
    dsimp only [Rrest]; exact ic_sep_hdr_tmp ha
  refine ⟨h1, h5, h6, h13, h14, Rrest, h0, fun tmm' tmc' m' hm' hc' hsep' => ?_⟩
  have ha' : (array64 work hdr ⋆ preP ⋆ array64 (intPtrTmpMon work unit) tmm' ⋆
      array64 (intPtrTmpCoef work unit) tmc' ⋆ endP) m' := by
    dsimp only [Rrest] at hsep'; exact ic_sep_hdr_tmp_inv hsep'
  refine intWorkMem_of_sep h1 h2 h3 h4 hm' hc' h7 h8 h9 h10 h11 h12 h13 h14 ?_
  simp only [preP, endP, sep_assoc] at ha' ⊢; exact ha'

private theorem intWorkMem_split_copy {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m) :
    tmon.length = unit.toNat ∧ tcoef.length = unit.toNat ∧
    tmpMon.length = unit.toNat ∧ tmpCoef.length = unit.toNat ∧
    64 ≤ unit.toNat ∧ 2048 + 16 * unit.toNat < 2 ^ 58 ∧
    ∃ Rrest : Mem 64 → Prop,
      (array64 (intPtrTmon work unit) tmon ⋆ array64 (intPtrTcoef work unit) tcoef ⋆
       array64 (intPtrTmpMon work unit) tmpMon ⋆ array64 (intPtrTmpCoef work unit) tmpCoef ⋆
       Rrest) m ∧
      ∀ tmon' tcoef' m', tmon'.length = unit.toNat → tcoef'.length = unit.toNat →
        (array64 (intPtrTmon work unit) tmon' ⋆ array64 (intPtrTcoef work unit) tcoef' ⋆
         array64 (intPtrTmpMon work unit) tmpMon ⋆ array64 (intPtrTmpCoef work unit) tmpCoef ⋆
         Rrest) m' →
        (IntWorkMem work unit.toNat hdr pool tmon' tcoef' tmpMon tmpCoef ix ix2
          bnPool bnA bnB bnOut ⋆ R) m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hsep⟩ :=
    intWorkMem_to_sep hm
  let preP : Mem 64 → Prop := array64 work hdr ⋆ array64 (intPtrPool work) pool
  let endP : Mem 64 → Prop :=
    array64 (intPtrIx work unit) ix ⋆ array64 (intPtrIx2 work unit) ix2 ⋆
    array64 (intPtrBnPool work unit) bnPool ⋆ array64 (intPtrBnA work unit) bnA ⋆
    array64 (intPtrBnB work unit) bnB ⋆ array64 (intPtrBnOut work unit) bnOut ⋆ R
  let Rrest : Mem 64 → Prop := preP ⋆ endP
  have h0 : (array64 (intPtrTmon work unit) tmon ⋆ array64 (intPtrTcoef work unit) tcoef ⋆
      array64 (intPtrTmpMon work unit) tmpMon ⋆ array64 (intPtrTmpCoef work unit) tmpCoef ⋆
      Rrest) m := by
    have ha : (preP ⋆ array64 (intPtrTmon work unit) tmon ⋆ array64 (intPtrTcoef work unit) tcoef ⋆
        array64 (intPtrTmpMon work unit) tmpMon ⋆ array64 (intPtrTmpCoef work unit) tmpCoef ⋆
        endP) m := by
      simp only [preP, endP, sep_assoc] at hsep ⊢; exact hsep
    dsimp only [Rrest]; exact ic_sep_copy ha
  refine ⟨h3, h4, h5, h6, h13, h14, Rrest, h0, fun tm' tc' m' htm' htc' hsep' => ?_⟩
  have ha' : (preP ⋆ array64 (intPtrTmon work unit) tm' ⋆ array64 (intPtrTcoef work unit) tc' ⋆
      array64 (intPtrTmpMon work unit) tmpMon ⋆ array64 (intPtrTmpCoef work unit) tmpCoef ⋆
      endP) m' := by
    dsimp only [Rrest] at hsep'; exact ic_sep_copy_inv hsep'
  refine intWorkMem_of_sep h1 h2 htm' htc' h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ?_
  simp only [preP, endP, sep_assoc] at ha' ⊢; exact ha'

public theorem intWorkMem_split_tmc {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m) :
    tmon.length = unit.toNat ∧ tcoef.length = unit.toNat ∧
    64 ≤ unit.toNat ∧ 2048 + 16 * unit.toNat < 2 ^ 58 ∧
    ∃ Rrest : Mem 64 → Prop,
      (array64 (intPtrTmon work unit) tmon ⋆ array64 (intPtrTcoef work unit) tcoef ⋆ Rrest) m ∧
      ∀ tmon' tcoef' m', tmon'.length = unit.toNat → tcoef'.length = unit.toNat →
        (array64 (intPtrTmon work unit) tmon' ⋆ array64 (intPtrTcoef work unit) tcoef' ⋆ Rrest) m' →
        (IntWorkMem work unit.toNat hdr pool tmon' tcoef' tmpMon tmpCoef ix ix2
          bnPool bnA bnB bnOut ⋆ R) m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hsep⟩ :=
    intWorkMem_to_sep hm
  let preP : Mem 64 → Prop := array64 work hdr ⋆ array64 (intPtrPool work) pool
  let endP : Mem 64 → Prop :=
    array64 (intPtrTmpMon work unit) tmpMon ⋆ array64 (intPtrTmpCoef work unit) tmpCoef ⋆
    array64 (intPtrIx work unit) ix ⋆ array64 (intPtrIx2 work unit) ix2 ⋆
    array64 (intPtrBnPool work unit) bnPool ⋆ array64 (intPtrBnA work unit) bnA ⋆
    array64 (intPtrBnB work unit) bnB ⋆ array64 (intPtrBnOut work unit) bnOut ⋆ R
  let Rrest : Mem 64 → Prop := preP ⋆ endP
  have h0 : (array64 (intPtrTmon work unit) tmon ⋆ array64 (intPtrTcoef work unit) tcoef ⋆
      Rrest) m := by
    have ha : (preP ⋆ array64 (intPtrTmon work unit) tmon ⋆
        array64 (intPtrTcoef work unit) tcoef ⋆ endP) m := by
      simp only [preP, endP, sep_assoc] at hsep ⊢; exact hsep
    dsimp only [Rrest]; exact ic_sep_tmc ha
  refine ⟨h3, h4, h13, h14, Rrest, h0, fun tm' tc' m' htm' htc' hsep' => ?_⟩
  have ha' : (preP ⋆ array64 (intPtrTmon work unit) tm' ⋆
      array64 (intPtrTcoef work unit) tc' ⋆ endP) m' := by
    dsimp only [Rrest] at hsep'; exact ic_sep_tmc_inv hsep'
  refine intWorkMem_of_sep h1 h2 htm' htc' h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ?_
  simp only [preP, endP, sep_assoc] at ha' ⊢; exact ha'

public theorem intPtrPool_eq_c0 (work : BitVec 64) :
    intPtrPool work = work + 16384#64 := rfl

public theorem intPtrTmon_eq_c0 (work unit : BitVec 64) :
    intPtrTmon work unit = work + 16384#64 + 3#64 * unit * 8#64 := rfl

public theorem intPtrTcoef_eq_c0 (work unit : BitVec 64) :
    intPtrTcoef work unit = work + 16384#64 + 3#64 * unit * 8#64 + unit * 8#64 := rfl

public theorem intPtrTmpMon_eq_c0 (work unit : BitVec 64) :
    intPtrTmpMon work unit =
      work + 16384#64 + 3#64 * unit * 8#64 + unit * 8#64 + unit * 8#64 := rfl

public theorem intPtrTmpCoef_eq_c0 (work unit : BitVec 64) :
    intPtrTmpCoef work unit =
      work + 16384#64 + 3#64 * unit * 8#64 + unit * 8#64 + unit * 8#64 + unit * 8#64 := rfl

public theorem intPtrIx_eq_c0_scan (work unit : BitVec 64) :
    intPtrIx work unit =
      work + 16384#64 + 3#64 * unit * 8#64 + unit * 8#64 + 3#64 * unit * 8#64 :=
  (intPtrIx_from_tcoef work unit).symm

/-! ## 2. `crp_int_copy_terms_wp`, `crp_int_scan_group_wp`, `crp_int_combine_wp` -/

/-- `crp_int_copy_terms` satisfies `intCopyTermsSpec` (identical C0 body to
    `crp_bv64_copy_terms`). -/
public theorem crp_int_copy_terms_wp (Γ : Env) :
    ∀ xs m Q X, intCopyTermsSpec xs m Q X → Func.wp Γ crp_int_copy_terms_body xs m Q X :=
  crp_bv64_copy_terms_wp Γ

private theorem int_scan_grp_prefix {pool bnPool bnPool' tmon tcoef ixs : List (BitVec 64)}
    {mtop btop btop' base n j : Nat}
    (hbPref : bnPool'.take btop = bnPool.take btop) (hbLe : btop ≤ btop')
        (hbLen : btop' ≤ bnPool'.length)
    (hn : n ≤ ixs.length)
    (hixBnd : ∀ u < n, (ixs.getD u 0#64).toNat < n)
    (hv : ∀ u < n, MonValid pool mtop (tmon.getD (base + u) 0#64).toNat ∧
      CoefValid bnPool btop (tcoef.getD (base + u) 0#64))
    (hmLen : mtop ≤ pool.length) :
    ∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool bnPool' (gatherTerms tmon tcoef base ((ixs.take n).drop j)) =
        polyDenB ctx pool bnPool (gatherTerms tmon tcoef base ((ixs.take n).drop j)) := by
  intro α _ ctx
  have htv : TermsValidB pool mtop bnPool btop (gatherTerms tmon tcoef base
      ((ixs.take n).drop j)) := by
    intro t ht
    unfold gatherTerms at ht
    rw [List.mem_map] at ht
    rcases ht with ⟨idx, hidx, rfl⟩
    have hmemT : idx ∈ ixs.take n := List.mem_of_mem_drop hidx
    rw [List.mem_iff_getElem] at hmemT
    rcases hmemT with ⟨u, hu, rfl⟩
    have huN : u < n := by simp [List.length_take] at hu; omega
    simp only [List.getElem_take]
    rw [bv64_getElem_getD0 ixs (by omega) rfl]
    exact hv (ixs.getD u 0#64).toNat (hixBnd u huN)
  exact (polyDenB_prefix ctx rfl (Nat.le_refl mtop) hmLen hbPref hbLe hbLen htv).2

/-- `crp_int_scan_group` satisfies `intScanGroupSpec`. -/
public theorem crp_int_scan_group_wp (Γ : Env)
    (hCmp : Γ.Has "crp_mon_cmp" monCmpSpec)
    (hIntAdd : Γ.Has "crp_int_add" intAddSpec) :
    ∀ xs m Q X, intScanGroupSpec xs m Q X → Func.wp Γ crp_int_scan_group_body xs m Q X := by
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), (base : BitVec 64), (n : BitVec 64),
      (i : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨hdr0, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool0, bnA0, bnB0, bnOut0, mtop, R,
      hm, hmtop, hbtop1, hbtopLe, hbn, hilt, hixBnd, hvAll, hQ⟩
  obtain ⟨hh0L, hpL, htmL, htcL, hixL, hbp0L, hu64, hu58, Rrest, hsep0, hre0⟩ :=
    intWorkMem_split_scan hm
  have hidx0Lt : (ix[i.toNat]'(by omega)).toNat < n.toNat := by
    rw [bv64_getElem_getD0 ix (by omega) rfl]; exact hixBnd i.toNat hilt
  let idx0 := ix[i.toNat]'(by omega)
  have hidx0' : idx0.toNat < n.toNat := hidx0Lt
  let m0 := tmon[base.toNat + idx0.toNat]'(by omega)
  let sum0 := tcoef[base.toNat + idx0.toNat]'(by omega)
  have hm0Eq : m0 = tmon.getD (base.toNat + idx0.toNat) 0#64 :=
    bv64_getElem_getD0 tmon (by omega) rfl
  have hsum0Eq : sum0 = tcoef.getD (base.toNat + idx0.toNat) 0#64 :=
    bv64_getElem_getD0 tcoef (by omega) rfl
  have hm0V : MonValid pool mtop m0.toNat := by rw [hm0Eq]; exact (hvAll idx0.toNat hidx0Lt).1
  have hsum0V : CoefValid bnPool0 (hdr0.getD 7 0#64).toNat sum0 := by
    rw [hsum0Eq]; exact (hvAll idx0.toNat hidx0Lt).2
  have hLoopInit : ∀ {α : Type} [CommRing α] (ctx : Context α),
      coefVal bnPool0 sum0 • monWordsDen ctx (monSlice pool m0.toNat) +
        polyDenB ctx pool bnPool0 (gatherTerms tmon tcoef base.toNat ((ix.take n.toNat).drop
            (i.toNat + 1))) =
      polyDenB ctx pool bnPool0 (gatherTerms tmon tcoef base.toNat
          ((ix.take n.toNat).drop i.toNat)) := by
    intro α _ ctx
    rw [gatherTerms_drop_cons tmon tcoef ix base.toNat n.toNat i.toNat hilt (by omega)]
    simp only [polyDenB, hm0Eq, hsum0Eq, idx0]
  clear hm
  rw [intPtrPool_eq_c0, intPtrTmon_eq_c0, intPtrTcoef_eq_c0, intPtrIx_eq_c0_scan] at hsep0
  unfold Func.wp crp_int_scan_group_body; dsimp only
  sym =>
    fsteps_nogrp
    tactic =>
      rw [← intPtrIx_eq_c0_scan, ← intPtrTcoef_eq_c0, ← intPtrTmon_eq_c0,
        ← intPtrPool_eq_c0] at hsep0
      have hwm0 := hre0 hdr0 mem hh0L hsep0
      clear hsep0
      refine wp_join_group (ts := [i64, i64])
        (fun (sum, j, ()) mJ =>
          ∃ (hdrJ bnPoolJ bnAJ bnBJ bnOutJ : List (BitVec 64)),
            (IntWorkMem work unit.toNat hdrJ pool tmon tcoef tmpMon tmpCoef ix ix2
              bnPoolJ bnAJ bnBJ bnOutJ ⋆ R) mJ ∧
            (∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 → u ≠ 15 →
              hdrJ.getD u 0#64 = hdr0.getD u 0#64) ∧
            (hdr0.getD 7 0#64).toNat ≤ (hdrJ.getD 7 0#64).toNat ∧
            (hdrJ.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
            bnPoolJ.take (hdr0.getD 7 0#64).toNat = bnPool0.take (hdr0.getD 7 0#64).toNat ∧
            i.toNat < j.toNat ∧ j.toNat ≤ n.toNat ∧
            CoefValid bnPoolJ (hdrJ.getD 7 0#64).toNat sum ∧
            (∀ {α : Type} [CommRing α] (ctx : Context α),
              coefVal bnPoolJ sum • monWordsDen ctx (monSlice pool m0.toNat) +
                polyDenB ctx pool bnPoolJ
                  (gatherTerms tmon tcoef base.toNat ((ix.take n.toNat).drop j.toNat)) =
              polyDenB ctx pool bnPool0
                (gatherTerms tmon tcoef base.toNat ((ix.take n.toNat).drop i.toNat))))
        ?_ ?_
      · -- After loop exit: store `work[14] = m0`, `work[15] = sum`, return `j`
        intro _ ⟨(sum : BitVec 64), (j : BitVec 64), ⟨⟩⟩ mJ ⟨hdrJ, bnPoolJ, bnAJ, bnBJ, bnOutJ,
          hwmJ, hhdrOth, hb1, hb2, hbPref, hij, hjn, hsumV, hdenJ⟩
        obtain ⟨hhJL, _, _, _, _, _, _, Rj, hsepJ, hreJ⟩ := intWorkMem_split_hdr hwmJ
        clear hwmJ
        sym =>
          fsteps
          tactic =>
            rename_i _ hdr1 hhdr1 _ _ m2 hdr2 hhdr2 _ hm2
            have hh2L : hdr2.length = 2048 := by rw [hhdr2, hhdr1]; simp [hhJL]
            have hwm2 := hreJ hdr2 m2 hh2L hm2
            have hh214 : hdr2.getD 14 0#64 = m0 := by
              rw [hhdr2, bv64_getD_set_ne _ _ _ _ (by omega), hhdr1,
                bv64_getD_set_self _ _ _ (by omega)]
            have hh215 : hdr2.getD 15 0#64 = sum := by
              rw [hhdr2, bv64_getD_set_self _ _ _ (by rw [hhdr1]; simp [hhJL])]
            have hh27 : hdr2.getD 7 0#64 = hdrJ.getD 7 0#64 := by
              rw [hhdr2, bv64_getD_set_ne _ _ _ _ (by omega), hhdr1,
                bv64_getD_set_ne _ _ _ _ (by omega)]
            refine hQ j hdr2 bnPoolJ bnAJ bnBJ bnOutJ m2 hwm2
              (fun u h7 h8 h9 h14 h15 => by
                rw [hhdr2, bv64_getD_set_ne _ _ _ _ (by omega), hhdr1,
                  bv64_getD_set_ne _ _ _ _ (by omega)]; exact hhdrOth u h7 h8 h9 h14 h15)
              (by rw [hh27]; exact hb1) (by rw [hh27]; exact hb2) hbPref
              fun _ => ⟨hij, hjn, by rw [hh214]; exact hm0V, by rw [hh27, hh215]; exact hsumV,
                fun ctx => by rw [hh214, hh215]; exact hdenJ ctx⟩
      · -- Loop invariant
        intro J hJ
        refine wp_loop_inv (ts := [i64, i64])
          (fun (sum, j, ()) ml =>
            ∃ (hdrL bnPoolL bnAL bnBL bnOutL : List (BitVec 64)),
              (IntWorkMem work unit.toNat hdrL pool tmon tcoef tmpMon tmpCoef ix ix2
                bnPoolL bnAL bnBL bnOutL ⋆ R) ml ∧
              (∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 → u ≠ 15 →
                hdrL.getD u 0#64 = hdr0.getD u 0#64) ∧
              (hdr0.getD 7 0#64).toNat ≤ (hdrL.getD 7 0#64).toNat ∧
              (hdrL.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
              bnPoolL.take (hdr0.getD 7 0#64).toNat = bnPool0.take (hdr0.getD 7 0#64).toNat ∧
              i.toNat < j.toNat ∧ j.toNat ≤ n.toNat ∧
              CoefValid bnPoolL (hdrL.getD 7 0#64).toNat sum ∧
              (∀ {α : Type} [CommRing α] (ctx : Context α),
                coefVal bnPoolL sum • monWordsDen ctx (monSlice pool m0.toNat) +
                  polyDenB ctx pool bnPoolL
                    (gatherTerms tmon tcoef base.toNat ((ix.take n.toNat).drop j.toNat)) =
                polyDenB ctx pool bnPool0
                  (gatherTerms tmon tcoef base.toNat ((ix.take n.toNat).drop i.toNat))))
          (fun (_, j, ()) _ => n.toNat - j.toNat)
          (fun _ _ => ?_) (fun _ ((sum : BitVec 64), (j : BitVec 64), ()) ml hinv ih => ?_)
        · sym =>
            fsteps
            tactic =>
              have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega)
              refine ⟨hdr0, bnPool0, bnA0, bnB0, bnOut0, hwm0, fun _ _ _ _ _ _ => rfl,
                Nat.le_refl _, hbtopLe, rfl, by rw [hi1]; omega, by rw [hi1]; omega,
                hsum0V, fun ctx => by rw [hi1]; exact hLoopInit ctx⟩
        · rcases hinv with ⟨hdrL, bnPoolL, bnAL, bnBL, bnOutL, hwmL, hhdrOth,
            hb1, hb2, hbPref, hij, hjn, hsumV, hdenL⟩
          obtain ⟨hhLL, _, _, _, _, hbpLL, _, _, Rl, hsepL, hreL⟩ := intWorkMem_split_scan hwmL
          clear hwmL
          rw [intPtrPool_eq_c0, intPtrTmon_eq_c0, intPtrTcoef_eq_c0, intPtrIx_eq_c0_scan] at hsepL
          sym =>
            fsteps_nogrp
            · -- `j < n`: load `idxj`, `mj`, compare `crp_mon_cmp(pool, mj, m0)`
              ftactic =>
                have hjlt : j.toNat < n.toNat := hc
                have hidxjLt : (ix[j.toNat]'(by omega)).toNat < n.toNat := by
                  rw [bv64_getElem_getD0 ix (by omega) rfl]; exact hixBnd j.toNat hjlt
                let idxj := ix[j.toNat]'(by omega)
                have hidxj' : idxj.toNat < n.toNat := hidxjLt
                let mj := tmon[base.toNat + idxj.toNat]'(by omega)
                have hmjEq : mj = tmon.getD (base.toNat + idxj.toNat) 0#64 :=
                  bv64_getElem_getD0 tmon (by omega) rfl
                have hmjV : MonValid pool mtop mj.toNat := by
                  rw [hmjEq]; exact (hvAll idxj.toNat hidxjLt).1
              fsteps_nogrp
              ftactic =>
                have hcmpM : (array64 (work + 16384#64) pool ⋆
                    (array64 work hdrL ⋆
                      array64 (work + 16384#64 + 3#64 * unit * 8#64) tmon ⋆
                      array64 (work + 16384#64 + 3#64 * unit * 8#64 + unit * 8#64) tcoef ⋆
                      array64 (work + 16384#64 + 3#64 * unit * 8#64 + unit * 8#64 +
                        3#64 * unit * 8#64) ix ⋆ Rl)) ml := ic_sep_cmp hsepL
              fcall hCmp using hcmpM
              rename_i cmp hcmpRes
              fsteps
              · -- `cmp != 0`: break to join `J`
                tactic =>
                  rw [← intPtrIx_eq_c0_scan, ← intPtrTcoef_eq_c0, ← intPtrTmon_eq_c0,
                    ← intPtrPool_eq_c0] at hsepL
                  exact ⟨hdrL, bnPoolL, bnAL, bnBL, bnOutL, hreL hdrL ml hhLL hsepL,
                    hhdrOth, hb1, hb2, hbPref, hij, hjn, hsumV, hdenL⟩
              · -- `cmp == 0`: `monSlice pool mj = monSlice pool m0`, call `crp_int_add`
                ftactic =>
                  have hsliceEq : monSlice pool mj.toNat = monSlice pool m0.toNat :=
                    hcmpRes hc
                  have hcjEq : tcoef[base.toNat + idxj.toNat]'(by omega) =
                      tcoef.getD (base.toNat + idxj.toNat) 0#64 :=
                    bv64_getElem_getD0 tcoef (by omega) rfl
                  have hcjV : CoefValid bnPoolL (hdrL.getD 7 0#64).toNat
                      (tcoef[base.toNat + idxj.toNat]'(by omega)) := by
                    rw [hcjEq]
                    exact (coefValid_prefix hbPref hb1 (by omega) (hvAll idxj.toNat hidxjLt).2).1
                  clear hcmpM
                fsteps_nogrp
                ftactic =>
                  rw [← intPtrIx_eq_c0_scan, ← intPtrTcoef_eq_c0, ← intPtrTmon_eq_c0,
                    ← intPtrPool_eq_c0] at hsepL
                  have hwmAdd := hreL hdrL ml hhLL hsepL
                  clear hsepL
                fcall hIntAdd using hwmAdd
                rename_i sum' hdr1 bnPool1 bnA1 bnB1 bnOut1 m1 hhdr1Oth hb1_1 hb1_2 hb1Pref haddP
                fsteps
                · -- OOM (`sum' == 0`): return 0
                  tactic =>
                    have htake0 := take_prefix_trans hb1 hbPref hb1Pref
                    exact hQ 0#64 hdr1 bnPool1 bnA1 bnB1 bnOut1 m1 hm
                      (fun u h7 h8 h9 h14 h15 => (hhdr1Oth u h7 h8 h9 h14 h15).trans
                        (hhdrOth u h7 h8 h9 h14 h15))
                      (Nat.le_trans hb1 hb1_1) hb1_2 htake0 (fun h => absurd rfl h)
                · -- Success (`sum' ≠ 0`): advance `j + 1`
                  tactic => exact bv64_dec_measure hjlt
                · tactic =>
                    obtain ⟨hsum'V, hsum'Val⟩ := haddP hc
                    have hj1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega)
                    have htake0 := take_prefix_trans hb1 hbPref hb1Pref
                    refine ⟨hdr1, bnPool1, bnA1, bnB1, bnOut1, hm,
                      fun u h7 h8 h9 h14 h15 => (hhdr1Oth u h7 h8 h9 h14 h15).trans
                        (hhdrOth u h7 h8 h9 h14 h15),
                      Nat.le_trans hb1 hb1_1, hb1_2, htake0, by rw [hj1]; omega, by rw [hj1]; omega,
                      hsum'V, fun ctx => ?_⟩
                    have hprev := hdenL ctx
                    rw [gatherTerms_drop_cons tmon tcoef ix base.toNat n.toNat j.toNat hjlt
                      (by omega)] at hprev
                    simp only [polyDenB] at hprev
                    have hmjGet : tmon.getD (base.toNat + (ix[j.toNat]'(by omega)).toNat) 0#64 =
                        mj := hmjEq.symm
                    have hcjGet : tcoef.getD (base.toNat + (ix[j.toNat]'(by omega)).toNat) 0#64 =
                        tcoef[base.toNat + idxj.toNat]'(by omega) := hcjEq.symm
                    rw [hmjGet, hcjGet, hsliceEq] at hprev
                    have htailEq : polyDenB ctx pool bnPool1
                        (gatherTerms tmon tcoef base.toNat ((ix.take n.toNat).drop (j.toNat + 1))) =
                        polyDenB ctx pool bnPoolL
                        (gatherTerms tmon tcoef base.toNat ((ix.take n.toNat).drop (j.toNat +
                            1))) := by
                      have hbp1L : bnPool1.length = 4 * unit.toNat :=
                        (intWorkMem_to_sep hm).2.2.2.2.2.2.2.2.1
                      have h1 := int_scan_grp_prefix (j := j.toNat + 1) htake0
                          (Nat.le_trans hb1 hb1_1)
                        (by omega) (by omega) hixBnd hvAll hmtop ctx
                      have h2 := int_scan_grp_prefix (j := j.toNat + 1) hbPref hb1
                        (by omega) (by omega) hixBnd hvAll hmtop ctx
                      exact h1.trans h2.symm
                    rw [hj1, hsum'Val, htailEq, zsmul_add_distrib, AddCommMonoid.add_assoc, hprev]
            · -- `j ≥ n`: exit loop to join `J`
              tactic =>
                rw [← intPtrIx_eq_c0_scan, ← intPtrTcoef_eq_c0, ← intPtrTmon_eq_c0,
                  ← intPtrPool_eq_c0] at hsepL
                exact ⟨hdrL, bnPoolL, bnAL, bnBL, bnOutL, hreL hdrL ml hhLL hsepL,
                  hhdrOth, hb1, hb2, hbPref, hij, hjn, hsumV, hdenL⟩

/-- `crp_int_combine` satisfies `intCombineSpec`. -/
public theorem crp_int_combine_wp (Γ : Env)
    (hSort : Γ.Has "crp_sort_ix" sortIxSpec)
    (hScan : Γ.Has "crp_int_scan_group" intScanGroupSpec)
    (hCopy : Γ.Has "crp_int_copy_terms" intCopyTermsSpec) :
    ∀ xs m Q X, intCombineSpec xs m Q X → Func.wp Γ crp_int_combine_body xs m Q X := by
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), (base : BitVec 64), (n : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨hdr0, pool, tmon, tcoef, tmpMon0, tmpCoef0, ix0, ix20, bnPool0, bnA0, bnB0, bnOut0,
      mtop, R, hm, hmtop, hbtop1, hbtopLe, hbn, hvAll, hQ⟩
  unfold Func.wp crp_int_combine_body; dsimp only
  sym =>
    fsteps_nogrp
    · -- `n == 0`: return `1` (`k = 0`)
      tactic =>
        have hn0 : n.toNat = 0 := by rw [hc]; rfl
        refine hQ 1#64 hdr0 tmon tcoef tmpMon0 tmpCoef0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0 mem hm
          (fun _ _ _ _ _ _ => rfl) (Nat.le_refl _) hbtopLe rfl rfl rfl fun _ =>
          ⟨by decide, by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega,
           fun j hj => by rw [show (1#64 : BitVec 64).toNat = 1 from rfl] at hj; omega,
           fun ctx => by rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hn0]⟩
    · -- `n != 0`: sort indices, scan groups, copy back
      ftactic =>
        obtain ⟨hpL, htmL, hix0L, hix20L, hu64, hu58, Rsort, hsepS, hreS⟩ :=
          intWorkMem_split_sort hm
        have hspT := array64_split (intPtrTmon work unit) tmon base.toNat (by omega) (by omega)
        have hptrT : intPtrTmon work unit + base * 8#64 =
            intPtrTmon work unit + BitVec.ofNat 64 (8 * base.toNat) :=
          (bv64_ptr_add_mul8 _ base).symm
        have hsortM : (array64 (intPtrPool work) pool ⋆
            array64 (intPtrTmon work unit + base * 8#64) (tmon.drop base.toNat) ⋆
            array64 (intPtrIx work unit) ix0 ⋆ array64 (intPtrIx2 work unit) ix20 ⋆
            (array64 (intPtrTmon work unit) (tmon.take base.toNat) ⋆ Rsort)) mem := by
          rw [hptrT]; rw [hspT] at hsepS; exact ic_sep_combine_split hsepS
        have hmSort : ∀ j < n.toNat, MonValid pool mtop ((tmon.drop base.toNat).getD j
            0#64).toNat := by
          intro j hj
          have hg : (tmon.drop base.toNat).getD j 0#64 = tmon.getD (base.toNat + j) 0#64 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simp [htmL]; omega),
              List.getElem?_eq_getElem (by omega), Option.getD_some, Option.getD_some,
              List.getElem_drop]
          rw [hg]; exact (hvAll j hj).1
        clear hm hsepS
      fcall hSort using hsortM
      rename_i ixS ix2S mS hixSL hix2SL hperm
      ftactic =>
        have hwmS : (IntWorkMem work unit.toNat hdr0 pool tmon tcoef tmpMon0 tmpCoef0 ixS ix2S
            bnPool0 bnA0 bnB0 bnOut0 ⋆ R) mS := by
          refine hreS ixS ix2S mS (by omega) (by omega) ?_
          rw [hspT]; rw [hptrT] at hm; exact ic_sep_combine_unsplit hm
        have hixBnd : ∀ u < n.toNat, (ixS.getD u 0#64).toNat < n.toNat :=
          perm_range_getD_lt (by omega) (by omega) hperm
        have htcL : tcoef.length = unit.toNat := (intWorkMem_to_sep hwmS).2.2.2.1
        have hgatherInit : ∀ {α : Type} [CommRing α] (ctx : Context α),
            polyDenB ctx pool bnPool0 (gatherTerms tmon tcoef base.toNat (ixS.take n.toNat)) =
              polyDenB ctx pool bnPool0 (polySlice tmon tcoef base.toNat n.toNat) := by
          intro α _ ctx
          have hp := gatherTerms_perm tmon tcoef base.toNat hperm
          rw [polyDenB_perm ctx pool bnPool0 hp, gatherTerms_range tmon tcoef base.toNat n.toNat
            (by omega) (by omega) (by omega)]
        clear hm hsortM
      tactic =>
        refine wp_loop_inv (ts := [i64, i64])
          (fun (k, i, ()) ml =>
            ∃ (hdrL tmpML tmpCL bnPoolL bnAL bnBL bnOutL : List (BitVec 64)),
              (IntWorkMem work unit.toNat hdrL pool tmon tcoef tmpML tmpCL ixS ix2S
                bnPoolL bnAL bnBL bnOutL ⋆ R) ml ∧
              (∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 → u ≠ 15 →
                hdrL.getD u 0#64 = hdr0.getD u 0#64) ∧
              (hdr0.getD 7 0#64).toNat ≤ (hdrL.getD 7 0#64).toNat ∧
              (hdrL.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
              bnPoolL.take (hdr0.getD 7 0#64).toNat = bnPool0.take (hdr0.getD 7 0#64).toNat ∧
              k.toNat ≤ i.toNat ∧ i.toNat ≤ n.toNat ∧
              (∀ u < k.toNat, MonValid pool mtop (tmpML.getD u 0#64).toNat ∧
                CoefValid bnPoolL (hdrL.getD 7 0#64).toNat (tmpCL.getD u 0#64)) ∧
              (∀ {α : Type} [CommRing α] (ctx : Context α),
                polyDenB ctx pool bnPoolL (polySlice tmpML tmpCL 0 k.toNat) +
                  polyDenB ctx pool bnPoolL
                    (gatherTerms tmon tcoef base.toNat ((ixS.take n.toNat).drop i.toNat)) =
                polyDenB ctx pool bnPool0 (polySlice tmon tcoef base.toNat n.toNat)))
          (fun (_, i, ()) _ => n.toNat - i.toNat)
          (fun _ _ => ?_) (fun _ ((k : BitVec 64), (i : BitVec 64), ()) ml hinv ih => ?_)
        · sym =>
            fsteps
            tactic =>
              refine ⟨hdr0, tmpMon0, tmpCoef0, bnPool0, bnA0, bnB0, bnOut0, hwmS,
                fun _ _ _ _ _ _ => rfl, Nat.le_refl _, hbtopLe, rfl, Nat.le_refl _, Nat.zero_le _,
                fun u hu => by rw [show (0 : BitVec 64).toNat = 0 from rfl] at hu; omega,
                fun ctx => ?_⟩
              simp only [show (0 : BitVec 64).toNat = 0 from rfl, polySlice_zero, polyDenB,
                List.drop_zero, AddCommMonoid.zero_add]
              exact hgatherInit ctx
        · rcases hinv with ⟨hdrL, tmpML, tmpCL, bnPoolL, bnAL, bnBL, bnOutL, hwmL, hhdrOth,
            hb1, hb2, hbPref, hki, hin, htmpV, hdenL⟩
          sym =>
            fsteps_nogrp
            · -- `i < n`: call `crp_int_scan_group`
              ftactic =>
                have hilt : i.toNat < n.toNat := hc
                have hvL : ∀ u < n.toNat, MonValid pool mtop (tmon.getD (base.toNat +
                    u) 0#64).toNat ∧
                    CoefValid bnPoolL (hdrL.getD 7 0#64).toNat (tcoef.getD (base.toNat + u) 0#64) :=
                  fun u hu => ⟨(hvAll u hu).1,
                    (coefValid_prefix hbPref hb1 (by
                        have :=
                        (intWorkMem_to_sep hwmL).2.2.2.2.2.2.2.2.1; omega)
                      (hvAll u hu).2).1⟩
              fcall hScan using hwmL
              rename_i j hdr1 bnPool1 bnA1 bnB1 bnOut1 m1 hhdr1Oth hb1_1 hb1_2 hb1Pref hscanP
              fsteps
              · -- OOM (`j == 0`): return 0
                tactic =>
                  have htake0 := take_prefix_trans hb1 hbPref hb1Pref
                  exact hQ 0#64 hdr1 tmon tcoef tmpML tmpCL ixS ix2S bnPool1 bnA1 bnB1 bnOut1 m1 hm
                    (fun u h7 h8 h9 h14 h15 => (hhdr1Oth u h7 h8 h9 h14 h15).trans
                      (hhdrOth u h7 h8 h9 h14 h15))
                    (Nat.le_trans hb1 hb1_1) hb1_2 htake0 rfl rfl (fun h => absurd rfl h)
              · -- `j ≠ 0`: check `sum == 1` (zero) vs emit `(m0, sum)` to `tmp_mon[k], tmp_coef[k]`
                ftactic =>
                  obtain ⟨hij, hjn, hm0V, hsumV, hscanDen⟩ := hscanP hc
                  have htake0 := take_prefix_trans hb1 hbPref hb1Pref
                  have hbp1L : bnPool1.length = 4 * unit.toNat :=
                    (intWorkMem_to_sep hm).2.2.2.2.2.2.2.2.1
                  have htmpV1 : ∀ u < k.toNat, MonValid pool mtop (tmpML.getD u 0#64).toNat ∧
                      CoefValid bnPool1 (hdr1.getD 7 0#64).toNat (tmpCL.getD u 0#64) :=
                    fun u hu => ⟨(htmpV u hu).1,
                      (coefValid_prefix hb1Pref hb1_1 (by omega) (htmpV u hu).2).1⟩
                  have htmpDenEq : ∀ {α : Type} [CommRing α] (ctx : Context α),
                      polyDenB ctx pool bnPool1 (polySlice tmpML tmpCL 0 k.toNat) =
                        polyDenB ctx pool bnPoolL (polySlice tmpML tmpCL 0 k.toNat) := by
                    intro α _ ctx
                    have htv : TermsValidB pool mtop bnPoolL (hdrL.getD 7 0#64).toNat
                        (polySlice tmpML tmpCL 0 k.toNat) := by
                      intro t ht; rw [List.mem_iff_getElem] at ht
                      rcases ht with ⟨u, hu, rfl⟩
                      have htmpML : tmpML.length = unit.toNat := (intWorkMem_to_sep hm).2.2.2.2.1
                      have htmpCL : tmpCL.length = unit.toNat := (intWorkMem_to_sep hm).2.2.2.2.2.1
                      have hlen := polySlice_length tmpML tmpCL 0 k.toNat (by omega) (by omega)
                      rw [polySlice_getElem tmpML tmpCL 0 k.toNat u (by omega) (by omega)
                          (by omega),
                        bv64_getElem_getD0 tmpML (by omega) rfl,
                        bv64_getElem_getD0 tmpCL (by omega) rfl]
                      simpa only [Nat.zero_add] using htmpV u (by omega)
                    exact (polyDenB_prefix ctx rfl (Nat.le_refl mtop) hmtop hb1Pref hb1_1
                        (by omega) htv).2
                  obtain ⟨hh1L, htmpML, htmpCL, _, _, Rht, hsepHT, hreHT⟩ :=
                    intWorkMem_split_hdr_tmp hm
                  clear hm hwmL
                  rw [intPtrTmpMon_eq_c0, intPtrTmpCoef_eq_c0] at hsepHT
                fsteps
                · -- `sum == 1`: zero coefficient -> skip
                  tactic => omega
                · tactic =>
                    have hsum1 : hdr1.getD 15 0#64 = 1#64 := by
                      rw [← bv64_getElem_getD0 hdr1 (by omega : 15 < hdr1.length) rfl]; exact hc
                    rw [← intPtrTmpCoef_eq_c0, ← intPtrTmpMon_eq_c0] at hsepHT
                    refine ⟨hdr1, tmpML, tmpCL, bnPool1, bnA1, bnB1, bnOut1,
                      hreHT tmpML tmpCL m1 htmpML htmpCL hsepHT,
                      fun u h7 h8 h9 h14 h15 => (hhdr1Oth u h7 h8 h9 h14 h15).trans
                        (hhdrOth u h7 h8 h9 h14 h15),
                      Nat.le_trans hb1 hb1_1, hb1_2, htake0, by omega, hjn, htmpV1, fun ctx => ?_⟩
                    have hs := hscanDen ctx
                    rw [hsum1, coefVal_one, zsmul_zero_eq, AddCommMonoid.zero_add] at hs
                    rw [htmpDenEq ctx]; unfold gatherTerms; rw [hs]; exact hdenL ctx
                · -- `sum ≠ 1`: emit `(work[14], sum)` to `tmp_mon[k], tmp_coef[k]`
                  tactic => omega
                · tactic =>
                    rename_i _ m2 tmpM1 htmpM1 _ _ m3 tmpC1 htmpC1 _ hm3
                    have hk1 : (k + 1).toNat = k.toNat + 1 := bv64_add1_toNat k (by omega)
                    have h14Eq : hdr1[14]'(by omega) = hdr1.getD 14 0#64 :=
                      bv64_getElem_getD0 hdr1 (by omega) rfl
                    have h15Eq : hdr1[15]'(by omega) = hdr1.getD 15 0#64 :=
                      bv64_getElem_getD0 hdr1 (by omega) rfl
                    have htmpM1Eq : tmpM1 = tmpML.set k.toNat (hdr1.getD 14 0#64) := by
                      rw [htmpM1, h14Eq]
                    have htmpC1Eq : tmpC1 = tmpCL.set k.toNat (hdr1.getD 15 0#64) := by
                      rw [htmpC1, h15Eq]
                    rw [← intPtrTmpCoef_eq_c0, ← intPtrTmpMon_eq_c0] at hm3
                    have hwm3 := hreHT tmpM1 tmpC1 m3 (by rw [htmpM1Eq]; simp [htmpML])
                      (by rw [htmpC1Eq]; simp [htmpCL]) (ic_sep_emit_ht hm3)
                    refine ⟨hdr1, tmpM1, tmpC1, bnPool1, bnA1, bnB1, bnOut1, hwm3,
                      fun u h7 h8 h9 h14 h15 => (hhdr1Oth u h7 h8 h9 h14 h15).trans
                        (hhdrOth u h7 h8 h9 h14 h15),
                      Nat.le_trans hb1 hb1_1, hb1_2, htake0, by rw [hk1]; omega, hjn,
                      fun u hu => ?_, fun ctx => ?_⟩
                    · rw [hk1] at hu
                      by_cases huk : u = k.toNat
                      · subst huk
                        rw [htmpM1Eq, htmpC1Eq, bv64_getD_set_self _ _ _ (by omega),
                          bv64_getD_set_self _ _ _ (by omega)]
                        exact ⟨hm0V, hsumV⟩
                      · rw [htmpM1Eq, htmpC1Eq, bv64_getD_set_ne _ _ _ _ (by omega),
                          bv64_getD_set_ne _ _ _ _ (by omega)]
                        exact htmpV1 u (by omega)
                    · have hps : polySlice tmpM1 tmpC1 0 (k.toNat + 1) =
                          polySlice tmpML tmpCL 0 k.toNat ++
                            [(hdr1.getD 14 0#64, hdr1.getD 15 0#64)] := by
                        rw [htmpM1Eq, htmpC1Eq]
                        have hs := polySlice_succ (tmpML.set k.toNat (hdr1.getD 14 0#64))
                          (tmpCL.set k.toNat (hdr1.getD 15 0#64)) 0 k.toNat
                          (by rw [List.length_set, htmpML]; omega)
                          (by rw [List.length_set, htmpCL]; omega)
                        simp only [Nat.zero_add] at hs
                        rw [List.getElem_set_self (by rw [List.length_set, htmpML]; omega),
                          List.getElem_set_self (by rw [List.length_set, htmpCL]; omega)] at hs
                        rw [hs, polySlice_prefix (bv64_take_set_ge tmpML k.toNat k.toNat _
                            (Nat.le_refl _))
                          (bv64_take_set_ge tmpCL k.toNat k.toNat _ (Nat.le_refl _)) (by omega)
                          (by omega) (by rw [List.length_set, htmpML]; omega) (by omega)
                          (by rw [List.length_set, htmpCL]; omega)]
                      rw [hk1, hps, polyDenB_append, htmpDenEq ctx]
                      simp only [polyDenB, AddCommMonoid.add_zero]
                      rw [AddCommMonoid.add_assoc]; unfold gatherTerms
                      rw [hscanDen ctx]; exact hdenL ctx
            · -- `i ≥ n`: copy `k` terms back and return `k + 1`
              ftactic =>
                have hinEq : i.toNat = n.toNat := by omega
                obtain ⟨_, _, htmpML, htmpCL, _, _, Rcp, hsepCp, hreCp⟩ :=
                  intWorkMem_split_copy hwmL
                clear hwmL
              fcall hCopy using hsepCp
              rename_i tmon' tcoef' mF htm'L htc'L htmPref htcPref htmCp htcCp
              fsteps
              tactic =>
                have hwmF := hreCp tmon' tcoef' mF (by omega) (by omega) (ic_sep_copy_ret hm)
                have hk1 : (k + 1).toNat = k.toNat + 1 := bv64_add1_toNat k (by omega)
                refine hQ (k + 1) hdrL tmon' tcoef' tmpML tmpCL ixS ix2S bnPoolL bnAL bnBL
                  bnOutL mF hwmF hhdrOth hb1 hb2 hbPref htmPref htcPref fun _ =>
                  ⟨by rw [hk1]; omega, by rw [hk1]; omega, fun u hu => ?_, fun ctx => ?_⟩
                · rw [hk1] at hu
                  have hmu := getD_of_drop_take_eq (u := u) htmCp (by omega) (by omega) (by omega)
                  have hcu := getD_of_drop_take_eq (u := u) htcCp (by omega) (by omega) (by omega)
                  rw [hmu, hcu]; exact htmpV u (by omega)
                · rw [hk1, Nat.add_sub_cancel]
                  have hps : polySlice tmon' tcoef' base.toNat k.toNat =
                      polySlice tmpML tmpCL 0 k.toNat := by
                    unfold polySlice; rw [htmCp, htcCp, List.drop_zero, List.drop_zero]
                  rw [hps]
                  have hd := hdenL ctx
                  rw [hinEq, List.drop_eq_nil_of_le (by rw [List.length_take]; omega)] at hd
                  simpa only [gatherTerms, List.map_nil, polyDenB, AddCommMonoid.add_zero] using hd

/-! ## 3. Profile B (`[Lean.Grind.CommRing α]`) `CrpRpnKit` Instance `intRpnKit` -/

@[expose] public section

/-- Workspace non-header array bundle for Profile B (`IntWorkMem`). -/
structure IntRpnSt where
  pool : List (BitVec 64)
  tmon : List (BitVec 64)
  tcoef : List (BitVec 64)
  tmpMon : List (BitVec 64)
  tmpCoef : List (BitVec 64)
  ix : List (BitVec 64)
  ix2 : List (BitVec 64)
  bnPool : List (BitVec 64)
  bnA : List (BitVec 64)
  bnB : List (BitVec 64)
  bnOut : List (BitVec 64)

/-- Pure array-length and capacity invariant of `IntRpnSt`. -/
def IntRpnMemWf (unit : Nat) (st : IntRpnSt) : Prop :=
  st.pool.length = 3 * unit ∧ st.tmon.length = unit ∧ st.tcoef.length = unit ∧
  st.tmpMon.length = unit ∧ st.tmpCoef.length = unit ∧
  st.ix.length = unit ∧ st.ix2.length = unit ∧
  st.bnPool.length = 4 * unit ∧
  st.bnA.length = unit ∧ st.bnB.length = unit ∧ st.bnOut.length = unit ∧
  64 ≤ unit ∧ 2048 + 16 * unit < 2 ^ 58

/-- Separating-conjunction tail of `IntWorkMem` after `array64 work hdr`. -/
def IntRpnWorkTail (work : BitVec 64) (unit : Nat) (st : IntRpnSt) : Mem 64 → Prop :=
  array64 (work + BitVec.ofNat 64 (8 * 2048)) st.pool ⋆
  array64 (work + BitVec.ofNat 64 (8 * (2048 + 3 * unit))) st.tmon ⋆
  array64 (work + BitVec.ofNat 64 (8 * (2048 + 4 * unit))) st.tcoef ⋆
  array64 (work + BitVec.ofNat 64 (8 * (2048 + 5 * unit))) st.tmpMon ⋆
  array64 (work + BitVec.ofNat 64 (8 * (2048 + 6 * unit))) st.tmpCoef ⋆
  array64 (work + BitVec.ofNat 64 (8 * (2048 + 7 * unit))) st.ix ⋆
  array64 (work + BitVec.ofNat 64 (8 * (2048 + 8 * unit))) st.ix2 ⋆
  array64 (work + BitVec.ofNat 64 (8 * (2048 + 9 * unit))) st.bnPool ⋆
  array64 (work + BitVec.ofNat 64 (8 * (2048 + 13 * unit))) st.bnA ⋆
  array64 (work + BitVec.ofNat 64 (8 * (2048 + 14 * unit))) st.bnB ⋆
  array64 (work + BitVec.ofNat 64 (8 * (2048 + 15 * unit))) st.bnOut

/-- `CrpRpnKit` specialization for Profile B (all `[Lean.Grind.CommRing α]`). -/
noncomputable abbrev intRpnKit : CrpRpnKit.{1} where
  Idx := Σ' (α : Type), CommRing α
  RingOf := fun p => p.1
  instRing := fun p => p.2
  St := IntRpnSt
  WorkMem := fun work unit hdr st =>
    IntWorkMem work unit hdr st.pool st.tmon st.tcoef st.tmpMon st.tmpCoef st.ix st.ix2
      st.bnPool st.bnA st.bnB st.bnOut
  WorkTail := IntRpnWorkTail
  MemWf := IntRpnMemWf
  StateWf := fun unit hdr st => IntStateWf unit hdr st.pool st.tmon st.tcoef st.bnPool
  Extends := fun hdr st hdr' st' =>
    IntExtends hdr st.pool st.tmon st.tcoef st.bnPool hdr' st'.pool st'.tmon st'.tcoef st'.bnPool
  sliceDen := fun p ctx st base len =>
    @polyDenB p.1 p.2 ctx st.pool st.bnPool (polySlice st.tmon st.tcoef base len)
  workMem_iff := fun _ _ _ _ _ => by
    simp only [IntWorkMem, IntRpnMemWf, IntRpnWorkTail, sep_assoc, and_assoc]
  stateWf_stacks := fun hwf =>
    ⟨hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1,
     hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2⟩
  stateWf_of_hdr_core := fun hwf h0 h1 h7 hst =>
    ⟨by rw [h0]; exact hwf.1, by rw [h0]; exact hwf.2.1, hwf.2.2.1,
     by rw [h7]; exact hwf.2.2.2.1, by rw [h7]; exact hwf.2.2.2.2.1,
     by rw [h1]; exact hwf.2.2.2.2.2.1, hst.1, hst.2.1, hst.2.2.1,
     fun k hk => by rw [h0, h7]; rw [h1] at hk; exact hwf.2.2.2.2.2.2.2.2.2.1 k hk,
     hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2⟩
  extends_refl := fun hdr st => intExtends_refl hdr st.pool st.tmon st.tcoef st.bnPool
  extends_trans := fun e1 e2 => intExtends_trans e1 e2
  extends_hdr_eq := fun e1 hg =>
    ⟨by rw [hg 0 (by decide)]; exact e1.1, by rw [hg 1 (by decide)]; exact e1.2.1,
     by rw [hg 7 (by decide)]; exact e1.2.2.1,
     e1.2.2.2.1, e1.2.2.2.2.1, e1.2.2.2.2.2.1, e1.2.2.2.2.2.2.1,
     by rw [hg 3 (by decide)]; exact e1.2.2.2.2.2.2.2.1,
     by rw [hg 4 (by decide)]; exact e1.2.2.2.2.2.2.2.2.1,
     fun h hh => by
       rw [hg (256 + h) (by omega), hg (512 + h) (by omega)]
       exact e1.2.2.2.2.2.2.2.2.2.1 h hh,
     fun t ht => by
       rw [hg (768 + t) (by omega), hg (1280 + t) (by omega)]
       exact e1.2.2.2.2.2.2.2.2.2.2 t ht⟩
  extends_step_grow := fun h0 h1 h3 h7 h4 hhyp hstep =>
    ⟨by rw [h0]; exact Nat.le_refl _, by rw [h1]; exact Nat.le_refl _,
     by rw [h7]; exact Nat.le_refl _, rfl, rfl, rfl, rfl, h3, h4, hhyp, hstep⟩
  extends_ttop_nh := fun e1 => ⟨e1.2.1, e1.2.2.2.2.2.2.2.1, e1.2.2.2.2.2.2.2.2.2.1⟩
  sliceDen_zero := fun p _ _ _ => by
    let _ : CommRing p.1 := p.2
    simp [polySlice_zero, polyDenB]
  extends_sliceDen := fun hwf hm0 hm1 hext hwf' hb p ctx =>
    let _ : CommRing p.1 := p.2
    intExtends_polyDenB hwf hm0.1 hm1.1 hm0.2.1 hm1.2.1
      hm0.2.2.1 hm1.2.2.1 hm0.2.2.2.2.2.2.2.1 hm1.2.2.2.2.2.2.2.1 hext hwf' hb ctx

end

public section

theorem intRpnKit_ideal_iff (hdr : List (BitVec 64)) (st : IntRpnSt) :
    intRpnKit.IdealSound hdr st ↔ IntIdealSound hdr st.pool st.tmon st.tcoef st.bnPool :=
  ⟨fun h {α : Type} [inst : CommRing α] ctx hhyps => h ⟨α, inst⟩ ctx hhyps,
   fun h ⟨α, inst⟩ ctx hhyps => @h α inst ctx hhyps⟩

theorem intRpnKit_stkList_eq (p : Σ' (α : Type), CommRing α) (ctx : Context p.1)
    (hdr : List (BitVec 64)) (st : IntRpnSt) :
    ∀ s, intRpnKit.stkList p ctx hdr st s =
      @intStkList p.1 p.2 ctx hdr st.pool st.tmon st.tcoef st.bnPool s
  | 0 => rfl
  | s + 1 => congrArg (@intStkDen p.1 p.2 ctx hdr st.pool st.tmon st.tcoef st.bnPool s :: ·)
      (intRpnKit_stkList_eq p ctx hdr st s)

theorem int_has_mulSlices {Γ : Env} (hMul : Γ.Has "crp_int_mul_slices" intMulSlicesSpec) :
    Env.Has (fun s => Γ (bv64ToIntSym s)) "crp_bv64_mul_slices" intRpnKit.mulSlicesSpec := by
  intro xs m Q X ⟨hdr, st, R, hm, hwf, hideal, hab, hbb, hQ⟩
  refine hMul xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    st.bnPool, st.bnA, st.bnB, st.bnOut, R, hm, hwf, (intRpnKit_ideal_iff hdr st).mp hideal,
    hab, hbb,
    fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hpost =>
      hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm' fun hr => ?_⟩
  obtain ⟨hwf', hideal', hext', h2, h4, hstk, h10, h56, hden⟩ := hpost hr
  exact ⟨hwf', (intRpnKit_ideal_iff _ _).mpr hideal', hext', h2, h4, hstk, h10, h56,
    fun ⟨α, inst⟩ ctx => @hden α inst ctx⟩

theorem int_has_opAddSub {Γ : Env} (hAdd : Γ.Has "crp_int_op_addsub" intOpAddSubSpec) :
    Env.Has (fun s => Γ (bv64ToIntSym s)) "crp_bv64_op_addsub" intRpnKit.opAddSubSpec := by
  intro xs m Q X ⟨hdr, st, R, hm, hwf, hideal, hQ⟩
  refine hAdd xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    st.bnPool, st.bnA, st.bnB, st.bnOut, R, hm, hwf, (intRpnKit_ideal_iff hdr st).mp hideal,
    fun r hdr' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hpost =>
      hQ r hdr' ⟨st.pool, tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm'
        fun hr => ?_⟩
  obtain ⟨hsp2, hwf', hideal', hext', h2, h4, hstk, hden⟩ := hpost hr
  exact ⟨hsp2, hwf', (intRpnKit_ideal_iff _ _).mpr hideal', hext', h2, h4, hstk,
    fun ⟨α, inst⟩ ctx => @hden α inst ctx⟩

theorem int_has_opNeg {Γ : Env} (hNeg : Γ.Has "crp_int_op_neg" intOpNegSpec) :
    Env.Has (fun s => Γ (bv64ToIntSym s)) "crp_bv64_op_neg" intRpnKit.opNegSpec := by
  intro xs m Q X ⟨hdr, st, R, hm, hwf, hideal, hQ⟩
  refine hNeg xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    st.bnPool, st.bnA, st.bnB, st.bnOut, R, hm, hwf, (intRpnKit_ideal_iff hdr st).mp hideal,
    fun r hdr' tm' tc' bp' bo' m' hm' hpost =>
      hQ r hdr'
        ⟨st.pool, tm', tc', st.tmpMon, st.tmpCoef, st.ix, st.ix2, bp', st.bnA, st.bnB, bo'⟩
        m' hm' fun hr => ?_⟩
  obtain ⟨hsp1, hwf', hideal', hext', h2, h4, hstk, hden⟩ := hpost hr
  exact ⟨hsp1, hwf', (intRpnKit_ideal_iff _ _).mpr hideal', hext', h2, h4, hstk,
    fun ⟨α, inst⟩ ctx => @hden α inst ctx⟩

theorem int_has_opPow {Γ : Env} (hPow : Γ.Has "crp_int_op_pow" intOpPowSpec) :
    Env.Has (fun s => Γ (bv64ToIntSym s)) "crp_bv64_op_pow" intRpnKit.opPowSpec := by
  intro xs m Q X ⟨hdr, st, R, hm, hwf, hideal, hQ⟩
  refine hPow xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    st.bnPool, st.bnA, st.bnB, st.bnOut, R, hm, hwf, (intRpnKit_ideal_iff hdr st).mp hideal,
    fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hpost =>
      hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm' fun hr => ?_⟩
  obtain ⟨hsp1, hwf', hideal', hext', h2, h4, hstk, hden⟩ := hpost hr
  exact ⟨hsp1, hwf', (intRpnKit_ideal_iff _ _).mpr hideal', hext', h2, h4, hstk,
    fun ⟨α, inst⟩ ctx => @hden α inst ctx⟩

theorem int_has_powStep {Γ : Env} (hStep : Γ.Has "crp_int_pow_step" intPowStepSpec) :
    Γ.Has "crp_int_pow_step" intRpnKit.powStepSpec := by
  intro xs m Q X ⟨hdr, st, R, hm, hwf, hideal, hePos, hrBnd, hcBnd, hQ⟩
  refine hStep xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    st.bnPool, st.bnA, st.bnB, st.bnOut, R, hm, hwf, (intRpnKit_ideal_iff hdr st).mp hideal,
    hePos, hrBnd, hcBnd,
    fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hpost =>
      hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm' fun hr => ?_⟩
  obtain ⟨hwf', hideal', hext', h2, h4, hstk, hr', hc', hden⟩ := hpost hr
  exact ⟨hwf', (intRpnKit_ideal_iff _ _).mpr hideal', hext', h2, h4, hstk, hr', hc',
    fun ⟨α, inst⟩ ctx => @hden α inst ctx⟩

theorem int_has_evalStep {Γ : Env} (hStep : Γ.Has "crp_int_eval_step" intEvalStepSpec) :
    Env.Has (fun s => Γ (bv64ToIntSym s)) "crp_bv64_eval_step" intRpnKit.evalStepSpec := by
  intro xs m Q X ⟨hdr, st, R, hm, hwf, hideal, hQ⟩
  refine hStep xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    st.bnPool, st.bnA, st.bnB, st.bnOut, R, hm, hwf, (intRpnKit_ideal_iff hdr st).mp hideal,
    fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hpost =>
      hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm'
        fun hr => ?_⟩
  obtain ⟨hwf', hideal', hext', hrpn⟩ := hpost hr
  exact ⟨hwf', (intRpnKit_ideal_iff _ _).mpr hideal', hext', fun h0 =>
    ⟨(hrpn h0).1, fun p (ctx : Context p.1) =>
      let _ : CommRing p.1 := p.2
      (intRpnKit_stkList_eq p ctx hdr' _ _).trans
        ((@(hrpn h0).2 p.1 p.2 ctx).trans
          (congrArg (rpnStepK ctx xs.2.2.1.toNat)
            (intRpnKit_stkList_eq p ctx hdr st _)).symm)⟩⟩

theorem int_has_evalRpn {Γ : Env} (hEval : Γ.Has "crp_int_eval_rpn" intEvalRpnSpec) :
    Env.Has (fun s => Γ (bv64ToIntSym s)) "crp_bv64_eval_rpn" intRpnKit.evalRpnSpec := by
  intro xs m Q X ⟨hdr, st, cs, R, hm, hlen, hcs, hwf, hideal, hQ⟩
  refine hEval xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    st.bnPool, st.bnA, st.bnB, st.bnOut, cs, R, hm, hlen, hcs, hwf,
    (intRpnKit_ideal_iff hdr st).mp hideal,
    fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hpost =>
      hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm'
        fun hr => ?_⟩
  obtain ⟨hwf', hideal', hext', hrpn⟩ := hpost hr
  exact ⟨hwf', (intRpnKit_ideal_iff _ _).mpr hideal', hext', fun h0 =>
    ⟨(hrpn h0).1, fun p (ctx : Context p.1) =>
      let _ : CommRing p.1 := p.2
      (intRpnKit_stkList_eq p ctx hdr' _ _).trans
        ((@(hrpn h0).2 p.1 p.2 ctx).trans
          (congrArg (rpnLoopK ctx xs.2.2.2.1.toNat (wordStream cs))
            (intRpnKit_stkList_eq p ctx hdr st _)).symm)⟩⟩

end

end LeanQbe.T.Examples.GrindCheckers.CommRing
