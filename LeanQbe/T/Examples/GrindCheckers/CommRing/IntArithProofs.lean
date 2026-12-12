/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntProg
public import LeanQbe.T.Examples.GrindCheckers.CommRing.Bv64Proofs
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_trim
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_copy
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_zero
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_cmp_fixed
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_cmp
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_add
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_sub
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_mul
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas

/-!
# `GrindCheckers.CommRing.IntArithProofs`: Profile B Workspace & Tagged/BigNum Arithmetic WP

Proves (`<= std3`, `0` sorry):
* `IntWorkMem` pointer abbrevs, targeted split/rejoin lemmas (`intWorkMem_split_hdr`,
  `intWorkMem_split_bnPack`, `intWorkMem_split_bnOps`), and `IntExtends` preservation lemmas.
* `crp_bn_pack_wp`, `crp_bn_unpack_wp`, `crp_int_neg_wp`, `crp_int_add_wp`, `crp_int_mul_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC.Ext
open LeanQbe.T.LeanLCNF.Runtime.Ref LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-! ## 1. Profile B Workspace Pointers & Targeted Split/Rejoin Lemmas -/

public abbrev intPtrPool (work : BitVec 64) : BitVec 64 := work + 2048 * 8
public abbrev intPtrTmon (work unit : BitVec 64) : BitVec 64 :=
  intPtrPool work + 3 * unit * 8
public abbrev intPtrTcoef (work unit : BitVec 64) : BitVec 64 :=
  intPtrTmon work unit + unit * 8
public abbrev intPtrTmpMon (work unit : BitVec 64) : BitVec 64 :=
  intPtrTcoef work unit + unit * 8
public abbrev intPtrTmpCoef (work unit : BitVec 64) : BitVec 64 :=
  intPtrTmpMon work unit + unit * 8
public abbrev intPtrIx (work unit : BitVec 64) : BitVec 64 :=
  intPtrTmpCoef work unit + unit * 8
public abbrev intPtrIx2 (work unit : BitVec 64) : BitVec 64 :=
  intPtrIx work unit + unit * 8
public abbrev intPtrBnPool (work unit : BitVec 64) : BitVec 64 :=
  work + 16384#64 + 9#64 * unit * 8#64
public abbrev intPtrBnA (work unit : BitVec 64) : BitVec 64 :=
  work + 16384#64 + 13#64 * unit * 8#64
public abbrev intPtrBnB (work unit : BitVec 64) : BitVec 64 :=
  work + 16384#64 + 14#64 * unit * 8#64
public abbrev intPtrBnOut (work unit : BitVec 64) : BitVec 64 :=
  work + 16384#64 + 15#64 * unit * 8#64

private theorem intPtrPool_eq (work : BitVec 64) :
    intPtrPool work = work + BitVec.ofNat 64 (8 * 2048) := rfl

private theorem intPtrTmon_eq (work unit : BitVec 64) :
    intPtrTmon work unit = work + BitVec.ofNat 64 (8 * (2048 + 3 * unit.toNat)) := by
  dsimp only [intPtrTmon]; rw [intPtrPool_eq]; exact bv64_ptr_add_k_unit work unit 2048 3

private theorem intPtrTcoef_eq (work unit : BitVec 64) :
    intPtrTcoef work unit = work + BitVec.ofNat 64 (8 * (2048 + 4 * unit.toNat)) := by
  dsimp only [intPtrTcoef]; rw [intPtrTmon_eq]
  exact (bv64_ptr_add_unit work unit (2048 + 3 * unit.toNat)).trans (by congr 2; omega)

private theorem intPtrTmpMon_eq (work unit : BitVec 64) :
    intPtrTmpMon work unit = work + BitVec.ofNat 64 (8 * (2048 + 5 * unit.toNat)) := by
  dsimp only [intPtrTmpMon]; rw [intPtrTcoef_eq]
  exact (bv64_ptr_add_unit work unit (2048 + 4 * unit.toNat)).trans (by congr 2; omega)

private theorem intPtrTmpCoef_eq (work unit : BitVec 64) :
    intPtrTmpCoef work unit = work + BitVec.ofNat 64 (8 * (2048 + 6 * unit.toNat)) := by
  dsimp only [intPtrTmpCoef]; rw [intPtrTmpMon_eq]
  exact (bv64_ptr_add_unit work unit (2048 + 5 * unit.toNat)).trans (by congr 2; omega)

private theorem intPtrIx_eq (work unit : BitVec 64) :
    intPtrIx work unit = work + BitVec.ofNat 64 (8 * (2048 + 7 * unit.toNat)) := by
  dsimp only [intPtrIx]; rw [intPtrTmpCoef_eq]
  exact (bv64_ptr_add_unit work unit (2048 + 6 * unit.toNat)).trans (by congr 2; omega)

public theorem intPtrIx_from_tcoef (work unit : BitVec 64) :
    intPtrTcoef work unit + 3 * unit * 8 = intPtrIx work unit := by
  rw [intPtrTcoef_eq, intPtrIx_eq]
  exact (bv64_ptr_add_k_unit work unit (2048 + 4 * unit.toNat) 3).trans (by congr 2; omega)

private theorem intPtrIx2_eq (work unit : BitVec 64) :
    intPtrIx2 work unit = work + BitVec.ofNat 64 (8 * (2048 + 8 * unit.toNat)) := by
  dsimp only [intPtrIx2]; rw [intPtrIx_eq]
  exact (bv64_ptr_add_unit work unit (2048 + 7 * unit.toNat)).trans (by congr 2; omega)

private theorem intPtrBnPool_eq (work unit : BitVec 64) :
    intPtrBnPool work unit = work + BitVec.ofNat 64 (8 * (2048 + 9 * unit.toNat)) :=
  bv64_ptr_add_k_unit work unit 2048 9

private theorem intPtrBnA_eq (work unit : BitVec 64) :
    intPtrBnA work unit = work + BitVec.ofNat 64 (8 * (2048 + 13 * unit.toNat)) :=
  bv64_ptr_add_k_unit work unit 2048 13

private theorem intPtrBnB_eq (work unit : BitVec 64) :
    intPtrBnB work unit = work + BitVec.ofNat 64 (8 * (2048 + 14 * unit.toNat)) :=
  bv64_ptr_add_k_unit work unit 2048 14

private theorem intPtrBnOut_eq (work unit : BitVec 64) :
    intPtrBnOut work unit = work + BitVec.ofNat 64 (8 * (2048 + 15 * unit.toNat)) :=
  bv64_ptr_add_k_unit work unit 2048 15

public theorem intWorkMem_to_sep {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m) :
    hdr.length = 2048 ∧ pool.length = 3 * unit.toNat ∧
    tmon.length = unit.toNat ∧ tcoef.length = unit.toNat ∧
    tmpMon.length = unit.toNat ∧ tmpCoef.length = unit.toNat ∧
    ix.length = unit.toNat ∧ ix2.length = unit.toNat ∧
    bnPool.length = 4 * unit.toNat ∧
    bnA.length = unit.toNat ∧ bnB.length = unit.toNat ∧ bnOut.length = unit.toNat ∧
    64 ≤ unit.toNat ∧ 2048 + 16 * unit.toNat < 2 ^ 58 ∧
    (array64 work hdr ⋆
     array64 (intPtrPool work) pool ⋆
     array64 (intPtrTmon work unit) tmon ⋆
     array64 (intPtrTcoef work unit) tcoef ⋆
     array64 (intPtrTmpMon work unit) tmpMon ⋆
     array64 (intPtrTmpCoef work unit) tmpCoef ⋆
     array64 (intPtrIx work unit) ix ⋆
     array64 (intPtrIx2 work unit) ix2 ⋆
     array64 (intPtrBnPool work unit) bnPool ⋆
     array64 (intPtrBnA work unit) bnA ⋆
     array64 (intPtrBnB work unit) bnB ⋆
     array64 (intPtrBnOut work unit) bnOut ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hd, hu, hwm, hR⟩
  have hsep := hwm.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [← intPtrPool_eq work, ← intPtrTmon_eq work unit, ← intPtrTcoef_eq work unit,
    ← intPtrTmpMon_eq work unit, ← intPtrTmpCoef_eq work unit, ← intPtrIx_eq work unit,
    ← intPtrIx2_eq work unit, ← intPtrBnPool_eq work unit, ← intPtrBnA_eq work unit,
    ← intPtrBnB_eq work unit, ← intPtrBnOut_eq work unit] at hsep
  exact ⟨hwm.1, hwm.2.1, hwm.2.2.1, hwm.2.2.2.1, hwm.2.2.2.2.1, hwm.2.2.2.2.2.1,
    hwm.2.2.2.2.2.2.1, hwm.2.2.2.2.2.2.2.1, hwm.2.2.2.2.2.2.2.2.1,
    hwm.2.2.2.2.2.2.2.2.2.1, hwm.2.2.2.2.2.2.2.2.2.2.1, hwm.2.2.2.2.2.2.2.2.2.2.2.1,
    hwm.2.2.2.2.2.2.2.2.2.2.2.2.1, hwm.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    sep_iff.mpr ⟨m1, m2, hd, hu, hsep, hR⟩⟩

public theorem intWorkMem_of_sep {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : hdr.length = 2048) (h2 : pool.length = 3 * unit.toNat)
    (h3 : tmon.length = unit.toNat) (h4 : tcoef.length = unit.toNat)
    (h5 : tmpMon.length = unit.toNat) (h6 : tmpCoef.length = unit.toNat)
    (h7 : ix.length = unit.toNat) (h8 : ix2.length = unit.toNat)
    (h9 : bnPool.length = 4 * unit.toNat)
    (h10 : bnA.length = unit.toNat) (h11 : bnB.length = unit.toNat)
    (h12 : bnOut.length = unit.toNat)
    (h13 : 64 ≤ unit.toNat) (h14 : 2048 + 16 * unit.toNat < 2 ^ 58)
    (hm : (array64 work hdr ⋆
     array64 (intPtrPool work) pool ⋆
     array64 (intPtrTmon work unit) tmon ⋆
     array64 (intPtrTcoef work unit) tcoef ⋆
     array64 (intPtrTmpMon work unit) tmpMon ⋆
     array64 (intPtrTmpCoef work unit) tmpCoef ⋆
     array64 (intPtrIx work unit) ix ⋆
     array64 (intPtrIx2 work unit) ix2 ⋆
     array64 (intPtrBnPool work unit) bnPool ⋆
     array64 (intPtrBnA work unit) bnA ⋆
     array64 (intPtrBnB work unit) bnB ⋆
     array64 (intPtrBnOut work unit) bnOut ⋆ R) m) :
    (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hd, hu, hsep, hR⟩
  rw [intPtrPool_eq work, intPtrTmon_eq work unit, intPtrTcoef_eq work unit,
    intPtrTmpMon_eq work unit, intPtrTmpCoef_eq work unit, intPtrIx_eq work unit,
    intPtrIx2_eq work unit, intPtrBnPool_eq work unit, intPtrBnA_eq work unit,
    intPtrBnB_eq work unit, intPtrBnOut_eq work unit] at hsep
  exact sep_iff.mpr ⟨m1, m2, hd, hu,
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hsep⟩, hR⟩

private theorem ia_sep_hdr89_iff (A B c8 c9 : Mem 64 → Prop) (m : Mem 64) :
    (A ⋆ (c8 ⋆ (c9 ⋆ B))) m ↔ (c8 ⋆ c9 ⋆ (A ⋆ B)) m :=
  ⟨fun h => sep_cast h (by ac_rfl), fun h => sep_cast h (by ac_rfl)⟩

private theorem ia_sep_hdr89_iff2 (A B c8 c9 : Mem 64 → Prop) (m : Mem 64) :
    (c8 ⋆ c9 ⋆ (A ⋆ B)) m ↔ (A ⋆ (c8 ⋆ (c9 ⋆ B))) m :=
  ⟨fun h => sep_cast h (by ac_rfl), fun h => sep_cast h (by ac_rfl)⟩

private theorem ia_sep_pack_trim {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ R) m) : (C ⋆ (A ⋆ B ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem ia_sep_neg_split {A B1 B2 C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B1 ⋆ B2) ⋆ C ⋆ R) m) : (C ⋆ B2 ⋆ (B1 ⋆ A ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem ia_sep_u0 {c8 c9 Rh P A B O R : Mem 64 → Prop} {m : Mem 64}
    (h : ((c8 ⋆ c9 ⋆ Rh) ⋆ P ⋆ A ⋆ B ⋆ O ⋆ R) m) :
    (P ⋆ A ⋆ c8 ⋆ (c9 ⋆ Rh ⋆ B ⋆ O ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem ia_sep_cmp {H P A B O R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ P ⋆ A ⋆ B ⋆ O ⋆ R) m) : (A ⋆ B ⋆ (H ⋆ P ⋆ O ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem ia_sep_op3 {H P A B O R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ P ⋆ A ⋆ B ⋆ O ⋆ R) m) : (A ⋆ B ⋆ O ⋆ (H ⋆ P ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem ia_sep_op3_swap {H P A B O R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ P ⋆ A ⋆ B ⋆ O ⋆ R) m) : (B ⋆ A ⋆ O ⋆ (H ⋆ P ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem sep13_to_hdr_ia {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R) m) :
    (A1 ⋆ (A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem sep13_of_hdr_ia {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (A1 ⋆ (A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R)) m) :
    (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem sep13_to_bnPack_ia {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R) m) :
    (A1 ⋆ A9 ⋆ A12 ⋆ (A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A10 ⋆ A11 ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem sep13_of_bnPack_ia {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (A1 ⋆ A9 ⋆ A12 ⋆ (A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A10 ⋆ A11 ⋆ R)) m) :
    (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem sep13_to_bnOps_ia {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R) m) :
    (A1 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ (A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem sep13_of_bnOps_ia {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (A1 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ (A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ R)) m) :
    (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R) m :=
  sep_cast h (by ac_rfl)

/-- Targeted split exposing ONLY `hdr` (`2` conjuncts) from `IntWorkMem`. -/
public theorem intWorkMem_split_hdr {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m) :
    hdr.length = 2048 ∧ pool.length = 3 * unit.toNat ∧ tmon.length = unit.toNat ∧
    tcoef.length = unit.toNat ∧ bnPool.length = 4 * unit.toNat ∧
    64 ≤ unit.toNat ∧ 2048 + 16 * unit.toNat < 2 ^ 58 ∧
    ∃ Rrest : Mem 64 → Prop, (array64 work hdr ⋆ Rrest) m ∧
      ∀ hdr' m', hdr'.length = 2048 → (array64 work hdr' ⋆ Rrest) m' →
        (IntWorkMem work unit.toNat hdr' pool tmon tcoef tmpMon tmpCoef ix ix2
          bnPool bnA bnB bnOut ⋆ R) m' := by
  have hs := intWorkMem_to_sep hm
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _,
    sep13_to_hdr_ia hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    fun _ _ hh' hm' =>
      intWorkMem_of_sep hh' hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1
        hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.1
        hs.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.1
        hs.2.2.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (sep13_of_hdr_ia hm')⟩

/-- Targeted split exposing ONLY `hdr`, `bnPool`, `bnOut` (`4` conjuncts) for `crp_bn_pack` /
  `crp_int_neg`. -/
private theorem intWorkMem_split_bnPack {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m) :
    hdr.length = 2048 ∧ bnPool.length = 4 * unit.toNat ∧ bnOut.length = unit.toNat ∧
    64 ≤ unit.toNat ∧ 2048 + 16 * unit.toNat < 2 ^ 58 ∧
    ∃ Rrest : Mem 64 → Prop,
      (array64 work hdr ⋆ array64 (intPtrBnPool work unit) bnPool ⋆
       array64 (intPtrBnOut work unit) bnOut ⋆ Rrest) m ∧
      ∀ hdr' bnPool' bnOut' m',
        hdr'.length = 2048 → bnPool'.length = 4 * unit.toNat → bnOut'.length = unit.toNat →
        (array64 work hdr' ⋆ array64 (intPtrBnPool work unit) bnPool' ⋆
         array64 (intPtrBnOut work unit) bnOut' ⋆ Rrest) m' →
        (IntWorkMem work unit.toNat hdr' pool tmon tcoef tmpMon tmpCoef ix ix2
          bnPool' bnA bnB bnOut' ⋆ R) m' := by
  have hs := intWorkMem_to_sep hm
  exact ⟨hs.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _,
    sep13_to_bnPack_ia hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    fun _ _ _ _ hh' hbp' hbo' hm' =>
      intWorkMem_of_sep hh' hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1
        hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hbp'
        hs.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.1 hbo'
        hs.2.2.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (sep13_of_bnPack_ia hm')⟩

/-- Targeted split exposing `hdr`, `bnPool`, `bnA`, `bnB`, `bnOut` (`6` conjuncts) for
  `crp_int_add`/`mul`. -/
private theorem intWorkMem_split_bnOps {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m) :
    hdr.length = 2048 ∧ bnPool.length = 4 * unit.toNat ∧
    bnA.length = unit.toNat ∧ bnB.length = unit.toNat ∧ bnOut.length = unit.toNat ∧
    64 ≤ unit.toNat ∧ 2048 + 16 * unit.toNat < 2 ^ 58 ∧
    ∃ Rrest : Mem 64 → Prop,
      (array64 work hdr ⋆ array64 (intPtrBnPool work unit) bnPool ⋆
       array64 (intPtrBnA work unit) bnA ⋆ array64 (intPtrBnB work unit) bnB ⋆
       array64 (intPtrBnOut work unit) bnOut ⋆ Rrest) m ∧
      ∀ hdr' bnPool' bnA' bnB' bnOut' m',
        hdr'.length = 2048 → bnPool'.length = 4 * unit.toNat →
        bnA'.length = unit.toNat → bnB'.length = unit.toNat → bnOut'.length = unit.toNat →
        (array64 work hdr' ⋆ array64 (intPtrBnPool work unit) bnPool' ⋆
         array64 (intPtrBnA work unit) bnA' ⋆ array64 (intPtrBnB work unit) bnB' ⋆
         array64 (intPtrBnOut work unit) bnOut' ⋆ Rrest) m' →
        (IntWorkMem work unit.toNat hdr' pool tmon tcoef tmpMon tmpCoef ix ix2
          bnPool' bnA' bnB' bnOut' ⋆ R) m' := by
  have hs := intWorkMem_to_sep hm
  exact ⟨hs.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _,
    sep13_to_bnOps_ia hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    fun _ _ _ _ _ _ hh' hbp' hba' hbb' hbo' hm' =>
      intWorkMem_of_sep hh' hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1
        hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hbp' hba' hbb' hbo'
        hs.2.2.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (sep13_of_bnOps_ia hm')⟩

/-! ## 2. `IntExtends` & `hdr` Cell-8/9 Split Helpers -/

public theorem intExtends_refl (hdr pool tmon tcoef bnPool : List (BitVec 64)) :
    IntExtends hdr pool tmon tcoef bnPool hdr pool tmon tcoef bnPool :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _,
   fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

public theorem intExtends_trans
    {h0 p0 tm0 tc0 bp0 h1 p1 tm1 tc1 bp1 h2 p2 tm2 tc2 bp2 : List (BitVec 64)}
    (e1 : IntExtends h0 p0 tm0 tc0 bp0 h1 p1 tm1 tc1 bp1)
    (e2 : IntExtends h1 p1 tm1 tc1 bp1 h2 p2 tm2 tc2 bp2) :
    IntExtends h0 p0 tm0 tc0 bp0 h2 p2 tm2 tc2 bp2 := by
  refine ⟨Nat.le_trans e1.1 e2.1, Nat.le_trans e1.2.1 e2.2.1, Nat.le_trans e1.2.2.1 e2.2.2.1,
    take_prefix_trans e1.1 e1.2.2.2.1 e2.2.2.2.1,
    take_prefix_trans e1.2.1 e1.2.2.2.2.1 e2.2.2.2.2.1,
    take_prefix_trans e1.2.1 e1.2.2.2.2.2.1 e2.2.2.2.2.2.1,
    take_prefix_trans e1.2.2.1 e1.2.2.2.2.2.2.1 e2.2.2.2.2.2.2.1,
    e2.2.2.2.2.2.2.2.1.trans e1.2.2.2.2.2.2.2.1,
    Nat.le_trans e1.2.2.2.2.2.2.2.2.1 e2.2.2.2.2.2.2.2.2.1,
    fun h hh => by
      have h1 := e1.2.2.2.2.2.2.2.2.2.1 h hh
      have h2 := e2.2.2.2.2.2.2.2.2.2.1 h (by rw [e1.2.2.2.2.2.2.2.1]; exact hh)
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩,
    fun t ht => by
      have h1 := e1.2.2.2.2.2.2.2.2.2.2 t ht
      have h2 := e2.2.2.2.2.2.2.2.2.2.2 t (Nat.lt_of_lt_of_le ht e1.2.2.2.2.2.2.2.2.1)
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩⟩

public theorem intExtends_polyDenB {unit : Nat}
    {hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool' : List (BitVec 64)}
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (_hpLen : pool.length = 3 * unit) (hpLen' : pool'.length = 3 * unit)
    (htmLen : tmon.length = unit) (htmLen' : tmon'.length = unit)
    (htcLen : tcoef.length = unit) (htcLen' : tcoef'.length = unit)
    (_hbpLen : bnPool.length = 4 * unit) (hbpLen' : bnPool'.length = 4 * unit)
    (hext : IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool')
    (hwf' : IntStateWf unit hdr' pool' tmon' tcoef' bnPool')
    {base len : Nat} (hbd : base + len ≤ (hdr.getD 1 0#64).toNat)
    {α : Type} [CommRing α] (ctx : Context α) :
    polyDenB ctx pool' bnPool' (polySlice tmon' tcoef' base len) =
      polyDenB ctx pool bnPool (polySlice tmon tcoef base len) := by
  have hslice : polySlice tmon' tcoef' base len = polySlice tmon tcoef base len :=
    polySlice_prefix hext.2.2.2.2.1 hext.2.2.2.2.2.1 hbd (by have := hwf.2.2.2.2.2.1; omega)
      (by have := hwf.2.2.2.2.2.1; omega) (by have := hwf.2.2.2.2.2.1; omega)
      (by have := hwf.2.2.2.2.2.1; omega)
  rw [hslice]
  have hv : TermsValidB pool (hdr.getD 0 0#64).toNat bnPool (hdr.getD 7 0#64).toNat
      (polySlice tmon tcoef base len) := by
    intro t ht
    rw [List.mem_iff_getElem] at ht
    rcases ht with ⟨i, hi, rfl⟩
    have hlen : (polySlice tmon tcoef base len).length = len :=
      polySlice_length _ _ _ _ (by have := hwf.2.2.2.2.2.1; omega)
        (by have := hwf.2.2.2.2.2.1; omega)
    rw [polySlice_getElem _ _ _ _ i (by omega) (by have := hwf.2.2.2.2.2.1; omega)
      (by have := hwf.2.2.2.2.2.1; omega)]
    rw [bv64_getElem_getD0 tmon (by have := hwf.2.2.2.2.2.1; omega) rfl,
      bv64_getElem_getD0 tcoef (by have := hwf.2.2.2.2.2.1; omega) rfl]
    exact hwf.2.2.2.2.2.2.2.2.2.1 (base + i) (by omega)
  exact (polyDenB_prefix ctx hext.2.2.2.1 hext.1 (by have := hwf'.2.1; omega)
    hext.2.2.2.2.2.2.1 hext.2.2.1 (by have := hwf'.2.2.2.2.1; omega) hv).2

public theorem intExtends_hypDen {unit : Nat}
    {hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool' : List (BitVec 64)}
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hpLen : pool.length = 3 * unit) (hpLen' : pool'.length = 3 * unit)
    (htmLen : tmon.length = unit) (htmLen' : tmon'.length = unit)
    (htcLen : tcoef.length = unit) (htcLen' : tcoef'.length = unit)
    (hbpLen : bnPool.length = 4 * unit) (hbpLen' : bnPool'.length = 4 * unit)
    (hext : IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool')
    (hwf' : IntStateWf unit hdr' pool' tmon' tcoef' bnPool')
    {h : Nat} (hh : h < (hdr.getD 3 0#64).toNat) {α : Type} [CommRing α] (ctx : Context α) :
    intHypDen ctx hdr' pool' tmon' tcoef' bnPool' h =
      intHypDen ctx hdr pool tmon tcoef bnPool h := by
  obtain ⟨hb, hl⟩ := hext.2.2.2.2.2.2.2.2.2.1 h hh
  have hbd := hwf.2.2.2.2.2.2.2.2.2.2.2.1 h hh
  unfold intHypDen; rw [hb, hl]
  exact intExtends_polyDenB hwf hpLen hpLen' htmLen htmLen' htcLen htcLen' hbpLen hbpLen'
    hext hwf' hbd ctx

public theorem intExtends_stepDen {unit : Nat}
    {hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool' : List (BitVec 64)}
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hpLen : pool.length = 3 * unit) (hpLen' : pool'.length = 3 * unit)
    (htmLen : tmon.length = unit) (htmLen' : tmon'.length = unit)
    (htcLen : tcoef.length = unit) (htcLen' : tcoef'.length = unit)
    (hbpLen : bnPool.length = 4 * unit) (hbpLen' : bnPool'.length = 4 * unit)
    (hext : IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool')
    (hwf' : IntStateWf unit hdr' pool' tmon' tcoef' bnPool')
    {t : Nat} (ht : t < (hdr.getD 4 0#64).toNat) {α : Type} [CommRing α] (ctx : Context α) :
    intStepDen ctx hdr' pool' tmon' tcoef' bnPool' t =
      intStepDen ctx hdr pool tmon tcoef bnPool t := by
  obtain ⟨hb, hl⟩ := hext.2.2.2.2.2.2.2.2.2.2 t ht
  have hbd := hwf.2.2.2.2.2.2.2.2.2.2.2.2 t ht
  unfold intStepDen; rw [hb, hl]
  exact intExtends_polyDenB hwf hpLen hpLen' htmLen htmLen' htcLen htcLen' hbpLen hbpLen'
    hext hwf' hbd ctx

public theorem intExtends_stkDen {unit : Nat}
    {hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool' : List (BitVec 64)}
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hpLen : pool.length = 3 * unit) (hpLen' : pool'.length = 3 * unit)
    (htmLen : tmon.length = unit) (htmLen' : tmon'.length = unit)
    (htcLen : tcoef.length = unit) (htcLen' : tcoef'.length = unit)
    (hbpLen : bnPool.length = 4 * unit) (hbpLen' : bnPool'.length = 4 * unit)
    (hext : IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool')
    (hwf' : IntStateWf unit hdr' pool' tmon' tcoef' bnPool')
    {s : Nat} (hs : s < (hdr.getD 2 0#64).toNat)
    (hb : hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64)
    (hl : hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64)
    {α : Type} [CommRing α] (ctx : Context α) :
    intStkDen ctx hdr' pool' tmon' tcoef' bnPool' s =
      intStkDen ctx hdr pool tmon tcoef bnPool s := by
  have hbd := (hwf.2.2.2.2.2.2.2.2.2.2.1 s hs).1
  unfold intStkDen; rw [hb, hl]
  exact intExtends_polyDenB hwf hpLen hpLen' htmLen htmLen' htcLen htcLen' hbpLen hbpLen'
    hext hwf' hbd ctx

/-- Split `array64 work hdr` (`hdr.length = 2048`) to expose `cell64 (work + 64) hdr[8]` and
`cell64 (work + 72) hdr[9]` cleanly without absorbing the outer frame `R`. -/
private theorem hdr_split_cell89 {work : BitVec 64} {hdr : List (BitVec 64)}
    (hhL : hdr.length = 2048) :
    ∃ Rhdr : Mem 64 → Prop,
      array64 work hdr =
        (cell64 (work + 64#64) (hdr.getD 8 0#64) ⋆ cell64 (work + 72#64) (hdr.getD 9 0#64) ⋆
          Rhdr) ∧
      ∀ s8 s9,
        (cell64 (work + 64#64) s8 ⋆ cell64 (work + 72#64) s9 ⋆ Rhdr) =
          array64 work ((hdr.set 8 s8).set 9 s9) := by
  have h0 := array64_split work hdr 8 (by omega) (by omega)
  have h1 := array64_split (work + BitVec.ofNat 64 (8 * 8)) (hdr.drop 8) 1
    (by simp [hhL]) (by simp [hhL])
  have h2 := array64_split (work + BitVec.ofNat 64 (8 * 8) + BitVec.ofNat 64 (8 * 1))
    ((hdr.drop 8).drop 1) 1 (by simp [hhL]) (by simp [hhL])
  have ha8 : work + BitVec.ofNat 64 (8 * 8) = work + 64#64 := rfl
  have ha9 : work + BitVec.ofNat 64 (8 * 8) + BitVec.ofNat 64 (8 * 1) = work + 72#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha10 : work + BitVec.ofNat 64 (8 * 8) + BitVec.ofNat 64 (8 * 1) +
      BitVec.ofNat 64 (8 * 1) = work + 80#64 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have ht8 : (hdr.drop 8).take 1 = [hdr.getD 8 0#64] := by
    apply List.ext_getElem (by simp [hhL]); intro j hj _
    have hj0 : j = 0 := by simp [hhL] at hj; omega
    subst hj0; simp [bv64_getElem_getD0 hdr (by omega : 8 < hdr.length) rfl]
  have ht9 : ((hdr.drop 8).drop 1).take 1 = [hdr.getD 9 0#64] := by
    apply List.ext_getElem (by simp [hhL]); intro j hj _
    have hj0 : j = 0 := by simp [hhL] at hj; omega
    subst hj0; simp [bv64_getElem_getD0 hdr (by omega : 9 < hdr.length) rfl]
  have hd10 : ((hdr.drop 8).drop 1).drop 1 = hdr.drop 10 := by simp [List.drop_drop]
  have hcell : ∀ p v, array64 p [v] = cell64 p v := fun p v => by
    funext m'; simp [array64, sep_emp]
  let Rhdr : Mem 64 → Prop := array64 work (hdr.take 8) ⋆ array64 (work + 80#64) (hdr.drop 10)
  refine ⟨Rhdr, ?_, fun s8 s9 => ?_⟩
  · funext m'; apply propext; rw [h0, h1, h2, ha10, ha9, ha8, ht8, ht9, hd10, hcell, hcell]
    exact ia_sep_hdr89_iff _ _ _ _ m'
  · let hdr' := (hdr.set 8 s8).set 9 s9
    have hh'L : hdr'.length = 2048 := by simp [hdr', hhL]
    have h0' := array64_split work hdr' 8 (by omega) (by omega)
    have h1' := array64_split (work + BitVec.ofNat 64 (8 * 8)) (hdr'.drop 8) 1
      (by simp [hh'L]) (by simp [hh'L])
    have h2' := array64_split (work + BitVec.ofNat 64 (8 * 8) + BitVec.ofNat 64 (8 * 1))
      ((hdr'.drop 8).drop 1) 1 (by simp [hh'L]) (by simp [hh'L])
    have htk : hdr'.take 8 = hdr.take 8 := by
      dsimp only [hdr']
      rw [bv64_take_set_ge _ 8 9 s9 (by omega), bv64_take_set_ge _ 8 8 s8 (by omega)]
    have h8' : (hdr'.drop 8).take 1 = [s8] := by
      apply List.ext_getElem (by simp [hh'L]); intro j hj _
      have hj0 : j = 0 := by simp [hh'L] at hj; omega
      subst hj0
      simp only [List.getElem_take, List.getElem_drop, Nat.add_zero, List.getElem_singleton]
      rw [bv64_getElem_getD0 hdr' (by omega) rfl]
      dsimp only [hdr']
      rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_self _ _ _ (by omega)]
    have h9' : ((hdr'.drop 8).drop 1).take 1 = [s9] := by
      apply List.ext_getElem (by simp [hh'L]); intro j hj _
      have hj0 : j = 0 := by simp [hh'L] at hj; omega
      subst hj0
      simp only [List.getElem_take, List.getElem_drop, Nat.add_zero, List.getElem_singleton]
      rw [bv64_getElem_getD0 hdr' (by omega) rfl]
      dsimp only [hdr']
      rw [bv64_getD_set_self _ _ _ (by simp [hhL])]
    have hdp : ((hdr'.drop 8).drop 1).drop 1 = hdr.drop 10 := by
      rw [List.drop_drop, List.drop_drop]
      apply List.ext_getElem (by simp [hh'L, hhL]); intro j hj _
      simp only [List.getElem_drop, hdr']
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
    funext m'; apply propext
    show (cell64 (work + 64#64) s8 ⋆ cell64 (work + 72#64) s9 ⋆ Rhdr) m' ↔ array64 work hdr' m'
    rw [h0', h1', h2', ha10, ha9, ha8, htk, h8', h9', hdp, hcell, hcell]
    exact ia_sep_hdr89_iff2 _ _ _ _ m'

/-! ## 3. Pure BitVec / Tagged-`i63` / BigNum Arithmetic Lemmas -/

private theorem bv64_toInt_small_range (c : BitVec 64) :
    -(2 ^ 62 : Int) ≤ (c.sshiftRight 1).toInt ∧ (c.sshiftRight 1).toInt < (2 ^ 62 : Int) := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  have hlo := c.le_toInt
  have hhi := c.toInt_lt
  change -(2 ^ 63 : Int) ≤ c.toInt at hlo
  change c.toInt < (2 ^ 63 : Int) at hhi
  omega

private theorem bv64_ofInt_eq_u64_of_nonneg (v : BitVec 64) (hv : v.toNat < 2 ^ 62) :
    BitVec.ofInt 64 (v.toNat : Int) = v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  have hmod : (v.toNat : Int) % ((2 ^ 64 : Nat) : Int) = (v.toNat : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod]; omega

private theorem bv64_ofInt_neg_eq_zero_sub (v : BitVec 64) (hv : v.toNat ≤ 2 ^ 62) :
    BitVec.ofInt 64 (-(v.toNat : Int)) = 0#64 - v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_sub]
  by_cases hv0 : v.toNat = 0
  · rw [hv0]; decide
  · have hmod : (-(v.toNat : Int)) % ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) - (v.toNat : Int) := by
      have h264 : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := by decide
      rw [h264]
      have h1 : -(v.toNat : Int) = (2 ^ 64 - v.toNat : Int) + (-1 : Int) * (2 ^ 64 : Int) :=
          by omega
      rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod, show (0#64 : BitVec 64).toNat = 0 from rfl]; omega

private theorem bv64_neg_toInt_eq (x : BitVec 64) (hlo : -(2 ^ 62 : Int) < x.toInt)
    (hhi : x.toInt < (2 ^ 62 : Int)) :
    BitVec.ofInt 64 (-x.toInt) = 0#64 - x := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega),
    BitVec.toInt_sub, show (0#64 : BitVec 64).toInt = 0 from rfl,
    Int.bmod_eq_of_le (by omega) (by omega)]
  omega

private theorem bv64_add_toInt_eq (x y : BitVec 64)
    (hx1 : -(2 ^ 62 : Int) ≤ x.toInt) (hx2 : x.toInt < (2 ^ 62 : Int))
    (hy1 : -(2 ^ 62 : Int) ≤ y.toInt) (hy2 : y.toInt < (2 ^ 62 : Int)) :
    (x + y).toInt = x.toInt + y.toInt := by
  rw [BitVec.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem bv64_mul_toInt_eq (x y : BitVec 64)
    (hx1 : -(2 ^ 31 : Int) < x.toInt) (hx2 : x.toInt < (2 ^ 31 : Int))
    (hy1 : -(2 ^ 31 : Int) < y.toInt) (hy2 : y.toInt < (2 ^ 31 : Int)) :
    (x * y).toInt = x.toInt * y.toInt ∧
      -(2 ^ 62 : Int) ≤ x.toInt * y.toInt ∧ x.toInt * y.toInt < (2 ^ 62 : Int) := by
  have habs : x.toInt.natAbs < 2 ^ 31 ∧ y.toInt.natAbs < 2 ^ 31 := by omega
  have hprod : x.toInt.natAbs * y.toInt.natAbs < 2 ^ 62 := by
    calc x.toInt.natAbs * y.toInt.natAbs
        < 2 ^ 31 * 2 ^ 31 := Nat.mul_lt_mul_of_lt_of_lt habs.1 habs.2
      _ = 2 ^ 62 := by decide
  have hnat : (x.toInt * y.toInt).natAbs = x.toInt.natAbs * y.toInt.natAbs := Int.natAbs_mul _ _
  have hlo : -(2 ^ 62 : Int) ≤ x.toInt * y.toInt := by omega
  have hhi : x.toInt * y.toInt < (2 ^ 62 : Int) := by omega
  refine ⟨?_, hlo, hhi⟩
  rw [BitVec.toInt_mul, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem bv64_ofInt_toInt (x : BitVec 64) : BitVec.ofInt 64 x.toInt = x :=
  BitVec.ofInt_toInt

private theorem bv64_and1_eq_zero_or_one (c : BitVec 64) :
    (c &&& 1#64) = 0#64 ∨ (c &&& 1#64) = 1#64 := by
  have h : (c &&& 1#64).toNat = c.toNat % 2 := by
    rw [BitVec.toNat_and]
    change c.toNat &&& (2 ^ 1 - 1) = c.toNat % 2
    exact Nat.and_two_pow_sub_one_eq_mod c.toNat 1
  by_cases h0 : c.toNat % 2 = 0
  · left; apply BitVec.eq_of_toNat_eq; rw [h, h0]; rfl
  · right; apply BitVec.eq_of_toNat_eq; rw [h]; change c.toNat % 2 = 1; omega

private theorem cmpResult64_spec (x y : Nat) :
    (cmpResult64 x y = 0#64 → x = y) ∧
    (0 < (cmpResult64 x y).toInt → y < x) ∧
    (cmpResult64 x y ≠ 0#64 → ¬(0 < (cmpResult64 x y).toInt) → x < y) := by
  unfold cmpResult64
  by_cases hlt : x < y
  · simp only [hlt, ↓reduceIte]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ _ => trivial⟩
  · by_cases hgt : y < x
    · simp only [hlt, hgt, ↓reduceIte]
      exact ⟨fun h => absurd h (by decide), fun _ => trivial, fun _ h => absurd (by decide) h⟩
    · simp only [hlt, hgt, ↓reduceIte]
      exact ⟨fun _ => by omega, fun h => absurd h (by decide), fun h => absurd rfl h⟩

/-! ## 4. Opaque Head-Stepping WP Helpers, `crp_bn_pack_wp`, & `crp_bn_unpack_wp` -/

private theorem wp_step_add_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val + b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) k) m := by
  rw [wp_let_add_eq]; dsimp only [lift2, i64]; exact hk

private theorem wp_step_sub_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val - b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (a, b, ())) k) m := by
  rw [wp_let_sub_eq]; dsimp only [lift2, i64]; exact hk

private theorem wp_step_mul_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val * b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (a, b, ())) k) m := by
  rw [wp_let_mul_eq]; dsimp only [lift2, i64]; exact hk

private theorem wp_step_neg_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (-a.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.neg i64) (a, ())) k) m := by
  rw [wp_let_neg_eq]; dsimp only [lift1, i64]; exact hk

private theorem wp_step_and_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val &&& b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and i64) (a, b, ())) k) m := by
  rw [wp_let_and_eq]; dsimp only [lift2, i64]; exact hk

private theorem wp_step_or_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val ||| b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.or i64) (a, b, ())) k) m := by
  rw [wp_let_or_eq]; dsimp only [lift2, i64]; exact hk

private theorem wp_step_xor_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val ^^^ b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.xor i64) (a, b, ())) k) m := by
  rw [wp_let_xor_eq]; dsimp only [lift2, i64]; exact hk

private theorem wp_step_shl_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val <<< (b.val.toNat % 64), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.shl i64) (a, b, ())) k) m := by
  rw [wp_let_shl_eq]; dsimp only [lift2, i64]; exact hk

private theorem wp_step_lshr_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val >>> (b.val.toNat % 64), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.lshr i64) (a, b, ())) k) m := by
  rw [wp_let_lshr_eq]; dsimp only [lift2, i64]; exact hk

private theorem wp_step_ashr_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val.sshiftRight (b.val.toNat % 64), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.ashr i64) (a, b, ())) k) m := by
  rw [wp_let_ashr_eq]; dsimp only [lift2, i64]; exact hk

private theorem wp_step_sext32_64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val (.bits 32)} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val.signExtend 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (a, ())) k) m := by
  rw [wp_let_sext_eq]; exact hk

private theorem wp_step_and1_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val &&& 1#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and i64) (a, .imm 1, ())) k) m := by
  rw [wp_let_and_eq]; dsimp only [lift2, i64, Arg.val]; exact hk

private theorem wp_step_or1_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val ||| 1#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.or i64) (a, .imm 1, ())) k) m := by
  rw [wp_let_or_eq]; dsimp only [lift2, i64, Arg.val]; exact hk

private theorem wp_step_xor1_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val ^^^ 1#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.xor i64) (a, .imm 1, ())) k) m := by
  rw [wp_let_xor_eq]; dsimp only [lift2, i64, Arg.val]; exact hk

private theorem wp_step_shl1_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val <<< 1, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.shl i64) (a, .imm 1, ())) k) m := by
  rw [wp_let_shl_eq]; dsimp only [lift2, i64, Arg.val]; exact hk

private theorem wp_step_lshr1_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val >>> 1, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.lshr i64) (a, .imm 1, ())) k) m := by
  rw [wp_let_lshr_eq]; dsimp only [lift2, i64, Arg.val]; exact hk

private theorem wp_step_ashr1_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val.sshiftRight 1, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun p =>
      .let_ (Op.mk (.ashr i64) (a, .var p.1, ())) k) m := by
  rw [wp_let_sext_eq, wp_let_ashr_eq]; dsimp only [lift2, i64, Arg.val]; exact hk

private theorem wp_step_sext0_64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (0#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 0, ())) k) m := by
  rw [wp_let_sext_eq]; exact hk

private theorem wp_mul_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b c : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (c.val + a.val * b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (a, b, ())) fun p =>
      .let_ (Op.mk (.add i64) (c, .var p.1, ())) k) m :=
  wp_step_mul_i64 (wp_step_add_i64 hk)

private theorem wp_ptr_unit_init {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {w u kMul : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (w.val + 16384#64 + kMul.val * u.val * 8#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.imm 2048#64, .imm 8#64, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (w, .var p1.1, ())) fun p2 =>
      .let_ (Op.mk (.mul i64) (kMul, u, ())) fun p3 =>
      .let_ (Op.mk (.mul i64) (.var p3.1, .imm 8#64, ())) fun p4 =>
      .let_ (Op.mk (.add i64) (.var p2.1, .var p4.1, ())) k) m :=
  wp_mul_add (wp_step_mul_i64 (wp_mul_add hk))

private theorem wp_jnz_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val = b.val → wp Γ Q X t m) (he : a.val ≠ b.val → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_eq_beq]
  exact ⟨fun h => ht (beq_iff_eq.mp h), fun h => he (beq_eq_false_iff_ne.mp h)⟩

private theorem wp_jnz_ne {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val ≠ b.val → wp Γ Q X t m) (he : a.val = b.val → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_ne_bne]
  exact ⟨fun h => ht (bne_iff_ne.mp h), fun h => he (bne_eq_false_iff_eq.mp h)⟩

private theorem wp_jnz_ult {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val.toNat < b.val.toNat → wp Γ Q X t m)
    (he : b.val.toNat ≤ a.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_ult_eq]; unfold BitVec.ult
  exact ⟨fun h => ht (of_decide_eq_true h), fun h => he (Nat.not_lt.mp (of_decide_eq_false h))⟩

private theorem wp_jnz_ule {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val.toNat ≤ b.val.toNat → wp Γ Q X t m)
    (he : b.val.toNat < a.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_ule_eq]; unfold BitVec.ule
  exact ⟨fun h => ht (of_decide_eq_true h), fun h => he (Nat.not_le.mp (of_decide_eq_false h))⟩

private theorem wp_jnz_ugt {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : b.val.toNat < a.val.toNat → wp Γ Q X t m)
    (he : a.val.toNat ≤ b.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_ugt_eq]; unfold BitVec.ult
  exact ⟨fun h => ht (of_decide_eq_true h), fun h => he (Nat.not_lt.mp (of_decide_eq_false h))⟩

private theorem wp_jnz_uge {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : b.val.toNat ≤ a.val.toNat → wp Γ Q X t m)
    (he : a.val.toNat < b.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_uge_eq]; unfold BitVec.ule
  exact ⟨fun h => ht (of_decide_eq_true h), fun h => he (Nat.not_le.mp (of_decide_eq_false h))⟩

private theorem wp_jnz_slt {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val.toInt < b.val.toInt → wp Γ Q X t m)
    (he : b.val.toInt ≤ a.val.toInt → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .slt i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_slt_eq]; unfold BitVec.slt
  exact ⟨fun h => ht (of_decide_eq_true h), fun h => he (Int.not_lt.mp (of_decide_eq_false h))⟩

private theorem wp_jnz_sgt {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : b.val.toInt < a.val.toInt → wp Γ Q X t m)
    (he : a.val.toInt ≤ b.val.toInt → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .sgt i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_sgt_eq]; unfold BitVec.slt
  exact ⟨fun h => ht (of_decide_eq_true h), fun h => he (Int.not_lt.mp (of_decide_eq_false h))⟩

private theorem wp_jnz_sge {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : b.val.toInt ≤ a.val.toInt → wp Γ Q X t m)
    (he : a.val.toInt < b.val.toInt → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .sge i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_sge_eq]; unfold BitVec.sle
  exact ⟨fun h => ht (of_decide_eq_true h), fun h => he (Int.not_le.mp (of_decide_eq_false h))⟩

private theorem call_step {Γ : Env} {as bs rs : List Ty} {f : Sym} {S : Spec as bs}
    (hHas : Γ.Has f S) (vs : Tup Val as) {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {hint : InlineHint}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hS : S vs m (fun r m' => wp Γ Q X (k r) m') X)
    (hv : vals args = vs := by rfl) :
    wp Γ Q X (.call f args k hint) m :=
  ⟨_, X, hHas _ _ _ _ (hv.symm ▸ hS), fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem call_step_ret {Γ : Env} {as : List Ty} {f : Sym} {S : Spec as [i64]}
    (hHas : Γ.Has f S) (vs : Tup Val as) {args : Tup (Arg Val) as} {hint : InlineHint}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hS : S vs m Q X) (hv : vals args = vs := by rfl) :
    wp Γ Q X (.call f args (fun (r : Tup Val [i64]) => .ret (.var r.1, ())) hint) m :=
  ⟨_, X, hHas _ _ _ _ (hv.symm ▸ hS), fun _ _ h => by rw [wp_ret]; exact h,
   fun _ _ _ _ h => h⟩

private theorem addr_mul8_imm (p : BitVec 64) (i : Nat) :
    p + BitVec.ofNat 64 i * 8#64 = p + BitVec.ofNat 64 (8 * i) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_comm]

private theorem addr_mul8_var (p x : BitVec 64) :
    p + x * 8#64 = p + BitVec.ofNat 64 (8 * x.toNat) :=
  Common.addr_mul8 p x x.toNat rfl

private theorem ptr_step_succ8 (p x : BitVec 64) (hx : x.toNat + 1 < 2 ^ 64) :
    p + x * 8#64 + 1#64 * 8#64 = p + BitVec.ofNat 64 (8 * (x.toNat + 1)) := by
  have h1 : p + x * 8#64 + 1#64 * 8#64 = p + (x + 1#64) * 8#64 := by
    rw [BitVec.add_assoc, ← BitVec.add_mul]
  rw [h1, ← bv64_ptr_add_mul8, bv64_add_ofNat_toNat x 1 hx]

private theorem ia_sep4_1 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ R) m) : (A ⋆ (B ⋆ C ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem ia_sep4_2 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ R) m) : (B ⋆ (A ⋆ C ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem ia_sep4_2_back {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ R) m := sep_cast h (by ac_rfl)

private theorem ia_sep4_3 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ R) m) : (C ⋆ (A ⋆ B ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem ia_sep4_3_back {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ B ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ R) m := sep_cast h (by ac_rfl)

private theorem ia_sep_pack_split2 {B1 B2 A C R : Mem 64 → Prop} {m : Mem 64}
    (h : ((B1 ⋆ B2) ⋆ (A ⋆ C ⋆ R)) m) : (B2 ⋆ C ⋆ (B1 ⋆ A ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem ia_sep_pack_rejoin2 {B1 B2 A C R : Mem 64 → Prop} {m : Mem 64}
    (h : (B2 ⋆ C ⋆ (B1 ⋆ A ⋆ R)) m) : (A ⋆ (B1 ⋆ B2) ⋆ C ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem ia_sep_unpack_split2 {B1 B2 D S R : Mem 64 → Prop} {m : Mem 64}
    (h : ((B1 ⋆ B2) ⋆ D ⋆ S ⋆ R) m) : (D ⋆ B2 ⋆ (B1 ⋆ S ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem ia_sep_unpack_rejoin2 {B1 B2 D S R : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ B2 ⋆ (B1 ⋆ S ⋆ R)) m) : ((B1 ⋆ B2) ⋆ D ⋆ S ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem ia_sep_neg_rejoin2 {A B1 B2 C R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ B2 ⋆ (B1 ⋆ A ⋆ R)) m) : (A ⋆ (B1 ⋆ B2) ⋆ C ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem ia_sep_u0_re2 {c8 c9 Rh P A B O R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ A ⋆ c8 ⋆ (c9 ⋆ Rh ⋆ B ⋆ O ⋆ R)) m) :
    ((c8 ⋆ c9 ⋆ Rh) ⋆ P ⋆ A ⋆ B ⋆ O ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem ia_sep_u1_2 {c8 c9 Rh P A B O R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ A ⋆ c8 ⋆ (c9 ⋆ Rh ⋆ B ⋆ O ⋆ R)) m) :
    (P ⋆ B ⋆ c9 ⋆ (c8 ⋆ Rh ⋆ A ⋆ O ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem ia_sep_u1_re2 {c8 c9 Rh P A B O R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ B ⋆ c9 ⋆ (c8 ⋆ Rh ⋆ A ⋆ O ⋆ R)) m) :
    ((c8 ⋆ c9 ⋆ Rh) ⋆ P ⋆ A ⋆ B ⋆ O ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem ia_sep_u1_c8 {c8 c9 Rh P A B O R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ B ⋆ c9 ⋆ (c8 ⋆ Rh ⋆ A ⋆ O ⋆ R)) m) :
    (c8 ⋆ (P ⋆ B ⋆ c9 ⋆ Rh ⋆ A ⋆ O ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem ia_sep_u1_c9 {c8 c9 Rh P A B O R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ B ⋆ c9 ⋆ (c8 ⋆ Rh ⋆ A ⋆ O ⋆ R)) m) :
    (c9 ⋆ (P ⋆ B ⋆ c8 ⋆ Rh ⋆ A ⋆ O ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem ia_sep_op3_re2 {H P A B O R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ O ⋆ (H ⋆ P ⋆ R)) m) : (H ⋆ P ⋆ A ⋆ B ⋆ O ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem ia_sep_op3_swap_re2 {H P A B O R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ A ⋆ O ⋆ (H ⋆ P ⋆ R)) m) : (H ⋆ P ⋆ A ⋆ B ⋆ O ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem ia_sep6_1 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem bn_pack_alloc_post {bnPool bnOut : List (BitVec 64)}
    {btop sign n : BitVec 64} {nlimbs unit : Nat}
    (hbpL : bnPool.length = 4 * unit) (hboL : bnOut.length = unit)
    (hnl : nlimbs ≤ unit) (hu58 : 2048 + 16 * unit < 2 ^ 58)
    (hsign : sign = 0#64 ∨ sign = 1#64)
    (hnEq : n.toNat = trimLenLoop bnOut nlimbs) (hnPos : 1 ≤ n.toNat)
    (hbtop1 : 1 ≤ btop.toNat) (hfit : btop.toNat + 1 + n.toNat ≤ 4 * unit) :
    let hdrW := (n <<< 1) ||| (sign &&& 1#64)
    let bnPool1 := bnPool.set btop.toNat hdrW
    let bnPool' := bnPool1.take (btop.toNat + 1) ++
      (bnOut.take n.toNat ++ (bnPool1.drop (btop.toNat + 1)).drop n.toNat)
    let r := btop <<< 1
    bnPool'.length = 4 * unit ∧
    bnPool'.take btop.toNat = bnPool.take btop.toNat ∧
    r ≠ 0#64 ∧
    CoefValid bnPool' (btop.toNat + 1 + n.toNat) r ∧
    coefVal bnPool' r =
      if sign = 1#64 then -(limbsVal (bnOut.take nlimbs) : Int)
      else (limbsVal (bnOut.take nlimbs) : Int) := by
  intro hdrW bnPool1 bnPool' r
  have hbp1L : bnPool1.length = 4 * unit := by simp [bnPool1, hbpL]
  have hbp'L : bnPool'.length = 4 * unit := by
    simp only [bnPool', List.length_append, List.length_take, List.length_drop, hbp1L, hboL]
    have := trimLenLoop_le bnOut nlimbs; omega
  have hpref : bnPool'.take btop.toNat = bnPool.take btop.toNat := by
    dsimp only [bnPool']
    rw [List.take_append_of_le_length (by simp [hbp1L]; omega),
      List.take_take, Nat.min_eq_left (by omega)]
    exact bv64_take_set_ge bnPool btop.toNat btop.toNat hdrW (Nat.le_refl _)
  have hrNe0 : r ≠ 0#64 := by
    intro hz
    have h := congrArg BitVec.toNat hz
    simp only [r, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at h
    rw [Nat.mod_eq_of_lt (by omega)] at h
    change btop.toNat * 2 = 0 at h; omega
  have hrEven : (r &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl]
    change r.toNat &&& (2 ^ 1 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    simp only [r, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hrOff : (r >>> 1).toNat = btop.toNat := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp only [r, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hhdrGet : bnPool'.getD btop.toNat 0#64 = hdrW := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
        (by omega : btop.toNat < bnPool'.length),
      Option.getD_some]
    dsimp only [bnPool']
    rw [List.getElem_append_left (by simp [hbp1L]; omega), List.getElem_take]
    exact List.getElem_set_self (by rw [List.length_set, hbpL]; omega)
  have hhdrN : (hdrW >>> 1).toNat = n.toNat := by
    have hnLt : n.toNat < 2 ^ 58 := by have := trimLenLoop_le bnOut nlimbs; omega
    have hn1 : (n <<< 1).toNat = n.toNat * 2 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    have hand0 : ((n <<< 1) &&& (sign &&& 1#64)) = 0#64 := by
      rcases hsign with rfl | rfl
      · simp
      · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and]
        change (n <<< 1).toNat &&& (2 ^ 1 - 1) = 0
        rw [Nat.and_two_pow_sub_one_eq_mod, hn1]; omega
    have hadd := (BitVec.add_eq_or_of_and_eq_zero (x := n <<< 1) (y := sign &&& 1#64) hand0).symm
    have hhdrNat : hdrW.toNat = n.toNat * 2 + (sign &&& 1#64).toNat := by
      dsimp only [hdrW]; rw [hadd, BitVec.toNat_add, hn1]
      rcases hsign with rfl | rfl
      · rw [show (0#64 &&& 1#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega)]
      · rw [show (1#64 &&& 1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hhdrNat]
    rcases hsign with rfl | rfl
    · rw [show (0#64 &&& 1#64 : BitVec 64).toNat = 0 from rfl]; omega
    · rw [show (1#64 &&& 1#64 : BitVec 64).toNat = 1 from rfl]; omega
  have hhdrS : (hdrW &&& 1#64) = sign := by
    apply BitVec.eq_of_getLsbD_eq; intro j
    dsimp only [hdrW]; simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases j with
    | zero =>
      rcases hsign with rfl | rfl <;> simp
    | succ k =>
      rcases hsign with rfl | rfl <;> simp
  have hlimbsEq : (bnPool'.drop (btop.toNat + 1)).take n.toNat = bnOut.take n.toNat := by
    dsimp only [bnPool']
    have htkL : (bnPool1.take (btop.toNat + 1)).length = btop.toNat + 1 := by
      rw [List.length_take, hbp1L]; omega
    rw [List.drop_left' htkL, List.take_left' (by
        rw [List.length_take, hboL];
        have := trimLenLoop_le bnOut nlimbs; omega)]
  have htopNz : bnPool'.getD (btop.toNat + n.toNat) 0#64 ≠ 0#64 := by
    have hnz := trimLenLoop_nonzero bnOut nlimbs (by omega)
    rw [← hnEq] at hnz
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : btop.toNat + n.toNat < bnPool'.length), Option.getD_some]
    have hget : bnPool'[btop.toNat + n.toNat]'(by omega) =
        ((bnPool'.drop (btop.toNat + 1)).take n.toNat)[n.toNat - 1]'(by
            rw [hlimbsEq,
            List.length_take, hboL]; have := trimLenLoop_le bnOut nlimbs; omega) := by
      simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
    rw [hget]
    simp only [hlimbsEq, List.getElem_take]
    have hltOut : n.toNat - 1 < bnOut.length := by have := trimLenLoop_le bnOut nlimbs; omega
    simpa [getElem!_pos bnOut (n.toNat - 1) hltOut] using hnz
  refine ⟨hbp'L, hpref, hrNe0, Or.inr ⟨hrEven, hrNe0, ?_, by omega, ?_, ?_, ?_⟩, ?_⟩
  · rw [hrOff]; omega
  · change 1 ≤ ((bnPool'.getD (r >>> 1).toNat 0#64) >>> 1).toNat
    rw [hrOff, hhdrGet, hhdrN]; exact hnPos
  · change (r >>> 1).toNat + 1 + ((bnPool'.getD (r >>> 1).toNat 0#64) >>> 1).toNat ≤ _
    rw [hrOff, hhdrGet, hhdrN]; exact Nat.le_refl _
  · change bnPool'.getD ((r >>> 1).toNat + ((bnPool'.getD (r >>> 1).toNat 0#64) >>> 1).toNat) 0#64 ≠
        0#64
    rw [hrOff, hhdrGet, hhdrN]; exact htopNz
  · unfold coefVal
    simp only [hrEven, show (0#64 : BitVec 64) ≠ 1#64 from by decide, ↓reduceIte,
      hrOff, hhdrGet, hhdrN, hlimbsEq, hhdrS]
    rw [hnEq, limbsVal_trimLenLoop bnOut nlimbs (by omega)]

private theorem ia_sep4_1_back {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ R) m := sep_cast h (by ac_rfl)

private theorem ia_sep3_2 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ R) m) : (B ⋆ (A ⋆ C ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem ia_sep3_2_back {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ R) m := sep_cast h (by ac_rfl)

private theorem ia_sep3_3 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ R) m) : (C ⋆ (A ⋆ B ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem ia_sep3_3_back {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ B ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ R) m := sep_cast h (by ac_rfl)

/-- `crp_bn_pack` satisfies `intBnPackSpec`. -/
public theorem crp_bn_pack_wp (Γ : Env)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec) :
    ∀ xs m Q X, intBnPackSpec xs m Q X → Func.wp Γ crp_bn_pack_body xs m Q X := by
  intro xs mem Q X hspec
  rcases xs with ⟨work, unit, sign, nlimbs, ⟨⟩⟩
  rcases hspec with ⟨hdr, pool, tm, tc, tmpM, tmpC, ix, ix2, bnPool, bnA, bnB, bnOut, R, hs⟩
  rcases hs with ⟨hm, hsign, hnl, hbtop1, hbtopLe, hQ⟩
  have hspP := intWorkMem_split_bnPack hm; clear hm
  have hhL := hspP.1; have hbpL := hspP.2.1; have hboL := hspP.2.2.1
  have hu64 := hspP.2.2.2.1; have hu58 := hspP.2.2.2.2.1
  rcases hspP.2.2.2.2.2 with ⟨Rrest, hsep, hre⟩; clear hspP
  have hmemOrig := hre hdr bnPool bnOut mem hhL hbpL hboL hsep
  unfold Func.wp crp_bn_pack_body; dsimp only [op1, op2]
  refine wp_ptr_unit_init (wp_ptr_unit_init (call_step hTrim (intPtrBnOut work unit, nlimbs, ())
    ⟨bnOut, _, hboL ▸ hnl, ia_sep_pack_trim hsep, ?_⟩))
  have htnLe : trimLenLoop bnOut nlimbs.toNat ≤ nlimbs.toNat := trimLenLoop_le bnOut nlimbs.toNat
  have htnNat : (BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat)).toNat =
      trimLenLoop bnOut nlimbs.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlvEq : limbsVal (bnOut.take (trimLenLoop bnOut nlimbs.toNat)) =
      limbsVal (bnOut.take nlimbs.toNat) :=
    limbsVal_trimLenLoop bnOut nlimbs.toNat (by omega)
  refine wp_jnz_eq (fun hc => ?_) fun hc => ?_
  · -- n == 0: return 1
    rw [wp_ret]
    dsimp only [Arg.val] at hc
    have htn0 : trimLenLoop bnOut nlimbs.toNat = 0 := by
      have := congrArg BitVec.toNat hc; rw [htnNat] at this; exact this
    have hlv0 : limbsVal (bnOut.take nlimbs.toNat) = 0 := by
      rw [← hlvEq, htn0]; rfl
    refine hQ 1#64 hdr bnPool mem hmemOrig (fun _ _ => rfl)
      ⟨Nat.le_refl _, hbtopLe, rfl⟩ fun _ => ⟨Or.inl rfl, ?_⟩
    rw [coefVal_one, hlv0]; rcases hsign with rfl | rfl <;> rfl
  · -- n != 0: join after `if (n == 1) { ... }`
    dsimp only [Arg.val] at hc
    have htnPos : 1 ≤ trimLenLoop bnOut nlimbs.toNat := by
      cases htn : trimLenLoop bnOut nlimbs.toNat with
      | zero => exact absurd (BitVec.eq_of_toNat_eq (by rw [htnNat, htn]; rfl)) hc
      | succ _ => omega
    refine wp_join_group (ts := []) (fun _ mJ => mJ = mem) ?_ ?_
    · -- Join body: allocate in `bn_pool`
      intro _ _ mJ hmJ; cases hmJ; dsimp only [Blocks.get_here]
      have hh7 : 7 < hdr.length := hhL ▸ by decide
      refine wp_mul_add (wp_load_array64 (i := 7) (addr_mul8_imm work 7) hh7
        (ia_sep4_1 hsep) ?_)
      refine wp_step_mul_i64 (wp_jnz_uge (fun _ => ?_) fun _ => ?_)
      · rw [wp_ret]
        exact hQ 0#64 hdr bnPool mem hmemOrig (fun _ _ => rfl)
          ⟨Nat.le_refl _, hbtopLe, rfl⟩ (fun h => absurd rfl h)
      · refine wp_step_sub_i64 (wp_step_sub_i64 (wp_jnz_ugt (fun _ => ?_) fun hLeRem => ?_))
        · rw [wp_ret]
          exact hQ 0#64 hdr bnPool mem hmemOrig (fun _ _ => rfl)
            ⟨Nat.le_refl _, hbtopLe, rfl⟩ (fun h => absurd rfl h)
        · dsimp only [Arg.val] at hLeRem
          change (hdr[7]'hh7).toNat ≤
            (4#64 * unit - 1#64 -
              BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat)).toNat at hLeRem
          have hb4 : (4#64 * unit).toNat = 4 * unit.toNat := by
            rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have h7 : hdr[7]'hh7 = hdr.getD 7 0#64 := bv64_getElem_getD0 hdr hh7 rfl
          have hremNat :
              (4#64 * unit - 1#64 - BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat)).toNat =
                4 * unit.toNat - 1 - trimLenLoop bnOut nlimbs.toNat := by
            have h1 : (4#64 * unit - 1#64).toNat = 4 * unit.toNat - 1 := by
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                  rw [hb4, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega)),
                hb4, show (1#64 : BitVec 64).toNat = 1 from rfl]
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h1, htnNat]; omega)),
              h1, htnNat]
          have hfit : (hdr.getD 7 0#64).toNat + 1 + trimLenLoop bnOut nlimbs.toNat ≤
              4 * unit.toNat := by
            rw [← h7]; rw [hremNat] at hLeRem; omega
          have hbtopLt : (hdr[7]'hh7).toNat < bnPool.length := by
            rw [h7, hbpL]; omega
          refine wp_mul_add (wp_step_shl1_i64 (wp_step_and1_i64 (wp_step_or_i64
            (wp_store_array64 (addr_mul8_var (intPtrBnPool work unit) _) hbtopLt
              (ia_sep4_2 hsep) fun m1 hm1 => ?_))))
          dsimp only [Arg.val] at hm1
          have hbnP1L :
              (bnPool.set (hdr[7]'hh7).toNat
                ((BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat) <<< 1) |||
                  (sign &&& 1#64))).length = 4 * unit.toNat := by
            rw [List.length_set, hbpL]
          have hsp1 := array64_split (intPtrBnPool work unit)
            (bnPool.set (hdr[7]'hh7).toNat
              ((BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat) <<< 1) ||| (sign &&& 1#64)))
            ((hdr.getD 7 0#64).toNat + 1) (by rw [hbnP1L]; omega) (by rw [hbnP1L]; omega)
          have hptr1 : intPtrBnPool work unit + (hdr[7]'hh7) * 8#64 + 1#64 * 8#64 =
              intPtrBnPool work unit + BitVec.ofNat 64 (8 * ((hdr.getD 7 0#64).toNat + 1)) := by
            rw [h7]; exact ptr_step_succ8 _ _ (by omega)
          rw [h7] at hm1 hsp1
          have hcopyM : (array64 (intPtrBnPool work unit + (hdr[7]'hh7) * 8#64 + 1#64 * 8#64)
                ((bnPool.set (hdr.getD 7 0#64).toNat
                  ((BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat) <<< 1) |||
                    (sign &&& 1#64))).drop ((hdr.getD 7 0#64).toNat + 1)) ⋆
              array64 (intPtrBnOut work unit) bnOut ⋆
              (array64 (intPtrBnPool work unit)
                ((bnPool.set (hdr.getD 7 0#64).toNat
                  ((BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat) <<< 1) |||
                    (sign &&& 1#64))).take ((hdr.getD 7 0#64).toNat + 1)) ⋆
               array64 work hdr ⋆ Rrest)) m1 := by
            rw [hptr1]; rw [hsp1] at hm1; exact ia_sep_pack_split2 hm1
          refine wp_mul_add (wp_mul_add (call_step hCopy
            (intPtrBnPool work unit + (hdr[7]'hh7) * 8#64 + 1#64 * 8#64,
             intPtrBnOut work unit,
             BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat), ())
            ⟨_, bnOut, _, ?_, ?_, hcopyM, fun m2 hm2 => ?_⟩))
          · rw [List.length_drop, List.length_set, hbpL, htnNat]; omega
          · rw [hboL, htnNat]; omega
          · dsimp only
            have hbp'Eq :
                array64 (intPtrBnPool work unit)
                  ((bnPool.set (hdr.getD 7 0#64).toNat
                    ((BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat) <<< 1) |||
                      (sign &&& 1#64))).take ((hdr.getD 7 0#64).toNat + 1) ++
                   (bnOut.take (BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat)).toNat ++
                    ((bnPool.set (hdr.getD 7 0#64).toNat
                      ((BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat) <<< 1) |||
                        (sign &&& 1#64))).drop ((hdr.getD 7 0#64).toNat + 1)).drop
                      (BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat)).toNat)) =
                (array64 (intPtrBnPool work unit)
                  ((bnPool.set (hdr.getD 7 0#64).toNat
                    ((BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat) <<< 1) |||
                      (sign &&& 1#64))).take ((hdr.getD 7 0#64).toNat + 1)) ⋆
                 array64 (intPtrBnPool work unit + (hdr[7]'hh7) * 8#64 + 1#64 * 8#64)
                  (bnOut.take (BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat)).toNat ++
                    ((bnPool.set (hdr.getD 7 0#64).toNat
                      ((BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat) <<< 1) |||
                        (sign &&& 1#64))).drop ((hdr.getD 7 0#64).toNat + 1)).drop
                      (BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat)).toNat)) := by
              have htkL :
                  ((bnPool.set (hdr.getD 7 0#64).toNat
                    ((BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat) <<< 1) |||
                      (sign &&& 1#64))).take ((hdr.getD 7 0#64).toNat + 1)).length =
                    (hdr.getD 7 0#64).toNat + 1 := by
                rw [List.length_take, List.length_set, hbpL]; omega
              have hsp' := array64_split (intPtrBnPool work unit)
                ((bnPool.set (hdr.getD 7 0#64).toNat
                  ((BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat) <<< 1) |||
                    (sign &&& 1#64))).take ((hdr.getD 7 0#64).toNat + 1) ++
                 (bnOut.take (BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat)).toNat ++
                  ((bnPool.set (hdr.getD 7 0#64).toNat
                    ((BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat) <<< 1) |||
                      (sign &&& 1#64))).drop ((hdr.getD 7 0#64).toNat + 1)).drop
                    (BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat)).toNat))
                ((hdr.getD 7 0#64).toNat + 1)
                (by rw [List.length_append, htkL]; omega)
                (by rw [List.length_append, htkL, List.length_append, List.length_take,
                      List.length_drop, List.length_drop, List.length_set, hbpL, hboL, htnNat]
                    omega)
              rw [hptr1, hsp', List.take_left' htkL, List.drop_left' htkL]
            have hm2' := ia_sep_pack_rejoin2 hm2
            rw [← hbp'Eq] at hm2'
            refine wp_mul_add (wp_step_add_i64 (wp_step_add_i64
              (wp_store_array64 (i := 7) (addr_mul8_imm work 7) hh7
                (ia_sep4_1 hm2') fun m3 hm3 => ?_)))
            refine wp_step_shl1_i64 ?_; rw [wp_ret]
            dsimp only [Arg.val] at hm3 ⊢
            change (array64 work
                (hdr.set 7 (hdr[7]'hh7 + 1#64 +
                  BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat))) ⋆ _) m3 at hm3
            have hpost := bn_pack_alloc_post
              (n := BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat))
              hbpL hboL hnl hu58 hsign htnNat
              (htnNat.symm ▸ htnPos) hbtop1 (htnNat.symm ▸ hfit)
            dsimp only at hpost
            have hh'L : (hdr.set 7 (hdr[7]'hh7 + 1#64 +
                BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat))).length = 2048 := by
              rw [List.length_set, hhL]
            have hh'7 : ((hdr.set 7 (hdr[7]'hh7 + 1#64 +
                BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat))).getD 7 0#64).toNat =
                (hdr.getD 7 0#64).toNat + 1 + trimLenLoop bnOut nlimbs.toNat := by
              rw [bv64_getD_set_self _ _ _ (by omega), h7,
                bv64_add3_toNat (hdr.getD 7 0#64) 1#64 _ (by
                  rw [show (1#64 : BitVec 64).toNat = 1 from rfl, htnNat]; omega),
                show (1#64 : BitVec 64).toNat = 1 from rfl, htnNat]
            have hh'7' : ((hdr.set 7 (hdr[7]'hh7 + 1#64 +
                BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat))).getD 7 0#64).toNat =
                (hdr.getD 7 0#64).toNat + 1 +
                  (BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat)).toNat :=
              hh'7.trans (by rw [htnNat])
            rw [h7]
            refine hQ ((hdr.getD 7 0#64) <<< 1) _ _ m3
              (hre _ _ bnOut m3 hh'L hpost.1 hboL (ia_sep4_1_back hm3))
              (fun j hj => by rw [bv64_getD_set_ne _ _ _ _ (by omega)])
              ⟨by rw [hh'7]; omega, by rw [hh'7]; omega, hpost.2.1⟩
              fun _ => ⟨by rw [hh'7']; exact hpost.2.2.2.1, hpost.2.2.2.2⟩
    · -- `if (n == 1) { ... }` body
      intro J hJ
      refine wp_jnz_eq (fun hc1 => ?_) fun _ => by rw [wp_jump]; exact hJ () mem rfl
      dsimp only [Arg.val] at hc1
      have htn1 : trimLenLoop bnOut nlimbs.toNat = 1 := by
        have := congrArg BitVec.toNat hc1; rw [htnNat] at this; exact this
      have hbo0 : 0 < bnOut.length := by omega
      have hlv1 : limbsVal (bnOut.take nlimbs.toNat) = (bnOut[0]'hbo0).toNat := by
        rw [← hlvEq, htn1, show (1 : Nat) = 0 + 1 from rfl,
          limbsVal_take_succ hbo0]; simp
      refine wp_mul_add (wp_load_array64 (i := 0) (addr_mul8_imm _ 0) hbo0
        (ia_sep4_3 hsep) ?_)
      refine wp_join_group (ts := []) (fun _ mS => mS = mem) ?_ ?_
      · intro _ _ mS hmS; cases hmS; dsimp only [Blocks.get_here]; rw [wp_jump]; exact hJ () mem rfl
      · intro S hS
        refine wp_jnz_eq (fun hsign0 => ?_) fun hsignNe0 => ?_
        · -- sign == 0
          dsimp only [Arg.val] at hsign0
          refine wp_jnz_ult (fun hvLt' => ?_) fun _ => by rw [wp_jump]; exact hS () mem rfl
          refine wp_step_shl1_i64 (wp_step_or1_i64 ?_); rw [wp_ret]
          dsimp only [Arg.val] at hvLt' ⊢
          have hvLt : (bnOut[0]'hbo0).toNat < 2 ^ 62 := hvLt'
          refine hQ _ hdr bnPool mem hmemOrig (fun _ _ => rfl)
            ⟨Nat.le_refl _, hbtopLe, rfl⟩ fun _ => ?_
          have hsmall := coefVal_small_tag bnPool (hdr.getD 7 0#64).toNat
            ((bnOut[0]'hbo0).toNat : Int) (by omega) (by omega)
          rw [bv64_ofInt_eq_u64_of_nonneg _ hvLt] at hsmall
          refine ⟨hsmall.1, ?_⟩
          rw [hsign0, hlv1]
          split
          · rename_i he; exact absurd he (by decide)
          · exact hsmall.2
        · -- sign != 0 (so sign == 1)
          dsimp only [Arg.val] at hsignNe0
          have hsign1 : sign = 1#64 := by
            rcases hsign with h0 | h1; exact absurd h0 hsignNe0; exact h1
          refine wp_jnz_ule (fun hvLe' => ?_) fun _ => by rw [wp_jump]; exact hS () mem rfl
          refine wp_step_sub_i64 (wp_step_shl1_i64 (wp_step_or1_i64 ?_)); rw [wp_ret]
          dsimp only [Arg.val] at hvLe' ⊢
          have hvLe : (bnOut[0]'hbo0).toNat ≤ 2 ^ 62 := hvLe'
          refine hQ _ hdr bnPool mem hmemOrig (fun _ _ => rfl)
            ⟨Nat.le_refl _, hbtopLe, rfl⟩ fun _ => ?_
          have hsmall := coefVal_small_tag bnPool (hdr.getD 7 0#64).toNat
            (-((bnOut[0]'hbo0).toNat : Int)) (by omega) (by omega)
          rw [bv64_ofInt_neg_eq_zero_sub _ hvLe] at hsmall
          refine ⟨hsmall.1, ?_⟩
          rw [hsign1]; simp only [↓reduceIte, hlv1]
          exact hsmall.2

/-- `crp_bn_unpack` satisfies `intBnUnpackSpec`. -/
public theorem crp_bn_unpack_wp (Γ : Env) (hCopy : Γ.Has "bn_copy" bnCopySpec) :
    ∀ xs m Q X, intBnUnpackSpec xs m Q X → Func.wp Γ crp_bn_unpack_body xs m Q X := by
  intro xs mem Q X hspec
  rcases xs with ⟨bnPoolPtr, c, dst, cap, signOut, ⟨⟩⟩
  rcases hspec with ⟨bnPool, dstXs, btop, sOld, R, hs⟩
  rcases hs with ⟨hm, hbp59, hdst59, hcapLe, hcv, hQ⟩
  unfold Func.wp crp_bn_unpack_body; dsimp only [op1, op2]
  refine wp_step_and1_i64 (wp_jnz_ne (fun hodd => ?_) fun hcEven => ?_)
  · -- Small tagged `i63`
    dsimp only [Arg.val] at hodd
    have hc1 : (c &&& 1#64) = 1#64 := by
      rcases bv64_and1_eq_zero_or_one c with h0 | h1; exact absurd h0 hodd; exact h1
    refine wp_step_ashr1_i64 (wp_step_sext0_64
      (wp_jnz_eq (fun hsv0' => ?_) fun hsvNe0' => ?_))
    · -- sv == 0
      refine wp_store_cell64 (ia_sep3_3 hm) fun m1 hm1 => ?_
      rw [wp_ret]; dsimp only [Arg.val] at hsv0' hm1
      have hsv0 : (c.sshiftRight 1).toInt = 0 := by rw [hsv0']; rfl
      refine hQ 0#64 dstXs 0#64 m1 rfl (ia_sep3_3_back hm1) fun _ =>
        ⟨by simp, Or.inl rfl, ?_⟩
      simp only [show (0#64 : BitVec 64) ≠ 1#64 from by decide, ↓reduceIte,
        show (0#64 : BitVec 64).toNat = 0 from rfl, limbsVal_take_zero]
      unfold coefVal; simp only [hc1, ↓reduceIte, hsv0]; rfl
    · -- sv != 0
      dsimp only [Arg.val] at hsvNe0'
      refine wp_jnz_ult (fun _ => ?_) fun hcapGe1 => ?_
      · rw [wp_ret]
        exact hQ 0xFFFFFFFFFFFFFFFF#64 dstXs sOld mem rfl hm (fun h => absurd rfl h)
      · dsimp only [Arg.val] at hcapGe1
        have hcap1 : 1 ≤ cap.toNat := hcapGe1
        have hdst0 : 0 < dstXs.length := by omega
        refine wp_step_sext0_64 (wp_jnz_sgt (fun hpos' => ?_) fun hle0' => ?_)
        · -- sv > 0
          refine wp_store_cell64 (ia_sep3_3 hm) fun m1 hm1 => ?_
          refine wp_mul_add (wp_store_array64 (i := 0) (addr_mul8_imm dst 0) hdst0
            (ia_sep3_2 (ia_sep3_3_back hm1)) fun m2 hm2 => ?_)
          rw [wp_ret]; dsimp only [Arg.val] at hpos' hm2
          have hpos : 0 < (c.sshiftRight 1).toInt := hpos'
          have hrg := bv64_toInt_small_range c
          have htoNat : ((c.sshiftRight 1).toNat : Int) = (c.sshiftRight 1).toInt := by
            have hmsb : (c.sshiftRight 1).msb = false := by
              rw [BitVec.msb_eq_decide]; simp only [decide_eq_false_iff_not]
              have h1 := BitVec.toInt_eq_msb_cond (c.sshiftRight 1)
              cases hm0 : (c.sshiftRight 1).msb
              · rw [BitVec.msb_eq_decide] at hm0; simp at hm0; omega
              · rw [hm0] at h1; simp only [↓reduceIte] at h1; omega
            rw [BitVec.toInt_eq_msb_cond, hmsb]; simp
          refine hQ 1#64 _ 0#64 m2 (by rw [List.length_set]) (ia_sep3_2_back hm2) fun _ =>
            ⟨hcap1, Or.inl rfl, ?_⟩
          simp only [show (0#64 : BitVec 64) ≠ 1#64 from by decide, ↓reduceIte,
            show (1#64 : BitVec 64).toNat = 1 from rfl]
          rw [show (1 : Nat) = 0 + 1 from rfl,
            limbsVal_take_succ (by rw [List.length_set]; exact hdst0),
            limbsVal_take_zero, List.getElem_set_self (by rw [List.length_set]; exact hdst0)]
          unfold coefVal; simp only [hc1, ↓reduceIte, Nat.mul_zero, Nat.pow_zero, Nat.one_mul,
            Nat.zero_add]; exact htoNat
        · -- sv < 0
          refine wp_store_cell64 (ia_sep3_3 hm) fun m1 hm1 => ?_
          refine wp_mul_add (wp_step_sub_i64 (wp_store_array64 (i := 0)
            (addr_mul8_imm dst 0) hdst0 (ia_sep3_2 (ia_sep3_3_back hm1)) fun m2 hm2 => ?_))
          rw [wp_ret]; dsimp only [Arg.val] at hle0' hm2
          have hne : (c.sshiftRight 1).toInt ≠ 0 := fun hz =>
            hsvNe0' (BitVec.eq_of_toInt_eq (by rw [hz]; rfl))
          have hneg : (c.sshiftRight 1).toInt < 0 := by
            change (c.sshiftRight 1).toInt ≤ 0 at hle0'; omega
          have hrg := bv64_toInt_small_range c
          have hlt64 := (c.sshiftRight 1).isLt
          have hnegNat : ((0#64 - c.sshiftRight 1).toNat : Int) = -(c.sshiftRight 1).toInt := by
            have hmsb : (c.sshiftRight 1).msb = true := by
              cases hm0 : (c.sshiftRight 1).msb
              · have h1 := BitVec.toInt_eq_msb_cond (c.sshiftRight 1)
                rw [hm0] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1; omega
              · rfl
            have htoInt : (c.sshiftRight 1).toInt = ((c.sshiftRight 1).toNat : Int) - 2 ^ 64 := by
              rw [BitVec.toInt_eq_msb_cond, hmsb]; simp
            rw [BitVec.toNat_sub, show (0#64 : BitVec 64).toNat = 0 from rfl]; omega
          refine hQ 1#64 _ 1#64 m2 (by rw [List.length_set]) (ia_sep3_2_back hm2) fun _ =>
            ⟨hcap1, Or.inr rfl, ?_⟩
          simp only [↓reduceIte, show (1#64 : BitVec 64).toNat = 1 from rfl]
          rw [show (1 : Nat) = 0 + 1 from rfl,
            limbsVal_take_succ (by rw [List.length_set]; exact hdst0),
            limbsVal_take_zero, List.getElem_set_self (by rw [List.length_set]; exact hdst0)]
          unfold coefVal; simp only [hc1, ↓reduceIte, Nat.mul_zero, Nat.pow_zero, Nat.one_mul,
            Nat.zero_add]
          change -((0#64 - c.sshiftRight 1).toNat : Int) = (c.sshiftRight 1).toInt
          rw [hnegNat]; omega
  · -- BigNum handle `(c &&& 1) = 0`
    dsimp only [Arg.val] at hcEven
    change (c &&& 1#64) = 0#64 at hcEven
    rcases hcv with hsm | ⟨_, hcNe0, hoff, hbl, hn1, hend, _⟩
    · rw [hcEven] at hsm; exact absurd hsm (by decide)
    have hoffLt : (c >>> 1).toNat < bnPool.length := by omega
    refine wp_step_lshr1_i64 (wp_mul_add (wp_load_array64
      (addr_mul8_var bnPoolPtr _) hoffLt (ia_sep4_1 hm) ?_))
    refine wp_step_lshr1_i64 (wp_jnz_ugt (fun _ => ?_) fun hnLeCap' => ?_)
    · rw [wp_ret]
      exact hQ 0xFFFFFFFFFFFFFFFF#64 dstXs sOld mem rfl hm (fun h => absurd rfl h)
    · dsimp only [Arg.val] at hnLeCap'
      have hhdrEq : bnPool[(c >>> 1).toNat]'hoffLt = bnPool.getD (c >>> 1).toNat 0#64 :=
        bv64_getElem_getD0 bnPool hoffLt rfl
      refine wp_step_and1_i64 (wp_store_cell64 (ia_sep3_3 hm) fun m1 hm1 => ?_)
      dsimp only [Arg.val] at hm1
      have hm1' := ia_sep3_3_back hm1
      have hsp := array64_split bnPoolPtr bnPool ((c >>> 1).toNat + 1) (by omega) (by omega)
      have hptr := ptr_step_succ8 bnPoolPtr (c >>> 1) (by omega)
      have hcpM : (array64 dst dstXs ⋆
          array64 (bnPoolPtr + (c >>> 1) * 8#64 + 1#64 * 8#64)
            (bnPool.drop ((c >>> 1).toNat + 1)) ⋆
          (array64 bnPoolPtr (bnPool.take ((c >>> 1).toNat + 1)) ⋆
            cell64 signOut ((bnPool[(c >>> 1).toNat]'hoffLt) &&& 1#64) ⋆ R)) m1 := by
        rw [hptr]; rw [hsp] at hm1'; exact ia_sep_unpack_split2 hm1'
      refine wp_mul_add (wp_mul_add (call_step hCopy
        (dst, bnPoolPtr + (c >>> 1) * 8#64 + 1#64 * 8#64,
         (bnPool[(c >>> 1).toNat]'hoffLt) >>> 1, ())
        ⟨dstXs, _, _, Nat.le_trans hnLeCap' hcapLe, ?_, hcpM,
         fun m2 hm2 => ?_⟩))
      · rw [List.length_drop, hhdrEq]; omega
      · dsimp only; rw [wp_ret]
        have htkLen :
            ((bnPool.drop ((c >>> 1).toNat + 1)).take
              ((bnPool[(c >>> 1).toNat]'hoffLt) >>> 1).toNat).length =
              ((bnPool[(c >>> 1).toNat]'hoffLt) >>> 1).toNat :=
          List.length_take_of_le (by rw [List.length_drop, hhdrEq]; omega)
        have hdst'L :
            ((bnPool.drop ((c >>> 1).toNat + 1)).take
              ((bnPool[(c >>> 1).toNat]'hoffLt) >>> 1).toNat ++
              dstXs.drop ((bnPool[(c >>> 1).toNat]'hoffLt) >>> 1).toNat).length =
              dstXs.length := by
          rw [List.length_append, htkLen, List.length_drop]; omega
        have htake :
            ((bnPool.drop ((c >>> 1).toNat + 1)).take
              ((bnPool[(c >>> 1).toNat]'hoffLt) >>> 1).toNat ++
              dstXs.drop ((bnPool[(c >>> 1).toNat]'hoffLt) >>> 1).toNat).take
              ((bnPool[(c >>> 1).toNat]'hoffLt) >>> 1).toNat =
              (bnPool.drop ((c >>> 1).toNat + 1)).take
                ((bnPool[(c >>> 1).toNat]'hoffLt) >>> 1).toNat :=
          List.take_left' htkLen
        have hm2' := ia_sep_unpack_rejoin2 hm2
        rw [hptr, ← hsp] at hm2'
        dsimp only [vals, Arg.val]
        refine hQ _ _ _ m2 hdst'L hm2' fun _ => ⟨hnLeCap', ?_, ?_⟩
        · rw [hhdrEq]; exact bv64_and1_eq_zero_or_one _
        · rw [htake, hhdrEq]; unfold coefVal
          simp only [hcEven, show (0#64 : BitVec 64) ≠ 1#64 from by decide, ↓reduceIte]

/-! ## 5. `crp_int_neg_wp`, `crp_int_add_wp`, `crp_int_mul_wp` -/

/-- `crp_int_neg` satisfies `intNegSpec`. -/
public theorem crp_int_neg_wp (Γ : Env)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hPack : Γ.Has "crp_bn_pack" intBnPackSpec) :
    ∀ xs m Q X, intNegSpec xs m Q X → Func.wp Γ crp_int_neg_body xs m Q X := by
  intro xs mem Q X hspec
  rcases xs with ⟨work, unit, a, ⟨⟩⟩
  rcases hspec with ⟨hdr, pool, tm, tc, tmpM, tmpC, ix, ix2, bnPool, bnA, bnB, bnOut, R, hs⟩
  rcases hs with ⟨hm, hbtop1, hbtopLe, hva, hQ⟩
  have hspP := intWorkMem_split_bnPack hm; clear hm
  have hhL := hspP.1; have hbpL := hspP.2.1; have hboL := hspP.2.2.1
  have hu64 := hspP.2.2.2.1; have hu58 := hspP.2.2.2.2.1
  rcases hspP.2.2.2.2.2 with ⟨Rrest, hsep, hre⟩; clear hspP
  have hmemOrig := hre hdr bnPool bnOut mem hhL hbpL hboL hsep
  unfold Func.wp crp_int_neg_body; dsimp only [op1, op2]
  refine wp_step_and1_i64 (wp_jnz_ne (fun hodd => ?_) fun haEven => ?_)
  · -- Small tagged `i63`
    dsimp only [Arg.val] at hodd
    have ha1 : (a &&& 1#64) = 1#64 := by
      rcases bv64_and1_eq_zero_or_one a with h0 | h1; exact absurd h0 hodd; exact h1
    have hrg := bv64_toInt_small_range a
    refine wp_step_ashr1_i64 (wp_step_neg_i64
      (wp_jnz_sgt (fun hgt' => ?_) fun hle' => ?_))
    · -- sa > -2^62: pure inline negation
      refine wp_step_sext0_64 (wp_step_sub_i64 (wp_step_shl1_i64 (wp_step_or1_i64 ?_)))
      rw [wp_ret]; dsimp only [Arg.val] at hgt' ⊢
      have hgt : -(2 ^ 62 : Int) < (a.sshiftRight 1).toInt := hgt'
      refine hQ _ hdr bnPool bnOut mem hmemOrig (fun _ _ => rfl)
        (Nat.le_refl _) hbtopLe rfl fun _ => ?_
      have hsmall := coefVal_small_tag bnPool (hdr.getD 7 0#64).toNat
        (-(a.sshiftRight 1).toInt) (by omega) (by omega)
      rw [bv64_neg_toInt_eq _ hgt hrg.2] at hsmall
      refine ⟨hsmall.1, ?_⟩
      unfold coefVal; simp only [ha1, ↓reduceIte]; exact hsmall.2
    · -- sa == -2^62: pack `+2^62`
      dsimp only [Arg.val] at hle'
      have hsaEq : (a.sshiftRight 1).toInt = -(2 ^ 62 : Int) := by
        change (a.sshiftRight 1).toInt ≤ -(2 ^ 62 : Int) at hle'; omega
      have hbo0 : 0 < bnOut.length := by omega
      refine wp_ptr_unit_init (wp_mul_add (wp_store_array64 (i := 0)
        (addr_mul8_imm _ 0) hbo0 (ia_sep4_3 hsep) fun m1 hm1 => ?_))
      dsimp only [Arg.val] at hm1
      have hbo1L : (bnOut.set 0 4611686018427387904#64).length = unit.toNat := by
        rw [List.length_set, hboL]
      have hwm1 := hre hdr bnPool _ m1 hhL hbpL hbo1L (ia_sep3_3_back hm1)
      refine call_step_ret hPack (work, unit, 0#64, 1#64, ())
        ⟨hdr, pool, tm, tc, tmpM, tmpC, ix, ix2, bnPool, bnA, bnB,
         _, R, hwm1, Or.inl rfl,
         by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega,
         hbtop1, hbtopLe,
         fun r hdr' bnPool' m2 hm2 hhdrEq hbpBnd hpackP => ?_⟩
      refine hQ r hdr' bnPool' _ m2 hm2 hhdrEq hbpBnd.1 hbpBnd.2.1 hbpBnd.2.2 fun hr => ?_
      obtain ⟨hcv', hval'⟩ := hpackP hr
      refine ⟨hcv', ?_⟩
      rw [hval', show (1#64 : BitVec 64).toNat = 1 from rfl]
      split
      · rename_i h; exact absurd h (by decide)
      · rw [show (1 : Nat) = 0 + 1 from rfl,
          limbsVal_take_succ (by rw [List.length_set]; exact hbo0),
          limbsVal_take_zero, List.getElem_set_self (by rw [List.length_set]; exact hbo0)]
        unfold coefVal; simp only [ha1, ↓reduceIte, hsaEq]; decide
  · -- BigNum `(a &&& 1) = 0`
    dsimp only [Arg.val] at haEven
    change (a &&& 1#64) = 0#64 at haEven
    rcases hva with hsm | ⟨_, haNe0, hoff, hbl, hn1, hend, _⟩
    · rw [haEven] at hsm; exact absurd hsm (by decide)
    have hoffLt : (a >>> 1).toNat < bnPool.length := by omega
    refine wp_ptr_unit_init (wp_ptr_unit_init (wp_step_lshr1_i64 (wp_mul_add
      (wp_load_array64 (addr_mul8_var (intPtrBnPool work unit) _) hoffLt (ia_sep4_2 hsep) ?_))))
    refine wp_step_lshr1_i64 (wp_jnz_ugt (fun _ => ?_) fun hnLeU' => ?_)
    · rw [wp_ret]
      exact hQ 0#64 hdr bnPool bnOut mem hmemOrig (fun _ _ => rfl)
        (Nat.le_refl _) hbtopLe rfl (fun h => absurd rfl h)
    · dsimp only [Arg.val] at hnLeU'
      have hhdrEq : bnPool[(a >>> 1).toNat]'hoffLt = bnPool.getD (a >>> 1).toNat 0#64 :=
        bv64_getElem_getD0 bnPool hoffLt rfl
      have hsp := array64_split (intPtrBnPool work unit) bnPool ((a >>> 1).toNat + 1)
        (by omega) (by omega)
      have hptr := ptr_step_succ8 (intPtrBnPool work unit) (a >>> 1) (by omega)
      have hcpM : (array64 (intPtrBnOut work unit) bnOut ⋆
          array64 (intPtrBnPool work unit + (a >>> 1) * 8#64 + 1#64 * 8#64)
            (bnPool.drop ((a >>> 1).toNat + 1)) ⋆
          (array64 (intPtrBnPool work unit) (bnPool.take ((a >>> 1).toNat + 1)) ⋆
            array64 work hdr ⋆ Rrest)) mem := by
        rw [hptr]; rw [hsp] at hsep; exact ia_sep_neg_split hsep
      refine wp_step_and1_i64 (wp_step_xor1_i64 (wp_mul_add (wp_mul_add (call_step hCopy
        (intPtrBnOut work unit, intPtrBnPool work unit + (a >>> 1) * 8#64 + 1#64 * 8#64,
         (bnPool[(a >>> 1).toNat]'hoffLt) >>> 1, ())
        ⟨bnOut, _, _, hboL ▸ hnLeU', ?_, hcpM, fun m1 hm1 => ?_⟩))))
      · rw [List.length_drop, hhdrEq]; omega
      · dsimp only
        have hleDrop :
            ((bnPool[(a >>> 1).toNat]'hoffLt) >>> 1).toNat ≤
              (bnPool.drop ((a >>> 1).toNat + 1)).length := by
          rw [List.length_drop, hbpL, hhdrEq]; omega
        have htkLen :
            ((bnPool.drop ((a >>> 1).toNat + 1)).take
              ((bnPool[(a >>> 1).toNat]'hoffLt) >>> 1).toNat).length =
              ((bnPool[(a >>> 1).toNat]'hoffLt) >>> 1).toNat :=
          List.length_take_of_le hleDrop
        have hbo1L :
            ((bnPool.drop ((a >>> 1).toNat + 1)).take
              ((bnPool[(a >>> 1).toNat]'hoffLt) >>> 1).toNat ++
              bnOut.drop ((bnPool[(a >>> 1).toNat]'hoffLt) >>> 1).toNat).length =
              unit.toNat := by
          rw [List.length_append, htkLen, List.length_drop, hboL]; omega
        have htake :
            ((bnPool.drop ((a >>> 1).toNat + 1)).take
              ((bnPool[(a >>> 1).toNat]'hoffLt) >>> 1).toNat ++
              bnOut.drop ((bnPool[(a >>> 1).toNat]'hoffLt) >>> 1).toNat).take
              ((bnPool[(a >>> 1).toNat]'hoffLt) >>> 1).toNat =
              (bnPool.drop ((a >>> 1).toNat + 1)).take
                ((bnPool[(a >>> 1).toNat]'hoffLt) >>> 1).toNat :=
          List.take_left' htkLen
        have hm1' := ia_sep_neg_rejoin2 hm1
        rw [hptr, ← hsp] at hm1'
        have hwm1 := hre hdr bnPool _ m1 hhL hbpL hbo1L hm1'
        have hsignXor :
            (((bnPool[(a >>> 1).toNat]'hoffLt) &&& 1#64) ^^^ 1#64) = 0#64 ∨
            (((bnPool[(a >>> 1).toNat]'hoffLt) &&& 1#64) ^^^ 1#64) = 1#64 := by
          rcases bv64_and1_eq_zero_or_one (bnPool[(a >>> 1).toNat]'hoffLt) with h0 | h1
          · right; rw [h0]; decide
          · left; rw [h1]; decide
        refine call_step_ret hPack
          (work, unit, ((bnPool[(a >>> 1).toNat]'hoffLt) &&& 1#64) ^^^ 1#64,
           (bnPool[(a >>> 1).toNat]'hoffLt) >>> 1, ())
          ⟨hdr, pool, tm, tc, tmpM, tmpC, ix, ix2, bnPool, bnA, bnB,
           _, R, hwm1, hsignXor, hnLeU', hbtop1, hbtopLe,
           fun r hdr' bnPool' m2 hm2 hhdr'Eq hbpBnd hpackP => ?_⟩
        refine hQ r hdr' bnPool' _ m2 hm2 hhdr'Eq hbpBnd.1 hbpBnd.2.1 hbpBnd.2.2 fun hr => ?_
        obtain ⟨hcv', hval'⟩ := hpackP hr
        refine ⟨hcv', ?_⟩
        rw [hval', htake, hhdrEq]
        unfold coefVal
        simp only [haEven, show (0#64 : BitVec 64) ≠ 1#64 from by decide, ↓reduceIte]
        rcases bv64_and1_eq_zero_or_one (bnPool.getD (a >>> 1).toNat 0#64) with h0 | h1
        · rw [h0, show (0#64 ^^^ 1#64 : BitVec 64) = 1#64 from rfl]
          simp only [↓reduceIte, show (0#64 : BitVec 64) ≠ 1#64 from by decide]
        · rw [h1, show (1#64 ^^^ 1#64 : BitVec 64) = 0#64 from rfl]
          simp only [↓reduceIte, show (0#64 : BitVec 64) ≠ 1#64 from by decide, Int.neg_neg]

private theorem int_hdr89_slots (hdr : List (BitVec 64)) (sa sb : BitVec 64)
    (hhL : hdr.length = 2048) :
    let h := (hdr.set 8 sa).set 9 sb
    h.length = 2048 ∧ h.getD 7 0#64 = hdr.getD 7 0#64 ∧
    (∀ j, j ≠ 8 → j ≠ 9 → h.getD j 0#64 = hdr.getD j 0#64) ∧
    h.getD 8 0#64 = sa ∧ h.getD 9 0#64 = sb := by
  intro h
  have hoth : ∀ j, j ≠ 8 → j ≠ 9 → h.getD j 0#64 = hdr.getD j 0#64 := fun j h8 h9 => by
    dsimp only [h]
    rw [bv64_getD_set_ne _ _ _ _ (Ne.symm h9), bv64_getD_set_ne _ _ _ _ (Ne.symm h8)]
  exact ⟨by simp [h, hhL], hoth 7 (by decide) (by decide), hoth,
    by dsimp only [h]
       rw [bv64_getD_set_ne _ _ _ _ (by decide), bv64_getD_set_self _ _ _ (by omega)],
    by dsimp only [h]; exact bv64_getD_set_self _ _ _ (by simp [hhL])⟩

/-- `crp_int_add` satisfies `intAddSpec`. -/
public theorem crp_int_add_wp (Γ : Env)
    (hUnpack : Γ.Has "crp_bn_unpack" intBnUnpackSpec)
    (hAdd : Γ.Has "bn_add" bnAddSpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hPack : Γ.Has "crp_bn_pack" intBnPackSpec) :
    ∀ xs m Q X, intAddSpec xs m Q X → Func.wp Γ crp_int_add_body xs m Q X := by
  intro xs mem Q X hspec
  rcases xs with ⟨work, unit, a, b, ⟨⟩⟩
  rcases hspec with ⟨hdr, pool, tm, tc, tmpM, tmpC, ix, ix2, bnPool, bnA, bnB, bnOut, R, hs⟩
  rcases hs with ⟨hm, hbtop1, hbtopLe, hva, hvb, hQ⟩
  unfold Func.wp crp_int_add_body; dsimp only [op1, op2]
  refine wp_join_group (ts := []) (fun _ mJ => mJ = mem) ?_ ?_
  · -- Slow BigNum path (after fast-path `if`)
    intro _ _ mJ hmJ; cases hmJ; dsimp only [Blocks.get_here]
    have hspO := intWorkMem_split_bnOps hm; clear hm
    have hhL := hspO.1; have hbpL := hspO.2.1; have hbaL := hspO.2.2.1
    have hbbL := hspO.2.2.2.1; have hboL := hspO.2.2.2.2.1
    have hu64 := hspO.2.2.2.2.2.1; have hu58 := hspO.2.2.2.2.2.2.1
    rcases hspO.2.2.2.2.2.2.2 with ⟨Rrest, hsep, hre⟩; clear hspO
    obtain ⟨Rhdr, hhdrEq, hhdrRe⟩ := hdr_split_cell89 (work := work) hhL
    have hsepU0 : (array64 (intPtrBnPool work unit) bnPool ⋆ array64 (intPtrBnA work unit) bnA ⋆
        cell64 (work + 64#64) (hdr.getD 8 0#64) ⋆
        (cell64 (work + 72#64) (hdr.getD 9 0#64) ⋆ Rhdr ⋆
          array64 (intPtrBnB work unit) bnB ⋆ array64 (intPtrBnOut work unit) bnOut ⋆
          Rrest)) mem := by
      rw [hhdrEq] at hsep; exact ia_sep_u0 hsep
    clear hsep
    refine wp_ptr_unit_init (wp_ptr_unit_init (wp_ptr_unit_init (wp_ptr_unit_init
      (wp_mul_add (call_step hUnpack
        (intPtrBnPool work unit, a, intPtrBnA work unit, unit, work + 64#64, ())
        ⟨bnPool, bnA, (hdr.getD 7 0#64).toNat, hdr.getD 8 0#64, _, hsepU0,
         by omega, by omega, by omega, hva,
         fun na bnA1 sa m1 hbnA1L hm1 hunpA => ?_⟩)))))
    clear hsepU0; dsimp only
    refine wp_jnz_eq (fun _ => ?_) fun hnaNe => ?_
    · rw [wp_ret]
      obtain ⟨hh1L, hh17, hh1Oth, _, _⟩ := int_hdr89_slots hdr sa (hdr.getD 9 0#64) hhL
      have hm1' : (array64 work ((hdr.set 8 sa).set 9 (hdr.getD 9 0#64)) ⋆
          array64 (intPtrBnPool work unit) bnPool ⋆ array64 (intPtrBnA work unit) bnA1 ⋆
          array64 (intPtrBnB work unit) bnB ⋆ array64 (intPtrBnOut work unit) bnOut ⋆
          Rrest) m1 := by
        rw [← hhdrRe sa (hdr.getD 9 0#64)]; exact ia_sep_u0_re2 hm1
      exact hQ 0#64 _ bnPool bnA1 bnB bnOut m1
        (hre _ bnPool bnA1 bnB bnOut m1 hh1L hbpL (by omega) hbbL hboL hm1')
        (fun j _ h8 h9 _ _ => hh1Oth j h8 h9)
        (by rw [hh17]; exact Nat.le_refl _) (by rw [hh17]; exact hbtopLe)
        rfl (fun h => absurd rfl h)
    · dsimp only [Arg.val] at hnaNe
      obtain ⟨hnaLe, hsa01, hvalA⟩ := hunpA hnaNe
      have hsepU1 := ia_sep_u1_2 hm1; clear hm1
      refine wp_mul_add (call_step hUnpack
        (intPtrBnPool work unit, b, intPtrBnB work unit, unit, work + 72#64, ())
        ⟨bnPool, bnB, (hdr.getD 7 0#64).toNat, hdr.getD 9 0#64, _, hsepU1,
         by omega, by omega, by omega, hvb,
         fun nb bnB1 sb m2 hbnB1L hm2 hunpB => ?_⟩)
      clear hsepU1; dsimp only
      refine wp_jnz_eq (fun _ => ?_) fun hnbNe => ?_
      · rw [wp_ret]
        obtain ⟨hh1L, hh17, hh1Oth, _, _⟩ := int_hdr89_slots hdr sa sb hhL
        have hm2' : (array64 work ((hdr.set 8 sa).set 9 sb) ⋆
            array64 (intPtrBnPool work unit) bnPool ⋆ array64 (intPtrBnA work unit) bnA1 ⋆
            array64 (intPtrBnB work unit) bnB1 ⋆ array64 (intPtrBnOut work unit) bnOut ⋆
            Rrest) m2 := by
          rw [← hhdrRe sa sb]; exact ia_sep_u1_re2 hm2
        exact hQ 0#64 _ bnPool bnA1 bnB1 bnOut m2
          (hre _ bnPool bnA1 bnB1 bnOut m2 hh1L hbpL (by omega) (by omega) hboL hm2')
          (fun j _ h8 h9 _ _ => hh1Oth j h8 h9)
          (by rw [hh17]; exact Nat.le_refl _) (by rw [hh17]; exact hbtopLe)
          rfl (fun h => absurd rfl h)
      · dsimp only [Arg.val] at hnbNe
        obtain ⟨hnbLe, hsb01, hvalB⟩ := hunpB hnbNe
        refine wp_mul_add (wp_load_cell64 (ia_sep_u1_c8 hm2) ?_)
        refine wp_mul_add (wp_load_cell64 (ia_sep_u1_c9 hm2) ?_)
        obtain ⟨hh1L, hh17, hh1Oth, _, _⟩ := int_hdr89_slots hdr sa sb hhL
        have hm2Full : (array64 work ((hdr.set 8 sa).set 9 sb) ⋆
            array64 (intPtrBnPool work unit) bnPool ⋆ array64 (intPtrBnA work unit) bnA1 ⋆
            array64 (intPtrBnB work unit) bnB1 ⋆ array64 (intPtrBnOut work unit) bnOut ⋆
            Rrest) m2 := by
          rw [← hhdrRe sa sb]; exact ia_sep_u1_re2 hm2
        clear hm2
        refine wp_jnz_eq (fun hsame => ?_) fun hdiff => ?_
        · -- Same sign: `sa == sb`
          dsimp only [Arg.val] at hsame
          refine wp_join_group (ts := [i64]) (fun p mM => mM = m2 ∧
              p.1.toNat = max na.toNat nb.toNat) ?_ ?_
          · intro _ ⟨mx, ⟨⟩⟩ mM ⟨hmM, hmxEq⟩; cases hmM; dsimp only [Blocks.get_here]
            refine wp_step_add_i64 (wp_jnz_ugt (fun _ => ?_) fun hle => ?_)
            · rw [wp_ret]
              exact hQ 0#64 _ bnPool bnA1 bnB1 bnOut m2
                (hre _ bnPool bnA1 bnB1 bnOut m2 hh1L hbpL (by omega) (by omega) hboL hm2Full)
                (fun j _ h8 h9 _ _ => hh1Oth j h8 h9)
                (by rw [hh17]; exact Nat.le_refl _) (by rw [hh17]; exact hbtopLe)
                rfl (fun h => absurd rfl h)
            · dsimp only [Arg.val] at hle
              change (mx + 1#64).toNat ≤ unit.toNat at hle
              have hmxFit : max na.toNat nb.toNat + 1 ≤ unit.toNat := by
                have h1 : (mx + 1#64).toNat = max na.toNat nb.toNat + 1 := by
                  rw [bv64_add_toNat mx 1#64 (by
                      rw [hmxEq, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega),
                    hmxEq, show (1#64 : BitVec 64).toNat = 1 from rfl]
                omega
              refine call_step hAdd
                (intPtrBnA work unit, na, intPtrBnB work unit, nb, intPtrBnOut work unit, ())
                ⟨bnA1, bnB1, bnOut, _,
                 by omega, by omega, by omega, by omega, ia_sep_op3 hm2Full,
                 fun bnOut1 m3 hbo1L htnLe hlvAdd hm3 => ?_⟩
              dsimp only
              have hwm3 := hre _ bnPool bnA1 bnB1 bnOut1 m3 hh1L hbpL (by omega) (by omega)
                (by omega) (ia_sep_op3_re2 hm3)
              have htnNat : (BitVec.ofNat 64 (limbLenNat (limbsVal (bnA1.take na.toNat) +
                  limbsVal (bnB1.take nb.toNat)))).toNat ≤ unit.toNat := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
              refine call_step_ret hPack
                (work, unit, sa,
                 BitVec.ofNat 64 (limbLenNat (limbsVal (bnA1.take na.toNat) +
                   limbsVal (bnB1.take nb.toNat))), ())
                ⟨_, pool, tm, tc, tmpM, tmpC, ix, ix2, bnPool,
                 bnA1, bnB1, bnOut1, R, hwm3, hsa01, htnNat,
                 by rw [hh17]; exact hbtop1, by rw [hh17]; exact hbtopLe,
                 fun r hdr' bnPool' m4 hm4 hhdr'Eq hbpBnd hpackP => ?_⟩
              refine hQ r hdr' bnPool' bnA1 bnB1 bnOut1 m4 hm4
                (fun j h7 h8 h9 _ _ => (hhdr'Eq j h7).trans (hh1Oth j h8 h9))
                (by rw [← hh17]; exact hbpBnd.1) hbpBnd.2.1
                (by rw [← hh17]; exact hbpBnd.2.2) fun hr => ?_
              obtain ⟨hcv', hval'⟩ := hpackP hr
              refine ⟨hcv', ?_⟩
              rw [hval', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlvAdd,
                ← hvalA, ← hvalB, ← hsame]
              rcases hsa01 with h0 | h1
              · rw [h0]; simp only [show (0#64 : BitVec 64) ≠ 1#64 from by decide, ↓reduceIte,
                  Int.natCast_add]
              · rw [h1]; simp only [↓reduceIte, Int.natCast_add, Int.neg_add]
          · intro M hM
            refine wp_jnz_ugt (fun h => ?_) fun h => ?_
            · rw [wp_jump]; refine hM _ m2 ⟨rfl, ?_⟩
              dsimp only [vals, Arg.val] at h ⊢; omega
            · rw [wp_jump]; refine hM _ m2 ⟨rfl, ?_⟩
              dsimp only [vals, Arg.val] at h ⊢; omega
        · -- Opposite signs: `sa ≠ sb`
          dsimp only [Arg.val] at hdiff
          refine call_step hCmp
            (intPtrBnA work unit, na, intPtrBnB work unit, nb, ())
            ⟨bnA1, bnB1, _, by omega, by omega, ia_sep_cmp hm2Full, ?_⟩
          dsimp only
          refine wp_step_sext0_64 (wp_jnz_eq (fun hcEq => ?_) fun hcNe => ?_)
          · -- cmp == 0
            rw [wp_ret]; dsimp only [Arg.val] at hcEq
            have heqMag := (cmpResult64_spec (limbsVal (bnA1.take na.toNat))
              (limbsVal (bnB1.take nb.toNat))).1 hcEq
            refine hQ 1#64 _ bnPool bnA1 bnB1 bnOut m2
              (hre _ bnPool bnA1 bnB1 bnOut m2 hh1L hbpL (by omega) (by omega) hboL hm2Full)
              (fun j _ h8 h9 _ _ => hh1Oth j h8 h9)
              (by rw [hh17]; exact Nat.le_refl _) (by rw [hh17]; exact hbtopLe) rfl
              fun _ => ⟨Or.inl rfl, ?_⟩
            rw [coefVal_one, ← hvalA, ← hvalB, heqMag]
            rcases hsa01 with h0 | h1 <;> rcases hsb01 with h2 | h3
            · exact absurd (h0.trans h2.symm) hdiff
            · rw [h0, h3]; simp; omega
            · rw [h1, h2]; simp; omega
            · exact absurd (h1.trans h3.symm) hdiff
          · dsimp only [Arg.val] at hcNe
            refine wp_step_sext0_64 (wp_jnz_sgt (fun hcGt => ?_) fun hcLe => ?_)
            · -- cmp > 0: `magB < magA` -> `bn_sub(a, b)` with sign `sa`
              dsimp only [Arg.val] at hcGt
              have hgtMag : limbsVal (bnB1.take nb.toNat) < limbsVal (bnA1.take na.toNat) :=
                (cmpResult64_spec (limbsVal (bnA1.take na.toNat))
                  (limbsVal (bnB1.take nb.toNat))).2.1 hcGt
              refine call_step hSub
                (intPtrBnA work unit, na, intPtrBnB work unit, nb, intPtrBnOut work unit, ())
                ⟨bnA1, bnB1, bnOut, _,
                 by omega, by omega, by omega, Nat.le_of_lt hgtMag, ia_sep_op3 hm2Full,
                 fun bnOut1 m3 hbo1L htnLe hlvSub hm3 => ?_⟩
              dsimp only
              have hwm3 := hre _ bnPool bnA1 bnB1 bnOut1 m3 hh1L hbpL (by omega) (by omega)
                (by omega) (ia_sep_op3_re2 hm3)
              have htnNat : (BitVec.ofNat 64 (limbLenNat (limbsVal (bnA1.take na.toNat) -
                  limbsVal (bnB1.take nb.toNat)))).toNat ≤ unit.toNat := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
              refine call_step_ret hPack
                (work, unit, sa,
                 BitVec.ofNat 64 (limbLenNat (limbsVal (bnA1.take na.toNat) -
                   limbsVal (bnB1.take nb.toNat))), ())
                ⟨_, pool, tm, tc, tmpM, tmpC, ix, ix2, bnPool,
                 bnA1, bnB1, bnOut1, R, hwm3, hsa01, htnNat,
                 by rw [hh17]; exact hbtop1, by rw [hh17]; exact hbtopLe,
                 fun r hdr' bnPool' m4 hm4 hhdr'Eq hbpBnd hpackP => ?_⟩
              refine hQ r hdr' bnPool' bnA1 bnB1 bnOut1 m4 hm4
                (fun j h7 h8 h9 _ _ => (hhdr'Eq j h7).trans (hh1Oth j h8 h9))
                (by rw [← hh17]; exact hbpBnd.1) hbpBnd.2.1
                (by rw [← hh17]; exact hbpBnd.2.2) fun hr => ?_
              obtain ⟨hcv', hval'⟩ := hpackP hr
              refine ⟨hcv', ?_⟩
              rw [hval', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlvSub,
                ← hvalA, ← hvalB]
              rcases hsa01 with h0 | h1 <;> rcases hsb01 with h2 | h3
              · exact absurd (h0.trans h2.symm) hdiff
              · rw [h0, h3]; simp only [show (0#64 : BitVec 64) ≠ 1#64 from by decide,
                  ↓reduceIte]; omega
              · rw [h1, h2]; simp only [show (0#64 : BitVec 64) ≠ 1#64 from by decide,
                  ↓reduceIte]; omega
              · exact absurd (h1.trans h3.symm) hdiff
            · -- cmp < 0: `magA < magB` -> `bn_sub(b, a)` with sign `sb`
              dsimp only [Arg.val] at hcLe
              have hltMag : limbsVal (bnA1.take na.toNat) < limbsVal (bnB1.take nb.toNat) :=
                (cmpResult64_spec (limbsVal (bnA1.take na.toNat))
                  (limbsVal (bnB1.take nb.toNat))).2.2 hcNe fun hpos => by
                    change (cmpResult64 _ _).toInt ≤ 0 at hcLe; omega
              refine call_step hSub
                (intPtrBnB work unit, nb, intPtrBnA work unit, na, intPtrBnOut work unit, ())
                ⟨bnB1, bnA1, bnOut, _,
                 by omega, by omega, by omega, Nat.le_of_lt hltMag, ia_sep_op3_swap hm2Full,
                 fun bnOut1 m3 hbo1L htnLe hlvSub hm3 => ?_⟩
              dsimp only
              have hwm3 := hre _ bnPool bnA1 bnB1 bnOut1 m3 hh1L hbpL (by omega) (by omega)
                (by omega) (ia_sep_op3_swap_re2 hm3)
              have htnNat : (BitVec.ofNat 64 (limbLenNat (limbsVal (bnB1.take nb.toNat) -
                  limbsVal (bnA1.take na.toNat)))).toNat ≤ unit.toNat := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
              refine call_step_ret hPack
                (work, unit, sb,
                 BitVec.ofNat 64 (limbLenNat (limbsVal (bnB1.take nb.toNat) -
                   limbsVal (bnA1.take na.toNat))), ())
                ⟨_, pool, tm, tc, tmpM, tmpC, ix, ix2, bnPool,
                 bnA1, bnB1, bnOut1, R, hwm3, hsb01, htnNat,
                 by rw [hh17]; exact hbtop1, by rw [hh17]; exact hbtopLe,
                 fun r hdr' bnPool' m4 hm4 hhdr'Eq hbpBnd hpackP => ?_⟩
              refine hQ r hdr' bnPool' bnA1 bnB1 bnOut1 m4 hm4
                (fun j h7 h8 h9 _ _ => (hhdr'Eq j h7).trans (hh1Oth j h8 h9))
                (by rw [← hh17]; exact hbpBnd.1) hbpBnd.2.1
                (by rw [← hh17]; exact hbpBnd.2.2) fun hr => ?_
              obtain ⟨hcv', hval'⟩ := hpackP hr
              refine ⟨hcv', ?_⟩
              rw [hval', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlvSub,
                ← hvalA, ← hvalB]
              rcases hsa01 with h0 | h1 <;> rcases hsb01 with h2 | h3
              · exact absurd (h0.trans h2.symm) hdiff
              · rw [h0, h3]; simp only [show (0#64 : BitVec 64) ≠ 1#64 from by decide,
                  ↓reduceIte]; omega
              · rw [h1, h2]; simp only [show (0#64 : BitVec 64) ≠ 1#64 from by decide,
                  ↓reduceIte]; omega
              · exact absurd (h1.trans h3.symm) hdiff
  · -- Fast path `if ((a & 1) != 0 && (b & 1) != 0) { ... }`
    intro J hJ
    have hjmp : wp Γ Q X (.jump J ()) mem := by rw [wp_jump]; exact hJ () mem rfl
    refine wp_step_and1_i64 (wp_jnz_ne (fun haOdd => ?_) fun _ => hjmp)
    refine wp_step_and1_i64 (wp_jnz_ne (fun hbOdd => ?_) fun _ => hjmp)
    refine wp_step_ashr1_i64 (wp_step_ashr1_i64
      (wp_step_add_i64 (wp_step_neg_i64 (wp_jnz_sge (fun hgeLo => ?_) fun _ => hjmp))))
    refine wp_jnz_slt (fun hltHi => ?_) fun _ => hjmp
    refine wp_step_shl1_i64 (wp_step_or1_i64 ?_); rw [wp_ret]
    dsimp only [Arg.val] at haOdd hbOdd hgeLo hltHi ⊢
    have ha1 : (a &&& 1#64) = 1#64 := by
      rcases bv64_and1_eq_zero_or_one a with h0 | h1; exact absurd h0 haOdd; exact h1
    have hb1 : (b &&& 1#64) = 1#64 := by
      rcases bv64_and1_eq_zero_or_one b with h0 | h1; exact absurd h0 hbOdd; exact h1
    have hrga := bv64_toInt_small_range a
    have hrgb := bv64_toInt_small_range b
    have hsum := bv64_add_toInt_eq (a.sshiftRight 1) (b.sshiftRight 1)
      hrga.1 hrga.2 hrgb.1 hrgb.2
    refine hQ _ hdr bnPool bnA bnB bnOut mem hm (fun _ _ _ _ _ _ => rfl)
      (Nat.le_refl _) hbtopLe rfl fun _ => ?_
    have hsmall := coefVal_small_tag bnPool (hdr.getD 7 0#64).toNat
      (a.sshiftRight 1 + b.sshiftRight 1).toInt hgeLo hltHi
    rw [bv64_ofInt_toInt] at hsmall
    refine ⟨hsmall.1, ?_⟩
    unfold coefVal; simp only [ha1, hb1, ↓reduceIte, ← hsum]; exact hsmall.2

/-- `crp_int_mul` satisfies `intMulSpec`. -/
public theorem crp_int_mul_wp (Γ : Env)
    (hUnpack : Γ.Has "crp_bn_unpack" intBnUnpackSpec)
    (hMul : Γ.Has "bn_mul" bnMulSpec)
    (hPack : Γ.Has "crp_bn_pack" intBnPackSpec) :
    ∀ xs m Q X, intMulSpec xs m Q X → Func.wp Γ crp_int_mul_body xs m Q X := by
  intro xs mem Q X hspec
  rcases xs with ⟨work, unit, a, b, ⟨⟩⟩
  rcases hspec with ⟨hdr, pool, tm, tc, tmpM, tmpC, ix, ix2, bnPool, bnA, bnB, bnOut, R, hs⟩
  rcases hs with ⟨hm, hbtop1, hbtopLe, hva, hvb, hQ⟩
  unfold Func.wp crp_int_mul_body; dsimp only [op1, op2]
  refine wp_jnz_eq (fun ha1 => ?_) (fun _ => wp_jnz_eq (fun hb1 => ?_) fun _ => ?_)
  · -- `a == 1`: return 1
    rw [wp_ret]; dsimp only [Arg.val] at ha1; change a = 1#64 at ha1
    refine hQ 1#64 hdr bnPool bnA bnB bnOut mem hm (fun _ _ _ _ _ _ => rfl)
      (Nat.le_refl _) hbtopLe rfl fun _ => ⟨Or.inl rfl, ?_⟩
    rw [ha1, coefVal_one, Int.zero_mul]
  · -- `b == 1`: return 1
    rw [wp_ret]; dsimp only [Arg.val] at hb1; change b = 1#64 at hb1
    refine hQ 1#64 hdr bnPool bnA bnB bnOut mem hm (fun _ _ _ _ _ _ => rfl)
      (Nat.le_refl _) hbtopLe rfl fun _ => ⟨Or.inl rfl, ?_⟩
    rw [hb1, coefVal_one, Int.mul_zero]
  · -- After `if (a == 1 || b == 1)`: join for small `i32` fast path
    refine wp_join_group (ts := []) (fun _ mJ => mJ = mem) ?_ ?_
    · -- Slow BigNum path
      intro _ _ mJ hmJ; cases hmJ; dsimp only [Blocks.get_here]
      have hspO := intWorkMem_split_bnOps hm; clear hm
      have hhL := hspO.1; have hbpL := hspO.2.1; have hbaL := hspO.2.2.1
      have hbbL := hspO.2.2.2.1; have hboL := hspO.2.2.2.2.1
      have hu64 := hspO.2.2.2.2.2.1; have hu58 := hspO.2.2.2.2.2.2.1
      rcases hspO.2.2.2.2.2.2.2 with ⟨Rrest, hsep, hre⟩; clear hspO
      obtain ⟨Rhdr, hhdrEq, hhdrRe⟩ := hdr_split_cell89 (work := work) hhL
      have hsepU0 : (array64 (intPtrBnPool work unit) bnPool ⋆
          array64 (intPtrBnA work unit) bnA ⋆ cell64 (work + 64#64) (hdr.getD 8 0#64) ⋆
          (cell64 (work + 72#64) (hdr.getD 9 0#64) ⋆ Rhdr ⋆
            array64 (intPtrBnB work unit) bnB ⋆ array64 (intPtrBnOut work unit) bnOut ⋆
            Rrest)) mem := by
        rw [hhdrEq] at hsep; exact ia_sep_u0 hsep
      clear hsep
      refine wp_ptr_unit_init (wp_ptr_unit_init (wp_ptr_unit_init (wp_ptr_unit_init
        (wp_mul_add (call_step hUnpack
          (intPtrBnPool work unit, a, intPtrBnA work unit, unit, work + 64#64, ())
          ⟨bnPool, bnA, (hdr.getD 7 0#64).toNat, hdr.getD 8 0#64, _, hsepU0,
           by omega, by omega, by omega, hva,
           fun na bnA1 sa m1 hbnA1L hm1 hunpA => ?_⟩)))))
      clear hsepU0; dsimp only
      refine wp_jnz_eq (fun _ => ?_) fun hnaNe => ?_
      · rw [wp_ret]
        obtain ⟨hh1L, hh17, hh1Oth, _, _⟩ := int_hdr89_slots hdr sa (hdr.getD 9 0#64) hhL
        have hm1' : (array64 work ((hdr.set 8 sa).set 9 (hdr.getD 9 0#64)) ⋆
            array64 (intPtrBnPool work unit) bnPool ⋆ array64 (intPtrBnA work unit) bnA1 ⋆
            array64 (intPtrBnB work unit) bnB ⋆ array64 (intPtrBnOut work unit) bnOut ⋆
            Rrest) m1 := by
          rw [← hhdrRe sa (hdr.getD 9 0#64)]; exact ia_sep_u0_re2 hm1
        exact hQ 0#64 _ bnPool bnA1 bnB bnOut m1
          (hre _ bnPool bnA1 bnB bnOut m1 hh1L hbpL (by omega) hbbL hboL hm1')
          (fun j _ h8 h9 _ _ => hh1Oth j h8 h9)
          (by rw [hh17]; exact Nat.le_refl _) (by rw [hh17]; exact hbtopLe)
          rfl (fun h => absurd rfl h)
      · dsimp only [Arg.val] at hnaNe
        obtain ⟨hnaLe, hsa01, hvalA⟩ := hunpA hnaNe
        have hsepU1 := ia_sep_u1_2 hm1; clear hm1
        refine wp_mul_add (call_step hUnpack
          (intPtrBnPool work unit, b, intPtrBnB work unit, unit, work + 72#64, ())
          ⟨bnPool, bnB, (hdr.getD 7 0#64).toNat, hdr.getD 9 0#64, _, hsepU1,
           by omega, by omega, by omega, hvb,
           fun nb bnB1 sb m2 hbnB1L hm2 hunpB => ?_⟩)
        clear hsepU1; dsimp only
        refine wp_jnz_eq (fun _ => ?_) fun hnbNe => ?_
        · rw [wp_ret]
          obtain ⟨hh1L, hh17, hh1Oth, _, _⟩ := int_hdr89_slots hdr sa sb hhL
          have hm2' : (array64 work ((hdr.set 8 sa).set 9 sb) ⋆
              array64 (intPtrBnPool work unit) bnPool ⋆ array64 (intPtrBnA work unit) bnA1 ⋆
              array64 (intPtrBnB work unit) bnB1 ⋆ array64 (intPtrBnOut work unit) bnOut ⋆
              Rrest) m2 := by
            rw [← hhdrRe sa sb]; exact ia_sep_u1_re2 hm2
          exact hQ 0#64 _ bnPool bnA1 bnB1 bnOut m2
            (hre _ bnPool bnA1 bnB1 bnOut m2 hh1L hbpL (by omega) (by omega) hboL hm2')
            (fun j _ h8 h9 _ _ => hh1Oth j h8 h9)
            (by rw [hh17]; exact Nat.le_refl _) (by rw [hh17]; exact hbtopLe)
            rfl (fun h => absurd rfl h)
        · dsimp only [Arg.val] at hnbNe
          obtain ⟨hnbLe, hsb01, hvalB⟩ := hunpB hnbNe
          obtain ⟨hh1L, hh17, hh1Oth, hh18g, hh19g⟩ := int_hdr89_slots hdr sa sb hhL
          have hm2Full : (array64 work ((hdr.set 8 sa).set 9 sb) ⋆
              array64 (intPtrBnPool work unit) bnPool ⋆ array64 (intPtrBnA work unit) bnA1 ⋆
              array64 (intPtrBnB work unit) bnB1 ⋆ array64 (intPtrBnOut work unit) bnOut ⋆
              Rrest) m2 := by
            rw [← hhdrRe sa sb]; exact ia_sep_u1_re2 hm2
          have hfail2 : Q (0#64, ()) m2 :=
            hQ 0#64 _ bnPool bnA1 bnB1 bnOut m2
              (hre _ bnPool bnA1 bnB1 bnOut m2 hh1L hbpL (by omega) (by omega) hboL hm2Full)
              (fun j _ h8 h9 _ _ => hh1Oth j h8 h9)
              (by rw [hh17]; exact Nat.le_refl _) (by rw [hh17]; exact hbtopLe)
              rfl (fun h => absurd rfl h)
          clear hm2
          refine wp_jnz_ugt (fun _ => by rw [wp_ret]; exact hfail2) fun _ => ?_
          refine wp_step_sub_i64 (wp_jnz_ugt (fun _ => by rw [wp_ret]; exact hfail2)
            fun hleSub => ?_)
          dsimp only [Arg.val] at hleSub
          have hnabLe : na.toNat + nb.toNat ≤ unit.toNat := by
            have hsub : (unit - na).toNat = unit.toNat - na.toNat :=
              BitVec.toNat_sub_of_le (BitVec.le_def.mpr hnaLe)
            omega
          refine call_step hMul
            (intPtrBnA work unit, na, intPtrBnB work unit, nb, intPtrBnOut work unit, ())
            ⟨bnA1, bnB1, bnOut, _,
             by omega, by omega, by omega, by omega, ia_sep_op3 hm2Full,
             fun bnOut1 m3 hbo1L htnLe hlvMul hm3 => ?_⟩
          dsimp only
          have hm3Full := ia_sep_op3_re2 hm3
          have hh18lt : 8 < ((hdr.set 8 sa).set 9 sb).length := hh1L ▸ by decide
          have hh19lt : 9 < ((hdr.set 8 sa).set 9 sb).length := hh1L ▸ by decide
          refine wp_mul_add (wp_load_array64 (i := 8) (addr_mul8_imm work 8) hh18lt
            (ia_sep6_1 hm3Full) ?_)
          refine wp_mul_add (wp_load_array64 (i := 9) (addr_mul8_imm work 9) hh19lt
            (ia_sep6_1 hm3Full) ?_)
          refine wp_step_xor_i64 ?_
          have hh18 : ((hdr.set 8 sa).set 9 sb)[8]'hh18lt = sa :=
            (bv64_getElem_getD0 _ hh18lt rfl).trans hh18g
          have hh19 : ((hdr.set 8 sa).set 9 sb)[9]'hh19lt = sb :=
            (bv64_getElem_getD0 _ hh19lt rfl).trans hh19g
          have hxor01 :
              (((hdr.set 8 sa).set 9 sb)[8]'hh18lt ^^^
                ((hdr.set 8 sa).set 9 sb)[9]'hh19lt) = 0#64 ∨
              (((hdr.set 8 sa).set 9 sb)[8]'hh18lt ^^^
                ((hdr.set 8 sa).set 9 sb)[9]'hh19lt) = 1#64 := by
            rw [hh18, hh19]
            rcases hsa01 with h0 | h1 <;> rcases hsb01 with h2 | h3
            · left; rw [h0, h2]; decide
            · right; rw [h0, h3]; decide
            · right; rw [h1, h2]; decide
            · left; rw [h1, h3]; decide
          have hwm3 := hre _ bnPool bnA1 bnB1 bnOut1 m3 hh1L hbpL (by omega) (by omega)
            (by omega) hm3Full
          have htnNat : (BitVec.ofNat 64 (limbLenNat (limbsVal (bnA1.take na.toNat) *
              limbsVal (bnB1.take nb.toNat)))).toNat ≤ unit.toNat := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          refine call_step_ret hPack
            (work, unit,
             ((hdr.set 8 sa).set 9 sb)[8]'hh18lt ^^^ ((hdr.set 8 sa).set 9 sb)[9]'hh19lt,
             BitVec.ofNat 64 (limbLenNat (limbsVal (bnA1.take na.toNat) *
               limbsVal (bnB1.take nb.toNat))), ())
            ⟨_, pool, tm, tc, tmpM, tmpC, ix, ix2, bnPool,
             bnA1, bnB1, bnOut1, R, hwm3, hxor01, htnNat,
             by rw [hh17]; exact hbtop1, by rw [hh17]; exact hbtopLe,
             fun r hdr' bnPool' m4 hm4 hhdr'Eq hbpBnd hpackP => ?_⟩
          refine hQ r hdr' bnPool' bnA1 bnB1 bnOut1 m4 hm4
            (fun j h7 h8 h9 _ _ => (hhdr'Eq j h7).trans (hh1Oth j h8 h9))
            (by rw [← hh17]; exact hbpBnd.1) hbpBnd.2.1
            (by rw [← hh17]; exact hbpBnd.2.2) fun hr => ?_
          obtain ⟨hcv', hval'⟩ := hpackP hr
          refine ⟨hcv', ?_⟩
          rw [hval', hh18, hh19, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            hlvMul, ← hvalA, ← hvalB]
          rcases hsa01 with h0 | h1 <;> rcases hsb01 with h2 | h3
          · rw [h0, h2]; simp [Int.natCast_mul]
          · rw [h0, h3, show (0#64 ^^^ 1#64 : BitVec 64) = 1#64 from rfl]
            simp [Int.natCast_mul, Int.mul_neg]
          · rw [h1, h2, show (1#64 ^^^ 0#64 : BitVec 64) = 1#64 from rfl]
            simp [Int.natCast_mul, Int.neg_mul]
          · rw [h1, h3, show (1#64 ^^^ 1#64 : BitVec 64) = 0#64 from rfl]
            simp [Int.natCast_mul, Int.neg_mul, Int.mul_neg]
    · -- Fast `i32 × i32` path
      intro J hJ
      have hjmp : wp Γ Q X (.jump J ()) mem := by rw [wp_jump]; exact hJ () mem rfl
      refine wp_step_and1_i64 (wp_jnz_ne (fun haOdd => ?_) fun _ => hjmp)
      refine wp_step_and1_i64 (wp_jnz_ne (fun hbOdd => ?_) fun _ => hjmp)
      refine wp_step_ashr1_i64 (wp_step_ashr1_i64
        (wp_step_neg_i64 (wp_jnz_sgt (fun haLo => ?_) fun _ => hjmp)))
      refine wp_jnz_slt (fun haHi => ?_) fun _ => hjmp
      refine wp_step_neg_i64 (wp_jnz_sgt (fun hbLo => ?_) fun _ => hjmp)
      refine wp_jnz_slt (fun hbHi => ?_) fun _ => hjmp
      refine wp_step_mul_i64 (wp_step_shl1_i64 (wp_step_or1_i64 ?_))
      rw [wp_ret]
      dsimp only [Arg.val] at haOdd hbOdd haLo haHi hbLo hbHi ⊢
      have ha1 : (a &&& 1#64) = 1#64 := by
        rcases bv64_and1_eq_zero_or_one a with h0 | h1; exact absurd h0 haOdd; exact h1
      have hb1 : (b &&& 1#64) = 1#64 := by
        rcases bv64_and1_eq_zero_or_one b with h0 | h1; exact absurd h0 hbOdd; exact h1
      obtain ⟨hmulEq, hlo, hhi⟩ := bv64_mul_toInt_eq (a.sshiftRight 1) (b.sshiftRight 1)
        haLo haHi hbLo hbHi
      refine hQ _ hdr bnPool bnA bnB bnOut mem hm (fun _ _ _ _ _ _ => rfl)
        (Nat.le_refl _) hbtopLe rfl fun _ => ?_
      have hsmall := coefVal_small_tag bnPool (hdr.getD 7 0#64).toNat
        ((a.sshiftRight 1 * b.sshiftRight 1).toInt) (by rw [hmulEq]; exact hlo)
        (by rw [hmulEq]; exact hhi)
      rw [bv64_ofInt_toInt] at hsmall
      refine ⟨hsmall.1, ?_⟩
      unfold coefVal; simp only [ha1, hb1, ↓reduceIte, ← hmulEq]; exact hsmall.2

end LeanQbe.T.Examples.GrindCheckers.CommRing
