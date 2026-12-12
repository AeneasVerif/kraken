/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.Bv64Prog
public import LeanQbe.T.Examples.GrindCheckers.CommRing.MonProofs
public import LeanQbe.T.Examples.GrindCheckers.CommRing.PolyLemmas
public import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# `GrindCheckers.CommRing.Bv64Proofs`: Profile A Polynomial Arithmetic WP Proofs

Proves (`<= std3`, `0` sorry):
* Workspace pointer & `Bv64Extends` preservation lemmas.
* `crp_bv64_copy_terms_wp`, `crp_bv64_scan_group_wp`, `crp_bv64_combine_wp`.
* `crp_bv64_op_neg_wp`, `crp_bv64_op_addsub_wp`.
* `crp_bv64_mul_row_wp`, `crp_bv64_mul_slices_wp`, `crp_bv64_pow_step_wp`, `crp_bv64_op_pow_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Workspace Pointer & Array Helpers -/

export Common (bv64_mul8_div8 bv64_add_toNat bv64_add1_toNat
  bv64_add_mul8_div8 bv64_add3_mul8_div8)

public theorem bv64_slot_idx (c k : Nat) (sp : BitVec 64) (hc : c < 2000)
    (hk : k ≤ sp.toNat) (hsp : sp.toNat ≤ 64) :
    ((BitVec.ofNat 64 c + sp - BitVec.ofNat 64 k) * 8#64).toNat / 8 = c + (sp.toNat - k) :=
  bv64_slot_idx_fast c k sp hc hk hsp

public theorem bv64_getElem_getD0 (l : List (BitVec 64)) {i j : Nat}
    (hi : i < l.length) (hij : i = j) : l[i] = l.getD j 0#64 :=
  Common.getElem_eq_getD l 0#64 hi hij

private theorem bv64_sep_assoc_l5 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) m) : (A ⋆ B ⋆ C ⋆ D ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem bv64_sep_assoc_l9 {A B C D E F G H R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ (H ⋆ R)))))))) m) :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem bv64_sep_combine_split {A B C1 C2 D E F G H R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ (C1 ⋆ C2) ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ R) m) :
    (B ⋆ C2 ⋆ G ⋆ H ⋆ (A ⋆ C1 ⋆ D ⋆ E ⋆ F ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem bv64_sep_combine_unsplit {A B C1 C2 D E F G H R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (C2 ⋆ (G ⋆ (H ⋆ (A ⋆ (C1 ⋆ (D ⋆ (E ⋆ (F ⋆ R))))))))) m) :
    (A ⋆ B ⋆ (C1 ⋆ C2) ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem bv64_sep_combine_copy {A B C D E F G H R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ R) m) :
    (C ⋆ D ⋆ E ⋆ F ⋆ (A ⋆ B ⋆ G ⋆ H ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem bv64_sep_combine_exit {A B C D E F G H R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (D ⋆ (E ⋆ (F ⋆ (A ⋆ (B ⋆ (G ⋆ (H ⋆ R)))))))) m) :
    (C ⋆ D ⋆ E ⋆ F ⋆ (A ⋆ B ⋆ G ⋆ H ⋆ R)) m :=
  sep_cast h (by ac_rfl)

public theorem bv64_take_set_ge (l : List (BitVec 64)) (n i : Nat) (v : BitVec 64) (h : n ≤ i) :
    (l.set i v).take n = l.take n :=
  Common.take_set_ge l n i v h

public theorem bv64_getD_set_self (l : List (BitVec 64)) (i : Nat) (v : BitVec 64)
    (hi : i < l.length) : (l.set i v).getD i 0#64 = v :=
  Common.getD_set_self l i v 0#64 hi

public theorem bv64_getD_set_ne (l : List (BitVec 64)) (i j : Nat) (v : BitVec 64)
    (hne : i ≠ j) : (l.set i v).getD j 0#64 = l.getD j 0#64 :=
  Common.getD_set_ne l i j v 0#64 hne.symm

private theorem bv64_idx_lt {x n u len i : Nat}
    (hx : x + n ≤ u) (hi : i < n) (hl : len = u) : x + i < len :=
  hl ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi x) hx

private theorem bv64_add2_idx_lt {x y n u len i : Nat}
    (hx : x + y + n ≤ u) (hi : i < n) (hl : len = u) : x + y + i < len :=
  hl ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi (x + y)) hx

private theorem bv64_add_le_len {x n u len : Nat}
    (hx : x + n ≤ u) (hl : len = u) : x + n ≤ len :=
  hl ▸ hx

private theorem bv64_le_of_add_le {a b u : Nat} (h : a + b ≤ u) : a ≤ u :=
  Nat.le_trans (Nat.le_add_right a b) h

private theorem bv64_eq_len_lt {a b u : Nat} (h : a < u) (he : b = u) : a < b := he ▸ h

private theorem bv64_eq_len_le {a b u : Nat} (h : a ≤ u) (he : b = u) : a ≤ b := he ▸ h

private theorem bv64_lt_pow58 {u k : Nat}
    (hu : 2048 + 8 * u < 2 ^ 58) (hk : k ≤ u) : k < 2 ^ 59 := by
  omega

private theorem bv64_lt_2p64 {u k : Nat}
    (hu : 2048 + 8 * u < 2 ^ 58) (hk : k ≤ u) : k < 2 ^ 64 :=
  Nat.lt_trans (bv64_lt_pow58 hu hk) (by decide)

private theorem bv64_eq_of_lt_succ_not_lt {u i : Nat}
    (hu : u < i + 1) (hn : ¬u < i) : u = i :=
  Nat.le_antisymm (Nat.lt_succ_iff.mp hu) (Nat.not_lt.mp hn)

private theorem bv64_len_set {l : List (BitVec 64)} {i n : Nat} {v : BitVec 64}
    (h : l.length = n) : (l.set i v).length = n := by
  rw [List.length_set, h]

private theorem bv64_ptr_mul_step (k u : Nat) :
    8 * (2048 + k * u + u) = 8 * (2048 + (k + 1) * u) := by
  rw [Nat.add_assoc, Nat.add_mul, Nat.one_mul]

private theorem bv64_ptr_mul_kstep (k d u : Nat) :
    8 * (2048 + k * u + d * u) = 8 * (2048 + (k + d) * u) := by
  rw [Nat.add_assoc, Nat.add_mul]

/-- Canonical C0 pointer expressions for Profile A's 8 workspace arrays. -/
public abbrev bv64PtrPool (work : BitVec 64) : BitVec 64 := work + 2048 * 8
public abbrev bv64PtrTmon (work unit : BitVec 64) : BitVec 64 :=
  bv64PtrPool work + 2 * unit * 8
public abbrev bv64PtrTcoef (work unit : BitVec 64) : BitVec 64 :=
  bv64PtrTmon work unit + unit * 8
public abbrev bv64PtrTmpMon (work unit : BitVec 64) : BitVec 64 :=
  bv64PtrTcoef work unit + unit * 8
public abbrev bv64PtrTmpCoef (work unit : BitVec 64) : BitVec 64 :=
  bv64PtrTmpMon work unit + unit * 8
public abbrev bv64PtrIx (work unit : BitVec 64) : BitVec 64 :=
  bv64PtrTmpCoef work unit + unit * 8
public abbrev bv64PtrIx2 (work unit : BitVec 64) : BitVec 64 :=
  bv64PtrIx work unit + unit * 8

public theorem bv64PtrPool_eq (work : BitVec 64) :
    bv64PtrPool work = work + BitVec.ofNat 64 (8 * 2048) := rfl

public theorem bv64PtrTmon_eq (work unit : BitVec 64) :
    bv64PtrTmon work unit = work + BitVec.ofNat 64 (8 * (2048 + 2 * unit.toNat)) := by
  dsimp only [bv64PtrTmon]; rw [bv64PtrPool_eq]
  exact bv64_ptr_add_k_unit work unit 2048 2

public theorem bv64PtrTcoef_eq (work unit : BitVec 64) :
    bv64PtrTcoef work unit = work + BitVec.ofNat 64 (8 * (2048 + 3 * unit.toNat)) := by
  dsimp only [bv64PtrTcoef]; rw [bv64PtrTmon_eq]
  exact (bv64_ptr_add_unit work unit (2048 + 2 * unit.toNat)).trans
    (congrArg (work + BitVec.ofNat 64 ·) (bv64_ptr_mul_step 2 unit.toNat))

public theorem bv64PtrTmpMon_eq (work unit : BitVec 64) :
    bv64PtrTmpMon work unit = work + BitVec.ofNat 64 (8 * (2048 + 4 * unit.toNat)) := by
  dsimp only [bv64PtrTmpMon]; rw [bv64PtrTcoef_eq]
  exact (bv64_ptr_add_unit work unit (2048 + 3 * unit.toNat)).trans
    (congrArg (work + BitVec.ofNat 64 ·) (bv64_ptr_mul_step 3 unit.toNat))

public theorem bv64PtrTmpCoef_eq (work unit : BitVec 64) :
    bv64PtrTmpCoef work unit = work + BitVec.ofNat 64 (8 * (2048 + 5 * unit.toNat)) := by
  dsimp only [bv64PtrTmpCoef]; rw [bv64PtrTmpMon_eq]
  exact (bv64_ptr_add_unit work unit (2048 + 4 * unit.toNat)).trans
    (congrArg (work + BitVec.ofNat 64 ·) (bv64_ptr_mul_step 4 unit.toNat))

public theorem bv64PtrIx_eq (work unit : BitVec 64) :
    bv64PtrIx work unit = work + BitVec.ofNat 64 (8 * (2048 + 6 * unit.toNat)) := by
  dsimp only [bv64PtrIx]; rw [bv64PtrTmpCoef_eq]
  exact (bv64_ptr_add_unit work unit (2048 + 5 * unit.toNat)).trans
    (congrArg (work + BitVec.ofNat 64 ·) (bv64_ptr_mul_step 5 unit.toNat))

public theorem bv64PtrIx_from_tcoef (work unit : BitVec 64) :
    bv64PtrTcoef work unit + 3 * unit * 8 = bv64PtrIx work unit := by
  rw [bv64PtrTcoef_eq, bv64PtrIx_eq]
  exact (bv64_ptr_add_k_unit work unit (2048 + 3 * unit.toNat) 3).trans
    (congrArg (work + BitVec.ofNat 64 ·) (bv64_ptr_mul_kstep 3 3 unit.toNat))

public theorem bv64PtrIx2_eq (work unit : BitVec 64) :
    bv64PtrIx2 work unit = work + BitVec.ofNat 64 (8 * (2048 + 7 * unit.toNat)) := by
  dsimp only [bv64PtrIx2]; rw [bv64PtrIx_eq]
  exact (bv64_ptr_add_unit work unit (2048 + 6 * unit.toNat)).trans
    (congrArg (work + BitVec.ofNat 64 ·) (bv64_ptr_mul_step 6 unit.toNat))

public theorem bv64WorkMem_to_sep {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) m) :
    hdr.length = 2048 ∧ pool.length = 2 * unit.toNat ∧
    tmon.length = unit.toNat ∧ tcoef.length = unit.toNat ∧
    tmpMon.length = unit.toNat ∧ tmpCoef.length = unit.toNat ∧
    ix.length = unit.toNat ∧ ix2.length = unit.toNat ∧
    64 ≤ unit.toNat ∧ 2048 + 8 * unit.toNat < 2 ^ 58 ∧
    (array64 work hdr ⋆
     array64 (bv64PtrPool work) pool ⋆
     array64 (bv64PtrTmon work unit) tmon ⋆
     array64 (bv64PtrTcoef work unit) tcoef ⋆
     array64 (bv64PtrTmpMon work unit) tmpMon ⋆
     array64 (bv64PtrTmpCoef work unit) tmpCoef ⋆
     array64 (bv64PtrIx work unit) ix ⋆
     array64 (bv64PtrIx2 work unit) ix2 ⋆ R) m := by
  rcases (sep_iff.mp hm) with ⟨m1, m2, hdisj, hunion, hwm, hR⟩
  rcases hwm with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hsep⟩
  rw [← bv64PtrPool_eq work, ← bv64PtrTmon_eq work unit,
    ← bv64PtrTcoef_eq work unit, ← bv64PtrTmpMon_eq work unit,
    ← bv64PtrTmpCoef_eq work unit, ← bv64PtrIx_eq work unit,
    ← bv64PtrIx2_eq work unit] at hsep
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_⟩
  have hcomb : ((array64 work hdr ⋆
     array64 (bv64PtrPool work) pool ⋆
     array64 (bv64PtrTmon work unit) tmon ⋆
     array64 (bv64PtrTcoef work unit) tcoef ⋆
     array64 (bv64PtrTmpMon work unit) tmpMon ⋆
     array64 (bv64PtrTmpCoef work unit) tmpCoef ⋆
     array64 (bv64PtrIx work unit) ix ⋆
     array64 (bv64PtrIx2 work unit) ix2) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hdisj, hunion, hsep, hR⟩
  framecalc

public theorem bv64WorkMem_of_sep {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : hdr.length = 2048) (h2 : pool.length = 2 * unit.toNat)
    (h3 : tmon.length = unit.toNat) (h4 : tcoef.length = unit.toNat)
    (h5 : tmpMon.length = unit.toNat) (h6 : tmpCoef.length = unit.toNat)
    (h7 : ix.length = unit.toNat) (h8 : ix2.length = unit.toNat)
    (h9 : 64 ≤ unit.toNat) (h10 : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hsep : (array64 work hdr ⋆
     array64 (bv64PtrPool work) pool ⋆
     array64 (bv64PtrTmon work unit) tmon ⋆
     array64 (bv64PtrTcoef work unit) tcoef ⋆
     array64 (bv64PtrTmpMon work unit) tmpMon ⋆
     array64 (bv64PtrTmpCoef work unit) tmpCoef ⋆
     array64 (bv64PtrIx work unit) ix ⋆
     array64 (bv64PtrIx2 work unit) ix2 ⋆ R) m) :
    (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) m := by
  have hre : ((array64 work hdr ⋆
     array64 (bv64PtrPool work) pool ⋆
     array64 (bv64PtrTmon work unit) tmon ⋆
     array64 (bv64PtrTcoef work unit) tcoef ⋆
     array64 (bv64PtrTmpMon work unit) tmpMon ⋆
     array64 (bv64PtrTmpCoef work unit) tmpCoef ⋆
     array64 (bv64PtrIx work unit) ix ⋆
     array64 (bv64PtrIx2 work unit) ix2) ⋆ R) m := by framecalc
  rcases (sep_iff.mp hre) with ⟨m1, m2, hdisj, hunion, hwm, hR⟩
  rw [bv64PtrPool_eq work, bv64PtrTmon_eq work unit,
    bv64PtrTcoef_eq work unit, bv64PtrTmpMon_eq work unit,
    bv64PtrTmpCoef_eq work unit, bv64PtrIx_eq work unit,
    bv64PtrIx2_eq work unit] at hwm
  exact sep_iff.mpr
    ⟨m1, m2, hdisj, hunion, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hwm⟩, hR⟩

/-- Opaque package of the 7 workspace base pointer equalities, hidden from `grind` inside loops. -/
public def Bv64PtrsEq (work unit pP pTM pTC pTmpM pTmpC pIx pIx2 : BitVec 64) : Prop :=
  pP = bv64PtrPool work ∧ pTM = bv64PtrTmon work unit ∧ pTC = bv64PtrTcoef work unit ∧
  pTmpM = bv64PtrTmpMon work unit ∧ pTmpC = bv64PtrTmpCoef work unit ∧
  pIx = bv64PtrIx work unit ∧ pIx2 = bv64PtrIx2 work unit

public theorem bv64PtrsEq_mk {work unit pP pTM pTC pTmpM pTmpC pIx pIx2 : BitVec 64}
    (h1 : pP = bv64PtrPool work) (h2 : pTM = bv64PtrTmon work unit)
    (h3 : pTC = bv64PtrTcoef work unit) (h4 : pTmpM = bv64PtrTmpMon work unit)
    (h5 : pTmpC = bv64PtrTmpCoef work unit) (h6 : pIx = bv64PtrIx work unit)
    (h7 : pIx2 = bv64PtrIx2 work unit) :
    Bv64PtrsEq work unit pP pTM pTC pTmpM pTmpC pIx pIx2 :=
  ⟨h1, h2, h3, h4, h5, h6, h7⟩

public theorem bv64WorkMem_to_ptrs {work unit pP pTM pTC pTmpM pTmpC pIx pIx2 : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hp : Bv64PtrsEq work unit pP pTM pTC pTmpM pTmpC pIx pIx2)
    (hm : (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) m) :
    hdr.length = 2048 ∧ pool.length = 2 * unit.toNat ∧
    tmon.length = unit.toNat ∧ tcoef.length = unit.toNat ∧
    tmpMon.length = unit.toNat ∧ tmpCoef.length = unit.toNat ∧
    ix.length = unit.toNat ∧ ix2.length = unit.toNat ∧
    64 ≤ unit.toNat ∧ 2048 + 8 * unit.toNat < 2 ^ 58 ∧
    (array64 work hdr ⋆ array64 pP pool ⋆ array64 pTM tmon ⋆ array64 pTC tcoef ⋆
     array64 pTmpM tmpMon ⋆ array64 pTmpC tmpCoef ⋆ array64 pIx ix ⋆ array64 pIx2 ix2 ⋆ R) m := by
  rcases hp with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact bv64WorkMem_to_sep hm

public theorem bv64WorkMem_of_ptrs {work unit pP pTM pTC pTmpM pTmpC pIx pIx2 : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hp : Bv64PtrsEq work unit pP pTM pTC pTmpM pTmpC pIx pIx2)
    (h1 : hdr.length = 2048) (h2 : pool.length = 2 * unit.toNat)
    (h3 : tmon.length = unit.toNat) (h4 : tcoef.length = unit.toNat)
    (h5 : tmpMon.length = unit.toNat) (h6 : tmpCoef.length = unit.toNat)
    (h7 : ix.length = unit.toNat) (h8 : ix2.length = unit.toNat)
    (h9 : 64 ≤ unit.toNat) (h10 : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hsep : (array64 work hdr ⋆ array64 pP pool ⋆ array64 pTM tmon ⋆ array64 pTC tcoef ⋆
      array64 pTmpM tmpMon ⋆ array64 pTmpC tmpCoef ⋆ array64 pIx ix ⋆ array64 pIx2 ix2 ⋆ R) m) :
    (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) m := by
  rcases hp with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact bv64WorkMem_of_sep h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hsep

/-! ## 2. `Bv64Extends` Preservation Lemmas -/

public theorem bv64Extends_refl (hdr pool tmon tcoef : List (BitVec 64)) :
    Bv64Extends hdr pool tmon tcoef hdr pool tmon tcoef :=
  ⟨Nat.le_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, Nat.le_refl _,
    fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

public theorem bv64Extends_trans {h1 p1 m1 c1 h2 p2 m2 c2 h3 p3 m3 c3 : List (BitVec 64)}
    (e12 : Bv64Extends h1 p1 m1 c1 h2 p2 m2 c2)
    (e23 : Bv64Extends h2 p2 m2 c2 h3 p3 m3 c3) :
    Bv64Extends h1 p1 m1 c1 h3 p3 m3 c3 := by
  rcases e12 with ⟨hm1, ht1, hp1, htm1, htc1, hnh1, hns1, hhy1, hst1⟩
  rcases e23 with ⟨hm2, ht2, hp2, htm2, htc2, hnh2, hns2, hhy2, hst2⟩
  refine ⟨Nat.le_trans hm1 hm2, Nat.le_trans ht1 ht2,
    take_prefix_trans hm1 hp1 hp2, take_prefix_trans ht1 htm1 htm2, take_prefix_trans ht1 htc1 htc2,
    hnh2.trans hnh1, Nat.le_trans hns1 hns2, ?_, ?_⟩
  · intro h hh
    have ⟨a1, b1⟩ := hhy1 h hh
    have ⟨a2, b2⟩ := hhy2 h (by rw [hnh1]; exact hh)
    exact ⟨a2.trans a1, b2.trans b1⟩
  · intro t ht
    have ⟨a1, b1⟩ := hst1 t ht
    have ⟨a2, b2⟩ := hst2 t (Nat.lt_of_lt_of_le ht hns1)
    exact ⟨a2.trans a1, b2.trans b1⟩

public theorem bv64Extends_polyDenA {unit : Nat} {hdr pool tmon tcoef hdr' pool' tmon' tcoef' :
    List (BitVec 64)}
    (hwf : Bv64StateWf unit hdr pool tmon tcoef)
    (_hpLen : pool.length = 2 * unit) (hpLen' : pool'.length = 2 * unit)
    (htmLen : tmon.length = unit) (htmLen' : tmon'.length = unit)
    (htcLen : tcoef.length = unit) (htcLen' : tcoef'.length = unit)
    (hext : Bv64Extends hdr pool tmon tcoef hdr' pool' tmon' tcoef')
    (hwf' : Bv64StateWf unit hdr' pool' tmon' tcoef')
    {base len : Nat} (hb : base + len ≤ (hdr.getD 1 0#64).toNat)
    (ctx : Context (BitVec 64)) :
    polyDenA ctx pool' (polySlice tmon' tcoef' base len) =
      polyDenA ctx pool (polySlice tmon tcoef base len) := by
  rcases hwf with ⟨hm1, hmle, _, htle, _, _, _, hmV, _, _, _⟩
  rcases hwf' with ⟨_, hmle', _, _, _, _, _, _, _, _, _⟩
  rcases hext with ⟨hm_le, ht_le, hp_pref, htm_pref, htc_pref, _, _, _, _⟩
  have hbu : base + len ≤ unit := Nat.le_trans hb htle
  have hbtm : base + len ≤ tmon.length := bv64_eq_len_le hbu htmLen
  have hbtc : base + len ≤ tcoef.length := bv64_eq_len_le hbu htcLen
  rw [polySlice_prefix htm_pref htc_pref hb (bv64_eq_len_le htle htmLen)
    (bv64_eq_len_le htle htmLen') (bv64_eq_len_le htle htcLen) (bv64_eq_len_le htle htcLen')]
  have htv : TermsMonValid pool (hdr.getD 0 0#64).toNat (polySlice tmon tcoef base len) := by
    intro t ht
    rw [List.mem_iff_getElem] at ht
    rcases ht with ⟨i, hi, rfl⟩
    have hlen : (polySlice tmon tcoef base len).length = len :=
      polySlice_length _ _ _ _ hbtm hbtc
    have hil : i < len := hlen ▸ hi
    have hbi_u : base + i < unit := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hil base) hbu
    have hbi_tm : base + i < tmon.length := bv64_eq_len_lt hbi_u htmLen
    rw [polySlice_getElem _ _ _ _ i hil hbtm hbtc, bv64_getElem_getD0 tmon hbi_tm rfl]
    exact hmV (base + i) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hil base) hb)
  exact (polyDenA_prefix ctx hp_pref hm_le (bv64_eq_len_le hmle' hpLen') htv).2

public theorem bv64Extends_hypDen {unit : Nat} {hdr pool tmon tcoef hdr' pool' tmon' tcoef' :
    List (BitVec 64)}
    (hwf : Bv64StateWf unit hdr pool tmon tcoef)
    (hpLen : pool.length = 2 * unit) (hpLen' : pool'.length = 2 * unit)
    (htmLen : tmon.length = unit) (htmLen' : tmon'.length = unit)
    (htcLen : tcoef.length = unit) (htcLen' : tcoef'.length = unit)
    (hext : Bv64Extends hdr pool tmon tcoef hdr' pool' tmon' tcoef')
    (hwf' : Bv64StateWf unit hdr' pool' tmon' tcoef')
    {h : Nat} (hh : h < (hdr.getD 3 0#64).toNat) (ctx : Context (BitVec 64)) :
    bv64HypDen ctx hdr' pool' tmon' tcoef' h = bv64HypDen ctx hdr pool tmon tcoef h := by
  have ⟨hb, hl⟩ := hext.2.2.2.2.2.2.2.1 h hh
  have hbd := hwf.2.2.2.2.2.2.2.2.2.1 h hh
  unfold bv64HypDen; rw [hb, hl]
  exact bv64Extends_polyDenA hwf hpLen hpLen' htmLen htmLen' htcLen htcLen' hext hwf' hbd ctx

public theorem bv64Extends_stepDen {unit : Nat} {hdr pool tmon tcoef hdr' pool' tmon' tcoef' :
    List (BitVec 64)}
    (hwf : Bv64StateWf unit hdr pool tmon tcoef)
    (hpLen : pool.length = 2 * unit) (hpLen' : pool'.length = 2 * unit)
    (htmLen : tmon.length = unit) (htmLen' : tmon'.length = unit)
    (htcLen : tcoef.length = unit) (htcLen' : tcoef'.length = unit)
    (hext : Bv64Extends hdr pool tmon tcoef hdr' pool' tmon' tcoef')
    (hwf' : Bv64StateWf unit hdr' pool' tmon' tcoef')
    {t : Nat} (ht : t < (hdr.getD 4 0#64).toNat) (ctx : Context (BitVec 64)) :
    bv64StepDen ctx hdr' pool' tmon' tcoef' t = bv64StepDen ctx hdr pool tmon tcoef t := by
  have ⟨hb, hl⟩ := hext.2.2.2.2.2.2.2.2 t ht
  have hbd := hwf.2.2.2.2.2.2.2.2.2.2 t ht
  unfold bv64StepDen; rw [hb, hl]
  exact bv64Extends_polyDenA hwf hpLen hpLen' htmLen htmLen' htcLen htcLen' hext hwf' hbd ctx

public theorem bv64Extends_stkDen {unit : Nat} {hdr pool tmon tcoef hdr' pool' tmon' tcoef' :
    List (BitVec 64)}
    (hwf : Bv64StateWf unit hdr pool tmon tcoef)
    (hpLen : pool.length = 2 * unit) (hpLen' : pool'.length = 2 * unit)
    (htmLen : tmon.length = unit) (htmLen' : tmon'.length = unit)
    (htcLen : tcoef.length = unit) (htcLen' : tcoef'.length = unit)
    (hext : Bv64Extends hdr pool tmon tcoef hdr' pool' tmon' tcoef')
    (hwf' : Bv64StateWf unit hdr' pool' tmon' tcoef')
    {s : Nat} (hs : s < (hdr.getD 2 0#64).toNat)
    (hb : hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64)
    (hl : hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64)
    (ctx : Context (BitVec 64)) :
    bv64StkDen ctx hdr' pool' tmon' tcoef' s = bv64StkDen ctx hdr pool tmon tcoef s := by
  have hbd := (hwf.2.2.2.2.2.2.2.2.1 s hs).1
  unfold bv64StkDen; rw [hb, hl]
  exact bv64Extends_polyDenA hwf hpLen hpLen' htmLen htmLen' htcLen htcLen' hext hwf' hbd ctx

/-! ## 3. `crp_bv64_copy_terms_wp`, `crp_bv64_scan_group_wp`, `crp_bv64_combine_wp` -/

private def CombineOutInvA (pool tmon tcoef tmpMon tmpCoef ixs : List (BitVec 64))
    (base n i k : Nat) : Prop :=
  ∀ ctx : Context (BitVec 64),
    polyDenA ctx pool (polySlice tmpMon tmpCoef 0 k) +
      polyDenA ctx pool (gatherTerms tmon tcoef base ((ixs.take n).drop i)) =
    polyDenA ctx pool (polySlice tmon tcoef base n)

private def CombineGrpInvA (pool tmon tcoef ixs : List (BitVec 64))
    (base n i j : Nat) (m0 sum : BitVec 64) : Prop :=
  ∀ ctx : Context (BitVec 64),
    sum * monWordsDen ctx (monSlice pool m0.toNat) +
      polyDenA ctx pool (gatherTerms tmon tcoef base ((ixs.take n).drop j)) =
    polyDenA ctx pool (gatherTerms tmon tcoef base ((ixs.take n).drop i))

private theorem bv64_combine_inner_step {pool tmon tcoef ixs : List (BitVec 64)}
    {base n i j : Nat} {m0 sum : BitVec 64}
    (hj : j < n) (hn : n ≤ ixs.length)
    (heq : monSlice pool (tmon.getD (base + (ixs[j]'(Nat.lt_of_lt_of_le hj hn)).toNat) 0#64).toNat =
      monSlice pool m0.toNat)
    (hinv : CombineGrpInvA pool tmon tcoef ixs base n i j m0 sum) :
    CombineGrpInvA pool tmon tcoef ixs base n i (j + 1) m0
      (sum + tcoef.getD (base + (ixs[j]'(Nat.lt_of_lt_of_le hj hn)).toNat) 0#64) := by
  intro ctx
  have h0 := hinv ctx
  rw [gatherTerms_drop_cons tmon tcoef ixs base n j hj hn] at h0
  simp only [polyDenA, heq] at h0
  rw [Semiring.right_distrib, BitVec.add_assoc, h0]

private theorem bv64_combine_outer_skip {pool tmon tcoef tmpMon tmpCoef ixs : List (BitVec 64)}
    {base n i j k : Nat} {m0 : BitVec 64}
    (hout : CombineOutInvA pool tmon tcoef tmpMon tmpCoef ixs base n i k)
    (hgrp : CombineGrpInvA pool tmon tcoef ixs base n i j m0 0#64) :
    CombineOutInvA pool tmon tcoef tmpMon tmpCoef ixs base n j k := by
  intro ctx
  have h1 := hout ctx
  have h2 := hgrp ctx
  simp only [BitVec.zero_mul, BitVec.zero_add] at h2
  rw [h2, h1]

private theorem bv64_combine_outer_emit {pool tmon tcoef tmpMon tmpCoef ixs : List (BitVec 64)}
    {base n i j k : Nat} {m0 sum : BitVec 64}
    (hk : k < tmpMon.length) (hkc : k < tmpCoef.length)
    (hout : CombineOutInvA pool tmon tcoef tmpMon tmpCoef ixs base n i k)
    (hgrp : CombineGrpInvA pool tmon tcoef ixs base n i j m0 sum) :
    CombineOutInvA pool tmon tcoef (tmpMon.set k m0) (tmpCoef.set k sum) ixs base n j (k + 1) := by
  intro ctx
  have h1 := hout ctx
  have h2 := hgrp ctx
  have hkm : k + 1 ≤ (tmpMon.set k m0).length := by rw [List.length_set]; exact hk
  have hkcm : k + 1 ≤ (tmpCoef.set k sum).length := by rw [List.length_set]; exact hkc
  have hps : polySlice (tmpMon.set k m0) (tmpCoef.set k sum) 0 (k + 1) =
      polySlice tmpMon tmpCoef 0 k ++ [(m0, sum)] := by
    have hs := polySlice_succ (tmpMon.set k m0) (tmpCoef.set k sum) 0 k
      (by rw [Nat.zero_add]; exact hkm) (by rw [Nat.zero_add]; exact hkcm)
    simp only [Nat.zero_add, List.getElem_set_self (bv64_len_set rfl ▸ hk),
      List.getElem_set_self (bv64_len_set rfl ▸ hkc)] at hs
    rw [hs, polySlice_prefix (bv64_take_set_ge tmpMon k k m0 (Nat.le_refl _))
      (bv64_take_set_ge tmpCoef k k sum (Nat.le_refl _)) (by rw [Nat.zero_add]; exact Nat.le_refl k)
      (Nat.le_of_lt hk) (Nat.le_of_lt hkm) (Nat.le_of_lt hkc) (Nat.le_of_lt hkcm)]
  rw [hps, polyDenA_append]
  simp only [polyDenA]
  rw [BitVec.add_zero, BitVec.add_assoc, h2, h1]

private theorem bv64_copy_terms_step
    {tms tmps tcs tmpcs tms' tcs' pk1 pk2 : List (BitVec 64)}
    {base k t : BitVec 64}
    (htm'L : tms'.length = tms.length) (htc'L : tcs'.length = tcs.length)
    (htm59 : tms.length < 2 ^ 59)
    (hbktm : base.toNat + k.toNat ≤ tms.length)
    (hbktc : base.toNat + k.toNat ≤ tcs.length)
    (_hktmp : k.toNat ≤ tmps.length) (_hktmpc : k.toNat ≤ tmpcs.length)
    (htlt : t.toNat < k.toNat)
    (htmpref : tms'.take base.toNat = tms.take base.toNat)
    (htcpref : tcs'.take base.toNat = tcs.take base.toNat)
    (htmcopy : (tms'.drop base.toNat).take t.toNat = tmps.take t.toNat)
    (htccopy : (tcs'.drop base.toNat).take t.toNat = tmpcs.take t.toNat)
    {hv1 : t.toNat < tmps.length} {hv2 : t.toNat < tmpcs.length}
    (hpk1 : pk1 = tms'.set (base.toNat + t.toNat) (tmps[t.toNat]'hv1))
    (hpk2 : pk2 = tcs'.set (base.toNat + t.toNat) (tmpcs[t.toNat]'hv2)) :
    pk1.length = tms.length ∧ pk2.length = tcs.length ∧
    (t + 1).toNat ≤ k.toNat ∧
    pk1.take base.toNat = tms.take base.toNat ∧
    pk2.take base.toNat = tcs.take base.toNat ∧
    (pk1.drop base.toNat).take (t + 1).toNat = tmps.take (t + 1).toNat ∧
    (pk2.drop base.toNat).take (t + 1).toNat = tmpcs.take (t + 1).toNat := by
  have ht1 : (t + 1).toNat = t.toNat + 1 :=
    bv64_add1_toNat t (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt htlt)
      (Nat.le_trans (Nat.le_add_left k.toNat base.toNat) hbktm)) (Nat.lt_trans htm59 (by decide)))
  refine ⟨by rw [hpk1, List.length_set, htm'L], by rw [hpk2, List.length_set, htc'L],
    ht1 ▸ Nat.succ_le_of_lt htlt,
    by rw [hpk1, bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htmpref,
    by rw [hpk2, bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htcpref,
    ?_, ?_⟩
  · rw [ht1, hpk1]
    exact copy_step_slice tms' tmps base.toNat t.toNat (bv64_idx_lt hbktm htlt htm'L) hv1 htmcopy
  · rw [ht1, hpk2]
    exact copy_step_slice tcs' tmpcs base.toNat t.toNat (bv64_idx_lt hbktc htlt htc'L) hv2 htccopy

/-- `crp_bv64_copy_terms` satisfies `bv64CopyTermsSpec`. -/
public theorem crp_bv64_copy_terms_wp (Γ : Env) :
    ∀ xs m Q X, bv64CopyTermsSpec xs m Q X → Func.wp Γ crp_bv64_copy_terms_body xs m Q X := by
  rintro ⟨(tmon : BitVec 64), (tcoef : BitVec 64), (tmpMon : BitVec 64), (tmpCoef : BitVec 64),
    (base : BitVec 64), (k : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨tms, tcs, tmps, tmpcs, R, hsep, htm59, htc59, htmp59, htmpc59, hbktm, hbktc, hktmp, hktmpc, hQ⟩
  unfold Func.wp crp_bv64_copy_terms_body
  dsimp only
  refine wp_loop_inv (ts := [i64])
    (fun (t, ()) ml =>
      ∃ (tms' tcs' : List (BitVec 64)),
        tms'.length = tms.length ∧ tcs'.length = tcs.length ∧
        (array64 tmon tms' ⋆ array64 tcoef tcs' ⋆ array64 tmpMon tmps ⋆ array64 tmpCoef tmpcs ⋆ R)
          ml ∧
        t.toNat ≤ k.toNat ∧
        tms'.take base.toNat = tms.take base.toNat ∧
        tcs'.take base.toNat = tcs.take base.toNat ∧
        (tms'.drop base.toNat).take t.toNat = tmps.take t.toNat ∧
        (tcs'.drop base.toNat).take t.toNat = tmpcs.take t.toNat)
    (fun (t, ()) _ => k.toNat - t.toNat)
    (fun J hJ => ?_) (fun J ((t : BitVec 64), ()) ml ht_inv ih => ?_)
  · sym =>
      fsteps
      tactic =>
        exact ⟨tms, tcs, rfl, rfl, hsep, Nat.zero_le _, rfl, rfl,
          by rw [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.take_zero],
          by rw [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.take_zero]⟩
  · rcases ht_inv with ⟨tms', tcs', htm'L, htc'L, hml, htle, htmpref, htcpref, htmcopy, htccopy⟩
    sym =>
      fsteps
      · tactic => exact bv64_dec_measure hc
      · tactic =>
          rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ hmem2
          have hst := bv64_copy_terms_step htm'L htc'L htm59 hbktm hbktc hktmp hktmpc hc
            htmpref htcpref htmcopy htccopy hpk1 hpk2
          exact ⟨pk1, pk2, hst.1, hst.2.1, bv64_sep_assoc_l5 (by assumption),
            hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1, hst.2.2.2.2.2.2⟩
      · tactic =>
          have hteq : t.toNat = k.toNat := Nat.le_antisymm htle (Nat.not_lt.mp hc)
          rw [hteq] at htmcopy htccopy
          exact hQ tms' tcs' ml htm'L htc'L hml htmpref htcpref htmcopy htccopy

private theorem bv64_scan_group_exit
    {work unit : BitVec 64} {pP pTM pTC pTmpM pTmpC pIx pIx2 : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 pk1 pk2 : List (BitVec 64)}
    {m0 sum j : BitVec 64} {mtop : Nat} {i : BitVec 64}
    {R : Mem 64 → Prop} {m2 : Mem 64} {base n : BitVec 64}
    {Q : Tup Val [i64] → Mem 64 → Prop}
    (hptrs : Bv64PtrsEq work unit pP pTM pTC pTmpM pTmpC pIx pIx2)
    (hhL : hdr.length = 2048) (hpL : pool.length = 2 * unit.toNat)
    (htmL : tmon.length = unit.toNat) (htcL : tcoef.length = unit.toNat)
    (htmpML : tmpMon.length = unit.toNat) (htmpCL : tmpCoef.length = unit.toNat)
    (hixL : ix.length = unit.toNat) (hix2L : ix2.length = unit.toNat)
    (hu64 : 64 ≤ unit.toNat) (hu58 : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hm2 : (array64 work pk2 ⋆ array64 pP pool ⋆ array64 pTM tmon ⋆ array64 pTC tcoef ⋆
      array64 pTmpM tmpMon ⋆ array64 pTmpC tmpCoef ⋆ array64 pIx ix ⋆ array64 pIx2 ix2 ⋆ R) m2)
    (hpk1 : pk1 = hdr.set 14 m0) (hpk2 : pk2 = pk1.set 15 sum)
    (hij : i.toNat < j.toNat) (hjn : j.toNat ≤ n.toNat)
    (hm0V : MonValid pool mtop m0.toNat)
    (hgrp : CombineGrpInvA pool tmon tcoef ix base.toNat n.toNat i.toNat j.toNat m0 sum)
    (hQ : ∀ (j : BitVec 64) (hdr' : List (BitVec 64)) (mem' : Mem 64),
      (Bv64WorkMem work unit.toNat hdr' pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) mem' →
      (∀ u, u ≠ 14 → u ≠ 15 → hdr'.getD u 0#64 = hdr.getD u 0#64) →
      i.toNat < j.toNat → j.toNat ≤ n.toNat →
      MonValid pool mtop (hdr'.getD 14 0#64).toNat →
      CombineGrpInvA pool tmon tcoef ix base.toNat n.toNat i.toNat j.toNat
        (hdr'.getD 14 0#64) (hdr'.getD 15 0#64) →
      Q (j, ()) mem') :
    Q (j, ()) m2 := by
  have hpk2' : pk2 = (hdr.set 14 m0).set 15 sum := hpk2.trans (by rw [hpk1])
  have hpk2L : pk2.length = 2048 := by rw [hpk2', List.length_set, List.length_set, hhL]
  have h15L : 15 < (hdr.set 14 m0).length := by rw [List.length_set, hhL]; decide
  have hwm' := bv64WorkMem_of_ptrs hptrs hpk2L hpL htmL htcL htmpML htmpCL hixL hix2L hu64 hu58 hm2
  refine hQ j pk2 m2 hwm' ?_ hij hjn ?_ ?_
  · intro u hu14 hu15
    rw [hpk2', bv64_getD_set_ne _ _ _ _ hu15.symm, bv64_getD_set_ne _ _ _ _ hu14.symm]
  · rw [hpk2', bv64_getD_set_ne _ _ _ _ (by decide), bv64_getD_set_self _ _ _ (hhL ▸ by decide)]
    exact hm0V
  · intro ctx
    rw [hpk2', bv64_getD_set_self _ _ _ h15L,
      bv64_getD_set_ne _ _ _ _ (by decide), bv64_getD_set_self _ _ _ (hhL ▸ by decide)]
    exact hgrp ctx

/-- `crp_bv64_scan_group` satisfies `bv64ScanGroupSpec`. -/
public theorem crp_bv64_scan_group_wp (Γ : Env) (hCmp : Γ.Has "crp_mon_cmp" monCmpSpec) :
    ∀ xs m Q X, bv64ScanGroupSpec xs m Q X → Func.wp Γ crp_bv64_scan_group_body xs m Q X := by
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), (base : BitVec 64), (n : BitVec 64),
    (i : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, mtop, R, hm, hmtop, hbn, hilt,
      hixBnd, hmonV, hQ⟩
  obtain ⟨hhL, hpL, htmL, htcL, htmpML, htmpCL, hixL, hix2L, hu64, hu58, hsep⟩ :=
    bv64WorkMem_to_sep hm
  rw [← bv64PtrIx_from_tcoef work unit] at hsep
  dsimp only [bv64PtrPool, bv64PtrTmon, bv64PtrTcoef, bv64PtrTmpMon, bv64PtrTmpCoef,
    bv64PtrIx, bv64PtrIx2] at hsep
  have hnu : n.toNat ≤ unit.toNat := Nat.le_trans (Nat.le_add_left n.toNat base.toNat) hbn
  have hiu_ix : i.toNat < ix.length := hixL ▸ Nat.lt_of_lt_of_le hilt hnu
  have hn_ix : n.toNat ≤ ix.length := hixL ▸ hnu
  have hin58 : n.toNat < 2 ^ 64 := bv64_lt_2p64 hu58 hnu
  unfold Func.wp crp_bv64_scan_group_body
  dsimp only
  sym =>
    fsteps_nogrp
    ftactic =>
      generalize hpIx2 : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 + unit * 8 +
          unit * 8 + unit * 8 = pIx2 at hsep ⊢
      generalize hpIx : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + 3 * unit * 8 = pIx at hsep ⊢
      generalize hpTmpC : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 +
          unit * 8 = pTmpC at hsep ⊢
      generalize hpTmpM : work + 2048 * 8 + 2 * unit * 8 + unit * 8 +
          unit * 8 = pTmpM at hsep ⊢
      generalize hpTC : work + 2048 * 8 + 2 * unit * 8 + unit * 8 = pTC at hsep ⊢
      generalize hpTM : work + 2048 * 8 + 2 * unit * 8 = pTM at hsep ⊢
      generalize hpP : work + 2048 * 8 = pP at hsep ⊢
      have hpIxEq : pIx = bv64PtrIx work unit := by
        rw [← hpIx, ← bv64PtrIx_from_tcoef]
      have hptrs : Bv64PtrsEq work unit pP pTM pTC pTmpM pTmpC pIx pIx2 :=
        ⟨hpP.symm, hpTM.symm, hpTC.symm, hpTmpM.symm, hpTmpC.symm, hpIxEq, hpIx2.symm⟩
      clear hpP hpTM hpTC hpTmpM hpTmpC hpIx hpIx2 hpIxEq hm
      have hidx0 : (ix[i.toNat]'hiu_ix).toNat < n.toNat := by
        rw [bv64_getElem_getD0 ix hiu_ix rfl]
        exact hixBnd i.toNat hilt
      have hbi0_tm : base.toNat + (ix[i.toNat]'hiu_ix).toNat < tmon.length :=
        bv64_idx_lt hbn hidx0 htmL
      have hbi0_tc : base.toNat + (ix[i.toNat]'hiu_ix).toNat < tcoef.length :=
        bv64_idx_lt hbn hidx0 htcL
    fsteps_nogrp
    ftactic =>
      let idx0 := ix[i.toNat]'hiu_ix
      let m0 := tmon[base.toNat + idx0.toNat]'hbi0_tm
      let sum0 := tcoef[base.toNat + idx0.toNat]'hbi0_tc
      have hm0V : MonValid pool mtop m0.toNat := by
        dsimp only [m0]
        rw [bv64_getElem_getD0 tmon hbi0_tm rfl]
        exact hmonV idx0.toNat hidx0
      have hgrp0 : CombineGrpInvA pool tmon tcoef ix base.toNat n.toNat i.toNat
          (i.toNat + 1) m0 sum0 := by
        intro ctx
        rw [gatherTerms_drop_cons tmon tcoef ix base.toNat n.toNat i.toNat hilt hn_ix]
        simp only [polyDenA]
        dsimp only [m0, sum0]
        rw [bv64_getElem_getD0 tmon hbi0_tm rfl, bv64_getElem_getD0 tcoef hbi0_tc rfl]
      refine wp_join_group (ts := [i64, i64])
        (fun (sum, j, ()) mlj =>
          mlj = mem ∧ i.toNat < j.toNat ∧ j.toNat ≤ n.toNat ∧
          CombineGrpInvA pool tmon tcoef ix base.toNat n.toNat i.toNat j.toNat m0 sum)
        (fun _ ((sum : BitVec 64), (j : BitVec 64), ()) mlj hj_exit => ?_)
        (fun Jexit hJexit => ?_)
      · rcases hj_exit with ⟨rfl, hij, hjn, hgrp⟩
        sym =>
          fsteps
          tactic =>
            rename_i _ pk1 hpk1 _ _ m2 pk2 hpk2 _ _
            exact bv64_scan_group_exit hptrs hhL hpL htmL htcL htmpML htmpCL hixL hix2L hu64 hu58
              (bv64_sep_assoc_l9 (by assumption)) hpk1 hpk2 hij hjn hm0V hgrp hQ
      · refine wp_loop_inv (ts := [i64, i64])
          (fun (sum, j, ()) mlj =>
            mlj = mem ∧ i.toNat < j.toNat ∧ j.toNat ≤ n.toNat ∧
            CombineGrpInvA pool tmon tcoef ix base.toNat n.toNat i.toNat j.toNat m0 sum)
          (fun (_, j, ()) _ => n.toNat - j.toNat)
          (fun J2 hJ2 => ?_) (fun J2 ((sum : BitVec 64), (j : BitVec 64), ()) mlj hj_inv ih2 => ?_)
        · sym =>
            fsteps
            tactic =>
              have hi1 : (i + 1).toNat = i.toNat + 1 :=
                bv64_add1_toNat i (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hilt) hin58)
              exact ⟨rfl, hi1 ▸ Nat.lt_succ_self _, hi1 ▸ Nat.succ_le_of_lt hilt, hi1 ▸ hgrp0⟩
        · rcases hj_inv with ⟨rfl, hij, hjn, hgrp⟩
          sym =>
            fsteps
            · ftactic =>
                have hjlt : j.toNat < n.toNat := hc
                have hj_ix : j.toNat < ix.length := hixL ▸ Nat.lt_of_lt_of_le hjlt hnu
                have hidxj : (ix[j.toNat]'hj_ix).toNat < n.toNat := by
                  rw [bv64_getElem_getD0 ix hj_ix rfl]
                  exact hixBnd j.toNat hjlt
                have hbj_tm : base.toNat + (ix[j.toNat]'hj_ix).toNat < tmon.length :=
                  bv64_idx_lt hbn hidxj htmL
                have hbj_tc : base.toNat + (ix[j.toNat]'hj_ix).toNat < tcoef.length :=
                  bv64_idx_lt hbn hidxj htcL
              fsteps
              ftactic =>
                have hmjV : MonValid pool mtop
                    (tmon[base.toNat + (ix[j.toNat]'hj_ix).toNat]'hbj_tm).toNat := by
                  rw [bv64_getElem_getD0 tmon hbj_tm rfl]
                  exact hmonV _ hidxj
              fcall hCmp
              fsteps
              · tactic => exact ⟨rfl, hij, hjn, hgrp⟩
              · tactic => exact bv64_dec_measure hjlt
              · tactic =>
                  rename_i cmp hcmp
                  have heqSlice : monSlice pool
                      (tmon.getD (base.toNat + (ix[j.toNat]'hj_ix).toNat) 0#64).toNat =
                      monSlice pool m0.toNat := by
                    have h0 := hcmp hc
                    rw [bv64_getElem_getD0 tmon hbj_tm rfl] at h0
                    exact h0
                  have htcEq : tcoef[base.toNat + (ix[j.toNat]'hj_ix).toNat]'hbj_tc =
                      tcoef.getD (base.toNat + (ix[j.toNat]'hj_ix).toNat) 0#64 :=
                    bv64_getElem_getD0 tcoef hbj_tc rfl
                  have hj1 : (j + 1).toNat = j.toNat + 1 :=
                    bv64_add1_toNat j (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hjlt) hin58)
                  refine ⟨rfl, hj1 ▸ Nat.lt_succ_of_lt hij, hj1 ▸ Nat.succ_le_of_lt hjlt, ?_⟩
                  rw [hj1, htcEq]
                  exact bv64_combine_inner_step hjlt hn_ix heqSlice hgrp
            · tactic => exact ⟨rfl, hij, hjn, hgrp⟩

private theorem bv64_combine_emit_step
    {work unit pP pTM pTC pTmpM pTmpC pIx pIx2 : BitVec 64}
    {hdr hdr'' pool tmon tcoef tm' tc' ix' ix2' pk1 pk2 : List (BitVec 64)}
    {base n j k : BitVec 64} {mtop : Nat} {i : BitVec 64} {R : Mem 64 → Prop} {m3 : Mem 64}
    (hptrs : Bv64PtrsEq work unit pP pTM pTC pTmpM pTmpC pIx pIx2)
    (hh2L : hdr''.length = 2048) (hpL : pool.length = 2 * unit.toNat)
    (htmL : tmon.length = unit.toNat) (htcL : tcoef.length = unit.toNat)
    (htm'L : tm'.length = unit.toNat) (htc'L : tc'.length = unit.toNat)
    (hix'L : ix'.length = unit.toNat) (hix2'L : ix2'.length = unit.toNat)
    (hu64 : 64 ≤ unit.toNat) (hu58 : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hm3 : (array64 work hdr'' ⋆ array64 pP pool ⋆ array64 pTM tmon ⋆ array64 pTC tcoef ⋆
      array64 pTmpM pk1 ⋆ array64 pTmpC pk2 ⋆ array64 pIx ix' ⋆ array64 pIx2 ix2' ⋆ R) m3)
    (hhdrAll : ∀ u, u ≠ 14 → u ≠ 15 → hdr''.getD u 0#64 = hdr.getD u 0#64)
    (hij : i.toNat < j.toNat) (hjn : j.toNat ≤ n.toNat) (hnu : n.toNat ≤ unit.toNat)
    (hki : k.toNat ≤ i.toNat)
    (htmV : ∀ u < k.toNat, MonValid pool mtop (tm'.getD u 0#64).toNat)
    (hm0V : MonValid pool mtop (hdr''.getD 14 0#64).toNat)
    (houtDen : CombineOutInvA pool tmon tcoef tm' tc' ix' base.toNat n.toNat i.toNat k.toNat)
    (hgrpInv : CombineGrpInvA pool tmon tcoef ix' base.toNat n.toNat i.toNat j.toNat
      (hdr''.getD 14 0#64) (hdr''.getD 15 0#64))
    {hv14 : 14 < hdr''.length} {hv15 : 15 < hdr''.length}
    (hpk1 : pk1 = tm'.set k.toNat (hdr''[14]'hv14))
    (hpk2 : pk2 = tc'.set k.toNat (hdr''[15]'hv15)) :
    ∃ (hdr' tm'' tc'' : List (BitVec 64)),
      (Bv64WorkMem work unit.toNat hdr' pool tmon tcoef tm'' tc'' ix' ix2' ⋆ R) m3 ∧
      (∀ u, u ≠ 14 → u ≠ 15 → hdr'.getD u 0#64 = hdr.getD u 0#64) ∧
      j.toNat ≤ n.toNat ∧ (k + 1).toNat ≤ j.toNat ∧
      (∀ u < (k + 1).toNat, MonValid pool mtop (tm''.getD u 0#64).toNat) ∧
      CombineOutInvA pool tmon tcoef tm'' tc'' ix' base.toNat n.toNat j.toNat (k + 1).toNat := by
  have hk_ij : k.toNat < j.toNat := Nat.lt_of_le_of_lt hki hij
  have hk_u : k.toNat < unit.toNat := Nat.lt_of_lt_of_le hk_ij (Nat.le_trans hjn hnu)
  have hk_tm : k.toNat < tm'.length := htm'L ▸ hk_u
  have hk_tc : k.toNat < tc'.length := htc'L ▸ hk_u
  have hk1 : (k + 1).toNat = k.toNat + 1 :=
    bv64_add1_toNat k (bv64_lt_2p64 hu58
      (Nat.le_trans (Nat.succ_le_of_lt hk_ij) (Nat.le_trans hjn hnu)))
  have hpk1' : pk1 = tm'.set k.toNat (hdr''.getD 14 0#64) :=
    hpk1.trans (by rw [bv64_getElem_getD0 hdr'' hv14 rfl])
  have hpk2' : pk2 = tc'.set k.toNat (hdr''.getD 15 0#64) :=
    hpk2.trans (by rw [bv64_getElem_getD0 hdr'' hv15 rfl])
  have hwm3 := bv64WorkMem_of_ptrs hptrs hh2L hpL htmL htcL (hpk1' ▸ bv64_len_set htm'L)
    (hpk2' ▸ bv64_len_set htc'L) hix'L hix2'L hu64 hu58 hm3
  refine ⟨hdr'', pk1, pk2, hwm3, hhdrAll, hjn, hk1 ▸ Nat.succ_le_of_lt hk_ij, ?_, ?_⟩
  · intro u hu
    rw [hk1] at hu
    rw [hpk1']
    by_cases huk : u < k.toNat
    · rw [bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt huk)]; exact htmV u huk
    · have hue : u = k.toNat := bv64_eq_of_lt_succ_not_lt hu huk
      subst hue; rw [bv64_getD_set_self _ _ _ hk_tm]; exact hm0V
  · rw [hk1, hpk1', hpk2']
    exact bv64_combine_outer_emit hk_tm hk_tc houtDen hgrpInv

private theorem bv64_combine_exit_post
    {work unit pP pTM pTC pTmpM pTmpC pIx pIx2 : BitVec 64}
    {hdr hdr' pool tmon tcoef tmon' tcoef' tm' tc' ix' ix2' : List (BitVec 64)}
    {base n i k : BitVec 64} {mtop : Nat} {R : Mem 64 → Prop} {mem3 : Mem 64}
    {Q : Tup Val [i64] → Mem 64 → Prop}
    (hptrs : Bv64PtrsEq work unit pP pTM pTC pTmpM pTmpC pIx pIx2)
    (hh'L : hdr'.length = 2048) (hpL : pool.length = 2 * unit.toNat)
    (htm'L : tmon'.length = unit.toNat) (htc'L : tcoef'.length = unit.toNat)
    (htm_tmL : tm'.length = unit.toNat) (htc_tcL : tc'.length = unit.toNat)
    (hix'L : ix'.length = unit.toNat) (hix2'L : ix2'.length = unit.toNat)
    (hu64 : 64 ≤ unit.toNat) (hu58 : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hm3 : (array64 pTM tmon' ⋆ array64 pTC tcoef' ⋆ array64 pTmpM tm' ⋆ array64 pTmpC tc' ⋆
      (array64 work hdr' ⋆ array64 pP pool ⋆ array64 pIx ix' ⋆ array64 pIx2 ix2' ⋆ R)) mem3)
    (hhdrEq : ∀ u, u ≠ 14 → u ≠ 15 → hdr'.getD u 0#64 = hdr.getD u 0#64)
    (hieq : i.toNat = n.toNat) (hki : k.toNat ≤ i.toNat)
    (hbn : base.toNat + n.toNat ≤ unit.toNat)
    (htmV : ∀ u < k.toNat, MonValid pool mtop (tm'.getD u 0#64).toNat)
    (houtDen : CombineOutInvA pool tmon tcoef tm' tc' ix' base.toNat n.toNat i.toNat k.toNat)
    (htmpref : tmon'.take base.toNat = tmon.take base.toNat)
    (htcpref : tcoef'.take base.toNat = tcoef.take base.toNat)
    (htmcopy : (tmon'.drop base.toNat).take k.toNat = tm'.take k.toNat)
    (htccopy : (tcoef'.drop base.toNat).take k.toNat = tc'.take k.toNat)
    (hQ : ∀ (k : BitVec 64) (hdr' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' : List (BitVec 64))
      (mem' : Mem 64),
      (Bv64WorkMem work unit.toNat hdr' pool tmon' tcoef' tmpMon' tmpCoef' ix' ix2' ⋆ R) mem' →
      (∀ u, u ≠ 14 → u ≠ 15 → hdr'.getD u 0#64 = hdr.getD u 0#64) →
      k.toNat ≤ n.toNat →
      tmon'.take base.toNat = tmon.take base.toNat →
      tcoef'.take base.toNat = tcoef.take base.toNat →
      (∀ u < k.toNat, MonValid pool mtop (tmon'.getD (base.toNat + u) 0#64).toNat) →
      (∀ ctx : Context (BitVec 64),
        polyDenA ctx pool (polySlice tmon' tcoef' base.toNat k.toNat) =
          polyDenA ctx pool (polySlice tmon tcoef base.toNat n.toNat)) →
      Q (k, ()) mem') :
    Q (k, ()) mem3 := by
  have hsepEnd : (array64 work hdr' ⋆ array64 pP pool ⋆ array64 pTM tmon' ⋆ array64 pTC tcoef' ⋆
      array64 pTmpM tm' ⋆ array64 pTmpC tc' ⋆ array64 pIx ix' ⋆ array64 pIx2 ix2' ⋆ R) mem3 := by
    framecalc
  have hwmEnd := bv64WorkMem_of_ptrs hptrs hh'L hpL htm'L htc'L htm_tmL htc_tcL hix'L hix2'L hu64
    hu58 hsepEnd
  have hkn : k.toNat ≤ n.toNat := hieq ▸ hki
  have hk_tm_l : k.toNat ≤ tm'.length :=
    bv64_eq_len_le (Nat.le_trans hkn (Nat.le_trans (Nat.le_add_left _ _) hbn)) htm_tmL
  refine hQ k hdr' tmon' tcoef' tm' tc' ix' ix2' mem3 hwmEnd hhdrEq hkn htmpref htcpref ?_ ?_
  · intro u hu
    rw [getD_of_drop_take_eq htmcopy hu
      (bv64_idx_lt (Nat.le_trans (Nat.add_le_add_left hkn _) hbn) hu htm'L)
      (Nat.lt_of_lt_of_le hu hk_tm_l)]
    exact htmV u hu
  · intro ctx
    have hpsEq' : polySlice tmon' tcoef' base.toNat k.toNat = polySlice tm' tc' 0 k.toNat := by
      unfold polySlice; rw [htmcopy, htccopy]; simp only [List.drop_zero]
    rw [hpsEq']
    have h := houtDen ctx
    rw [hieq] at h
    have hdrop : (ix'.take n.toNat).drop n.toNat = [] := by
      apply List.drop_eq_nil_of_le
      rw [List.length_take]; exact Nat.min_le_left _ _
    rw [hdrop] at h
    simpa only [gatherTerms, List.map_nil, polyDenA, BitVec.add_zero] using h

/-- `crp_bv64_combine` satisfies `bv64CombineSpec`. -/
public theorem crp_bv64_combine_wp (Γ : Env)
    (hSort : Γ.Has "crp_sort_ix" sortIxSpec)
    (hScan : Γ.Has "crp_bv64_scan_group" bv64ScanGroupSpec)
    (hCopy : Γ.Has "crp_bv64_copy_terms" bv64CopyTermsSpec) :
    ∀ xs m Q X, bv64CombineSpec xs m Q X → Func.wp Γ crp_bv64_combine_body xs m Q X := by
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), (base : BitVec 64), (n : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, mtop, R, hm, hmtop, hbn, hmonV, hQ⟩
  obtain ⟨hhL, hpL, htmL, htcL, htmpML, htmpCL, hixL, hix2L, hu64, hu58, hsep⟩ :=
    bv64WorkMem_to_sep hm
  dsimp only [bv64PtrPool, bv64PtrTmon, bv64PtrTcoef, bv64PtrTmpMon, bv64PtrTmpCoef,
    bv64PtrIx, bv64PtrIx2] at hsep
  have hnu : n.toNat ≤ unit.toNat := Nat.le_trans (Nat.le_add_left n.toNat base.toNat) hbn
  have hbu_tm : base.toNat ≤ tmon.length := bv64_eq_len_le (bv64_le_of_add_le hbn) htmL
  have hbase_tmon : array64 (work + 2048 * 8 + 2 * unit * 8) tmon =
      (array64 (work + 2048 * 8 + 2 * unit * 8) (tmon.take base.toNat) ⋆
       array64 (work + 2048 * 8 + 2 * unit * 8 + base * 8#64) (tmon.drop base.toNat)) := by
    have hsp := array64_split (work + 2048 * 8 + 2 * unit * 8) tmon base.toNat hbu_tm
    rw [bv64_ptr_add_mul8] at hsp; exact hsp
  unfold Func.wp crp_bv64_combine_body
  dsimp only
  sym =>
    fsteps
    · tactic =>
        have hn0 : n.toNat = 0 := bv64_toNat_eq_zero_of_eq hc
        refine hQ 0#64 hdr tmon tcoef tmpMon tmpCoef ix ix2 mem hm (fun _ _ _ => rfl)
          (Nat.zero_le _) rfl rfl (fun _ hj => absurd hj (Nat.not_lt_zero _))
          (fun ctx => by rw [show (0#64).toNat = 0 from rfl, hn0, polySlice_zero, polyDenA])
    · ftactic =>
        generalize hpIx2 : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 + unit * 8 +
            unit * 8 + unit * 8 = pIx2 at hsep ⊢
        generalize hpIx : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 + unit * 8 +
            unit * 8 = pIx at hsep ⊢
        generalize hpTmpC : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 +
            unit * 8 = pTmpC at hsep ⊢
        generalize hpTmpM : work + 2048 * 8 + 2 * unit * 8 + unit * 8 +
            unit * 8 = pTmpM at hsep ⊢
        generalize hpTC : work + 2048 * 8 + 2 * unit * 8 + unit * 8 = pTC at hsep ⊢
        generalize hpTM : work + 2048 * 8 + 2 * unit * 8 = pTM at hsep hbase_tmon ⊢
        generalize hpP : work + 2048 * 8 = pP at hsep ⊢
        have hptrs : Bv64PtrsEq work unit pP pTM pTC pTmpM pTmpC pIx pIx2 :=
          ⟨hpP.symm, hpTM.symm, hpTC.symm, hpTmpM.symm, hpTmpC.symm, hpIx.symm, hpIx2.symm⟩
        clear hpP hpTM hpTC hpTmpM hpTmpC hpIx hpIx2
        have hsepSplit :
            (array64 pP pool ⋆
             array64 (pTM + base * 8#64) (tmon.drop base.toNat) ⋆
             array64 pIx ix ⋆
             array64 pIx2 ix2 ⋆
             (array64 work hdr ⋆
              array64 pTM (tmon.take base.toNat) ⋆
              array64 pTC tcoef ⋆
              array64 pTmpM tmpMon ⋆
              array64 pTmpC tmpCoef ⋆ R)) mem := by
          rw [hbase_tmon] at hsep; exact bv64_sep_combine_split hsep
        have hdropV : ∀ k < n.toNat,
            MonValid pool mtop ((tmon.drop base.toNat).getD k 0#64).toNat := fun k hk => by
          have hbk_tm := bv64_idx_lt hbn hk htmL
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem
              (by rw [List.length_drop]; exact Nat.lt_sub_of_add_lt (Nat.add_comm _ _ ▸ hbk_tm)),
            Option.getD_some, List.getElem_drop, bv64_getElem_getD0 tmon hbk_tm rfl]
          exact hmonV k hk
      fcall hSort using hsepSplit
      rename_i ix' ix2' mem1 hix'L hix2'L hperm
      ftactic =>
        have hix'u : ix'.length = unit.toNat := hix'L.trans hixL
        have hix2'u : ix2'.length = unit.toNat := hix2'L.trans hix2L
        have hixBnd : ∀ u < n.toNat, (ix'.getD u 0#64).toNat < n.toNat :=
          perm_range_getD_lt (bv64_eq_len_le hnu hix'u) (bv64_lt_2p64 hu58 hnu) hperm
        have hwm1 : (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix' ix2' ⋆
            R) mem1 :=
          bv64WorkMem_of_ptrs hptrs hhL hpL htmL htcL htmpML htmpCL hix'u hix2'u hu64 hu58
            (by rw [hbase_tmon]; exact bv64_sep_combine_unsplit (by assumption))
        have hinitDen : CombineOutInvA pool tmon tcoef tmpMon tmpCoef ix' base.toNat n.toNat 0 0 :=
            by
          intro ctx
          simp only [polySlice_zero, polyDenA, BitVec.zero_add, List.drop_zero]
          have hgp := gatherTerms_perm tmon tcoef base.toNat hperm
          rw [polyDenA_perm ctx pool hgp,
            gatherTerms_range tmon tcoef base.toNat n.toNat
              (bv64_eq_len_le hbn htmL) (bv64_eq_len_le hbn htcL) (bv64_lt_2p64 hu58 hnu)]
        clear hsep hsepSplit hbase_tmon hm hperm hdropV
        refine wp_loop_inv (ts := [i64, i64])
          (fun (k, i, ()) ml =>
            ∃ (hdr' tm' tc' : List (BitVec 64)),
              (Bv64WorkMem work unit.toNat hdr' pool tmon tcoef tm' tc' ix' ix2' ⋆ R) ml ∧
              (∀ u, u ≠ 14 → u ≠ 15 → hdr'.getD u 0#64 = hdr.getD u 0#64) ∧
              i.toNat ≤ n.toNat ∧ k.toNat ≤ i.toNat ∧
              (∀ u < k.toNat, MonValid pool mtop (tm'.getD u 0#64).toNat) ∧
              CombineOutInvA pool tmon tcoef tm' tc' ix' base.toNat n.toNat i.toNat k.toNat)
          (fun (_, i, ()) _ => n.toNat - i.toNat)
          (fun J hJ => ?_) (fun J ((k : BitVec 64), (i : BitVec 64), ()) ml hi_inv ih => ?_)
        · sym =>
            fsteps
            tactic =>
              exact ⟨hdr, tmpMon, tmpCoef, hwm1, fun _ _ _ => rfl, Nat.zero_le _, Nat.le_refl _,
                fun _ hu => absurd hu (Nat.not_lt_zero _), hinitDen⟩
        · rcases hi_inv with ⟨hdr', tm', tc', hml, hhdrEq, hile, hki, htmV, houtDen⟩
          clear hwm1 hinitDen
          sym =>
            fsteps
            · ftactic =>
                have hilt : i.toNat < n.toNat := hc
              fcall hScan using hml
              rename_i j hdr'' mem2 hhdr2Eq hij hjn hm0V hgrp
              ftactic =>
                obtain ⟨hh2L, _, _, _, htm'L, htc'L, hix'L', hix2'L', _, _, hsep2⟩ :=
                  bv64WorkMem_to_ptrs hptrs hm
                have hhdrAll : ∀ u, u ≠ 14 → u ≠ 15 → hdr''.getD u 0#64 = hdr.getD u 0#64 :=
                  fun u h14 h15 => (hhdr2Eq u h14 h15).trans (hhdrEq u h14 h15)
                have hgrpInv : CombineGrpInvA pool tmon tcoef ix' base.toNat n.toNat i.toNat
                    j.toNat (hdr''.getD 14 0#64) (hdr''.getD 15 0#64) := hgrp
                clear hgrp hml hm
              fsteps
              · tactic => exact Nat.sub_lt_sub_left hilt hij
              · tactic =>
                  have hs0 : hdr''.getD 15 0#64 = 0#64 := by
                    rw [← bv64_getElem_getD0 hdr'' (hh2L ▸ by decide) rfl]; exact hc
                  rw [hs0] at hgrpInv
                  have hwm2 := bv64WorkMem_of_ptrs hptrs hh2L hpL htmL htcL htm'L htc'L
                    hix'L' hix2'L' hu64 hu58 hsep2
                  exact ⟨hdr'', tm', tc', hwm2, hhdrAll, hjn, Nat.le_trans hki (Nat.le_of_lt hij),
                    htmV, bv64_combine_outer_skip houtDen hgrpInv⟩
              · tactic => exact Nat.sub_lt_sub_left hilt hij
              · tactic =>
                  rename_i _ pk1 hpk1 _ _ m3 pk2 hpk2 _ _
                  exact bv64_combine_emit_step hptrs hh2L hpL htmL htcL htm'L htc'L hix'L'
                    hix2'L' hu64 hu58 (bv64_sep_assoc_l9 (by assumption)) hhdrAll hij hjn hnu hki
                    htmV hm0V houtDen hgrpInv hpk1 hpk2
            · ftactic =>
                have hieq : i.toNat = n.toNat := Nat.le_antisymm hile (Nat.not_lt.mp hc)
                obtain ⟨hh'L, _, _, _, htm'L, htc'L, hix'L', hix2'L', _, _, hsepEnd⟩ :=
                  bv64WorkMem_to_ptrs hptrs hml
                have hcopySep :
                    (array64 pTM tmon ⋆ array64 pTC tcoef ⋆ array64 pTmpM tm' ⋆ array64 pTmpC tc' ⋆
                     (array64 work hdr' ⋆ array64 pP pool ⋆ array64 pIx ix' ⋆
                      array64 pIx2 ix2' ⋆ R)) ml := bv64_sep_combine_copy hsepEnd
              fcall hCopy using hcopySep
              rename_i tmon' tcoef' mem3 htm1L htc1L htmpref htcpref htmcopy htccopy
              fsteps
              tactic =>
                exact bv64_combine_exit_post hptrs hh'L hpL (htm1L.trans htmL) (htc1L.trans htcL)
                  htm'L htc'L hix'L' hix2'L' hu64 hu58 (bv64_sep_combine_exit (by assumption))
                  hhdrEq hieq hki hbn htmV houtDen htmpref htcpref htmcopy htccopy hQ

/-! ## 4. `crp_bv64_op_neg_wp` & `crp_bv64_op_addsub_wp` -/

private theorem bv64_hdr_neg_slots {hdr : List (BitVec 64)} {sp : Nat}
    (hhL : hdr.length = 2048) (hsp1 : 1 ≤ sp) (hspLe : sp ≤ 64) :
    sp - 1 < 64 ∧ sp + 63 = 64 + (sp - 1) ∧ sp + 127 = 128 + (sp - 1) ∧
    sp + 63 < hdr.length ∧ sp + 127 < hdr.length := by
  omega

private theorem bv64_hdr_addsub_slots {hdr : List (BitVec 64)} {sp : Nat}
    (hhL : hdr.length = 2048) (hsp2 : 2 ≤ sp) (hspLe : sp ≤ 64) :
    sp - 2 < 64 ∧ sp - 1 < 64 ∧
    sp + 62 = 64 + (sp - 2) ∧ sp + 126 = 128 + (sp - 2) ∧ sp + 190 = 192 + (sp - 2) ∧
    sp + 63 = 64 + (sp - 1) ∧ sp + 127 = 128 + (sp - 1) ∧ sp + 191 = 192 + (sp - 1) ∧
    sp + 62 < hdr.length ∧ sp + 126 < hdr.length ∧ sp + 190 < hdr.length ∧
    sp + 63 < hdr.length ∧ sp + 127 < hdr.length ∧ sp + 191 < hdr.length := by
  omega

/-- Pure postcondition assembly for `crp_bv64_op_neg`. -/
private theorem bv64_op_neg_post {unit : Nat} {hdr pool tmon tcoef tm' tc' : List (BitVec 64)}
    {abase alen ttop : BitVec 64}
    (hhL : hdr.length = 2048) (hpL : pool.length = 2 * unit)
    (htmL : tmon.length = unit) (htm'L : tm'.length = unit)
    (htcL : tcoef.length = unit) (htc'L : tc'.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef)
    (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (hsp1 : 1 ≤ (hdr.getD 2 0#64).toNat)
    (habEq : abase = hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)
    (halEq : alen = hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)
    (httEq : ttop = hdr.getD 1 0#64)
    (hfit : ttop.toNat + alen.toNat ≤ unit) (hu58 : 2048 + 8 * unit < 2 ^ 58)
    (htmpref : tm'.take ttop.toNat = tmon.take ttop.toNat)
    (htcpref : tc'.take ttop.toNat = tcoef.take ttop.toNat)
    (hneg : ∀ u < alen.toNat,
      tm'.getD (ttop.toNat + u) 0#64 = tmon.getD (abase.toNat + u) 0#64 ∧
      tc'.getD (ttop.toNat + u) 0#64 = 0#64 - tcoef.getD (abase.toNat + u) 0#64) :
    let pk3 := ((hdr.set 1 (ttop + alen)).set (64 + ((hdr.getD 2 0#64).toNat - 1)) ttop).set
      (128 + ((hdr.getD 2 0#64).toNat - 1)) alen
    Bv64StateWf unit pk3 pool tm' tc' ∧
    Bv64IdealSound pk3 pool tm' tc' ∧
    Bv64Extends hdr pool tmon tcoef pk3 pool tm' tc' ∧
    pk3.getD 2 0#64 = hdr.getD 2 0#64 ∧
    pk3.getD 4 0#64 = hdr.getD 4 0#64 ∧
    (∀ s < (hdr.getD 2 0#64).toNat - 1,
      pk3.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
      pk3.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
      pk3.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
    (∀ ctx : Context (BitVec 64),
      bv64StkDen ctx pk3 pool tm' tc' ((hdr.getD 2 0#64).toNat - 1) =
        - bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1)) := by
  intro pk3
  have hspLe : (hdr.getD 2 0#64).toNat ≤ 64 := hwf.2.2.2.2.1
  have hsp1_lt64 : (hdr.getD 2 0#64).toNat - 1 < 64 := by omega
  have hsp1_lt_sp : (hdr.getD 2 0#64).toNat - 1 < (hdr.getD 2 0#64).toNat :=
    Nat.sub_lt hsp1 Nat.zero_lt_one
  have habnd : abase.toNat + alen.toNat ≤ ttop.toNat := by
    rw [habEq, halEq, httEq]
    exact (hwf.2.2.2.2.2.2.2.2.1 ((hdr.getD 2 0#64).toNat - 1) hsp1_lt_sp).1
  have htt_u : ttop.toNat ≤ unit := bv64_le_of_add_le hfit
  have hab_u : abase.toNat + alen.toNat ≤ unit := Nat.le_trans habnd htt_u
  have htt1 : (ttop + alen).toNat = ttop.toNat + alen.toNat :=
    bv64_add_toNat ttop alen (bv64_lt_2p64 hu58 hfit)
  obtain ⟨⟨hg0, hg3, hg4, hgHyp, hgStp⟩, _, hg1, hg2, hgTopB, hgTopL, hgIdAll, hgStkLt⟩ :=
    hdr_set3_neg_slots (hdr := hdr) (sp1 := (hdr.getD 2 0#64).toNat - 1)
      (v1 := ttop + alen) (v2 := ttop) (v3 := alen) hhL hsp1_lt64 (fun _ _ => rfl)
  have hext : Bv64Extends hdr pool tmon tcoef pk3 pool tm' tc' :=
    ⟨by rw [hg0]; exact Nat.le_refl _,
      by rw [hg1, htt1, httEq]; exact Nat.le_add_right _ _, rfl,
      by rw [← httEq]; exact htmpref, by rw [← httEq]; exact htcpref,
      hg3, by rw [hg4]; exact Nat.le_refl _, fun h _ => hgHyp h, fun t _ => hgStp t⟩
  have hwf' : Bv64StateWf unit pk3 pool tm' tc' := by
    rcases hwf with ⟨hm1, hmle, hp0, _, hsp, hnh, hns, hmV, hstk, hhyp, hstp⟩
    refine ⟨by rw [hg0]; exact hm1, by rw [hg0]; exact hmle, hp0,
      by rw [hg1, htt1]; exact hfit, by rw [hg2]; exact hsp, by rw [hg3]; exact hnh,
      by rw [hg4]; exact hns, ?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [hg0]; rw [hg1, htt1] at hk
      by_cases hkt : k < ttop.toNat
      · rw [← bv64_getElem_getD0 tm' (bv64_eq_len_lt (Nat.lt_of_lt_of_le hkt htt_u) htm'L) rfl,
          getElem_of_take_eq htmpref rfl hkt (bv64_eq_len_lt (Nat.lt_of_lt_of_le hkt htt_u) htm'L)
            (bv64_eq_len_lt (Nat.lt_of_lt_of_le hkt htt_u) htmL)]
        exact hmV k (httEq ▸ hkt)
      · have hku : k - ttop.toNat < alen.toNat := Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hkt) hk
        have hkeq : ttop.toNat + (k - ttop.toNat) = k := Nat.add_sub_of_le (Nat.not_lt.mp hkt)
        rw [← hkeq, (hneg (k - ttop.toNat) hku).1]
        exact hmV (abase.toNat + (k - ttop.toNat))
          (httEq ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hku abase.toNat) habnd)
    · intro s hs
      rw [hg2] at hs; rw [hg1, htt1, hgIdAll s (Nat.lt_of_lt_of_le hs hsp)]
      by_cases hlt : s < (hdr.getD 2 0#64).toNat - 1
      · obtain ⟨hs1, hs2, _⟩ := hgStkLt s hlt
        rw [hs1, hs2]
        have ⟨hb, hi⟩ := hstk s hs
        exact ⟨Nat.le_trans (httEq ▸ hb) (Nat.le_add_right _ _), hi⟩
      · have hse : s = (hdr.getD 2 0#64).toNat - 1 := by omega
        subst hse; rw [hgTopB, hgTopL]
        exact ⟨Nat.le_refl _, (hstk _ hs).2⟩
    · intro h hh
      rw [hg3] at hh; obtain ⟨h1, h2⟩ := hgHyp h
      rw [hg1, htt1, h1, h2]; exact Nat.le_trans (httEq ▸ hhyp h hh) (Nat.le_add_right _ _)
    · intro t ht
      rw [hg4] at ht; obtain ⟨t1, t2⟩ := hgStp t
      rw [hg1, htt1, t1, t2]; exact Nat.le_trans (httEq ▸ hstp t ht) (Nat.le_add_right _ _)
  have htopDen : ∀ ctx : Context (BitVec 64),
      bv64StkDen ctx pk3 pool tm' tc' ((hdr.getD 2 0#64).toNat - 1) =
        - bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1) := by
    intro ctx
    unfold bv64StkDen
    rw [hgTopB, hgTopL, ← habEq, ← halEq]
    have hps := polySlice_neg_of_getD (bv64_eq_len_le hfit htm'L) (bv64_eq_len_le hfit htc'L)
      (bv64_eq_len_le hab_u htmL) (bv64_eq_len_le hab_u htcL)
      (fun u hu => (hneg u hu).1) (fun u hu => (hneg u hu).2)
    rw [hps, polyDenA_neg]
  have hideal' : Bv64IdealSound pk3 pool tm' tc' := by
    intro ctx hhyps
    have hhyps0 : ∀ h < (hdr.getD 3 0#64).toNat,
        bv64HypDen ctx hdr pool tmon tcoef h = 0#64 := fun h hh => by
      have h1 := hhyps h (hg3 ▸ hh)
      rwa [bv64Extends_hypDen hwf hpL hpL htmL htm'L htcL htc'L hext hwf' hh ctx] at h1
    have ⟨hstk0, hstp0⟩ := hideal ctx hhyps0
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hg2] at hs; rw [hgIdAll s (Nat.lt_of_lt_of_le hs hwf.2.2.2.2.1)] at hid
      by_cases hlt : s < (hdr.getD 2 0#64).toNat - 1
      · obtain ⟨hs1, hs2, _⟩ := hgStkLt s hlt
        rw [bv64Extends_stkDen hwf hpL hpL htmL htm'L htcL htc'L hext hwf' hs hs1 hs2 ctx]
        exact hstk0 s hs hid
      · have hse : s = (hdr.getD 2 0#64).toNat - 1 := by omega
        subst hse; rw [htopDen ctx, hstk0 _ hs hid]; decide
    · rw [hg4] at ht
      rw [bv64Extends_stepDen hwf hpL hpL htmL htm'L htcL htc'L hext hwf' ht ctx]
      exact hstp0 t ht
  exact ⟨hwf', hideal', hext, hg2, hg4, hgStkLt, htopDen⟩

private theorem bv64_op_neg_step
    {tmon tcoef tm' tc' pk1 pk2 : List (BitVec 64)}
    {unit abase alen ttop i : BitVec 64}
    (htmL : tmon.length = unit.toNat) (htcL : tcoef.length = unit.toNat)
    (htm'L : tm'.length = unit.toNat) (htc'L : tc'.length = unit.toNat)
    (hu58 : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hfit0 : ttop.toNat + alen.toNat ≤ unit.toNat) (habnd : abase.toNat + alen.toNat ≤ ttop.toNat)
    (hilt : i.toNat < alen.toNat)
    (htmpref : tm'.take ttop.toNat = tmon.take ttop.toNat)
    (htcpref : tc'.take ttop.toNat = tcoef.take ttop.toNat)
    (hneg : ∀ u < i.toNat,
      tm'.getD (ttop.toNat + u) 0#64 = tmon.getD (abase.toNat + u) 0#64 ∧
      tc'.getD (ttop.toNat + u) 0#64 = 0#64 - tcoef.getD (abase.toNat + u) 0#64)
    {hva : abase.toNat + i.toNat < tm'.length} {hvc : abase.toNat + i.toNat < tc'.length}
    (hpk1 : pk1 = tm'.set (ttop.toNat + i.toNat) (tm'[abase.toNat + i.toNat]'hva))
    (hpk2 : pk2 = tc'.set (ttop.toNat + i.toNat) (0#64 - tc'[abase.toNat + i.toNat]'hvc)) :
    pk1.length = unit.toNat ∧ pk2.length = unit.toNat ∧
    (i + 1).toNat ≤ alen.toNat ∧
    pk1.take ttop.toNat = tmon.take ttop.toNat ∧
    pk2.take ttop.toNat = tcoef.take ttop.toNat ∧
    (∀ u < (i + 1).toNat,
      pk1.getD (ttop.toNat + u) 0#64 = tmon.getD (abase.toNat + u) 0#64 ∧
      pk2.getD (ttop.toNat + u) 0#64 = 0#64 - tcoef.getD (abase.toNat + u) 0#64) := by
  have hab_tt : abase.toNat + i.toNat < ttop.toNat :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hilt _) habnd
  have hab_tm : abase.toNat + i.toNat < tmon.length :=
    bv64_idx_lt (Nat.le_trans habnd (bv64_le_of_add_le hfit0)) hilt htmL
  have hab_tc : abase.toNat + i.toNat < tcoef.length :=
    bv64_idx_lt (Nat.le_trans habnd (bv64_le_of_add_le hfit0)) hilt htcL
  have htti_tm : ttop.toNat + i.toNat < tm'.length := bv64_idx_lt hfit0 hilt htm'L
  have htti_tc : ttop.toNat + i.toNat < tc'.length := bv64_idx_lt hfit0 hilt htc'L
  have hsrcM : tm'[abase.toNat + i.toNat]'hva = tmon.getD (abase.toNat + i.toNat) 0#64 :=
    getElem_of_take_eq htmpref rfl hab_tt hva hab_tm
  have hsrcC : tc'[abase.toNat + i.toNat]'hvc = tcoef.getD (abase.toNat + i.toNat) 0#64 :=
    getElem_of_take_eq htcpref rfl hab_tt hvc hab_tc
  have hpk1' : pk1 = tm'.set (ttop.toNat + i.toNat) (tmon.getD (abase.toNat + i.toNat) 0#64) :=
    hpk1.trans (by rw [hsrcM])
  have hpk2' : pk2 = tc'.set (ttop.toNat + i.toNat)
      (0#64 - tcoef.getD (abase.toNat + i.toNat) 0#64) :=
    hpk2.trans (by rw [hsrcC])
  have hi1 : (i + 1).toNat = i.toNat + 1 :=
    bv64_add1_toNat i (bv64_lt_2p64 hu58 (Nat.le_trans (Nat.succ_le_of_lt hilt)
      (Nat.le_trans (Nat.le_add_left _ _) hfit0)))
  refine ⟨by rw [hpk1', List.length_set, htm'L], by rw [hpk2', List.length_set, htc'L],
    hi1 ▸ Nat.succ_le_of_lt hilt,
    by rw [hpk1', bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htmpref,
    by rw [hpk2', bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htcpref, ?_⟩
  intro u hu
  rw [hi1] at hu
  rw [hpk1', hpk2']
  by_cases hlt : u < i.toNat
  · rw [bv64_getD_set_ne _ _ _ _ (fun h => Nat.ne_of_lt (Nat.add_lt_add_left hlt _) h.symm),
      bv64_getD_set_ne _ _ _ _ (fun h => Nat.ne_of_lt (Nat.add_lt_add_left hlt _) h.symm)]
    exact hneg u hlt
  · have hue : u = i.toNat := bv64_eq_of_lt_succ_not_lt hu hlt
    subst hue
    rw [bv64_getD_set_self _ _ _ htti_tm, bv64_getD_set_self _ _ _ htti_tc]
    exact ⟨rfl, rfl⟩

/-- `crp_bv64_op_neg` satisfies `bv64OpNegSpec`. -/
public theorem crp_bv64_op_neg_wp (Γ : Env) :
    ∀ xs m Q X, bv64OpNegSpec xs m Q X → Func.wp Γ crp_bv64_op_neg_body xs m Q X := by
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, R, hm, hwf, hideal, hQ⟩
  obtain ⟨hhL, hpL, htmL, htcL, htmpML, htmpCL, hixL, hix2L, hu64, hu58, hsep⟩ :=
    bv64WorkMem_to_sep hm
  dsimp only [bv64PtrPool, bv64PtrTmon, bv64PtrTcoef, bv64PtrTmpMon, bv64PtrTmpCoef,
    bv64PtrIx, bv64PtrIx2] at hsep
  have h2_hdr : 2 < hdr.length := hhL ▸ by decide
  have h1_hdr : 1 < hdr.length := hhL ▸ by decide
  have hspLe0 : (hdr[2]'h2_hdr).toNat ≤ 64 := by
    rw [bv64_getElem_getD0 hdr h2_hdr rfl]; exact hwf.2.2.2.2.1
  unfold Func.wp crp_bv64_op_neg_body
  dsimp only
  sym =>
    fsteps
    · tactic => exact hQ 0#64 hdr tmon tcoef mem hm (fun h => absurd rfl h)
    · tactic => exact hQ 0#64 hdr tmon tcoef mem hm (fun h => absurd rfl h)
    · tactic =>
        rename_i hcSp
        have hspEq0 : hdr[2]'h2_hdr = hdr.getD 2 0#64 :=
          bv64_getElem_getD0 hdr h2_hdr rfl
        have hsp1_el : 1 ≤ (hdr[2]'h2_hdr).toNat := Nat.not_lt.mp hcSp
        have hsp1 : 1 ≤ (hdr.getD 2 0#64).toNat := hspEq0 ▸ hsp1_el
        obtain ⟨_, h63_0, h127_0, h63_lt, h127_lt⟩ :=
          bv64_hdr_neg_slots hhL hsp1_el hspLe0
        have h63_d : (hdr[2]'h2_hdr).toNat + 63 = 64 + ((hdr.getD 2 0#64).toNat - 1) :=
          h63_0.trans (congrArg (fun x : BitVec 64 => 64 + (x.toNat - 1)) hspEq0)
        have h127_d : (hdr[2]'h2_hdr).toNat + 127 = 128 + ((hdr.getD 2 0#64).toNat - 1) :=
          h127_0.trans (congrArg (fun x : BitVec 64 => 128 + (x.toNat - 1)) hspEq0)
        have htt_eq_d : hdr[1]'h1_hdr = hdr.getD 1 0#64 := bv64_getElem_getD0 hdr h1_hdr rfl
        have htt_le_u : (hdr[1]'h1_hdr).toNat ≤ unit.toNat := htt_eq_d ▸ hwf.2.2.2.1
        have hfit0 : (hdr[1]'h1_hdr).toNat + (hdr[(hdr[2]'h2_hdr).toNat + 127]'h127_lt).toNat ≤
            unit.toNat := by
          change ¬(unit - hdr[1]'h1_hdr).toNat <
            (hdr[(hdr[2]'h2_hdr).toNat + 127]'h127_lt).toNat at hc
          rw [BitVec.toNat_sub_of_le htt_le_u] at hc
          omega
        generalize habV : hdr[(hdr[2]'h2_hdr).toNat + 63]'h63_lt = abase
        generalize halV : hdr[(hdr[2]'h2_hdr).toNat + 127]'h127_lt = alen at hfit0 ⊢
        generalize httV : hdr[1]'h1_hdr = ttop at hfit0 ⊢
        generalize hspV : hdr[2]'h2_hdr = sp
        have hspEq : sp = hdr.getD 2 0#64 := hspV.symm.trans hspEq0
        have habEq : abase = hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
          habV.symm.trans (bv64_getElem_getD0 hdr h63_lt h63_d)
        have halEq : alen = hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
          halV.symm.trans (bv64_getElem_getD0 hdr h127_lt h127_d)
        have httEq : ttop = hdr.getD 1 0#64 := httV.symm.trans htt_eq_d
        have habnd : abase.toNat + alen.toNat ≤ ttop.toNat := by
          rw [habEq, halEq, httEq]
          exact (hwf.2.2.2.2.2.2.2.2.1 ((hdr.getD 2 0#64).toNat - 1)
            (Nat.sub_lt hsp1 Nat.zero_lt_one)).1
        generalize hpIx2 : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 + unit * 8 +
            unit * 8 + unit * 8 = pIx2 at hsep ⊢
        generalize hpIx : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 + unit * 8 +
            unit * 8 = pIx at hsep ⊢
        generalize hpTmpC : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 +
            unit * 8 = pTmpC at hsep ⊢
        generalize hpTmpM : work + 2048 * 8 + 2 * unit * 8 + unit * 8 +
            unit * 8 = pTmpM at hsep ⊢
        generalize hpTC : work + 2048 * 8 + 2 * unit * 8 + unit * 8 = pTC at hsep ⊢
        generalize hpTM : work + 2048 * 8 + 2 * unit * 8 = pTM at hsep ⊢
        generalize hpP : work + 2048 * 8 = pP at hsep ⊢
        have hptrs : Bv64PtrsEq work unit pP pTM pTC pTmpM pTmpC pIx pIx2 :=
          ⟨hpP.symm, hpTM.symm, hpTC.symm, hpTmpM.symm, hpTmpC.symm, hpIx.symm, hpIx2.symm⟩
        clear hpP hpTM hpTC hpTmpM hpTmpC hpIx hpIx2 hm hspEq0 htt_eq_d htt_le_u
          habV halV httV hcSp hc hspLe0 hsp1_el h63_0 h127_0
        refine wp_loop_inv (ts := [i64])
          (fun (i, ()) ml =>
            ∃ (tm' tc' : List (BitVec 64)),
              tm'.length = unit.toNat ∧ tc'.length = unit.toNat ∧
              (array64 work hdr ⋆ array64 pP pool ⋆ array64 pTM tm' ⋆ array64 pTC tc' ⋆
               array64 pTmpM tmpMon ⋆ array64 pTmpC tmpCoef ⋆ array64 pIx ix ⋆
               array64 pIx2 ix2 ⋆ R) ml ∧
              i.toNat ≤ alen.toNat ∧
              tm'.take ttop.toNat = tmon.take ttop.toNat ∧
              tc'.take ttop.toNat = tcoef.take ttop.toNat ∧
              (∀ u < i.toNat,
                tm'.getD (ttop.toNat + u) 0#64 = tmon.getD (abase.toNat + u) 0#64 ∧
                tc'.getD (ttop.toNat + u) 0#64 = 0#64 - tcoef.getD (abase.toNat + u) 0#64))
          (fun (i, ()) _ => alen.toNat - i.toNat)
          (fun J hJ => ?_) (fun J ((i : BitVec 64), ()) ml hi_inv ih => ?_)
        · sym =>
            fsteps
            tactic =>
              exact ⟨tmon, tcoef, htmL, htcL, hsep, Nat.zero_le _, rfl, rfl,
                fun _ hu => absurd hu (Nat.not_lt_zero _)⟩
        · rcases hi_inv with ⟨tm', tc', htm'L, htc'L, hml, hile, htmpref, htcpref, hneg⟩
          clear hsep
          sym =>
            fsteps
            · tactic => exact bv64_dec_measure hc
            · tactic =>
                rename_i _ pk1 hpk1 _ _ m2 pk2 hpk2 _ _
                have hst := bv64_op_neg_step htmL htcL htm'L htc'L hu58 hfit0 habnd hc
                  htmpref htcpref hneg hpk1 hpk2
                exact ⟨pk1, pk2, hst.1, hst.2.1, bv64_sep_assoc_l9 (by assumption), hst.2.2.1,
                  hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2⟩
            · tactic =>
                rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ m3 pk3 hpk3 _ _
                have hieq : i.toNat = alen.toNat := Nat.le_antisymm hile (Nat.not_lt.mp hc)
                rw [hieq] at hneg
                have hpk3' : pk3 = ((hdr.set 1 (ttop + alen)).set
                    (64 + ((hdr.getD 2 0#64).toNat - 1)) ttop).set
                    (128 + ((hdr.getD 2 0#64).toNat - 1)) alen := by
                  rw [hpk3, hpk2, hpk1, ← hspV, h63_d, h127_d]
                have hpk3L : pk3.length = 2048 := by
                  rw [hpk3', List.length_set, List.length_set, List.length_set, hhL]
                have hwm3 : (Bv64WorkMem work unit.toNat pk3 pool tm' tc' tmpMon tmpCoef ix ix2 ⋆
                    R) m3 :=
                  bv64WorkMem_of_ptrs hptrs hpk3L hpL htm'L htc'L htmpML htmpCL hixL hix2L hu64 hu58
                    (bv64_sep_assoc_l9 (by assumption))
                have hpost := bv64_op_neg_post hhL hpL htmL htm'L htcL htc'L hwf hideal hsp1
                  habEq halEq httEq hfit0 hu58 htmpref htcpref hneg
                rw [← hpk3'] at hpost
                exact hQ 1#64 pk3 tm' tc' m3 hwm3 fun _ => ⟨hsp1, hpost⟩

/-- Pure postcondition assembly for `crp_bv64_op_addsub`. -/
private theorem bv64_op_addsub_post {unit : Nat}
    {hdr hdr' pool tmon tcoef tm1 tc1 tm2 tc2 tmon' tcoef' : List (BitVec 64)}
    {abase alen aid bbase blen bid ttop k neg_b : BitVec 64}
    (hh'L : hdr'.length = 2048) (hpL : pool.length = 2 * unit)
    (htmL : tmon.length = unit) (htm1L : tm1.length = unit) (htm2L : tm2.length = unit)
    (htm'L : tmon'.length = unit) (htcL : tcoef.length = unit) (htc1L : tc1.length = unit)
    (htc2L : tc2.length = unit) (htc'L : tcoef'.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef)
    (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (hsp2 : 2 ≤ (hdr.getD 2 0#64).toNat)
    (habEq : abase = hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 2)) 0#64)
    (halEq : alen = hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 2)) 0#64)
    (haiEq : aid = hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 2)) 0#64)
    (hbbEq : bbase = hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)
    (hblEq : blen = hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)
    (hbiEq : bid = hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)
    (httEq : ttop = hdr.getD 1 0#64)
    (hfit : ttop.toNat + alen.toNat + blen.toNat ≤ unit) (hu58 : 2048 + 8 * unit < 2 ^ 58)
    (hhdr'Eq : ∀ u, u ≠ 14 → u ≠ 15 → hdr'.getD u 0#64 = hdr.getD u 0#64)
    (hkLe : k.toNat ≤ (alen + blen).toNat)
    (htmPrefAll : tmon'.take ttop.toNat = tmon.take ttop.toNat)
    (htcPrefAll : tcoef'.take ttop.toNat = tcoef.take ttop.toNat)
    (htmpref2 : tm2.take (ttop.toNat + alen.toNat) = tm1.take (ttop.toNat + alen.toNat))
    (htcpref2 : tc2.take (ttop.toNat + alen.toNat) = tc1.take (ttop.toNat + alen.toNat))
    (hcopyA : ∀ u < alen.toNat,
      tm1.getD (ttop.toNat + u) 0#64 = tmon.getD (abase.toNat + u) 0#64 ∧
      tc1.getD (ttop.toNat + u) 0#64 = tcoef.getD (abase.toNat + u) 0#64)
    (hcopyB : ∀ u < blen.toNat,
      tm2.getD (ttop.toNat + alen.toNat + u) 0#64 = tmon.getD (bbase.toNat + u) 0#64 ∧
      tc2.getD (ttop.toNat + alen.toNat + u) 0#64 =
        if neg_b ≠ 0#64 then 0#64 - tcoef.getD (bbase.toNat + u) 0#64
        else tcoef.getD (bbase.toNat + u) 0#64)
    (hmonV3 : ∀ j < k.toNat, MonValid pool (hdr.getD 0 0#64).toNat
      (tmon'.getD (ttop.toNat + j) 0#64).toNat)
    (hcombDen : ∀ ctx : Context (BitVec 64),
      polyDenA ctx pool (polySlice tmon' tcoef' ttop.toNat k.toNat) =
        polyDenA ctx pool (polySlice tm2 tc2 ttop.toNat (alen + blen).toNat)) :
    let pk5 := ((((hdr'.set 1 (ttop + k)).set 2 (hdr.getD 2 0#64 - 1#64)).set
      (64 + ((hdr.getD 2 0#64).toNat - 2)) ttop).set
      (128 + ((hdr.getD 2 0#64).toNat - 2)) k).set
      (192 + ((hdr.getD 2 0#64).toNat - 2)) (aid &&& bid)
    Bv64StateWf unit pk5 pool tmon' tcoef' ∧
    Bv64IdealSound pk5 pool tmon' tcoef' ∧
    Bv64Extends hdr pool tmon tcoef pk5 pool tmon' tcoef' ∧
    (pk5.getD 2 0#64).toNat = (hdr.getD 2 0#64).toNat - 1 ∧
    pk5.getD 4 0#64 = hdr.getD 4 0#64 ∧
    (∀ s < (hdr.getD 2 0#64).toNat - 2,
      pk5.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
      pk5.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
      pk5.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
    (∀ ctx : Context (BitVec 64),
      bv64StkDen ctx pk5 pool tmon' tcoef' ((hdr.getD 2 0#64).toNat - 2) =
        if neg_b ≠ 0#64 then
          bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 2) -
            bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1)
        else
          bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 2) +
            bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1)) := by
  intro pk5
  have hspLe : (hdr.getD 2 0#64).toNat ≤ 64 := hwf.2.2.2.2.1
  have hsp2_lt64 : (hdr.getD 2 0#64).toNat - 2 < 64 := by omega
  have hsp1_lt64 : (hdr.getD 2 0#64).toNat - 1 < 64 := by omega
  have hsp2_lt_sp : (hdr.getD 2 0#64).toNat - 2 < (hdr.getD 2 0#64).toNat :=
    Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) (by decide)
  have hsp1_lt_sp : (hdr.getD 2 0#64).toNat - 1 < (hdr.getD 2 0#64).toNat :=
    Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) (by decide)
  have haInfo := hwf.2.2.2.2.2.2.2.2.1 ((hdr.getD 2 0#64).toNat - 2) hsp2_lt_sp
  have hbInfo := hwf.2.2.2.2.2.2.2.2.1 ((hdr.getD 2 0#64).toNat - 1) hsp1_lt_sp
  have habnd : abase.toNat + alen.toNat ≤ ttop.toNat := by rw [habEq, halEq, httEq]; exact haInfo.1
  have hbbnd : bbase.toNat + blen.toNat ≤ ttop.toNat := by rw [hbbEq, hblEq, httEq]; exact hbInfo.1
  have htt_alen : ttop.toNat + alen.toNat ≤ unit := bv64_le_of_add_le hfit
  have htt_u : ttop.toNat ≤ unit := bv64_le_of_add_le htt_alen
  have hab_u : abase.toNat + alen.toNat ≤ unit := Nat.le_trans habnd htt_u
  have hbb_u : bbase.toNat + blen.toNat ≤ unit := Nat.le_trans hbbnd htt_u
  have hal_bl_lt : alen.toNat + blen.toNat < 2 ^ 64 :=
    bv64_lt_2p64 hu58 (Nat.le_trans (Nat.le_add_left _ ttop.toNat) (Nat.add_assoc _ _ _ ▸ hfit))
  have habLen : (alen + blen).toNat = alen.toNat + blen.toNat := bv64_add_toNat alen blen hal_bl_lt
  have hk_fit : ttop.toNat + k.toNat ≤ unit :=
    Nat.le_trans (Nat.add_le_add_left (habLen ▸ hkLe) _) (Nat.add_assoc _ _ _ ▸ hfit)
  have httNew : (ttop + k).toNat = ttop.toNat + k.toNat :=
    bv64_add_toNat ttop k (bv64_lt_2p64 hu58 hk_fit)
  obtain ⟨⟨hg0, hg3, hg4, hgHyp, hgStp⟩, _, hg1, hg2, hgTopB, hgTopL, hgTopI, hgStkLt⟩ :=
    hdr_set5_addsub_slots (hdr := hdr) (sp2 := (hdr.getD 2 0#64).toNat - 2)
      (v1 := ttop + k) (v2 := hdr.getD 2 0#64 - 1#64)
      (v3 := ttop) (v4 := k) (v5 := aid &&& bid) hh'L hsp2_lt64
      (fun u _ _ _ h14 h15 => hhdr'Eq u h14 h15)
  have hspNew : (pk5.getD 2 0#64).toNat = (hdr.getD 2 0#64).toNat - 1 := by
    rw [hg2]; exact bv64_sub_ofNat_toNat _ 1 (Nat.le_trans (by decide) hsp2)
  have hext : Bv64Extends hdr pool tmon tcoef pk5 pool tmon' tcoef' :=
    ⟨by rw [hg0]; exact Nat.le_refl _,
      by rw [hg1, httNew, httEq]; exact Nat.le_add_right _ _, rfl,
      by rw [← httEq]; exact htmPrefAll, by rw [← httEq]; exact htcPrefAll,
      hg3, by rw [hg4]; exact Nat.le_refl _, fun h _ => hgHyp h, fun t _ => hgStp t⟩
  have haid01 : aid = 0#64 ∨ aid = 1#64 := by rw [haiEq]; exact haInfo.2
  have hbid01 : bid = 0#64 ∨ bid = 1#64 := by rw [hbiEq]; exact hbInfo.2
  have hband := bv64_band_ideal_eq1 haid01 hbid01
  have hwf' : Bv64StateWf unit pk5 pool tmon' tcoef' := by
    rcases hwf with ⟨hm1, hmle, hp0, _, hsp, hnh, hns, hmV, hstk, hhyp, hstp⟩
    refine ⟨by rw [hg0]; exact hm1, by rw [hg0]; exact hmle, hp0,
      by rw [hg1, httNew]; exact hk_fit, by rw [hspNew]; exact Nat.le_trans (Nat.sub_le _ _) hsp,
      by rw [hg3]; exact hnh, by rw [hg4]; exact hns, ?_, ?_, ?_, ?_⟩
    · intro u hu
      rw [hg0]; rw [hg1, httNew] at hu
      by_cases hut : u < ttop.toNat
      · rw [← bv64_getElem_getD0 tmon'
            (bv64_eq_len_lt (Nat.lt_of_lt_of_le hut htt_u) htm'L) rfl,
          getElem_of_take_eq htmPrefAll rfl hut
            (bv64_eq_len_lt (Nat.lt_of_lt_of_le hut htt_u) htm'L)
            (bv64_eq_len_lt (Nat.lt_of_lt_of_le hut htt_u) htmL)]
        exact hmV u (httEq ▸ hut)
      · have h1 := hmonV3 (u - ttop.toNat) (Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hut) hu)
        have hue : ttop.toNat + (u - ttop.toNat) = u := Nat.add_sub_of_le (Nat.not_lt.mp hut)
        rwa [hue] at h1
    · intro s hs
      rw [hspNew] at hs; rw [hg1, httNew]
      by_cases hlt : s < (hdr.getD 2 0#64).toNat - 2
      · obtain ⟨hs1, hs2, hs3⟩ := hgStkLt s hlt
        rw [hs1, hs2, hs3]
        have ⟨hb, hi⟩ := hstk s (Nat.lt_of_lt_of_le hs (Nat.sub_le _ _))
        exact ⟨Nat.le_trans (httEq ▸ hb) (Nat.le_add_right _ _), hi⟩
      · have hse : s = (hdr.getD 2 0#64).toNat - 2 := by omega
        subst hse; rw [hgTopB, hgTopL, hgTopI]
        exact ⟨Nat.le_refl _, hband.1⟩
    · intro h hh
      rw [hg3] at hh; obtain ⟨h1, h2⟩ := hgHyp h
      rw [hg1, httNew, h1, h2]; exact Nat.le_trans (httEq ▸ hhyp h hh) (Nat.le_add_right _ _)
    · intro t ht
      rw [hg4] at ht; obtain ⟨t1, t2⟩ := hgStp t
      rw [hg1, httNew, t1, t2]; exact Nat.le_trans (httEq ▸ hstp t ht) (Nat.le_add_right _ _)
  have htopDen : ∀ ctx : Context (BitVec 64),
      bv64StkDen ctx pk5 pool tmon' tcoef' ((hdr.getD 2 0#64).toNat - 2) =
        if neg_b ≠ 0#64 then
          bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 2) -
            bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1)
        else
          bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 2) +
            bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1) := by
    intro ctx
    unfold bv64StkDen
    have htt_ab_tm2 : ttop.toNat + alen.toNat + blen.toNat ≤ tm2.length :=
      bv64_eq_len_le hfit htm2L
    have htt_ab_tc2 : ttop.toNat + alen.toNat + blen.toNat ≤ tc2.length :=
      bv64_eq_len_le hfit htc2L
    rw [hgTopB, hgTopL, ← habEq, ← halEq, ← hbbEq, ← hblEq, hcombDen ctx,
      habLen, polySlice_split tm2 tc2 ttop.toNat alen.toNat blen.toNat htt_ab_tm2 htt_ab_tc2,
      polyDenA_append]
    have hpsA : polySlice tm2 tc2 ttop.toNat alen.toNat =
        polySlice tmon tcoef abase.toNat alen.toNat := by
      apply polySlice_eq_of_getD (bv64_eq_len_le htt_alen htm2L) (bv64_eq_len_le htt_alen htc2L)
        (bv64_eq_len_le hab_u htmL) (bv64_eq_len_le hab_u htcL)
      · intro u hu
        rw [← bv64_getElem_getD0 tm2 (bv64_idx_lt htt_alen hu htm2L) rfl,
          getElem_of_take_eq htmpref2 rfl (Nat.add_lt_add_left hu _) (bv64_idx_lt htt_alen hu htm2L)
            (bv64_idx_lt htt_alen hu htm1L),
          (hcopyA u hu).1]
      · intro u hu
        rw [← bv64_getElem_getD0 tc2 (bv64_idx_lt htt_alen hu htc2L) rfl,
          getElem_of_take_eq htcpref2 rfl (Nat.add_lt_add_left hu _) (bv64_idx_lt htt_alen hu htc2L)
            (bv64_idx_lt htt_alen hu htc1L),
          (hcopyA u hu).2]
    rw [hpsA]
    split
    · rename_i hneg
      have hpsB : polySlice tm2 tc2 (ttop.toNat + alen.toNat) blen.toNat =
          (polySlice tmon tcoef bbase.toNat blen.toNat).map (fun t => (t.1, -t.2)) :=
        polySlice_neg_of_getD (bv64_eq_len_le hfit htm2L) (bv64_eq_len_le hfit htc2L)
          (bv64_eq_len_le hbb_u htmL) (bv64_eq_len_le hbb_u htcL)
          (fun u hu => (hcopyB u hu).1)
          (fun u hu => by
            have h := (hcopyB u hu).2
            split at h <;> first | exact h | exact absurd hneg ‹_›)
      rw [hpsB, polyDenA_neg, BitVec.sub_eq_add_neg]
    · rename_i hneg
      have hpsB : polySlice tm2 tc2 (ttop.toNat + alen.toNat) blen.toNat =
          polySlice tmon tcoef bbase.toNat blen.toNat :=
        polySlice_eq_of_getD (bv64_eq_len_le hfit htm2L) (bv64_eq_len_le hfit htc2L)
          (bv64_eq_len_le hbb_u htmL) (bv64_eq_len_le hbb_u htcL)
          (fun u hu => (hcopyB u hu).1)
          (fun u hu => by
            have h := (hcopyB u hu).2
            split at h <;> first | exact absurd ‹_› hneg | exact h)
      rw [hpsB]
  have hideal' : Bv64IdealSound pk5 pool tmon' tcoef' := by
    intro ctx hhyps
    have hhyps0 : ∀ h < (hdr.getD 3 0#64).toNat,
        bv64HypDen ctx hdr pool tmon tcoef h = 0#64 := fun h hh => by
      have h1 := hhyps h (hg3 ▸ hh)
      rwa [bv64Extends_hypDen hwf hpL hpL htmL htm'L htcL htc'L hext hwf' hh ctx] at h1
    have ⟨hstk0, hstp0⟩ := hideal ctx hhyps0
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hspNew] at hs
      by_cases hlt : s < (hdr.getD 2 0#64).toNat - 2
      · obtain ⟨hs1, hs2, hs3⟩ := hgStkLt s hlt
        rw [hs3] at hid
        rw [bv64Extends_stkDen hwf hpL hpL htmL htm'L htcL htc'L hext hwf'
          (Nat.lt_of_lt_of_le hs (Nat.sub_le _ _)) hs1 hs2 ctx]
        exact hstk0 s (Nat.lt_of_lt_of_le hs (Nat.sub_le _ _)) hid
      · have hse : s = (hdr.getD 2 0#64).toNat - 2 := by omega
        subst hse; rw [hgTopI] at hid
        have ⟨ha1, hb1⟩ := hband.2.mp hid
        rw [haiEq] at ha1; rw [hbiEq] at hb1
        have hda := hstk0 ((hdr.getD 2 0#64).toNat - 2) hsp2_lt_sp ha1
        have hdb := hstk0 ((hdr.getD 2 0#64).toNat - 1) hsp1_lt_sp hb1
        rw [htopDen ctx, hda, hdb]; split <;> decide
    · rw [hg4] at ht
      rw [bv64Extends_stepDen hwf hpL hpL htmL htm'L htcL htc'L hext hwf' ht ctx]
      exact hstp0 t ht
  exact ⟨hwf', hideal', hext, hspNew, hg4, hgStkLt, htopDen⟩

private theorem bv64_addsub_loop2_step
    {tmon tcoef tm1 tc1 tm2 tc2 : List (BitVec 64)}
    {unit ttop alen bbase blen j neg_b : BitVec 64}
    (htmL : tmon.length = unit.toNat) (_htcL : tcoef.length = unit.toNat)
    (htm2L : tm2.length = unit.toNat) (htc2L : tc2.length = unit.toNat)
    (hu58 : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hfit0 : ttop.toNat + alen.toNat + blen.toNat ≤ unit.toNat)
    (hbbnd : bbase.toNat + blen.toNat ≤ ttop.toNat)
    (hjlt : j.toNat < blen.toNat)
    (htmpref1 : tm1.take ttop.toNat = tmon.take ttop.toNat)
    (htmpref2 : tm2.take (ttop.toNat + alen.toNat) = tm1.take (ttop.toNat + alen.toNat))
    (htcpref2 : tc2.take (ttop.toNat + alen.toNat) = tc1.take (ttop.toNat + alen.toNat))
    (hcopyB : ∀ u < j.toNat,
      tm2.getD (ttop.toNat + alen.toNat + u) 0#64 = tmon.getD (bbase.toNat + u) 0#64 ∧
      tc2.getD (ttop.toNat + alen.toNat + u) 0#64 =
        if neg_b ≠ 0#64 then 0#64 - tcoef.getD (bbase.toNat + u) 0#64
        else tcoef.getD (bbase.toNat + u) 0#64)
    {pk1 pk2 : List (BitVec 64)} {cv : BitVec 64}
    {hvm : bbase.toNat + j.toNat < tm2.length}
    (hcv : cv = if neg_b ≠ 0#64 then 0#64 - tcoef.getD (bbase.toNat + j.toNat) 0#64
      else tcoef.getD (bbase.toNat + j.toNat) 0#64)
    (hpk1 : pk1 =
      tm2.set (alen.toNat + ttop.toNat + j.toNat) (tm2[bbase.toNat + j.toNat]'hvm))
    (hpk2 : pk2 = tc2.set (alen.toNat + ttop.toNat + j.toNat) cv) :
    pk1.length = unit.toNat ∧ pk2.length = unit.toNat ∧
    (j + 1).toNat ≤ blen.toNat ∧
    pk1.take (ttop.toNat + alen.toNat) = tm1.take (ttop.toNat + alen.toNat) ∧
    pk2.take (ttop.toNat + alen.toNat) = tc1.take (ttop.toNat + alen.toNat) ∧
    (∀ u < (j + 1).toNat,
      pk1.getD (ttop.toNat + alen.toNat + u) 0#64 = tmon.getD (bbase.toNat + u) 0#64 ∧
      pk2.getD (ttop.toNat + alen.toNat + u) 0#64 =
        if neg_b ≠ 0#64 then 0#64 - tcoef.getD (bbase.toNat + u) 0#64
        else tcoef.getD (bbase.toNat + u) 0#64) := by
  have htt_alen_u : ttop.toNat + alen.toNat ≤ unit.toNat := bv64_le_of_add_le hfit0
  have htt_u : ttop.toNat ≤ unit.toNat := bv64_le_of_add_le htt_alen_u
  have hbb_tt : bbase.toNat + j.toNat < ttop.toNat :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjlt _) hbbnd
  have hbb_tm : bbase.toNat + j.toNat < tmon.length :=
    bv64_idx_lt (Nat.le_trans hbbnd htt_u) hjlt htmL
  have htab_tm2 : ttop.toNat + alen.toNat + j.toNat < tm2.length :=
    bv64_add2_idx_lt hfit0 hjlt htm2L
  have htab_tc2 : ttop.toNat + alen.toNat + j.toNat < tc2.length :=
    bv64_add2_idx_lt hfit0 hjlt htc2L
  have htm2p : tm2.take ttop.toNat = tmon.take ttop.toNat :=
    take_prefix_trans (Nat.le_add_right _ _) htmpref1 htmpref2
  have hsrcM : tm2[bbase.toNat + j.toNat]'hvm = tmon.getD (bbase.toNat + j.toNat) 0#64 :=
    getElem_of_take_eq htm2p rfl hbb_tt hvm hbb_tm
  have hpk1' : pk1 = tm2.set (ttop.toNat + alen.toNat + j.toNat)
      (tmon.getD (bbase.toNat + j.toNat) 0#64) := by
    rw [hpk1, hsrcM, Nat.add_comm alen.toNat ttop.toNat]
  have hpk2' : pk2 = tc2.set (ttop.toNat + alen.toNat + j.toNat) cv := by
    rw [hpk2, Nat.add_comm alen.toNat ttop.toNat]
  have hj1 : (j + 1).toNat = j.toNat + 1 :=
    bv64_add1_toNat j (bv64_lt_2p64 hu58 (Nat.le_trans (Nat.succ_le_of_lt hjlt)
      (Nat.le_trans (Nat.le_add_left _ _) hfit0)))
  refine ⟨by rw [hpk1', List.length_set, htm2L], by rw [hpk2', List.length_set, htc2L],
    hj1 ▸ Nat.succ_le_of_lt hjlt,
    by rw [hpk1', bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htmpref2,
    by rw [hpk2', bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htcpref2, ?_⟩
  intro u hu
  rw [hj1] at hu
  rw [hpk1', hpk2']
  by_cases hlt : u < j.toNat
  · rw [bv64_getD_set_ne _ _ _ _ (fun h => Nat.ne_of_lt (Nat.add_lt_add_left hlt _) h.symm),
      bv64_getD_set_ne _ _ _ _ (fun h => Nat.ne_of_lt (Nat.add_lt_add_left hlt _) h.symm)]
    exact hcopyB u hlt
  · have hue : u = j.toNat := bv64_eq_of_lt_succ_not_lt hu hlt
    subst hue
    rw [bv64_getD_set_self _ _ _ htab_tm2, bv64_getD_set_self _ _ _ htab_tc2]
    exact ⟨rfl, hcv⟩

private theorem bv64_addsub_srcC
    {tcoef tc1 tc2 : List (BitVec 64)} {unit ttop alen bbase blen j : BitVec 64}
    (htcL : tcoef.length = unit.toNat) (htc2L : tc2.length = unit.toNat)
    (hfit0 : ttop.toNat + alen.toNat + blen.toNat ≤ unit.toNat)
    (hbbnd : bbase.toNat + blen.toNat ≤ ttop.toNat) (hjlt : j.toNat < blen.toNat)
    (htcpref1 : tc1.take ttop.toNat = tcoef.take ttop.toNat)
    (htcpref2 : tc2.take (ttop.toNat + alen.toNat) = tc1.take (ttop.toNat + alen.toNat)) :
    tc2[bbase.toNat + j.toNat]'(bv64_idx_lt
      (Nat.le_trans hbbnd (bv64_le_of_add_le (bv64_le_of_add_le hfit0))) hjlt htc2L) =
      tcoef.getD (bbase.toNat + j.toNat) 0#64 :=
  let htt_u := bv64_le_of_add_le (bv64_le_of_add_le hfit0)
  getElem_of_take_eq (take_prefix_trans (Nat.le_add_right _ _) htcpref1 htcpref2) rfl
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjlt _) hbbnd) _
    (bv64_idx_lt (Nat.le_trans hbbnd htt_u) hjlt htcL)

private theorem bv64_addsub_loop1_step
    {tmon tcoef tm1 tc1 : List (BitVec 64)}
    {unit ttop abase alen blen i : BitVec 64}
    (htmL : tmon.length = unit.toNat) (htcL : tcoef.length = unit.toNat)
    (htm1L : tm1.length = unit.toNat) (htc1L : tc1.length = unit.toNat)
    (hu58 : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hfit0 : ttop.toNat + alen.toNat + blen.toNat ≤ unit.toNat)
    (habnd : abase.toNat + alen.toNat ≤ ttop.toNat)
    (hilt : i.toNat < alen.toNat)
    (htmpref1 : tm1.take ttop.toNat = tmon.take ttop.toNat)
    (htcpref1 : tc1.take ttop.toNat = tcoef.take ttop.toNat)
    (hcopyA : ∀ u < i.toNat,
      tm1.getD (ttop.toNat + u) 0#64 = tmon.getD (abase.toNat + u) 0#64 ∧
      tc1.getD (ttop.toNat + u) 0#64 = tcoef.getD (abase.toNat + u) 0#64)
    {pk1 pk2 : List (BitVec 64)}
    {hvm : abase.toNat + i.toNat < tm1.length} {hvc : abase.toNat + i.toNat < tc1.length}
    (hpk1 : pk1 = tm1.set (ttop.toNat + i.toNat) (tm1[abase.toNat + i.toNat]'hvm))
    (hpk2 : pk2 = tc1.set (ttop.toNat + i.toNat) (tc1[abase.toNat + i.toNat]'hvc)) :
    pk1.length = unit.toNat ∧ pk2.length = unit.toNat ∧
    (i + 1).toNat ≤ alen.toNat ∧
    pk1.take ttop.toNat = tmon.take ttop.toNat ∧
    pk2.take ttop.toNat = tcoef.take ttop.toNat ∧
    (∀ u < (i + 1).toNat,
      pk1.getD (ttop.toNat + u) 0#64 = tmon.getD (abase.toNat + u) 0#64 ∧
      pk2.getD (ttop.toNat + u) 0#64 = tcoef.getD (abase.toNat + u) 0#64) := by
  have htt_alen_u := bv64_le_of_add_le hfit0
  have htt_u := bv64_le_of_add_le htt_alen_u
  have hab_tt : abase.toNat + i.toNat < ttop.toNat :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hilt _) habnd
  have hab_tm : abase.toNat + i.toNat < tmon.length :=
    bv64_idx_lt (Nat.le_trans habnd htt_u) hilt htmL
  have hab_tc : abase.toNat + i.toNat < tcoef.length :=
    bv64_idx_lt (Nat.le_trans habnd htt_u) hilt htcL
  have htti_tm : ttop.toNat + i.toNat < tm1.length := bv64_idx_lt htt_alen_u hilt htm1L
  have htti_tc : ttop.toNat + i.toNat < tc1.length := bv64_idx_lt htt_alen_u hilt htc1L
  have hsrcM : tm1[abase.toNat + i.toNat]'hvm = tmon.getD (abase.toNat + i.toNat) 0#64 :=
    getElem_of_take_eq htmpref1 rfl hab_tt hvm hab_tm
  have hsrcC : tc1[abase.toNat + i.toNat]'hvc = tcoef.getD (abase.toNat + i.toNat) 0#64 :=
    getElem_of_take_eq htcpref1 rfl hab_tt hvc hab_tc
  have hpk1' : pk1 = tm1.set (ttop.toNat + i.toNat) (tmon.getD (abase.toNat + i.toNat) 0#64) :=
    hpk1.trans (by rw [hsrcM])
  have hpk2' : pk2 = tc1.set (ttop.toNat + i.toNat) (tcoef.getD (abase.toNat + i.toNat) 0#64) :=
    hpk2.trans (by rw [hsrcC])
  have hi1 : (i + 1).toNat = i.toNat + 1 :=
    bv64_add1_toNat i (bv64_lt_2p64 hu58 (Nat.le_trans (Nat.succ_le_of_lt hilt)
      (Nat.le_trans (Nat.le_add_left _ _) htt_alen_u)))
  refine ⟨by rw [hpk1', List.length_set, htm1L], by rw [hpk2', List.length_set, htc1L],
    hi1 ▸ Nat.succ_le_of_lt hilt,
    by rw [hpk1', bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htmpref1,
    by rw [hpk2', bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htcpref1, ?_⟩
  intro u hu
  rw [hi1] at hu
  rw [hpk1', hpk2']
  by_cases hlt : u < i.toNat
  · rw [bv64_getD_set_ne _ _ _ _ (fun h => Nat.ne_of_lt (Nat.add_lt_add_left hlt _) h.symm),
      bv64_getD_set_ne _ _ _ _ (fun h => Nat.ne_of_lt (Nat.add_lt_add_left hlt _) h.symm)]
    exact hcopyA u hlt
  · have hue : u = i.toNat := bv64_eq_of_lt_succ_not_lt hu hlt
    subst hue
    rw [bv64_getD_set_self _ _ _ htti_tm, bv64_getD_set_self _ _ _ htti_tc]
    exact ⟨rfl, rfl⟩

private theorem bv64_addsub_pre_combine
    {hdr pool tmon tcoef tm1 tc1 tm2 tc2 : List (BitVec 64)}
    {unit ttop abase alen bbase blen neg_b : BitVec 64}
    (htm1L : tm1.length = unit.toNat) (htm2L : tm2.length = unit.toNat)
    (hu58 : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hwf : Bv64StateWf unit.toNat hdr pool tmon tcoef)
    (httEq : ttop = hdr.getD 1 0#64)
    (hfit0 : ttop.toNat + alen.toNat + blen.toNat ≤ unit.toNat)
    (habnd : abase.toNat + alen.toNat ≤ ttop.toNat)
    (hbbnd : bbase.toNat + blen.toNat ≤ ttop.toNat)
    (htmpref1 : tm1.take ttop.toNat = tmon.take ttop.toNat)
    (htcpref1 : tc1.take ttop.toNat = tcoef.take ttop.toNat)
    (htmpref2 : tm2.take (ttop.toNat + alen.toNat) = tm1.take (ttop.toNat + alen.toNat))
    (htcpref2 : tc2.take (ttop.toNat + alen.toNat) = tc1.take (ttop.toNat + alen.toNat))
    (hcopyA : ∀ u < alen.toNat,
      tm1.getD (ttop.toNat + u) 0#64 = tmon.getD (abase.toNat + u) 0#64 ∧
      tc1.getD (ttop.toNat + u) 0#64 = tcoef.getD (abase.toNat + u) 0#64)
    (hcopyB : ∀ u < blen.toNat,
      tm2.getD (ttop.toNat + alen.toNat + u) 0#64 = tmon.getD (bbase.toNat + u) 0#64 ∧
      tc2.getD (ttop.toNat + alen.toNat + u) 0#64 =
        if neg_b ≠ 0#64 then 0#64 - tcoef.getD (bbase.toNat + u) 0#64
        else tcoef.getD (bbase.toNat + u) 0#64) :
    tm2.take ttop.toNat = tmon.take ttop.toNat ∧
    tc2.take ttop.toNat = tcoef.take ttop.toNat ∧
    (∀ u < (alen + blen).toNat,
      MonValid pool (hdr.getD 0 0#64).toNat (tm2.getD (ttop.toNat + u) 0#64).toNat) := by
  have htm2p : tm2.take ttop.toNat = tmon.take ttop.toNat :=
    take_prefix_trans (Nat.le_add_right _ _) htmpref1 htmpref2
  have htc2p : tc2.take ttop.toNat = tcoef.take ttop.toNat :=
    take_prefix_trans (Nat.le_add_right _ _) htcpref1 htcpref2
  have habLen : (alen + blen).toNat = alen.toNat + blen.toNat :=
    bv64_add_toNat alen blen
      (bv64_lt_2p64 hu58
        (Nat.le_trans (Nat.le_add_left _ ttop.toNat) (Nat.add_assoc _ _ _ ▸ hfit0)))
  refine ⟨htm2p, htc2p, ?_⟩
  intro u hu
  rw [habLen] at hu
  by_cases hua : u < alen.toNat
  · have htt_alen := bv64_le_of_add_le hfit0
    rw [← bv64_getElem_getD0 tm2 (bv64_idx_lt htt_alen hua htm2L) rfl,
      getElem_of_take_eq htmpref2 rfl (Nat.add_lt_add_left hua _)
        (bv64_idx_lt htt_alen hua htm2L) (bv64_idx_lt htt_alen hua htm1L),
      (hcopyA u hua).1]
    exact hwf.2.2.2.2.2.2.2.1 (abase.toNat + u)
      (httEq ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hua _) habnd)
  · have hub : u - alen.toNat < blen.toNat :=
      Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hua) hu
    have hue : ttop.toNat + alen.toNat + (u - alen.toNat) = ttop.toNat + u := by
      rw [Nat.add_assoc, Nat.add_sub_of_le (Nat.not_lt.mp hua)]
    rw [← hue, (hcopyB (u - alen.toNat) hub).1]
    exact hwf.2.2.2.2.2.2.2.1 (bbase.toNat + (u - alen.toNat))
      (httEq ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hub _) hbbnd)

private theorem bv64_addsub_finish
    {work unit pP pTM pTC pTmpM pTmpC pIx pIx2 : BitVec 64}
    {hdr hdr' pool tmon tcoef tm1 tc1 tm2 tc2 tmon' tcoef' tmpMon' tmpCoef' ix' ix2' :
      List (BitVec 64)}
    {pk1 pk2 pk3 pk4 pk5 : List (BitVec 64)}
    {abase alen aid bbase blen bid ttop k sp neg_b : BitVec 64}
    {R : Mem 64 → Prop} {m4 : Mem 64} {Q : Tup Val [i64] → Mem 64 → Prop}
    (hptrs : Bv64PtrsEq work unit pP pTM pTC pTmpM pTmpC pIx pIx2)
    (hh'L : hdr'.length = 2048) (hpL : pool.length = 2 * unit.toNat)
    (htmL : tmon.length = unit.toNat) (htm1L : tm1.length = unit.toNat)
    (htm2L : tm2.length = unit.toNat) (htm'L : tmon'.length = unit.toNat)
    (htcL : tcoef.length = unit.toNat) (htc1L : tc1.length = unit.toNat)
    (htc2L : tc2.length = unit.toNat) (htc'L : tcoef'.length = unit.toNat)
    (htmpM'L : tmpMon'.length = unit.toNat) (htmpC'L : tmpCoef'.length = unit.toNat)
    (hix'L : ix'.length = unit.toNat) (hix2'L : ix2'.length = unit.toNat)
    (hu64 : 64 ≤ unit.toNat) (hu58 : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hm4 : (array64 work pk5 ⋆ array64 pP pool ⋆ array64 pTM tmon' ⋆ array64 pTC tcoef' ⋆
      array64 pTmpM tmpMon' ⋆ array64 pTmpC tmpCoef' ⋆ array64 pIx ix' ⋆ array64 pIx2 ix2' ⋆ R) m4)
    (hwf : Bv64StateWf unit.toNat hdr pool tmon tcoef)
    (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (hsp2 : 2 ≤ (hdr.getD 2 0#64).toNat) (hspEq : sp = hdr.getD 2 0#64)
    (h62 : sp.toNat + 62 = 64 + ((hdr.getD 2 0#64).toNat - 2))
    (h126 : sp.toNat + 126 = 128 + ((hdr.getD 2 0#64).toNat - 2))
    (h190 : sp.toNat + 190 = 192 + ((hdr.getD 2 0#64).toNat - 2))
    (habEq : abase = hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 2)) 0#64)
    (halEq : alen = hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 2)) 0#64)
    (haiEq : aid = hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 2)) 0#64)
    (hbbEq : bbase = hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)
    (hblEq : blen = hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)
    (hbiEq : bid = hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)
    (httEq : ttop = hdr.getD 1 0#64)
    (hfit0 : ttop.toNat + alen.toNat + blen.toNat ≤ unit.toNat)
    (hhdr'Eq : ∀ u, u ≠ 14 → u ≠ 15 → hdr'.getD u 0#64 = hdr.getD u 0#64)
    (hkLe : k.toNat ≤ (alen + blen).toNat)
    (htm2p : tm2.take ttop.toNat = tmon.take ttop.toNat)
    (htc2p : tc2.take ttop.toNat = tcoef.take ttop.toNat)
    (htmpref3 : tmon'.take ttop.toNat = tm2.take ttop.toNat)
    (htcpref3 : tcoef'.take ttop.toNat = tc2.take ttop.toNat)
    (htmpref2 : tm2.take (ttop.toNat + alen.toNat) = tm1.take (ttop.toNat + alen.toNat))
    (htcpref2 : tc2.take (ttop.toNat + alen.toNat) = tc1.take (ttop.toNat + alen.toNat))
    (hcopyA : ∀ u < alen.toNat,
      tm1.getD (ttop.toNat + u) 0#64 = tmon.getD (abase.toNat + u) 0#64 ∧
      tc1.getD (ttop.toNat + u) 0#64 = tcoef.getD (abase.toNat + u) 0#64)
    (hcopyB : ∀ u < blen.toNat,
      tm2.getD (ttop.toNat + alen.toNat + u) 0#64 = tmon.getD (bbase.toNat + u) 0#64 ∧
      tc2.getD (ttop.toNat + alen.toNat + u) 0#64 =
        if neg_b ≠ 0#64 then 0#64 - tcoef.getD (bbase.toNat + u) 0#64
        else tcoef.getD (bbase.toNat + u) 0#64)
    (hmonV3 : ∀ j < k.toNat, MonValid pool (hdr.getD 0 0#64).toNat
      (tmon'.getD (ttop.toNat + j) 0#64).toNat)
    (hcombDen : ∀ ctx : Context (BitVec 64),
      polyDenA ctx pool (polySlice tmon' tcoef' ttop.toNat k.toNat) =
        polyDenA ctx pool (polySlice tm2 tc2 ttop.toNat (alen + blen).toNat))
    (hpk1 : pk1 = hdr'.set 1 (ttop + k))
    (hpk2 : pk2 = pk1.set 2 (sp - 1#64))
    (hpk3 : pk3 = pk2.set (sp.toNat + 62) ttop)
    (hpk4 : pk4 = pk3.set (sp.toNat + 126) k)
    (hpk5 : pk5 = pk4.set (sp.toNat + 190) (aid &&& bid))
    (hQ : ∀ (r : BitVec 64) (hdr' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' : List (BitVec 64))
      (mem' : Mem 64),
      (Bv64WorkMem work unit.toNat hdr' pool tmon' tcoef' tmpMon' tmpCoef' ix' ix2' ⋆ R) mem' →
      (r ≠ 0#64 →
        2 ≤ (hdr.getD 2 0#64).toNat ∧ Bv64StateWf unit.toNat hdr' pool tmon' tcoef' ∧
        Bv64IdealSound hdr' pool tmon' tcoef' ∧
        Bv64Extends hdr pool tmon tcoef hdr' pool tmon' tcoef' ∧
        (hdr'.getD 2 0#64).toNat = (hdr.getD 2 0#64).toNat - 1 ∧
        hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
        (∀ s < (hdr.getD 2 0#64).toNat - 2,
          hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
          hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
          hdr'.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
        ∀ ctx : Context (BitVec 64),
          bv64StkDen ctx hdr' pool tmon' tcoef' ((hdr.getD 2 0#64).toNat - 2) =
            if neg_b ≠ 0#64 then
              bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 2) -
                bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1)
            else
              bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 2) +
                bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1)) →
      Q (r, ()) mem') :
    Q (1#64, ()) m4 := by
  have hpk5' : pk5 = ((((hdr'.set 1 (ttop + k)).set 2 (hdr.getD 2 0#64 - 1#64)).set
      (64 + ((hdr.getD 2 0#64).toNat - 2)) ttop).set
      (128 + ((hdr.getD 2 0#64).toNat - 2)) k).set
      (192 + ((hdr.getD 2 0#64).toNat - 2)) (aid &&& bid) := by
    rw [hpk5, hpk4, hpk3, hpk2, hpk1, h62, h126, h190, hspEq]
  have hpk5L : pk5.length = 2048 := by
    rw [hpk5', List.length_set, List.length_set, List.length_set, List.length_set,
      List.length_set, hh'L]
  have hwm4 := bv64WorkMem_of_ptrs hptrs hpk5L hpL htm'L htc'L htmpM'L htmpC'L hix'L hix2'L hu64
    hu58 hm4
  have hpost := bv64_op_addsub_post hh'L hpL htmL htm1L htm2L htm'L htcL htc1L htc2L htc'L hwf
    hideal hsp2 habEq halEq haiEq hbbEq hblEq hbiEq httEq hfit0 hu58 hhdr'Eq hkLe
    (htmpref3.trans htm2p) (htcpref3.trans htc2p) htmpref2 htcpref2 hcopyA hcopyB hmonV3 hcombDen
  rw [← hpk5'] at hpost
  exact hQ 1#64 pk5 tmon' tcoef' tmpMon' tmpCoef' ix' ix2' m4 hwm4 fun _ => ⟨hsp2, hpost⟩

/-- `crp_bv64_op_addsub` satisfies `bv64OpAddSubSpec`. -/
public theorem crp_bv64_op_addsub_wp (Γ : Env)
    (hComb : Γ.Has "crp_bv64_combine" bv64CombineSpec) :
    ∀ xs m Q X, bv64OpAddSubSpec xs m Q X → Func.wp Γ crp_bv64_op_addsub_body xs m Q X := by
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), (neg_b : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, R, hm, hwf, hideal, hQ⟩
  obtain ⟨hhL, hpL, htmL, htcL, htmpML, htmpCL, hixL, hix2L, hu64, hu58, hsep⟩ :=
    bv64WorkMem_to_sep hm
  dsimp only [bv64PtrPool, bv64PtrTmon, bv64PtrTcoef, bv64PtrTmpMon, bv64PtrTmpCoef,
    bv64PtrIx, bv64PtrIx2] at hsep
  have h2_hdr : 2 < hdr.length := hhL ▸ by decide
  have h1_hdr : 1 < hdr.length := hhL ▸ by decide
  have hspLe0 : (hdr[2]'h2_hdr).toNat ≤ 64 := by
    rw [bv64_getElem_getD0 hdr h2_hdr rfl]; exact hwf.2.2.2.2.1
  unfold Func.wp crp_bv64_op_addsub_body
  dsimp only
  sym =>
    fsteps
    · tactic => exact hQ 0#64 hdr tmon tcoef tmpMon tmpCoef ix ix2 mem hm (fun h => absurd rfl h)
    · tactic => exact hQ 0#64 hdr tmon tcoef tmpMon tmpCoef ix ix2 mem hm (fun h => absurd rfl h)
    · tactic => exact hQ 0#64 hdr tmon tcoef tmpMon tmpCoef ix ix2 mem hm (fun h => absurd rfl h)
    · tactic =>
        rename_i hcSp hcFitA
        have hspEq0 : hdr[2]'h2_hdr = hdr.getD 2 0#64 := bv64_getElem_getD0 hdr h2_hdr rfl
        have hsp2_el : 2 ≤ (hdr[2]'h2_hdr).toNat := Nat.not_lt.mp hcSp
        have hsp2 : 2 ≤ (hdr.getD 2 0#64).toNat := hspEq0 ▸ hsp2_el
        obtain ⟨_, _, h62_0, h126_0, h190_0, h63_0, h127_0, h191_0,
          h62_lt, h126_lt, h190_lt, h63_lt, h127_lt, h191_lt⟩ :=
          bv64_hdr_addsub_slots hhL hsp2_el hspLe0
        have h62_d : (hdr[2]'h2_hdr).toNat + 62 = 64 + ((hdr.getD 2 0#64).toNat - 2) :=
          h62_0.trans (congrArg (fun x : BitVec 64 => 64 + (x.toNat - 2)) hspEq0)
        have h126_d : (hdr[2]'h2_hdr).toNat + 126 = 128 + ((hdr.getD 2 0#64).toNat - 2) :=
          h126_0.trans (congrArg (fun x : BitVec 64 => 128 + (x.toNat - 2)) hspEq0)
        have h190_d : (hdr[2]'h2_hdr).toNat + 190 = 192 + ((hdr.getD 2 0#64).toNat - 2) :=
          h190_0.trans (congrArg (fun x : BitVec 64 => 192 + (x.toNat - 2)) hspEq0)
        have h63_d : (hdr[2]'h2_hdr).toNat + 63 = 64 + ((hdr.getD 2 0#64).toNat - 1) :=
          h63_0.trans (congrArg (fun x : BitVec 64 => 64 + (x.toNat - 1)) hspEq0)
        have h127_d : (hdr[2]'h2_hdr).toNat + 127 = 128 + ((hdr.getD 2 0#64).toNat - 1) :=
          h127_0.trans (congrArg (fun x : BitVec 64 => 128 + (x.toNat - 1)) hspEq0)
        have h191_d : (hdr[2]'h2_hdr).toNat + 191 = 192 + ((hdr.getD 2 0#64).toNat - 1) :=
          h191_0.trans (congrArg (fun x : BitVec 64 => 192 + (x.toNat - 1)) hspEq0)
        have htt_eq_d : hdr[1]'h1_hdr = hdr.getD 1 0#64 := bv64_getElem_getD0 hdr h1_hdr rfl
        have httopLe : (hdr.getD 1 0#64).toNat ≤ unit.toNat := hwf.2.2.2.1
        have hfit0 : (hdr[1]'h1_hdr).toNat +
            (hdr[(hdr[2]'h2_hdr).toNat + 126]'h126_lt).toNat +
            (hdr[(hdr[2]'h2_hdr).toNat + 127]'h127_lt).toNat ≤ unit.toNat := by
          have htt0 : (hdr[1]'h1_hdr).toNat ≤ unit.toNat := htt_eq_d ▸ httopLe
          omega
        generalize habV : hdr[(hdr[2]'h2_hdr).toNat + 62]'h62_lt = abase
        generalize halV : hdr[(hdr[2]'h2_hdr).toNat + 126]'h126_lt = alen at hfit0 ⊢
        generalize haiV : hdr[(hdr[2]'h2_hdr).toNat + 190]'h190_lt = aid
        generalize hbbV : hdr[(hdr[2]'h2_hdr).toNat + 63]'h63_lt = bbase
        generalize hblV : hdr[(hdr[2]'h2_hdr).toNat + 127]'h127_lt = blen at hfit0 ⊢
        generalize hbiV : hdr[(hdr[2]'h2_hdr).toNat + 191]'h191_lt = bid
        generalize httV : hdr[1]'h1_hdr = ttop at hfit0 ⊢
        generalize hspV : hdr[2]'h2_hdr = sp
        have hspEq : sp = hdr.getD 2 0#64 := hspV.symm.trans hspEq0
        have hspLe : sp.toNat ≤ 64 := hspEq ▸ hwf.2.2.2.2.1
        have hsp2L : 2 ≤ sp.toNat := hspEq ▸ hsp2
        have habEq : abase = hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 2)) 0#64 :=
          habV.symm.trans (bv64_getElem_getD0 hdr h62_lt h62_d)
        have halEq : alen = hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 2)) 0#64 :=
          halV.symm.trans (bv64_getElem_getD0 hdr h126_lt h126_d)
        have haiEq : aid = hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 2)) 0#64 :=
          haiV.symm.trans (bv64_getElem_getD0 hdr h190_lt h190_d)
        have hbbEq : bbase = hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
          hbbV.symm.trans (bv64_getElem_getD0 hdr h63_lt h63_d)
        have hblEq : blen = hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
          hblV.symm.trans (bv64_getElem_getD0 hdr h127_lt h127_d)
        have hbiEq : bid = hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
          hbiV.symm.trans (bv64_getElem_getD0 hdr h191_lt h191_d)
        have httEq : ttop = hdr.getD 1 0#64 := httV.symm.trans htt_eq_d
        have habnd : abase.toNat + alen.toNat ≤ ttop.toNat := by
          rw [habEq, halEq, httEq]
          exact (hwf.2.2.2.2.2.2.2.2.1 ((hdr.getD 2 0#64).toNat - 2)
            (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) (by decide))).1
        have hbbnd : bbase.toNat + blen.toNat ≤ ttop.toNat := by
          rw [hbbEq, hblEq, httEq]
          exact (hwf.2.2.2.2.2.2.2.2.1 ((hdr.getD 2 0#64).toNat - 1)
            (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) (by decide))).1
        have hal_bl_lt : alen.toNat + blen.toNat < 2 ^ 64 :=
          bv64_lt_2p64 hu58
            (Nat.le_trans (Nat.le_add_left _ ttop.toNat) (Nat.add_assoc _ _ _ ▸ hfit0))
        have h62 : sp.toNat + 62 = 64 + ((hdr.getD 2 0#64).toNat - 2) := by
          rw [← hspV]; exact h62_d
        have h126 : sp.toNat + 126 = 128 + ((hdr.getD 2 0#64).toNat - 2) := by
          rw [← hspV]; exact h126_d
        have h190 : sp.toNat + 190 = 192 + ((hdr.getD 2 0#64).toNat - 2) := by
          rw [← hspV]; exact h190_d
        generalize hpIx2 : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 + unit * 8 +
            unit * 8 + unit * 8 = pIx2 at hsep ⊢
        generalize hpIx : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 + unit * 8 +
            unit * 8 = pIx at hsep ⊢
        generalize hpTmpC : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 +
            unit * 8 = pTmpC at hsep ⊢
        generalize hpTmpM : work + 2048 * 8 + 2 * unit * 8 + unit * 8 +
            unit * 8 = pTmpM at hsep ⊢
        generalize hpTC : work + 2048 * 8 + 2 * unit * 8 + unit * 8 = pTC at hsep ⊢
        generalize hpTM : work + 2048 * 8 + 2 * unit * 8 = pTM at hsep ⊢
        generalize hpP : work + 2048 * 8 = pP at hsep ⊢
        have hptrs : Bv64PtrsEq work unit pP pTM pTC pTmpM pTmpC pIx pIx2 :=
          ⟨hpP.symm, hpTM.symm, hpTC.symm, hpTmpM.symm, hpTmpC.symm, hpIx.symm, hpIx2.symm⟩
        clear hpP hpTM hpTC hpTmpM hpTmpC hpIx hpIx2 hm hspV hspEq0 htt_eq_d httopLe
          h62_0 h126_0 h190_0 h63_0 h127_0 h191_0 h62_d h126_d h190_d h63_d h127_d h191_d
          habV halV haiV hbbV hblV hbiV httV hcSp hcFitA hc hspLe0 hsp2_el
        -- Loop 1: copy A into [ttop .. ttop + alen)
        refine wp_loop_inv (ts := [i64])
          (fun (i, ()) ml =>
            ∃ (tm1 tc1 : List (BitVec 64)),
              tm1.length = unit.toNat ∧ tc1.length = unit.toNat ∧
              (array64 work hdr ⋆ array64 pP pool ⋆ array64 pTM tm1 ⋆ array64 pTC tc1 ⋆
               array64 pTmpM tmpMon ⋆ array64 pTmpC tmpCoef ⋆ array64 pIx ix ⋆
               array64 pIx2 ix2 ⋆ R) ml ∧
              i.toNat ≤ alen.toNat ∧
              tm1.take ttop.toNat = tmon.take ttop.toNat ∧
              tc1.take ttop.toNat = tcoef.take ttop.toNat ∧
              (∀ u < i.toNat,
                tm1.getD (ttop.toNat + u) 0#64 = tmon.getD (abase.toNat + u) 0#64 ∧
                tc1.getD (ttop.toNat + u) 0#64 = tcoef.getD (abase.toNat + u) 0#64))
          (fun (i, ()) _ => alen.toNat - i.toNat)
          (fun J hJ => ?_) (fun J ((i : BitVec 64), ()) ml hi_inv ih => ?_)
        · sym =>
            fsteps
            tactic =>
              exact ⟨tmon, tcoef, htmL, htcL, hsep, Nat.zero_le _, rfl, rfl,
                fun _ hu => absurd hu (Nat.not_lt_zero _)⟩
        · rcases hi_inv with ⟨tm1, tc1, htm1L, htc1L, hml, hile, htmpref1, htcpref1, hcopyA⟩
          clear hsep
          sym =>
            fsteps
            · tactic => exact bv64_dec_measure hc
            · tactic =>
                rename_i _ pk1 hpk1 _ _ m2 pk2 hpk2 _ _
                have hst := bv64_addsub_loop1_step htmL htcL htm1L htc1L hu58 hfit0 habnd
                  hc htmpref1 htcpref1 hcopyA hpk1 hpk2
                exact ⟨pk1, pk2, hst.1, hst.2.1, bv64_sep_assoc_l9 (by assumption), hst.2.2.1,
                  hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2⟩
            · -- Loop 1 done -> Loop 2: copy ±B into [ttop + alen .. ttop + alen + blen)
              tactic =>
                have hieq : i.toNat = alen.toNat := Nat.le_antisymm hile (Nat.not_lt.mp hc)
                rw [hieq] at hcopyA
                refine wp_loop_inv (ts := [i64])
                  (fun (j, ()) ml2 =>
                    ∃ (tm2 tc2 : List (BitVec 64)),
                      tm2.length = unit.toNat ∧ tc2.length = unit.toNat ∧
                      (array64 work hdr ⋆ array64 pP pool ⋆ array64 pTM tm2 ⋆ array64 pTC tc2 ⋆
                       array64 pTmpM tmpMon ⋆ array64 pTmpC tmpCoef ⋆ array64 pIx ix ⋆
                       array64 pIx2 ix2 ⋆ R) ml2 ∧
                      j.toNat ≤ blen.toNat ∧
                      tm2.take (ttop.toNat + alen.toNat) = tm1.take (ttop.toNat + alen.toNat) ∧
                      tc2.take (ttop.toNat + alen.toNat) = tc1.take (ttop.toNat + alen.toNat) ∧
                      (∀ u < j.toNat,
                        tm2.getD (ttop.toNat + alen.toNat + u) 0#64 =
                          tmon.getD (bbase.toNat + u) 0#64 ∧
                        tc2.getD (ttop.toNat + alen.toNat + u) 0#64 =
                          if neg_b ≠ 0#64 then 0#64 - tcoef.getD (bbase.toNat + u) 0#64
                          else tcoef.getD (bbase.toNat + u) 0#64))
                  (fun (j, ()) _ => blen.toNat - j.toNat)
                  (fun J2 hJ2 => ?_) (fun J2 ((j : BitVec 64), ()) ml2 hj_inv ih2 => ?_)
                · sym =>
                    fsteps
                    tactic =>
                      exact ⟨tm1, tc1, htm1L, htc1L, hml, Nat.zero_le _, rfl, rfl,
                        fun _ hu => absurd hu (Nat.not_lt_zero _)⟩
                · rcases hj_inv with ⟨tm2, tc2, htm2L, htc2L, hml2, hjle, htmpref2, htcpref2,
                      hcopyB⟩
                  clear hml
                  sym =>
                    fstep
                    fstep
                    · ftactic =>
                        have hjlt : j.toNat < blen.toNat := hc
                        clear hComb hwf hideal hQ hcopyA hptrs hhL hpL htmpML htmpCL hixL hix2L hu64
                          hsp2 hspEq habEq halEq haiEq hbbEq
                          hblEq hbiEq httEq habnd hieq ih h62 h126 h190
                      fsteps
                      · tactic => exact bv64_dec_measure hjlt
                      · tactic =>
                          rename_i _ pk1 hpk1 _ _ m2 pk2 hpk2 _ _
                          have hnegNe : neg_b ≠ 0#64 := hc
                          have hsrcC := bv64_addsub_srcC htcL htc2L hfit0 hbbnd hjlt
                            htcpref1 htcpref2
                          have hcv : 0#64 - tcoef.getD (bbase.toNat + j.toNat) 0#64 =
                              if neg_b ≠ 0#64 then 0#64 - tcoef.getD (bbase.toNat + j.toNat) 0#64
                              else tcoef.getD (bbase.toNat + j.toNat) 0#64 := by
                            split <;> first | rfl | contradiction
                          have hst := bv64_addsub_loop2_step htmL htcL htm2L htc2L hu58 hfit0 hbbnd
                            hjlt htmpref1 htmpref2 htcpref2 hcopyB hcv hpk1
                            (hpk2.trans (by rw [hsrcC]))
                          exact ⟨pk1, pk2, hst.1, hst.2.1, bv64_sep_assoc_l9 (by assumption),
                            hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2⟩
                      · tactic => exact bv64_dec_measure hjlt
                      · tactic =>
                          rename_i _ pk1 hpk1 _ _ m2 pk2 hpk2 _ _
                          have hnegEq : neg_b = 0#64 := hc
                          have hsrcC := bv64_addsub_srcC htcL htc2L hfit0 hbbnd hjlt
                            htcpref1 htcpref2
                          have hcv : tcoef.getD (bbase.toNat + j.toNat) 0#64 =
                              if neg_b ≠ 0#64 then 0#64 - tcoef.getD (bbase.toNat + j.toNat) 0#64
                              else tcoef.getD (bbase.toNat + j.toNat) 0#64 := by
                            split <;> first | contradiction | rfl
                          have hst := bv64_addsub_loop2_step htmL htcL htm2L htc2L hu58 hfit0 hbbnd
                            hjlt htmpref1 htmpref2 htcpref2 hcopyB hcv hpk1
                            (hpk2.trans (by rw [hsrcC]))
                          exact ⟨pk1, pk2, hst.1, hst.2.1, bv64_sep_assoc_l9 (by assumption),
                            hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2⟩
                    · fsteps
                      ftactic =>
                        have hjeq : j.toNat = blen.toNat := Nat.le_antisymm hjle (Nat.not_lt.mp hc)
                        rw [hjeq] at hcopyB
                        have hwm2 : (Bv64WorkMem work unit.toNat hdr pool tm2 tc2 tmpMon tmpCoef
                            ix ix2 ⋆ R) ml2 :=
                          bv64WorkMem_of_ptrs hptrs hhL hpL htm2L htc2L htmpML htmpCL hixL hix2L
                            hu64 hu58 hml2
                        obtain ⟨htm2p, htc2p, hmonV2⟩ := bv64_addsub_pre_combine htm1L htm2L hu58
                          hwf httEq hfit0 habnd hbbnd htmpref1 htcpref1 htmpref2 htcpref2 hcopyA
                          hcopyB
                        have hmtopLe : (hdr.getD 0 0#64).toNat ≤ pool.length := by
                          rw [hpL]; exact hwf.2.1
                        have habFit : ttop.toNat + (alen + blen).toNat ≤ unit.toNat := by
                          rw [bv64_add_toNat alen blen hal_bl_lt]
                          exact Nat.add_assoc _ _ _ ▸ hfit0
                      fcall hComb using hwm2
                      rename_i k hdr' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' mem3 hhdr'Eq hkLe
                        htmpref3 htcpref3 hmonV3 hcombDen
                      ftactic =>
                        obtain ⟨hh'L, _, htm'L, htc'L, htmpM'L, htmpC'L, hix'L, hix2'L, _, _,
                            hsep3⟩ := bv64WorkMem_to_ptrs hptrs hm
                        clear hml2 hwm2 hm hComb ih ih2 hile hjeq hieq hmonV2 hmtopLe habFit
                      fsteps
                      tactic =>
                        rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ _ pk4 hpk4 _ _
                          m4 pk5 hpk5 _ _
                        exact bv64_addsub_finish hptrs hh'L hpL htmL htm1L htm2L htm'L htcL htc1L
                          htc2L htc'L htmpM'L htmpC'L hix'L hix2'L hu64 hu58
                          (bv64_sep_assoc_l9 (by assumption)) hwf
                          hideal hsp2 hspEq h62 h126 h190 habEq halEq haiEq hbbEq hblEq hbiEq httEq
                          hfit0 hhdr'Eq hkLe htm2p htc2p htmpref3 htcpref3 htmpref2 htcpref2
                          hcopyA hcopyB hmonV3 hcombDen hpk1 hpk2 hpk3 hpk4 hpk5 hQ

end LeanQbe.T.Examples.GrindCheckers.CommRing
