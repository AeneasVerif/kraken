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
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# `GrindCheckers.CommRing.IntArithProofs`: Profile B Workspace & Tagged/BigNum Arithmetic WP

Proves (`<= std3`, complete):
* `IntWorkMem` pointer abbrevs, targeted projection/rejoin lemmas (`intWorkMem_split_hdr`,
  `intWorkMem_with_bnPack`, `intWorkMem_with_bnOps`), and `IntExtends` preservation lemmas.
* `crp_bn_pack_wp`, `crp_bn_unpack_wp`, `crp_int_neg_wp`, `crp_int_add_wp`, `crp_int_mul_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC.Ext
open LeanQbe.T.LeanLCNF.Runtime.Ref LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 0. Polymorphic Separation Permutations & Compact Arithmetic Helpers -/

private theorem sep12_hdr_out {A B C D E F G H I J K L R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J ⋆ K ⋆ L ⋆ R) m) :
    (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J ⋆ K ⋆ L ⋆ R)) m := by fperm h

private theorem sep12_hdr_in {A B C D E F G H I J K L R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J ⋆ K ⋆ L ⋆ R)) m) :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J ⋆ K ⋆ L ⋆ R) m := by fperm h

private theorem sep12_bnPack_out {A B C D E F G H I J K L R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J ⋆ K ⋆ L ⋆ R) m) :
    (A ⋆ I ⋆ L ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ J ⋆ K ⋆ R)) m := by fperm h

private theorem sep12_bnPack_in {A B C D E F G H I J K L R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ I ⋆ L ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ J ⋆ K ⋆ R)) m) :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J ⋆ K ⋆ L ⋆ R) m := by fperm h

private theorem sep12_bnOps_out {A B C D E F G H I J K L R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J ⋆ K ⋆ L ⋆ R) m) :
    (A ⋆ I ⋆ J ⋆ K ⋆ L ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ R)) m := by fperm h

private theorem sep12_bnOps_in {A B C D E F G H I J K L R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ I ⋆ J ⋆ K ⋆ L ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ R)) m) :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J ⋆ K ⋆ L ⋆ R) m := by fperm h

private theorem sep_hdr89_eq {T C8 C9 D : Mem 64 → Prop} :
    (T ⋆ (C8 ⋆ (C9 ⋆ D))) = (C8 ⋆ C9 ⋆ (T ⋆ D)) :=
  funext fun _ => propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem sep_pack_copy_out {T D H O R : Mem 64 → Prop} {m : Mem 64}
    (h : ((T ⋆ D) ⋆ (H ⋆ O ⋆ R)) m) : (D ⋆ O ⋆ (T ⋆ H ⋆ R)) m := by fperm h

private theorem sep_pack_copy_in {T D H O R : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ O ⋆ (T ⋆ H ⋆ R)) m) : (H ⋆ (T ⋆ D) ⋆ O ⋆ R) m := by fperm h

private theorem sep_copy_from_out {T D O R : Mem 64 → Prop} {m : Mem 64}
    (h : ((T ⋆ D) ⋆ O ⋆ R) m) : (O ⋆ D ⋆ (T ⋆ R)) m := by fperm h

private theorem sep_copy_from_in {T D O R : Mem 64 → Prop} {m : Mem 64}
    (h : (O ⋆ D ⋆ (T ⋆ R)) m) : ((T ⋆ D) ⋆ O ⋆ R) m := by fperm h

private theorem sep_neg_pull {H P O R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ P ⋆ O ⋆ R) m) : (P ⋆ O ⋆ (H ⋆ R)) m := by fperm h

private theorem sep_neg_push {H P O R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ O ⋆ (H ⋆ R)) m) : (H ⋆ P ⋆ O ⋆ R) m := by fperm h

private theorem sep_unp_pull {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ B ⋆ R)) m) : (A ⋆ B ⋆ (C ⋆ R)) m := by fperm h

private theorem sep_unp_push {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ (C ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ R) m := by fperm h

private theorem sep_unpA_out {C8 C9 Rh P A B O R : Mem 64 → Prop} {m : Mem 64}
    (h : ((C8 ⋆ C9 ⋆ Rh) ⋆ P ⋆ A ⋆ B ⋆ O ⋆ R) m) :
    (P ⋆ A ⋆ C8 ⋆ (C9 ⋆ Rh ⋆ B ⋆ O ⋆ R)) m := by fperm h

private theorem sep_unpA_in {C8 C9 Rh P A B O R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ A ⋆ C8 ⋆ (C9 ⋆ Rh ⋆ B ⋆ O ⋆ R)) m) :
    ((C8 ⋆ C9 ⋆ Rh) ⋆ P ⋆ A ⋆ B ⋆ O ⋆ R) m := by fperm h

private theorem sep_unpB_out {C8 C9 Rh P A B O R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ A ⋆ C8 ⋆ (C9 ⋆ Rh ⋆ B ⋆ O ⋆ R)) m) :
    (P ⋆ B ⋆ C9 ⋆ (C8 ⋆ Rh ⋆ A ⋆ O ⋆ R)) m := by fperm h

private theorem sep_unpB_in {C8 C9 Rh P A B O R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ B ⋆ C9 ⋆ (C8 ⋆ Rh ⋆ A ⋆ O ⋆ R)) m) :
    ((C8 ⋆ C9 ⋆ Rh) ⋆ P ⋆ A ⋆ B ⋆ O ⋆ R) m := by fperm h

private theorem sep_c8_out {C8 C9 Rh P A B O R : Mem 64 → Prop} {m : Mem 64}
    (h : ((C8 ⋆ C9 ⋆ Rh) ⋆ P ⋆ A ⋆ B ⋆ O ⋆ R) m) :
    (C8 ⋆ (C9 ⋆ Rh ⋆ P ⋆ A ⋆ B ⋆ O ⋆ R)) m := by fperm h

private theorem sep_c9_out {C8 C9 Rh P A B O R : Mem 64 → Prop} {m : Mem 64}
    (h : ((C8 ⋆ C9 ⋆ Rh) ⋆ P ⋆ A ⋆ B ⋆ O ⋆ R) m) :
    (C9 ⋆ (C8 ⋆ Rh ⋆ P ⋆ A ⋆ B ⋆ O ⋆ R)) m := by fperm h

private theorem sep5_bn_ab_out {H P A B O R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ P ⋆ A ⋆ B ⋆ O ⋆ R) m) : (A ⋆ B ⋆ O ⋆ (H ⋆ P ⋆ R)) m := by fperm h

private theorem sep5_bn_ab_in {H P A B O R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ O ⋆ (H ⋆ P ⋆ R)) m) : (H ⋆ P ⋆ A ⋆ B ⋆ O ⋆ R) m := by fperm h

private theorem sep5_bn_ba_out {H P A B O R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ P ⋆ A ⋆ B ⋆ O ⋆ R) m) : (B ⋆ A ⋆ O ⋆ (H ⋆ P ⋆ R)) m := by fperm h

private theorem sep5_bn_ba_in {H P A B O R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ A ⋆ O ⋆ (H ⋆ P ⋆ R)) m) : (H ⋆ P ⋆ A ⋆ B ⋆ O ⋆ R) m := by fperm h

private theorem sep5_bn_cmp_out {H P A B O R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ P ⋆ A ⋆ B ⋆ O ⋆ R) m) : (A ⋆ B ⋆ (H ⋆ P ⋆ O ⋆ R)) m := by fperm h

private theorem int_ptr_mul_step (k u : Nat) :
    8 * (2048 + k * u + u) = 8 * (2048 + (k + 1) * u) := by
  rw [Nat.add_assoc, Nat.add_mul, Nat.one_mul]

private theorem int_ptr_mul_kstep (k d u : Nat) :
    8 * (2048 + k * u + d * u) = 8 * (2048 + (k + d) * u) := by
  rw [Nat.add_assoc, Nat.add_mul]

private theorem int_4u_lt58 {u : Nat} (h : 2048 + 16 * u < 2 ^ 58) : 4 * u < 2 ^ 58 :=
  Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.mul_le_mul_right u (by decide : 4 ≤ 16)) (Nat.le_add_left _ 2048)) h

private theorem int_u_lt58 {u : Nat} (h : 2048 + 16 * u < 2 ^ 58) : u < 2 ^ 58 :=
  Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left u (by decide : 0 < 4)) (int_4u_lt58 h)

private theorem int_4u_lt59 {u l : Nat} (h : 2048 + 16 * u < 2 ^ 58) (hl : l = 4 * u) :
    l < 2 ^ 59 :=
  hl ▸ Nat.lt_trans (int_4u_lt58 h) (by decide)

private theorem int_u_lt59 {u l : Nat} (h : 2048 + 16 * u < 2 ^ 58) (hl : l = u) :
    l < 2 ^ 59 :=
  hl ▸ Nat.lt_trans (int_u_lt58 h) (by decide)

private theorem int_lt63_of_le_4u {u k : Nat} (h : 2048 + 16 * u < 2 ^ 58) (hk : k ≤ 4 * u) :
    k < 2 ^ 63 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt hk (int_4u_lt58 h)) (by decide)

private theorem int_lt64_of_le_4u {u k : Nat} (h : 2048 + 16 * u < 2 ^ 58) (hk : k ≤ 4 * u) :
    k < 2 ^ 64 :=
  Nat.lt_trans (int_lt63_of_le_4u h hk) (by decide)

private theorem int_lt64_of_le_u {u k : Nat} (h : 2048 + 16 * u < 2 ^ 58) (hk : k ≤ u) :
    k < 2 ^ 64 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt hk (int_u_lt58 h)) (by decide)

private theorem int_add_le_of_le_sub {a b u : Nat} (ha : a ≤ u) (h : b ≤ u - a) : a + b ≤ u := by
  have h1 := Nat.add_le_add_left h a
  rwa [Nat.add_sub_of_le ha] at h1

private theorem list_splice_len {α : Type} (a b : List α) (p n : Nat)
    (hp : p + n ≤ a.length) (hb : n ≤ b.length) :
    (a.take p ++ (b.take n ++ (a.drop p).drop n)).length = a.length := by
  rw [List.length_append, List.length_append,
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right p n) hp),
    List.length_take_of_le hb, List.length_drop, List.length_drop, ← Nat.sub_add_eq,
    ← Nat.add_assoc, Nat.add_sub_of_le hp]

private theorem limbsVal_take1 (xs : List (BitVec 64)) (h0 : 0 < xs.length) :
    limbsVal (xs.take 1) = (xs[0]'h0).toNat := by
  rw [show (1 : Nat) = 0 + 1 from rfl, limbsVal_take_succ h0, limbsVal_take_zero,
    Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.zero_add]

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
  exact (bv64_ptr_add_unit work unit (2048 + 3 * unit.toNat)).trans
    (congrArg (work + BitVec.ofNat 64 ·) (int_ptr_mul_step 3 unit.toNat))

private theorem intPtrTmpMon_eq (work unit : BitVec 64) :
    intPtrTmpMon work unit = work + BitVec.ofNat 64 (8 * (2048 + 5 * unit.toNat)) := by
  dsimp only [intPtrTmpMon]; rw [intPtrTcoef_eq]
  exact (bv64_ptr_add_unit work unit (2048 + 4 * unit.toNat)).trans
    (congrArg (work + BitVec.ofNat 64 ·) (int_ptr_mul_step 4 unit.toNat))

private theorem intPtrTmpCoef_eq (work unit : BitVec 64) :
    intPtrTmpCoef work unit = work + BitVec.ofNat 64 (8 * (2048 + 6 * unit.toNat)) := by
  dsimp only [intPtrTmpCoef]; rw [intPtrTmpMon_eq]
  exact (bv64_ptr_add_unit work unit (2048 + 5 * unit.toNat)).trans
    (congrArg (work + BitVec.ofNat 64 ·) (int_ptr_mul_step 5 unit.toNat))

private theorem intPtrIx_eq (work unit : BitVec 64) :
    intPtrIx work unit = work + BitVec.ofNat 64 (8 * (2048 + 7 * unit.toNat)) := by
  dsimp only [intPtrIx]; rw [intPtrTmpCoef_eq]
  exact (bv64_ptr_add_unit work unit (2048 + 6 * unit.toNat)).trans
    (congrArg (work + BitVec.ofNat 64 ·) (int_ptr_mul_step 6 unit.toNat))

public theorem intPtrIx_from_tcoef (work unit : BitVec 64) :
    intPtrTcoef work unit + 3 * unit * 8 = intPtrIx work unit := by
  rw [intPtrTcoef_eq, intPtrIx_eq]
  exact (bv64_ptr_add_k_unit work unit (2048 + 4 * unit.toNat) 3).trans
    (congrArg (work + BitVec.ofNat 64 ·) (int_ptr_mul_kstep 4 3 unit.toNat))

private theorem intPtrIx2_eq (work unit : BitVec 64) :
    intPtrIx2 work unit = work + BitVec.ofNat 64 (8 * (2048 + 8 * unit.toNat)) := by
  dsimp only [intPtrIx2]; rw [intPtrIx_eq]
  exact (bv64_ptr_add_unit work unit (2048 + 7 * unit.toNat)).trans
    (congrArg (work + BitVec.ofNat 64 ·) (int_ptr_mul_step 7 unit.toNat))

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
  let a1 := hwm.2; let a2 := a1.2; let a3 := a2.2; let a4 := a3.2; let a5 := a4.2
  let a6 := a5.2; let a7 := a6.2; let a8 := a7.2; let a9 := a8.2; let a10 := a9.2
  let a11 := a10.2; let a12 := a11.2; let a13 := a12.2
  have hsep := a13.2
  rw [← intPtrPool_eq work, ← intPtrTmon_eq work unit, ← intPtrTcoef_eq work unit,
    ← intPtrTmpMon_eq work unit, ← intPtrTmpCoef_eq work unit, ← intPtrIx_eq work unit,
    ← intPtrIx2_eq work unit, ← intPtrBnPool_eq work unit, ← intPtrBnA_eq work unit,
    ← intPtrBnB_eq work unit, ← intPtrBnOut_eq work unit] at hsep
  exact ⟨hwm.1, a1.1, a2.1, a3.1, a4.1, a5.1, a6.1, a7.1, a8.1, a9.1, a10.1, a11.1, a12.1, a13.1,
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
  let w := intWorkMem_to_sep hm
  let w1 := w.2; let w2 := w1.2; let w3 := w2.2; let w4 := w3.2; let w5 := w4.2
  let w6 := w5.2; let w7 := w6.2; let w8 := w7.2; let w9 := w8.2; let w10 := w9.2
  let w11 := w10.2; let w12 := w11.2; let w13 := w12.2
  exact ⟨w.1, w1.1, w2.1, w3.1, w8.1, w12.1, w13.1, _, sep12_hdr_out w13.2,
    fun _ _ hh' hm' =>
      intWorkMem_of_sep hh' w1.1 w2.1 w3.1 w4.1 w5.1 w6.1 w7.1 w8.1 w9.1 w10.1 w11.1
        w12.1 w13.1 (sep12_hdr_in hm')⟩

/-- CPS split exposing `hdr`, `bnPool`, `bnOut` for `crp_bn_pack` / `crp_int_neg`. -/
private theorem intWorkMem_with_bnPack {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {P : Prop}
    (hm : (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m)
    (k : hdr.length = 2048 → bnPool.length = 4 * unit.toNat → bnOut.length = unit.toNat →
      64 ≤ unit.toNat → 2048 + 16 * unit.toNat < 2 ^ 58 →
      ∀ Rrest : Mem 64 → Prop,
        (array64 work hdr ⋆ array64 (intPtrBnPool work unit) bnPool ⋆
         array64 (intPtrBnOut work unit) bnOut ⋆ Rrest) m →
        (∀ hdr' bnPool' bnOut' m',
          hdr'.length = 2048 → bnPool'.length = 4 * unit.toNat → bnOut'.length = unit.toNat →
          (array64 work hdr' ⋆ array64 (intPtrBnPool work unit) bnPool' ⋆
           array64 (intPtrBnOut work unit) bnOut' ⋆ Rrest) m' →
          (IntWorkMem work unit.toNat hdr' pool tmon tcoef tmpMon tmpCoef ix ix2
            bnPool' bnA bnB bnOut' ⋆ R) m') → P) : P := by
  let w := intWorkMem_to_sep hm
  let w1 := w.2; let w2 := w1.2; let w3 := w2.2; let w4 := w3.2; let w5 := w4.2
  let w6 := w5.2; let w7 := w6.2; let w8 := w7.2; let w9 := w8.2; let w10 := w9.2
  let w11 := w10.2; let w12 := w11.2; let w13 := w12.2
  exact k w.1 w8.1 w11.1 w12.1 w13.1 _ (sep12_bnPack_out w13.2)
    fun _ _ _ _ hh' hbp' hbo' hm' =>
      intWorkMem_of_sep hh' w1.1 w2.1 w3.1 w4.1 w5.1 w6.1 w7.1 hbp' w9.1 w10.1 hbo'
        w12.1 w13.1 (sep12_bnPack_in hm')

/-- CPS split exposing `hdr`, `bnPool`, `bnA`, `bnB`, `bnOut` for `crp_int_add`/`mul`. -/
private theorem intWorkMem_with_bnOps {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {P : Prop}
    (hm : (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m)
    (k : hdr.length = 2048 → bnPool.length = 4 * unit.toNat →
      bnA.length = unit.toNat → bnB.length = unit.toNat → bnOut.length = unit.toNat →
      64 ≤ unit.toNat → 2048 + 16 * unit.toNat < 2 ^ 58 →
      ∀ Rrest : Mem 64 → Prop,
        (array64 work hdr ⋆ array64 (intPtrBnPool work unit) bnPool ⋆
         array64 (intPtrBnA work unit) bnA ⋆ array64 (intPtrBnB work unit) bnB ⋆
         array64 (intPtrBnOut work unit) bnOut ⋆ Rrest) m →
        (∀ hdr' bnPool' bnA' bnB' bnOut' m',
          hdr'.length = 2048 → bnPool'.length = 4 * unit.toNat →
          bnA'.length = unit.toNat → bnB'.length = unit.toNat → bnOut'.length = unit.toNat →
          (array64 work hdr' ⋆ array64 (intPtrBnPool work unit) bnPool' ⋆
           array64 (intPtrBnA work unit) bnA' ⋆ array64 (intPtrBnB work unit) bnB' ⋆
           array64 (intPtrBnOut work unit) bnOut' ⋆ Rrest) m' →
          (IntWorkMem work unit.toNat hdr' pool tmon tcoef tmpMon tmpCoef ix ix2
            bnPool' bnA' bnB' bnOut' ⋆ R) m') → P) : P := by
  let w := intWorkMem_to_sep hm
  let w1 := w.2; let w2 := w1.2; let w3 := w2.2; let w4 := w3.2; let w5 := w4.2
  let w6 := w5.2; let w7 := w6.2; let w8 := w7.2; let w9 := w8.2; let w10 := w9.2
  let w11 := w10.2; let w12 := w11.2; let w13 := w12.2
  exact k w.1 w8.1 w9.1 w10.1 w11.1 w12.1 w13.1 _ (sep12_bnOps_out w13.2)
    fun _ _ _ _ _ _ hh' hbp' hba' hbb' hbo' hm' =>
      intWorkMem_of_sep hh' w1.1 w2.1 w3.1 w4.1 w5.1 w6.1 w7.1 hbp' hba' hbb' hbo'
        w12.1 w13.1 (sep12_bnOps_in hm')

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
  let a1 := e1.2; let a2 := a1.2; let a3 := a2.2; let a4 := a3.2
  let a5 := a4.2; let a6 := a5.2; let a7 := a6.2; let a8 := a7.2; let a9 := a8.2
  let b1 := e2.2; let b2 := b1.2; let b3 := b2.2; let b4 := b3.2
  let b5 := b4.2; let b6 := b5.2; let b7 := b6.2; let b8 := b7.2; let b9 := b8.2
  refine ⟨Nat.le_trans e1.1 e2.1, Nat.le_trans a1.1 b1.1, Nat.le_trans a2.1 b2.1,
    take_prefix_trans e1.1 a3.1 b3.1, take_prefix_trans a1.1 a4.1 b4.1,
    take_prefix_trans a1.1 a5.1 b5.1, take_prefix_trans a2.1 a6.1 b6.1,
    b7.1.trans a7.1, Nat.le_trans a8.1 b8.1, ?_, ?_⟩
  · intro h hh
    have h12 := a9.1 h hh
    have h23 := b9.1 h (a7.1 ▸ hh)
    exact ⟨h23.1.trans h12.1, h23.2.trans h12.2⟩
  · intro t ht
    have h12 := a9.2 t ht
    have h23 := b9.2 t (Nat.lt_of_lt_of_le ht a8.1)
    exact ⟨h23.1.trans h12.1, h23.2.trans h12.2⟩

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
  have httop := hwf.2.2.2.2.2.1
  have hbu : base + len ≤ unit := Nat.le_trans hbd httop
  have hbtm : base + len ≤ tmon.length := le_of_le_of_eq hbu htmLen
  have hbtc : base + len ≤ tcoef.length := le_of_le_of_eq hbu htcLen
  rw [polySlice_prefix hext.2.2.2.2.1 hext.2.2.2.2.2.1 hbd
    (le_of_le_of_eq httop htmLen) (le_of_le_of_eq httop htmLen')
    (le_of_le_of_eq httop htcLen) (le_of_le_of_eq httop htcLen')]
  have hv : TermsValidB pool (hdr.getD 0 0#64).toNat bnPool (hdr.getD 7 0#64).toNat
      (polySlice tmon tcoef base len) := by
    intro t ht
    rcases List.mem_iff_getElem.mp ht with ⟨i, hi, rfl⟩
    have hil : i < len := polySlice_length _ _ _ _ hbtm hbtc ▸ hi
    have hbi_t : base + i < (hdr.getD 1 0#64).toNat :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hil base) hbd
    have hbi_u : base + i < unit := Nat.lt_of_lt_of_le hbi_t httop
    rw [polySlice_getElem _ _ _ _ i hil hbtm hbtc,
      bv64_getElem_getD0 tmon (htmLen ▸ hbi_u) rfl,
      bv64_getElem_getD0 tcoef (htcLen ▸ hbi_u) rfl]
    exact hwf.2.2.2.2.2.2.2.2.2.1 (base + i) hbi_t
  exact (polyDenB_prefix ctx hext.2.2.2.1 hext.1 (le_of_le_of_eq hwf'.2.1 hpLen')
    hext.2.2.2.2.2.2.1 hext.2.2.1 (le_of_le_of_eq hwf'.2.2.2.2.1 hbpLen') hv).2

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
  have hbh := hext.2.2.2.2.2.2.2.2.2.1 h hh
  have hbd := hwf.2.2.2.2.2.2.2.2.2.2.2.1 h hh
  unfold intHypDen; rw [hbh.1, hbh.2]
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
  have hbt := hext.2.2.2.2.2.2.2.2.2.2 t ht
  have hbd := hwf.2.2.2.2.2.2.2.2.2.2.2.2 t ht
  unfold intStepDen; rw [hbt.1, hbt.2]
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

private theorem array64_hdr89_eq (work : BitVec 64) (l : List (BitVec 64)) (hl : l.length = 2048) :
    array64 work l =
      (cell64 (work + 64#64) (l.getD 8 0#64) ⋆ cell64 (work + 72#64) (l.getD 9 0#64) ⋆
        (array64 work (l.take 8) ⋆ array64 (work + 80#64) (l.drop 10))) := by
  have h8 : 8 < l.length := hl ▸ by decide
  have h9 : 9 < l.length := hl ▸ by decide
  rw [array64_split_at work l 8 (Nat.le_of_lt h8), List.drop_eq_getElem_cons h8,
    List.drop_eq_getElem_cons h9, bv64_getElem_getD0 l h8 rfl, bv64_getElem_getD0 l h9 rfl]
  change (array64 work (l.take 8) ⋆
    (cell64 (work + 64#64) (l.getD 8 0#64) ⋆
      (cell64 (work + 64#64 + 8#64) (l.getD 9 0#64) ⋆
        array64 (work + 64#64 + 8#64 + 8#64) (l.drop 10)))) = _
  rw [BitVec.add_assoc work 64#64 8#64, BitVec.add_assoc work (64#64 + 8#64) 8#64]
  exact sep_hdr89_eq

private theorem int_hdr89_slots (hdr : List (BitVec 64)) (sa sb : BitVec 64)
    (hhL : hdr.length = 2048) :
    let h := (hdr.set 8 sa).set 9 sb
    h.length = 2048 ∧ h.getD 7 0#64 = hdr.getD 7 0#64 ∧
    (∀ j, j ≠ 8 → j ≠ 9 → h.getD j 0#64 = hdr.getD j 0#64) ∧
    h.getD 8 0#64 = sa ∧ h.getD 9 0#64 = sb := by
  intro h
  have hoth : ∀ j, j ≠ 8 → j ≠ 9 → h.getD j 0#64 = hdr.getD j 0#64 := fun j h8 h9 => by
    dsimp only [h]
    rw [bv64_getD_set_ne _ _ _ _ h9.symm, bv64_getD_set_ne _ _ _ _ h8.symm]
  exact ⟨len_set (len_set hhL), hoth 7 (by decide) (by decide), hoth,
    by dsimp only [h]
       rw [bv64_getD_set_ne _ _ _ _ (by decide), bv64_getD_set_self _ _ _ (hhL ▸ by decide)],
    by dsimp only [h]; exact bv64_getD_set_self _ _ _ (len_set hhL ▸ by decide)⟩

private theorem array64_hdr89_re (work : BitVec 64) (hdr : List (BitVec 64))
    (s8 s9 : BitVec 64) (hhL : hdr.length = 2048) :
    (cell64 (work + 64#64) s8 ⋆ cell64 (work + 72#64) s9 ⋆
      (array64 work (hdr.take 8) ⋆ array64 (work + 80#64) (hdr.drop 10))) =
      array64 work ((hdr.set 8 s8).set 9 s9) := by
  have hs := int_hdr89_slots hdr s8 s9 hhL
  rw [array64_hdr89_eq work _ hs.1, hs.2.2.2.1, hs.2.2.2.2,
    bv64_take_set_ge _ 8 9 s9 (by decide), bv64_take_set_ge _ 8 8 s8 (Nat.le_refl _),
    drop_set_of_lt _ 9 10 s9 (by decide), drop_set_of_lt _ 8 10 s8 (by decide)]

/-! ## 3. Pure BitVec / Tagged-`i63` / BigNum Arithmetic Lemmas -/

private theorem bv64_toInt_small_range (c : BitVec 64) :
    -(2 ^ 62 : Int) ≤ (c.sshiftRight 1).toInt ∧ (c.sshiftRight 1).toInt < (2 ^ 62 : Int) := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  have hlo : -(2 ^ 62 : Int) * ((2 ^ 1 : Nat) : Int) ≤ c.toInt := c.le_toInt
  have hhi : c.toInt < (2 ^ 62 : Int) * ((2 ^ 1 : Nat) : Int) := c.toInt_lt
  exact ⟨Int.le_ediv_of_mul_le (by decide) hlo, Int.ediv_lt_of_lt_mul (by decide) hhi⟩

private theorem bv64_ofInt_eq_u64 (v : BitVec 64) : BitVec.ofInt 64 (v.toNat : Int) = v := by
  rw [BitVec.ofInt_natCast]; exact bv64_ofNat_toNat v

private theorem bv64_ofInt_neg_eq_zero_sub (v : BitVec 64) :
    BitVec.ofInt 64 (-(v.toNat : Int)) = 0#64 - v := by
  rw [BitVec.ofInt_neg, bv64_ofInt_eq_u64, ← BitVec.zero_sub]

private theorem bv64_neg_toInt_eq (x : BitVec 64) : BitVec.ofInt 64 (-x.toInt) = 0#64 - x := by
  rw [BitVec.ofInt_neg, BitVec.ofInt_toInt, ← BitVec.zero_sub]

private theorem bv64_add_toInt_eq (x y : BitVec 64)
    (hx1 : -(2 ^ 62 : Int) ≤ x.toInt) (hx2 : x.toInt < (2 ^ 62 : Int))
    (hy1 : -(2 ^ 62 : Int) ≤ y.toInt) (hy2 : y.toInt < (2 ^ 62 : Int)) :
    (x + y).toInt = x.toInt + y.toInt := by
  rw [BitVec.toInt_add]
  exact Int.bmod_eq_of_le (Int.le_trans (by decide) (Int.add_le_add hx1 hy1))
    (Int.lt_of_lt_of_le (Int.add_lt_add hx2 hy2) (by decide))

private theorem int_natAbs_lt_of_bounds {a : Int} {n : Nat}
    (hlo : -(n : Int) < a) (hhi : a < (n : Int)) : a.natAbs < n := by
  cases a with
  | ofNat k => exact Int.ofNat_lt.mp hhi
  | negSucc k => exact Int.ofNat_lt.mp (Int.neg_lt_neg_iff.mp hlo)

private theorem int_bounds_of_natAbs_lt {a : Int} {n : Nat} (h : a.natAbs < n) :
    -(n : Int) ≤ a ∧ a < (n : Int) := by
  cases a with
  | ofNat k =>
    exact ⟨Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg n)) (Int.natCast_nonneg k),
      Int.ofNat_lt.mpr h⟩
  | negSucc k =>
    exact ⟨Int.le_of_lt (Int.neg_lt_neg (Int.ofNat_lt.mpr h)),
      Int.lt_of_lt_of_le (Int.negSucc_lt_zero k) (Int.natCast_nonneg n)⟩

private theorem bv64_mul_toInt_eq (x y : BitVec 64)
    (hx1 : -(2 ^ 31 : Int) < x.toInt) (hx2 : x.toInt < (2 ^ 31 : Int))
    (hy1 : -(2 ^ 31 : Int) < y.toInt) (hy2 : y.toInt < (2 ^ 31 : Int)) :
    (x * y).toInt = x.toInt * y.toInt ∧
      -(2 ^ 62 : Int) ≤ x.toInt * y.toInt ∧ x.toInt * y.toInt < (2 ^ 62 : Int) := by
  have habs : (x.toInt * y.toInt).natAbs < 2 ^ 62 := by
    rw [Int.natAbs_mul]
    exact Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_lt (int_natAbs_lt_of_bounds hx1 hx2)
        (int_natAbs_lt_of_bounds hy1 hy2)) (by decide)
  obtain ⟨hlo, hhi⟩ := int_bounds_of_natAbs_lt habs
  refine ⟨?_, hlo, hhi⟩
  rw [BitVec.toInt_mul]
  exact Int.bmod_eq_of_le (Int.le_trans (by decide) hlo) (Int.lt_trans hhi (by decide))

private theorem bv64_toNat_eq_toInt_of_nonneg (x : BitVec 64) (hx : 0 ≤ x.toInt) :
    (x.toNat : Int) = x.toInt := by
  rw [BitVec.toInt_eq_msb_cond]
  cases hm : x.msb with
  | false => rw [ite_eq_right Bool.false_ne_true]
  | true =>
    have hneg : x.toInt < 0 := by
      rw [BitVec.toInt_eq_msb_cond, hm, ite_eq_left rfl]
      exact Int.sub_neg_of_lt (Int.ofNat_lt.mpr x.isLt)
    exact absurd hneg (Int.not_lt.mpr hx)

private theorem bv64_neg_toNat_eq_of_neg (x : BitVec 64) (hx : x.toInt < 0) :
    ((0#64 - x).toNat : Int) = -x.toInt := by
  have hmsb : x.msb = true := by
    cases hm : x.msb with
    | true => rfl
    | false =>
      have hnn : 0 ≤ x.toInt := by
        rw [BitVec.toInt_eq_msb_cond, hm, ite_eq_right Bool.false_ne_true]
        exact Int.natCast_nonneg _
      exact absurd hx (Int.not_lt.mpr hnn)
  have hpos : 0 < x.toNat := by
    rw [BitVec.msb_eq_toNat] at hmsb
    exact Nat.lt_of_lt_of_le (by decide : 0 < 2 ^ 63) (of_decide_eq_true hmsb)
  have hsub : (0#64 - x).toNat = 2 ^ 64 - x.toNat := by
    rw [BitVec.toNat_sub, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.add_zero,
      Nat.mod_eq_of_lt (Nat.sub_lt (by decide) hpos)]
  rw [BitVec.toInt_eq_msb_cond, hmsb, ite_eq_left rfl, hsub, Int.ofNat_sub (Nat.le_of_lt x.isLt),
    Int.neg_sub]

private theorem bv64_and1_eq_zero_or_one (c : BitVec 64) :
    (c &&& 1#64) = 0#64 ∨ (c &&& 1#64) = 1#64 := by
  have h : (c &&& 1#64).toNat = c.toNat % 2 := by
    rw [BitVec.toNat_and]
    change c.toNat &&& (2 ^ 1 - 1) = c.toNat % 2
    exact Nat.and_two_pow_sub_one_eq_mod c.toNat 1
  rcases Nat.mod_two_eq_zero_or_one c.toNat with h0 | h1
  · exact Or.inl (BitVec.eq_of_toNat_eq (h.trans h0))
  · exact Or.inr (BitVec.eq_of_toNat_eq (h.trans h1))

private theorem bv64_and1_eq_one_of_ne_zero (c : BitVec 64) (h : (c &&& 1#64) ≠ 0#64) :
    (c &&& 1#64) = 1#64 := by
  rcases bv64_and1_eq_zero_or_one c with h0 | h1; exact absurd h0 h; exact h1

private theorem bv64_shl1_props (x : BitVec 64) (hx : x.toNat < 2 ^ 63) :
    (x <<< 1).toNat = x.toNat * 2 ∧ ((x <<< 1) &&& 1#64) = 0#64 ∧
    ((x <<< 1) >>> 1).toNat = x.toNat := by
  have h2 : x.toNat * 2 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx (by decide)) (by decide)
  have hshl : (x <<< 1).toNat = x.toNat * 2 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt h2]
  refine ⟨hshl, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change (x <<< 1).toNat &&& (2 ^ 1 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod, hshl, Nat.mul_mod_left]
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one, hshl,
      Nat.mul_div_cancel _ (by decide)]

private theorem bv64_shl1_or_bit (n s : BitVec 64) (hn : n.toNat < 2 ^ 63)
    (hs : s = 0#64 ∨ s = 1#64) :
    (((n <<< 1) ||| (s &&& 1#64)) >>> 1).toNat = n.toNat ∧
    (((n <<< 1) ||| (s &&& 1#64)) &&& 1#64) = s := by
  obtain ⟨hshl, heven, _⟩ := bv64_shl1_props n hn
  have hsAnd : (s &&& 1#64) = s := by rcases hs with rfl | rfl <;> rfl
  have hand0 : ((n <<< 1) &&& (s &&& 1#64)) = 0#64 := by
    rcases hs with rfl | rfl
    · rw [show (0#64 &&& 1#64 : BitVec 64) = 0#64 from rfl, BitVec.and_zero]
    · exact heven
  have hadd := (BitVec.add_eq_or_of_and_eq_zero (x := n <<< 1) (y := s &&& 1#64) hand0).symm
  have h2lt : n.toNat * 2 + 1 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (show n.toNat * 2 + 1 < (n.toNat + 1) * 2 by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_succ_self _)
      (Nat.le_trans (Nat.mul_le_mul_right 2 hn) (by decide))
  refine ⟨?_, ?_⟩
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one, hadd, BitVec.toNat_add,
      hshl, hsAnd]
    rcases hs with rfl | rfl
    · rw [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.add_zero,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_succ_self _) h2lt), Nat.mul_div_cancel _ (by decide)]
    · rw [show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h2lt,
        Nat.mul_comm n.toNat 2, Nat.mul_add_div (by decide)]
      rfl
  · rw [BitVec.and_or_distrib_right, heven, BitVec.zero_or, hsAnd, hsAnd]

private theorem cmpResult64_spec (x y : Nat) :
    (cmpResult64 x y = 0#64 → x = y) ∧
    (0 < (cmpResult64 x y).toInt → y < x) ∧
    (cmpResult64 x y ≠ 0#64 → ¬(0 < (cmpResult64 x y).toInt) → x < y) := by
  unfold cmpResult64
  by_cases hlt : x < y
  · rw [ite_eq_left hlt]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ _ => hlt⟩
  · rw [ite_eq_right hlt]
    by_cases hgt : y < x
    · rw [ite_eq_left hgt]
      exact ⟨fun h => absurd h (by decide), fun _ => hgt, fun _ h => absurd (by decide) h⟩
    · rw [ite_eq_right hgt]
      exact ⟨fun _ => Nat.le_antisymm (Nat.not_lt.mp hgt) (Nat.not_lt.mp hlt),
        fun h => absurd h (by decide), fun h => absurd rfl h⟩

private theorem int_signed_add_same (s : BitVec 64) (hs : s = 0#64 ∨ s = 1#64) (x y : Nat) :
    (if s = 1#64 then -((x + y : Nat) : Int) else ((x + y : Nat) : Int)) =
      (if s = 1#64 then -(x : Int) else (x : Int)) +
        (if s = 1#64 then -(y : Int) else (y : Int)) := by
  rcases hs with rfl | rfl
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      Int.natCast_add]
  · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, Int.natCast_add, Int.neg_add]

private theorem int_signed_add_diff_eq (sa sb : BitVec 64)
    (hsa : sa = 0#64 ∨ sa = 1#64) (hsb : sb = 0#64 ∨ sb = 1#64) (hne : sa ≠ sb) (x : Nat) :
    (0 : Int) = (if sa = 1#64 then -(x : Int) else (x : Int)) +
      (if sb = 1#64 then -(x : Int) else (x : Int)) := by
  rcases hsa with rfl | rfl <;> rcases hsb with rfl | rfl
  · exact absurd rfl hne
  · rw [ite_eq_right (by decide), ite_eq_left rfl, Int.add_right_neg]
  · rw [ite_eq_left rfl, ite_eq_right (by decide), Int.add_left_neg]
  · exact absurd rfl hne

private theorem int_signed_add_diff_gt (sa sb : BitVec 64)
    (hsa : sa = 0#64 ∨ sa = 1#64) (hsb : sb = 0#64 ∨ sb = 1#64) (hne : sa ≠ sb)
    {x y : Nat} (hyx : y ≤ x) :
    (if sa = 1#64 then -((x - y : Nat) : Int) else ((x - y : Nat) : Int)) =
      (if sa = 1#64 then -(x : Int) else (x : Int)) +
        (if sb = 1#64 then -(y : Int) else (y : Int)) := by
  rcases hsa with rfl | rfl <;> rcases hsb with rfl | rfl
  · exact absurd rfl hne
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, Int.ofNat_sub hyx,
      Int.sub_eq_add_neg]
  · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by decide), Int.ofNat_sub hyx, Int.neg_sub,
      Int.sub_eq_add_neg, Int.add_comm]
  · exact absurd rfl hne

private theorem int_signed_mul (sa sb : BitVec 64)
    (hsa : sa = 0#64 ∨ sa = 1#64) (hsb : sb = 0#64 ∨ sb = 1#64) (x y : Nat) :
    (if (sa ^^^ sb) = 1#64 then -((x * y : Nat) : Int) else ((x * y : Nat) : Int)) =
      (if sa = 1#64 then -(x : Int) else (x : Int)) *
        (if sb = 1#64 then -(y : Int) else (y : Int)) := by
  rcases hsa with rfl | rfl <;> rcases hsb with rfl | rfl
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      Int.natCast_mul]
  · rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_left rfl, Int.natCast_mul,
      Int.mul_neg]
  · rw [ite_eq_left (by decide), ite_eq_left rfl, ite_eq_right (by decide), Int.natCast_mul,
      Int.neg_mul]
  · rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left rfl, Int.natCast_mul,
      Int.neg_mul, Int.mul_neg, Int.neg_neg]

private theorem int_xor01 (sa sb : BitVec 64)
    (hsa : sa = 0#64 ∨ sa = 1#64) (hsb : sb = 0#64 ∨ sb = 1#64) :
    (sa ^^^ sb) = 0#64 ∨ (sa ^^^ sb) = 1#64 := by
  rcases hsa with rfl | rfl <;> rcases hsb with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem int_signed_neg_xor (s : BitVec 64) (hs : s = 0#64 ∨ s = 1#64) (x : Nat) :
    (if (s ^^^ 1#64) = 1#64 then -(x : Int) else (x : Int)) =
      -(if s = 1#64 then -(x : Int) else (x : Int)) := by
  rcases hs with rfl | rfl
  · rw [ite_eq_left (by decide), ite_eq_right (by decide)]
  · rw [ite_eq_right (by decide), ite_eq_left rfl, Int.neg_neg]

private theorem bn_pack_fit_bound {unit btop : BitVec 64} {n : Nat}
    (hu64 : 64 ≤ unit.toNat) (hu58 : 2048 + 16 * unit.toNat < 2 ^ 58)
    (hnLe : n ≤ unit.toNat)
    (hLeRem : btop.toNat ≤ (4#64 * unit - 1#64 - BitVec.ofNat 64 n).toNat) :
    btop.toNat + 1 + n ≤ 4 * unit.toNat := by
  have hb4 : (4#64 * unit).toNat = 4 * unit.toNat := by
    rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (int_lt64_of_le_4u hu58 (Nat.le_refl _))]
  have h1le4u : 1 ≤ 4 * unit.toNat :=
    Nat.le_trans (by decide : 1 ≤ 4 * 64) (Nat.mul_le_mul_left 4 hu64)
  have h1 : (4#64 * unit - 1#64).toNat = 4 * unit.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (hb4.symm ▸ h1le4u)), hb4]; rfl
  have hn1le : n + 1 ≤ 4 * unit.toNat := by
    have hu4 : unit.toNat + unit.toNat ≤ 4 * unit.toNat :=
      Nat.le_trans (by rw [← Nat.two_mul]; exact Nat.le_refl _)
        (Nat.mul_le_mul_right unit.toNat (by decide : 2 ≤ 4))
    exact Nat.le_trans (Nat.add_le_add hnLe (Nat.le_trans (by decide : 1 ≤ 64) hu64)) hu4
  have hnNat : (BitVec.ofNat 64 n).toNat = n := toNat_ofNat_lt64 (int_lt64_of_le_u hu58 hnLe)
  have hnSub : n ≤ 4 * unit.toNat - 1 := Nat.le_sub_of_add_le hn1le
  have hrem : (4#64 * unit - 1#64 - BitVec.ofNat 64 n).toNat = 4 * unit.toNat - 1 - n := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h1, hnNat]; exact hnSub)), h1, hnNat]
  rw [hrem] at hLeRem
  have h2 := int_add_le_of_le_sub hnSub hLeRem
  rw [Nat.add_comm] at h2
  have h3 := int_add_le_of_le_sub h1le4u h2
  rwa [Nat.add_comm, Nat.add_right_comm] at h3

/-! ## 4. Opaque Head-Stepping WP Helpers, `crp_bn_pack_wp`, & `crp_bn_unpack_wp` -/

private theorem wp_step_neg_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (-a.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.neg i64) (a, ())) k) m := by
  rw [wp_let_neg_eq]; dsimp only [lift1, i64]; exact hk

private theorem wp_step_and1_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a &&& 1#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and i64) (.var a, .imm 1, ())) k) m := by
  rw [wp_let_and_eq]; dsimp only [lift2, i64, Arg.val]; exact hk

private theorem wp_step_or1_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a ||| 1#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.or i64) (.var a, .imm 1, ())) k) m := by
  rw [wp_let_or_eq]; dsimp only [lift2, i64, Arg.val]; exact hk

private theorem wp_step_xor1_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a ^^^ 1#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.xor i64) (.var a, .imm 1, ())) k) m := by
  rw [wp_let_xor_eq]; dsimp only [lift2, i64, Arg.val]; exact hk

private theorem wp_step_shl1_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a <<< 1, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.shl i64) (.var a, .imm 1, ())) k) m := by
  rw [wp_let_shl_eq]; dsimp only [lift2, i64, Arg.val]; exact hk

private theorem wp_step_lshr1_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a >>> 1, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.lshr i64) (.var a, .imm 1, ())) k) m := by
  rw [wp_let_lshr_eq]; dsimp only [lift2, i64, Arg.val]; exact hk

private theorem wp_step_ashr1_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.sshiftRight 1, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun p =>
      .let_ (Op.mk (.ashr i64) (.var a, .var p.1, ())) k) m := by
  rw [wp_let_sext_eq, wp_let_ashr_eq]; dsimp only [lift2, i64, Arg.val]; exact hk

private theorem wp_step_sext0_64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (0#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 0, ())) k) m := by
  rw [wp_let_sext_eq]; exact hk

private theorem wp_ptr_unit_init {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {w u kMul : Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (w + 16384#64 + kMul * u * 8#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.imm 2048#64, .imm 8#64, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var w, .var p1.1, ())) fun p2 =>
      .let_ (Op.mk (.mul i64) (.imm kMul, .var u, ())) fun p3 =>
      .let_ (Op.mk (.mul i64) (.var p3.1, .imm 8#64, ())) fun p4 =>
      .let_ (Op.mk (.add i64) (.var p2.1, .var p4.1, ())) k) m :=
  wp_mul_add (wp_step_mul_i64 (wp_mul_add hk))

private theorem wp_ptr2_init {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {w u k1 k2 : Val i64} {k : Tup Val [i64] → Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (w + 16384#64 + k1 * u * 8#64, ())
                      (w + 16384#64 + k2 * u * 8#64, ())) m) :
    wp Γ Q X
      (.let_ (Op.mk (.mul i64) (.imm 2048#64, .imm 8#64, ())) fun p1 =>
       .let_ (Op.mk (.add i64) (.var w, .var p1.1, ())) fun p2 =>
       .let_ (Op.mk (.mul i64) (.imm k1, .var u, ())) fun p3 =>
       .let_ (Op.mk (.mul i64) (.var p3.1, .imm 8#64, ())) fun p4 =>
       .let_ (Op.mk (.add i64) (.var p2.1, .var p4.1, ())) fun r1 =>
       .let_ (Op.mk (.mul i64) (.imm 2048#64, .imm 8#64, ())) fun q1 =>
       .let_ (Op.mk (.add i64) (.var w, .var q1.1, ())) fun q2 =>
       .let_ (Op.mk (.mul i64) (.imm k2, .var u, ())) fun q3 =>
       .let_ (Op.mk (.mul i64) (.var q3.1, .imm 8#64, ())) fun q4 =>
       .let_ (Op.mk (.add i64) (.var q2.1, .var q4.1, ())) fun r2 => k r1 r2) m :=
  wp_ptr_unit_init (wp_ptr_unit_init hk)

private theorem wp_small_tag_ret {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {v : Val i64} (hk : Q ((v <<< 1) ||| 1#64, ()) m) :
    wp Γ Q X (.let_ (Op.mk (.shl i64) (.var v, .imm 1, ())) fun p1 =>
      .let_ (Op.mk (.or i64) (.var p1.1, .imm 1, ())) fun p2 =>
      .ret (.var p2.1, ())) m :=
  wp_step_shl1_i64 (wp_step_or1_i64 hk)

private theorem wp_fast_check_both_small {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a b : Val i64} {J : Cont []}
    {k : Tup Val [i64] → Tup Val [i64] → Expr Val Cont rs}
    (hjmp : wp Γ Q X (.jump J ()) m)
    (hk : (a &&& 1#64) = 1#64 → (b &&& 1#64) = 1#64 →
      wp Γ Q X (k (a.sshiftRight 1, ()) (b.sshiftRight 1, ())) m) :
    wp Γ Q X
      (.let_ (Op.mk (.and i64) (.var a, .imm 1, ())) fun p1 =>
       .let_ (Op.mk (.cmp .ne i64 .bool rfl) (.var p1.1, .imm 0, ())) fun c1 =>
       .jnz (.var c1.1)
         (.let_ (Op.mk (.and i64) (.var b, .imm 1, ())) fun p2 =>
          .let_ (Op.mk (.cmp .ne i64 .bool rfl) (.var p2.1, .imm 0, ())) fun c2 =>
          .jnz (.var c2.1)
            (.let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun s1 =>
             .let_ (Op.mk (.ashr i64) (.var a, .var s1.1, ())) fun sa =>
             .let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun s2 =>
             .let_ (Op.mk (.ashr i64) (.var b, .var s2.1, ())) fun sb => k sa sb)
            (.jump J ()))
         (.jump J ())) m :=
  wp_step_and1_i64 (wp_jnz_ne
    (fun ha => wp_step_and1_i64 (wp_jnz_ne
      (fun hb => wp_step_ashr1_i64 (wp_step_ashr1_i64
        (hk (bv64_and1_eq_one_of_ne_zero a ha) (bv64_and1_eq_one_of_ne_zero b hb))))
      fun _ => hjmp))
    fun _ => hjmp)

private theorem wp_jnz_ule {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val.toNat ≤ b.val.toNat → wp Γ Q X t m)
    (he : b.val.toNat < a.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_ule_eq]; unfold BitVec.ule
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

private theorem wp_load_imm_k {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} (i : Nat)
    (hi : i < xs.length) (hm : (array64 base xs ⋆ R) m)
    {k : Val i64 → Expr Val Cont rs}
    (hk : ∀ v : BitVec 64, v = xs.getD i 0#64 → wp Γ Q X (k v) m) :
    wp Γ Q X
      (.let_ (Op.mk (.mul i64) (.imm (BitVec.ofNat 64 i), .imm 8, ())) fun p1 =>
       .let_ (Op.mk (.add i64) (.var base, .var p1.1, ())) fun p2 =>
       .load i64 (.var p2.1) k) m :=
  wp_mul_add (wp_load_array64 (addr_mul8_imm base i) hi hm
    (hk (xs[i]'hi) (bv64_getElem_getD0 xs hi rfl)))

private theorem wp_load_mul_k {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base idx : Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    (hi : idx.toNat < xs.length) (hm : (array64 base xs ⋆ R) m)
    {k : Val i64 → Expr Val Cont rs}
    (hk : ∀ v : BitVec 64, v = xs.getD idx.toNat 0#64 → wp Γ Q X (k v) m) :
    wp Γ Q X
      (.let_ (Op.mk (.mul i64) (.var idx, .imm 8, ())) fun p1 =>
       .let_ (Op.mk (.add i64) (.var base, .var p1.1, ())) fun p2 =>
       .load i64 (.var p2.1) k) m :=
  wp_mul_add (wp_load_array64 (addr_mul8_var base idx) hi hm
    (hk (xs[idx.toNat]'hi) (bv64_getElem_getD0 xs hi rfl)))

private theorem wp_load_c8_c9 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {work sa sb : BitVec 64} {Rhdr P A B O R : Mem 64 → Prop}
    {k : BitVec 64 → BitVec 64 → Expr Val Cont rs}
    (hm : ((cell64 (work + 64#64) sa ⋆ cell64 (work + 72#64) sb ⋆ Rhdr) ⋆ P ⋆ A ⋆ B ⋆ O ⋆ R) m)
    (hk : wp Γ Q X (k sa sb) m) :
    wp Γ Q X
      (.let_ (Op.mk (.mul i64) (.imm 8#64, .imm 8#64, ())) fun p1 =>
       .let_ (Op.mk (.add i64) (.var work, .var p1.1, ())) fun p2 =>
       .load i64 (.var p2.1) fun v1 =>
       .let_ (Op.mk (.mul i64) (.imm 9#64, .imm 8#64, ())) fun q1 =>
       .let_ (Op.mk (.add i64) (.var work, .var q1.1, ())) fun q2 =>
       .load i64 (.var q2.1) fun v2 => k v1 v2) m :=
  wp_mul_add (wp_load_cell64 (sep_c8_out hm) (wp_mul_add (wp_load_cell64 (sep_c9_out hm) hk)))

private theorem call_step_ret {Γ : Env} {as : List Ty} {f : Sym} {S : Spec as [i64]}
    (hHas : Γ.Has f S) (vs : Tup Val as) {args : Tup (Arg Val) as} {hint : InlineHint}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hS : S vs m Q X) (hv : vals args = vs := by rfl) :
    wp Γ Q X (.call f args (fun (r : Tup Val [i64]) => .ret (.var r.1, ())) hint) m :=
  ⟨_, X, hHas _ _ _ _ (hv.symm ▸ hS), fun _ _ h => h, fun _ _ _ _ h => h⟩

/-- Shared `bn_copy` from `bnPool` at `off + 1` into `dst` (used by `crp_bn_unpack` &
`crp_int_neg`). -/
private theorem wp_copy_from_bnPool {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hCopy : Γ.Has "bn_copy" bnCopySpec)
    {pPool dst off n : BitVec 64} {bnPool dstXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Tup Val [] → Expr Val Cont rs} {hint : InlineHint}
    (hnDst : n.toNat ≤ dstXs.length) (hend : off.toNat + 1 + n.toNat ≤ bnPool.length)
    (hb64 : off.toNat + 1 < 2 ^ 64)
    (hm : (array64 pPool bnPool ⋆ array64 dst dstXs ⋆ R) m)
    (hk : ∀ dstXs' m', dstXs'.length = dstXs.length →
      dstXs'.take n.toNat = (bnPool.drop (off.toNat + 1)).take n.toNat →
      (array64 pPool bnPool ⋆ array64 dst dstXs' ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X
      (.let_ (Op.mk (.mul i64) (.var off, .imm 8#64, ())) fun p1 =>
       .let_ (Op.mk (.add i64) (.var pPool, .var p1.1, ())) fun p2 =>
       .let_ (Op.mk (.mul i64) (.imm 1#64, .imm 8#64, ())) fun q1 =>
       .let_ (Op.mk (.add i64) (.var p2.1, .var q1.1, ())) fun q2 =>
       .call (as := [i64, i64, i64]) "bn_copy" (.var dst, .var q2.1, .var n, ()) k hint) m := by
  have hb1 : off.toNat + 1 ≤ bnPool.length := Nat.le_trans (Nat.le_add_right _ _) hend
  have hsp := array64_split_at pPool bnPool (off.toNat + 1) hb1
  have hptr := kit_ptr_step_succ8 pPool off hb64
  have hleDrop : n.toNat ≤ (bnPool.drop (off.toNat + 1)).length := by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ hend)
  have hm1 : (array64 dst dstXs ⋆
      array64 (pPool + off * 8#64 + 1#64 * 8#64) (bnPool.drop (off.toNat + 1)) ⋆
      (array64 pPool (bnPool.take (off.toNat + 1)) ⋆ R)) m := by
    rw [hptr]; rw [hsp] at hm; exact sep_copy_from_out hm
  refine wp_mul_add (wp_mul_add (call_step_vs hCopy
    (dst, pPool + off * 8#64 + 1#64 * 8#64, n, ())
    ⟨dstXs, _, _, hnDst, hleDrop, hm1, fun m' hm' => ?_⟩))
  have htkL : ((bnPool.drop (off.toNat + 1)).take n.toNat).length = n.toNat :=
    List.length_take_of_le hleDrop
  have hdst'L : ((bnPool.drop (off.toNat + 1)).take n.toNat ++ dstXs.drop n.toNat).length =
      dstXs.length := by
    rw [List.length_append, htkL, List.length_drop, Nat.add_sub_of_le hnDst]
  have hmBack : (array64 pPool bnPool ⋆
      array64 dst ((bnPool.drop (off.toNat + 1)).take n.toNat ++ dstXs.drop n.toNat) ⋆ R) m' := by
    rw [hsp, ← hptr]; exact sep_copy_from_in hm'
  exact hk _ m' hdst'L (List.take_left' htkL) hmBack

/-- Shared `bn_copy` into `bnPool1` at `btop + 1` from `bnOut` (for `crp_bn_pack`). -/
private theorem wp_copy_into_bnPool {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hCopy : Γ.Has "bn_copy" bnCopySpec)
    {pPool pOut btop n : BitVec 64} {bnPool1 bnOut : List (BitVec 64)}
    {Rhdr Rrest : Mem 64 → Prop} {k : Tup Val [] → Expr Val Cont rs} {hint : InlineHint}
    (hfit : btop.toNat + 1 + n.toNat ≤ bnPool1.length) (hnOut : n.toNat ≤ bnOut.length)
    (hb64 : btop.toNat + 1 < 2 ^ 64)
    (hm : (array64 pPool bnPool1 ⋆ (Rhdr ⋆ array64 pOut bnOut ⋆ Rrest)) m)
    (hk : ∀ bnPool' m',
      bnPool' = bnPool1.take (btop.toNat + 1) ++
        (bnOut.take n.toNat ++ (bnPool1.drop (btop.toNat + 1)).drop n.toNat) →
      (Rhdr ⋆ array64 pPool bnPool' ⋆ array64 pOut bnOut ⋆ Rrest) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X
      (.let_ (Op.mk (.mul i64) (.var btop, .imm 8#64, ())) fun p1 =>
       .let_ (Op.mk (.add i64) (.var pPool, .var p1.1, ())) fun p2 =>
       .let_ (Op.mk (.mul i64) (.imm 1#64, .imm 8#64, ())) fun q1 =>
       .let_ (Op.mk (.add i64) (.var p2.1, .var q1.1, ())) fun q2 =>
       .call (as := [i64, i64, i64]) "bn_copy" (.var q2.1, .var pOut, .var n, ()) k hint) m := by
  have hb1 : btop.toNat + 1 ≤ bnPool1.length := Nat.le_trans (Nat.le_add_right _ _) hfit
  have hsp := array64_split_at pPool bnPool1 (btop.toNat + 1) hb1
  have hptr := kit_ptr_step_succ8 pPool btop hb64
  have hleDrop : n.toNat ≤ (bnPool1.drop (btop.toNat + 1)).length := by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ hfit)
  have hm1 : (array64 (pPool + btop * 8#64 + 1#64 * 8#64) (bnPool1.drop (btop.toNat + 1)) ⋆
      array64 pOut bnOut ⋆ (array64 pPool (bnPool1.take (btop.toNat + 1)) ⋆ Rhdr ⋆ Rrest)) m := by
    rw [hptr]; rw [hsp] at hm; exact sep_pack_copy_out hm
  refine wp_mul_add (wp_mul_add (call_step_vs hCopy
    (pPool + btop * 8#64 + 1#64 * 8#64, pOut, n, ())
    ⟨_, bnOut, _, hleDrop, hnOut, hm1, fun m' hm' => ?_⟩))
  have htkL : (bnPool1.take (btop.toNat + 1)).length = btop.toNat + 1 := List.length_take_of_le hb1
  have hre : (array64 pPool (bnPool1.take (btop.toNat + 1)) ⋆
      array64 (pPool + btop * 8#64 + 1#64 * 8#64)
        (bnOut.take n.toNat ++ (bnPool1.drop (btop.toNat + 1)).drop n.toNat)) =
      array64 pPool (bnPool1.take (btop.toNat + 1) ++
        (bnOut.take n.toNat ++ (bnPool1.drop (btop.toNat + 1)).drop n.toNat)) := by
    symm; rw [array64_append pPool (bnPool1.take (btop.toNat + 1)), htkL, ← hptr]
  exact hk _ m' rfl (hre ▸ sep_pack_copy_in hm')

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
  have hnLeNl : n.toNat ≤ nlimbs := hnEq ▸ trimLenLoop_le bnOut nlimbs
  have hnLeU : n.toNat ≤ unit := Nat.le_trans hnLeNl hnl
  have hnLeBo : n.toNat ≤ bnOut.length := hboL ▸ hnLeU
  have hb1Le4u : btop.toNat + 1 ≤ 4 * unit := Nat.le_trans (Nat.le_add_right _ _) hfit
  have hbLe4u : btop.toNat ≤ 4 * unit := Nat.le_trans (Nat.le_succ _) hb1Le4u
  have hbp1L : bnPool1.length = 4 * unit := len_set hbpL
  have hbp'L : bnPool'.length = 4 * unit :=
    hbp1L ▸ list_splice_len bnPool1 bnOut (btop.toNat + 1) n.toNat (hbp1L ▸ hfit) hnLeBo
  have htkL : (bnPool1.take (btop.toNat + 1)).length = btop.toNat + 1 :=
    List.length_take_of_le (hbp1L ▸ hb1Le4u)
  have hpref : bnPool'.take btop.toNat = bnPool.take btop.toNat := by
    dsimp only [bnPool']
    rw [List.take_append_of_le_length (htkL.symm ▸ Nat.le_succ _),
      List.take_take, Nat.min_eq_left (Nat.le_succ _)]
    exact bv64_take_set_ge bnPool btop.toNat btop.toNat hdrW (Nat.le_refl _)
  obtain ⟨hrNat, hrEven, hrOff⟩ := bv64_shl1_props btop (int_lt63_of_le_4u hu58 hbLe4u)
  have hrNe0 : r ≠ 0#64 := fun hz =>
    Nat.ne_of_gt (Nat.mul_pos hbtop1 (by decide : 0 < 2))
      (hrNat.symm.trans (congrArg BitVec.toNat hz))
  have hbLtBp' : btop.toNat < bnPool'.length := hbp'L ▸ hb1Le4u
  have hhdrGet : bnPool'.getD btop.toNat 0#64 = hdrW := by
    rw [getD_eq_getElem _ _ _ hbLtBp']
    dsimp only [bnPool']
    rw [List.getElem_append_left (htkL.symm ▸ Nat.lt_succ_self _), List.getElem_take]
    exact List.getElem_set_self (hbp1L ▸ hb1Le4u)
  obtain ⟨hhdrN, hhdrS⟩ := bv64_shl1_or_bit n sign
    (int_lt63_of_le_4u hu58 (Nat.le_trans hnLeU (Nat.le_mul_of_pos_left unit (by decide)))) hsign
  have hlimbsEq : (bnPool'.drop (btop.toNat + 1)).take n.toNat = bnOut.take n.toNat := by
    dsimp only [bnPool']
    rw [List.drop_left' htkL, List.take_left' (List.length_take_of_le hnLeBo)]
  have htopNz : bnPool'.getD (btop.toNat + n.toNat) 0#64 ≠ 0#64 := by
    have hnz := trimLenLoop_nonzero bnOut nlimbs (hnEq ▸ hnPos)
    rw [← hnEq] at hnz
    have hbnLt : btop.toNat + n.toNat < bnPool'.length :=
      hbp'L ▸ Nat.lt_of_lt_of_le
        (show btop.toNat + n.toNat < btop.toNat + 1 + n.toNat by
          rw [Nat.add_right_comm]; exact Nat.lt_succ_self _) hfit
    have hn1Lt : n.toNat - 1 < n.toNat := Nat.sub_lt hnPos (by decide)
    have hltOut : n.toNat - 1 < bnOut.length := Nat.lt_of_lt_of_le hn1Lt hnLeBo
    have hidx : btop.toNat + 1 + (n.toNat - 1) = btop.toNat + n.toNat := by
      rw [Nat.add_assoc, Nat.add_comm 1, Nat.sub_add_cancel hnPos]
    have hget : bnPool'[btop.toNat + n.toNat]'hbnLt =
        ((bnPool'.drop (btop.toNat + 1)).take n.toNat)[n.toNat - 1]'(by
          rw [hlimbsEq, List.length_take_of_le hnLeBo]; exact hn1Lt) := by
      rw [List.getElem_take, List.getElem_drop]; congr 1; exact hidx.symm
    rw [getD_eq_getElem _ _ _ hbnLt, hget]
    simp only [hlimbsEq, List.getElem_take]
    rw [getElem!_pos bnOut (n.toNat - 1) hltOut] at hnz
    exact hnz
  refine ⟨hbp'L, hpref, hrNe0,
    Or.inr ⟨hrEven, hrNe0,
      by rw [hrOff]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _),
      hbp'L.symm ▸ hfit, ?_, ?_, ?_⟩, ?_⟩
  · change 1 ≤ ((bnPool'.getD (r >>> 1).toNat 0#64) >>> 1).toNat
    rw [hrOff, hhdrGet, hhdrN]; exact hnPos
  · change (r >>> 1).toNat + 1 + ((bnPool'.getD (r >>> 1).toNat 0#64) >>> 1).toNat ≤ _
    rw [hrOff, hhdrGet, hhdrN]; exact Nat.le_refl _
  · change bnPool'.getD ((r >>> 1).toNat + ((bnPool'.getD (r >>> 1).toNat 0#64) >>> 1).toNat) 0#64 ≠
        0#64
    rw [hrOff, hhdrGet, hhdrN]; exact htopNz
  · unfold coefVal
    rw [hrEven, ite_eq_right (c := (0#64 : BitVec 64) = 1#64) (by decide)]
    dsimp only
    rw [hrOff, hhdrGet, hhdrN, hlimbsEq, hhdrS, hnEq,
      limbsVal_trimLenLoop bnOut nlimbs (hboL ▸ hnl)]

/-- `crp_bn_pack` satisfies `intBnPackSpec`. -/
public theorem crp_bn_pack_wp (Γ : Env)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec) :
    ∀ xs m Q X, intBnPackSpec xs m Q X → Func.wp Γ crp_bn_pack_body xs m Q X := by
  rintro ⟨work, unit, sign, nlimbs, ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tm, tc, tmpM, tmpC, ix, ix2, bnPool, bnA, bnB, bnOut, R,
     hm, hsign, hnl, hbtop1, hbtopLe, hQ⟩
  refine intWorkMem_with_bnPack hm fun hhL hbpL hboL hu64 hu58 Rrest hsep hre => ?_
  clear hm
  have hmemOrig := hre hdr bnPool bnOut mem hhL hbpL hboL hsep
  dsimp only [Func.wp, crp_bn_pack_body, op1, op2]
  refine wp_ptr2_init (call_step_vs hTrim (intPtrBnOut work unit, nlimbs, ())
    ⟨bnOut, _, hboL ▸ hnl, Common.sep3_3 hsep, ?_⟩)
  have htnLe : trimLenLoop bnOut nlimbs.toNat ≤ nlimbs.toNat := trimLenLoop_le bnOut nlimbs.toNat
  have htnLeU : trimLenLoop bnOut nlimbs.toNat ≤ unit.toNat := Nat.le_trans htnLe hnl
  have htnNat : (BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat)).toNat =
      trimLenLoop bnOut nlimbs.toNat :=
    toNat_ofNat_lt64 (int_lt64_of_le_u hu58 htnLeU)
  have hlvEq : limbsVal (bnOut.take (trimLenLoop bnOut nlimbs.toNat)) =
      limbsVal (bnOut.take nlimbs.toNat) :=
    limbsVal_trimLenLoop bnOut nlimbs.toNat (hboL ▸ hnl)
  refine wp_jnz_eq (fun hc => ?_) fun hc => ?_
  · -- n == 0: return 1
    have htn0 : trimLenLoop bnOut nlimbs.toNat = 0 := htnNat.symm.trans (congrArg BitVec.toNat hc)
    have hlv0 : limbsVal (bnOut.take nlimbs.toNat) = 0 := by rw [← hlvEq, htn0]; rfl
    refine hQ 1#64 hdr bnPool mem hmemOrig (fun _ _ => rfl)
      ⟨Nat.le_refl _, hbtopLe, rfl⟩ fun _ => ⟨Or.inl rfl, ?_⟩
    rw [coefVal_one, hlv0]; rcases hsign with rfl | rfl <;> rfl
  · -- n != 0: join after `if (n == 1) { ... }`
    have htnPos : 1 ≤ trimLenLoop bnOut nlimbs.toNat := by
      cases htn : trimLenLoop bnOut nlimbs.toNat with
      | zero => exact absurd (BitVec.eq_of_toNat_eq (y := 0#64) (htnNat.trans htn)) hc
      | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    fjoin_tup (fun (_ : Tup Val []) mJ => mJ = mem)
    · -- Join body: allocate in `bn_pool`
      intro _ mJ hmJ; cases hmJ
      have hh7 : 7 < hdr.length := hhL ▸ by decide
      refine wp_load_imm_k 7 hh7 (Common.sep3_1 hsep) fun btop hbtopEq => ?_
      refine wp_step_mul_i64 (wp_jnz_uge (fun _ => ?_) fun _ => ?_)
      · exact hQ 0#64 hdr bnPool mem hmemOrig (fun _ _ => rfl)
          ⟨Nat.le_refl _, hbtopLe, rfl⟩ (fun h => absurd rfl h)
      · refine wp_step_sub_i64 (wp_step_sub_i64 (wp_jnz_ugt (fun _ => ?_) fun hLeRem => ?_))
        · exact hQ 0#64 hdr bnPool mem hmemOrig (fun _ _ => rfl)
            ⟨Nat.le_refl _, hbtopLe, rfl⟩ (fun h => absurd rfl h)
        · have hfit : btop.toNat + 1 + trimLenLoop bnOut nlimbs.toNat ≤ 4 * unit.toNat :=
            bn_pack_fit_bound hu64 hu58 htnLeU hLeRem
          have hb1Le4u : btop.toNat + 1 ≤ 4 * unit.toNat := Nat.le_trans (Nat.le_add_right _ _) hfit
          have hbtopLt : btop.toNat < bnPool.length := hbpL ▸ hb1Le4u
          refine wp_mul_add (wp_step_shl1_i64 (wp_step_and1_i64 (wp_step_or_i64
            (wp_store_array64 (addr_mul8_var (intPtrBnPool work unit) btop) hbtopLt
              (Common.sep3_2 hsep) fun m1 hm1 => ?_))))
          change (array64 (intPtrBnPool work unit)
            (bnPool.set btop.toNat ((BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat) <<< 1) |||
              (sign &&& 1#64))) ⋆ _) m1 at hm1
          refine wp_copy_into_bnPool (n := BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat)) hCopy
            (len_set hbpL ▸ htnNat.symm ▸ hfit) (hboL ▸ htnNat.symm ▸ htnLeU)
            (int_lt64_of_le_4u hu58 hb1Le4u) hm1 fun bnPool' m2 hbp'Eq hm2 => ?_
          refine wp_mul_add (wp_step_add_i64 (wp_step_add_i64
            (wp_store_array64 (i := 7) (addr_mul8_imm work 7) hh7
              (Common.sep3_1 hm2) fun m3 hm3 => ?_)))
          refine wp_step_shl1_i64 ?_
          have hpost := bn_pack_alloc_post
            (n := BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat))
            hbpL hboL hnl hu58 hsign htnNat (htnNat.symm ▸ htnPos)
            (hbtopEq ▸ hbtop1) (htnNat.symm ▸ hfit)
          dsimp only at hpost
          have hh'7 : ((hdr.set 7 (btop + 1#64 +
              BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat))).getD 7 0#64).toNat =
              btop.toNat + 1 + trimLenLoop bnOut nlimbs.toNat := by
            rw [bv64_getD_set_self _ _ _ hh7,
              bv64_add3_toNat btop 1#64 _ (htnNat.symm ▸ int_lt64_of_le_4u hu58 hfit),
              show (1#64 : BitVec 64).toNat = 1 from rfl, htnNat]
          rw [← hbp'Eq] at hpost
          refine hQ (btop <<< 1)
            (hdr.set 7 (btop + 1#64 + BitVec.ofNat 64 (trimLenLoop bnOut nlimbs.toNat))) bnPool' m3
            (hre _ bnPool' bnOut m3 (len_set hhL) hpost.1 hboL (Common.sep3_1_back hm3))
            (fun j hj => bv64_getD_set_ne hdr 7 j _ hj.symm)
            ⟨by rw [hh'7, ← hbtopEq]; exact Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _),
             by rw [hh'7]; exact hfit, hbtopEq ▸ hpost.2.1⟩
            fun _ => ⟨by rw [hh'7, ← htnNat]; exact hpost.2.2.2.1, hpost.2.2.2.2⟩
    · -- `if (n == 1) { ... }` body
      intro ⟨J, ⟨⟩⟩ hJ
      refine wp_jnz_eq (fun hc1 => ?_) fun _ => hJ () mem rfl
      have htn1 : trimLenLoop bnOut nlimbs.toNat = 1 :=
        htnNat.symm.trans (congrArg BitVec.toNat hc1)
      have hbo0 : 0 < bnOut.length := hboL ▸ Nat.lt_of_lt_of_le (by decide : 0 < 64) hu64
      have hlv1 : limbsVal (bnOut.take nlimbs.toNat) = (bnOut[0]'hbo0).toNat := by
        rw [← hlvEq, htn1, limbsVal_take1 bnOut hbo0]
      refine wp_mul_add (wp_load_array64 (i := 0) (addr_mul8_imm _ 0) hbo0
        (Common.sep3_3 hsep) ?_)
      fjoin_tup (fun (_ : Tup Val []) mS => mS = mem)
      · intro _ mS hmS; cases hmS; exact hJ () mem rfl
      · intro ⟨S, ⟨⟩⟩ hS
        refine wp_jnz_eq (fun hsign0 => ?_) fun hsignNe0 => ?_
        · -- sign == 0
          refine wp_jnz_ult (fun hvLt => ?_) fun _ => hS () mem rfl
          refine wp_small_tag_ret ?_
          refine hQ _ hdr bnPool mem hmemOrig (fun _ _ => rfl)
            ⟨Nat.le_refl _, hbtopLe, rfl⟩ fun _ => ?_
          have hsmall := coefVal_small_tag bnPool (hdr.getD 7 0#64).toNat
            ((bnOut[0]'hbo0).toNat : Int)
            (Int.le_trans (by decide) (Int.natCast_nonneg _)) (Int.ofNat_lt.mpr hvLt)
          rw [bv64_ofInt_eq_u64] at hsmall
          refine ⟨hsmall.1, ?_⟩
          rw [show sign = 0#64 from hsign0,
            ite_eq_right (by decide : (0#64 : BitVec 64) ≠ 1#64), hlv1]
          exact hsmall.2
        · -- sign != 0 (so sign == 1)
          have hsign1 : sign = 1#64 := by
            rcases hsign with h0 | h1; exact absurd h0 hsignNe0; exact h1
          refine wp_jnz_ule (fun hvLe => ?_) fun _ => hS () mem rfl
          refine wp_step_sub_i64 (wp_small_tag_ret ?_)
          refine hQ _ hdr bnPool mem hmemOrig (fun _ _ => rfl)
            ⟨Nat.le_refl _, hbtopLe, rfl⟩ fun _ => ?_
          have hsmall := coefVal_small_tag bnPool (hdr.getD 7 0#64).toNat
            (-((bnOut[0]'hbo0).toNat : Int))
            (Int.neg_le_neg (Int.ofNat_le.mpr hvLe))
            (Int.lt_of_le_of_lt (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)) (by decide))
          rw [bv64_ofInt_neg_eq_zero_sub] at hsmall
          refine ⟨hsmall.1, ?_⟩
          rw [hsign1, ite_eq_left rfl, hlv1]
          exact hsmall.2

/-- `crp_bn_unpack` satisfies `intBnUnpackSpec`. -/
public theorem crp_bn_unpack_wp (Γ : Env) (hCopy : Γ.Has "bn_copy" bnCopySpec) :
    ∀ xs m Q X, intBnUnpackSpec xs m Q X → Func.wp Γ crp_bn_unpack_body xs m Q X := by
  rintro ⟨bnPoolPtr, c, dst, cap, signOut, ⟨⟩⟩ mem Q X
    ⟨bnPool, dstXs, btop, sOld, R, hm, hbp59, _hdst59, hcapLe, hcv, hQ⟩
  dsimp only [Func.wp, crp_bn_unpack_body, op1, op2]
  refine wp_step_and1_i64 (wp_jnz_ne (fun hodd => ?_) fun hcEven => ?_)
  · -- Small tagged `i63`
    have hc1 := bv64_and1_eq_one_of_ne_zero c hodd
    refine wp_step_ashr1_i64 (wp_step_sext0_64
      (wp_jnz_eq (fun hsv0' => ?_) fun hsvNe0' => ?_))
    · -- sv == 0
      refine wp_store_cell64 (Common.sep3_3 hm) fun m1 hm1 => ?_
      have hsv0 : (c.sshiftRight 1).toInt = 0 := congrArg BitVec.toInt hsv0'
      refine hQ 0#64 dstXs 0#64 m1 rfl (Common.sep3_3_back hm1) fun _ =>
        ⟨Nat.zero_le _, Or.inl rfl, ?_⟩
      rw [ite_eq_right (by decide : (0#64 : BitVec 64) ≠ 1#64),
        show (0#64 : BitVec 64).toNat = 0 from rfl, limbsVal_take_zero]
      unfold coefVal; rw [ite_eq_left hc1, hsv0]; rfl
    · -- sv != 0
      refine wp_jnz_ult
        (fun _ => hQ 0xFFFFFFFFFFFFFFFF#64 dstXs sOld mem rfl hm fun h => absurd rfl h)
        fun hcap1 => ?_
      have hdst0 : 0 < dstXs.length := Nat.lt_of_lt_of_le hcap1 hcapLe
      refine wp_step_sext0_64 (wp_jnz_sgt (fun hpos => ?_) fun hle0 => ?_)
      · -- sv > 0
        refine wp_store_cell64 (Common.sep3_3 hm) fun m1 hm1 => ?_
        refine wp_mul_add (wp_store_array64 (i := 0) (addr_mul8_imm dst 0) hdst0
          (Common.sep3_2 (Common.sep3_3_back hm1)) fun m2 hm2 => ?_)
        refine hQ 1#64 _ 0#64 m2 (len_set rfl) (sep3_2_back hm2) fun _ =>
          ⟨hcap1, Or.inl rfl, ?_⟩
        rw [ite_eq_right (by decide : (0#64 : BitVec 64) ≠ 1#64),
          show (1#64 : BitVec 64).toNat = 1 from rfl, limbsVal_take1 _ (set_lt hdst0),
          List.getElem_set_self (set_lt hdst0)]
        unfold coefVal; rw [ite_eq_left hc1]
        exact bv64_toNat_eq_toInt_of_nonneg _ (Int.le_of_lt hpos)
      · -- sv < 0
        refine wp_store_cell64 (Common.sep3_3 hm) fun m1 hm1 => ?_
        refine wp_mul_add (wp_step_sub_i64 (wp_store_array64 (i := 0)
          (addr_mul8_imm dst 0) hdst0 (Common.sep3_2 (Common.sep3_3_back hm1)) fun m2 hm2 => ?_))
        have hne : (c.sshiftRight 1).toInt ≠ 0 := fun hz =>
          hsvNe0' (BitVec.eq_of_toInt_eq hz)
        have hneg : (c.sshiftRight 1).toInt < 0 :=
          (Int.le_iff_lt_or_eq.mp hle0).resolve_right hne
        refine hQ 1#64 _ 1#64 m2 (len_set rfl) (sep3_2_back hm2) fun _ =>
          ⟨hcap1, Or.inr rfl, ?_⟩
        rw [ite_eq_left rfl, show (1#64 : BitVec 64).toNat = 1 from rfl,
          limbsVal_take1 _ (set_lt hdst0), List.getElem_set_self (set_lt hdst0)]
        unfold coefVal; rw [ite_eq_left hc1]
        change -((0#64 - c.sshiftRight 1).toNat : Int) = (c.sshiftRight 1).toInt
        rw [bv64_neg_toNat_eq_of_neg _ hneg, Int.neg_neg]
  · -- BigNum handle `(c &&& 1) = 0`
    have hc0 : (c &&& 1#64) = 0#64 := hcEven
    rcases hcv with hsm | ⟨_, _, _, hbl, _, hend, _⟩
    · rw [hc0] at hsm; exact absurd hsm (by decide)
    have hendBp : (c >>> 1).toNat + 1 + ((bnPool.getD (c >>> 1).toNat 0#64) >>> 1).toNat ≤
        bnPool.length := Nat.le_trans hend hbl
    have hoffLt : (c >>> 1).toNat < bnPool.length := Nat.le_trans (Nat.le_add_right _ _) hendBp
    refine wp_step_lshr1_i64 (wp_load_mul_k hoffLt (Common.sep3_1 hm) fun hdrW hhdrEq => ?_)
    refine wp_step_lshr1_i64 (wp_jnz_ugt
      (fun _ => hQ 0xFFFFFFFFFFFFFFFF#64 dstXs sOld mem rfl hm fun h => absurd rfl h)
      fun hnLeCap => ?_)
    refine wp_step_and1_i64 (wp_store_cell64 (Common.sep3_3 hm) fun m1 hm1 => ?_)
    refine wp_copy_from_bnPool (off := c >>> 1) (n := hdrW >>> 1) hCopy
      (Nat.le_trans hnLeCap hcapLe) (hhdrEq ▸ hendBp)
      (Nat.lt_trans (Nat.lt_of_le_of_lt hoffLt hbp59) (by decide)) (sep_unp_pull hm1)
      fun dstXs' m2 hdst'L htake hm2 => ?_
    refine hQ (hdrW >>> 1) dstXs' (hdrW &&& 1#64) m2 hdst'L (sep_unp_push hm2) fun _ =>
      ⟨hnLeCap, bv64_and1_eq_zero_or_one hdrW, ?_⟩
    rw [htake, hhdrEq]; unfold coefVal
    rw [ite_eq_right (c := (c &&& 1#64) = 1#64) (by rw [hc0]; decide)]

/-! ## 5. `crp_int_neg_wp`, Shared Slow-Path Helpers, `crp_int_add_wp`, & `crp_int_mul_wp` -/

/-- `crp_int_neg` satisfies `intNegSpec`. -/
public theorem crp_int_neg_wp (Γ : Env)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hPack : Γ.Has "crp_bn_pack" intBnPackSpec) :
    ∀ xs m Q X, intNegSpec xs m Q X → Func.wp Γ crp_int_neg_body xs m Q X := by
  rintro ⟨work, unit, a, ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tm, tc, tmpM, tmpC, ix, ix2, bnPool, bnA, bnB, bnOut, R,
     hm, hbtop1, hbtopLe, hva, hQ⟩
  refine intWorkMem_with_bnPack hm fun hhL hbpL hboL hu64 hu58 Rrest hsep hre => ?_
  clear hm
  have hmemOrig := hre hdr bnPool bnOut mem hhL hbpL hboL hsep
  dsimp only [Func.wp, crp_int_neg_body, op1, op2]
  refine wp_step_and1_i64 (wp_jnz_ne (fun hodd => ?_) fun haEven => ?_)
  · -- Small tagged `i63`
    have ha1 := bv64_and1_eq_one_of_ne_zero a hodd
    have hrg := bv64_toInt_small_range a
    refine wp_step_ashr1_i64 (wp_step_neg_i64
      (wp_jnz_sgt (fun hgt => ?_) fun hle => ?_))
    · -- sa > -2^62: pure inline negation
      refine wp_step_sext0_64 (wp_step_sub_i64 (wp_small_tag_ret ?_))
      refine hQ _ hdr bnPool bnOut mem hmemOrig (fun _ _ => rfl)
        (Nat.le_refl _) hbtopLe rfl fun _ => ?_
      have hsmall := coefVal_small_tag bnPool (hdr.getD 7 0#64).toNat
        (-(a.sshiftRight 1).toInt)
        (Int.le_of_lt (Int.neg_lt_neg hrg.2)) (Int.neg_neg (2 ^ 62 : Int) ▸ Int.neg_lt_neg hgt)
      rw [bv64_neg_toInt_eq] at hsmall
      refine ⟨hsmall.1, ?_⟩
      unfold coefVal; rw [ite_eq_left ha1]; exact hsmall.2
    · -- sa == -2^62: pack `+2^62`
      have hsaEq : (a.sshiftRight 1).toInt = -(2 ^ 62 : Int) := Int.le_antisymm hle hrg.1
      have hbo0 : 0 < bnOut.length := hboL ▸ Nat.lt_of_lt_of_le (by decide : 0 < 64) hu64
      refine wp_ptr_unit_init (wp_mul_add (wp_store_array64 (i := 0)
        (addr_mul8_imm _ 0) hbo0 (Common.sep3_3 hsep) fun m1 hm1 => ?_))
      have hwm1 := hre hdr bnPool _ m1 hhL hbpL (len_set hboL) (Common.sep3_3_back hm1)
      refine call_step_ret hPack (work, unit, 0#64, 1#64, ())
        ⟨hdr, pool, tm, tc, tmpM, tmpC, ix, ix2, bnPool, bnA, bnB, _, R, hwm1, Or.inl rfl,
         Nat.le_trans (by decide : 1 ≤ 64) hu64, hbtop1, hbtopLe,
         fun r hdr' bnPool' m2 hm2 hhdrEq hbpBnd hpackP => ?_⟩
      refine hQ r hdr' bnPool' _ m2 hm2 hhdrEq hbpBnd.1 hbpBnd.2.1 hbpBnd.2.2 fun hr => ?_
      obtain ⟨hcv', hval'⟩ := hpackP hr
      refine ⟨hcv', ?_⟩
      rw [hval', ite_eq_right (by decide : (0#64 : BitVec 64) ≠ 1#64),
        show (1#64 : BitVec 64).toNat = 1 from rfl, limbsVal_take1 _ (set_lt hbo0),
        List.getElem_set_self (set_lt hbo0)]
      unfold coefVal; rw [ite_eq_left ha1, hsaEq]; decide
  · -- BigNum `(a &&& 1) = 0`
    have ha0 : (a &&& 1#64) = 0#64 := haEven
    rcases hva with hsm | ⟨_, _, _, hbl, _, hend, _⟩
    · rw [ha0] at hsm; exact absurd hsm (by decide)
    have hendBp : (a >>> 1).toNat + 1 + ((bnPool.getD (a >>> 1).toNat 0#64) >>> 1).toNat ≤
        bnPool.length := Nat.le_trans hend hbl
    have hoffLt : (a >>> 1).toNat < bnPool.length := Nat.le_trans (Nat.le_add_right _ _) hendBp
    refine wp_ptr2_init (wp_step_lshr1_i64
      (wp_load_mul_k hoffLt (Common.sep3_2 hsep) fun hdrW hhdrEq => ?_))
    refine wp_step_lshr1_i64 (wp_jnz_ugt
      (fun _ => hQ 0#64 hdr bnPool bnOut mem hmemOrig (fun _ _ => rfl)
        (Nat.le_refl _) hbtopLe rfl fun h => absurd rfl h)
      fun hnLeU => ?_)
    refine wp_step_and1_i64 (wp_step_xor1_i64 ?_)
    refine wp_copy_from_bnPool (off := a >>> 1) (n := hdrW >>> 1) hCopy
      (hboL ▸ hnLeU) (hhdrEq ▸ hendBp)
      (int_lt64_of_le_4u hu58 (hbpL ▸ hoffLt)) (sep_neg_pull hsep)
      fun bnOut1 m1 hbo1L htake hm1 => ?_
    have hwm1 := hre hdr bnPool bnOut1 m1 hhL hbpL (hbo1L.trans hboL) (sep_neg_push hm1)
    have hsignXor := int_xor01 (hdrW &&& 1#64) 1#64 (bv64_and1_eq_zero_or_one hdrW) (Or.inr rfl)
    refine call_step_ret hPack (work, unit, (hdrW &&& 1#64) ^^^ 1#64, hdrW >>> 1, ())
      ⟨hdr, pool, tm, tc, tmpM, tmpC, ix, ix2, bnPool, bnA, bnB, bnOut1, R,
       hwm1, hsignXor, hnLeU, hbtop1, hbtopLe,
       fun r hdr' bnPool' m2 hm2 hhdr'Eq hbpBnd hpackP => ?_⟩
    refine hQ r hdr' bnPool' bnOut1 m2 hm2 hhdr'Eq hbpBnd.1 hbpBnd.2.1 hbpBnd.2.2 fun hr => ?_
    obtain ⟨hcv', hval'⟩ := hpackP hr
    refine ⟨hcv', ?_⟩
    rw [hval', htake, hhdrEq]; unfold coefVal
    rw [ite_eq_right (c := (a &&& 1#64) = 1#64) (by rw [ha0]; decide)]
    exact int_signed_neg_xor _ (bv64_and1_eq_zero_or_one _) _

/-- Shared slow-path prefix unpacking `a` into `bnA`/`hdr[8]` and `b` into `bnB`/`hdr[9]`
(used by `crp_int_add_wp` and `crp_int_mul_wp`). -/
private theorem wp_slow_unpack_ab {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hUnpack : Γ.Has "crp_bn_unpack" intBnUnpackSpec)
    {work unit a b : BitVec 64}
    {hdr pool tm tc tmpM tmpC ix ix2 bnPool bnA bnB bnOut : List (BitVec 64)}
    {R : Mem 64 → Prop} {mem : Mem 64}
    {cont : Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]} {h1 h2 : InlineHint}
    (hm : (IntWorkMem work unit.toNat hdr pool tm tc tmpM tmpC ix ix2 bnPool bnA bnB bnOut ⋆ R) mem)
    (hbtopLe : (hdr.getD 7 0#64).toNat ≤ 4 * unit.toNat)
    (hva : CoefValid bnPool (hdr.getD 7 0#64).toNat a)
    (hvb : CoefValid bnPool (hdr.getD 7 0#64).toNat b)
    (hFail : ∀ hdr' bnA' bnB' m',
      (IntWorkMem work unit.toNat hdr' pool tm tc tmpM tmpC ix ix2 bnPool bnA' bnB' bnOut ⋆ R) m' →
      (∀ j, j ≠ 7 → j ≠ 8 → j ≠ 9 → j ≠ 14 → j ≠ 15 → hdr'.getD j 0#64 = hdr.getD j 0#64) →
      (hdr.getD 7 0#64).toNat ≤ (hdr'.getD 7 0#64).toNat →
      (hdr'.getD 7 0#64).toNat ≤ 4 * unit.toNat →
      Q (0#64, ()) m')
    (hk : ∀ (na nb sa sb : BitVec 64) (bnA1 bnB1 : List (BitVec 64)) (m2 : Mem 64)
        (Rrest : Mem 64 → Prop),
      hdr.length = 2048 → bnPool.length = 4 * unit.toNat →
      bnA1.length = unit.toNat → bnB1.length = unit.toNat → bnOut.length = unit.toNat →
      64 ≤ unit.toNat → 2048 + 16 * unit.toNat < 2 ^ 58 →
      na.toNat ≤ unit.toNat → nb.toNat ≤ unit.toNat →
      (sa = 0#64 ∨ sa = 1#64) → (sb = 0#64 ∨ sb = 1#64) →
      (if sa = 1#64 then -(limbsVal (bnA1.take na.toNat) : Int)
       else (limbsVal (bnA1.take na.toNat) : Int)) = coefVal bnPool a →
      (if sb = 1#64 then -(limbsVal (bnB1.take nb.toNat) : Int)
       else (limbsVal (bnB1.take nb.toNat) : Int)) = coefVal bnPool b →
      ((cell64 (work + 64#64) sa ⋆ cell64 (work + 72#64) sb ⋆
          (array64 work (hdr.take 8) ⋆ array64 (work + 80#64) (hdr.drop 10))) ⋆
        array64 (intPtrBnPool work unit) bnPool ⋆
        array64 (intPtrBnA work unit) bnA1 ⋆ array64 (intPtrBnB work unit) bnB1 ⋆
        array64 (intPtrBnOut work unit) bnOut ⋆ Rrest) m2 →
      (∀ bnOut' m', bnOut'.length = unit.toNat →
        (array64 work ((hdr.set 8 sa).set 9 sb) ⋆
          array64 (intPtrBnPool work unit) bnPool ⋆
          array64 (intPtrBnA work unit) bnA1 ⋆ array64 (intPtrBnB work unit) bnB1 ⋆
          array64 (intPtrBnOut work unit) bnOut' ⋆ Rrest) m' →
        (IntWorkMem work unit.toNat ((hdr.set 8 sa).set 9 sb) pool tm tc tmpM tmpC ix ix2
          bnPool bnA1 bnB1 bnOut' ⋆ R) m') →
      Q (0#64, ()) m2 →
      wp Γ Q X (cont (na, ()) (nb, ())) m2) :
    wp Γ Q X
      (.let_ (Op.mk (.mul i64) (.imm 8#64, .imm 8#64, ())) fun p1 =>
       .let_ (Op.mk (.add i64) (.var work, .var p1.1, ())) fun p2 =>
       .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "crp_bn_unpack"
         (.var (intPtrBnPool work unit), .var a, .var (intPtrBnA work unit), .var unit,
          .var p2.1, ()) (fun (na : Tup Val [i64]) =>
         .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var na.1, .imm 0xFFFFFFFFFFFFFFFF#64, ()))
           fun c1 =>
         .jnz (.var c1.1) (.ret (.imm 0#64, ()))
           (.let_ (Op.mk (.mul i64) (.imm 9#64, .imm 8#64, ())) fun q1 =>
            .let_ (Op.mk (.add i64) (.var work, .var q1.1, ())) fun q2 =>
            .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "crp_bn_unpack"
              (.var (intPtrBnPool work unit), .var b, .var (intPtrBnB work unit), .var unit,
               .var q2.1, ()) (fun (nb : Tup Val [i64]) =>
              .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var nb.1, .imm 0xFFFFFFFFFFFFFFFF#64, ()))
                fun c2 =>
              .jnz (.var c2.1) (.ret (.imm 0#64, ())) (cont na nb)) h2)) h1) mem := by
  refine intWorkMem_with_bnOps hm fun hhL hbpL hbaL hbbL hboL hu64 hu58 Rrest hsep hre => ?_
  have hsep0 := sep_unpA_out (array64_hdr89_eq work hdr hhL ▸ hsep)
  refine wp_mul_add (call_step_vs hUnpack
    (intPtrBnPool work unit, a, intPtrBnA work unit, unit, work + 64#64, ())
    ⟨bnPool, bnA, (hdr.getD 7 0#64).toNat, hdr.getD 8 0#64, _, hsep0,
     int_4u_lt59 hu58 hbpL, int_u_lt59 hu58 hbaL, hbaL ▸ Nat.le_refl _, hva,
     fun na bnA1 sa m1 hbnA1L hm1 hunpA => ?_⟩)
  have hba1L : bnA1.length = unit.toNat := hbnA1L.trans hbaL
  refine wp_jnz_eq (fun _ => ?_) fun hnaNe => ?_
  · obtain ⟨hh1L, hh17, hh1Oth, _, _⟩ := int_hdr89_slots hdr sa (hdr.getD 9 0#64) hhL
    exact hFail _ bnA1 bnB m1
      (hre _ bnPool bnA1 bnB bnOut m1 hh1L hbpL hba1L hbbL hboL
        (array64_hdr89_re work hdr sa _ hhL ▸ sep_unpA_in hm1))
      (fun j _ h8 h9 _ _ => hh1Oth j h8 h9)
      (hh17 ▸ Nat.le_refl _) (hh17 ▸ hbtopLe)
  · obtain ⟨hnaLe, hsa01, hvalA⟩ := hunpA hnaNe
    refine wp_mul_add (call_step_vs hUnpack
      (intPtrBnPool work unit, b, intPtrBnB work unit, unit, work + 72#64, ())
      ⟨bnPool, bnB, (hdr.getD 7 0#64).toNat, hdr.getD 9 0#64, _, sep_unpB_out hm1,
       int_4u_lt59 hu58 hbpL, int_u_lt59 hu58 hbbL, hbbL ▸ Nat.le_refl _, hvb,
       fun nb bnB1 sb m2 hbnB1L hm2 hunpB => ?_⟩)
    have hbb1L : bnB1.length = unit.toNat := hbnB1L.trans hbbL
    obtain ⟨hh1L, hh17, hh1Oth, _, _⟩ := int_hdr89_slots hdr sa sb hhL
    have hm2Split := sep_unpB_in hm2
    have hre2 : ∀ bnOut' m', bnOut'.length = unit.toNat →
        (array64 work ((hdr.set 8 sa).set 9 sb) ⋆
          array64 (intPtrBnPool work unit) bnPool ⋆
          array64 (intPtrBnA work unit) bnA1 ⋆ array64 (intPtrBnB work unit) bnB1 ⋆
          array64 (intPtrBnOut work unit) bnOut' ⋆ Rrest) m' →
        (IntWorkMem work unit.toNat ((hdr.set 8 sa).set 9 sb) pool tm tc tmpM tmpC ix ix2
          bnPool bnA1 bnB1 bnOut' ⋆ R) m' :=
      fun bnOut' m' hbo'L hm' => hre _ bnPool bnA1 bnB1 bnOut' m' hh1L hbpL hba1L hbb1L hbo'L hm'
    have hfail2 : Q (0#64, ()) m2 :=
      hFail _ bnA1 bnB1 m2
        (hre2 bnOut m2 hboL (array64_hdr89_re work hdr sa sb hhL ▸ hm2Split))
        (fun j _ h8 h9 _ _ => hh1Oth j h8 h9)
        (hh17 ▸ Nat.le_refl _) (hh17 ▸ hbtopLe)
    refine wp_jnz_eq (fun _ => hfail2) fun hnbNe => ?_
    obtain ⟨hnbLe, hsb01, hvalB⟩ := hunpB hnbNe
    exact hk na nb sa sb bnA1 bnB1 m2 Rrest hhL hbpL hba1L hbb1L hboL hu64 hu58
      hnaLe hnbLe hsa01 hsb01 hvalA hvalB hm2Split hre2 hfail2

/-- Shared `crp_bn_pack` tail epilogue for `bn_add`, `bn_sub`, and `bn_mul`. -/
private theorem wp_pack_binop_ret {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hPack : Γ.Has "crp_bn_pack" intBnPackSpec)
    {work unit sa sb sRes : BitVec 64} {nlimbs val : Nat} {targetVal : Int}
    {hdr pool tm tc tmpM tmpC ix ix2 bnPool bnA1 bnB1 bnOut1 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m3 : Mem 64} {hint : InlineHint}
    (hhL : hdr.length = 2048) (hu58 : 2048 + 16 * unit.toNat < 2 ^ 58)
    (hbtop1 : 1 ≤ (hdr.getD 7 0#64).toNat) (hbtopLe : (hdr.getD 7 0#64).toNat ≤ 4 * unit.toNat)
    (hsRes : sRes = 0#64 ∨ sRes = 1#64) (hnlLe : nlimbs ≤ unit.toNat)
    (hlv : limbsVal (bnOut1.take nlimbs) = val)
    (hvalEq : (if sRes = 1#64 then -(val : Int) else (val : Int)) = targetVal)
    (hwm3 : (IntWorkMem work unit.toNat ((hdr.set 8 sa).set 9 sb) pool tm tc tmpM tmpC ix ix2
      bnPool bnA1 bnB1 bnOut1 ⋆ R) m3)
    (hQ : ∀ (r : BitVec 64) (hdr' bnPool' bnA' bnB' bnOut' : List (BitVec 64)) (mem' : Mem 64),
      (IntWorkMem work unit.toNat hdr' pool tm tc tmpM tmpC ix ix2 bnPool' bnA' bnB' bnOut' ⋆ R)
        mem' →
      (∀ j, j ≠ 7 → j ≠ 8 → j ≠ 9 → j ≠ 14 → j ≠ 15 → hdr'.getD j 0#64 = hdr.getD j 0#64) →
      (hdr.getD 7 0#64).toNat ≤ (hdr'.getD 7 0#64).toNat →
      (hdr'.getD 7 0#64).toNat ≤ 4 * unit.toNat →
      bnPool'.take (hdr.getD 7 0#64).toNat = bnPool.take (hdr.getD 7 0#64).toNat →
      (r ≠ 0#64 → CoefValid bnPool' (hdr'.getD 7 0#64).toNat r ∧ coefVal bnPool' r = targetVal) →
      Q (r, ()) mem') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) "crp_bn_pack"
      (.var work, .var unit, .var sRes, .var (BitVec.ofNat 64 nlimbs), ())
      (fun (r : Tup Val [i64]) => .ret (.var r.1, ())) hint) m3 := by
  obtain ⟨_, hh17, hh1Oth, _, _⟩ := int_hdr89_slots hdr sa sb hhL
  have hnlNat : (BitVec.ofNat 64 nlimbs).toNat = nlimbs :=
    toNat_ofNat_lt64 (int_lt64_of_le_u hu58 hnlLe)
  refine call_step_ret hPack (work, unit, sRes, BitVec.ofNat 64 nlimbs, ())
    ⟨_, pool, tm, tc, tmpM, tmpC, ix, ix2, bnPool, bnA1, bnB1, bnOut1, R,
     hwm3, hsRes, hnlNat.symm ▸ hnlLe, hh17 ▸ hbtop1, hh17 ▸ hbtopLe,
     fun r hdr' bnPool' m4 hm4 hhdr'Eq hbpBnd hpackP => ?_⟩
  refine hQ r hdr' bnPool' bnA1 bnB1 bnOut1 m4 hm4
    (fun j h7 h8 h9 _ _ => (hhdr'Eq j h7).trans (hh1Oth j h8 h9))
    (hh17 ▸ hbpBnd.1) hbpBnd.2.1 (hh17 ▸ hbpBnd.2.2) fun hr => ?_
  obtain ⟨hcv', hval'⟩ := hpackP hr
  refine ⟨hcv', ?_⟩
  rw [hval', hnlNat, hlv]; exact hvalEq

/-- `crp_int_add` satisfies `intAddSpec`. -/
public theorem crp_int_add_wp (Γ : Env)
    (hUnpack : Γ.Has "crp_bn_unpack" intBnUnpackSpec)
    (hAdd : Γ.Has "bn_add" bnAddSpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hPack : Γ.Has "crp_bn_pack" intBnPackSpec) :
    ∀ xs m Q X, intAddSpec xs m Q X → Func.wp Γ crp_int_add_body xs m Q X := by
  rintro ⟨work, unit, a, b, ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tm, tc, tmpM, tmpC, ix, ix2, bnPool, bnA, bnB, bnOut, R,
     hm, hbtop1, hbtopLe, hva, hvb, hQ⟩
  dsimp only [Func.wp, crp_int_add_body, op1, op2]
  fjoin_tup (fun (_ : Tup Val []) mJ => mJ = mem)
  · -- Slow BigNum path (after fast-path `if`)
    intro _ mJ hmJ; cases hmJ
    refine wp_ptr2_init (wp_ptr2_init ?_)
    refine wp_slow_unpack_ab hUnpack hm hbtopLe hva hvb
      (fun hdr' bnA' bnB' m' hm' hoth hle1 hle2 =>
        hQ 0#64 hdr' bnPool bnA' bnB' bnOut m' hm' hoth hle1 hle2 rfl fun h => absurd rfl h)
      fun na nb sa sb bnA1 bnB1 m2 Rrest hhL hbpL hba1L hbb1L hboL hu64 hu58
        hnaLe hnbLe hsa01 hsb01 hvalA hvalB hm2Split hre2 hfail2 => ?_
    refine wp_load_c8_c9 hm2Split ?_
    have hm2Full := array64_hdr89_re work hdr sa sb hhL ▸ hm2Split
    clear hm2Split
    refine wp_jnz_eq (fun hsame => ?_) fun hdiff => ?_
    · -- Same sign: `sa == sb`
      have hsame' : sa = sb := hsame
      fjoin_tup (fun (p : Tup Val [i64]) mM => mM = m2 ∧ p.1.toNat = max na.toNat nb.toNat)
      · intro ⟨mx, ⟨⟩⟩ mM ⟨hmM, hmxEq⟩; cases hmM
        refine wp_step_add_i64 (wp_jnz_ugt (fun _ => hfail2) fun hle => ?_)
        have hmxLeU : mx.toNat ≤ unit.toNat := hmxEq.symm ▸ Nat.max_le.mpr ⟨hnaLe, hnbLe⟩
        have hmx1 : (mx + 1#64).toNat = max na.toNat nb.toNat + 1 :=
          hmxEq ▸ bv64_add1_toNat mx
            (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_le_of_lt hmxLeU (int_u_lt58 hu58)))
              (by decide))
        have hmxFit : max na.toNat nb.toNat + 1 ≤ unit.toNat := hmx1 ▸ hle
        refine call_step_vs hAdd
          (intPtrBnA work unit, na, intPtrBnB work unit, nb, intPtrBnOut work unit, ())
          ⟨bnA1, bnB1, bnOut, _, hba1L ▸ hnaLe, hbb1L ▸ hnbLe, hboL ▸ hmxFit,
           int_lt64_of_le_u hu58 hmxFit, sep5_bn_ab_out hm2Full,
           fun bnOut1 m3 hbo1L htnLe hlvAdd hm3 => ?_⟩
        refine wp_pack_binop_ret hPack hhL hu58 hbtop1 hbtopLe hsa01 (hboL ▸ htnLe) hlvAdd
          (by rw [← hvalA, ← hvalB, ← hsame']; exact int_signed_add_same sa hsa01 _ _)
          (hre2 bnOut1 m3 (hbo1L.trans hboL) (sep5_bn_ab_in hm3)) hQ
      · intro ⟨M, ⟨⟩⟩ hM
        refine wp_jnz_ugt
          (fun h => hM _ m2 ⟨rfl, (Nat.max_eq_left (Nat.le_of_lt h)).symm⟩)
          (fun h => hM _ m2 ⟨rfl, (Nat.max_eq_right h).symm⟩)
    · -- Opposite signs: `sa ≠ sb`
      have hdiff' : sa ≠ sb := hdiff
      refine call_step_vs hCmp (intPtrBnA work unit, na, intPtrBnB work unit, nb, ())
        ⟨bnA1, bnB1, _, hba1L ▸ hnaLe, hbb1L ▸ hnbLe, sep5_bn_cmp_out hm2Full, ?_⟩
      refine wp_step_sext0_64 (wp_jnz_eq (fun hcEq => ?_) fun hcNe => ?_)
      · -- cmp == 0
        have heqMag := (cmpResult64_spec (limbsVal (bnA1.take na.toNat))
          (limbsVal (bnB1.take nb.toNat))).1 hcEq
        obtain ⟨_, hh17, hh1Oth, _, _⟩ := int_hdr89_slots hdr sa sb hhL
        refine hQ 1#64 _ bnPool bnA1 bnB1 bnOut m2 (hre2 bnOut m2 hboL hm2Full)
          (fun j _ h8 h9 _ _ => hh1Oth j h8 h9)
          (hh17 ▸ Nat.le_refl _) (hh17 ▸ hbtopLe) rfl fun _ => ⟨Or.inl rfl, ?_⟩
        rw [coefVal_one, ← hvalA, ← hvalB, heqMag]
        exact int_signed_add_diff_eq sa sb hsa01 hsb01 hdiff' _
      · refine wp_step_sext0_64 (wp_jnz_sgt (fun hcGt => ?_) fun hcLe => ?_)
        · -- cmp > 0: `magB < magA` -> `bn_sub(a, b)` with sign `sa`
          have hgtMag := (cmpResult64_spec (limbsVal (bnA1.take na.toNat))
            (limbsVal (bnB1.take nb.toNat))).2.1 hcGt
          refine call_step_vs hSub
            (intPtrBnA work unit, na, intPtrBnB work unit, nb, intPtrBnOut work unit, ())
            ⟨bnA1, bnB1, bnOut, _, hba1L ▸ hnaLe, hbb1L ▸ hnbLe, hboL ▸ hnaLe,
             Nat.le_of_lt hgtMag, sep5_bn_ab_out hm2Full,
             fun bnOut1 m3 hbo1L htnLe hlvSub hm3 => ?_⟩
          refine wp_pack_binop_ret hPack hhL hu58 hbtop1 hbtopLe hsa01 (hboL ▸ htnLe) hlvSub
            (by rw [← hvalA, ← hvalB]
                exact int_signed_add_diff_gt sa sb hsa01 hsb01 hdiff' (Nat.le_of_lt hgtMag))
            (hre2 bnOut1 m3 (hbo1L.trans hboL) (sep5_bn_ab_in hm3)) hQ
        · -- cmp < 0: `magA < magB` -> `bn_sub(b, a)` with sign `sb`
          have hltMag := (cmpResult64_spec (limbsVal (bnA1.take na.toNat))
            (limbsVal (bnB1.take nb.toNat))).2.2 hcNe (Int.not_lt.mpr hcLe)
          refine call_step_vs hSub
            (intPtrBnB work unit, nb, intPtrBnA work unit, na, intPtrBnOut work unit, ())
            ⟨bnB1, bnA1, bnOut, _, hbb1L ▸ hnbLe, hba1L ▸ hnaLe, hboL ▸ hnbLe,
             Nat.le_of_lt hltMag, sep5_bn_ba_out hm2Full,
             fun bnOut1 m3 hbo1L htnLe hlvSub hm3 => ?_⟩
          refine wp_pack_binop_ret hPack hhL hu58 hbtop1 hbtopLe hsb01 (hboL ▸ htnLe) hlvSub
            (by rw [← hvalA, ← hvalB, Int.add_comm]
                exact int_signed_add_diff_gt sb sa hsb01 hsa01 hdiff'.symm (Nat.le_of_lt hltMag))
            (hre2 bnOut1 m3 (hbo1L.trans hboL) (sep5_bn_ba_in hm3)) hQ
  · -- Fast path `if ((a & 1) != 0 && (b & 1) != 0) { ... }`
    intro ⟨J, ⟨⟩⟩ hJ
    have hjmp : wp Γ Q X (.jump J ()) mem := hJ () mem rfl
    refine wp_fast_check_both_small hjmp fun ha1 hb1 => ?_
    refine wp_step_add_i64 (wp_step_neg_i64 (wp_jnz_sge (fun hgeLo => ?_) fun _ => hjmp))
    refine wp_jnz_slt (fun hltHi => wp_small_tag_ret ?_) fun _ => hjmp
    have hrga := bv64_toInt_small_range a
    have hrgb := bv64_toInt_small_range b
    have hsum := bv64_add_toInt_eq (a.sshiftRight 1) (b.sshiftRight 1)
      hrga.1 hrga.2 hrgb.1 hrgb.2
    refine hQ _ hdr bnPool bnA bnB bnOut mem hm (fun _ _ _ _ _ _ => rfl)
      (Nat.le_refl _) hbtopLe rfl fun _ => ?_
    have hsmall := coefVal_small_tag bnPool (hdr.getD 7 0#64).toNat
      (a.sshiftRight 1 + b.sshiftRight 1).toInt hgeLo hltHi
    rw [BitVec.ofInt_toInt] at hsmall
    refine ⟨hsmall.1, ?_⟩
    unfold coefVal; rw [ite_eq_left ha1, ite_eq_left hb1, ← hsum]; exact hsmall.2

/-- `crp_int_mul` satisfies `intMulSpec`. -/
public theorem crp_int_mul_wp (Γ : Env)
    (hUnpack : Γ.Has "crp_bn_unpack" intBnUnpackSpec)
    (hMul : Γ.Has "bn_mul" bnMulSpec)
    (hPack : Γ.Has "crp_bn_pack" intBnPackSpec) :
    ∀ xs m Q X, intMulSpec xs m Q X → Func.wp Γ crp_int_mul_body xs m Q X := by
  rintro ⟨work, unit, a, b, ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tm, tc, tmpM, tmpC, ix, ix2, bnPool, bnA, bnB, bnOut, R,
     hm, hbtop1, hbtopLe, hva, hvb, hQ⟩
  dsimp only [Func.wp, crp_int_mul_body, op1, op2]
  refine wp_jnz_eq (fun ha1 => ?_) (fun _ => wp_jnz_eq (fun hb1 => ?_) fun _ => ?_)
  · -- `a == 1`: return 1
    refine hQ 1#64 hdr bnPool bnA bnB bnOut mem hm (fun _ _ _ _ _ _ => rfl)
      (Nat.le_refl _) hbtopLe rfl fun _ => ⟨Or.inl rfl, ?_⟩
    rw [show a = 1#64 from ha1, coefVal_one, Int.zero_mul]
  · -- `b == 1`: return 1
    refine hQ 1#64 hdr bnPool bnA bnB bnOut mem hm (fun _ _ _ _ _ _ => rfl)
      (Nat.le_refl _) hbtopLe rfl fun _ => ⟨Or.inl rfl, ?_⟩
    rw [show b = 1#64 from hb1, coefVal_one, Int.mul_zero]
  · -- After `if (a == 1 || b == 1)`: join for small `i32` fast path
    fjoin_tup (fun (_ : Tup Val []) mJ => mJ = mem)
    · -- Slow BigNum path
      intro _ mJ hmJ; cases hmJ
      refine wp_ptr2_init (wp_ptr2_init ?_)
      refine wp_slow_unpack_ab hUnpack hm hbtopLe hva hvb
        (fun hdr' bnA' bnB' m' hm' hoth hle1 hle2 =>
          hQ 0#64 hdr' bnPool bnA' bnB' bnOut m' hm' hoth hle1 hle2 rfl fun h => absurd rfl h)
        fun na nb sa sb bnA1 bnB1 m2 Rrest hhL hbpL hba1L hbb1L hboL hu64 hu58
          hnaLe hnbLe hsa01 hsb01 hvalA hvalB hm2Split hre2 hfail2 => ?_
      refine wp_jnz_ugt (fun _ => hfail2) fun _ => ?_
      refine wp_step_sub_i64 (wp_jnz_ugt (fun _ => hfail2) fun hleSub => ?_)
      have hnabLe : na.toNat + nb.toNat ≤ unit.toNat :=
        int_add_le_of_le_sub hnaLe
          (BitVec.toNat_sub_of_le (BitVec.le_def.mpr hnaLe) ▸ hleSub)
      refine call_step_vs hMul
        (intPtrBnA work unit, na, intPtrBnB work unit, nb, intPtrBnOut work unit, ())
        ⟨bnA1, bnB1, bnOut, _, hba1L ▸ hnaLe, hbb1L ▸ hnbLe, hboL ▸ hnabLe,
         int_lt64_of_le_u hu58 hnabLe, sep5_bn_ab_out hm2Split,
         fun bnOut1 m3 hbo1L htnLe hlvMul hm3 => ?_⟩
      have hm3Split := sep5_bn_ab_in hm3
      refine wp_load_c8_c9 hm3Split (wp_step_xor_i64 ?_)
      refine wp_pack_binop_ret hPack hhL hu58 hbtop1 hbtopLe (int_xor01 sa sb hsa01 hsb01)
        (hboL ▸ htnLe) hlvMul
        (by rw [← hvalA, ← hvalB]; exact int_signed_mul sa sb hsa01 hsb01 _ _)
        (hre2 bnOut1 m3 (hbo1L.trans hboL) (array64_hdr89_re work hdr sa sb hhL ▸ hm3Split)) hQ
    · -- Fast `i32 × i32` path
      intro ⟨J, ⟨⟩⟩ hJ
      have hjmp : wp Γ Q X (.jump J ()) mem := hJ () mem rfl
      refine wp_fast_check_both_small hjmp fun ha1 hb1 => ?_
      refine wp_step_neg_i64 (wp_jnz_sgt (fun haLo => ?_) fun _ => hjmp)
      refine wp_jnz_slt (fun haHi => ?_) fun _ => hjmp
      refine wp_step_neg_i64 (wp_jnz_sgt (fun hbLo => ?_) fun _ => hjmp)
      refine wp_jnz_slt (fun hbHi => wp_step_mul_i64 (wp_small_tag_ret ?_)) fun _ => hjmp
      obtain ⟨hmulEq, hlo, hhi⟩ := bv64_mul_toInt_eq (a.sshiftRight 1) (b.sshiftRight 1)
        haLo haHi hbLo hbHi
      refine hQ _ hdr bnPool bnA bnB bnOut mem hm (fun _ _ _ _ _ _ => rfl)
        (Nat.le_refl _) hbtopLe rfl fun _ => ?_
      have hsmall := coefVal_small_tag bnPool (hdr.getD 7 0#64).toNat
        ((a.sshiftRight 1 * b.sshiftRight 1).toInt) (hmulEq.symm ▸ hlo) (hmulEq.symm ▸ hhi)
      rw [BitVec.ofInt_toInt] at hsmall
      refine ⟨hsmall.1, ?_⟩
      unfold coefVal; rw [ite_eq_left ha1, ite_eq_left hb1, ← hmulEq]; exact hsmall.2

end LeanQbe.T.Examples.GrindCheckers.CommRing
