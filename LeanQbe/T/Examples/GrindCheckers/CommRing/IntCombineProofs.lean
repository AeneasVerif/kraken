/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntArithProofs
public import LeanQbe.T.Examples.GrindCheckers.CommRing.RpnEvalStepKit
public import LeanQbe.T.Examples.GrindCheckers.CommRing.MonProofs
public import LeanQbe.T.Examples.GrindCheckers.CommRing.PolyLemmas
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# `GrindCheckers.CommRing.IntCombineProofs`: Profile B Copy / Scan / Combine WP Proofs

Proves (`<= std3`, complete):
* Targeted workspace splitters for Profile B polynomial operations.
* `crp_int_copy_terms_wp`, `crp_int_scan_group_wp`, `crp_int_combine_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC.Ext

open LeanQbe.T.Examples.GrindCheckers.Common
/-! ## 1. Bounds, Combinators, Abstract Sep Shufflers, & Workspace Splitters -/

private theorem zsmul_add_distrib {α : Type} [CommRing α] (a b : Int) (x : α) :
    (a + b) • x = a • x + b • x := by
  rw [Ring.zsmul_eq_intCast_mul, Ring.zsmul_eq_intCast_mul, Ring.zsmul_eq_intCast_mul,
    Ring.intCast_add, Semiring.right_distrib]

public theorem zsmul_neg_eq {α : Type} [CommRing α] (a : Int) (x : α) :
    (-a) • x = -(a • x) := by
  rw [Ring.zsmul_eq_intCast_mul, Ring.zsmul_eq_intCast_mul, Ring.intCast_neg, Ring.neg_mul]

public theorem zsmul_zero_eq {α : Type} [CommRing α] (x : α) : (0 : Int) • x = 0 := by
  rw [Ring.zsmul_eq_intCast_mul, Ring.intCast_zero, Semiring.zero_mul]

private theorem int_unit_lt_pow58 {u : Nat} (h : 2048 + 16 * u < 2 ^ 58) : u < 2 ^ 58 :=
  Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_mul_of_pos_left u (by decide : 0 < 16)) (Nat.le_add_left _ 2048)) h
private theorem int_unit_lt_pow59 {u : Nat} (h : 2048 + 16 * u < 2 ^ 58) : u < 2 ^ 59 :=
  Nat.lt_trans (int_unit_lt_pow58 h) (by decide)
private theorem int_unit_lt_pow64 {u : Nat} (h : 2048 + 16 * u < 2 ^ 58) : u < 2 ^ 64 :=
  Nat.lt_trans (int_unit_lt_pow58 h) (by decide)
private theorem int_unit_succ_lt_pow64 {u : Nat} (h : 2048 + 16 * u < 2 ^ 58) : u + 1 < 2 ^ 64 :=
  Nat.lt_trans (Nat.add_lt_add_right (int_unit_lt_pow58 h) 1) (by decide)
private theorem int_3unit_lt_pow59 {u : Nat} (h : 2048 + 16 * u < 2 ^ 58) : 3 * u < 2 ^ 59 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.mul_le_mul_right u (by decide : 3 ≤ 16)) (Nat.le_add_left _ 2048)) h)
    (by decide)
private theorem int_8unit_le_pow64 {u : Nat} (h : 2048 + 16 * u < 2 ^ 58) : 8 * u ≤ 2 ^ 64 :=
  Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.le_of_lt (int_unit_lt_pow58 h))) (by decide)
private theorem int_sub_lt_pow59 {u b : Nat} (h : 2048 + 16 * u < 2 ^ 58) : u - b < 2 ^ 59 :=
  Nat.lt_of_le_of_lt (Nat.sub_le u b) (int_unit_lt_pow59 h)

private theorem hdrOth_trans {h0 h1 h2 : List (BitVec 64)}
    (h01 : ∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 → u ≠ 15 → h1.getD u 0#64 = h0.getD u 0#64)
    (h12 : ∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 → u ≠ 15 → h2.getD u 0#64 = h1.getD u 0#64) :
    ∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 → u ≠ 15 → h2.getD u 0#64 = h0.getD u 0#64 :=
  fun u a b c d e => (h12 u a b c d e).trans (h01 u a b c d e)

private theorem exists3_elim {α1 α2 α3 : Sort _} {P : α1 → α2 → α3 → Prop} {G : Prop}
    (h : ∃ a1 a2 a3, P a1 a2 a3) (k : ∀ a1 a2 a3, P a1 a2 a3 → G) : G := by
  rcases h with ⟨a1, a2, a3, hp⟩; exact k a1 a2 a3 hp
private theorem exists4_elim {α1 α2 α3 α4 : Sort _} {P : α1 → α2 → α3 → α4 → Prop} {G : Prop}
    (h : ∃ a1 a2 a3 a4, P a1 a2 a3 a4) (k : ∀ a1 a2 a3 a4, P a1 a2 a3 a4 → G) : G := by
  rcases h with ⟨a1, a2, a3, a4, hp⟩; exact k a1 a2 a3 a4 hp
private theorem exists5_mk {α1 α2 α3 α4 α5 : Sort _} {P : α1 → α2 → α3 → α4 → α5 → Prop}
    (x1 : α1) (x2 : α2) (x3 : α3) (x4 : α4) (x5 : α5) (h : P x1 x2 x3 x4 x5) :
    ∃ a1 a2 a3 a4 a5, P a1 a2 a3 a4 a5 := ⟨x1, x2, x3, x4, x5, h⟩
private theorem exists5_elim {α1 α2 α3 α4 α5 : Sort _}
    {P : α1 → α2 → α3 → α4 → α5 → Prop} {G : Prop}
    (h : ∃ a1 a2 a3 a4 a5, P a1 a2 a3 a4 a5) (k : ∀ a1 a2 a3 a4 a5, P a1 a2 a3 a4 a5 → G) : G := by
  rcases h with ⟨a1, a2, a3, a4, a5, hp⟩; exact k a1 a2 a3 a4 a5 hp
private theorem exists6_mk {α1 α2 α3 α4 α5 α6 : Sort _}
    {P : α1 → α2 → α3 → α4 → α5 → α6 → Prop}
    (x1 : α1) (x2 : α2) (x3 : α3) (x4 : α4) (x5 : α5) (x6 : α6) (h : P x1 x2 x3 x4 x5 x6) :
    ∃ a1 a2 a3 a4 a5 a6, P a1 a2 a3 a4 a5 a6 := ⟨x1, x2, x3, x4, x5, x6, h⟩
private theorem exists7_mk {α1 α2 α3 α4 α5 α6 α7 : Sort _}
    {P : α1 → α2 → α3 → α4 → α5 → α6 → α7 → Prop}
    (x1 : α1) (x2 : α2) (x3 : α3) (x4 : α4) (x5 : α5) (x6 : α6) (x7 : α7)
    (h : P x1 x2 x3 x4 x5 x6 x7) :
    ∃ a1 a2 a3 a4 a5 a6 a7, P a1 a2 a3 a4 a5 a6 a7 := ⟨x1, x2, x3, x4, x5, x6, x7, h⟩
private theorem exists7_elim {α1 α2 α3 α4 α5 α6 α7 : Sort _}
    {P : α1 → α2 → α3 → α4 → α5 → α6 → α7 → Prop} {G : Prop}
    (h : ∃ a1 a2 a3 a4 a5 a6 a7, P a1 a2 a3 a4 a5 a6 a7)
    (k : ∀ a1 a2 a3 a4 a5 a6 a7, P a1 a2 a3 a4 a5 a6 a7 → G) : G := by
  rcases h with ⟨a1, a2, a3, a4, a5, a6, a7, hp⟩; exact k a1 a2 a3 a4 a5 a6 a7 hp
private theorem exists13_mk {α1 α2 α3 α4 α5 α6 α7 α8 α9 α10 α11 α12 α13 : Sort _}
    {P : α1 → α2 → α3 → α4 → α5 → α6 → α7 → α8 → α9 → α10 → α11 → α12 → α13 → Prop}
    (x1 : α1) (x2 : α2) (x3 : α3) (x4 : α4) (x5 : α5) (x6 : α6) (x7 : α7) (x8 : α8) (x9 : α9)
    (x10 : α10) (x11 : α11) (x12 : α12) (x13 : α13)
    (h : P x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13) :
    ∃ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13, P a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 :=
  ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, h⟩
private theorem exists14_mk {α1 α2 α3 α4 α5 α6 α7 α8 α9 α10 α11 α12 α13 α14 : Sort _}
    {P : α1 → α2 → α3 → α4 → α5 → α6 → α7 → α8 → α9 → α10 → α11 → α12 → α13 → α14 → Prop}
    (x1 : α1) (x2 : α2) (x3 : α3) (x4 : α4) (x5 : α5) (x6 : α6) (x7 : α7) (x8 : α8) (x9 : α9)
    (x10 : α10) (x11 : α11) (x12 : α12) (x13 : α13) (x14 : α14)
    (h : P x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) :
    ∃ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14,
      P a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 :=
  ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, h⟩
private theorem exists14_elim {α1 α2 α3 α4 α5 α6 α7 α8 α9 α10 α11 α12 α13 α14 : Sort _}
    {P : α1 → α2 → α3 → α4 → α5 → α6 → α7 → α8 → α9 → α10 → α11 → α12 → α13 → α14 → Prop}
    {G : Prop} (h : ∃ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14,
      P a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)
    (k : ∀ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14,
      P a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 → G) : G := by
  rcases h with ⟨a, b, c, d, e, f, g, i, j, l, m, n, o, p, q⟩
  exact k a b c d e f g i j l m n o p q

private theorem and4_elim {A B C D G : Prop} (h : A ∧ B ∧ C ∧ D) (k : A → B → C → D → G) : G := by
  rcases h with ⟨a, b, c, d⟩; exact k a b c d
private theorem and6_elim {A B C D E F G : Prop} (h : A ∧ B ∧ C ∧ D ∧ E ∧ F)
    (k : A → B → C → D → E → F → G) : G := by
  rcases h with ⟨a, b, c, d, e, f⟩; exact k a b c d e f
private theorem and7_elim {A B C D E F H G : Prop} (h : A ∧ B ∧ C ∧ D ∧ E ∧ F ∧ H)
    (k : A → B → C → D → E → F → H → G) : G := by
  rcases h with ⟨a, b, c, d, e, f, x⟩; exact k a b c d e f x
private theorem and9_elim {A B C D E F H I J G : Prop} (h : A ∧ B ∧ C ∧ D ∧ E ∧ F ∧ H ∧ I ∧ J)
    (k : A → B → C → D → E → F → H → I → J → G) : G := by
  rcases h with ⟨a, b, c, d, e, f, x, y, z⟩; exact k a b c d e f x y z
private theorem and9_mk {A B C D E F H I J : Prop}
    (a : A) (b : B) (c : C) (d : D) (e : E) (f : F) (x : H) (y : I) (z : J) :
    A ∧ B ∧ C ∧ D ∧ E ∧ F ∧ H ∧ I ∧ J := ⟨a, b, c, d, e, f, x, y, z⟩
private theorem and9_map29 {A B C D E F G H I B' I' : Prop}
    (fb : B → B') (fi : I → I') (h : A ∧ B ∧ C ∧ D ∧ E ∧ F ∧ G ∧ H ∧ I) :
    A ∧ B' ∧ C ∧ D ∧ E ∧ F ∧ G ∧ H ∧ I' :=
  ⟨h.1, fb h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, fi h.2.2.2.2.2.2.2.2⟩
private theorem and8_map38 {A B C D E F G H C' H' : Prop}
    (fc : C → C') (fh : H → H') (h : A ∧ B ∧ C ∧ D ∧ E ∧ F ∧ G ∧ H) :
    A ∧ B ∧ C' ∧ D ∧ E ∧ F ∧ G ∧ H' :=
  ⟨h.1, h.2.1, fc h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    fh h.2.2.2.2.2.2.2⟩
private theorem and4_map24 {A B C D B' D' : Prop}
    (fb : B → B') (fd : D → D') (h : A ∧ B ∧ C ∧ D) : A ∧ B' ∧ C ∧ D' :=
  ⟨h.1, fb h.2.1, h.2.2.1, fd h.2.2.2⟩

private theorem sep_pack5_iff {X A B C D R : Mem 64 → Prop} {m : Mem 64} :
    (X ⋆ A ⋆ B ⋆ C ⋆ D ⋆ R) m ↔ (X ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ R)) m :=
  ⟨fun h => by fperm h, fun h => by fperm h⟩
private theorem sep_pack3_iff {X A B R : Mem 64 → Prop} {m : Mem 64} :
    (X ⋆ A ⋆ B ⋆ R) m ↔ (X ⋆ (A ⋆ B ⋆ R)) m := ⟨fun h => by fperm h, fun h => by fperm h⟩
private theorem sep_shuf_scan {X E F G H T : Mem 64 → Prop} {m : Mem 64}
    (h : (X ⋆ E ⋆ F ⋆ G ⋆ H ⋆ T) m) : (X ⋆ G ⋆ (E ⋆ F ⋆ H ⋆ T)) m := by fperm h
private theorem sep_shuf_tmc_iff {X C D Y : Mem 64 → Prop} {m : Mem 64} :
    (X ⋆ C ⋆ D ⋆ Y) m ↔ (C ⋆ D ⋆ (X ⋆ Y)) m := ⟨fun h => by fperm h, fun h => by fperm h⟩
private theorem sep_shuf_copy_iff {X C D E F Y : Mem 64 → Prop} {m : Mem 64} :
    (X ⋆ C ⋆ D ⋆ E ⋆ F ⋆ Y) m ↔ (C ⋆ D ⋆ E ⋆ F ⋆ (X ⋆ Y)) m :=
  ⟨fun h => by fperm h, fun h => by fperm h⟩
private theorem sep_shuf_hdr_tmp_iff {A B C D E F Y : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ Y) m ↔ (A ⋆ E ⋆ F ⋆ (B ⋆ C ⋆ D ⋆ Y)) m :=
  ⟨fun h => by fperm h, fun h => by fperm h⟩
private theorem sep_shuf_sort_iff {A B C D E F G H T : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ T) m ↔ (B ⋆ C ⋆ G ⋆ H ⋆ (A ⋆ D ⋆ E ⋆ F ⋆ T)) m :=
  ⟨fun h => by fperm h, fun h => by fperm h⟩
private theorem sep_sort_tmon_iff {P T1 T2 I1 I2 R : Mem 64 → Prop} {m : Mem 64} :
    (P ⋆ (T1 ⋆ T2) ⋆ I1 ⋆ I2 ⋆ R) m ↔ (P ⋆ T2 ⋆ I1 ⋆ I2 ⋆ (T1 ⋆ R)) m :=
  ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem intWorkMem_elim {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {P : Prop}
    (hm : (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m)
    (k : hdr.length = 2048 → pool.length = 3 * unit.toNat → tmon.length = unit.toNat →
      tcoef.length = unit.toNat → tmpMon.length = unit.toNat → tmpCoef.length = unit.toNat →
      ix.length = unit.toNat → ix2.length = unit.toNat → bnPool.length = 4 * unit.toNat →
      bnA.length = unit.toNat → bnB.length = unit.toNat → bnOut.length = unit.toNat →
      64 ≤ unit.toNat → 2048 + 16 * unit.toNat < 2 ^ 58 →
      (array64 work hdr ⋆ array64 (intPtrPool work) pool ⋆ array64 (intPtrTmon work unit) tmon ⋆
       array64 (intPtrTcoef work unit) tcoef ⋆ array64 (intPtrTmpMon work unit) tmpMon ⋆
       array64 (intPtrTmpCoef work unit) tmpCoef ⋆ array64 (intPtrIx work unit) ix ⋆
       array64 (intPtrIx2 work unit) ix2 ⋆ array64 (intPtrBnPool work unit) bnPool ⋆
       array64 (intPtrBnA work unit) bnA ⋆ array64 (intPtrBnB work unit) bnB ⋆
       array64 (intPtrBnOut work unit) bnOut ⋆ R) m → P) : P := by
  rcases intWorkMem_to_sep hm with ⟨a, b, c, d, e, f, g, h, i, j, l, o, p, q, hs⟩
  exact k a b c d e f g h i j l o p q hs

private theorem intWorkMem_bnPool_len {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m) : bnPool.length = 4 * unit.toNat :=
  intWorkMem_elim hm fun _ _ _ _ _ _ _ _ h9 _ _ _ _ _ _ => h9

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
          bnPool bnA bnB bnOut ⋆ R) m' :=
  intWorkMem_elim hm fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hsep =>
    ⟨h3, h4, h13, h14, _, sep_shuf_tmc_iff.mp (sep_pack5_iff.mp (sep_pack5_iff.mp hsep)),
      fun _ _ _ htm' htc' hsep' =>
        intWorkMem_of_sep h1 h2 htm' htc' h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
          (sep_pack5_iff.mpr (sep_pack5_iff.mpr (sep_shuf_tmc_iff.mpr hsep')))⟩

/-- Targeted split exposing `hdr`, `pool`, `tmon`, `tcoef` from `IntWorkMem`. -/
public theorem intWorkMem_split_hptc {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m) :
    hdr.length = 2048 ∧ pool.length = 3 * unit.toNat ∧ tmon.length = unit.toNat ∧
    tcoef.length = unit.toNat ∧ bnPool.length = 4 * unit.toNat ∧
    64 ≤ unit.toNat ∧ 2048 + 16 * unit.toNat < 2 ^ 58 ∧
    ∃ Rrest : Mem 64 → Prop,
      (array64 work hdr ⋆ array64 (intPtrPool work) pool ⋆
       array64 (intPtrTmon work unit) tmon ⋆ array64 (intPtrTcoef work unit) tcoef ⋆ Rrest) m ∧
      ∀ hdr' pool' tmon' tcoef' m', hdr'.length = 2048 → pool'.length = 3 * unit.toNat →
        tmon'.length = unit.toNat → tcoef'.length = unit.toNat →
        (array64 work hdr' ⋆ array64 (intPtrPool work) pool' ⋆
         array64 (intPtrTmon work unit) tmon' ⋆ array64 (intPtrTcoef work unit) tcoef' ⋆ Rrest) m' →
        (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon tmpCoef ix ix2
          bnPool bnA bnB bnOut ⋆ R) m' :=
  intWorkMem_elim hm fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hsep =>
    ⟨h1, h2, h3, h4, h9, h13, h14, _, sep_pack5_iff.mp (sep_pack5_iff.mp hsep),
      fun _ _ _ _ _ hh hp ht hc hm' =>
        intWorkMem_of_sep hh hp ht hc h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
          (sep_pack5_iff.mpr (sep_pack5_iff.mpr hm'))⟩

/-! ## 2. `crp_int_copy_terms_wp`, `crp_int_scan_group_wp`, `crp_int_combine_wp` -/

/-- `crp_int_copy_terms` satisfies `intCopyTermsSpec` (identical C0 body to
    `crp_bv64_copy_terms`). -/
public theorem crp_int_copy_terms_wp (Γ : Env) :
    ∀ xs m Q X, intCopyTermsSpec xs m Q X → Func.wp Γ crp_int_copy_terms_body xs m Q X :=
  crp_bv64_copy_terms_wp Γ

private theorem wp_jump_of {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {J : Cont ts} {args : Tup (Arg Val) ts} {m : Mem 64}
    (h : J (vals args) m) : wp Γ Q X (.jump J args) m := by rw [wp_jump]; exact h
private theorem wp_mul_load_let {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base arr : BitVec 64} {idx : Arg Val i64} {i : Nat} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Val i64 → Expr Val Cont rs}
    (ha : base + idx.val * 8#64 = arr + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hm : (array64 arr xs ⋆ R) m)
    (hk : ∀ v : BitVec 64, v = xs.getD i 0#64 → wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (op2 (.mul i64) idx (.imm 8#64)) fun p1 =>
      .let_ (op2 (.add i64) (.var base) (.var p1.1)) fun p2 => .load i64 (.var p2.1) k) m :=
  wp_mul_add (wp_load_array64 (i := i) ha hi hm (hk _ (bv64_getElem_getD0 xs hi rfl)))
private theorem wp_add_mul_load_let {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {arr a b : BitVec 64} {i : Nat} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Val i64 → Expr Val Cont rs}
    (ha : arr + (a + b) * 8#64 = arr + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hm : (array64 arr xs ⋆ R) m)
    (hk : ∀ v : BitVec 64, v = xs.getD i 0#64 → wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (op2 (.add i64) (.var a) (.var b)) fun p0 =>
      .let_ (op2 (.mul i64) (.var p0.1) (.imm 8#64)) fun p1 =>
      .let_ (op2 (.add i64) (.var arr) (.var p1.1)) fun p2 => .load i64 (.var p2.1) k) m :=
  wp_add_mul_add (wp_load_array64 (i := i) ha hi hm (hk _ (bv64_getElem_getD0 xs hi rfl)))
private theorem wp_scan_ptrs {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {work unit : BitVec 64}
    {k : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (intPtrPool work, ()) (intPtrTmon work unit, ())
      (intPtrTcoef work unit, ()) (intPtrIx work unit, ())) m) :
    wp Γ Q X (.let_ (op2 (.mul i64) (.imm 2048#64) (.imm 8#64)) fun p1 =>
      .let_ (op2 (.add i64) (.var work) (.var p1.1)) fun p2 =>
      .let_ (op2 (.mul i64) (.imm 3#64) (.var unit)) fun p3 =>
      .let_ (op2 (.mul i64) (.var p3.1) (.imm 8#64)) fun p4 =>
      .let_ (op2 (.add i64) (.var p2.1) (.var p4.1)) fun p5 =>
      .let_ (op2 (.mul i64) (.var unit) (.imm 8#64)) fun p6 =>
      .let_ (op2 (.add i64) (.var p5.1) (.var p6.1)) fun p7 =>
      .let_ (op2 (.mul i64) (.imm 3#64) (.var unit)) fun p8 =>
      .let_ (op2 (.mul i64) (.var p8.1) (.imm 8#64)) fun p9 =>
      .let_ (op2 (.add i64) (.var p7.1) (.var p9.1)) fun p10 => k p2 p5 p7 p10) m :=
  wp_mul_add (wp_step_mul_i64 (wp_mul_add (wp_mul_add (wp_step_mul_i64 (wp_mul_add (by
    dsimp only [Arg.val]
    change wp Γ Q X (k (intPtrPool work, ()) (intPtrTmon work unit, ())
      (intPtrTcoef work unit, ()) (intPtrTcoef work unit + 3 * unit * 8, ())) m
    rw [intPtrIx_from_tcoef]; exact hk))))))
private theorem wp_scan_exit {Γ : Env} {Q : Post [i64]} {X : XPost}
    {work m0 sum j : Val i64} {hdr : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hhL : hdr.length = 2048) (hsep : (array64 work hdr ⋆ R) m)
    (hk : ∀ m2, (array64 work ((hdr.set 14 m0).set 15 sum) ⋆ R) m2 → Q (j, ()) m2) :
    wp Γ Q X (.let_ (op2 (.mul i64) (.imm 14#64) (.imm 8#64)) fun p1 =>
      .let_ (op2 (.add i64) (.var work) (.var p1.1)) fun p2 => .store (.var m0) (.var p2.1)
      (.let_ (op2 (.mul i64) (.imm 15#64) (.imm 8#64)) fun p3 =>
       .let_ (op2 (.add i64) (.var work) (.var p3.1)) fun p4 =>
       .store (.var sum) (.var p4.1) (.ret (.var j, ())))) m :=
  wp_mul_add (wp_store_array64 (addr_mul8_imm work 14) (hhL ▸ by decide) hsep fun _ hm1 =>
    wp_mul_add (wp_store_array64 (addr_mul8_imm work 15) (len_set hhL ▸ by decide) hm1 hk))
private theorem wp_combine_ptrs {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {work unit base : BitVec 64}
    {k : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] →
      Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (intPtrPool work, ()) (intPtrTmon work unit, ())
      (intPtrTcoef work unit, ()) (intPtrTmpMon work unit, ())
      (intPtrTmpCoef work unit, ()) (intPtrIx work unit, ())
      (intPtrIx2 work unit, ()) (intPtrTmon work unit + base * 8#64, ())) m) :
    wp Γ Q X (.let_ (op2 (.mul i64) (.imm 2048#64) (.imm 8#64)) fun p1 =>
      .let_ (op2 (.add i64) (.var work) (.var p1.1)) fun pPool =>
      .let_ (op2 (.mul i64) (.imm 3#64) (.var unit)) fun u3 =>
      .let_ (op2 (.mul i64) (.var u3.1) (.imm 8#64)) fun p2 =>
      .let_ (op2 (.add i64) (.var pPool.1) (.var p2.1)) fun pTmon =>
      .let_ (op2 (.mul i64) (.var unit) (.imm 8#64)) fun p3 =>
      .let_ (op2 (.add i64) (.var pTmon.1) (.var p3.1)) fun pTcoef =>
      .let_ (op2 (.mul i64) (.var unit) (.imm 8#64)) fun p4 =>
      .let_ (op2 (.add i64) (.var pTcoef.1) (.var p4.1)) fun pTmpMon =>
      .let_ (op2 (.mul i64) (.var unit) (.imm 8#64)) fun p5 =>
      .let_ (op2 (.add i64) (.var pTmpMon.1) (.var p5.1)) fun pTmpCoef =>
      .let_ (op2 (.mul i64) (.var unit) (.imm 8#64)) fun p6 =>
      .let_ (op2 (.add i64) (.var pTmpCoef.1) (.var p6.1)) fun pIx =>
      .let_ (op2 (.mul i64) (.var unit) (.imm 8#64)) fun p7 =>
      .let_ (op2 (.add i64) (.var pIx.1) (.var p7.1)) fun pIx2 =>
      .let_ (op2 (.mul i64) (.var base) (.imm 8#64)) fun p8 =>
      .let_ (op2 (.add i64) (.var pTmon.1) (.var p8.1)) fun pTmonB =>
      k pPool pTmon pTcoef pTmpMon pTmpCoef pIx pIx2 pTmonB) m :=
  wp_mul_add (wp_step_mul_i64 (wp_mul_add (wp_mul_add (wp_mul_add
    (wp_mul_add (wp_mul_add (wp_mul_add (wp_mul_add (by dsimp only [Arg.val]; exact hk)))))))))
private theorem wp_combine_emit {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {work tmpMonPtr tmpCoefPtr kVal sumVal jVal : Val i64}
    {hdr tmpM tmpC : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} {J : Cont [i64, i64]}
    (hh14 : 14 < hdr.length) (hkM : kVal.toNat < tmpM.length) (hkC : kVal.toNat < tmpC.length)
    (hsep : (array64 work hdr ⋆ array64 tmpMonPtr tmpM ⋆ array64 tmpCoefPtr tmpC ⋆ R) m)
    (hk : ∀ m0 m3, m0 = hdr.getD 14 0#64 →
      (array64 work hdr ⋆ array64 tmpMonPtr (tmpM.set kVal.toNat m0) ⋆
        array64 tmpCoefPtr (tmpC.set kVal.toNat sumVal) ⋆ R) m3 →
      J (kVal + 1#64, jVal, ()) m3) :
    wp Γ Q X (.let_ (op2 (.mul i64) (.var kVal) (.imm 8#64)) fun p1 =>
      .let_ (op2 (.add i64) (.var tmpMonPtr) (.var p1.1)) fun p2 =>
      .let_ (op2 (.mul i64) (.imm 14#64) (.imm 8#64)) fun p3 =>
      .let_ (op2 (.add i64) (.var work) (.var p3.1)) fun p4 =>
      .load i64 (.var p4.1) fun m0 => .store (.var m0) (.var p2.1)
      (.let_ (op2 (.mul i64) (.var kVal) (.imm 8#64)) fun p5 =>
       .let_ (op2 (.add i64) (.var tmpCoefPtr) (.var p5.1)) fun p6 =>
       .store (.var sumVal) (.var p6.1)
       (.let_ (op2 (.add i64) (.var kVal) (.imm 1#64)) fun p7 =>
        .jump J (.var p7.1, .var jVal, ())))) m :=
  wp_mul_add (wp_mul_load_let (i := 14) (addr_mul8_imm work 14) hh14 (sep3_1 hsep)
    fun m0 hm0 => wp_store_array64 (addr_mul8_var tmpMonPtr kVal) hkM (sep3_2 hsep)
      fun _ hm2 => wp_mul_add (wp_store_array64 (addr_mul8_var tmpCoefPtr kVal) hkC
        (sep3_3 (sep3_2_back hm2)) fun m3 hm3 =>
        wp_step_add_i64 (wp_jump_of (hk m0 m3 hm0 (sep3_3_back hm3)))))

private theorem int_scan_grp_prefix {pool bnPool bnPool' tmon tcoef ixs : List (BitVec 64)}
    {mtop btop btop' base n j : Nat} (hbPref : bnPool'.take btop = bnPool.take btop)
    (hbLe : btop ≤ btop') (hbLen : btop' ≤ bnPool'.length) (hn : n ≤ ixs.length)
    (hixBnd : ∀ u < n, (ixs.getD u 0#64).toNat < n)
    (hv : ∀ u < n, MonValid pool mtop (tmon.getD (base + u) 0#64).toNat ∧
      CoefValid bnPool btop (tcoef.getD (base + u) 0#64)) (hmLen : mtop ≤ pool.length) :
    ∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool bnPool' (gatherTerms tmon tcoef base ((ixs.take n).drop j)) =
        polyDenB ctx pool bnPool (gatherTerms tmon tcoef base ((ixs.take n).drop j)) := by
  intro α _ ctx
  have htv : TermsValidB pool mtop bnPool btop
      (gatherTerms tmon tcoef base ((ixs.take n).drop j)) := by
    intro t ht; rw [gatherTerms, List.mem_map] at ht; rcases ht with ⟨idx, hidx, rfl⟩
    have hmemT : idx ∈ ixs.take n := List.mem_of_mem_drop hidx
    rw [List.mem_iff_getElem] at hmemT; rcases hmemT with ⟨u, hu, rfl⟩
    have huN : u < n := Nat.lt_of_lt_of_le (List.length_take ▸ hu) (Nat.min_le_left n ixs.length)
    rw [List.getElem_take, bv64_getElem_getD0 ixs (Nat.lt_of_lt_of_le huN hn) rfl]
    exact hv (ixs.getD u 0#64).toNat (hixBnd u huN)
  exact (polyDenB_prefix ctx rfl (Nat.le_refl mtop) hmLen hbPref hbLe hbLen htv).2

private theorem polySlice_set_succ (ms cs : List (BitVec 64)) (k : Nat) (m c : BitVec 64)
    (hm : k < ms.length) (hc : k < cs.length) :
    polySlice (ms.set k m) (cs.set k c) 0 (k + 1) = polySlice ms cs 0 k ++ [(m, c)] := by
  have hmS : 0 + k + 1 ≤ (ms.set k m).length := by rw [Nat.zero_add, List.length_set]; exact hm
  have hcS : 0 + k + 1 ≤ (cs.set k c).length := by rw [Nat.zero_add, List.length_set]; exact hc
  have hs := polySlice_succ (ms.set k m) (cs.set k c) 0 k hmS hcS
  simp only [Nat.zero_add] at hs
  rw [List.getElem_set_self (set_lt hm), List.getElem_set_self (set_lt hc)] at hs
  rw [hs, polySlice_prefix
    (bv64_take_set_ge ms k k m (Nat.le_refl _)) (bv64_take_set_ge cs k k c (Nat.le_refl _))
    (Nat.le_of_eq (Nat.zero_add k)) (Nat.le_of_lt hm) (Nat.le_of_lt (set_lt hm))
    (Nat.le_of_lt hc) (Nat.le_of_lt (set_lt hc))]

private theorem polySlice_prefix_bn {pool bnPoolL bnPool1 tmpML tmpCL : List (BitVec 64)}
    {mtop bL b1 k : Nat} (hmtop : mtop ≤ pool.length)
    (hbPref : bnPool1.take bL = bnPoolL.take bL) (hbLe : bL ≤ b1) (hbLen : b1 ≤ bnPool1.length)
    (hkM : k ≤ tmpML.length) (hkC : k ≤ tmpCL.length)
    (htmpV : ∀ u < k, MonValid pool mtop (tmpML.getD u 0#64).toNat ∧
      CoefValid bnPoolL bL (tmpCL.getD u 0#64)) :
    ∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool bnPool1 (polySlice tmpML tmpCL 0 k) =
        polyDenB ctx pool bnPoolL (polySlice tmpML tmpCL 0 k) := by
  intro α _ ctx
  have hkLeM : 0 + k ≤ tmpML.length := (Nat.zero_add k).symm ▸ hkM
  have hkLeC : 0 + k ≤ tmpCL.length := (Nat.zero_add k).symm ▸ hkC
  have htv : TermsValidB pool mtop bnPoolL bL (polySlice tmpML tmpCL 0 k) := by
    intro t ht; rw [List.mem_iff_getElem] at ht; rcases ht with ⟨u, hu, rfl⟩
    have huK : u < k := (polySlice_length tmpML tmpCL 0 k hkLeM hkLeC) ▸ hu
    rw [polySlice_getElem tmpML tmpCL 0 k u huK hkLeM hkLeC,
      bv64_getElem_getD0 tmpML ((Nat.zero_add u).symm ▸ Nat.lt_of_lt_of_le huK hkM) rfl,
      bv64_getElem_getD0 tmpCL ((Nat.zero_add u).symm ▸ Nat.lt_of_lt_of_le huK hkC) rfl,
      Nat.zero_add]
    exact htmpV u huK
  exact (polyDenB_prefix ctx rfl (Nat.le_refl mtop) hmtop hbPref hbLe hbLen htv).2

private def scanInv (work unit base n i m0 : BitVec 64)
    (hdr0 pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool0 : List (BitVec 64))
    (R : Mem 64 → Prop) (sum j : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ (hdrL bnPoolL bnAL bnBL bnOutL : List (BitVec 64)),
    (IntWorkMem work unit.toNat hdrL pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPoolL bnAL bnBL bnOutL ⋆ R) ml ∧
    (∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 → u ≠ 15 → hdrL.getD u 0#64 = hdr0.getD u 0#64) ∧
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
        (gatherTerms tmon tcoef base.toNat ((ix.take n.toNat).drop i.toNat)))

private theorem scan_step_den {pool bnPool0 bnPoolL bnPool1 tmon tcoef ix : List (BitVec 64)}
    {mtop b0 bL b1 base n i j : Nat} {m0 sum idxj mj cj sum' : BitVec 64}
    (hjlt : j < n) (hn : n ≤ ix.length) (hmtop : mtop ≤ pool.length)
    (hb0L : b0 ≤ bL) (hb01 : b0 ≤ b1) (hbLLen : bL ≤ bnPoolL.length) (hb1Len : b1 ≤ bnPool1.length)
    (hbPref : bnPoolL.take b0 = bnPool0.take b0) (htake0 : bnPool1.take b0 = bnPool0.take b0)
    (hixBnd : ∀ u < n, (ix.getD u 0#64).toNat < n)
    (hvAll : ∀ u < n, MonValid pool mtop (tmon.getD (base + u) 0#64).toNat ∧
      CoefValid bnPool0 b0 (tcoef.getD (base + u) 0#64))
    (hidxj : idxj = ix.getD j 0#64) (hmj : mj = tmon.getD (base + idxj.toNat) 0#64)
    (hcj : cj = tcoef.getD (base + idxj.toNat) 0#64)
    (hsliceEq : monSlice pool mj.toNat = monSlice pool m0.toNat)
    (hsum'Val : coefVal bnPool1 sum' = coefVal bnPoolL sum + coefVal bnPoolL cj)
    (hdenL : ∀ {α : Type} [CommRing α] (ctx : Context α),
      coefVal bnPoolL sum • monWordsDen ctx (monSlice pool m0.toNat) +
        polyDenB ctx pool bnPoolL (gatherTerms tmon tcoef base ((ix.take n).drop j)) =
      polyDenB ctx pool bnPool0 (gatherTerms tmon tcoef base ((ix.take n).drop i))) :
    ∀ {α : Type} [CommRing α] (ctx : Context α),
      coefVal bnPool1 sum' • monWordsDen ctx (monSlice pool m0.toNat) +
        polyDenB ctx pool bnPool1 (gatherTerms tmon tcoef base ((ix.take n).drop (j + 1))) =
      polyDenB ctx pool bnPool0 (gatherTerms tmon tcoef base ((ix.take n).drop i)) := by
  intro α _ ctx; have hprev := hdenL ctx
  rw [gatherTerms_drop_cons tmon tcoef ix base n j hjlt hn, polyDenB,
    bv64_getElem_getD0 ix (Nat.lt_of_lt_of_le hjlt hn) rfl,
    ← hidxj, ← hmj, ← hcj, hsliceEq] at hprev
  have htailEq :=
    (int_scan_grp_prefix (j := j + 1) htake0 hb01 hb1Len hn hixBnd hvAll hmtop ctx).trans
      (int_scan_grp_prefix (j := j + 1) hbPref hb0L hbLLen hn hixBnd hvAll hmtop ctx).symm
  rw [hsum'Val, htailEq, zsmul_add_distrib, AddCommMonoid.add_assoc, hprev]

private theorem scan_exit_hdr {hdr : List (BitVec 64)} (hhL : hdr.length = 2048)
    (m0 sum : BitVec 64) :
    ((hdr.set 14 m0).set 15 sum).getD 14 0#64 = m0 ∧
    ((hdr.set 14 m0).set 15 sum).getD 15 0#64 = sum ∧
    ((hdr.set 14 m0).set 15 sum).getD 7 0#64 = hdr.getD 7 0#64 ∧
    ∀ u, u ≠ 14 → u ≠ 15 → ((hdr.set 14 m0).set 15 sum).getD u 0#64 = hdr.getD u 0#64 :=
  ⟨by rw [bv64_getD_set_ne _ 15 14 _ (by decide), bv64_getD_set_self _ 14 _ (hhL ▸ by decide)],
   bv64_getD_set_self _ 15 _ (len_set hhL ▸ by decide),
   by rw [bv64_getD_set_ne _ 15 7 _ (by decide), bv64_getD_set_ne _ 14 7 _ (by decide)],
   fun u h14 h15 => by
     rw [bv64_getD_set_ne _ 15 u _ h15.symm, bv64_getD_set_ne _ 14 u _ h14.symm]⟩

/-- `crp_int_scan_group` satisfies `intScanGroupSpec`. -/
public theorem crp_int_scan_group_wp (Γ : Env)
    (hCmp : Γ.Has "crp_mon_cmp" monCmpSpec)
    (hIntAdd : Γ.Has "crp_int_add" intAddSpec) :
    ∀ xs m Q X, intScanGroupSpec xs m Q X → Func.wp Γ crp_int_scan_group_body xs m Q X := by
  rintro ⟨work, unit, base, n, i, ⟨⟩⟩ mem Q X hspec
  refine exists14_elim hspec fun hdr0 pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool0 bnA0 bnB0
      bnOut0 mtop R hs =>
    and9_elim hs fun hm hmtop hbtop1 hbtopLe hbn hilt hixBnd hvAll hQ =>
    intWorkMem_elim hm fun _ hpL htmL htcL _ _ hixL _ _ _ _ _ _ hu58 hsepRaw => ?_
  have hsep0 := sep_shuf_scan (sep_pack5_iff.mp hsepRaw); clear hsepRaw
  have huLt64 := int_unit_lt_pow64 hu58
  have hnIx : n.toNat ≤ ix.length := hixL ▸ Nat.le_trans (Nat.le_add_left _ _) hbn
  dsimp only [Func.wp, crp_int_scan_group_body, op1, op2]
  refine wp_scan_ptrs (wp_mul_load_let (addr_mul8_var (intPtrIx work unit) i)
    (Nat.lt_of_lt_of_le hilt hnIx) (sep5_5 hsep0) fun idx0 hidx0 => ?_)
  have hidx0Lt : idx0.toNat < n.toNat := hidx0 ▸ hixBnd i.toNat hilt
  have hb0U : base.toNat + idx0.toNat < unit.toNat :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hidx0Lt _) hbn
  refine wp_add_mul_load_let
    (addr_add_mul8 (intPtrTmon work unit) base idx0 (Nat.lt_trans hb0U huLt64))
    (htmL ▸ hb0U) (sep5_3 hsep0) fun m0 hm0 =>
    wp_add_mul_load_let
      (addr_add_mul8 (intPtrTcoef work unit) base idx0 (Nat.lt_trans hb0U huLt64))
      (htcL ▸ hb0U) (sep5_4 hsep0) fun sum0 hsum0 => wp_step_add_i64 ?_
  clear hsep0
  have hm0V : MonValid pool mtop m0.toNat := hm0 ▸ (hvAll _ hidx0Lt).1
  have hsum0V : CoefValid bnPool0 (hdr0.getD 7 0#64).toNat sum0 := hsum0 ▸ (hvAll _ hidx0Lt).2
  refine wp_join_vars2
    (scanInv work unit base n i m0 hdr0 pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool0 R)
    (fun _ sum j mJ hinv => ?_) (fun J hJ => ?_)
  · refine exists5_elim hinv fun hdrJ bnPoolJ bnAJ bnBJ bnOutJ h =>
      and9_elim h fun hwmJ hhdrOth hb1 hb2 hbPref hij hjn hsumV hdenJ => ?_
    obtain ⟨hhJL, _, _, _, _, _, _, Rj, hsepJ, hreJ⟩ := intWorkMem_split_hdr hwmJ
    clear hwmJ; dsimp only [Blocks.get_here]
    refine wp_scan_exit hhJL hsepJ fun m2 hm2 => ?_
    obtain ⟨hh214, hh215, hh27, hh2Oth⟩ := scan_exit_hdr hhJL m0 sum
    refine hQ j _ bnPoolJ bnAJ bnBJ bnOutJ m2 (hreJ _ m2 (len_set (len_set hhJL)) hm2)
      (fun u h7 h8 h9 h14 h15 => (hh2Oth u h14 h15).trans (hhdrOth u h7 h8 h9 h14 h15))
      (hh27 ▸ hb1) (hh27 ▸ hb2) hbPref
      fun _ => ⟨hij, hjn, by rw [hh214]; exact hm0V, by rw [hh27, hh215]; exact hsumV,
        fun ctx => by rw [hh214, hh215]; exact hdenJ ctx⟩
  · refine wp_loop_vars2 (fun _ j => n.toNat - j.toNat)
      (scanInv work unit base n i m0 hdr0 pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool0 R)
      (fun _ sum j ml ih hinv => ?_) (fun Jlp hJlp => ?_)
    · refine exists5_elim hinv fun hdrL bnPoolL bnAL bnBL bnOutL h =>
        and9_elim h fun hwmL hhdrOth hb1 hb2 hbPref hij hjn hsumV hdenL => ?_
      clear hm; dsimp only [Blocks.get_here]
      refine wp_jnz_ult (fun hjlt => ?_) fun _ => wp_jump_of (hJ sum j ml hinv)
      dsimp only [Arg.val] at hjlt
      refine intWorkMem_elim hwmL fun _ _ _ _ _ _ _ _ hbpLL _ _ _ _ _ hsepRawL => ?_
      have hsepL := sep_shuf_scan (sep_pack5_iff.mp hsepRawL); clear hsepRawL
      refine wp_mul_load_let (addr_mul8_var (intPtrIx work unit) j)
        (Nat.lt_of_lt_of_le hjlt hnIx) (sep5_5 hsepL) fun idxj hidxj => ?_
      have hidxjLt : idxj.toNat < n.toNat := hidxj ▸ hixBnd j.toNat hjlt
      have hbjU : base.toNat + idxj.toNat < unit.toNat :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hidxjLt _) hbn
      have hbj64 := Nat.lt_trans hbjU huLt64
      refine wp_add_mul_load_let (addr_add_mul8 (intPtrTmon work unit) base idxj hbj64)
        (htmL ▸ hbjU) (sep5_3 hsepL) fun mj hmj => ?_
      refine call_step_vs hCmp (intPtrPool work, mj, m0, ())
        ⟨pool, mtop, _, sep5_2 hsepL, hpL ▸ int_3unit_lt_pow59 hu58,
          hmj ▸ (hvAll _ hidxjLt).1, hm0V, fun cmp hcmpRes => ?_⟩
      refine wp_step_sext32_64 (wp_jnz_ne (fun _ => wp_jump_of (hJ sum j ml hinv)) fun hcmp0 => ?_)
      have hsliceEq := hcmpRes hcmp0
      refine wp_add_mul_load_let (addr_add_mul8 (intPtrTcoef work unit) base idxj hbj64)
        (htcL ▸ hbjU) (sep5_4 hsepL) fun cj hcj => ?_
      clear hsepL
      have hcjV : CoefValid bnPoolL (hdrL.getD 7 0#64).toNat cj :=
        hcj ▸ (coefValid_prefix hbPref hb1 (hbpLL ▸ hb2) (hvAll _ hidxjLt).2).1
      refine call_step_vs hIntAdd (work, unit, sum, cj, ())
        (exists13_mk hdrL pool tmon tcoef tmpMon tmpCoef ix ix2 bnPoolL bnAL bnBL bnOutL R
          ⟨hwmL, Nat.le_trans hbtop1 hb1, hb2, hsumV, hcjV,
            fun sum' hdr1 bnPool1 bnA1 bnB1 bnOut1 m1 hm1 hhdr1Oth hb1_1 hb1_2 hb1Pref haddP => ?_⟩)
      have htake0 := take_prefix_trans hb1 hbPref hb1Pref
      have hoth' := hdrOth_trans hhdrOth hhdr1Oth
      refine wp_jnz_eq
        (fun _ => hQ 0#64 hdr1 bnPool1 bnA1 bnB1 bnOut1 m1 hm1 hoth'
          (Nat.le_trans hb1 hb1_1) hb1_2 htake0 (fun h => absurd rfl h))
        fun hsumNz => ?_
      obtain ⟨hsum'V, hsum'Val⟩ := haddP hsumNz
      have hj1 : (j + 1).toNat = j.toNat + 1 :=
        Common.bv64_add1_toNat j (Nat.lt_of_le_of_lt
          (Nat.le_trans hjlt (Nat.le_trans (Nat.le_add_left _ _) hbn)) huLt64)
      refine wp_step_add_i64 (wp_jump_of (ih sum' (j + 1) m1
        (Nat.sub_lt_sub_left hjlt (hj1 ▸ Nat.lt_succ_self _))
        (exists5_mk hdr1 bnPool1 bnA1 bnB1 bnOut1 (and9_mk hm1 hoth' (Nat.le_trans hb1 hb1_1)
          hb1_2 htake0 (hj1 ▸ Nat.lt_succ_of_lt hij) (hj1 ▸ hjlt) hsum'V
          (hj1 ▸ scan_step_den hjlt hnIx hmtop hb1 (Nat.le_trans hb1 hb1_1)
            (hbpLL ▸ hb2) (intWorkMem_bnPool_len hm1 ▸ hb1_2) hbPref htake0 hixBnd hvAll
            hidxj hmj hcj hsliceEq hsum'Val hdenL)))))
    · have hi1 : (i + 1).toNat = i.toNat + 1 :=
        Common.bv64_add1_toNat i (Nat.lt_of_le_of_lt
          (Nat.le_trans hilt (Nat.le_trans (Nat.le_add_left _ _) hbn)) huLt64)
      exact wp_jump_of (hJlp sum0 (i + 1) mem
        (exists5_mk hdr0 bnPool0 bnA0 bnB0 bnOut0 (and9_mk hm (fun _ _ _ _ _ _ => rfl)
          (Nat.le_refl _) hbtopLe rfl (hi1 ▸ Nat.lt_succ_self _) (hi1 ▸ hilt) hsum0V
          fun ctx => by
            rw [hi1, gatherTerms_drop_cons tmon tcoef ix base.toNat n.toNat i.toNat hilt hnIx,
              polyDenB, bv64_getElem_getD0 ix (Nat.lt_of_lt_of_le hilt hnIx) rfl,
              ← hidx0, ← hm0, ← hsum0])))

private def combineInv (work unit base n : BitVec 64)
    (hdr0 pool tmon tcoef ixS ix2S bnPool0 : List (BitVec 64)) (mtop : Nat)
    (R : Mem 64 → Prop) (k i : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ (hdrL tmpML tmpCL bnPoolL bnAL bnBL bnOutL : List (BitVec 64)),
    (IntWorkMem work unit.toNat hdrL pool tmon tcoef tmpML tmpCL ixS ix2S
      bnPoolL bnAL bnBL bnOutL ⋆ R) ml ∧
    (∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 → u ≠ 15 → hdrL.getD u 0#64 = hdr0.getD u 0#64) ∧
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
      polyDenB ctx pool bnPool0 (polySlice tmon tcoef base.toNat n.toNat))

/-- `crp_int_combine` satisfies `intCombineSpec`. -/
public theorem crp_int_combine_wp (Γ : Env)
    (hSort : Γ.Has "crp_sort_ix" sortIxSpec)
    (hScan : Γ.Has "crp_int_scan_group" intScanGroupSpec)
    (hCopy : Γ.Has "crp_int_copy_terms" intCopyTermsSpec) :
    ∀ xs m Q X, intCombineSpec xs m Q X → Func.wp Γ crp_int_combine_body xs m Q X := by
  rintro ⟨work, unit, base, n, ⟨⟩⟩ mem Q X hspec
  refine exists14_elim hspec fun hdr0 pool tmon tcoef tmpMon0 tmpCoef0 ix0 ix20 bnPool0 bnA0 bnB0
      bnOut0 mtop R hs =>
    and7_elim hs fun hm hmtop hbtop1 hbtopLe hbn hvAll hQ => ?_
  dsimp only [Func.wp, crp_int_combine_body, op1, op2]
  refine wp_jnz_eq (fun hn0B => ?_) fun _ => ?_
  · dsimp only [Arg.val] at hn0B; have hn0 : n.toNat = 0 := by rw [hn0B]; rfl
    refine hQ 1#64 hdr0 tmon tcoef tmpMon0 tmpCoef0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0 mem hm
      (fun _ _ _ _ _ _ => rfl) (Nat.le_refl _) hbtopLe rfl rfl rfl fun _ =>
      ⟨by decide, Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _),
       fun _ => by rw [show (1#64 : BitVec 64).toNat - 1 = 0 from rfl, hn0]⟩
  · refine intWorkMem_elim hm fun h1 hpL htmL htcL h5 h6 hix0L hix20L h9 h10 h11 h12 h13 hu58
        hsepRaw => ?_
    have hsepS := sep_shuf_sort_iff.mp (sep_pack5_iff.mp hsepRaw); clear hsepRaw
    have huLt64 := int_unit_lt_pow64 hu58; have huLt59 := int_unit_lt_pow59 hu58
    refine wp_combine_ptrs ?_
    have hspT := array64_split (intPtrTmon work unit) tmon base.toNat
      (htmL ▸ le_of_add_le_left hbn) (htmL ▸ int_8unit_le_pow64 hu58)
    have hptrT : intPtrTmon work unit + base * 8 =
        intPtrTmon work unit + BitVec.ofNat 64 (8 * base.toNat) := addr_mul8_var _ base
    rw [hspT] at hsepS; have hsortM := sep_sort_tmon_iff.mp hsepS
    rw [← hptrT] at hsortM; clear hm hsepS
    have hnDrop : n.toNat ≤ (tmon.drop base.toNat).length :=
      List.length_drop ▸ htmL ▸ Nat.le_sub_of_add_le' hbn
    have hnU : n.toNat ≤ unit.toNat := Nat.le_trans (Nat.le_add_left _ _) hbn
    refine call_step_vs hSort
      (intPtrPool work, intPtrTmon work unit + base * 8,
       intPtrIx work unit, intPtrIx2 work unit, n, ())
      (exists6_mk pool (tmon.drop base.toNat) ix0 ix20 mtop _
        ⟨hsortM, hpL ▸ int_3unit_lt_pow59 hu58, List.length_drop ▸ htmL ▸ int_sub_lt_pow59 hu58,
          hix0L ▸ huLt59, hix20L ▸ huLt59, hnDrop, hix0L ▸ hnU, hix20L ▸ hnU,
          fun j hj => by
            rw [← bv64_getElem_getD0 _ (Nat.lt_of_lt_of_le hj hnDrop) rfl, List.getElem_drop,
              bv64_getElem_getD0 tmon (idx_add_lt hbn hj htmL) rfl]
            exact (hvAll j hj).1,
          fun ixS ix2S mS hixSL hix2SL hmS hperm => ?_⟩)
    have hwmS : (IntWorkMem work unit.toNat hdr0 pool tmon tcoef tmpMon0 tmpCoef0 ixS ix2S
        bnPool0 bnA0 bnB0 bnOut0 ⋆ R) mS :=
      intWorkMem_of_sep h1 hpL htmL htcL h5 h6 (hixSL.trans hix0L) (hix2SL.trans hix20L)
        h9 h10 h11 h12 h13 hu58 (sep_pack5_iff.mpr (sep_shuf_sort_iff.mpr (by
          rw [hspT]; rw [hptrT] at hmS; exact sep_sort_tmon_iff.mpr hmS)))
    have hixBnd : ∀ u < n.toNat, (ixS.getD u 0#64).toNat < n.toNat :=
      perm_range_getD_lt ((hixSL.trans hix0L) ▸ hnU) (Nat.lt_of_le_of_lt hnU huLt64) hperm
    clear hsortM hmS h1 h5 h6 h9 h10 h11 h12 h13
    refine wp_loop_vars2 (fun _ i => n.toNat - i.toNat)
      (combineInv work unit base n hdr0 pool tmon tcoef ixS ix2S bnPool0 mtop R)
      (fun _ k i ml ih hinv => ?_) (fun Jlp hJlp => ?_)
    · refine exists7_elim hinv fun hdrL tmpML tmpCL bnPoolL bnAL bnBL bnOutL h =>
        and9_elim h fun hwmL hhdrOth hb1 hb2 hbPref hki hin htmpV hdenL => ?_
      clear hwmS; dsimp only [Blocks.get_here]
      refine wp_jnz_ult (fun hilt => ?_) fun hige => ?_
      · dsimp only [Arg.val] at hilt
        have hbpLL := intWorkMem_bnPool_len hwmL
        refine call_step_vs hScan (work, unit, base, n, i, ())
          (exists14_mk hdrL pool tmon tcoef tmpML tmpCL ixS ix2S bnPoolL bnAL bnBL bnOutL mtop R
            ⟨hwmL, hmtop, Nat.le_trans hbtop1 hb1, hb2, hbn, hilt, hixBnd,
              fun u hu => ⟨(hvAll u hu).1,
                (coefValid_prefix hbPref hb1 (hbpLL ▸ hb2) (hvAll u hu).2).1⟩,
              fun j hdr1 bnPool1 bnA1 bnB1 bnOut1 m1 hm1 hhdr1Oth hb1_1 hb1_2 hb1Pref hscanP => ?_⟩)
        have htake0 := take_prefix_trans hb1 hbPref hb1Pref
        have hoth' := hdrOth_trans hhdrOth hhdr1Oth
        refine wp_jnz_eq
          (fun _ => hQ 0#64 hdr1 tmon tcoef tmpML tmpCL ixS ix2S bnPool1 bnA1 bnB1 bnOut1 m1 hm1
            hoth' (Nat.le_trans hb1 hb1_1) hb1_2 htake0 rfl rfl (fun h => absurd rfl h))
          fun hjNz => ?_
        obtain ⟨hij, hjn, hm0V, hsumV, hscanDen⟩ := hscanP hjNz
        refine intWorkMem_elim hm1 fun hh1L hp1L ht1L hc1L htmpML htmpCL hix1L hix21L hbp1L
            ha1L hb1L ho1L hu64_1 hu58_1 hsepRaw1 => ?_
        have hsepHT := sep_shuf_hdr_tmp_iff.mp (sep_pack3_iff.mp (sep_pack5_iff.mp hsepRaw1))
        clear hsepRaw1 hwmL
        have hkLtU : k.toNat < unit.toNat := Nat.lt_of_le_of_lt hki (Nat.lt_of_lt_of_le hilt hnU)
        have htmpV1 : ∀ u < k.toNat, MonValid pool mtop (tmpML.getD u 0#64).toNat ∧
            CoefValid bnPool1 (hdr1.getD 7 0#64).toNat (tmpCL.getD u 0#64) :=
          fun u hu => ⟨(htmpV u hu).1,
            (coefValid_prefix hb1Pref hb1_1 (hbp1L ▸ hb1_2) (htmpV u hu).2).1⟩
        have htmpDenEq : ∀ {α : Type} [CommRing α] (ctx : Context α),
            polyDenB ctx pool bnPool1 (polySlice tmpML tmpCL 0 k.toNat) =
              polyDenB ctx pool bnPoolL (polySlice tmpML tmpCL 0 k.toNat) :=
          polySlice_prefix_bn hmtop hb1Pref hb1_1 (hbp1L ▸ hb1_2)
            (htmpML ▸ Nat.le_of_lt hkLtU) (htmpCL ▸ Nat.le_of_lt hkLtU) htmpV
        refine wp_mul_load_let (i := 15) (addr_mul8_imm work 15)
          (hh1L ▸ by decide) (sep3_1 hsepHT) fun sum hsumEq => ?_
        refine wp_jnz_eq (fun hsum1B => ?_) fun _ => ?_
        · dsimp only [Arg.val] at hsum1B
          exact wp_jump_of (ih k j m1 (Nat.sub_lt_sub_left hilt hij)
            (exists7_mk hdr1 tmpML tmpCL bnPool1 bnA1 bnB1 bnOut1
              (and9_mk hm1 hoth' (Nat.le_trans hb1 hb1_1) hb1_2 htake0
                (Nat.le_of_lt (Nat.lt_of_le_of_lt hki hij)) hjn htmpV1 fun ctx => by
                  have hs := hscanDen ctx
                  rw [hsumEq.symm.trans (show sum = 1#64 from hsum1B), coefVal_one, zsmul_zero_eq,
                    AddCommMonoid.zero_add] at hs
                  rw [htmpDenEq ctx, gatherTerms, hs]; exact hdenL ctx)))
        · refine wp_combine_emit (hh1L ▸ by decide) (htmpML ▸ hkLtU) (htmpCL ▸ hkLtU) hsepHT
            fun m0 m3 hm0Eq hm3 => ?_
          have hk1 : (k + 1).toNat = k.toNat + 1 :=
            Common.bv64_add1_toNat k (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hkLtU) huLt64)
          exact ih (k + 1) j m3 (Nat.sub_lt_sub_left hilt hij)
            (exists7_mk hdr1 _ _ bnPool1 bnA1 bnB1 bnOut1 (and9_mk
              (intWorkMem_of_sep hh1L hp1L ht1L hc1L (len_set htmpML) (len_set htmpCL)
                hix1L hix21L hbp1L ha1L hb1L ho1L hu64_1 hu58_1
                (sep_pack5_iff.mpr (sep_pack3_iff.mpr (sep_shuf_hdr_tmp_iff.mpr hm3))))
              hoth' (Nat.le_trans hb1 hb1_1) hb1_2 htake0
              (hk1 ▸ Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hki hij)) hjn
              (fun u hu => by
                rw [hk1] at hu; by_cases huk : u = k.toNat
                · subst huk
                  rw [bv64_getD_set_self _ _ _ (htmpML ▸ hkLtU),
                      bv64_getD_set_self _ _ _ (htmpCL ▸ hkLtU), hm0Eq, hsumEq]
                  exact ⟨hm0V, hsumV⟩
                · rw [bv64_getD_set_ne _ _ _ _ (Ne.symm huk),
                      bv64_getD_set_ne _ _ _ _ (Ne.symm huk)]
                  exact htmpV1 u (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hu) huk))
              fun ctx => by
                rw [hk1, polySlice_set_succ tmpML tmpCL k.toNat m0 sum (htmpML ▸ hkLtU)
                  (htmpCL ▸ hkLtU), polyDenB_append, htmpDenEq ctx, polyDenB, polyDenB,
                  AddCommMonoid.add_zero, AddCommMonoid.add_assoc, hm0Eq, hsumEq,
                  gatherTerms, hscanDen ctx]; exact hdenL ctx))
      · dsimp only [Arg.val] at hige
        have hinEq : i.toNat = n.toNat := Nat.le_antisymm hin hige
        refine intWorkMem_elim hwmL fun hhL hpLL _ _ htmpML htmpCL hixLL hix2LL hbpLL
            haLL hbLL hoLL hu64L hu58L hsepRawC => ?_
        have hsepCp := sep_shuf_copy_iff.mp (sep_pack3_iff.mp (sep_pack5_iff.mp hsepRawC))
        clear hsepRawC hwmL
        have hkLeN : k.toNat ≤ n.toNat := Nat.le_trans hki hin
        have hbkLeU : base.toNat + k.toNat ≤ unit.toNat :=
          Nat.le_trans (Nat.add_le_add_left hkLeN _) hbn
        have hkLeU : k.toNat ≤ unit.toNat := Nat.le_trans (Nat.le_add_left _ _) hbkLeU
        refine call_step_vs hCopy
          (intPtrTmon work unit, intPtrTcoef work unit,
           intPtrTmpMon work unit, intPtrTmpCoef work unit, base, k, ())
          (exists5_mk tmon tcoef tmpML tmpCL _
            ⟨hsepCp, htmL ▸ huLt59, htcL ▸ huLt59, htmpML ▸ huLt59, htmpCL ▸ huLt59,
              htmL ▸ hbkLeU, htcL ▸ hbkLeU, htmpML ▸ hkLeU, htmpCL ▸ hkLeU,
              fun tmon' tcoef' mF htm'L htc'L hmF htmPref htcPref htmCp htcCp => ?_⟩)
        have hk1 : (k + 1).toNat = k.toNat + 1 :=
          Common.bv64_add1_toNat k
            (Nat.lt_of_le_of_lt (Nat.succ_le_succ hkLeU) (int_unit_succ_lt_pow64 hu58))
        refine wp_step_add_i64 (hQ (k + 1) hdrL tmon' tcoef' tmpML tmpCL ixS ix2S
          bnPoolL bnAL bnBL bnOutL mF
          (intWorkMem_of_sep hhL hpLL (htm'L.trans htmL) (htc'L.trans htcL) htmpML htmpCL
            hixLL hix2LL hbpLL haLL hbLL hoLL hu64L hu58L
            (sep_pack5_iff.mpr (sep_pack3_iff.mpr (sep_shuf_copy_iff.mpr hmF))))
          hhdrOth hb1 hb2 hbPref htmPref htcPref fun _ =>
          ⟨hk1 ▸ Nat.le_add_left 1 _, by rw [hk1, Nat.add_sub_cancel]; exact hkLeN,
           fun u hu => by
             rw [hk1, Nat.add_sub_cancel] at hu
             rw [getD_of_drop_take_eq htmCp hu (idx_add_lt hbkLeU hu (htm'L.trans htmL))
                   (htmpML ▸ Nat.lt_of_lt_of_le hu hkLeU),
                 getD_of_drop_take_eq htcCp hu (idx_add_lt hbkLeU hu (htc'L.trans htcL))
                   (htmpCL ▸ Nat.lt_of_lt_of_le hu hkLeU)]
             exact htmpV u hu,
           fun ctx => by
             rw [hk1, Nat.add_sub_cancel]
             have hps : polySlice tmon' tcoef' base.toNat k.toNat =
                 polySlice tmpML tmpCL 0 k.toNat := by
               rw [polySlice, polySlice, htmCp, htcCp, List.drop_zero, List.drop_zero]
             have hd := hdenL ctx
             rw [hinEq, List.drop_eq_nil_of_le (List.length_take ▸ Nat.min_le_left _ _),
               gatherTerms, List.map_nil, polyDenB, AddCommMonoid.add_zero] at hd
             exact hps ▸ hd⟩)
    · exact wp_jump_of (hJlp 0#64 0#64 mS
        (exists7_mk hdr0 tmpMon0 tmpCoef0 bnPool0 bnA0 bnB0 bnOut0
          (and9_mk hwmS (fun _ _ _ _ _ _ => rfl) (Nat.le_refl _) hbtopLe rfl
            (Nat.le_refl _) (Nat.zero_le _) (fun _ hu => absurd hu (Nat.not_lt_zero _))
            fun ctx => by
              change polyDenB ctx pool bnPool0 (polySlice tmpMon0 tmpCoef0 0 0) +
                polyDenB ctx pool bnPool0
                  (gatherTerms tmon tcoef base.toNat ((ixS.take n.toNat).drop 0)) = _
              rw [polySlice_zero, polyDenB, List.drop_zero, AddCommMonoid.zero_add,
                polyDenB_perm ctx pool bnPool0 (gatherTerms_perm tmon tcoef base.toNat hperm),
                gatherTerms_range tmon tcoef base.toNat n.toNat (htmL ▸ hbn) (htcL ▸ hbn)
                  (Nat.lt_of_le_of_lt hnU huLt64)])))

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
    change (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ↔
      (_ ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ _)
    have hs : ∀ {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 : Mem 64 → Prop},
        (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12) =
        (A1 ⋆ (A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12)) := by
      intro A1 A2 _ _ _ _ _ _ _ _ _ _
      rw [sep_assoc A1 A2, sep_assoc A1, sep_assoc A1, sep_assoc A1, sep_assoc A1,
        sep_assoc A1, sep_assoc A1, sep_assoc A1, sep_assoc A1, sep_assoc A1]
    have ha {P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 Q R : Prop} (hq : Q ↔ R) :
        (P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ P11 ∧ P12 ∧ P13 ∧ P14 ∧ Q) ↔
        (P1 ∧ (P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ P11 ∧ P12 ∧ P13 ∧ P14) ∧ R) := by
      refine ⟨?_, ?_⟩
      · rintro ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o⟩
        exact ⟨a, ⟨b, c, d, e, f, g, h, i, j, k, l, m, n⟩, hq.mp o⟩
      · rintro ⟨a, ⟨b, c, d, e, f, g, h, i, j, k, l, m, n⟩, o⟩
        exact ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, hq.mpr o⟩
    exact ha (hs ▸ Iff.rfl)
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
    ⟨hg 0 (Or.inl rfl) ▸ e1.1, hg 1 (Or.inr (Or.inl rfl)) ▸ e1.2.1,
     hg 7 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) ▸ e1.2.2.1,
     e1.2.2.2.1, e1.2.2.2.2.1, e1.2.2.2.2.2.1, e1.2.2.2.2.2.2.1,
     hg 3 (Or.inr (Or.inr (Or.inl rfl))) ▸ e1.2.2.2.2.2.2.2.1,
     hg 4 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) ▸ e1.2.2.2.2.2.2.2.2.1,
     fun h hh => by
       rw [hg (256 + h) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Nat.le_add_right 256 h)))))),
         hg (512 + h) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
           (Nat.le_trans (by decide) (Nat.le_add_right 512 h)))))))]
       exact e1.2.2.2.2.2.2.2.2.2.1 h hh,
     fun t ht => by
       rw [hg (768 + t) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
           (Nat.le_trans (by decide) (Nat.le_add_right 768 t))))))),
         hg (1280 + t) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
           (Nat.le_trans (by decide) (Nat.le_add_right 1280 t)))))))]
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
   fun h p ctx hhyps => @h p.1 p.2 ctx hhyps⟩

theorem intRpnKit_stkList_eq (p : Σ' (α : Type), CommRing α) (ctx : Context p.1)
    (hdr : List (BitVec 64)) (st : IntRpnSt) :
    ∀ s, intRpnKit.stkList p ctx hdr st s =
      @intStkList p.1 p.2 ctx hdr st.pool st.tmon st.tcoef st.bnPool s
  | 0 => rfl
  | s + 1 => congrArg (@intStkDen p.1 p.2 ctx hdr st.pool st.tmon st.tcoef st.bnPool s :: ·)
      (intRpnKit_stkList_eq p ctx hdr st s)

theorem int_has_mulSlices {Γ : Env} (hMul : Γ.Has "crp_int_mul_slices" intMulSlicesSpec) :
    Env.Has (fun s => Γ (bv64ToIntSym s)) "crp_bv64_mul_slices" intRpnKit.mulSlicesSpec :=
  fun xs m Q X hs => exists3_elim hs fun hdr st R h =>
    and6_elim h fun hm hwf hideal hab hbb hQ =>
    hMul xs m Q X (exists13_mk hdr st.pool st.tmon st.tcoef st.tmpMon st.tmpCoef st.ix st.ix2
      st.bnPool st.bnA st.bnB st.bnOut R
      ⟨hm, hwf, (intRpnKit_ideal_iff hdr st).mp hideal, hab, hbb,
       fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hpost =>
         hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm' fun hr =>
           and9_map29 (intRpnKit_ideal_iff _ _).mpr (fun h p ctx => @h p.1 p.2 ctx) (hpost hr)⟩)

theorem int_has_opAddSub {Γ : Env} (hAdd : Γ.Has "crp_int_op_addsub" intOpAddSubSpec) :
    Env.Has (fun s => Γ (bv64ToIntSym s)) "crp_bv64_op_addsub" intRpnKit.opAddSubSpec :=
  fun xs m Q X hs => exists3_elim hs fun hdr st R h => and4_elim h fun hm hwf hideal hQ =>
    hAdd xs m Q X (exists13_mk hdr st.pool st.tmon st.tcoef st.tmpMon st.tmpCoef st.ix st.ix2
      st.bnPool st.bnA st.bnB st.bnOut R
      ⟨hm, hwf, (intRpnKit_ideal_iff hdr st).mp hideal,
       fun r hdr' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hpost =>
         hQ r hdr' ⟨st.pool, tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm' fun hr =>
           and8_map38 (intRpnKit_ideal_iff _ _).mpr (fun h p ctx => @h p.1 p.2 ctx) (hpost hr)⟩)

theorem int_has_opNeg {Γ : Env} (hNeg : Γ.Has "crp_int_op_neg" intOpNegSpec) :
    Env.Has (fun s => Γ (bv64ToIntSym s)) "crp_bv64_op_neg" intRpnKit.opNegSpec :=
  fun xs m Q X hs => exists3_elim hs fun hdr st R h => and4_elim h fun hm hwf hideal hQ =>
    hNeg xs m Q X (exists13_mk hdr st.pool st.tmon st.tcoef st.tmpMon st.tmpCoef st.ix st.ix2
      st.bnPool st.bnA st.bnB st.bnOut R
      ⟨hm, hwf, (intRpnKit_ideal_iff hdr st).mp hideal,
       fun r hdr' tm' tc' bp' bo' m' hm' hpost =>
         hQ r hdr'
           ⟨st.pool, tm', tc', st.tmpMon, st.tmpCoef, st.ix, st.ix2, bp', st.bnA, st.bnB, bo'⟩
           m' hm' fun hr =>
           and8_map38 (intRpnKit_ideal_iff _ _).mpr (fun h p ctx => @h p.1 p.2 ctx) (hpost hr)⟩)

theorem int_has_opPow {Γ : Env} (hPow : Γ.Has "crp_int_op_pow" intOpPowSpec) :
    Env.Has (fun s => Γ (bv64ToIntSym s)) "crp_bv64_op_pow" intRpnKit.opPowSpec :=
  fun xs m Q X hs => exists3_elim hs fun hdr st R h => and4_elim h fun hm hwf hideal hQ =>
    hPow xs m Q X (exists13_mk hdr st.pool st.tmon st.tcoef st.tmpMon st.tmpCoef st.ix st.ix2
      st.bnPool st.bnA st.bnB st.bnOut R
      ⟨hm, hwf, (intRpnKit_ideal_iff hdr st).mp hideal,
       fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hpost =>
         hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm' fun hr =>
           and8_map38 (intRpnKit_ideal_iff _ _).mpr (fun h p ctx => @h p.1 p.2 ctx) (hpost hr)⟩)

theorem int_has_powStep {Γ : Env} (hStep : Γ.Has "crp_int_pow_step" intPowStepSpec) :
    Γ.Has "crp_int_pow_step" intRpnKit.powStepSpec :=
  fun xs m Q X hs => exists3_elim hs fun hdr st R h =>
    and7_elim h fun hm hwf hideal hePos hrBnd hcBnd hQ =>
    hStep xs m Q X (exists13_mk hdr st.pool st.tmon st.tcoef st.tmpMon st.tmpCoef st.ix st.ix2
      st.bnPool st.bnA st.bnB st.bnOut R
      ⟨hm, hwf, (intRpnKit_ideal_iff hdr st).mp hideal, hePos, hrBnd, hcBnd,
       fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hpost =>
         hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm' fun hr =>
           and9_map29 (intRpnKit_ideal_iff _ _).mpr (fun h p ctx => @h p.1 p.2 ctx) (hpost hr)⟩)

theorem int_has_evalStep {Γ : Env} (hStep : Γ.Has "crp_int_eval_step" intEvalStepSpec) :
    Env.Has (fun s => Γ (bv64ToIntSym s)) "crp_bv64_eval_step" intRpnKit.evalStepSpec :=
  fun xs m Q X hs => exists3_elim hs fun hdr st R h => and4_elim h fun hm hwf hideal hQ =>
    hStep xs m Q X (exists13_mk hdr st.pool st.tmon st.tcoef st.tmpMon st.tmpCoef st.ix st.ix2
      st.bnPool st.bnA st.bnB st.bnOut R ⟨hm, hwf, (intRpnKit_ideal_iff hdr st).mp hideal,
       fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hpost =>
         hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm' fun hr =>
           and4_map24 (intRpnKit_ideal_iff _ _).mpr (fun hrpn h0 => ⟨(hrpn h0).1, fun p ctx =>
             let _ : CommRing p.1 := p.2
             (intRpnKit_stkList_eq p ctx hdr' _ _).trans ((@(hrpn h0).2 p.1 p.2 ctx).trans
               (congrArg (rpnStepK ctx xs.2.2.1.toNat)
                 (intRpnKit_stkList_eq p ctx hdr st _)).symm)⟩) (hpost hr)⟩)

theorem int_has_evalRpn {Γ : Env} (hEval : Γ.Has "crp_int_eval_rpn" intEvalRpnSpec) :
    Env.Has (fun s => Γ (bv64ToIntSym s)) "crp_bv64_eval_rpn" intRpnKit.evalRpnSpec :=
  fun xs m Q X hs => exists4_elim hs fun hdr st cs R h =>
    and6_elim h fun hm hlen hcs hwf hideal hQ =>
    hEval xs m Q X (exists14_mk hdr st.pool st.tmon st.tcoef st.tmpMon st.tmpCoef st.ix st.ix2
      st.bnPool st.bnA st.bnB st.bnOut cs R
      ⟨hm, hlen, hcs, hwf, (intRpnKit_ideal_iff hdr st).mp hideal,
       fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hpost =>
         hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm' fun hr =>
           and4_map24 (intRpnKit_ideal_iff _ _).mpr (fun hrpn h0 => ⟨(hrpn h0).1, fun p ctx =>
             let _ : CommRing p.1 := p.2
             (intRpnKit_stkList_eq p ctx hdr' _ _).trans ((@(hrpn h0).2 p.1 p.2 ctx).trans
               (congrArg (rpnLoopK ctx xs.2.2.2.1.toNat (wordStream cs))
                 (intRpnKit_stkList_eq p ctx hdr st _)).symm)⟩) (hpost hr)⟩)

end

end LeanQbe.T.Examples.GrindCheckers.CommRing
