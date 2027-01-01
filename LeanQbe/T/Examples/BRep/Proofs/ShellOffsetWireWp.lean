/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.ShellOffset
public import LeanQbe.T.Examples.BRep.Spec.ShellOffset
public import LeanQbe.T.Examples.BRep.Proofs.ShellOffsetMath
public import LeanQbe.T.Examples.BRep.Proofs.ShellOffsetCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.ShellOffsetSurfCsgWp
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
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 2D Wire Miter Offset WP Proofs (`12`–`15`) for `NativeBRepShellOffset`
  (`BRep/Proofs/ShellOffsetWireWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 350` lines):
12. `shoff_wire_check_in_wp`
13. `shoff_wire_pass1_wp`
14. `shoff_wire_pass2_wp`
15. `shoff_offset_2d_wire_miter_wp` (**[EXPORT 3]**)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.ShellOffset
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable Frame, Array, & 128-Bit Arithmetic Helpers -/

private theorem shoff_wireSegs_frame {P R : Mem 64 → Prop} {base : BitVec 64}
    {segs : List ShoffWireSeg2DModel} {m : Mem 64} (hm : (P ⋆ R) m)
    (hRo : ∀ mR, R mR → ShoffWireSegsRoAt base segs mR) : ShoffWireSegsRoAt base segs m := by
  obtain ⟨m1, m2, hu, hdj, hP, hR2⟩ := sep_iff.mp hm
  have hEq : (Eq m2 ⋆ P) m := by
    have h1 : (P ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hP, rfl⟩; fperm h1
  rcases hRo m2 hR2 with ⟨hLen, hAll⟩
  refine ⟨hLen, fun i hi => ?_⟩
  rcases hAll i hi with ⟨a1, a2, a3, a4, a5, a6, l1, l2, l3, l4, l5, l6⟩
  exact ⟨a1, a2, a3, a4, a5, a6, loadVal_frame hEq l1, loadVal_frame hEq l2,
    loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6⟩

private theorem shoff_wireOutHdr_frame {P R : Mem 64 → Prop} {outPtr ptsPtr : BitVec 64}
    {ptsCap : Nat} {m : Mem 64} (hm : (P ⋆ R) m)
    (hRo : ∀ mR, R mR → ShoffWireOutHdrRoAt outPtr ptsPtr ptsCap mR) :
    ShoffWireOutHdrRoAt outPtr ptsPtr ptsCap m := by
  obtain ⟨m1, m2, hu, hdj, hP, hR2⟩ := sep_iff.mp hm
  have hEq : (Eq m2 ⋆ P) m := by
    have h1 : (P ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hP, rfl⟩; fperm h1
  rcases hRo m2 hR2 with ⟨h1, h2, l1, l2⟩
  exact ⟨h1, h2, loadVal_frame hEq l1, loadVal_frame hEq l2⟩

private theorem shoff_wireOutPtAt_to_slots {p : BitVec 64} {pt : ShoffWireOutPtModel} {m : Mem 64}
    (h : ShoffWireOutPtAt p pt m) : ShoffWord64Slots p 4 m := by
  rw [shoff_word64Slots_4_eq]
  rcases h with ⟨_, _, _, _, hC⟩
  have h1 := shoff_w64 (fperm% hC : (cell64 p _ ⋆ _) m)
  have h2 := shoff_w64 (fperm% h1 : (cell64 (p + 8#64) _ ⋆ _) m)
  have h3 := shoff_w64 (fperm% h2 : (cell64 (p + 16#64) _ ⋆ _) m)
  have h4 := shoff_w64 (fperm% h3 : (cell64 (p + 24#64) _ ⋆ _) m)
  fperm h4

private theorem shoff_arrayAt_to_wireSlots :
    ∀ {base : BitVec 64} {xs : List ShoffWireOutPtModel} {m : Mem 64},
      ShoffArrayAt 32 ShoffWireOutPtAt base xs m → ShoffArraySlots 4 base xs.length m
  | _, [], _, h => h
  | _, _ :: _, _, h =>
      shoff_sep_weaken_r (shoff_sep_weaken_l h fun _ h0 => shoff_wireOutPtAt_to_slots h0)
        fun _ h1 => shoff_arrayAt_to_wireSlots h1

private theorem shoff_wirePts_restore {ptsPtr : BitVec 64} {pts : List ShoffWireOutPtModel}
    {i ptsCap : Nat} {R : Mem 64 → Prop} {ml : Mem 64}
    (hiLe : i ≤ pts.length) (hCap : pts.length ≤ ptsCap)
    (hMem : ((ShoffArrayAt 32 ShoffWireOutPtAt ptsPtr (pts.take i) ⋆
              ShoffArraySlots 4 (ptsPtr + BitVec.ofNat 64 (32 * i)) (ptsCap - i)) ⋆ R) ml) :
    (ShoffArraySlots 4 ptsPtr ptsCap ⋆ R) ml := by
  have hLen : (pts.take i).length = i := by rw [List.length_take]; omega
  have h1 : ((ShoffArraySlots 4 ptsPtr i ⋆
              ShoffArraySlots 4 (ptsPtr + BitVec.ofNat 64 (32 * i)) (ptsCap - i)) ⋆ R) ml :=
    shoff_sep_weaken_l hMem fun _ h0 =>
      shoff_sep_weaken_l h0 fun _ hA => by rw [← hLen]; exact shoff_arrayAt_to_wireSlots hA
  have hSp := shoff_arraySlots_split 4 ptsPtr i (ptsCap - i)
  have hEq : i + (ptsCap - i) = ptsCap := by omega
  rw [hEq, show 8 * 4 = 32 from rfl] at hSp
  exact shoff_sep_weaken_l h1 fun _ h0 => by rwa [hSp]

private theorem shoff_arrayAt_split_idx {α : Type} (stride : Nat)
    (P : BitVec 64 → α → Mem 64 → Prop) :
    ∀ (base : BitVec 64) (xs : List α) (i : Nat) (hi : i < xs.length),
      ShoffArrayAt stride P base xs =
        (ShoffArrayAt stride P base (xs.take i) ⋆
         P (base + BitVec.ofNat 64 (stride * i)) (xs[i]'hi) ⋆
         ShoffArrayAt stride P (base + BitVec.ofNat 64 (stride * (i + 1))) (xs.drop (i + 1)))
  | _, [], _, hi => by simp at hi
  | base, x :: xs, 0, _ => by
      simp only [List.take_zero, ShoffArrayAt, Nat.mul_zero, List.getElem_cons_zero,
        Nat.zero_add, Nat.mul_one, List.drop_succ_cons, List.drop_zero]
      have h0 : base + BitVec.ofNat 64 0 = base := by simp
      rw [h0]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | base, x :: xs, i + 1, hi => by
      simp only [List.length_cons] at hi
      simp only [ShoffArrayAt, List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons]
      rw [shoff_arrayAt_split_idx stride P (base + BitVec.ofNat 64 stride) xs i (by omega)]
      rw [← shoff_bv64_stride_succ base stride i, ← shoff_bv64_stride_succ base stride (i + 1)]
      funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem shoff_arrayAt_wirePt_loads {base : BitVec 64} {xs : List ShoffWireOutPtModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ShoffArrayAt 32 ShoffWireOutPtAt base xs ⋆ R) m)
    (i : Nat) (hi : i < xs.length) :
    loadVal m i64 (base + BitVec.ofNat 64 (32 * i)) = some (BitVec.ofInt 64 (xs[i]'hi).xNum) ∧
    loadVal m i64 (base + BitVec.ofNat 64 (32 * i) + 8#64) =
      some (BitVec.ofInt 64 (xs[i]'hi).yNum) := by
  rw [shoff_arrayAt_split_idx 32 ShoffWireOutPtAt base xs i hi] at hm
  obtain ⟨m1, m2, hu, hdj, hPt, _⟩ := sep_iff.mp (by fperm hm :
    (ShoffWireOutPtAt (base + BitVec.ofNat 64 (32 * i)) (xs[i]'hi) ⋆ _) m)
  rcases hPt with ⟨_, _, _, _, hC⟩
  have hFull : ((cell64 (base + BitVec.ofNat 64 (32 * i)) (BitVec.ofInt 64 (xs[i]'hi).xNum) ⋆
      cell64 (base + BitVec.ofNat 64 (32 * i) + 8#64) (BitVec.ofInt 64 (xs[i]'hi).yNum) ⋆
      cell64 (base + BitVec.ofNat 64 (32 * i) + 16#64) (BitVec.ofNat 64 (xs[i]'hi).den) ⋆
      cell64 (base + BitVec.ofNat 64 (32 * i) + 24#64) (BitVec.ofInt 64 (xs[i]'hi).arcR)) ⋆
      Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, rfl⟩
  exact ⟨loadVal_cell64 (fperm% hFull), loadVal_cell64 (fperm% hFull)⟩

private theorem shoff_list_take_succ_w {α : Type} (xs : List α) (i : Nat) (hi : i < xs.length) :
    xs.take (i + 1) = xs.take i ++ [xs[i]'hi] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ i =>
          simp only [List.length_cons] at hi
          simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
          congr 1; exact ih i (by omega)

private theorem shoff_list_drop_eq_cons {α : Type} (xs : List α) (i : Nat) (hi : i < xs.length) :
    xs.drop i = (xs[i]'hi) :: xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ i =>
          simp only [List.length_cons] at hi
          simp only [List.drop_succ_cons, List.getElem_cons_succ]
          exact ih i (by omega)

private theorem shoff_mul128_decomp {a b : Int} (ha : -(2 ^ 40 : Int) ≤ a ∧ a ≤ 2 ^ 40)
    (hb : -(2 ^ 40 : Int) ≤ b ∧ b ≤ 2 ^ 40) :
    vkabMul128Hi a b * (2 ^ 64 : Int) + ((BitVec.ofInt 64 (a * b)).toNat : Int) = a * b ∧
    -(2 ^ 20 : Int) ≤ vkabMul128Hi a b ∧ vkabMul128Hi a b ≤ 2 ^ 20 := by
  unfold vkabMul128Hi
  have hp := shoff_in_range_prod (A := 2 ^ 40) (B := 2 ^ 40) ha hb
  have hMod : ((BitVec.ofInt 64 (a * b)).toNat : Int) = (a * b).emod (2 ^ 64) := by
    rw [BitVec.toNat_ofInt]
    have hNn : 0 ≤ (a * b) % (2 ^ 64 : Int) := Int.emod_nonneg _ (by decide)
    exact Int.toNat_of_nonneg hNn
  rw [hMod]
  have hEd : (a * b) / (2 ^ 64 : Int) * (2 ^ 64 : Int) + (a * b) % (2 ^ 64 : Int) = a * b := by
    omega
  change (a * b) / (2 ^ 64 : Int) * (2 ^ 64 : Int) + (a * b) % (2 ^ 64 : Int) = a * b ∧
    -(2 ^ 20 : Int) ≤ (a * b) / (2 ^ 64 : Int) ∧ (a * b) / (2 ^ 64 : Int) ≤ 2 ^ 20
  omega

private theorem shoff_i128_add_mul {alo : BitVec 64} {ahi : BitVec 64} {acc a b : Int}
    (hEq : ahi.toInt * (2 ^ 64 : Int) + (alo.toNat : Int) = acc)
    (hAcc : -(2 ^ 90 : Int) ≤ acc ∧ acc ≤ 2 ^ 90)
    (ha : -(2 ^ 40 : Int) ≤ a ∧ a ≤ 2 ^ 40) (hb : -(2 ^ 40 : Int) ≤ b ∧ b ≤ 2 ^ 40) :
    let p1 := BitVec.ofInt 64 a * BitVec.ofInt 64 b
    let h1 := BitVec.ofInt 64 (vkabMul128Hi a b)
    let nlo := alo + p1
    let carry : BitVec 64 := if nlo.toNat < alo.toNat then 1#64 else 0#64
    let nahi := ahi + h1 + carry
    nahi.toInt * (2 ^ 64 : Int) + (nlo.toNat : Int) = acc + a * b := by
  dsimp only
  have ⟨hDec, hHi1, hHi2⟩ := shoff_mul128_decomp ha hb
  have hp1 : BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
    shoff_bv64_ofInt_mul a b
  rw [hp1]
  have hAhiB : -(2 ^ 30 : Int) ≤ ahi.toInt ∧ ahi.toInt ≤ 2 ^ 30 := by
    have := alo.isLt; omega
  have hH1 : (BitVec.ofInt 64 (vkabMul128Hi a b)).toInt = vkabMul128Hi a b :=
    shoff_bv64_ofInt_toInt (by unfold vkabInI64; omega)
  have hNlo : (alo + BitVec.ofInt 64 (a * b)).toNat =
      (alo.toNat + (BitVec.ofInt 64 (a * b)).toNat) % 2 ^ 64 := BitVec.toNat_add _ _
  have hLt1 := alo.isLt; have hLt2 := (BitVec.ofInt 64 (a * b)).isLt
  by_cases hOv : alo.toNat + (BitVec.ofInt 64 (a * b)).toNat < 2 ^ 64
  · have hNloEq : (alo + BitVec.ofInt 64 (a * b)).toNat =
        alo.toNat + (BitVec.ofInt 64 (a * b)).toNat := by rw [hNlo, Nat.mod_eq_of_lt hOv]
    have hNotLt : ¬ (alo + BitVec.ofInt 64 (a * b)).toNat < alo.toNat := by omega
    rw [ite_eq_right hNotLt]
    have hSumIn : vkabInI64 (ahi.toInt + vkabMul128Hi a b + 0) := by unfold vkabInI64; omega
    have hNahi : (ahi + BitVec.ofInt 64 (vkabMul128Hi a b) + 0#64).toInt =
        ahi.toInt + vkabMul128Hi a b := by
      have h1 : ahi + BitVec.ofInt 64 (vkabMul128Hi a b) + 0#64 =
          BitVec.ofInt 64 (ahi.toInt + vkabMul128Hi a b + 0) := by
        rw [← shoff_bv64_ofInt_add, ← shoff_bv64_ofInt_add, BitVec.ofInt_toInt]; rfl
      rw [h1, shoff_bv64_ofInt_toInt hSumIn]; omega
    rw [hNahi, hNloEq]; omega
  · have hGe : 2 ^ 64 ≤ alo.toNat + (BitVec.ofInt 64 (a * b)).toNat := by omega
    have hNloEq : (alo + BitVec.ofInt 64 (a * b)).toNat =
        alo.toNat + (BitVec.ofInt 64 (a * b)).toNat - 2 ^ 64 := by
      rw [hNlo, Nat.mod_eq_sub_mod hGe, Nat.mod_eq_of_lt (by omega)]
    have hIsLt : (alo + BitVec.ofInt 64 (a * b)).toNat < alo.toNat := by omega
    rw [ite_eq_left hIsLt]
    have hSumIn : vkabInI64 (ahi.toInt + vkabMul128Hi a b + 1) := by unfold vkabInI64; omega
    have hNahi : (ahi + BitVec.ofInt 64 (vkabMul128Hi a b) + 1#64).toInt =
        ahi.toInt + vkabMul128Hi a b + 1 := by
      have h1 : ahi + BitVec.ofInt 64 (vkabMul128Hi a b) + 1#64 =
          BitVec.ofInt 64 (ahi.toInt + vkabMul128Hi a b + 1) := by
        rw [← shoff_bv64_ofInt_add, ← shoff_bv64_ofInt_add, BitVec.ofInt_toInt]; rfl
      rw [h1, shoff_bv64_ofInt_toInt hSumIn]
    rw [hNahi, hNloEq]; omega

private theorem shoff_i128_sub_mul {alo : BitVec 64} {ahi : BitVec 64} {acc a b : Int}
    (hEq : ahi.toInt * (2 ^ 64 : Int) + (alo.toNat : Int) = acc)
    (hAcc : -(2 ^ 90 : Int) ≤ acc ∧ acc ≤ 2 ^ 90)
    (ha : -(2 ^ 40 : Int) ≤ a ∧ a ≤ 2 ^ 40) (hb : -(2 ^ 40 : Int) ≤ b ∧ b ≤ 2 ^ 40) :
    let p2 := BitVec.ofInt 64 a * BitVec.ofInt 64 b
    let h2 := BitVec.ofInt 64 (vkabMul128Hi a b)
    let borrow : BitVec 64 := if alo.toNat < p2.toNat then 1#64 else 0#64
    let nlo := alo - p2
    let nahi := ahi - h2 - borrow
    nahi.toInt * (2 ^ 64 : Int) + (nlo.toNat : Int) = acc - a * b := by
  dsimp only
  have ⟨hDec, hHi1, hHi2⟩ := shoff_mul128_decomp ha hb
  have hp2 : BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
    shoff_bv64_ofInt_mul a b
  rw [hp2]
  have hAhiB : -(2 ^ 30 : Int) ≤ ahi.toInt ∧ ahi.toInt ≤ 2 ^ 30 := by
    have := alo.isLt; omega
  have hNlo : (alo - BitVec.ofInt 64 (a * b)).toNat =
      (2 ^ 64 - (BitVec.ofInt 64 (a * b)).toNat + alo.toNat) % 2 ^ 64 := BitVec.toNat_sub _ _
  have hLt1 := alo.isLt; have hLt2 := (BitVec.ofInt 64 (a * b)).isLt
  by_cases hBor : alo.toNat < (BitVec.ofInt 64 (a * b)).toNat
  · rw [ite_eq_left hBor]
    have hNloEq : (alo - BitVec.ofInt 64 (a * b)).toNat =
        2 ^ 64 + alo.toNat - (BitVec.ofInt 64 (a * b)).toNat := by
      rw [hNlo, Nat.mod_eq_of_lt (by omega)]; omega
    have hSubIn : vkabInI64 (ahi.toInt - vkabMul128Hi a b - 1) := by unfold vkabInI64; omega
    have hNahi : (ahi - BitVec.ofInt 64 (vkabMul128Hi a b) - 1#64).toInt =
        ahi.toInt - vkabMul128Hi a b - 1 := by
      have h1 : ahi - BitVec.ofInt 64 (vkabMul128Hi a b) - 1#64 =
          BitVec.ofInt 64 (ahi.toInt - vkabMul128Hi a b - 1) := by
        rw [← shoff_bv64_ofInt_sub, ← shoff_bv64_ofInt_sub, BitVec.ofInt_toInt]; rfl
      rw [h1, shoff_bv64_ofInt_toInt hSubIn]
    rw [hNahi, hNloEq]; omega
  · rw [ite_eq_right hBor]
    have hNloEq : (alo - BitVec.ofInt 64 (a * b)).toNat =
        alo.toNat - (BitVec.ofInt 64 (a * b)).toNat := by
      have hGe : 2 ^ 64 ≤ 2 ^ 64 - (BitVec.ofInt 64 (a * b)).toNat + alo.toNat := by omega
      rw [hNlo, Nat.mod_eq_sub_mod hGe, Nat.mod_eq_of_lt (by omega)]; omega
    have hSubIn : vkabInI64 (ahi.toInt - vkabMul128Hi a b - 0) := by unfold vkabInI64; omega
    have hNahi : (ahi - BitVec.ofInt 64 (vkabMul128Hi a b) - 0#64).toInt =
        ahi.toInt - vkabMul128Hi a b := by
      have h1 : ahi - BitVec.ofInt 64 (vkabMul128Hi a b) - 0#64 =
          BitVec.ofInt 64 (ahi.toInt - vkabMul128Hi a b - 0) := by
        rw [← shoff_bv64_ofInt_sub, ← shoff_bv64_ofInt_sub, BitVec.ofInt_toInt]; rfl
      rw [h1, shoff_bv64_ofInt_toInt hSubIn]; omega
    rw [hNahi, hNloEq]; omega

/-! ## 2. Helper 12 WP Proof: `brep_shoff_wire_check_in` -/

private theorem shoff_step_bound {n : Nat} {a t C : Int}
    (hLo : -(n : Int) * C ≤ a) (hHi : a ≤ (n : Int) * C) (htLo : -C ≤ t) (htHi : t ≤ C) :
    -((n + 1 : Nat) : Int) * C ≤ a + t ∧ a + t ≤ ((n + 1 : Nat) : Int) * C := by
  have h1 : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
  rw [h1]
  have hL : -((n : Int) + 1) * C = -(n : Int) * C - C := by
    rw [Int.neg_add, Int.add_mul, Int.neg_mul, Int.neg_mul, Int.one_mul]; omega
  have hU : ((n : Int) + 1) * C = (n : Int) * C + C := by
    rw [Int.add_mul, Int.one_mul]
  omega

private theorem shoff_wire_bv_succ {k : Nat} (hk : k ≤ 256) :
    BitVec.ofNat 64 k + (1 : BitVec 64) = BitVec.ofNat 64 (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, shoff_bv64_ofNat_toNat (by omega),
      shoff_bv64_ofNat_toNat (by omega), show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]

private theorem shoff_wire_unit_iff {si : ShoffWireSeg2DModel}
    (hnxB : -1024 ≤ si.nx ∧ si.nx ≤ 1024) (hnyB : -1024 ≤ si.ny ∧ si.ny ≤ 1024)
    (hns2 : si.nScale ≤ 1024) :
    BitVec.ofInt 64 si.nx * BitVec.ofInt 64 si.nx +
      BitVec.ofInt 64 si.ny * BitVec.ofInt 64 si.ny =
      BitVec.ofNat 64 si.nScale * BitVec.ofNat 64 si.nScale ↔
    si.nx * si.nx + si.ny * si.ny = (si.nScale : Int) * (si.nScale : Int) := by
  rw [← shoff_bv64_ofInt_ofNat si.nScale]
  simp only [shoff_bv64_ofInt_mul, shoff_bv64_ofInt_add]
  have p1 := shoff_in_range_prod (A := 1024) (B := 1024) hnxB hnxB
  have p2 := shoff_in_range_prod (A := 1024) (B := 1024) hnyB hnyB
  have p3 := shoff_in_range_prod (A := 1024) (B := 1024)
    (a := (si.nScale : Int)) (b := (si.nScale : Int)) (by omega) (by omega)
  exact shoff_bv64_ofInt_eq_iff (by unfold vkabInI64; omega) (by unfold vkabInI64; omega)

private theorem shoff_wire_dot_cross_bvs {si sj : ShoffWireSeg2DModel}
    (hvxB : -16384 ≤ si.vx ∧ si.vx ≤ 16384) (hvyB : -16384 ≤ si.vy ∧ si.vy ≤ 16384)
    (hnxB : -1024 ≤ si.nx ∧ si.nx ≤ 1024) (hnyB : -1024 ≤ si.ny ∧ si.ny ≤ 1024)
    (hxJ : -16384 ≤ sj.vx ∧ sj.vx ≤ 16384) (hyJ : -16384 ≤ sj.vy ∧ sj.vy ≤ 16384) :
    ((BitVec.ofInt 64 sj.vx - BitVec.ofInt 64 si.vx) * BitVec.ofInt 64 si.nx +
      (BitVec.ofInt 64 sj.vy - BitVec.ofInt 64 si.vy) * BitVec.ofInt 64 si.ny =
      (0 : BitVec 64) ↔
      (sj.vx - si.vx) * si.nx + (sj.vy - si.vy) * si.ny = 0) ∧
    vkabInI64 (si.nx * (sj.vy - si.vy) - si.ny * (sj.vx - si.vx)) ∧
    BitVec.ofInt 64 si.nx * (BitVec.ofInt 64 sj.vy - BitVec.ofInt 64 si.vy) -
      BitVec.ofInt 64 si.ny * (BitVec.ofInt 64 sj.vx - BitVec.ofInt 64 si.vx) =
      BitVec.ofInt 64 (si.nx * (sj.vy - si.vy) - si.ny * (sj.vx - si.vx)) := by
  have p1 := shoff_in_range_prod (A := 32768) (B := 1024)
    (a := sj.vx - si.vx) (b := si.nx) (by omega) hnxB
  have p2 := shoff_in_range_prod (A := 32768) (B := 1024)
    (a := sj.vy - si.vy) (b := si.ny) (by omega) hnyB
  have p3 := shoff_in_range_prod (A := 1024) (B := 32768)
    (a := si.nx) (b := sj.vy - si.vy) hnxB (by omega)
  have p4 := shoff_in_range_prod (A := 1024) (B := 32768)
    (a := si.ny) (b := sj.vx - si.vx) hnyB (by omega)
  refine ⟨?_, by unfold vkabInI64; omega,
    by simp only [shoff_bv64_ofInt_sub, shoff_bv64_ofInt_mul]⟩
  rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl]
  simp only [shoff_bv64_ofInt_sub, shoff_bv64_ofInt_mul, shoff_bv64_ofInt_add]
  exact shoff_bv64_ofInt_eq_iff (by unfold vkabInI64; omega) (by unfold vkabInI64; decide)

/-- 12. `brep_shoff_wire_check_in`: exact input validator & positive CCW area WP proof. -/
public theorem shoff_wire_check_in_wp (Γ : Env)
    (hSdiv : Γ.Has "brep_shoff_sdiv_pos" shoffSDivPosSpec) :
    ∀ xs m Q X, shoffWireCheckInSpec xs m Q X →
      Func.wp Γ brep_shoff_wire_check_in.body xs m Q X := by
  dsimp only [brep_shoff_wire_check_in, shoffWireCheckInSpec]
  rintro ⟨segsPtr, nSegs, tNum, tDen, ⟨⟩⟩ m Q X ⟨segs, hnEq, hRo, hQ⟩
  have hHold : ShoffHoldPost (∀ rc,
      (rc = 1#64 ↔ ShoffWireInputValid segs tNum.toInt tDen.toNat) →
      (rc ≠ 1#64 → rc = 3#64) → Q (rc, ()) m) := ⟨hQ⟩
  clear hQ
  have hF3 : ShoffHoldPost (¬ ShoffWireInputValid segs tNum.toInt tDen.toNat → Q (3#64, ()) m) :=
    ⟨fun hN => hHold.val 3#64 (shoff_fail3_iff hN) (fun _ => rfl)⟩
  have htNIn : vkabInI64 tNum.toInt := ⟨tNum.le_toInt, tNum.toInt_lt⟩
  have htNEq : BitVec.ofInt 64 tNum.toInt = tNum := BitVec.ofInt_toInt
  have htDEq : BitVec.ofNat 64 tDen.toNat = tDen := BitVec.eq_of_toNat_eq (by simp)
  dsimp only [Func.wp, brep_shoff_wire_check_in_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        rw [hnEq, show BitVec.toNat (3 : BitVec 64) = 3 from rfl] at hc
        exact hF3.val fun h => by have := h.1; omega
    · ftactic =>
        rw [hnEq, show BitVec.toNat (256 : BitVec 64) = 256 from rfl] at hc
        exact hF3.val fun h => by have := h.2.1; unfold shoffMaxWireSegs at this; omega
    · ftactic =>
        rw [← htNEq] at hc
        exact hF3.val fun h => shoff_bv64_shift_fail htNIn (B := 16384) (by decide) hc h.2.2.1
    · ftactic =>
        have h0 : tDen.toNat = 0 := congrArg BitVec.toNat hc
        exact hF3.val fun h => by have := h.2.2.2.1; omega
    · ftactic =>
        rw [show BitVec.toNat (1024 : BitVec 64) = 1024 from rfl] at hc
        exact hF3.val fun h => by have := h.2.2.2.2.1; unfold vkabFrameScaleMax at this; omega
    ftactic =>
      rename_i hN3C hN256C htNC htDNe0
      rw [hnEq, show BitVec.toNat (3 : BitVec 64) = 3 from rfl] at hN3C
      rw [hnEq, show BitVec.toNat (256 : BitVec 64) = 256 from rfl] at hN256C
      have hn3 : 3 ≤ segs.length := by omega
      have hn256 : segs.length ≤ 256 := by omega
      rw [← htNEq] at htNC
      have htNB : vkabInCoord tNum.toInt := shoff_bv64_shift_ok htNIn (B := 16384) (by decide) htNC
      have htD1 : 1 ≤ tDen.toNat := by
        have h0 : tDen.toNat ≠ 0 := fun h0 => htDNe0 (BitVec.eq_of_toNat_eq h0); omega
      have htD2 : tDen.toNat ≤ 1024 := by
        rw [show BitVec.toNat (1024 : BitVec 64) = 1024 from rfl] at hc; omega
      clear hN3C hN256C htNC htDNe0 hc
      floop_inv
        (inv := fun (areaBv, iBv, ()) ml =>
          ∃ (i : Nat) (hiLe : i ≤ segs.length) (acc : Int),
            ml = m ∧ iBv = BitVec.ofNat 64 i ∧ areaBv = BitVec.ofInt 64 acc ∧
            -(i : Int) * (2 * 16384 * 16384) ≤ acc ∧ acc ≤ (i : Int) * (2 * 16384 * 16384) ∧
            shoffWireInArea2Aux segs (segs.length - i) acc = shoffWireInArea2 segs ∧
            ∀ (k : Nat) (hk : k < i),
              let s := segs[k]'(Nat.lt_of_lt_of_le hk hiLe)
              let nxt := segs.getD (if k + 1 < segs.length then k + 1 else 0) default
              let dx := nxt.vx - s.vx
              let dy := nxt.vy - s.vy
              vkabInCoord s.vx ∧ vkabInCoord s.vy ∧
              vkabInFrame s.nx ∧ vkabInFrame s.ny ∧
              1 ≤ s.nScale ∧ s.nScale ≤ vkabFrameScaleMax ∧
              s.nx * s.nx + s.ny * s.ny = (s.nScale : Int) * (s.nScale : Int) ∧
              dx * s.nx + dy * s.ny = 0 ∧
              0 < s.nx * dy - s.ny * dx ∧
              0 ≤ s.arcR ∧ s.arcR ≤ vkabCoordBound ∧
              (0 < s.arcR →
                let dt := shoffSDivPos tNum.toInt tDen.toNat
                dt * (tDen.toNat : Int) = tNum.toInt ∧ 0 < s.arcR + dt ∧
                s.arcR + dt ≤ vkabCoordBound))
        (μ := fun (_, iBv, ()) => segs.length - iBv.toNat)
      · fjump
        refine ⟨0, Nat.zero_le _, 0, rfl, rfl, rfl, by omega, by omega,
          by simp [shoffWireInArea2], fun _ hk => by omega⟩
      rename_i ml hIH i hiLe acc hml hEqI hEqA hAccLo hAccHi hAreaEq hPrev
      subst hml; subst hEqI; subst hEqA
      have hAccIn : vkabInI64 acc := by unfold vkabInI64; omega
      sym =>
        fsteps_nogrp
        · -- Body: `i < segs.length`
          ftactic =>
            rw [Nat.mod_eq_of_lt (by omega), hnEq] at hc
            have hiLt : i < segs.length := hc; clear hc
            let j := if i + 1 < segs.length then i + 1 else 0
            have hjLt : j < segs.length := by dsimp only [j]; split <;> omega
            apply wp_join_group (ts := [i64])
              (P := fun (v, ()) m2 => ml = m2 ∧ v = BitVec.ofNat 64 j)
            · rintro _Jj ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
              let si := segs[i]'hiLt
              let sj := segs[j]'hjLt
              have hSiRo := hRo.2 i hiLt
              have hSjRo := hRo.2 j hjLt
              have hi48 : BitVec.ofNat 64 i * (48 : BitVec 64) = BitVec.ofNat 64 (48 * i) :=
                shoff_bv64_mul_stride_eq (by omega) (by decide)
              have hj48 : BitVec.ofNat 64 j * (48 : BitVec 64) = BitVec.ofNat 64 (48 * j) :=
                shoff_bv64_mul_stride_eq (by omega) (by decide)
              have hGetSj : segs.getD j default = sj := by
                simp only [List.getD, List.getElem?_eq_getElem hjLt, Option.getD_some, sj]
              have hGetSi : segs.getD i default = si := by
                simp only [List.getD, List.getElem?_eq_getElem hiLt, Option.getD_some, si]
              rcases hSiRo with ⟨hvxI, hvyI, hnxI, hnyI, hnsLt, harI, lvx, lvy, lnx, lny, lns, lar⟩
              rcases hSjRo with ⟨hvxjI, hvyjI, _, _, _, _, lvxj, lvyj, _, _, _, _⟩
              sym =>
                fsteps_nogrp
                ftactic =>
                  rw [hi48, hj48]
                  apply shoff_wp_load64 lvx
                  sym =>
                    fsteps_nogrp; ftactic => apply shoff_wp_load64 lvy
                    fsteps_nogrp; ftactic => apply shoff_wp_load64 lnx
                    fsteps_nogrp; ftactic => apply shoff_wp_load64 lny
                    fsteps_nogrp; ftactic => apply shoff_wp_load64 lns
                    fsteps_nogrp; ftactic => apply shoff_wp_load64 lar
                    fsteps_nogrp
                    · ftactic =>
                        exact hF3.val fun h =>
                          shoff_bv64_shift_fail hvxI (B := 16384) (by decide) hc
                            (h.2.2.2.2.2.2 i hiLt).1
                    · ftactic =>
                        exact hF3.val fun h =>
                          shoff_bv64_shift_fail hvyI (B := 16384) (by decide) hc
                            (h.2.2.2.2.2.2 i hiLt).2.1
                    · ftactic =>
                        exact hF3.val fun h =>
                          shoff_bv64_shift_fail hnxI (B := 1024) (by decide) hc
                            (h.2.2.2.2.2.2 i hiLt).2.2.1
                    · ftactic =>
                        exact hF3.val fun h =>
                          shoff_bv64_shift_fail hnyI (B := 1024) (by decide) hc
                            (h.2.2.2.2.2.2 i hiLt).2.2.2.1
                    · ftactic =>
                        have h0 : si.nScale = 0 := by
                          have := congrArg BitVec.toNat hc
                          rw [shoff_bv64_ofNat_toNat hnsLt] at this; exact this
                        exact hF3.val fun h => by
                          have := (h.2.2.2.2.2.2 i hiLt).2.2.2.2.1; dsimp only [si] at h0; omega
                    · ftactic =>
                        rw [Nat.mod_eq_of_lt hnsLt,
                            show BitVec.toNat (1024 : BitVec 64) = 1024 from rfl] at hc
                        exact hF3.val fun h => by
                          have := (h.2.2.2.2.2.2 i hiLt).2.2.2.2.2.1
                          unfold vkabFrameScaleMax at this; omega
                    · ftactic =>
                        rename_i bvx bvy bnx bny hns0 hns2C
                        have hvxB := shoff_bv64_shift_ok hvxI (B := 16384) (by decide) bvx
                        have hvyB := shoff_bv64_shift_ok hvyI (B := 16384) (by decide) bvy
                        have hnxB := shoff_bv64_shift_ok hnxI (B := 1024) (by decide) bnx
                        have hnyB := shoff_bv64_shift_ok hnyI (B := 1024) (by decide) bny
                        have hns1 : 1 ≤ si.nScale := by
                          have h0 : si.nScale ≠ 0 := fun h0 => hns0 (by
                            apply BitVec.eq_of_toNat_eq
                            rw [shoff_bv64_ofNat_toNat hnsLt]; exact h0)
                          omega
                        have hns2 : si.nScale ≤ 1024 := by
                          rw [Nat.mod_eq_of_lt hnsLt,
                              show BitVec.toNat (1024 : BitVec 64) = 1024 from rfl] at hns2C
                          dsimp only [si]; omega
                        have hUnitIff := shoff_wire_unit_iff hnxB hnyB hns2
                        exact hF3.val fun h =>
                          (mt hUnitIff.mpr hc) (h.2.2.2.2.2.2 i hiLt).2.2.2.2.2.2.1
                    ftactic =>
                      rename_i bvx bvy bnx bny hns0 hns2C
                      have hvxB := shoff_bv64_shift_ok hvxI (B := 16384) (by decide) bvx
                      have hvyB := shoff_bv64_shift_ok hvyI (B := 16384) (by decide) bvy
                      have hnxB := shoff_bv64_shift_ok hnxI (B := 1024) (by decide) bnx
                      have hnyB := shoff_bv64_shift_ok hnyI (B := 1024) (by decide) bny
                      have hns1 : 1 ≤ si.nScale := by
                        have h0 : si.nScale ≠ 0 := fun h0 => hns0 (by
                          apply BitVec.eq_of_toNat_eq; rw [shoff_bv64_ofNat_toNat hnsLt]; exact h0)
                        omega
                      have hns2 : si.nScale ≤ 1024 := by
                        rw [Nat.mod_eq_of_lt hnsLt,
                            show BitVec.toNat (1024 : BitVec 64) = 1024 from rfl] at hns2C
                        dsimp only [si]; omega
                      have hUnit := (shoff_wire_unit_iff hnxB hnyB hns2).mp hc
                      clear bvx bvy bnx bny hns0 hns2C hc
                      sym =>
                        fsteps_nogrp; ftactic => apply shoff_wp_load64 lvxj
                        fsteps_nogrp; ftactic => apply shoff_wp_load64 lvyj
                        fsteps_nogrp
                        · ftactic =>
                            exact hF3.val fun h =>
                              shoff_bv64_shift_fail hvxjI (B := 16384) (by decide) hc
                                (h.2.2.2.2.2.2 j hjLt).1
                        · ftactic =>
                            exact hF3.val fun h =>
                              shoff_bv64_shift_fail hvyjI (B := 16384) (by decide) hc
                                (h.2.2.2.2.2.2 j hjLt).2.1
                        · ftactic =>
                            rename_i bvxj bvyj
                            have hvxjB := shoff_bv64_shift_ok hvxjI (B := 16384) (by decide) bvxj
                            have hvyjB := shoff_bv64_shift_ok hvyjI (B := 16384) (by decide) bvyj
                            have hDotEq :=
                              (shoff_wire_dot_cross_bvs hvxB hvyB hnxB hnyB hvxjB hvyjB).1
                            exact hF3.val fun h => by
                              have hS := (h.2.2.2.2.2.2 i hiLt).2.2.2.2.2.2.2.1
                              rw [hGetSj] at hS; exact (mt hDotEq.mpr hc) hS
                        · ftactic =>
                            rename_i bvxj bvyj _
                            have hvxjB := shoff_bv64_shift_ok hvxjI (B := 16384) (by decide) bvxj
                            have hvyjB := shoff_bv64_shift_ok hvyjI (B := 16384) (by decide) bvyj
                            have ⟨_, hCrossIn, hCrossBv⟩ :=
                              shoff_wire_dot_cross_bvs hvxB hvyB hnxB hnyB hvxjB hvyjB
                            rw [hCrossBv, BitVec.sle_eq_decide,
                                shoff_bv64_ofInt_toInt hCrossIn] at hc
                            exact hF3.val fun h => by
                              have hS := (h.2.2.2.2.2.2 i hiLt).2.2.2.2.2.2.2.2.1
                              rw [hGetSj] at hS
                              have hLe : si.nx * (sj.vy - si.vy) -
                                  si.ny * (sj.vx - si.vx) ≤ 0 := by simpa using hc
                              dsimp only [si, sj] at hLe hS; omega
                        · ftactic =>
                            rw [BitVec.slt_eq_decide, shoff_bv64_ofInt_toInt harI] at hc
                            exact hF3.val fun h => by
                              have hLt : si.arcR < 0 := by simpa using hc
                              have := (h.2.2.2.2.2.2 i hiLt).2.2.2.2.2.2.2.2.2.1
                              dsimp only [si] at hLt; omega
                        · ftactic =>
                            rw [BitVec.slt_eq_decide, shoff_bv64_ofInt_toInt harI] at hc
                            exact hF3.val fun h => by
                              have hGt : 16384 < si.arcR := by simpa using hc
                              have := (h.2.2.2.2.2.2 i hiLt).2.2.2.2.2.2.2.2.2.2.1
                              unfold vkabCoordBound at this; dsimp only [si] at hGt; omega
                        ftactic =>
                          rename_i bvxj bvyj hDotC hCrossC har0C
                          have hvxjB := shoff_bv64_shift_ok hvxjI (B := 16384) (by decide) bvxj
                          have hvyjB := shoff_bv64_shift_ok hvyjI (B := 16384) (by decide) bvyj
                          have ⟨hDotEq, hCrossIn, hCrossBv⟩ :=
                            shoff_wire_dot_cross_bvs hvxB hvyB hnxB hnyB hvxjB hvyjB
                          have hDot := hDotEq.mp hDotC
                          rw [hCrossBv, BitVec.sle_eq_decide,
                              shoff_bv64_ofInt_toInt hCrossIn] at hCrossC
                          have hCross : 0 < si.nx * (sj.vy - si.vy) - si.ny * (sj.vx - si.vx) := by
                            simp at hCrossC; dsimp only [si, sj] at hCrossC ⊢; omega
                          rw [BitVec.slt_eq_decide, shoff_bv64_ofInt_toInt harI] at har0C
                          have har0 : 0 ≤ si.arcR := by simp at har0C; omega
                          rw [BitVec.slt_eq_decide, shoff_bv64_ofInt_toInt harI] at hc
                          have harLe : si.arcR ≤ 16384 := by simp at hc; omega
                          clear bvxj bvyj hDotC hCrossC har0C hc hCrossIn hDotEq hCrossBv
                            lvx lvy lnx lny lns lar lvxj lvyj hvxI hvyI hnxI hnyI hnsLt hvxjI hvyjI
                            hi48 hj48 hAccIn hRo
                          let ArcOk : Prop := 0 < si.arcR →
                            let dt := shoffSDivPos tNum.toInt tDen.toNat
                            dt * (tDen.toNat : Int) = tNum.toInt ∧ 0 < si.arcR + dt ∧
                            si.arcR + dt ≤ vkabCoordBound
                          apply wp_join_group (ts := []) (P := fun () m2 => ml = m2 ∧ ArcOk)
                          · rintro _Jarc ⟨⟩ _ ⟨rfl, hArcOk⟩
                            have hNextI := shoff_wire_bv_succ (k := i) (by omega)
                            let acc' := acc + (si.vx * sj.vy - sj.vx * si.vy)
                            have hTermB : -(2 * 16384 * 16384 : Int) ≤
                                si.vx * sj.vy - sj.vx * si.vy ∧
                                si.vx * sj.vy - sj.vx * si.vy ≤ 2 * 16384 * 16384 := by
                              have p1 := shoff_in_range_prod (A := 16384) (B := 16384) hvxB hvyjB
                              have p2 := shoff_in_range_prod (A := 16384) (B := 16384) hvxjB hvyB
                              dsimp only [si, sj] at p1 p2 ⊢; omega
                            have hNextA : BitVec.ofInt 64 acc +
                                (BitVec.ofInt 64 si.vx * BitVec.ofInt 64 sj.vy -
                                 BitVec.ofInt 64 sj.vx * BitVec.ofInt 64 si.vy) =
                                BitVec.ofInt 64 acc' := by
                              simp only [shoff_bv64_ofInt_mul, shoff_bv64_ofInt_sub,
                                shoff_bv64_ofInt_add, acc']
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  rw [hNextI, shoff_bv64_ofNat_toNat (by omega),
                                      shoff_bv64_ofNat_toNat (by omega)]; omega
                              ftactic =>
                                rw [hNextI, hNextA]
                                have hBnd' := shoff_step_bound hAccLo hAccHi hTermB.1 hTermB.2
                                refine ⟨i + 1, by omega, acc', rfl, rfl, rfl, hBnd'.1, hBnd'.2,
                                  ?_, fun k hk => ?_⟩
                                · have hSub :
                                      segs.length - i = (segs.length - (i + 1)) + 1 := by omega
                                  rw [hSub] at hAreaEq
                                  dsimp only [shoffWireInArea2Aux] at hAreaEq
                                  have hIdx :
                                      segs.length - (segs.length - (i + 1) + 1) = i := by omega
                                  rw [hIdx, hGetSi, hGetSj] at hAreaEq
                                  exact hAreaEq
                                · by_cases hki : k < i
                                  · exact hPrev k hki
                                  · have hke : k = i := by omega
                                    subst hke
                                    rw [hGetSj]
                                    exact ⟨hvxB, hvyB, hnxB, hnyB, hns1, hns2,
                                      hUnit, hDot, hCross, har0, harLe, hArcOk⟩
                          · intro _Jarc _hJarc
                            clear hPrev hAreaEq hAccLo hAccHi hDot hCross hUnit
                              hvxB hvyB hnxB hnyB hvxjB hvyjB hns1 hns2 hIH hHold hGetSi hGetSj
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  rw [BitVec.slt_eq_decide, shoff_bv64_ofInt_toInt harI] at hc
                                  have harPos : 0 < si.arcR := by simpa using hc
                                  clear hc
                                  apply wp_call_of_spec; apply hSdiv
                                  dsimp only [vals, Arg.val, shoffSDivPosSpec]
                                  refine ⟨by unfold vkabInCoord vkabCoordBound at htNB; omega,
                                    by unfold vkabInCoord vkabCoordBound at htNB; omega, htD1, ?_⟩
                                  let dt := shoffSDivPos tNum.toInt tDen.toNat
                                  have hdtB : -(16384 : Int) ≤ dt ∧ dt ≤ 16384 := by
                                    have := shoff_sdiv_pos_bound
                                      (v := tNum.toInt) (d := tDen.toNat) htD1
                                    unfold vkabInCoord vkabCoordBound at htNB; omega
                                  have hdtMulIn : vkabInI64 (dt * (tDen.toNat : Int)) :=
                                    shoff_in64_of_bound
                                      (shoff_in_range_prod hdtB (B := 1024) (by omega)) (by decide)
                                  have hnarIn : vkabInI64 (si.arcR + dt) := by
                                    unfold vkabInI64; omega
                                  have hDtEqIff : BitVec.ofInt 64 dt * tDen = tNum ↔
                                      dt * (tDen.toNat : Int) = tNum.toInt := by
                                    have hL : BitVec.ofInt 64 dt * tDen =
                                        BitVec.ofInt 64 (dt * (tDen.toNat : Int)) := by
                                      rw [← shoff_bv64_ofInt_mul, shoff_bv64_ofInt_ofNat, htDEq]
                                    rw [hL]
                                    have hEq := shoff_bv64_ofInt_eq_iff hdtMulIn htNIn
                                    rw [htNEq] at hEq; exact hEq
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        exact hF3.val fun h =>
                                          (mt hDtEqIff.mpr hc)
                                            ((h.2.2.2.2.2.2 i hiLt).2.2.2.2.2.2.2.2.2.2.2 harPos).1
                                    · ftactic =>
                                        rw [shoff_bv64_ofInt_add, BitVec.sle_eq_decide,
                                            shoff_bv64_ofInt_toInt hnarIn] at hc
                                        exact hF3.val fun h => by
                                          have hLe : si.arcR + dt ≤ 0 := by simpa using hc
                                          have hA := (h.2.2.2.2.2.2 i hiLt).2.2.2.2.2.2.2.2.2.2.2
                                          have := (hA harPos).2.1
                                          dsimp only [si] at hLe; omega
                                    · ftactic =>
                                        rw [shoff_bv64_ofInt_add, BitVec.slt_eq_decide,
                                            shoff_bv64_ofInt_toInt hnarIn] at hc
                                        exact hF3.val fun h => by
                                          have hGt : 16384 < si.arcR + dt := by simpa using hc
                                          have hA := (h.2.2.2.2.2.2 i hiLt).2.2.2.2.2.2.2.2.2.2.2
                                          have := (hA harPos).2.2
                                          unfold vkabCoordBound at this
                                          dsimp only [si] at hGt; omega
                                    ftactic =>
                                      rename_i hDtC hPosC
                                      have hDtEq := hDtEqIff.mp hDtC
                                      rw [shoff_bv64_ofInt_add, BitVec.sle_eq_decide,
                                          shoff_bv64_ofInt_toInt hnarIn] at hPosC
                                      rw [shoff_bv64_ofInt_add, BitVec.slt_eq_decide,
                                          shoff_bv64_ofInt_toInt hnarIn] at hc
                                      refine ⟨rfl, fun _ => ⟨hDtEq, by simp at hPosC; omega,
                                        by simp at hc; omega⟩⟩
                              ftactic =>
                                rw [BitVec.slt_eq_decide, shoff_bv64_ofInt_toInt harI] at hc
                                have hNp : ¬ (0 < si.arcR) := by simpa using hc
                                exact ⟨rfl, fun hp => absurd hp hNp⟩
            · intro _Jj _hJj
              clear hPrev hAreaEq hAccLo hAccHi hIH hHold hF3 hRo hAccIn htNIn htNEq htDEq
                htNB htD1 htD2
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rw [show BitVec.toNat (1 : BitVec 64) = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega), hnEq] at hc
                    refine ⟨rfl, ?_⟩; dsimp only [j]; rw [ite_eq_left hc]
                    apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_add, shoff_bv64_ofNat_toNat (by omega),
                        show (1 : BitVec 64).toNat = 1 from rfl,
                        shoff_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
                ftactic =>
                  rw [show BitVec.toNat (1 : BitVec 64) = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega), hnEq] at hc
                  refine ⟨rfl, ?_⟩; dsimp only [j]; rw [ite_eq_right hc]; rfl

        · -- Loop exit (`i = segs.length`) & `area2 <= 0`
          ftactic =>
            rename_i hiC
            rw [Nat.mod_eq_of_lt (by omega), hnEq] at hiC
            have hiEq : i = segs.length := by omega
            subst hiEq
            rw [Nat.sub_self] at hAreaEq
            dsimp only [shoffWireInArea2Aux] at hAreaEq
            rw [BitVec.sle_eq_decide, shoff_bv64_ofInt_toInt hAccIn] at hc
            have hLe : acc ≤ 0 := by simpa using hc
            exact hF3.val fun h => by have := h.2.2.2.2.2.1; omega
        · -- Loop exit (`i = segs.length`) & `area2 > 0`
          ftactic =>
            rename_i hiC
            rw [Nat.mod_eq_of_lt (by omega), hnEq] at hiC
            have hiEq : i = segs.length := by omega
            subst hiEq
            rw [Nat.sub_self] at hAreaEq
            dsimp only [shoffWireInArea2Aux] at hAreaEq
            rw [BitVec.sle_eq_decide, shoff_bv64_ofInt_toInt hAccIn] at hc
            have hPos : 0 < acc := by simp at hc; omega
            have hOk : ShoffWireInputValid segs tNum.toInt tDen.toNat :=
              ⟨hn3, by unfold shoffMaxWireSegs; exact hn256, htNB, htD1,
               by unfold vkabFrameScaleMax; exact htD2,
               by rw [← hAreaEq]; exact hPos, fun k hk => hPrev k hk⟩
            exact hHold.val 1#64 ⟨fun _ => hOk, fun _ => rfl⟩ (fun h => absurd rfl h)
/-! ## 3. Helper 13 WP Proof: `brep_shoff_wire_pass1` -/

private theorem shoff_store_wirePt_step
    {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    {p : BitVec 64} {pt : ShoffWireOutPtModel} {R : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (hMem : (ShoffWord64Slots p 4 ⋆ R) ml)
    (hRng : vkabInI64 pt.xNum ∧ vkabInI64 pt.yNum ∧ pt.den < 2 ^ 64 ∧ vkabInI64 pt.arcR)
    (hk : ∀ m', (ShoffWireOutPtAt p pt ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 pt.xNum)) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p, Arg.imm 8#64, ()) } fun a =>
      Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 pt.yNum)) (Arg.var a.fst) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p, Arg.imm 16#64, ()) } fun a =>
      Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 pt.den)) (Arg.var a.fst) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p, Arg.imm 24#64, ()) } fun a =>
      Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 pt.arcR)) (Arg.var a.fst) k) ml := by
  rw [shoff_word64Slots_4_eq] at hMem
  have hm0 : ((fun mx => ∃ w, cell64 p w mx) ⋆
      ((fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆
       ((fun mx => ∃ w, cell64 (p + 16#64) w mx) ⋆
        ((fun mx => ∃ w, cell64 (p + 24#64) w mx) ⋆ R)))) ml := by fperm hMem
  have hAdd : ∀ {a b : BitVec 64} {k' : Tup Val [i64] → Expr Val Cont [i64]} {mx : Mem 64},
      wp Γ Q X (k' (a + b, ())) mx →
      wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var a, Arg.imm b, ()) } k') mx := fun h => h
  apply shoff_wp_store64_slot hm0; intro m1 hm1; apply hAdd
  apply shoff_wp_store64_step hm1; intro m2 hm2; apply hAdd
  apply shoff_wp_store64_step hm2; intro m3 hm3; apply hAdd
  apply shoff_wp_store64_step hm3; intro m4 hm4
  exact hk m4 (shoff_sep_weaken_l (by fperm hm4) fun _ hC =>
    ⟨hRng.1, hRng.2.1, hRng.2.2.1, hRng.2.2.2, hC⟩)

private theorem shoff_wire_pass1_miter_bvs
    (sp sc : ShoffWireSeg2DModel) (tNum tDen : BitVec 64)
    (hvxP : -16384 ≤ sp.vx ∧ sp.vx ≤ 16384) (hvyP : -16384 ≤ sp.vy ∧ sp.vy ≤ 16384)
    (hnxP : -1024 ≤ sp.nx ∧ sp.nx ≤ 1024) (hnyP : -1024 ≤ sp.ny ∧ sp.ny ≤ 1024)
    (hnsP2 : sp.nScale ≤ 1024)
    (hvxC : -16384 ≤ sc.vx ∧ sc.vx ≤ 16384) (hvyC : -16384 ≤ sc.vy ∧ sc.vy ≤ 16384)
    (hnxC : -1024 ≤ sc.nx ∧ sc.nx ≤ 1024) (hnyC : -1024 ≤ sc.ny ∧ sc.ny ≤ 1024)
    (hnsC2 : sc.nScale ≤ 1024)
    (htNB : -16384 ≤ tNum.toInt ∧ tNum.toInt ≤ 16384) (htD2 : tDen.toNat ≤ 1024) :
    let d := sp.nx * sc.ny - sp.ny * sc.nx
    let rp := shoffLineRhs sp tNum.toInt tDen.toNat
    let rc := shoffLineRhs sc tNum.toInt tDen.toNat
    let nx0 := rp * sc.ny - sp.ny * rc
    let ny0 := sp.nx * rc - rp * sc.nx
    let nx1 := if d < 0 then -nx0 else nx0
    let ny1 := if d < 0 then -ny0 else ny0
    (-(2 * 2049 * 16384 * 1024 * 1024 : Int) ≤ nx1 ∧ nx1 ≤ 2 * 2049 * 16384 * 1024 * 1024) ∧
    (-(2 * 2049 * 16384 * 1024 * 1024 : Int) ≤ ny1 ∧ ny1 ≤ 2 * 2049 * 16384 * 1024 * 1024) ∧
    tDen * (BitVec.ofInt 64 sp.nx * BitVec.ofInt 64 sp.vx +
      BitVec.ofInt 64 sp.ny * BitVec.ofInt 64 sp.vy) +
      BitVec.ofNat 64 sp.nScale * tNum = BitVec.ofInt 64 rp ∧
    tDen * (BitVec.ofInt 64 sc.nx * BitVec.ofInt 64 sc.vx +
      BitVec.ofInt 64 sc.ny * BitVec.ofInt 64 sc.vy) +
      BitVec.ofNat 64 sc.nScale * tNum = BitVec.ofInt 64 rc ∧
    BitVec.ofInt 64 rp * BitVec.ofInt 64 sc.ny -
      BitVec.ofInt 64 sp.ny * BitVec.ofInt 64 rc = BitVec.ofInt 64 nx0 ∧
    BitVec.ofInt 64 sp.nx * BitVec.ofInt 64 rc -
      BitVec.ofInt 64 rp * BitVec.ofInt 64 sc.nx = BitVec.ofInt 64 ny0 := by
  intro d rp rc nx0 ny0 nx1 ny1
  have htNEq : BitVec.ofInt 64 tNum.toInt = tNum := BitVec.ofInt_toInt
  have htDEq : BitVec.ofNat 64 tDen.toNat = tDen := BitVec.eq_of_toNat_eq (by simp)
  have hrpB : -(2049 * 16384 * 1024 : Int) ≤ rp ∧ rp ≤ 2049 * 16384 * 1024 := by
    have p1 := shoff_in_range_prod (A := 1024) (B := 16384) hnxP hvxP
    have p2 := shoff_in_range_prod (A := 1024) (B := 16384) hnyP hvyP
    have p3 := shoff_in_range_prod (A := 1024) (B := 2 * 1024 * 16384)
      (a := (tDen.toNat : Int)) (b := sp.nx * sp.vx + sp.ny * sp.vy) (by omega) (by omega)
    have p4 := shoff_in_range_prod (A := 1024) (B := 16384)
      (a := (sp.nScale : Int)) (b := tNum.toInt) (by omega) htNB
    exact ⟨Int.le_trans (by decide) (Int.add_le_add p3.1 p4.1),
           Int.le_trans (Int.add_le_add p3.2 p4.2) (by decide)⟩
  have hrcB : -(2049 * 16384 * 1024 : Int) ≤ rc ∧ rc ≤ 2049 * 16384 * 1024 := by
    have p1 := shoff_in_range_prod (A := 1024) (B := 16384) hnxC hvxC
    have p2 := shoff_in_range_prod (A := 1024) (B := 16384) hnyC hvyC
    have p3 := shoff_in_range_prod (A := 1024) (B := 2 * 1024 * 16384)
      (a := (tDen.toNat : Int)) (b := sc.nx * sc.vx + sc.ny * sc.vy) (by omega) (by omega)
    have p4 := shoff_in_range_prod (A := 1024) (B := 16384)
      (a := (sc.nScale : Int)) (b := tNum.toInt) (by omega) htNB
    exact ⟨Int.le_trans (by decide) (Int.add_le_add p3.1 p4.1),
           Int.le_trans (Int.add_le_add p3.2 p4.2) (by decide)⟩
  have hnx0B : -(2 * 2049 * 16384 * 1024 * 1024 : Int) ≤ nx0 ∧
      nx0 ≤ 2 * 2049 * 16384 * 1024 * 1024 := by
    have p1 := shoff_in_range_prod hrpB hnyC; have p2 := shoff_in_range_prod hnyP hrcB
    dsimp only [nx0]; omega
  have hny0B : -(2 * 2049 * 16384 * 1024 * 1024 : Int) ≤ ny0 ∧
      ny0 ≤ 2 * 2049 * 16384 * 1024 * 1024 := by
    have p1 := shoff_in_range_prod hnxP hrcB; have p2 := shoff_in_range_prod hrpB hnxC
    dsimp only [ny0]; omega
  refine ⟨by dsimp only [nx1]; split <;> omega, by dsimp only [ny1]; split <;> omega,
    ?_, ?_, ?_, ?_⟩
  · rw [← htDEq, ← htNEq, ← shoff_bv64_ofInt_ofNat tDen.toNat, ← shoff_bv64_ofInt_ofNat sp.nScale]
    simp only [shoff_bv64_ofInt_mul, shoff_bv64_ofInt_add, rp, shoffLineRhs]
  · rw [← htDEq, ← htNEq, ← shoff_bv64_ofInt_ofNat tDen.toNat, ← shoff_bv64_ofInt_ofNat sc.nScale]
    simp only [shoff_bv64_ofInt_mul, shoff_bv64_ofInt_add, rc, shoffLineRhs]
  · simp only [shoff_bv64_ofInt_mul, shoff_bv64_ofInt_sub, nx0]
  · simp only [shoff_bv64_ofInt_mul, shoff_bv64_ofInt_sub, ny0]

private theorem shoff_wire_pass1_qi_bounds
    {d nx1 ny1 : Int} {tDen : BitVec 64}
    (hdNe0 : d ≠ 0) (hdB : -(2 * 1024 * 1024 : Int) ≤ d ∧ d ≤ 2 * 1024 * 1024)
    (htD1 : 1 ≤ tDen.toNat) (htD2 : tDen.toNat ≤ 1024)
    (hnx1B : -(2 * 2049 * 16384 * 1024 * 1024 : Int) ≤ nx1 ∧
      nx1 ≤ 2 * 2049 * 16384 * 1024 * 1024)
    (hny1B : -(2 * 2049 * 16384 * 1024 * 1024 : Int) ≤ ny1 ∧
      ny1 ≤ 2 * 2049 * 16384 * 1024 * 1024) :
    let qi := d.natAbs * tDen.toNat
    let g := Nat.gcd (Nat.gcd qi nx1.natAbs) ny1.natAbs
    let rx := shoffSDivPos nx1 g
    let ry := shoffSDivPos ny1 g
    let rq := qi / g
    let lim : Int := 32768 * (rq : Int)
    0 < qi ∧ qi ≤ 2 * 1024 * 1024 * 1024 ∧
    BitVec.ofNat 64 d.natAbs * tDen = BitVec.ofNat 64 qi ∧
    0 < g ∧ g ≤ qi ∧ 1 ≤ rq ∧ rq ≤ qi ∧
    BitVec.ofNat 64 qi / BitVec.ofNat 64 g = BitVec.ofNat 64 rq ∧
    vkabInI64 lim ∧ vkabInI64 (-lim) ∧ vkabInI64 rx ∧ vkabInI64 ry ∧
    (32768 : BitVec 64) * BitVec.ofNat 64 rq = BitVec.ofInt 64 lim ∧
    (0 : BitVec 64) - BitVec.ofInt 64 lim = BitVec.ofInt 64 (-lim) := by
  intro qi g rx ry rq lim
  have htDEq : BitVec.ofNat 64 tDen.toNat = tDen := BitVec.eq_of_toNat_eq (by simp)
  have hQiPos : 0 < qi := Nat.mul_pos (by omega) htD1
  have hQiLe : qi ≤ 2 * 1024 * 1024 * 1024 := Nat.mul_le_mul (by omega) htD2
  have hQiBv : BitVec.ofNat 64 d.natAbs * tDen = BitVec.ofNat 64 qi := by
    rw [← htDEq]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, shoff_bv64_ofNat_toNat (by omega),
        shoff_bv64_ofNat_toNat (by omega), shoff_bv64_ofNat_toNat (by omega),
        Nat.mod_eq_of_lt (by omega)]
  have hgPos : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ hQiPos)
  have hgLe : g ≤ qi := Nat.le_trans (Nat.gcd_le_left _ (Nat.gcd_pos_of_pos_left _ hQiPos))
    (Nat.gcd_le_left _ hQiPos)
  have hrqPos : 1 ≤ rq := by
    have hdvd : g ∣ qi := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    obtain ⟨q0, hq0⟩ := hdvd
    have hq0Ne : q0 ≠ 0 := fun h0 => by
      rw [h0, Nat.mul_zero] at hq0; rw [hq0] at hQiPos; exact Nat.lt_irrefl 0 hQiPos
    have : rq = q0 := by dsimp only [rq]; rw [hq0, Nat.mul_div_cancel_left _ hgPos]
    omega
  have hrqLe : rq ≤ qi := Nat.div_le_self _ _
  have hQiLt : qi < 2 ^ 64 := Nat.lt_of_le_of_lt hQiLe (by decide)
  have hgLt : g < 2 ^ 64 := Nat.lt_of_le_of_lt hgLe hQiLt
  have hrqLt : rq < 2 ^ 64 := Nat.lt_of_le_of_lt hrqLe hQiLt
  have hRqBv : BitVec.ofNat 64 qi / BitVec.ofNat 64 g = BitVec.ofNat 64 rq := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, shoff_bv64_ofNat_toNat hQiLt,
        shoff_bv64_ofNat_toNat hgLt, shoff_bv64_ofNat_toNat hrqLt]
  have hLimIn : vkabInI64 lim := by unfold vkabInI64; dsimp only [lim]; omega
  have hNegLimIn : vkabInI64 (-lim) := by unfold vkabInI64; dsimp only [lim]; omega
  have hrxIn : vkabInI64 rx := by
    have := shoff_sdiv_pos_bound (v := nx1) (d := g) hgPos
    unfold vkabInI64; dsimp only [rx]; omega
  have hryIn : vkabInI64 ry := by
    have := shoff_sdiv_pos_bound (v := ny1) (d := g) hgPos
    unfold vkabInI64; dsimp only [ry]; omega
  have hLimBv : (32768 : BitVec 64) * BitVec.ofNat 64 rq = BitVec.ofInt 64 lim := by
    rw [show (32768 : BitVec 64) = BitVec.ofInt 64 32768 from rfl,
        ← shoff_bv64_ofInt_ofNat rq, shoff_bv64_ofInt_mul]
  have hNegLimBv : (0 : BitVec 64) - BitVec.ofInt 64 lim = BitVec.ofInt 64 (-lim) := by
    rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl,
        shoff_bv64_ofInt_sub, Int.zero_sub]
  exact ⟨hQiPos, hQiLe, hQiBv, hgPos, hgLe, hrqPos, hrqLe, hRqBv,
    hLimIn, hNegLimIn, hrxIn, hryIn, hLimBv, hNegLimBv⟩

private theorem shoff_wire_pass1_prev_bvs {i n : Nat} {nSegs : BitVec 64}
    (hnEq : nSegs.toNat = n) (hiLt : i < n) (hn256 : n ≤ 256) :
    (i = 0 → nSegs - (1 : BitVec 64) = BitVec.ofNat 64 (if i = 0 then n - 1 else i - 1)) ∧
    (i ≠ 0 → BitVec.ofNat 64 i - (1 : BitVec 64) =
      BitVec.ofNat 64 (if i = 0 then n - 1 else i - 1)) := by
  constructor
  · intro h0; rw [ite_eq_left h0]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hnEq, show (1 : BitVec 64).toNat = 1 from rfl,
        shoff_bv64_ofNat_toNat (by omega)]; omega
  · intro hNe; rw [ite_eq_right hNe]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, shoff_bv64_ofNat_toNat (by omega),
        show (1 : BitVec 64).toNat = 1 from rfl,
        shoff_bv64_ofNat_toNat (by omega)]; omega

private theorem shoff_wire_pass1_lcm_step
    {lCur rq : Nat} (hL1 : 1 ≤ lCur) (hrqPos : 1 ≤ rq)
    (hrqLe : rq ≤ 2 * 1024 * 1024 * 1024) :
    let gl := Nat.gcd lCur rq
    let qdiv := rq / gl
    0 < gl ∧ gl ≤ rq ∧ gl < 2 ^ 64 ∧ 1 ≤ qdiv ∧ qdiv ≤ rq ∧
    BitVec.ofNat 64 rq / BitVec.ofNat 64 gl = BitVec.ofNat 64 qdiv ∧
    (1048576 : BitVec 64) / BitVec.ofNat 64 qdiv = BitVec.ofNat 64 (1048576 / qdiv) := by
  intro gl qdiv
  have hglPos : 0 < gl := Nat.gcd_pos_of_pos_left _ hL1
  have hglLe : gl ≤ rq := Nat.gcd_le_right _ hrqPos
  have hglLt : gl < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans hglLe hrqLe) (by decide)
  have hQdivPos : 1 ≤ qdiv := by
    obtain ⟨q0, hq0⟩ := Nat.gcd_dvd_right lCur rq
    have : q0 ≠ 0 := fun h0 => by subst h0; simp at hq0; omega
    have : qdiv = q0 := by dsimp only [qdiv]; rw [hq0, Nat.mul_div_cancel_left _ hglPos]
    omega
  have hQdivLe : qdiv ≤ rq := Nat.div_le_self _ _
  have hQdivBv : BitVec.ofNat 64 rq / BitVec.ofNat 64 gl = BitVec.ofNat 64 qdiv := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, shoff_bv64_ofNat_toNat (by omega),
        shoff_bv64_ofNat_toNat hglLt, shoff_bv64_ofNat_toNat (by omega)]
  have hMaxDivBv : (1048576 : BitVec 64) / BitVec.ofNat 64 qdiv =
      BitVec.ofNat 64 (1048576 / qdiv) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, show (1048576 : BitVec 64).toNat = 1048576 from rfl,
        shoff_bv64_ofNat_toNat (by omega),
        shoff_bv64_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide))]
  exact ⟨hglPos, hglLe, hglLt, hQdivPos, hQdivLe, hQdivBv, hMaxDivBv⟩

private theorem shoff_wire_pass1_slots_split
    (ptsPtr : BitVec 64) {i ptsCap : Nat} (hiCap : i < ptsCap) :
    ShoffArraySlots 4 (ptsPtr + BitVec.ofNat 64 (32 * i)) (ptsCap - i) =
      (ShoffWord64Slots (ptsPtr + BitVec.ofNat 64 (32 * i)) 4 ⋆
       ShoffArraySlots 4 (ptsPtr + BitVec.ofNat 64 (32 * (i + 1))) (ptsCap - (i + 1))) := by
  have hSplit : ptsCap - i = 1 + (ptsCap - (i + 1)) := by omega
  rw [hSplit, shoff_arraySlots_split 4 _ 1]
  simp only [ShoffArraySlots, show 8 * 4 = 32 from rfl]
  rw [shoff_bv64_stride_add]
  funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem shoff_wire_pass1_lim_iff {x lim : Int}
    (hx : vkabInI64 x) (hl : vkabInI64 lim) (hnl : vkabInI64 (-lim)) :
    (BitVec.slt (BitVec.ofInt 64 x) (BitVec.ofInt 64 (-lim)) = true ↔ x < -lim) ∧
    (BitVec.slt (BitVec.ofInt 64 (-lim)) (BitVec.ofInt 64 x) = true ↔ -lim < x) ∧
    (BitVec.slt (BitVec.ofInt 64 lim) (BitVec.ofInt 64 x) = true ↔ lim < x) ∧
    (BitVec.slt (BitVec.ofInt 64 x) (BitVec.ofInt 64 (-lim)) = false ↔ -lim ≤ x) ∧
    (BitVec.slt (BitVec.ofInt 64 lim) (BitVec.ofInt 64 x) = false ↔ x ≤ lim) := by
  simp only [BitVec.slt_eq_decide, shoff_bv64_ofInt_toInt hx, shoff_bv64_ofInt_toInt hl,
    shoff_bv64_ofInt_toInt hnl, decide_eq_true_eq, decide_eq_false_iff_not]
  refine ⟨trivial, trivial, trivial, by omega, by omega⟩

private theorem shoff_wire_pass1_neg_bvs {d nx0 ny0 : Int}
    (hdIn : vkabInI64 d) (hdNeg : d < 0) :
    let nx1 := if d < 0 then -nx0 else nx0
    let ny1 := if d < 0 then -ny0 else ny0
    (0 : BitVec 64) - BitVec.ofInt 64 nx0 = BitVec.ofInt 64 nx1 ∧
    (0 : BitVec 64) - BitVec.ofInt 64 ny0 = BitVec.ofInt 64 ny1 ∧
    (0 : BitVec 64) - BitVec.ofInt 64 d = BitVec.ofNat 64 d.natAbs := by
  have _ := hdIn; have hZ0 : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
  refine ⟨by rw [ite_eq_left hdNeg, hZ0, shoff_bv64_ofInt_sub, Int.zero_sub],
    by rw [ite_eq_left hdNeg, hZ0, shoff_bv64_ofInt_sub, Int.zero_sub],
    by rw [hZ0, shoff_bv64_ofInt_sub, show (0 : Int) - d = (d.natAbs : Int) by omega,
           shoff_bv64_ofInt_ofNat]⟩

private theorem shoff_wp_add_i {Γ : Env} {Q : Post [i64]} {X : XPost} {a b : BitVec 64}
    {k' : Tup Val [i64] → Expr Val Cont [i64]} {mx : Mem 64} (h : wp Γ Q X (k' (a + b, ())) mx) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var a, Arg.imm b, ()) } k') mx := h

private theorem shoff_wp_add_v {Γ : Env} {Q : Post [i64]} {X : XPost} {a b : BitVec 64}
    {k' : Tup Val [i64] → Expr Val Cont [i64]} {mx : Mem 64} (h : wp Γ Q X (k' (a + b, ())) mx) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var a, Arg.var b, ()) } k') mx := h

private theorem shoff_wp_sub_v {Γ : Env} {Q : Post [i64]} {X : XPost} {a b : BitVec 64}
    {k' : Tup Val [i64] → Expr Val Cont [i64]} {mx : Mem 64} (h : wp Γ Q X (k' (a - b, ())) mx) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                          args := (Arg.var a, Arg.var b, ()) } k') mx := h

private theorem shoff_wp_mul_v {Γ : Env} {Q : Post [i64]} {X : XPost} {a b : BitVec 64}
    {k' : Tup Val [i64] → Expr Val Cont [i64]} {mx : Mem 64} (h : wp Γ Q X (k' (a * b, ())) mx) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var a, Arg.var b, ()) } k') mx := h

private theorem shoff_wp_sub_iv {Γ : Env} {Q : Post [i64]} {X : XPost} {a b : BitVec 64}
    {k' : Tup Val [i64] → Expr Val Cont [i64]} {mx : Mem 64} (h : wp Γ Q X (k' (a - b, ())) mx) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                          args := (Arg.imm a, Arg.var b, ()) } k') mx := h

private theorem shoff_wp_sub_vi {Γ : Env} {Q : Post [i64]} {X : XPost} {a b : BitVec 64}
    {k' : Tup Val [i64] → Expr Val Cont [i64]} {mx : Mem 64} (h : wp Γ Q X (k' (a - b, ())) mx) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                          args := (Arg.var a, Arg.imm b, ()) } k') mx := h

private theorem shoff_wp_jnz_slt_i {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : BitVec.slt a b = true → wp Γ Q X eT m)
    (hF : BitVec.slt a b = false → wp Γ Q X eF m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 .bool rfl,
                   args := (Arg.var a, Arg.imm b, ()) } fun p =>
       Expr.jnz (Arg.var p.fst) eT eF) m := by
  sym =>
    fsteps_nogrp
    · ftactic => exact hT hc
    · ftactic => exact hF hc

private theorem shoff_wp_jnz_eq_i {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : a = b → wp Γ Q X eT m) (hF : a ≠ b → wp Γ Q X eF m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl,
                   args := (Arg.var a, Arg.imm b, ()) } fun p =>
       Expr.jnz (Arg.var p.fst) eT eF) m := by
  sym =>
    fsteps_nogrp
    · ftactic => exact hT hc
    · ftactic => exact hF hc

/-- 13. `brep_shoff_wire_pass1`: exact Cramer miter intersection & common-denominator LCM pass. -/
public theorem shoff_wire_pass1_wp (Γ : Env)
    (hGcdU : Γ.Has "brep_shoff_gcd_u64" shoffGcdU64Spec)
    (hGcdA : Γ.Has "brep_shoff_gcd_abs" shoffGcdAbsSpec)
    (hSdiv : Γ.Has "brep_shoff_sdiv_pos" shoffSDivPosSpec) :
    ∀ xs m Q X, shoffWirePass1Spec xs m Q X →
      Func.wp Γ brep_shoff_wire_pass1.body xs m Q X := by
  dsimp only [brep_shoff_wire_pass1, shoffWirePass1Spec]
  rintro ⟨segsPtr, nSegs, tNum, tDen, ptsPtr, ⟨⟩⟩ m Q X
    ⟨segs, ptsCap, R, hnEq, hCap, hInV, hMem, hRo, hQ⟩
  dsimp only at hnEq hInV hMem hRo
  let rawPts := (List.range segs.length).map (shoffWireMiterRaw segs tNum.toInt tDen.toNat)
  let resL := shoffWireLcmPrefix segs tNum.toInt tDen.toNat segs.length
  have hRawLen : rawPts.length = segs.length := by simp [rawPts]
  have hHold : ShoffHoldPost (∀ rc m',
      (rc ≠ 0#64 ↔ ShoffWirePass1Ok segs tNum.toInt tDen.toNat) →
      (rc ≠ 0#64 →
        rc = BitVec.ofNat 64 resL ∧
        ((ShoffArrayAt 32 ShoffWireOutPtAt ptsPtr rawPts ⋆
          ShoffArraySlots 4 (ptsPtr + BitVec.ofNat 64 (32 * segs.length))
            (ptsCap - segs.length)) ⋆ R) m') →
      (rc = 0#64 → (ShoffArraySlots 4 ptsPtr ptsCap ⋆ R) m') →
      Q (rc, ()) m') := ⟨hQ⟩
  clear hQ
  rcases hInV with ⟨hn3, hn256, htNB, htD1, htD2, _, hSegsV⟩
  unfold shoffMaxWireSegs at hn256; unfold vkabFrameScaleMax at htD2
  have htNEq : BitVec.ofInt 64 tNum.toInt = tNum := BitVec.ofInt_toInt
  have htDEq : BitVec.ofNat 64 tDen.toNat = tDen := BitVec.eq_of_toNat_eq (by simp)
  dsimp only [Func.wp, brep_shoff_wire_pass1_body]
  floop_inv
    (inv := fun (lBv, iBv, ()) ml =>
      ∃ (i : Nat) (hiLe : i ≤ segs.length),
        iBv = BitVec.ofNat 64 i ∧
        lBv = BitVec.ofNat 64 (shoffWireLcmPrefix segs tNum.toInt tDen.toNat i) ∧
        1 ≤ shoffWireLcmPrefix segs tNum.toInt tDen.toNat i ∧
        shoffWireLcmPrefix segs tNum.toInt tDen.toNat i ≤ shoffMaxCommonDen ∧
        (∀ (k : Nat) (hk : k < i),
          let prev := if k = 0 then segs.length - 1 else k - 1
          let sp := segs.getD prev default
          let sc := segs.getD k default
          let d := sp.nx * sc.ny - sp.ny * sc.nx
          let raw := shoffWireMiterRaw segs tNum.toInt tDen.toNat k
          let lim : Int := shoffMiterBound * (raw.den : Int)
          let lPrev := shoffWireLcmPrefix segs tNum.toInt tDen.toNat k
          let g := Nat.gcd lPrev raw.den
          d ≠ 0 ∧ -lim ≤ raw.xNum ∧ raw.xNum ≤ lim ∧ -lim ≤ raw.yNum ∧ raw.yNum ≤ lim ∧
          lPrev ≤ shoffMaxCommonDen / (raw.den / g)) ∧
        ((ShoffArrayAt 32 ShoffWireOutPtAt ptsPtr (rawPts.take i) ⋆
          ShoffArraySlots 4 (ptsPtr + BitVec.ofNat 64 (32 * i)) (ptsCap - i)) ⋆ R) ml)
    (μ := fun (_, iBv, ()) => segs.length - iBv.toNat)
  · fjump
    refine ⟨0, Nat.zero_le _, rfl, rfl, by simp [shoffWireLcmPrefix],
      by simp [shoffWireLcmPrefix, shoffMaxCommonDen], fun _ hk => by omega, ?_⟩
    simp only [List.take_zero, ShoffArrayAt, Nat.mul_zero, Nat.sub_zero]
    have h0 : ptsPtr + BitVec.ofNat 64 0 = ptsPtr := by simp
    rw [h0]; exact shoff_sep_weaken_l hMem fun _ h => by fperm h
  rename_i ml hIH i hiLe hEqI hEqL hL1 hL2 hPrev hMemL
  subst hEqI; subst hEqL
  let lCur := shoffWireLcmPrefix segs tNum.toInt tDen.toNat i
  sym =>
    fsteps_nogrp
    · -- Body: `i < segs.length`
      ftactic =>
        rw [Nat.mod_eq_of_lt (by omega), hnEq] at hc
        have hiLt : i < segs.length := hc; clear hc
        have hF0 : ShoffHoldPost
            (¬ ShoffWirePass1Ok segs tNum.toInt tDen.toNat → Q (0#64, ()) ml) :=
          ⟨fun hN => hHold.val 0#64 ml ⟨fun h => absurd rfl h, fun h => absurd h hN⟩
            (fun h => absurd rfl h)
            (fun _ => shoff_wirePts_restore (by rw [hRawLen]; exact hiLe)
              (by rw [hRawLen]; exact hCap) hMemL)⟩
        let prev := if i = 0 then segs.length - 1 else i - 1
        have hpLt : prev < segs.length := by dsimp only [prev]; split <;> omega
        apply wp_join_group (ts := [i64])
          (P := fun (v, ()) m2 => ml = m2 ∧ v = BitVec.ofNat 64 prev)
        · rintro _Jp ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
          have hRoL := shoff_wireSegs_frame hMemL hRo
          let sp := segs[prev]'hpLt
          let sc := segs[i]'hiLt
          have hGetSp : segs.getD prev default = sp := by
            simp only [List.getD, List.getElem?_eq_getElem hpLt, Option.getD_some, sp]
          have hGetSc : segs.getD i default = sc := by
            simp only [List.getD, List.getElem?_eq_getElem hiLt, Option.getD_some, sc]
          have hSpRo := hRoL.2 prev hpLt
          have hScRo := hRoL.2 i hiLt
          have hSpV := hSegsV prev hpLt; have hScV := hSegsV i hiLt
          rcases hSpV with ⟨hvxP, hvyP, hnxP, hnyP, hnsP1, hnsP2, _⟩
          rcases hScV with ⟨hvxC, hvyC, hnxC, hnyC, hnsC1, hnsC2, _, _, _, harC0, harCLe, hArcC⟩
          dsimp only [vkabInCoord, vkabCoordBound, vkabInFrame, vkabFrameScaleMaxI,
            vkabFrameScaleMax] at hvxP hvyP hnxP hnyP hnsP2 hvxC hvyC hnxC hnyC hnsC2 htNB harCLe
          have hp48 : BitVec.ofNat 64 prev * (48 : BitVec 64) = BitVec.ofNat 64 (48 * prev) :=
            shoff_bv64_mul_stride_eq (by omega) (by decide)
          have hi48 : BitVec.ofNat 64 i * (48 : BitVec 64) = BitVec.ofNat 64 (48 * i) :=
            shoff_bv64_mul_stride_eq (by omega) (by decide)
          let d := sp.nx * sc.ny - sp.ny * sc.nx
          have hdB : -(2 * 1024 * 1024 : Int) ≤ d ∧ d ≤ 2 * 1024 * 1024 := by
            have p1 := shoff_in_range_prod (A := 1024) (B := 1024) hnxP hnyC
            have p2 := shoff_in_range_prod (A := 1024) (B := 1024) hnyP hnxC
            dsimp only [d, sp, sc]; omega
          have hdIn : vkabInI64 d := by unfold vkabInI64; omega
          have hdBv : BitVec.ofInt 64 sp.nx * BitVec.ofInt 64 sc.ny -
              BitVec.ofInt 64 sp.ny * BitVec.ofInt 64 sc.nx = BitVec.ofInt 64 d := by
            simp only [shoff_bv64_ofInt_mul, shoff_bv64_ofInt_sub, d]
          sym =>
            fsteps_nogrp
            ftactic =>
              rw [hp48, hi48]
              apply shoff_wp_load64 hSpRo.2.2.2.2.2.2.2.2.1
              sym =>
                fsteps_nogrp; ftactic => apply shoff_wp_load64 hScRo.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp; ftactic => apply shoff_wp_load64 hSpRo.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp; ftactic => apply shoff_wp_load64 hScRo.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                · ftactic =>
                    rw [hdBv] at hc
                    have h0 : d = 0 :=
                      (shoff_bv64_ofInt_eq_iff hdIn (by unfold vkabInI64; omega)).mp hc
                    exact hF0.val fun h => by
                      have hI := (h i hiLt).1; rw [hGetSp, hGetSc] at hI; exact hI h0
                ftactic =>
                  rw [hdBv] at hc
                  have hdNe0 : d ≠ 0 := fun h0 => hc (by rw [h0]; rfl)
                  clear hc
                  apply shoff_wp_load64 hSpRo.2.2.2.2.2.2.2.2.1
                  apply shoff_wp_load64 hSpRo.2.2.2.2.2.2.1; apply shoff_wp_mul_v
                  apply shoff_wp_add_i; apply shoff_wp_load64 hSpRo.2.2.2.2.2.2.2.2.2.1
                  apply shoff_wp_add_i; apply shoff_wp_load64 hSpRo.2.2.2.2.2.2.2.1
                  apply shoff_wp_mul_v; apply shoff_wp_add_v; apply shoff_wp_mul_v
                  apply shoff_wp_add_i; apply shoff_wp_load64 hSpRo.2.2.2.2.2.2.2.2.2.2.1
                  apply shoff_wp_mul_v; apply shoff_wp_add_v
                  apply shoff_wp_add_i; apply shoff_wp_load64 hScRo.2.2.2.2.2.2.2.2.1
                  apply shoff_wp_load64 hScRo.2.2.2.2.2.2.1; apply shoff_wp_mul_v
                  apply shoff_wp_add_i; apply shoff_wp_load64 hScRo.2.2.2.2.2.2.2.2.2.1
                  apply shoff_wp_add_i; apply shoff_wp_load64 hScRo.2.2.2.2.2.2.2.1
                  apply shoff_wp_mul_v; apply shoff_wp_add_v; apply shoff_wp_mul_v
                  apply shoff_wp_add_i; apply shoff_wp_load64 hScRo.2.2.2.2.2.2.2.2.2.2.1
                  apply shoff_wp_mul_v; apply shoff_wp_add_v
                  apply shoff_wp_add_i; apply shoff_wp_load64 hScRo.2.2.2.2.2.2.2.2.2.1
                  apply shoff_wp_mul_v
                  apply shoff_wp_add_i; apply shoff_wp_load64 hSpRo.2.2.2.2.2.2.2.2.2.1
                  apply shoff_wp_mul_v; apply shoff_wp_sub_v
                  apply shoff_wp_add_i; apply shoff_wp_load64 hSpRo.2.2.2.2.2.2.2.2.1
                  apply shoff_wp_mul_v
                  apply shoff_wp_add_i; apply shoff_wp_load64 hScRo.2.2.2.2.2.2.2.2.1
                  apply shoff_wp_mul_v; apply shoff_wp_sub_v
                  let rp := shoffLineRhs sp tNum.toInt tDen.toNat
                  let rc := shoffLineRhs sc tNum.toInt tDen.toNat
                  let nx0 := rp * sc.ny - sp.ny * rc
                  let ny0 := sp.nx * rc - rp * sc.nx
                  let nx1 := if d < 0 then -nx0 else nx0
                  let ny1 := if d < 0 then -ny0 else ny0
                  have ⟨hnx1B, hny1B, hRpBv, hRcBv, hNx0Bv, hNy0Bv⟩ :=
                    shoff_wire_pass1_miter_bvs sp sc tNum tDen
                      hvxP hvyP hnxP hnyP hnsP2 hvxC hvyC hnxC hnyC hnsC2 htNB htD2
                  change -(2 * 2049 * 16384 * 1024 * 1024 : Int) ≤ nx1 ∧
                    nx1 ≤ 2 * 2049 * 16384 * 1024 * 1024 at hnx1B
                  change -(2 * 2049 * 16384 * 1024 * 1024 : Int) ≤ ny1 ∧
                    ny1 ≤ 2 * 2049 * 16384 * 1024 * 1024 at hny1B
                  rw [hRpBv, hRcBv, hNx0Bv, hNy0Bv]
                  clear hRpBv hRcBv hNx0Bv hNy0Bv
                    hvxP hvyP hnxP hnyP hnsP1 hnsP2 hvxC hvyC hnxC hnyC hnsC1 hnsC2
                    hSpRo hRoL hp48 hi48 hRo
                  apply wp_join_group (ts := [i64, i64, i64])
                    (P := fun (xn, yn, ad, ()) m2 =>
                      ml = m2 ∧ xn = BitVec.ofInt 64 nx1 ∧
                      yn = BitVec.ofInt 64 ny1 ∧ ad = BitVec.ofNat 64 d.natAbs)
                  · rintro _Jd ⟨_, _, _, ⟨⟩⟩ _ ⟨rfl, rfl, rfl, rfl⟩
                    let qi := d.natAbs * tDen.toNat
                    let g := Nat.gcd (Nat.gcd qi nx1.natAbs) ny1.natAbs
                    let rx := shoffSDivPos nx1 g
                    let ry := shoffSDivPos ny1 g
                    let rq := qi / g
                    let lim : Int := 32768 * (rq : Int)
                    have hQiAll : 0 < qi ∧ qi ≤ 2 * 1024 * 1024 * 1024 ∧
                        BitVec.ofNat 64 d.natAbs * tDen = BitVec.ofNat 64 qi ∧
                        0 < g ∧ g ≤ qi ∧ 1 ≤ rq ∧ rq ≤ qi ∧
                        BitVec.ofNat 64 qi / BitVec.ofNat 64 g = BitVec.ofNat 64 rq ∧
                        vkabInI64 lim ∧ vkabInI64 (-lim) ∧ vkabInI64 rx ∧ vkabInI64 ry ∧
                        (32768 : BitVec 64) * BitVec.ofNat 64 rq = BitVec.ofInt 64 lim ∧
                        (0 : BitVec 64) - BitVec.ofInt 64 lim = BitVec.ofInt 64 (-lim) :=
                      shoff_wire_pass1_qi_bounds hdNe0 hdB htD1 htD2 hnx1B hny1B
                    rcases hQiAll with ⟨hQiPos, hQiLe, hQiBv, hgPos, hgLe, hrqPos, hrqLe,
                      hRqBv, hLimIn, hNegLimIn, hrxIn, hryIn, hLimBv, hNegLimBv⟩
                    let orad := if 0 < sc.arcR then
                      sc.arcR + shoffSDivPos tNum.toInt tDen.toNat else 0
                    have hRawEq : shoffWireMiterRaw segs tNum.toInt tDen.toNat i =
                        { xNum := rx, yNum := ry, den := rq, arcR := orad } := by
                      unfold shoffWireMiterRaw; dsimp only [orad]
                      rw [hGetSp, hGetSc, ite_eq_right (by omega : g ≠ 0)]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rw [hQiBv]
                        apply wp_call_of_spec; apply hGcdA
                        dsimp only [vals, Arg.val, shoffGcdAbsSpec]
                        have hnx1I : (BitVec.ofInt 64 nx1).toInt = nx1 :=
                          shoff_bv64_ofInt_toInt (by unfold vkabInI64; omega)
                        refine ⟨by rw [hnx1I]; omega, ?_⟩
                        rw [shoff_bv64_ofNat_toNat (by omega), hnx1I]
                        apply wp_call_of_spec; apply hGcdA
                        dsimp only [vals, Arg.val, shoffGcdAbsSpec]
                        have hny1I : (BitVec.ofInt 64 ny1).toInt = ny1 :=
                          shoff_bv64_ofInt_toInt (by unfold vkabInI64; omega)
                        have hg1Le : Nat.gcd qi nx1.natAbs ≤ qi := Nat.gcd_le_left _ hQiPos
                        refine ⟨by rw [hny1I]; omega, ?_⟩
                        rw [shoff_bv64_ofNat_toNat (by omega), hny1I]
                        apply wp_call_of_spec; apply hSdiv
                        dsimp only [vals, Arg.val, shoffSDivPosSpec]
                        refine ⟨by rw [hnx1I]; omega, by rw [hnx1I]; omega,
                          by rw [shoff_bv64_ofNat_toNat (by omega)]; exact hgPos, ?_⟩
                        rw [hnx1I, shoff_bv64_ofNat_toNat (by omega)]
                        apply wp_call_of_spec; apply hSdiv
                        dsimp only [vals, Arg.val, shoffSDivPosSpec]
                        refine ⟨by rw [hny1I]; omega, by rw [hny1I]; omega,
                          by rw [shoff_bv64_ofNat_toNat (by omega)]; exact hgPos, ?_⟩
                        rw [hny1I, shoff_bv64_ofNat_toNat (by omega)]
                        clear hGcdA hnx1I hny1I hg1Le hQiBv hdBv hdIn hdB hnx1B hny1B hSegsV
                        have hIx := shoff_wire_pass1_lim_iff hrxIn hLimIn hNegLimIn
                        have hIy := shoff_wire_pass1_lim_iff hryIn hLimIn hNegLimIn
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              rw [hRqBv, hLimBv, hNegLimBv] at hc
                              exact hF0.val fun h => by
                                have hI := (h i hiLt).2.1; rw [hRawEq] at hI
                                exact (Int.not_le.mpr (hIx.1.mp hc)) hI
                          · ftactic =>
                              rw [hRqBv, hLimBv] at hc
                              exact hF0.val fun h => by
                                have hI := (h i hiLt).2.2.1; rw [hRawEq] at hI
                                exact (Int.not_le.mpr (hIx.2.2.1.mp hc)) hI
                          · ftactic =>
                              rw [hRqBv, hLimBv, hNegLimBv] at hc
                              exact hF0.val fun h => by
                                have hI := (h i hiLt).2.2.2.1; rw [hRawEq] at hI
                                exact (Int.not_le.mpr (hIy.1.mp hc)) hI
                          · ftactic =>
                              rw [hRqBv, hLimBv] at hc
                              exact hF0.val fun h => by
                                have hI := (h i hiLt).2.2.2.2.1; rw [hRawEq] at hI
                                exact (Int.not_le.mpr (hIy.2.2.1.mp hc)) hI
                          ftactic =>
                            rename_i bx1 bx2 by1
                            rw [hRqBv, hLimBv, hNegLimBv] at bx1 by1
                            rw [hRqBv, hLimBv] at bx2 hc
                            have hrxGe := hIx.2.2.2.1.mp bx1; have hrxLe := hIx.2.2.2.2.mp bx2
                            have hryGe := hIy.2.2.2.1.mp by1; have hryLe := hIy.2.2.2.2.mp hc
                            clear bx1 bx2 by1 hc hIx hIy
                            rw [hRqBv]
                            apply wp_call_of_spec; apply hGcdU
                            dsimp only [vals, Arg.val, shoffGcdU64Spec]
                            rw [shoff_bv64_ofNat_toNat (by omega),
                                shoff_bv64_ofNat_toNat (by omega)]
                            let gl := Nat.gcd lCur rq
                            let qdiv := rq / gl
                            have hLcmAll : 0 < gl ∧ gl ≤ rq ∧ gl < 2 ^ 64 ∧
                                1 ≤ qdiv ∧ qdiv ≤ rq ∧
                                BitVec.ofNat 64 rq / BitVec.ofNat 64 gl =
                                  BitVec.ofNat 64 qdiv ∧
                                (1048576 : BitVec 64) / BitVec.ofNat 64 qdiv =
                                  BitVec.ofNat 64 (1048576 / qdiv) :=
                              shoff_wire_pass1_lcm_step hL1 hrqPos (Nat.le_trans hrqLe hQiLe)
                            rcases hLcmAll with ⟨hglPos, hglLe, hglLt, hQdivPos, hQdivLe,
                              hQdivBv, hMaxDivBv⟩
                            have hDivLt : 1048576 / qdiv < 2 ^ 64 :=
                              Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  intro h0; have hT := congrArg BitVec.toNat h0
                                  rw [shoff_bv64_ofNat_toNat hglLt,
                                      show (0 : BitVec 64).toNat = 0 from rfl] at hT
                                  rw [hT] at hglPos; exact Nat.lt_irrefl 0 hglPos
                              · ftactic =>
                                  rw [hQdivBv]; intro h0
                                  have hT := congrArg BitVec.toNat h0
                                  have hQdivLt : qdiv < 2 ^ 64 := Nat.lt_of_le_of_lt hQdivLe
                                    (Nat.lt_of_le_of_lt hrqLe
                                      (Nat.lt_of_le_of_lt hQiLe (by decide)))
                                  rw [shoff_bv64_ofNat_toNat hQdivLt,
                                      show (0 : BitVec 64).toNat = 0 from rfl] at hT
                                  omega
                              · ftactic =>
                                  rw [hQdivBv, hMaxDivBv, shoff_bv64_ofNat_toNat hDivLt,
                                      Nat.mod_eq_of_lt (by omega : lCur < 2 ^ 64)] at hc
                                  exact hF0.val fun h => by
                                    have hI := (h i hiLt).2.2.2.2.2; rw [hRawEq] at hI
                                    exact (Nat.not_le.mpr hc) hI
                              ftactic =>
                                rw [hQdivBv, hMaxDivBv, shoff_bv64_ofNat_toNat hDivLt,
                                    Nat.mod_eq_of_lt (by omega : lCur < 2 ^ 64)] at hc
                                have hLNextLe : lCur * qdiv ≤ shoffMaxCommonDen := by
                                  unfold shoffMaxCommonDen
                                  exact (Nat.le_div_iff_mul_le hQdivPos).mp (by omega)
                                have hLNextPos : 1 ≤ lCur * qdiv := Nat.mul_pos hL1 hQdivPos
                                have hLNextEq :
                                    shoffWireLcmPrefix segs tNum.toInt tDen.toNat (i + 1) =
                                    lCur * qdiv := by
                                  dsimp only [shoffWireLcmPrefix]; rw [hRawEq]
                                  rw [ite_eq_right (by omega : gl ≠ 0)]
                                have hLNextLt : lCur * qdiv < 2 ^ 64 := by
                                  unfold shoffMaxCommonDen at hLNextLe; omega
                                have hLNextBv : BitVec.ofNat 64 lCur * BitVec.ofNat 64 qdiv =
                                    BitVec.ofNat 64 (lCur * qdiv) := by
                                  apply BitVec.eq_of_toNat_eq
                                  rw [BitVec.toNat_mul, shoff_bv64_ofNat_toNat (by omega),
                                      shoff_bv64_ofNat_toNat (by omega),
                                      shoff_bv64_ofNat_toNat hLNextLt,
                                      Nat.mod_eq_of_lt hLNextLt]
                                rw [hQdivBv, hLNextBv]
                                have hOradIn : vkabInI64 orad := by
                                  dsimp only [orad]; split
                                  · rename_i hp; have hAc := hArcC hp
                                    unfold vkabCoordBound at hAc; dsimp only [sc] at hAc ⊢
                                    unfold vkabInI64; omega
                                  · unfold vkabInI64; omega
                                apply wp_join_group (ts := [i64])
                                  (P := fun (v, ()) m2 => ml = m2 ∧ v = BitVec.ofInt 64 orad)
                                · rintro _Jor ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      have hi32 : BitVec.ofNat 64 i * (32 : BitVec 64) =
                                          BitVec.ofNat 64 (32 * i) :=
                                        shoff_bv64_mul_stride_eq (by omega) (by decide)
                                      dsimp only; rw [hi32]
                                      let pI := ptsPtr + BitVec.ofNat 64 (32 * i)
                                      have hSp := shoff_wire_pass1_slots_split ptsPtr
                                        (i := i) (ptsCap := ptsCap) (by omega)
                                      rw [hSp] at hMemL
                                      let pt : ShoffWireOutPtModel :=
                                        { xNum := rx, yNum := ry, den := rq, arcR := orad }
                                      apply shoff_store_wirePt_step (pt := pt)
                                        (by fperm hMemL : (ShoffWord64Slots pI 4 ⋆
                                          (ShoffArrayAt 32 ShoffWireOutPtAt ptsPtr
                                             (rawPts.take i) ⋆
                                           ShoffArraySlots 4
                                             (ptsPtr + BitVec.ofNat 64 (32 * (i + 1)))
                                             (ptsCap - (i + 1)) ⋆ R)) ml)
                                        ⟨hrxIn, hryIn, by dsimp only [pt]; omega, hOradIn⟩
                                      intro m2 hm2
                                      have hNextI := shoff_wire_bv_succ (k := i) (by omega)
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            rw [hNextI, shoff_bv64_ofNat_toNat (by omega),
                                                shoff_bv64_ofNat_toNat (by omega)]; omega
                                        ftactic =>
                                          rw [hNextI, ← hLNextEq]
                                          refine ⟨i + 1, by omega, rfl, rfl,
                                            by rw [hLNextEq]; exact hLNextPos,
                                            by rw [hLNextEq]; exact hLNextLe,
                                            fun k hk => ?_, ?_⟩
                                          · by_cases hki : k < i
                                            · exact hPrev k hki
                                            · have hke : k = i := by omega
                                              subst hke; rw [hGetSp, hGetSc, hRawEq]
                                              exact ⟨hdNe0, hrxGe, hrxLe, hryGe, hryLe,
                                                Nat.le_of_not_lt hc⟩
                                          · have hTk : rawPts.take (i + 1) =
                                                rawPts.take i ++ [pt] := by
                                              rw [shoff_list_take_succ_w rawPts i
                                                (by rw [hRawLen]; exact hiLt)]
                                              simp only [rawPts, List.getElem_map,
                                                List.getElem_range, hRawEq]; rfl
                                            have hTLen : (rawPts.take i).length = i := by
                                              rw [List.length_take, hRawLen]; omega
                                            rw [hTk, shoff_arrayAt_append, hTLen]; fperm hm2
                                · intro _Jor _hJor
                                  clear hPrev hMemL hIH hHold hF0 hLNextBv hLNextEq hLNextLe
                                    hLNextPos hMaxDivBv hQdivBv hQdivLe hQdivPos hglLe hglPos
                                    hGcdU hRqBv hLimBv hNegLimBv hrxGe hrxLe hryGe hryLe hRawEq
                                    hLimIn hNegLimIn hrxIn hryIn hrqPos hrqLe hgPos hgLe
                                  sym =>
                                    fsteps_nogrp; ftactic =>
                                      apply shoff_wp_load64 hScRo.2.2.2.2.2.2.2.2.2.2.2
                                    fsteps_nogrp
                                    · ftactic =>
                                        rw [BitVec.slt_eq_decide,
                                            shoff_bv64_ofInt_toInt hScRo.2.2.2.2.2.1,
                                            show (0 : BitVec 64).toInt = 0 from rfl] at hc
                                        have hPos : 0 < sc.arcR := of_decide_eq_true hc
                                        sym =>
                                          fsteps_nogrp; ftactic =>
                                            apply shoff_wp_load64 hScRo.2.2.2.2.2.2.2.2.2.2.2
                                          fsteps_nogrp
                                          ftactic =>
                                            apply wp_call_of_spec; apply hSdiv
                                            dsimp only [vals, Arg.val, shoffSDivPosSpec]
                                            refine ⟨by omega, by omega, htD1, ?_⟩
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                refine ⟨rfl, ?_⟩; dsimp only [orad]
                                                rw [ite_eq_left hPos, shoff_bv64_ofInt_add]
                                    ftactic =>
                                      rw [BitVec.slt_eq_decide,
                                          shoff_bv64_ofInt_toInt hScRo.2.2.2.2.2.1,
                                          show (0 : BitVec 64).toInt = 0 from rfl] at hc
                                      have hNp : ¬ (0 < sc.arcR) := of_decide_eq_false hc
                                      refine ⟨rfl, ?_⟩; dsimp only [orad]
                                      rw [ite_eq_right hNp]; rfl
                  · intro _Jd _hJd
                    apply shoff_wp_jnz_slt_i
                    · intro hc
                      rw [hdBv, BitVec.slt_eq_decide, shoff_bv64_ofInt_toInt hdIn,
                          show (0 : BitVec 64).toInt = 0 from rfl] at hc
                      have hN := shoff_wire_pass1_neg_bvs (nx0 := nx0) (ny0 := ny0)
                        hdIn (of_decide_eq_true hc)
                      apply shoff_wp_sub_iv; apply shoff_wp_sub_iv; apply shoff_wp_sub_iv
                      apply _hJd; rw [hdBv]; exact ⟨rfl, hN.1, hN.2.1, hN.2.2⟩
                    · intro hc
                      rw [hdBv, BitVec.slt_eq_decide, shoff_bv64_ofInt_toInt hdIn,
                          show (0 : BitVec 64).toInt = 0 from rfl] at hc
                      have hdNn : ¬ (d < 0) := of_decide_eq_false hc
                      apply _hJd; dsimp only [vals, Arg.val]
                      refine ⟨rfl, by dsimp only [nx1]; rw [ite_eq_right hdNn],
                        by dsimp only [ny1]; rw [ite_eq_right hdNn],
                        by rw [hdBv, ← shoff_bv64_ofInt_ofNat]; congr 1; dsimp only [d]; omega⟩
        · intro _Jp _hJp
          have hPB := shoff_wire_pass1_prev_bvs hnEq hiLt hn256
          apply shoff_wp_jnz_eq_i
          · intro hc
            have h0 : i = 0 := by
              have := congrArg BitVec.toNat hc
              rw [shoff_bv64_ofNat_toNat (by omega),
                  show (0 : BitVec 64).toNat = 0 from rfl] at this; exact this
            apply shoff_wp_sub_vi; apply _hJp; exact ⟨rfl, hPB.1 h0⟩
          · intro hc
            have hNe0 : i ≠ 0 := fun h0 => hc (by subst h0; rfl)
            apply shoff_wp_sub_vi; apply _hJp; exact ⟨rfl, hPB.2 hNe0⟩

    · -- Exit: `i = segs.length`
      ftactic =>
        rw [Nat.mod_eq_of_lt (by omega), hnEq] at hc
        have hiEq : i = segs.length := by omega
        subst hiEq
        have hNe0 : BitVec.ofNat 64 resL ≠ 0#64 := fun h0 => by
          have := congrArg BitVec.toNat h0
          have hZ : (0#64 : BitVec 64).toNat = 0 := rfl
          rw [shoff_bv64_ofNat_toNat (by dsimp only [resL]; omega), hZ] at this
          dsimp only [resL] at this; omega
        have hTk : rawPts.take segs.length = rawPts :=
          List.take_of_length_le (by rw [hRawLen]; exact Nat.le_refl _)
        rw [hTk] at hMemL
        exact hHold.val (BitVec.ofNat 64 resL) ml
          ⟨fun _ k hk => hPrev k hk, fun _ => hNe0⟩
          (fun _ => ⟨rfl, hMemL⟩) (fun h => absurd h hNe0)
/-! ## 4. Helper 14 & Export 3 WP (`brep_shoff_wire_pass2`, `brep_shoff_offset_2d_wire_miter`) -/

private theorem shoff_wire_scaled_bnd
    {segs : List ShoffWireSeg2DModel} {tNum : Int} {tDen : Nat}
    (hInV : ShoffWireInputValid segs tNum tDen) (hP1 : ShoffWirePass1Ok segs tNum tDen)
    (k : Nat) (hk : k < segs.length) :
    -(32768 * 1048576 : Int) ≤ (shoffWireScaledPt segs tNum tDen k).xNum ∧
    (shoffWireScaledPt segs tNum tDen k).xNum ≤ 32768 * 1048576 ∧
    -(32768 * 1048576 : Int) ≤ (shoffWireScaledPt segs tNum tDen k).yNum ∧
    (shoffWireScaledPt segs tNum tDen k).yNum ≤ 32768 * 1048576 ∧
    (shoffWireScaledPt segs tNum tDen k).den = shoffWireLcmPrefix segs tNum tDen segs.length := by
  have ⟨hResLPos, hResLLe, hDvd⟩ := shoff_wire_lcm_dvd hInV hP1 segs.length (Nat.le_refl _)
  let resL := shoffWireLcmPrefix segs tNum tDen segs.length
  let raw := shoffWireMiterRaw segs tNum tDen k
  have hK := hP1 k hk
  have hdDvd : raw.den ∣ resL := hDvd k hk
  have hdPos : 0 < raw.den := Nat.pos_of_dvd_of_pos hdDvd hResLPos
  have hMulEq : (resL / raw.den) * raw.den = resL := Nat.div_mul_cancel hdDvd
  have hxB := hK.2.1; have hxB2 := hK.2.2.1; have hyB := hK.2.2.2.1; have hyB2 := hK.2.2.2.2.1
  unfold shoffMiterBound at hxB hxB2 hyB hyB2
  have h1 : (raw.xNum * ((resL / raw.den : Nat) : Int)).natAbs ≤ 32768 * resL := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    have ha : raw.xNum.natAbs ≤ 32768 * raw.den := by dsimp only [raw]; omega
    have hb := Nat.mul_le_mul_right (resL / raw.den) ha
    rw [Nat.mul_assoc, Nat.mul_comm raw.den, hMulEq] at hb; exact hb
  have h2 : (raw.yNum * ((resL / raw.den : Nat) : Int)).natAbs ≤ 32768 * resL := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    have ha : raw.yNum.natAbs ≤ 32768 * raw.den := by dsimp only [raw]; omega
    have hb := Nat.mul_le_mul_right (resL / raw.den) ha
    rw [Nat.mul_assoc, Nat.mul_comm raw.den, hMulEq] at hb; exact hb
  have h1' : (raw.xNum * ((resL / raw.den : Nat) : Int)).natAbs ≤ 32768 * 1048576 :=
    Nat.le_trans h1 (Nat.mul_le_mul_left 32768 hResLLe)
  have h2' : (raw.yNum * ((resL / raw.den : Nat) : Int)).natAbs ≤ 32768 * 1048576 :=
    Nat.le_trans h2 (Nat.mul_le_mul_left 32768 hResLLe)
  dsimp only [raw, resL] at h1' h2' hdPos
  dsimp only [shoffWireScaledPt]
  rw [ite_eq_right (Nat.ne_of_gt hdPos)]
  refine ⟨by omega, by omega, by omega, by omega, rfl⟩

private theorem shoff_wire_i128_eq_of_parts
    {alo ahi : BitVec 64} {v : Int}
    (hAcc : ahi.toInt * (18446744073709551616 : Int) + (alo.toNat : Int) = v) :
    vkabI128OfInt v = ⟨alo.toNat, ahi.toInt⟩ := by
  unfold vkabI128OfInt
  have hAloLt := alo.isLt
  have hEq0 : v = (alo.toNat : Int) + (2 ^ 64 : Int) * ahi.toInt := by omega
  have hMod : ((alo.toNat : Int) + (2 ^ 64 : Int) * ahi.toInt) % (2 ^ 64 : Int) =
      (alo.toNat : Int) := by
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  have hDiv : ((alo.toNat : Int) + (2 ^ 64 : Int) * ahi.toInt - (alo.toNat : Int)) /
      (2 ^ 64 : Int) = ahi.toInt := by
    rw [show (alo.toNat : Int) + (2 ^ 64 : Int) * ahi.toInt - (alo.toNat : Int) =
          ahi.toInt * (2 ^ 64 : Int) by omega, Int.mul_ediv_cancel _ (by decide)]
  rw [hEq0]; dsimp only; rw [hMod, Int.toNat_natCast, hDiv]

private theorem shoff_wire_pass2_write_hdr
    {Γ : Env} {Q : Post [i64]} {X : XPost}
    {outPtr ptsPtr nSegs comL alo ahi : BitVec 64}
    {segs : List ShoffWireSeg2DModel} {tNum : Int} {tDen ptsCap : Nat}
    {R : Mem 64 → Prop} {ml : Mem 64}
    (hnEq : nSegs.toNat = segs.length) (hn256 : segs.length ≤ 256)
    (hComL : comL = BitVec.ofNat 64 (shoffWireLcmPrefix segs tNum tDen segs.length))
    (hResLLe : shoffWireLcmPrefix segs tNum tDen segs.length ≤ shoffMaxCommonDen)
    (hI128 : vkabI128OfInt (shoffWireOutArea2 segs tNum tDen) = ⟨alo.toNat, ahi.toInt⟩)
    (hMemSc : ((ShoffWord64Slots (outPtr + 16#64) 4 ⋆
        ShoffArrayAt 32 ShoffWireOutPtAt ptsPtr (shoffWireScaledPts segs tNum tDen) ⋆
        ShoffArraySlots 4 (ptsPtr + BitVec.ofNat 64 (32 * segs.length))
          (ptsCap - segs.length)) ⋆ R) ml)
    (hk : ∀ m',
      (ShoffWireOutWritten outPtr ptsPtr ptsCap (shoffOffsetWire2D segs tNum tDen) ⋆ R) m' →
      Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var outPtr, Arg.imm 16#64, ()) } fun a =>
       Expr.store (t := i64) (Arg.var nSegs) (Arg.var a.fst) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var outPtr, Arg.imm 24#64, ()) } fun b =>
       Expr.store (t := i64) (Arg.var comL) (Arg.var b.fst) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var outPtr, Arg.imm 32#64, ()) } fun c =>
       Expr.store (t := i64) (Arg.var alo) (Arg.var c.fst) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var outPtr, Arg.imm 40#64, ()) } fun d =>
       Expr.store (t := i64) (Arg.var ahi) (Arg.var d.fst) <|
       Expr.ret (Arg.imm 1#64, ())) ml := by
  have hmW : ((fun mx => ∃ w, cell64 (outPtr + 16#64) w mx) ⋆
      ((fun mx => ∃ w, cell64 (outPtr + 24#64) w mx) ⋆
       ((fun mx => ∃ w, cell64 (outPtr + 32#64) w mx) ⋆
        ((fun mx => ∃ w, cell64 (outPtr + 40#64) w mx) ⋆
         (ShoffArrayAt 32 ShoffWireOutPtAt ptsPtr (shoffWireScaledPts segs tNum tDen) ⋆
          ShoffArraySlots 4 (ptsPtr + BitVec.ofNat 64 (32 * segs.length))
            (ptsCap - segs.length) ⋆ R))))) ml := by
    rw [shoff_word64Slots_4_eq] at hMemSc
    simp only [BitVec.add_assoc] at hMemSc
    have e24 : (16#64 : BitVec 64) + 8#64 = 24#64 := rfl
    have e32 : (16#64 : BitVec 64) + 16#64 = 32#64 := rfl
    have e40 : (16#64 : BitVec 64) + 24#64 = 40#64 := rfl
    simp only [e24, e32, e40] at hMemSc; fperm hMemSc
  have hAdd : ∀ {a b : BitVec 64} {k' : Tup Val [i64] → Expr Val Cont [i64]} {mx : Mem 64},
      wp Γ Q X (k' (a + b, ())) mx →
      wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var a, Arg.imm b, ()) } k') mx := fun h => h
  apply hAdd; apply shoff_wp_store64_slot hmW; intro m3 hm3
  apply hAdd; apply shoff_wp_store64_step hm3; intro m4 hm4
  apply hAdd; apply shoff_wp_store64_step hm4; intro m5 hm5
  apply hAdd; apply shoff_wp_store64_step hm5; intro m6 hm6
  apply hk m6
  apply shoff_sep_weaken_l _ (fun _ hC =>
    ⟨by simp [shoffOffsetWire2D, shoffWireScaledPts]; omega,
     by simp [shoffOffsetWire2D]; unfold shoffMaxCommonDen at hResLLe; omega,
     by simp [shoffOffsetWire2D, hI128]; exact alo.isLt,
     by simp [shoffOffsetWire2D, hI128]; exact ⟨ahi.le_toInt, ahi.toInt_lt⟩, hC⟩)
  simp only [shoffOffsetWire2D, hI128]
  have hSL : (shoffWireScaledPts segs tNum tDen).length = segs.length := by
    simp [shoffWireScaledPts]
  rw [hSL, show BitVec.ofNat 64 segs.length = nSegs from BitVec.eq_of_toNat_eq
        (by rw [shoff_bv64_ofNat_toNat (by omega), hnEq]),
      show BitVec.ofNat 64 (shoffWireLcmPrefix segs tNum tDen segs.length) = comL from hComL.symm,
      BitVec.ofNat_toNat, BitVec.ofInt_toInt]
  fperm hm6

private theorem shoff_wire_area_pos_of_hi_pos {alo ahi : BitVec 64} {v : Int}
    (hhiNn : 0 ≤ ahi.toInt) (hhiNe0 : ahi.toInt ≠ 0)
    (hA2 : ahi.toInt * (18446744073709551616 : Int) + (alo.toNat : Int) = v) : 0 < v := by
  have hhi1 : (1 : Int) ≤ ahi.toInt := by omega
  have h1 : (18446744073709551616 : Int) ≤ ahi.toInt * 18446744073709551616 := by
    have := Int.mul_le_mul_of_nonneg_right hhi1 (by decide : (0 : Int) ≤ 18446744073709551616)
    simpa using this
  have hSum := Int.add_le_add h1 (Int.natCast_nonneg alo.toNat)
  rw [hA2] at hSum; omega

private theorem shoff_wire_pass2_j_bvs {k n : Nat} (_hkLt : k < n) (hn256 : n ≤ 256) :
    (k + 1 < n → BitVec.ofNat 64 k + (1 : BitVec 64) =
      BitVec.ofNat 64 (if k + 1 < n then k + 1 else 0)) ∧
    (¬ (k + 1 < n) → (0 : BitVec 64) =
      BitVec.ofNat 64 (if k + 1 < n then k + 1 else 0)) := by
  refine ⟨fun h => ?_, fun h => by rw [ite_eq_right h]; rfl⟩
  rw [ite_eq_left h]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, shoff_bv64_ofNat_toNat (by omega),
      show (1 : BitVec 64).toNat = 1 from rfl,
      shoff_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem shoff_wire_pass2_acc_bnds {k : Nat} {acc px py qx qy : Int}
    (hk256 : k ≤ 256)
    (hAccLo : -(k : Int) * (2 * (32768 * 1048576) * (32768 * 1048576)) ≤ acc)
    (hAccHi : acc ≤ (k : Int) * (2 * (32768 * 1048576) * (32768 * 1048576)))
    (hpx : -(32768 * 1048576 : Int) ≤ px ∧ px ≤ 32768 * 1048576)
    (hpy : -(32768 * 1048576 : Int) ≤ py ∧ py ≤ 32768 * 1048576)
    (hqx : -(32768 * 1048576 : Int) ≤ qx ∧ qx ≤ 32768 * 1048576)
    (hqy : -(32768 * 1048576 : Int) ≤ qy ∧ qy ≤ 32768 * 1048576) :
    (-(256 * (2 * (32768 * 1048576) * (32768 * 1048576)) : Int) ≤ acc ∧
      acc ≤ 256 * (2 * (32768 * 1048576) * (32768 * 1048576))) ∧
    (-(32768 * 1048576 * (32768 * 1048576) : Int) ≤ px * qy ∧
      px * qy ≤ 32768 * 1048576 * (32768 * 1048576)) ∧
    (-(32768 * 1048576 * (32768 * 1048576) : Int) ≤ qx * py ∧
      qx * py ≤ 32768 * 1048576 * (32768 * 1048576)) := by
  have hK : (k : Int) ≤ (256 : Int) := Int.ofNat_le.mpr hk256
  have hMul := Int.mul_le_mul_of_nonneg_right hK
    (by decide : (0 : Int) ≤ 2 * (32768 * 1048576) * (32768 * 1048576))
  have hNegMul : -(256 * (2 * (32768 * 1048576) * (32768 * 1048576)) : Int) ≤
      -(k : Int) * (2 * (32768 * 1048576) * (32768 * 1048576)) := by
    rw [Int.neg_mul]; exact Int.neg_le_neg hMul
  exact ⟨⟨Int.le_trans hNegMul hAccLo, Int.le_trans hAccHi hMul⟩,
    shoff_in_range_prod (A := 32768 * 1048576) (B := 32768 * 1048576) hpx hqy,
    shoff_in_range_prod (A := 32768 * 1048576) (B := 32768 * 1048576) hqx hpy⟩

private theorem shoff_mul48_bv {k : Nat} (hk : k < 2 ^ 50) :
    BitVec.ofNat 64 k * (48 : BitVec 64) = BitVec.ofNat 64 (48 * k) :=
  shoff_bv64_mul_stride_eq hk (by decide)

private theorem shoff_mul32_bv {k : Nat} (hk : k < 2 ^ 50) :
    BitVec.ofNat 64 k * (32 : BitVec 64) = BitVec.ofNat 64 (32 * k) :=
  shoff_bv64_mul_stride_eq hk (by decide)

/-- 14. `brep_shoff_wire_pass2`: rescaling to common LCM, strict edge non-inversion, &
exact 128-bit positive signed doubled area WP proof. -/
public theorem shoff_wire_pass2_wp (Γ : Env)
    (hMulHi : Γ.Has "brep_shoff_mul128_hi" shoffMul128HiSpec) :
    ∀ xs m Q X, shoffWirePass2Spec xs m Q X →
      Func.wp Γ brep_shoff_wire_pass2.body xs m Q X := by
  dsimp only [brep_shoff_wire_pass2, shoffWirePass2Spec]
  rintro ⟨segsPtr, nSegs, comL, outPtr, ⟨⟩⟩ m Q X
    ⟨segs, tNum, tDen, ptsCap, ptsPtr, R, hnEq, hCap, hComL, hInV, hP1, hMem, hRo, hQ⟩
  dsimp only at hnEq hComL hMem hRo
  let rawPts := (List.range segs.length).map (shoffWireMiterRaw segs tNum tDen)
  let scaledPts := shoffWireScaledPts segs tNum tDen
  let resL := shoffWireLcmPrefix segs tNum tDen segs.length
  have hRawLen : rawPts.length = segs.length := by simp [rawPts]
  have hScLen : scaledPts.length = segs.length := by simp [scaledPts, shoffWireScaledPts]
  have hHold : ShoffHoldPost (∀ rc m',
      (rc = 1#64 ↔ ShoffWirePass2Ok segs tNum tDen) →
      (rc = 1#64 →
        (ShoffWireOutWritten outPtr ptsPtr ptsCap (shoffOffsetWire2D segs tNum tDen) ⋆ R) m') →
      (rc ≠ 1#64 → rc = 3#64 ∧ (ShoffWireOutSlots outPtr ptsPtr ptsCap ⋆ R) m') →
      Q (rc, ()) m') := ⟨hQ⟩
  clear hQ
  have ⟨hResLPos, hResLLe, hDvd⟩ := shoff_wire_lcm_dvd hInV hP1 segs.length (Nat.le_refl _)
  have hScaledBnd := shoff_wire_scaled_bnd hInV hP1
  rcases hInV with ⟨hn3, hn256, _, _, _, _, hSegsV⟩
  unfold shoffMaxWireSegs at hn256
  have hHdr0 := shoff_wireOutHdr_frame hMem fun mR hR => (hRo mR hR).2
  dsimp only [Func.wp, brep_shoff_wire_pass2_body]
  sym =>
    fsteps_nogrp; ftactic => apply shoff_wp_load64 hHdr0.2.2.1
    fsteps_nogrp
    ftactic =>
      -- Loop 1: rescale `rawPts` -> `scaledPts` in-place
      floop_inv
        (inv := fun (iBv, ()) ml =>
          ∃ (i : Nat) (hiLe : i ≤ segs.length),
            iBv = BitVec.ofNat 64 i ∧
            ((ShoffWord64Slots (outPtr + 16#64) 4 ⋆
              ShoffArrayAt 32 ShoffWireOutPtAt ptsPtr (scaledPts.take i) ⋆
              ShoffArrayAt 32 ShoffWireOutPtAt (ptsPtr + BitVec.ofNat 64 (32 * i)) (rawPts.drop i) ⋆
              ShoffArraySlots 4 (ptsPtr + BitVec.ofNat 64 (32 * segs.length))
                (ptsCap - segs.length)) ⋆ R) ml)
        (μ := fun (iBv, ()) => segs.length - iBv.toNat)
      · fjump
        refine ⟨0, Nat.zero_le _, rfl, ?_⟩
        simp only [List.take_zero, ShoffArrayAt, Nat.mul_zero, List.drop_zero]
        have h0 : ptsPtr + BitVec.ofNat 64 0 = ptsPtr := by simp
        rw [h0]; exact shoff_sep_weaken_l hMem fun _ h => by fperm h
      rename_i ml hIH1 i hiLe hEqI hMem1
      subst hEqI
      sym =>
        fsteps_nogrp
        · -- Loop 1 body: rescale `pts[i]` from `rawPts[i]` to `scaledPts[i]`
          ftactic =>
            rw [Nat.mod_eq_of_lt (by omega), hnEq] at hc
            have hiLt : i < segs.length := hc; clear hc
            have hi32 : BitVec.ofNat 64 i * (32 : BitVec 64) = BitVec.ofNat 64 (32 * i) :=
              shoff_bv64_mul_stride_eq (by omega) (by decide)
            have hDrop : rawPts.drop i =
                (shoffWireMiterRaw segs tNum tDen i) :: rawPts.drop (i + 1) := by
              rw [shoff_list_drop_eq_cons rawPts i (by rw [hRawLen]; exact hiLt)]
              simp [rawPts]
            rw [hDrop] at hMem1
            simp only [ShoffArrayAt] at hMem1
            rw [shoff_bv64_stride_add ptsPtr 32 i] at hMem1
            let raw := shoffWireMiterRaw segs tNum tDen i
            let scPt := shoffWireScaledPt segs tNum tDen i
            let pI := ptsPtr + BitVec.ofNat 64 (32 * i)
            let Rest := (ShoffWord64Slots (outPtr + 16#64) 4 ⋆
              ShoffArrayAt 32 ShoffWireOutPtAt ptsPtr (scaledPts.take i) ⋆
              ShoffArrayAt 32 ShoffWireOutPtAt (ptsPtr + BitVec.ofNat 64 (32 * (i + 1)))
                (rawPts.drop (i + 1)) ⋆
              ShoffArraySlots 4 (ptsPtr + BitVec.ofNat 64 (32 * segs.length))
                (ptsCap - segs.length)) ⋆ R
            have hPtM : (ShoffWireOutPtAt pI raw ⋆ Rest) ml := by dsimp only [Rest, pI]; fperm hMem1
            obtain ⟨m1, m2, hu, hdj, ⟨_, _, hDenLt, hArcIn, hPtC⟩, hR2⟩ := sep_iff.mp hPtM
            have hC0 : ((cell64 pI (BitVec.ofInt 64 raw.xNum) ⋆
                cell64 (pI + 8#64) (BitVec.ofInt 64 raw.yNum) ⋆
                cell64 (pI + 16#64) (BitVec.ofNat 64 raw.den) ⋆
                cell64 (pI + 24#64) (BitVec.ofInt 64 raw.arcR)) ⋆ Rest) ml :=
              sep_iff.mpr ⟨m1, m2, hu, hdj, hPtC, hR2⟩
            have lDen := loadVal_cell64 (fperm% hC0 : (cell64 (pI + 16#64) _ ⋆ _) ml)
            have lX := loadVal_cell64 (fperm% hC0 : (cell64 pI _ ⋆ _) ml)
            have lY := loadVal_cell64 (fperm% hC0 : (cell64 (pI + 8#64) _ ⋆ _) ml)
            have hDenPos : 0 < raw.den := Nat.pos_of_dvd_of_pos (hDvd i hiLt) hResLPos
            have hMulBv : comL / BitVec.ofNat 64 raw.den = BitVec.ofNat 64 (resL / raw.den) := by
              rw [hComL]; apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_udiv, shoff_bv64_ofNat_toNat (by omega),
                  shoff_bv64_ofNat_toNat hDenLt,
                  shoff_bv64_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
            have hScB := hScaledBnd i hiLt
            have hXNew : BitVec.ofInt 64 raw.xNum * (comL / BitVec.ofNat 64 raw.den) =
                BitVec.ofInt 64 scPt.xNum := by
              rw [hMulBv, ← shoff_bv64_ofInt_ofNat (resL / raw.den), shoff_bv64_ofInt_mul]
              dsimp only [scPt, shoffWireScaledPt]; rw [ite_eq_right (by omega : raw.den ≠ 0)]
            have hYNew : BitVec.ofInt 64 raw.yNum * (comL / BitVec.ofNat 64 raw.den) =
                BitVec.ofInt 64 scPt.yNum := by
              rw [hMulBv, ← shoff_bv64_ofInt_ofNat (resL / raw.den), shoff_bv64_ofInt_mul]
              dsimp only [scPt, shoffWireScaledPt]; rw [ite_eq_right (by omega : raw.den ≠ 0)]
            have hNextI := shoff_wire_bv_succ (k := i) (by omega)
            have hDenNe0 : BitVec.ofNat 64 raw.den ≠ (0 : BitVec 64) := fun h0 => by
              have hT := congrArg BitVec.toNat h0
              have hZ : (0 : BitVec 64).toNat = 0 := rfl
              rw [shoff_bv64_ofNat_toNat hDenLt, hZ] at hT; omega
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rw [hNextI, shoff_bv64_ofNat_toNat (by omega),
                      shoff_bv64_ofNat_toNat (by omega)]; omega
              ftactic =>
                rename_i m5 hm5
                rw [hNextI]
                refine ⟨i + 1, by omega, rfl, ?_⟩
                have hPtOk : (ShoffWireOutPtAt pI scPt ⋆ Rest) m5 := by
                  have hDenEq :
                      scPt.den = shoffWireLcmPrefix segs tNum tDen segs.length := hScB.2.2.2.2
                  have hArcEq : scPt.arcR = raw.arcR := rfl
                  rw [hXNew, hYNew, hComL, ← hDenEq, ← hArcEq] at hm5
                  apply shoff_sep_weaken_l (by fperm hm5) fun _ hC =>
                    ⟨by unfold vkabInI64; dsimp only [scPt]; omega,
                     by unfold vkabInI64; dsimp only [scPt]; omega,
                     by rw [hDenEq]; omega,
                     by rw [hArcEq]; exact hArcIn, hC⟩
                have hTk : scaledPts.take (i + 1) = scaledPts.take i ++ [scPt] := by
                  rw [shoff_list_take_succ_w scaledPts i (by rw [hScLen]; exact hiLt)]
                  simp [scaledPts, shoffWireScaledPts, scPt]
                have hTLen : (scaledPts.take i).length = i := by
                  rw [List.length_take, hScLen]; omega
                rw [hTk, shoff_arrayAt_append, hTLen]
                dsimp only [Rest, pI] at hPtOk; fperm hPtOk

        · -- Loop 1 done (`i = segs.length`): enter Loop 2 (non-inversion + 128-bit area)
          ftactic =>
            rw [Nat.mod_eq_of_lt (by omega), hnEq] at hc
            have hiEq : i = segs.length := by omega
            subst hiEq
            have hTk : scaledPts.take segs.length = scaledPts :=
              List.take_of_length_le (by rw [hScLen]; exact Nat.le_refl _)
            have hDr : rawPts.drop segs.length = [] :=
              List.drop_of_length_le (by rw [hRawLen]; exact Nat.le_refl _)
            rw [hTk, hDr] at hMem1
            simp only [ShoffArrayAt] at hMem1
            have hMemSc : ((ShoffWord64Slots (outPtr + 16#64) 4 ⋆
                ShoffArrayAt 32 ShoffWireOutPtAt ptsPtr scaledPts ⋆
                ShoffArraySlots 4 (ptsPtr + BitVec.ofNat 64 (32 * segs.length))
                  (ptsCap - segs.length)) ⋆ R) ml := by fperm hMem1
            have hToSlots : (ShoffWireOutSlots outPtr ptsPtr ptsCap ⋆ R) ml := by
              have hS1 : ((ShoffArrayAt 32 ShoffWireOutPtAt ptsPtr (scaledPts.take segs.length) ⋆
                  ShoffArraySlots 4 (ptsPtr + BitVec.ofNat 64 (32 * segs.length))
                    (ptsCap - segs.length)) ⋆ (ShoffWord64Slots (outPtr + 16#64) 4 ⋆ R)) ml := by
                rw [hTk]; fperm hMemSc
              have hS2 := shoff_wirePts_restore (by rw [hScLen]; exact Nat.le_refl _)
                (by rw [hScLen]; exact hCap) hS1
              unfold ShoffWireOutSlots; fperm hS2
            have hF3 : ShoffHoldPost (¬ ShoffWirePass2Ok segs tNum tDen → Q (3#64, ()) ml) :=
              ⟨fun hN => hHold.val 3#64 ml (shoff_fail3_iff hN) (fun h => absurd h (by decide))
                (fun _ => ⟨rfl, hToSlots⟩)⟩
            -- Loop 2 (C0 loop vars ordered `(i, alo, ahi)`)
            floop_inv
              (inv := fun (kBv, alo, ahi, ()) m2 =>
                ∃ (k : Nat) (hkLe : k ≤ segs.length) (acc : Int),
                  ml = m2 ∧ kBv = BitVec.ofNat 64 k ∧
                  ahi.toInt * (2 ^ 64 : Int) + (alo.toNat : Int) = acc ∧
                  -(k : Int) * (2 * (32768 * 1048576) * (32768 * 1048576)) ≤ acc ∧
                  acc ≤ (k : Int) * (2 * (32768 * 1048576) * (32768 * 1048576)) ∧
                  shoffWireOutArea2Aux scaledPts (segs.length - k) acc =
                    shoffWireOutArea2 segs tNum tDen ∧
                  ∀ (r : Nat) (hr : r < k),
                    let j := if r + 1 < segs.length then r + 1 else 0
                    let sr := segs[r]'(Nat.lt_of_lt_of_le hr hkLe)
                    let sj := segs.getD j default
                    let pr := shoffWireScaledPt segs tNum tDen r
                    let pj := shoffWireScaledPt segs tNum tDen j
                    0 < (pj.xNum - pr.xNum) * (sj.vx - sr.vx) +
                      (pj.yNum - pr.yNum) * (sj.vy - sr.vy))
              (μ := fun (kBv, _, _, ()) => segs.length - kBv.toNat)
            · fjump
              refine ⟨0, Nat.zero_le _, 0, rfl, rfl, by rfl, by omega, by omega,
                by simp [shoffWireOutArea2, scaledPts], fun _ hr => by omega⟩
            rename_i m2 hIH2 k hkLe acc hm2 hEqK hAccEq hAccLo hAccHi hAreaEq hPrev2
            subst hm2; subst hEqK
            sym =>
              fsteps_nogrp
              · -- Loop 2 body: `k < segs.length`
                ftactic =>
                  rw [Nat.mod_eq_of_lt (by omega), hnEq] at hc
                  have hkLt : k < segs.length := hc; clear hc
                  let j := if k + 1 < segs.length then k + 1 else 0
                  have hjLt : j < segs.length := by dsimp only [j]; split <;> omega
                  apply wp_join_group (ts := [i64])
                    (P := fun (v, ()) m2 => ml = m2 ∧ v = BitVec.ofNat 64 j)
                  · rintro _Jj ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                    have hRoL := shoff_wireSegs_frame hMemSc fun mR hR => (hRo mR hR).1
                    let sk := segs[k]'hkLt
                    let sj := segs[j]'hjLt
                    let pk := shoffWireScaledPt segs tNum tDen k
                    let pj := shoffWireScaledPt segs tNum tDen j
                    have hGetSj : segs.getD j default = sj := by
                      simp only [List.getD, List.getElem?_eq_getElem hjLt, Option.getD_some, sj]
                    have hPkEq : scaledPts[k]'(by rw [hScLen]; exact hkLt) = pk := by
                      simp [scaledPts, shoffWireScaledPts, pk]
                    have hPjEq : scaledPts[j]'(by rw [hScLen]; exact hjLt) = pj := by
                      simp [scaledPts, shoffWireScaledPts, pj]
                    have hGetPk : scaledPts.getD k default = pk := by
                      simp [List.getD, List.getElem?_eq_getElem (by rw [hScLen]; exact hkLt), hPkEq]
                    have hGetPj : scaledPts.getD j default = pj := by
                      simp [List.getD, List.getElem?_eq_getElem (by rw [hScLen]; exact hjLt), hPjEq]
                    have hLdPk := shoff_arrayAt_wirePt_loads (by fperm hMemSc) k
                      (by rw [hScLen]; exact hkLt)
                    have hLdPj := shoff_arrayAt_wirePt_loads (by fperm hMemSc) j
                      (by rw [hScLen]; exact hjLt)
                    rw [hPkEq] at hLdPk; rw [hPjEq] at hLdPj
                    have hk48 := shoff_mul48_bv (k := k) (by omega)
                    have hj48 := shoff_mul48_bv (k := j) (by omega)
                    have hk32 := shoff_mul32_bv (k := k) (by omega)
                    have hj32 := shoff_mul32_bv (k := j) (by omega)
                    have hSkRo := hRoL.2 k hkLt; have hSjRo := hRoL.2 j hjLt
                    have hPkB := hScaledBnd k hkLt; have hPjB := hScaledBnd j hjLt
                    have hSkV := hSegsV k hkLt; have hSjV := hSegsV j hjLt
                    have hDotIn : vkabInI64 ((pj.xNum - pk.xNum) * (sj.vx - sk.vx) +
                        (pj.yNum - pk.yNum) * (sj.vy - sk.vy)) := by
                      have hvxK := hSkV.1; have hvyK := hSkV.2.1
                      have hvxJ := hSjV.1; have hvyJ := hSjV.2.1
                      unfold vkabInCoord vkabCoordBound at hvxK hvyK hvxJ hvyJ
                      have p1 := shoff_in_range_prod (A := 2 * 32768 * 1048576) (B := 32768)
                        (a := pj.xNum - pk.xNum) (b := sj.vx - sk.vx)
                        (by dsimp only [pk, pj] at hPkB hPjB ⊢; omega)
                        (by dsimp only [sk, sj] at hvxK hvxJ ⊢; omega)
                      have p2 := shoff_in_range_prod (A := 2 * 32768 * 1048576) (B := 32768)
                        (a := pj.yNum - pk.yNum) (b := sj.vy - sk.vy)
                        (by dsimp only [pk, pj] at hPkB hPjB ⊢; omega)
                        (by dsimp only [sk, sj] at hvyK hvyJ ⊢; omega)
                      unfold vkabInI64; omega
                    have hDotBv : (BitVec.ofInt 64 pj.xNum - BitVec.ofInt 64 pk.xNum) *
                        (BitVec.ofInt 64 sj.vx - BitVec.ofInt 64 sk.vx) +
                        (BitVec.ofInt 64 pj.yNum - BitVec.ofInt 64 pk.yNum) *
                        (BitVec.ofInt 64 sj.vy - BitVec.ofInt 64 sk.vy) =
                        BitVec.ofInt 64 ((pj.xNum - pk.xNum) * (sj.vx - sk.vx) +
                          (pj.yNum - pk.yNum) * (sj.vy - sk.vy)) := by
                      simp only [shoff_bv64_ofInt_sub, shoff_bv64_ofInt_mul, shoff_bv64_ofInt_add]
                    have lvxK := hSkRo.2.2.2.2.2.2.1; have lvyK := hSkRo.2.2.2.2.2.2.2.1
                    have lvxJ := hSjRo.2.2.2.2.2.2.1; have lvyJ := hSjRo.2.2.2.2.2.2.2.1
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        dsimp only; rw [hj48]; apply shoff_wp_load64 lvxJ
                        sym =>
                          fsteps_nogrp; ftactic => dsimp only; rw [hk48]; apply shoff_wp_load64 lvxK
                          fsteps_nogrp; ftactic => dsimp only; rw [hj48]; apply shoff_wp_load64 lvyJ
                          fsteps_nogrp; ftactic => dsimp only; rw [hk48]; apply shoff_wp_load64 lvyK
                          fsteps_nogrp; ftactic =>
                            dsimp only; rw [hk32]; apply shoff_wp_load64 hLdPk.1
                          fsteps_nogrp; ftactic =>
                            dsimp only; rw [hk32]; apply shoff_wp_load64 hLdPk.2
                          fsteps_nogrp; ftactic =>
                            dsimp only; rw [hj32]; apply shoff_wp_load64 hLdPj.1
                          fsteps_nogrp; ftactic =>
                            dsimp only; rw [hj32]; apply shoff_wp_load64 hLdPj.2
                          fsteps_nogrp
                          · ftactic =>
                              rw [hDotBv, BitVec.sle_eq_decide, shoff_bv64_ofInt_toInt hDotIn] at hc
                              have hLe : (pj.xNum - pk.xNum) * (sj.vx - sk.vx) +
                                  (pj.yNum - pk.yNum) * (sj.vy - sk.vy) ≤ 0 := by simpa using hc
                              exact hF3.val fun h => by
                                have hK := h.2 k hkLt; dsimp only at hK; rw [hGetSj] at hK
                                dsimp only [sk, sj, pk, pj, j] at hLe hK; omega
                          ftactic =>
                            rw [hDotBv, BitVec.sle_eq_decide, shoff_bv64_ofInt_toInt hDotIn] at hc
                            have hNonInv : 0 < (pj.xNum - pk.xNum) * (sj.vx - sk.vx) +
                                (pj.yNum - pk.yNum) * (sj.vy - sk.vy) := by simp at hc; omega
                            clear hc hDotBv hDotIn hSkRo hSjRo hLdPk hLdPj hk48 hj48 hk32 hj32
                              hRoL hSkV hSjV lvxK lvyK lvxJ lvyJ
                            have hpkX : (BitVec.ofInt 64 pk.xNum).toInt = pk.xNum :=
                              shoff_bv64_ofInt_toInt (by unfold vkabInI64; dsimp only [pk]; omega)
                            have hpkY : (BitVec.ofInt 64 pk.yNum).toInt = pk.yNum :=
                              shoff_bv64_ofInt_toInt (by unfold vkabInI64; dsimp only [pk]; omega)
                            have hpjX : (BitVec.ofInt 64 pj.xNum).toInt = pj.xNum :=
                              shoff_bv64_ofInt_toInt (by unfold vkabInI64; dsimp only [pj]; omega)
                            have hpjY : (BitVec.ofInt 64 pj.yNum).toInt = pj.yNum :=
                              shoff_bv64_ofInt_toInt (by unfold vkabInI64; dsimp only [pj]; omega)
                            apply wp_call_of_spec; apply hMulHi
                            dsimp only [vals, Arg.val, shoffMul128HiSpec]
                            rw [hpkX, hpjY]
                            let p1 := BitVec.ofInt 64 pk.xNum * BitVec.ofInt 64 pj.yNum
                            let nlo1 := alo + p1
                            let carry : BitVec 64 := if nlo1.toNat < alo.toNat then 1#64 else 0#64
                            apply wp_join_group (ts := [i64])
                              (P := fun (v, ()) m2 => ml = m2 ∧ v = carry)
                            · rintro _Jc ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                              let nahi1 :=
                                ahi + BitVec.ofInt 64 (vkabMul128Hi pk.xNum pj.yNum) + carry
                              have ⟨hAccBnd, hP1B, hP2B⟩ := shoff_wire_pass2_acc_bnds
                                (Nat.le_trans hkLe hn256) hAccLo hAccHi
                                (px := pk.xNum) (py := pk.yNum) (qx := pj.xNum) (qy := pj.yNum)
                                ⟨hPkB.1, hPkB.2.1⟩ ⟨hPkB.2.2.1, hPkB.2.2.2.1⟩
                                ⟨hPjB.1, hPjB.2.1⟩ ⟨hPjB.2.2.1, hPjB.2.2.2.1⟩
                              have hAcc1 := shoff_i128_add_mul hAccEq
                                (by omega) (by dsimp only [pk]; omega) (by dsimp only [pj]; omega)
                                (a := pk.xNum) (b := pj.yNum)
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  apply wp_call_of_spec; apply hMulHi
                                  dsimp only [vals, Arg.val, shoffMul128HiSpec]
                                  rw [hpjX, hpkY]
                                  let p2 := BitVec.ofInt 64 pj.xNum * BitVec.ofInt 64 pk.yNum
                                  let borrow : BitVec 64 :=
                                    if nlo1.toNat < p2.toNat then 1#64 else 0#64
                                  apply wp_join_group (ts := [i64])
                                    (P := fun (v, ()) m2 => ml = m2 ∧ v = borrow)
                                  · rintro _Jb ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                                    let nlo2 := nlo1 - p2
                                    let nahi2 := nahi1 -
                                      BitVec.ofInt 64 (vkabMul128Hi pj.xNum pk.yNum) - borrow
                                    have hAcc2 := shoff_i128_sub_mul hAcc1
                                      (by omega) (by dsimp only [pj]; omega)
                                      (by dsimp only [pk]; omega) (a := pj.xNum) (b := pk.yNum)
                                    have hNextK := shoff_wire_bv_succ (k := k) (by omega)
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          rw [hNextK, shoff_bv64_ofNat_toNat (by omega),
                                              shoff_bv64_ofNat_toNat (by omega)]; omega
                                      ftactic =>
                                        rw [hNextK]
                                        let term := pk.xNum * pj.yNum - pj.xNum * pk.yNum
                                        have hBnd2 := shoff_step_bound hAccLo hAccHi
                                          (t := term) (by omega) (by omega)
                                        refine ⟨k + 1, by omega, acc + term, rfl, rfl,
                                          by change nahi2.toInt * (2 ^ 64 : Int) +
                                               (nlo2.toNat : Int) = _
                                             exact hAcc2.trans (by omega),
                                          hBnd2.1, hBnd2.2, ?_, fun r hr => ?_⟩
                                        · have hSub : segs.length - k =
                                              (segs.length - (k + 1)) + 1 := by omega
                                          rw [hSub] at hAreaEq
                                          dsimp only [shoffWireOutArea2Aux] at hAreaEq
                                          have hIdx : scaledPts.length -
                                              (segs.length - (k + 1) + 1) = k := by
                                            rw [hScLen]; omega
                                          rw [hIdx, hScLen, hGetPk, hGetPj] at hAreaEq
                                          exact hAreaEq
                                        · by_cases hrk : r < k
                                          · exact hPrev2 r hrk
                                          · have hre : r = k := by omega
                                            subst hre; rw [hGetSj]; exact hNonInv
                                  · intro _Jb _hJb
                                    clear hPrev2 hAreaEq hAccLo hAccHi hAccEq hAcc1 hP1B hP2B
                                      hNonInv hIH2 hF3 hHold hMemSc hToSlots hMem1 hRo hSegsV
                                      hScaledBnd
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          change nlo1.toNat < p2.toNat at hc
                                          refine ⟨rfl, ?_⟩; dsimp only [borrow]
                                          rw [ite_eq_left hc]; rfl
                                      ftactic =>
                                        change ¬ nlo1.toNat < p2.toNat at hc
                                        refine ⟨rfl, ?_⟩; dsimp only [borrow]
                                        rw [ite_eq_right hc]; rfl
                            · intro _Jc _hJc
                              clear hPrev2 hAreaEq hAccLo hAccHi hAccEq hNonInv
                                hIH2 hF3 hHold hMemSc hToSlots hMem1 hRo hSegsV hScaledBnd
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    change nlo1.toNat < alo.toNat at hc
                                    refine ⟨rfl, ?_⟩; dsimp only [carry]; rw [ite_eq_left hc]; rfl
                                ftactic =>
                                  change ¬ nlo1.toNat < alo.toNat at hc
                                  refine ⟨rfl, ?_⟩; dsimp only [carry]; rw [ite_eq_right hc]; rfl
                  · intro _Jj _hJj
                    have hJB := shoff_wire_pass2_j_bvs hkLt hn256
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          rw [show BitVec.toNat (1 : BitVec 64) = 1 from rfl,
                              Nat.mod_eq_of_lt (by omega), hnEq] at hc
                          exact ⟨rfl, hJB.1 hc⟩
                      ftactic =>
                        rw [show BitVec.toNat (1 : BitVec 64) = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega), hnEq] at hc
                        exact ⟨rfl, hJB.2 hc⟩
              · -- Loop 2 done (`k = segs.length`) & `ahi < 0`
                ftactic =>
                  rename_i hkC
                  rw [Nat.mod_eq_of_lt (by omega), hnEq] at hkC
                  have hkEq : k = segs.length := by omega
                  subst hkEq; rw [Nat.sub_self] at hAreaEq
                  dsimp only [shoffWireOutArea2Aux] at hAreaEq
                  have hA2 : ahi.toInt * (18446744073709551616 : Int) + (alo.toNat : Int) =
                      shoffWireOutArea2 segs tNum tDen := hAccEq.trans hAreaEq
                  have hAloLt := alo.isLt
                  rw [BitVec.slt_eq_decide] at hc
                  have hNeg : ahi.toInt < 0 := by simpa using hc
                  exact hF3.val fun h => by have := h.1; omega
              · -- Loop 2 done (`k = segs.length`) & `¬ (ahi < 0)`: check `ahi == 0 && alo == 0`
                ftactic =>
                  rename_i hkC
                  rw [Nat.mod_eq_of_lt (by omega), hnEq] at hkC
                  have hkEq : k = segs.length := by omega
                  subst hkEq; rw [Nat.sub_self] at hAreaEq
                  dsimp only [shoffWireOutArea2Aux] at hAreaEq
                  have hA2 : ahi.toInt * (18446744073709551616 : Int) + (alo.toNat : Int) =
                      shoffWireOutArea2 segs tNum tDen := hAccEq.trans hAreaEq
                  have hAloLt := alo.isLt
                  rw [BitVec.slt_eq_decide] at hc
                  have hhiNn : 0 ≤ ahi.toInt := by simp at hc; omega
                  clear hkC hc
                  apply wp_join_group (ts := [])
                    (P := fun () m2 => ml = m2 ∧ 0 < shoffWireOutArea2 segs tNum tDen)
                  · rintro _Jpos ⟨⟩ _ ⟨rfl, hPos⟩
                    have hOk2 : ShoffWirePass2Ok segs tNum tDen := ⟨hPos, fun r hr => hPrev2 r hr⟩
                    have hI128 := shoff_wire_i128_eq_of_parts hA2
                    exact shoff_wire_pass2_write_hdr hnEq hn256 hComL hResLLe hI128 hMemSc
                      fun m6 hWrt => hHold.val 1#64 m6 ⟨fun _ => hOk2, fun _ => rfl⟩
                        (fun _ => hWrt) (fun h => absurd rfl h)
                  · intro _Jpos _hJpos
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          rename_i hhi0C
                          have hhi0 : ahi.toInt = 0 := by
                            have := congrArg BitVec.toInt hhi0C; simpa using this
                          have hlo0 : alo.toNat = 0 := congrArg BitVec.toNat hc
                          exact hF3.val fun h => by
                            have hPos := h.1
                            have hEq0 : shoffWireOutArea2 segs tNum tDen = 0 := by
                              rw [← hA2, hhi0, hlo0]; decide
                            omega
                      · ftactic =>
                          rename_i hhi0C
                          have hhi0 : ahi.toInt = 0 := by
                            have := congrArg BitVec.toInt hhi0C; simpa using this
                          have hloNe0 : alo.toNat ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq h0)
                          refine ⟨rfl, ?_⟩
                          have hEqLo : shoffWireOutArea2 segs tNum tDen = (alo.toNat : Int) := by
                            rw [← hA2, hhi0]; simp
                          rw [hEqLo]; omega
                      · ftactic =>
                          have hhiNe0 : ahi.toInt ≠ 0 := fun h0 => hc (by
                            rw [← BitVec.ofInt_toInt (x := ahi), h0]; rfl)
                          exact ⟨rfl, shoff_wire_area_pos_of_hi_pos hhiNn hhiNe0 hA2⟩
/-- 15. **[EXPORT 3]** `brep_shoff_offset_2d_wire_miter`: complete two-way total-correctness
2D closed polygon & line+arc contour miter offset WP proof. -/
public theorem shoff_offset_2d_wire_miter_wp (Γ : Env)
    (hChk : Γ.Has "brep_shoff_wire_check_in" shoffWireCheckInSpec)
    (hP1 : Γ.Has "brep_shoff_wire_pass1" shoffWirePass1Spec)
    (hP2 : Γ.Has "brep_shoff_wire_pass2" shoffWirePass2Spec) :
    ∀ xs m Q X, shoffOffsetWire2DSpec xs m Q X →
      Func.wp Γ brep_shoff_offset_2d_wire_miter.body xs m Q X := by
  dsimp only [brep_shoff_offset_2d_wire_miter, shoffOffsetWire2DSpec]
  rintro ⟨segsPtr, nSegs, tNum, tDen, outPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ | ⟨segs, ptsPtr, ptsCap, R, hSNe, hONe, hnEq, hMem, hRo, hQ⟩)
  · dsimp only [Func.wp, brep_shoff_offset_2d_wire_miter_body]
    sym => fsteps_nogrp
  · dsimp only at hSNe hONe hnEq hMem hRo hQ
    have hHold : ShoffHoldPost (∀ rc m',
        (rc = 1#64 ↔ ShoffWireOffsetOk segs tNum.toInt tDen.toNat ptsCap) →
        (rc = 1#64 → (ShoffWireOutWritten outPtr ptsPtr ptsCap
          (shoffOffsetWire2D segs tNum.toInt tDen.toNat) ⋆ R) m') →
        (rc ≠ 1#64 → (ShoffWireOutSlots outPtr ptsPtr ptsCap ⋆ R) m') →
        Q (rc, ()) m') := ⟨hQ⟩
    clear hQ
    have hSegsRo := shoff_wireSegs_frame hMem fun mR hR => (hRo mR hR).1
    have hHdrRo := shoff_wireOutHdr_frame hMem fun mR hR => (hRo mR hR).2
    rcases hHdrRo with ⟨hPtsNe, hCapLt, lPts, lCap⟩
    dsimp only [Func.wp, brep_shoff_offset_2d_wire_miter_body]
    sym =>
      fsteps_nogrp; ftactic => apply shoff_wp_load64 lPts
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hChk
        dsimp only [vals, Arg.val, shoffWireCheckInSpec]
        refine ⟨segs, hnEq, hSegsRo, fun chk hChkIff hChkFail => ?_⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact hHold.val chk m ⟨fun h => absurd h hc, fun h => absurd (hChkIff.mpr h.1) hc⟩
                (fun h => absurd h hc) (fun _ => hMem)
          · ftactic =>
              have hInV := hChkIff.mp hc; clear hc hChkIff hChkFail
              sym =>
                fsteps_nogrp; ftactic => apply shoff_wp_load64 lCap
                fsteps_nogrp
                · ftactic =>
                    rw [hnEq, Nat.mod_eq_of_lt (by omega)] at hc
                    exact hHold.val 5#64 m (shoff_fail5_iff fun h => by have := h.2.1; omega)
                      (fun h => absurd h (by decide)) (fun _ => hMem)
                · ftactic =>
                    rw [hnEq, Nat.mod_eq_of_lt (by omega)] at hc
                    have hCapOk : segs.length ≤ ptsCap := by omega
                    clear hc
                    sym =>
                      fsteps_nogrp; ftactic => apply shoff_wp_load64 lPts
                      fsteps_nogrp
                      ftactic =>
                        let R1 : Mem 64 → Prop := ShoffWord64Slots (outPtr + 16#64) 4 ⋆ R
                        apply wp_call_of_spec; apply hP1
                        dsimp only [vals, Arg.val, shoffWirePass1Spec]
                        refine ⟨segs, ptsCap, R1, hnEq, hCapOk, hInV,
                          by unfold ShoffWireOutSlots at hMem; dsimp only [R1]; fperm hMem,
                          fun mR hR1 => shoff_wireSegs_frame hR1 fun mx hx => (hRo mx hx).1,
                          fun comL m2 hP1Iff hP1Ok hP1Fail => ?_⟩
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hSlots2 : (ShoffWireOutSlots outPtr ptsPtr ptsCap ⋆ R) m2 := by
                                have h0 := hP1Fail hc
                                unfold ShoffWireOutSlots; dsimp only [R1] at h0; fperm h0
                              exact hHold.val 3#64 m2
                                (shoff_fail3_iff fun h =>
                                  (mt hP1Iff.mpr (by rw [hc]; exact fun h0 => h0 rfl)) h.2.2.1)
                                (fun h => absurd h (by decide)) (fun _ => hSlots2)
                          · ftactic =>
                              have hP1V := hP1Iff.mp hc
                              have ⟨hComLEq, hMem2⟩ := hP1Ok hc
                              apply wp_call_of_spec; apply hP2
                              dsimp only [vals, Arg.val, shoffWirePass2Spec]
                              refine ⟨segs, tNum.toInt, tDen.toNat, ptsCap, ptsPtr, R,
                                hnEq, hCapOk, hComLEq, hInV, hP1V,
                                by dsimp only [R1] at hMem2; fperm hMem2,
                                hRo, fun rc m3 hRcIff hRcOk hRcFail => ?_⟩
                              exact hHold.val rc m3
                                ⟨fun h1 => ⟨hInV, hCapOk, hP1V, hRcIff.mp h1⟩,
                                 fun hOk => hRcIff.mpr hOk.2.2.2⟩
                                hRcOk (fun hNe => (hRcFail hNe).2)

#assert_std3 shoff_wire_check_in_wp
#assert_std3 shoff_wire_pass1_wp
#assert_std3 shoff_wire_pass2_wp
#assert_std3 shoff_offset_2d_wire_miter_wp

end LeanQbe.T.Examples.BRep.Proofs
