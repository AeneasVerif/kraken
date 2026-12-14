/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel3
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel5
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation
/-!
# Shared Model, Algebra, Buffer & Sub-Loop Lemmas for `Core/Level.lean` Part 6
(`ProofsCoreAlgLevel6Base.lean`)
Provides the pure normalizer `lkLevelNormalizeLex` (exact match to `Spec.lean:LkLevel.normalize`
with `lkFinishMaxLex`), `lkReduceMax` flattening congruence algebra, `structDepth < lkLevelSize`
bounds, work-measure / frame-chain invariants, 3/4-buffer `AllocMap` + 1-word/4-word stack helpers,
and modular FrameCalc WP lemmas for the inner loops of `lk_level_normalize`.
-/
set_option autoImplicit false
set_option framecalc.check true
namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6Base
open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
  LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Core.Name LeanQbe.T.Examples.LeanKernel.Core.Level
  LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
  LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel3
  LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevelNormLt
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel5
  LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open scoped LeanQbe.T.FC
local fc_simp_set! wpU := [
  op1_eq_mk, op2_eq_mk, wp_let_copy_eq, wp_let_add_eq, wp_let_sub_eq, wp_let_mul_eq,
  wp_let_and_eq, wp_let_or_eq, wp_let_shl_eq, wp_let_lshr_eq, wp_let_cmp_eq, wp_let_select_eq,
  wp_let_zext_eq, wp_let_trunc_eq, wp_let_ofBool_eq, wp_load, wp_store, wp_jnz, wp_jump, wp_ret,
  OpCode.eq, OpCode.ne, OpCode.ult, OpCode.ule, OpCode.ugt, OpCode.uge, vals_nil, vals_cons,
  Arg.val_var, Arg.val_imm, Blocks.get_here, Blocks.get_there, evalBits_eq_beq, evalBits_ne_bne,
  evalBits_ult_eq, evalBits_ule_eq, evalBits_ugt_eq, evalBits_uge_eq, lift1, lift2, liftCmp,
  shl_three, cast_eq, ite_self, Bool.false_or, Bool.or_false, Bool.true_and, Bool.and_true,
  Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
  true_and, and_true, false_implies, true_implies, Option.some.injEq, exists_eq_left',
  decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true,
  beq_eq_false_iff_ne, bne_eq_false_iff_eq, beq_self_eq_true, BitVec.reduceToNat, Nat.reduceMod,
  Nat.reduceLeDiff]
public section
/-! ## 1. Pure Model `lkLevelNormalizeLex` & Basic Structural Lemmas -/
theorem lkLevel_getLevelOffset_size_le (u : LkLevel) :
    lkLevelSize u.getLevelOffset ≤ lkLevelSize u := by
  induction u with
  | succ _ ih => simp only [LkLevel.getLevelOffset, lkLevelSize]; omega
  | _ => simp [LkLevel.getLevelOffset]
theorem lkLevel_size_eq_offset_add_base (u : LkLevel) :
    lkLevelSize u = u.getOffset + lkLevelSize u.getLevelOffset := by
  induction u with
  | succ _ ih => simp only [LkLevel.getOffset, LkLevel.getLevelOffset, lkLevelSize]; omega
  | _ => simp [LkLevel.getOffset, LkLevel.getLevelOffset]
theorem lkLevel_getOffset_lt_size (u : LkLevel) : u.getOffset < lkLevelSize u := by
  have h1 := lkLevel_size_eq_offset_add_base u; have h2 := lkLevelSize_pos u.getLevelOffset; omega
theorem lkLevel_getLevelOffset_ne_succ (u : LkLevel) : ∀ v, u.getLevelOffset ≠ .succ v := by
  induction u with | succ _ ih => exact ih | _ => intro _ h; cases h
theorem lkLevel_getOffset_le_structDepth (u : LkLevel) : u.getOffset ≤ u.structDepth := by
  induction u with
  | succ _ ih => simp only [LkLevel.getOffset, LkLevel.structDepth]; omega
  | _ => simp [LkLevel.getOffset]
theorem lkLevel_structDepth_lt_size (u : LkLevel) : u.structDepth < lkLevelSize u := by
  induction u with
  | zero | param _ | mvar _ => simp [LkLevel.structDepth, lkLevelSize]
  | succ _ ih => simp only [LkLevel.structDepth, lkLevelSize]; omega
  | max _ _ iha ihb | imax _ _ iha ihb =>
    simp only [LkLevel.structDepth, lkLevelSize, Nat.max_def]; split <;> omega
theorem lkLevel_addOffset_getOffset (u : LkLevel) : u.getLevelOffset.addOffset u.getOffset = u := by
  induction u with
  | succ _ ih => simp only [LkLevel.getLevelOffset, LkLevel.getOffset, LkLevel.addOffset, ih]
  | _ => rfl
theorem lkLevel_eq_of_base_offset {u v : LkLevel}
    (hb : u.getLevelOffset = v.getLevelOffset) (ho : u.getOffset = v.getOffset) : u = v := by
  rw [← lkLevel_addOffset_getOffset u, ← lkLevel_addOffset_getOffset v, hb, ho]
theorem lkLevel_addOffset_structDepth (u : LkLevel) (k : Nat) :
    (u.addOffset k).structDepth = u.structDepth + k := by
  induction k with
  | zero => simp [LkLevel.addOffset]
  | succ _ ih => simp only [LkLevel.addOffset, LkLevel.structDepth, ih]; omega
/-- Exact pure universe-level normalizer matching `Spec.lean:LkLevel.normalize` with
`lkFinishMaxLex` (`lkLevelNormLtLex` ordering) and `lkLevelSize` termination. -/
@[expose] def lkLevelNormalizeLex (u : LkLevel) : LkLevel :=
  let k := u.getOffset
  match _h : u.getLevelOffset with
  | .max l1 l2 =>
    lkFinishMaxLex
      (lkFlattenMax (lkLevelNormalizeLex l1) ++ lkFlattenMax (lkLevelNormalizeLex l2)) k
  | .imax l1 l2 =>
    if l2.isNeverZero then
      (lkFinishMaxLex
        (lkFlattenMax (lkLevelNormalizeLex l1) ++ lkFlattenMax (lkLevelNormalizeLex l2))
        0).addOffset k
    else (lkMkIMaxAux (lkLevelNormalizeLex l1) (lkLevelNormalizeLex l2)).addOffset k
  | _ => u
termination_by lkLevelSize u
decreasing_by
  all_goals
    have hle := lkLevel_getLevelOffset_size_le u; rw [_h] at hle; simp only [lkLevelSize] at hle
    omega
theorem lkLevelIsAlreadyNormCheap_iff_base (u : LkLevel) :
    lkLevelIsAlreadyNormCheap u = true ↔
      (u.getLevelOffset = .zero ∨ (∃ n, u.getLevelOffset = .param n) ∨
        (∃ n, u.getLevelOffset = .mvar n)) := by
  induction u with
  | succ _ ih => simpa [lkLevelIsAlreadyNormCheap, LkLevel.getLevelOffset] using ih
  | _ => simp [lkLevelIsAlreadyNormCheap, LkLevel.getLevelOffset]
theorem lkLevelNormalizeLex_of_cheap {u : LkLevel}
    (h : lkLevelIsAlreadyNormCheap u = true) : lkLevelNormalizeLex u = u := by
  conv => lhs; unfold lkLevelNormalizeLex
  rcases (lkLevelIsAlreadyNormCheap_iff_base u).mp h with h0 | ⟨_, hp⟩ | ⟨_, hm⟩ <;> simp [*]
theorem lkLevelNormalizeLex_of_base_max {u l1 l2 : LkLevel}
    (hb : u.getLevelOffset = .max l1 l2) :
    lkLevelNormalizeLex u =
      lkFinishMaxLex
        (lkFlattenMax (lkLevelNormalizeLex l1) ++ lkFlattenMax (lkLevelNormalizeLex l2))
        u.getOffset := by
  conv => lhs; unfold lkLevelNormalizeLex
  dsimp only; split
  · rename_i heq; rw [hb] at heq; injection heq with h1 h2; subst h1; subst h2; rfl
  · rename_i heq; rw [hb] at heq; cases heq
  · rename_i hne1 _; exact absurd hb (hne1 l1 l2)
theorem lkLevelNormalizeLex_of_base_imax_nz {u l1 l2 : LkLevel}
    (hb : u.getLevelOffset = .imax l1 l2) (hnz : l2.isNeverZero = true) :
    lkLevelNormalizeLex u =
      (lkFinishMaxLex
        (lkFlattenMax (lkLevelNormalizeLex l1) ++ lkFlattenMax (lkLevelNormalizeLex l2))
        0).addOffset u.getOffset := by
  conv => lhs; unfold lkLevelNormalizeLex
  dsimp only; split
  · rename_i heq; rw [hb] at heq; cases heq
  · rename_i heq; rw [hb] at heq; injection heq with h1 h2; subst h1; subst h2; simp [hnz]
  · rename_i _ hne2; exact absurd hb (hne2 l1 l2)
theorem lkLevelNormalizeLex_of_base_imax_not_nz {u l1 l2 : LkLevel}
    (hb : u.getLevelOffset = .imax l1 l2) (hnz : l2.isNeverZero = false) :
    lkLevelNormalizeLex u =
      (lkMkIMaxAux (lkLevelNormalizeLex l1) (lkLevelNormalizeLex l2)).addOffset u.getOffset := by
  conv => lhs; unfold lkLevelNormalizeLex
  dsimp only; split
  · rename_i heq; rw [hb] at heq; cases heq
  · rename_i heq; rw [hb] at heq; injection heq with h1 h2; subst h1; subst h2; simp [hnz]
  · rename_i _ hne2; exact absurd hb (hne2 l1 l2)
/-! ## 2. `lkReduceMax` Characterization & Flattening Congruence Algebra -/
/-- Reduced sorted argument list computed inside `lkFinishMaxLex`. -/
@[expose] def lkReduceMax (xs : List LkLevel) : List LkLevel :=
  lkDropSubsumedExplicit (lkDedupMaxArgs (lkSortLevelsLex xs))
/-- Semantic membership characterization of `lkReduceMax xs`. -/
@[expose] def lkReduceMaxMem (xs : List LkLevel) (x : LkLevel) : Prop :=
  x ∈ xs ∧
  (∀ u ∈ xs, u.getLevelOffset = x.getLevelOffset → u.getOffset ≤ x.getOffset) ∧
  (x.getLevelOffset = .zero → ∀ u ∈ xs, u.getLevelOffset ≠ .zero → u.getOffset < x.getOffset)
private def LkSorted6 (xs : List LkLevel) : Prop :=
  xs.Pairwise (fun a b => lkLevelNormLtLex b a = false)
private theorem lkLevelNormLtLex_eq_base6 {u v : LkLevel}
    (hb : u.getLevelOffset = v.getLevelOffset) :
    lkLevelNormLtLex u v = decide (u.getOffset < v.getOffset) := by
  unfold lkLevelNormLtLex lkLevelNormLtLexCore; simp [hb]
private theorem lkLevelNormLtLex_zero_lt6 {u v : LkLevel}
    (hu : u.getLevelOffset = .zero) (hv : v.getLevelOffset ≠ .zero) :
    lkLevelNormLtLex u v = true := by
  unfold lkLevelNormLtLex lkLevelNormLtLexCore
  have hne : u.getLevelOffset ≠ v.getLevelOffset := by rw [hu]; exact hv.symm
  dsimp only; rw [beq_false_of_ne hne, hu]
  cases hvb : v.getLevelOffset with
  | zero => exact absurd hvb hv
  | succ _ => exact absurd hvb (lkLevel_getLevelOffset_ne_succ v _)
  | _ => simp [lkLevelCtorRank]
private theorem lkInsertSortedLex_mem6 {x y : LkLevel} {xs : List LkLevel} :
    y ∈ lkInsertSortedLex x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [lkInsertSortedLex]
  | cons _ _ ih =>
    unfold lkInsertSortedLex; split; · simp
    · simp only [List.mem_cons, ih]; exact or_left_comm
private theorem lkSortLevelsLex_mem6 {y : LkLevel} {xs : List LkLevel} :
    y ∈ lkSortLevelsLex xs ↔ y ∈ xs := by
  induction xs with
  | nil => simp [lkSortLevelsLex]
  | cons _ _ ih => simp [lkSortLevelsLex, lkInsertSortedLex_mem6, ih]
private theorem lkInsertSortedLex_sorted6 {x : LkLevel} {xs : List LkLevel}
    (hs : LkSorted6 xs) : LkSorted6 (lkInsertSortedLex x xs) := by
  induction xs with
  | nil => exact List.pairwise_singleton _ _
  | cons y ys ih =>
    rw [LkSorted6, List.pairwise_cons] at hs; unfold lkInsertSortedLex; split
    · rename_i hlt; rw [LkSorted6, List.pairwise_cons]
      refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hs⟩
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact lkLevelNormLtLex_asymm hlt
      · by_cases hzx : lkLevelNormLtLex z x = true
        · have h := lkLevelNormLtLex_trans hzx hlt; rw [hs.1 z hzy] at h; cases h
        · exact Bool.eq_false_iff.mpr hzx
    · rename_i hge; rw [LkSorted6, List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih hs.2⟩
      rcases lkInsertSortedLex_mem6.mp hz with rfl | hzy
      · exact Bool.eq_false_iff.mpr hge
      · exact hs.1 z hzy
private theorem lkSortLevelsLex_sorted6 (xs : List LkLevel) : LkSorted6 (lkSortLevelsLex xs) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons _ _ ih => exact lkInsertSortedLex_sorted6 ih
private theorem lkDedupMaxArgs_subset :
    ∀ {ys : List LkLevel} {x : LkLevel}, x ∈ lkDedupMaxArgs ys → x ∈ ys
  | [], _, h => by simp [lkDedupMaxArgs] at h
  | [_], _, h => by simpa [lkDedupMaxArgs] using h
  | x :: _ :: _, _, h => by
    unfold lkDedupMaxArgs at h; split at h
    · exact List.mem_cons_of_mem x (lkDedupMaxArgs_subset h)
    · rcases List.mem_cons.mp h with rfl | htl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (lkDedupMaxArgs_subset htl)
private theorem lkLevelNormLtLex_base_congr6 {u u' v v' : LkLevel}
    (hu : u.getLevelOffset = u'.getLevelOffset) (hv : v.getLevelOffset = v'.getLevelOffset)
    (hne : u.getLevelOffset ≠ v.getLevelOffset) :
    lkLevelNormLtLex u v = lkLevelNormLtLex u' v' := by
  have hne' : u'.getLevelOffset ≠ v'.getLevelOffset := by rw [← hu, ← hv]; exact hne
  have hstep : ∀ a b : LkLevel, a.getLevelOffset ≠ b.getLevelOffset →
      lkLevelNormLtLex a b = match a.getLevelOffset, b.getLevelOffset with
        | .param na, .param nb => lkNameLexCmp na nb == .lt
        | .mvar na, .mvar nb => lkNameLexCmp na nb == .lt
        | .max a1 a2, .max b1 b2 | .imax a1 a2, .imax b1 b2 =>
          if a1 == b1 then lkLevelNormLtLexCore a2 b2 else lkLevelNormLtLexCore a1 b1
        | bu, bv => decide (lkLevelCtorRank bu < lkLevelCtorRank bv) := by
    intro a b hab; conv => lhs; unfold lkLevelNormLtLex lkLevelNormLtLexCore
    dsimp only; rw [beq_false_of_ne hab]; cases a.getLevelOffset <;> cases b.getLevelOffset <;> rfl
  rw [hstep u v hne, hstep u' v' hne', hu, hv]
private theorem lkDedupMaxArgs_strict_sorted :
    ∀ {ys : List LkLevel}, LkSorted6 ys →
      (lkDedupMaxArgs ys).Pairwise
        (fun a b => lkLevelNormLtLex a b = true ∧ a.getLevelOffset ≠ b.getLevelOffset)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: rest, hs => by
    have hpc := List.pairwise_cons.mp hs; have hs2 : LkSorted6 (y :: rest) := hpc.2
    unfold lkDedupMaxArgs
    by_cases hbb : x.getLevelOffset = y.getLevelOffset
    · simp only [hbb, beq_self_eq_true, ↓reduceIte]; exact lkDedupMaxArgs_strict_sorted hs2
    · simp only [beq_false_of_ne hbb, Bool.false_eq_true, ↓reduceIte]; rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, lkDedupMaxArgs_strict_sorted hs2⟩
      have hzy := lkDedupMaxArgs_subset hz; have hzx := hpc.1 z hzy
      have hne_base : x.getLevelOffset ≠ z.getLevelOffset := fun hxb => by
        have hyx := hpc.1 y List.mem_cons_self
        have hxy : lkLevelNormLtLex x y = true := by
          rcases lkLevelNormLtLex_total (fun h => hbb (congrArg LkLevel.getLevelOffset h.symm))
            with h1 | h2
          · rw [hyx] at h1; cases h1
          · exact h2
        have hzy_le : lkLevelNormLtLex z y = false := by
          rcases List.mem_cons.mp hzy with rfl | hzr
          · exact lkLevelNormLtLex_irrefl _
          · exact (List.pairwise_cons.mp hs2).1 z hzr
        have hxz_lt : lkLevelNormLtLex z y = true := by
          rw [lkLevelNormLtLex_base_congr6 hxb.symm rfl (hxb ▸ hbb)]; exact hxy
        rw [hzy_le] at hxz_lt; cases hxz_lt
      refine ⟨?_, hne_base⟩
      rcases lkLevelNormLtLex_total (fun h => hne_base (congrArg LkLevel.getLevelOffset h))
        with h1 | h2
      · exact h1
      · rw [hzx] at h2; cases h2
private theorem lkDedupMaxArgs_mem_iff :
    ∀ {ys : List LkLevel}, LkSorted6 ys → ∀ x, x ∈ lkDedupMaxArgs ys ↔
      x ∈ ys ∧ (∀ u ∈ ys, u.getLevelOffset = x.getLevelOffset → u.getOffset ≤ x.getOffset)
  | [], _, _ => by simp [lkDedupMaxArgs]
  | [_], _, _ => by
    simp only [lkDedupMaxArgs, List.mem_singleton]
    exact ⟨fun h => ⟨h, fun _ hu _ => by rw [hu, h]; exact Nat.le_refl _⟩, fun h => h.1⟩
  | a :: b :: rest, hs, x => by
    have hpc := List.pairwise_cons.mp hs; have hs2 : LkSorted6 (b :: rest) := hpc.2
    have hba := hpc.1 b List.mem_cons_self; unfold lkDedupMaxArgs
    by_cases hbb : a.getLevelOffset = b.getLevelOffset
    · simp only [hbb, beq_self_eq_true, ↓reduceIte, lkDedupMaxArgs_mem_iff hs2]
      rw [lkLevelNormLtLex_eq_base6 hbb.symm] at hba
      have habOff : a.getOffset ≤ b.getOffset := by simp at hba; omega
      refine ⟨fun ⟨hx2, hmax2⟩ => ⟨List.mem_cons_of_mem a hx2, fun u hu hub => by
          rcases List.mem_cons.mp hu with rfl | hu2
          · have := hmax2 b List.mem_cons_self (hbb.symm.trans hub); omega
          · exact hmax2 u hu2 hub⟩,
        fun ⟨hx, hmax⟩ => by
          rcases List.mem_cons.mp hx with rfl | hx2
          · have hle := hmax b (List.mem_cons_of_mem _ List.mem_cons_self) hbb.symm
            have heq : x = b := lkLevel_eq_of_base_offset hbb (by omega); subst heq
            exact ⟨List.mem_cons_self, fun u hu hub => hmax u (List.mem_cons_of_mem _ hu) hub⟩
          · exact ⟨hx2, fun u hu hub => hmax u (List.mem_cons_of_mem _ hu) hub⟩⟩
    · simp only [beq_false_of_ne hbb, Bool.false_eq_true, ↓reduceIte]
      have hnoA : ∀ u ∈ b :: rest, u.getLevelOffset ≠ a.getLevelOffset := fun u hu hub => by
        have hba' : lkLevelNormLtLex a b = true := by
          rcases lkLevelNormLtLex_total (fun h => hbb (congrArg LkLevel.getLevelOffset h))
            with h1 | h2
          · exact h1
          · rw [hba] at h2; cases h2
        have hub' : lkLevelNormLtLex u b = true := by
          rw [lkLevelNormLtLex_base_congr6 hub rfl (hub.symm ▸ hbb)]; exact hba'
        rcases List.mem_cons.mp hu with rfl | hur
        · rw [lkLevelNormLtLex_irrefl] at hub'; cases hub'
        · rw [(List.pairwise_cons.mp hs2).1 u hur] at hub'; cases hub'
      refine ⟨fun hmem => by
          rcases List.mem_cons.mp hmem with rfl | hx2
          · exact ⟨List.mem_cons_self, fun u hu hub => by
              rcases List.mem_cons.mp hu with rfl | hu2
              · exact Nat.le_refl _
              · exact absurd hub (hnoA u hu2)⟩
          · obtain ⟨hx2, hmax2⟩ := (lkDedupMaxArgs_mem_iff hs2 x).mp hx2
            exact ⟨List.mem_cons_of_mem a hx2, fun u hu hub => by
              rcases List.mem_cons.mp hu with rfl | hu2
              · exact absurd hub.symm (hnoA x hx2)
              · exact hmax2 u hu2 hub⟩,
        fun ⟨hx, hmax⟩ => by
          rcases List.mem_cons.mp hx with rfl | hx2
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a ((lkDedupMaxArgs_mem_iff hs2 x).mpr
              ⟨hx2, fun u hu hub => hmax u (List.mem_cons_of_mem _ hu) hub⟩)⟩
private theorem lkDedupMaxArgs_exists_base :
    ∀ {ys : List LkLevel}, LkSorted6 ys →
      ∀ u ∈ ys, ∃ v ∈ lkDedupMaxArgs ys,
        v.getLevelOffset = u.getLevelOffset ∧ u.getOffset ≤ v.getOffset
  | [], _, _, hu => by simp at hu
  | [_], _, u, hu => by
    simp at hu; subst hu; exact ⟨u, by simp [lkDedupMaxArgs], rfl, Nat.le_refl _⟩
  | a :: b :: rest, hs, u, hu => by
    have hpc := List.pairwise_cons.mp hs; have hs2 : LkSorted6 (b :: rest) := hpc.2
    have hba := hpc.1 b List.mem_cons_self; unfold lkDedupMaxArgs
    by_cases hbb : a.getLevelOffset = b.getLevelOffset
    · simp only [hbb, beq_self_eq_true, ↓reduceIte]
      rw [lkLevelNormLtLex_eq_base6 hbb.symm] at hba
      have habOff : a.getOffset ≤ b.getOffset := by simp at hba; omega
      rcases List.mem_cons.mp hu with rfl | hu2
      · obtain ⟨v, hv, hvb, hvle⟩ := lkDedupMaxArgs_exists_base hs2 b List.mem_cons_self
        exact ⟨v, hv, hvb.trans hbb.symm, Nat.le_trans habOff hvle⟩
      · exact lkDedupMaxArgs_exists_base hs2 u hu2
    · simp only [beq_false_of_ne hbb, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hu with rfl | hu2
      · exact ⟨u, List.mem_cons_self, rfl, Nat.le_refl _⟩
      · obtain ⟨v, hv, hvb, hvle⟩ := lkDedupMaxArgs_exists_base hs2 u hu2
        exact ⟨v, List.mem_cons_of_mem a hv, hvb, hvle⟩
theorem lkReduceMax_strict_sorted (xs : List LkLevel) :
    (lkReduceMax xs).Pairwise (fun a b => lkLevelNormLtLex a b = true) := by
  have hdd := lkDedupMaxArgs_strict_sorted (lkSortLevelsLex_sorted6 xs)
  unfold lkReduceMax lkDropSubsumedExplicit
  cases h : lkDedupMaxArgs (lkSortLevelsLex xs) with
  | nil => exact List.Pairwise.nil
  | cons _ _ =>
    rw [h] at hdd; dsimp only; split
    · exact (List.pairwise_cons.mp hdd).2.imp (fun h => h.1)
    · exact hdd.imp (fun h => h.1)
theorem lkReduceMax_mem_iff (xs : List LkLevel) (x : LkLevel) :
    x ∈ lkReduceMax xs ↔ lkReduceMaxMem xs x := by
  have hs := lkSortLevelsLex_sorted6 xs; have hdd := lkDedupMaxArgs_strict_sorted hs
  have hddMem := lkDedupMaxArgs_mem_iff hs
  have hsortMem : ∀ u, u ∈ lkSortLevelsLex xs ↔ u ∈ xs := fun _ => lkSortLevelsLex_mem6
  unfold lkReduceMax lkDropSubsumedExplicit lkReduceMaxMem
  cases h : lkDedupMaxArgs (lkSortLevelsLex xs) with
  | nil =>
    refine ⟨fun hx => by simp at hx, fun ⟨hx, hmax, _⟩ => by
      have : x ∈ lkDedupMaxArgs (lkSortLevelsLex xs) :=
        (hddMem x).mpr ⟨(hsortMem x).mpr hx, fun u hu => hmax u ((hsortMem u).mp hu)⟩
      rw [h] at this; simp at this⟩
  | cons d ds =>
    rw [h] at hdd
    have hds_nz : ∀ y ∈ ds, y.getLevelOffset ≠ .zero := fun y hy hyz => by
      have hdy := (List.pairwise_cons.mp hdd).1 y hy
      have hlt := lkLevelNormLtLex_zero_lt6 hyz (fun hdz => hdy.2 (hdz.trans hyz.symm))
      have hasym := lkLevelNormLtLex_asymm hdy.1; rw [hlt] at hasym; cases hasym
    by_cases hcond : (d.getLevelOffset == .zero &&
        ds.any (fun y => decide (y.getOffset ≥ d.getOffset))) = true
    · simp only [hcond, ↓reduceIte]
      have hdz : d.getLevelOffset = .zero := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.1
      have hany : ∃ y ∈ ds, d.getOffset ≤ y.getOffset := by
        simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hcond; exact hcond.2
      refine ⟨fun hx => by
          obtain ⟨hxs, hmax⟩ := (hddMem x).mp (h ▸ List.mem_cons_of_mem d hx)
          exact ⟨(hsortMem x).mp hxs, fun u hu => hmax u ((hsortMem u).mpr hu),
            fun hxz => absurd hxz (hds_nz x hx)⟩,
        fun ⟨hx, hmax, hsub⟩ => by
          have hxin : x ∈ d :: ds := by
            rw [← h, hddMem]; exact ⟨(hsortMem x).mpr hx, fun u hu => hmax u ((hsortMem u).mp hu)⟩
          rcases List.mem_cons.mp hxin with rfl | hds
          · obtain ⟨y, hy, hle⟩ := hany
            have hyin := lkDedupMaxArgs_subset (by rw [h]; exact List.mem_cons_of_mem _ hy)
            have hlt := hsub hdz y ((hsortMem y).mp hyin) (hds_nz y hy); omega
          · exact hds⟩
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun hx => by
          obtain ⟨hxs, hmax⟩ := (hddMem x).mp (h ▸ hx)
          refine ⟨(hsortMem x).mp hxs, fun u hu => hmax u ((hsortMem u).mpr hu),
            fun hxz u hu hunz => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hxds
          · have hnotAny : ds.any (fun y => decide (y.getOffset ≥ x.getOffset)) = false := by
              simp only [Bool.and_eq_true, beq_iff_eq, hxz, true_and] at hcond
              exact Bool.eq_false_iff.mpr hcond
            obtain ⟨v, hv, hvb, hvle⟩ := lkDedupMaxArgs_exists_base hs u ((hsortMem u).mpr hu)
            rw [h] at hv
            rcases List.mem_cons.mp hv with rfl | hvds
            · exact absurd (hvb.symm.trans hxz) hunz
            · have hnotge : ¬ x.getOffset ≤ v.getOffset := by
                simpa using List.any_eq_false.mp hnotAny v hvds
              omega
          · exact absurd hxz (hds_nz x hxds),
        fun ⟨hx, hmax, _⟩ => by
          rw [← h, hddMem]; exact ⟨(hsortMem x).mpr hx, fun u hu => hmax u ((hsortMem u).mp hu)⟩⟩
private theorem lkStrictSorted_eq_of_mem_iff :
    ∀ {l1 l2 : List LkLevel}, l1.Pairwise (fun a b => lkLevelNormLtLex a b = true) →
      l2.Pairwise (fun a b => lkLevelNormLtLex a b = true) → (∀ x, x ∈ l1 ↔ x ∈ l2) → l1 = l2
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => by have := (h y).mpr List.mem_cons_self; simp at this
  | x :: _, [], _, _, h => by have := (h x).mp List.mem_cons_self; simp at this
  | x :: xs, y :: ys, h1, h2, h => by
    have hp1 := List.pairwise_cons.mp h1; have hp2 := List.pairwise_cons.mp h2
    have hxy : x = y := by
      rcases List.mem_cons.mp ((h x).mp List.mem_cons_self) with rfl | hxys; · rfl
      · rcases List.mem_cons.mp ((h y).mpr List.mem_cons_self) with rfl | hyxs; · rfl
        · have hasym := lkLevelNormLtLex_asymm (hp1.1 y hyxs)
          rw [hp2.1 x hxys] at hasym; cases hasym
    subst hxy; congr 1
    refine lkStrictSorted_eq_of_mem_iff hp1.2 hp2.2 fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · rcases List.mem_cons.mp ((h z).mp (List.mem_cons_of_mem x hz)) with rfl | h'
      · have := hp1.1 z hz; rw [lkLevelNormLtLex_irrefl] at this; cases this
      · exact h'
    · rcases List.mem_cons.mp ((h z).mpr (List.mem_cons_of_mem x hz)) with rfl | h'
      · have := hp2.1 z hz; rw [lkLevelNormLtLex_irrefl] at this; cases this
      · exact h'
theorem lkReduceMax_eq_of_mem_iff {xs ys : List LkLevel}
    (h : ∀ x, lkReduceMaxMem xs x ↔ lkReduceMaxMem ys x) : lkReduceMax xs = lkReduceMax ys :=
  lkStrictSorted_eq_of_mem_iff (lkReduceMax_strict_sorted xs) (lkReduceMax_strict_sorted ys)
    (fun x => (lkReduceMax_mem_iff xs x).trans ((h x).trans (lkReduceMax_mem_iff ys x).symm))
private theorem lkReduceMax_cover {xs : List LkLevel} {u : LkLevel} (hu : u ∈ xs) :
    (u.getLevelOffset ≠ .zero →
      ∃ v ∈ lkReduceMax xs, v.getLevelOffset = u.getLevelOffset ∧ u.getOffset ≤ v.getOffset) ∧
    (u.getLevelOffset = .zero →
      (∃ v ∈ lkReduceMax xs, v.getLevelOffset = .zero ∧ u.getOffset ≤ v.getOffset) ∨
      (∃ w ∈ lkReduceMax xs, w.getLevelOffset ≠ .zero ∧ u.getOffset ≤ w.getOffset)) := by
  have hs := lkSortLevelsLex_sorted6 xs; have hdd := lkDedupMaxArgs_strict_sorted hs
  obtain ⟨v, hv, hvb, hvle⟩ := lkDedupMaxArgs_exists_base hs u (lkSortLevelsLex_mem6.mpr hu)
  constructor
  · intro hunz; refine ⟨v, ?_, hvb, hvle⟩; unfold lkReduceMax lkDropSubsumedExplicit
    cases h : lkDedupMaxArgs (lkSortLevelsLex xs) with
    | nil => rw [h] at hv; simp at hv
    | cons d ds =>
      rw [h] at hv
      by_cases hcond : (d.getLevelOffset == .zero &&
          ds.any (fun y => decide (y.getOffset ≥ d.getOffset))) = true
      · simp only [hcond, ↓reduceIte]
        have hdz : d.getLevelOffset = .zero := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.1
        rcases List.mem_cons.mp hv with rfl | hvds
        · exact absurd (hvb.symm.trans hdz) hunz
        · exact hvds
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact hv
  · intro huz; unfold lkReduceMax lkDropSubsumedExplicit
    cases h : lkDedupMaxArgs (lkSortLevelsLex xs) with
    | nil => rw [h] at hv; simp at hv
    | cons d ds =>
      rw [h] at hv hdd
      have hds_nz : ∀ y ∈ ds, y.getLevelOffset ≠ .zero := fun y hy hyz => by
        have hdy := (List.pairwise_cons.mp hdd).1 y hy
        have hlt := lkLevelNormLtLex_zero_lt6 hyz (fun hdz => hdy.2 (hdz.trans hyz.symm))
        have hasym := lkLevelNormLtLex_asymm hdy.1; rw [hlt] at hasym; cases hasym
      have hvd : v = d := by
        rcases List.mem_cons.mp hv with rfl | hvds
        · rfl
        · exact absurd (hvb.trans huz) (hds_nz v hvds)
      subst hvd
      by_cases hcond : (v.getLevelOffset == .zero &&
          ds.any (fun y => decide (y.getOffset ≥ v.getOffset))) = true
      · simp only [hcond, ↓reduceIte]
        obtain ⟨w, hw, hwle⟩ : ∃ w ∈ ds, v.getOffset ≤ w.getOffset := by
          simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hcond; exact hcond.2
        exact Or.inr ⟨w, hw, hds_nz w hw, Nat.le_trans hvle hwle⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact Or.inl ⟨v, List.mem_cons_self, hvb.trans huz, hvle⟩
theorem lkReduceMax_append_left (xs ys : List LkLevel) :
    lkReduceMax (lkReduceMax xs ++ ys) = lkReduceMax (xs ++ ys) := by
  refine lkReduceMax_eq_of_mem_iff fun x => ⟨?_, ?_⟩
  · rintro ⟨hx, hmax, hsub⟩
    have hRsub : ∀ a ∈ lkReduceMax xs, a ∈ xs := fun a ha => ((lkReduceMax_mem_iff xs a).mp ha).1
    refine ⟨by rcases List.mem_append.mp hx with h1 | h2
               · exact List.mem_append_left _ (hRsub x h1)
               · exact List.mem_append_right _ h2, fun u hu hub => ?_, fun hxz u hu hunz => ?_⟩
    · rcases List.mem_append.mp hu with h1 | h2
      · by_cases hunz : u.getLevelOffset = .zero
        · rcases (lkReduceMax_cover h1).2 hunz with ⟨v, hv, hvb, hvle⟩ | ⟨w, hw, hwnz, hwle⟩
          · have := hmax v (List.mem_append_left _ hv) (hvb.trans (hunz.symm.trans hub)); omega
          · have := hsub (hub.symm.trans hunz) w (List.mem_append_left _ hw) hwnz; omega
        · obtain ⟨v, hv, hvb, hvle⟩ := (lkReduceMax_cover h1).1 hunz
          have := hmax v (List.mem_append_left _ hv) (hvb.trans hub); omega
      · exact hmax u (List.mem_append_right _ h2) hub
    · rcases List.mem_append.mp hu with h1 | h2
      · obtain ⟨v, hv, hvb, hvle⟩ := (lkReduceMax_cover h1).1 hunz
        have := hsub hxz v (List.mem_append_left _ hv) (hvb.symm ▸ hunz); omega
      · exact hsub hxz u (List.mem_append_right _ h2) hunz
  · rintro ⟨hx, hmax, hsub⟩
    have hsubAll : ∀ a ∈ lkReduceMax xs ++ ys, a ∈ xs ++ ys := fun a ha =>
      match List.mem_append.mp ha with
      | Or.inl h1 => List.mem_append_left _ ((lkReduceMax_mem_iff xs a).mp h1).1
      | Or.inr h2 => List.mem_append_right _ h2
    refine ⟨?_, fun u hu => hmax u (hsubAll u hu), fun hxz u hu => hsub hxz u (hsubAll u hu)⟩
    rcases List.mem_append.mp hx with h1 | h2
    · exact List.mem_append_left _ ((lkReduceMax_mem_iff xs x).mpr
        ⟨h1, fun u hu => hmax u (List.mem_append_left _ hu),
          fun hxz u hu => hsub hxz u (List.mem_append_left _ hu)⟩)
    · exact List.mem_append_right _ h2
theorem lkReduceMax_comm (xs ys : List LkLevel) :
    lkReduceMax (xs ++ ys) = lkReduceMax (ys ++ xs) := by
  refine lkReduceMax_eq_of_mem_iff fun x => ?_
  have hm : ∀ a, a ∈ xs ++ ys ↔ a ∈ ys ++ xs := fun a => by
    simp only [List.mem_append]; exact Or.comm
  simp only [lkReduceMaxMem, hm]
theorem lkReduceMax_append_congr {xs1 xs2 ys1 ys2 : List LkLevel}
    (hx : lkReduceMax xs1 = lkReduceMax xs2) (hy : lkReduceMax ys1 = lkReduceMax ys2) :
    lkReduceMax (xs1 ++ ys1) = lkReduceMax (xs2 ++ ys2) := by
  calc lkReduceMax (xs1 ++ ys1)
      = lkReduceMax (lkReduceMax xs1 ++ ys1) := (lkReduceMax_append_left xs1 ys1).symm
    _ = lkReduceMax (ys1 ++ lkReduceMax xs1) := lkReduceMax_comm _ _
    _ = lkReduceMax (lkReduceMax ys1 ++ lkReduceMax xs1) := (lkReduceMax_append_left ys1 _).symm
    _ = lkReduceMax (lkReduceMax ys2 ++ lkReduceMax xs2) := by rw [hx, hy]
    _ = lkReduceMax (ys2 ++ lkReduceMax xs2) := lkReduceMax_append_left ys2 _
    _ = lkReduceMax (lkReduceMax xs2 ++ ys2) := lkReduceMax_comm _ _
    _ = lkReduceMax (xs2 ++ ys2) := lkReduceMax_append_left xs2 ys2
theorem lkFinishMaxLex_eq_of_reduce_eq {xs ys : List LkLevel}
    (h : lkReduceMax xs = lkReduceMax ys) (k : Nat) :
    lkFinishMaxLex xs k = lkFinishMaxLex ys k := by
  unfold lkFinishMaxLex; unfold lkReduceMax at h; rw [h]
theorem lkFlattenMax_ne_nil (u : LkLevel) : lkFlattenMax u ≠ [] := by
  induction u with
  | max a b iha _ =>
    simp only [lkFlattenMax]; intro h
    exact iha (List.append_eq_nil_iff.mp h).1
  | _ => simp [lkFlattenMax]
theorem lkFlattenMax_not_max {u x : LkLevel} (hx : x ∈ lkFlattenMax u) :
    ∀ a b, x ≠ .max a b := by
  induction u with
  | max u1 u2 ih1 ih2 =>
    simp only [lkFlattenMax, List.mem_append] at hx
    rcases hx with h1 | h2
    · exact ih1 h1
    · exact ih2 h2
  | _ =>
    simp only [lkFlattenMax, List.mem_singleton] at hx
    subst hx; intro _ _ hc; cases hc
theorem lkFlattenMax_of_not_max {u : LkLevel} (h : ∀ a b, u ≠ .max a b) :
    lkFlattenMax u = [u] := by
  cases u with
  | max a b => exact absurd rfl (h a b)
  | _ => rfl
theorem lkFlattenMax_foldl_max :
    ∀ (xs : List LkLevel) (acc : LkLevel),
      (∀ x ∈ xs, ∀ a b, x ≠ .max a b) →
      lkFlattenMax (xs.foldl LkLevel.max acc) = lkFlattenMax acc ++ xs
  | [], acc, _ => by simp
  | x :: xs, acc, hnm => by
    simp only [List.foldl_cons]
    rw [lkFlattenMax_foldl_max xs (.max acc x) (fun y hy => hnm y (List.mem_cons_of_mem _ hy))]
    simp only [lkFlattenMax, lkFlattenMax_of_not_max (hnm x List.mem_cons_self),
      List.append_assoc, List.singleton_append]
theorem lkFlattenMax_lkFinishMaxLex_zero {xs : List LkLevel} (hne : xs ≠ [])
    (hnm : ∀ x ∈ xs, ∀ a b, x ≠ .max a b) :
    lkFlattenMax (lkFinishMaxLex xs 0) = lkReduceMax xs := by
  have hsort : lkSortLevelsLex xs ≠ [] := fun h =>
    hne (List.eq_nil_of_length_eq_zero (by rw [← lkSortLevelsLex_length, h]; rfl))
  have hredNe : lkReduceMax xs ≠ [] := lkDropSubsumedExplicit_ne_nil (lkDedupMaxArgs_ne_nil hsort)
  have hredNm : ∀ x ∈ lkReduceMax xs, ∀ a b, x ≠ .max a b := fun x hx =>
    hnm x ((lkReduceMax_mem_iff xs x).mp hx).1
  unfold lkFinishMaxLex
  change lkFlattenMax (match lkReduceMax xs with
    | [] => LkLevel.zero.addOffset 0
    | d :: ds => lkMkNaryMax ((d :: ds).map (fun x => x.addOffset 0))) = lkReduceMax xs
  cases h : lkReduceMax xs with
  | nil => exact absurd h hredNe
  | cons d ds =>
    dsimp only; have hmap : ((d :: ds).map (fun x => x.addOffset 0)) = d :: ds := by
      simp [LkLevel.addOffset]
    rw [hmap]; unfold lkMkNaryMax
    rw [lkFlattenMax_foldl_max ds d
          (fun x hx => hredNm x (by rw [h]; exact List.mem_cons_of_mem _ hx)),
      lkFlattenMax_of_not_max (hredNm d (by rw [h]; exact List.mem_cons_self))]; rfl
theorem lkReduceMax_flatten_norm_max (a b : LkLevel) :
    lkReduceMax (lkFlattenMax (lkLevelNormalizeLex (.max a b))) =
      lkReduceMax (lkFlattenMax (lkLevelNormalizeLex a) ++
        lkFlattenMax (lkLevelNormalizeLex b)) := by
  rw [lkLevelNormalizeLex_of_base_max (u := .max a b) (l1 := a) (l2 := b) rfl]
  change lkReduceMax (lkFlattenMax (lkFinishMaxLex
      (lkFlattenMax (lkLevelNormalizeLex a) ++ lkFlattenMax (lkLevelNormalizeLex b)) 0)) = _
  have hne : lkFlattenMax (lkLevelNormalizeLex a) ++ lkFlattenMax (lkLevelNormalizeLex b) ≠ [] :=
    fun h => lkFlattenMax_ne_nil _ (List.append_eq_nil_iff.mp h).1
  have hnm : ∀ x ∈ lkFlattenMax (lkLevelNormalizeLex a) ++ lkFlattenMax (lkLevelNormalizeLex b),
      ∀ u v, x ≠ .max u v := fun x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · exact lkFlattenMax_not_max h1
    · exact lkFlattenMax_not_max h2
  rw [lkFlattenMax_lkFinishMaxLex_zero hne hnm]
  have hidem := lkReduceMax_append_left
    (lkFlattenMax (lkLevelNormalizeLex a) ++ lkFlattenMax (lkLevelNormalizeLex b)) []
  simpa using hidem
/-! ## 3. Depth Bound `(lkLevelNormalizeLex u).structDepth < lkLevelSize u` -/
private theorem lkMkNaryMax_structDepth_le :
    ∀ (xs : List LkLevel) (acc : LkLevel) (M : Nat), acc.structDepth ≤ M →
      (∀ x ∈ xs, x.structDepth ≤ M) → (xs.foldl LkLevel.max acc).structDepth ≤ M + xs.length
  | [], _, _, ha, _ => by simpa using ha
  | x :: xs, acc, M, ha, hall => by
    simp only [List.foldl_cons, List.length_cons]
    have hx := hall x List.mem_cons_self
    have hacc' : (LkLevel.max acc x).structDepth ≤ M + 1 := by
      simp only [LkLevel.structDepth, Nat.max_def]; split <;> omega
    have hrec := lkMkNaryMax_structDepth_le xs (.max acc x) (M + 1) hacc'
      (fun y hy => Nat.le_trans (hall y (List.mem_cons_of_mem _ hy)) (Nat.le_succ _)); omega
private theorem lkReduceMax_length_le (xs : List LkLevel) :
    (lkReduceMax xs).length ≤ xs.length := by
  have hddLen : ∀ ys : List LkLevel, (lkDedupMaxArgs ys).length ≤ ys.length := by
    intro ys; induction ys with
    | nil => simp [lkDedupMaxArgs]
    | cons _ rest ih =>
      cases rest with
      | nil => simp [lkDedupMaxArgs]
      | cons _ _ => unfold lkDedupMaxArgs; split; · exact Nat.le_trans ih (Nat.le_succ _)
                    · simp only [List.length_cons] at ih ⊢; omega
  have hdropLen : ∀ ys : List LkLevel, (lkDropSubsumedExplicit ys).length ≤ ys.length := by
    intro ys; cases ys with
    | nil => simp [lkDropSubsumedExplicit]
    | cons _ _ => unfold lkDropSubsumedExplicit; dsimp only; split; · exact Nat.le_succ _
                  · exact Nat.le_refl _
  exact Nat.le_trans (hdropLen _) (Nat.le_trans (hddLen _)
    (by rw [lkSortLevelsLex_length]; exact Nat.le_refl _))
private theorem lkFlattenMax_structDepth_le {u x : LkLevel} (hx : x ∈ lkFlattenMax u) :
    x.structDepth ≤ u.structDepth := by
  induction u with
  | max _ _ iha ihb =>
    simp only [lkFlattenMax, List.mem_append] at hx
    simp only [LkLevel.structDepth, Nat.max_def]
    rcases hx with h1 | h2
    · have := iha h1; split <;> omega
    · have := ihb h2; split <;> omega
  | _ => simp only [lkFlattenMax, List.mem_singleton] at hx; subst hx; exact Nat.le_refl _
private theorem lkFinishMaxLex_flat_bound {xs : List LkLevel} (hne : xs ≠ [])
    (hnm : ∀ x ∈ xs, ∀ a b, x ≠ .max a b) (k M : Nat) (hM : ∀ x ∈ xs, x.structDepth ≤ M) :
    (lkFinishMaxLex xs k).structDepth ≤ M + k + xs.length - 1 ∧
    (lkFlattenMax (lkFinishMaxLex xs k)).length ≤ xs.length ∧
    ∀ y ∈ lkFlattenMax (lkFinishMaxLex xs k), y.structDepth ≤ M + k := by
  have hsort : lkSortLevelsLex xs ≠ [] := fun h =>
    hne (List.eq_nil_of_length_eq_zero (by rw [← lkSortLevelsLex_length, h]; rfl))
  have hredNe : lkReduceMax xs ≠ [] := lkDropSubsumedExplicit_ne_nil (lkDedupMaxArgs_ne_nil hsort)
  have hredLen := lkReduceMax_length_le xs
  have hredSub : ∀ x ∈ lkReduceMax xs, x ∈ xs := fun x hx => ((lkReduceMax_mem_iff xs x).mp hx).1
  unfold lkFinishMaxLex
  change (match lkReduceMax xs with
      | [] => LkLevel.zero.addOffset k
      | d :: ds => lkMkNaryMax ((d :: ds).map (fun (x : LkLevel) => x.addOffset k))).structDepth ≤ _
    ∧ (lkFlattenMax (match lkReduceMax xs with
      | [] => LkLevel.zero.addOffset k
      | d :: ds => lkMkNaryMax ((d :: ds).map (fun (x : LkLevel) => x.addOffset k)))).length ≤ _ ∧
    ∀ y ∈ lkFlattenMax (match lkReduceMax xs with
      | [] => LkLevel.zero.addOffset k
      | d :: ds => lkMkNaryMax ((d :: ds).map (fun (x : LkLevel) => x.addOffset k))),
      y.structDepth ≤ M + k
  cases h : lkReduceMax xs with
  | nil => exact absurd h hredNe
  | cons d ds =>
    dsimp only; rw [h] at hredLen
    have hdM : (d.addOffset k).structDepth ≤ M + k := by
      rw [lkLevel_addOffset_structDepth]
      have := hM d (hredSub d (by rw [h]; exact List.mem_cons_self)); omega
    have hdsM : ∀ y ∈ ds.map (fun x => x.addOffset k), y.structDepth ≤ M + k := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; rw [lkLevel_addOffset_structDepth]
      have := hM x (hredSub x (by rw [h]; exact List.mem_cons_of_mem _ hx)); omega
    have hnotMax : ∀ x ∈ d :: ds, ∀ a b, x.addOffset k ≠ .max a b := fun x hx => by
      cases k with
      | zero => exact hnm x (hredSub x (by rw [h]; exact hx))
      | succ _ => intro _ _ hc; cases hc
    have hflat : lkFlattenMax (lkMkNaryMax ((d :: ds).map (fun x => x.addOffset k))) =
        (d :: ds).map (fun x => x.addOffset k) := by
      simp only [List.map_cons, lkMkNaryMax]
      rw [lkFlattenMax_foldl_max (ds.map _) (d.addOffset k) (fun y hy => by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
            exact hnotMax x (List.mem_cons_of_mem _ hx)),
          lkFlattenMax_of_not_max (hnotMax d List.mem_cons_self)]; rfl
    have hd_bound : (lkMkNaryMax ((d :: ds).map (fun x => x.addOffset k))).structDepth ≤
        M + k + ds.length := by
      simpa only [List.map_cons, lkMkNaryMax, List.length_map] using
        lkMkNaryMax_structDepth_le (ds.map (fun x => x.addOffset k)) (d.addOffset k) (M + k)
          hdM hdsM
    simp only [List.length_cons] at hredLen
    refine ⟨by omega, by rw [hflat, List.length_map, List.length_cons]; exact hredLen, ?_⟩
    intro y hy; rw [hflat, List.map_cons, List.mem_cons] at hy
    rcases hy with rfl | hy'
    · exact hdM
    · exact hdsM y hy'
/-- Joint structural depth + flatten-length bound for `lkLevelNormalizeLex`. -/
theorem lkLevelNormalizeLex_bounds :
    ∀ (n : Nat) (u : LkLevel), lkLevelSize u ≤ n →
      (lkLevelNormalizeLex u).structDepth < lkLevelSize u ∧
      (lkFlattenMax (lkLevelNormalizeLex u)).length ≤ lkLevelSize u ∧
      ∀ x ∈ lkFlattenMax (lkLevelNormalizeLex u),
        x.structDepth + (lkFlattenMax (lkLevelNormalizeLex u)).length ≤ lkLevelSize u
  | 0, u, hsz => absurd (lkLevelSize_pos u) (by omega)
  | n + 1, u, hsz => by
    have hbase := lkLevel_size_eq_offset_add_base u
    have hpair : ∀ (l1 l2 : LkLevel) (k : Nat), lkLevelSize l1 ≤ n → lkLevelSize l2 ≤ n →
        let r := lkFinishMaxLex
          (lkFlattenMax (lkLevelNormalizeLex l1) ++ lkFlattenMax (lkLevelNormalizeLex l2)) k
        r.structDepth < k + lkLevelSize l1 + lkLevelSize l2 + 1 ∧
        (lkFlattenMax r).length ≤ lkLevelSize l1 + lkLevelSize l2 ∧
        ∀ x ∈ lkFlattenMax r, x.structDepth + (lkFlattenMax r).length ≤
          k + lkLevelSize l1 + lkLevelSize l2 := fun l1 l2 k h1 h2 => by
      have ih1 := lkLevelNormalizeLex_bounds n l1 h1; have ih2 := lkLevelNormalizeLex_bounds n l2 h2
      let f1 := lkFlattenMax (lkLevelNormalizeLex l1)
      let f2 := lkFlattenMax (lkLevelNormalizeLex l2)
      let M := max (lkLevelSize l1 - f1.length) (lkLevelSize l2 - f2.length)
      have hM : ∀ x ∈ f1 ++ f2, x.structDepth ≤ M := fun x hx => by
        rcases List.mem_append.mp hx with h | h
        · have := ih1.2.2 x h; dsimp [M, f1]; omega
        · have := ih2.2.2 x h; dsimp [M, f2]; omega
      have hne : f1 ++ f2 ≠ [] := fun h => lkFlattenMax_ne_nil _ (List.append_eq_nil_iff.mp h).1
      have hnm : ∀ x ∈ f1 ++ f2, ∀ a b, x ≠ .max a b := fun x hx => by
        rcases List.mem_append.mp hx with h | h
        · exact lkFlattenMax_not_max h
        · exact lkFlattenMax_not_max h
      have hfb := lkFinishMaxLex_flat_bound hne hnm k M hM
      have hsum : M + (f1.length + f2.length) ≤ lkLevelSize l1 + lkLevelSize l2 := by
        have ha : f1.length ≤ lkLevelSize l1 := ih1.2.1
        have hb : f2.length ≤ lkLevelSize l2 := ih2.2.1; dsimp only [M]; omega
      have hfl1 := hfb.1; have hfl2 := hfb.2.1; have hfl3 := hfb.2.2
      simp only [List.length_append] at hfl1 hfl2; dsimp only [f1, f2] at hfl1 hfl2 hfl3 hsum ⊢
      exact ⟨by omega, by omega, fun x hx => by have := hfl3 x hx; omega⟩
    cases hb : u.getLevelOffset with
    | zero | param _ | mvar _ =>
      rw [lkLevelNormalizeLex_of_cheap ((lkLevelIsAlreadyNormCheap_iff_base u).mpr (by simp [hb]))]
      rw [lkFlattenMax_of_not_max (fun _ _ e => by subst e; simp [LkLevel.getLevelOffset] at hb)]
      have hd := lkLevel_structDepth_lt_size u; have hpos := lkLevelSize_pos u
      exact ⟨hd, by simp; omega, fun x hx => by simp at hx; subst hx; simp; omega⟩
    | succ v => exact absurd hb (lkLevel_getLevelOffset_ne_succ u v)
    | max l1 l2 =>
      rw [hb] at hbase; simp only [lkLevelSize] at hbase
      have hp := hpair l1 l2 u.getOffset (by omega) (by omega)
      rw [lkLevelNormalizeLex_of_base_max hb]
      exact ⟨by omega, by omega, fun x hx => by have := hp.2.2 x hx; omega⟩
    | imax l1 l2 =>
      rw [hb] at hbase; simp only [lkLevelSize] at hbase
      cases hnz : l2.isNeverZero with
      | true =>
        have hp := hpair l1 l2 0 (by omega) (by omega)
        rw [lkLevelNormalizeLex_of_base_imax_nz hb hnz]
        cases hk : u.getOffset with
        | zero => simp only [LkLevel.addOffset]
                  exact ⟨by omega, by omega, fun x hx => by have := hp.2.2 x hx; omega⟩
        | succ k' =>
          have hnmS : ∀ a b, ((lkFinishMaxLex (lkFlattenMax (lkLevelNormalizeLex l1) ++
              lkFlattenMax (lkLevelNormalizeLex l2)) 0).addOffset (k' + 1)) ≠ .max a b :=
            fun _ _ hc => by cases hc
          rw [lkFlattenMax_of_not_max hnmS, lkLevel_addOffset_structDepth]
          exact ⟨by omega, by simp; omega, fun x hx => by
            simp at hx; subst hx; rw [lkLevel_addOffset_structDepth]; simp; omega⟩
      | false =>
        have ih1 := lkLevelNormalizeLex_bounds n l1 (by omega)
        have ih2 := lkLevelNormalizeLex_bounds n l2 (by omega)
        rw [lkLevelNormalizeLex_of_base_imax_not_nz hb hnz]
        have h1d := ih1.1; have h1l := ih1.2.1; have h2d := ih2.1; have h2l := ih2.2.1
        have him : (lkMkIMaxAux (lkLevelNormalizeLex l1) (lkLevelNormalizeLex l2)).structDepth <
              lkLevelSize l1 + lkLevelSize l2 + 1 ∧
            (lkFlattenMax (lkMkIMaxAux (lkLevelNormalizeLex l1) (lkLevelNormalizeLex l2))).length ≤
              lkLevelSize l1 + lkLevelSize l2 + 1 ∧
            ∀ x ∈ lkFlattenMax (lkMkIMaxAux (lkLevelNormalizeLex l1) (lkLevelNormalizeLex l2)),
              x.structDepth + (lkFlattenMax (lkMkIMaxAux (lkLevelNormalizeLex l1)
                (lkLevelNormalizeLex l2))).length ≤ lkLevelSize l1 + lkLevelSize l2 + 1 := by
          unfold lkMkIMaxAux; split
          · simp [LkLevel.structDepth, lkFlattenMax]
          · split
            · exact ⟨by omega, by omega, fun x hx => by have := ih2.2.2 x hx; omega⟩
            · split
              · exact ⟨by omega, by omega, fun x hx => by have := ih1.2.2 x hx; omega⟩
              · simp only [LkLevel.structDepth, Nat.max_def, lkFlattenMax, List.length_singleton,
                  List.mem_singleton]
                exact ⟨by split <;> omega, by omega, fun x hx => by
                  subst hx; simp only [LkLevel.structDepth, Nat.max_def]; split <;> omega⟩
        have him1 := him.1; have him2 := him.2.1; have him3 := him.2.2
        cases hk : u.getOffset with
        | zero => simp only [LkLevel.addOffset]
                  exact ⟨by omega, by omega, fun x hx => by have := him3 x hx; omega⟩
        | succ k' =>
          have hnmS : ∀ a b,
              (lkMkIMaxAux (lkLevelNormalizeLex l1) (lkLevelNormalizeLex l2)).addOffset (k' + 1) ≠
                .max a b := fun _ _ hc => by cases hc
          rw [lkFlattenMax_of_not_max hnmS, lkLevel_addOffset_structDepth]
          exact ⟨by omega, by simp; omega, fun x hx => by
            simp at hx; subst hx; rw [lkLevel_addOffset_structDepth]; simp; omega⟩
theorem lkLevelNormalizeLex_structDepth_lt (u : LkLevel) :
    (lkLevelNormalizeLex u).structDepth < lkLevelSize u :=
  (lkLevelNormalizeLex_bounds (lkLevelSize u) u (Nat.le_refl _)).1
theorem lkLevelNormalizeLex_flat_offset_lt {u x : LkLevel}
    (hx : x ∈ lkFlattenMax (lkLevelNormalizeLex u)) : x.getOffset < lkLevelSize u := by
  have hd := lkLevel_getOffset_le_structDepth x; have hf := lkFlattenMax_structDepth_le hx
  have hn := lkLevelNormalizeLex_structDepth_lt u; omega
/-! ## 4. Logical Frame Stack, Work Measure, & Chain Invariant -/
/-- Logical frame on `lk_level_normalize`'s explicit 4-word `frames` stack. -/
inductive LkNormFrame where
  | maxFrame (k abase pbase : BitVec 64) (orig : LkLevel)
      (argSlice : List (LkLevel × BitVec 64)) (pendSlice : List (LkLevel × BitVec 64))
  | imaxLhs (k : BitVec 64) (orig rhs : LkLevel) (rhsPtr : BitVec 64)
  | imaxRhs (k : BitVec 64) (orig lhsNorm : LkLevel) (lhsPtr rhsPtr : BitVec 64)
  | addOff (k : BitVec 64) (orig : LkLevel)
@[expose] def LkNormFrame.orig : LkNormFrame → LkLevel
  | .maxFrame _ _ _ o _ _ | .imaxLhs _ o _ _ | .imaxRhs _ o _ _ _ | .addOff _ o => o
@[expose] def LkNormFrame.words : LkNormFrame → BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64
  | .maxFrame k ab pb _ _ _ => (0#64, k, ab, pb)
  | .imaxLhs k _ _ rp => (1#64, k, rp, 0#64)
  | .imaxRhs k _ _ lp rp => (2#64, k, rp, lp)
  | .addOff k _ => (3#64, k, 0#64, 0#64)
@[expose] def LkNormFrame.argSlice : LkNormFrame → List (LkLevel × BitVec 64)
  | .maxFrame _ _ _ _ a _ => a | _ => []
@[expose] def LkNormFrame.pendSlice : LkNormFrame → List (LkLevel × BitVec 64)
  | .maxFrame _ _ _ _ _ p => p | _ => []
@[expose] def lkNormQuadWords : List LkNormFrame → List (BitVec 64)
  | [] => []
  | f :: fs => let (w0, w1, w2, w3) := f.words; w0 :: w1 :: w2 :: w3 :: lkNormQuadWords fs
@[expose] def lkNormAllArgs : List LkNormFrame → List (LkLevel × BitVec 64)
  | [] => [] | f :: fs => f.argSlice ++ lkNormAllArgs fs
@[expose] def lkNormAllPend : List LkNormFrame → List (LkLevel × BitVec 64)
  | [] => [] | f :: fs => f.pendSlice ++ lkNormAllPend fs
theorem lkNormQuadWords_length (fs : List LkNormFrame) :
    (lkNormQuadWords fs).length = 4 * fs.length := by
  induction fs with | nil => rfl | cons _ _ ih => simp [lkNormQuadWords, ih]; omega
theorem lkNormQuadWords_append (a b : List LkNormFrame) :
    lkNormQuadWords (a ++ b) = lkNormQuadWords a ++ lkNormQuadWords b := by
  induction a with | nil => rfl | cons _ _ ih => simp [lkNormQuadWords, ih]
theorem lkNormAllArgs_append (a b : List LkNormFrame) :
    lkNormAllArgs (a ++ b) = lkNormAllArgs a ++ lkNormAllArgs b := by
  induction a with | nil => rfl | cons _ _ ih => simp [lkNormAllArgs, ih, List.append_assoc]
theorem lkNormAllPend_append (a b : List LkNormFrame) :
    lkNormAllPend (a ++ b) = lkNormAllPend a ++ lkNormAllPend b := by
  induction a with | nil => rfl | cons _ _ ih => simp [lkNormAllPend, ih, List.append_assoc]
@[expose] def lkNormPendFlat (pendSlice : List (LkLevel × BitVec 64)) : List LkLevel :=
  pendSlice.reverse.flatMap (fun p => lkFlattenMax (lkLevelNormalizeLex p.1))
theorem lkNormPendFlat_snoc (ps : List (LkLevel × BitVec 64)) (u : LkLevel) (p : BitVec 64) :
    lkNormPendFlat (ps ++ [(u, p)]) =
      lkFlattenMax (lkLevelNormalizeLex u) ++ lkNormPendFlat ps := by
  simp [lkNormPendFlat, List.reverse_append]
@[expose] def lkNormFrameApply : LkNormFrame → LkLevel → LkLevel
  | .maxFrame k _ _ _ args pend, v =>
    lkFinishMaxLex (args.map Prod.fst ++ lkFlattenMax v ++ lkNormPendFlat pend) k.toNat
  | .imaxLhs k _ rhs _, v => (lkMkIMaxAux v (lkLevelNormalizeLex rhs)).addOffset k.toNat
  | .imaxRhs k _ lhsNorm _ _, v => (lkMkIMaxAux lhsNorm v).addOffset k.toNat
  | .addOff k _, v => v.addOffset k.toNat
@[expose] def LkNormChainRev (lu0 : LkLevel) : List LkNormFrame → LkLevel → Prop
  | [], cur => lkLevelNormalizeLex cur = lkLevelNormalizeLex lu0 ∧ lkLevelSize cur ≤ lkLevelSize lu0
  | f :: belowRev, cur =>
    lkNormFrameApply f (lkLevelNormalizeLex cur) = lkLevelNormalizeLex f.orig ∧
    lkLevelSize cur ≤ lkLevelSize f.orig ∧ LkNormChainRev lu0 belowRev f.orig
theorem LkNormChainRev.size_le {lu0 : LkLevel} :
    ∀ {fsRev : List LkNormFrame} {cur : LkLevel},
      LkNormChainRev lu0 fsRev cur → lkLevelSize cur ≤ lkLevelSize lu0
  | [], _, h => h.2
  | _ :: _, _, ⟨_, hle, hrest⟩ => Nat.le_trans hle (LkNormChainRev.size_le hrest)
@[expose] def lkNormWork : LkLevel → Nat
  | .zero | .param _ | .mvar _ => 2
  | .succ u => 2 + lkNormWork u
  | .max a b | .imax a b => 6 + lkNormWork a + lkNormWork b
theorem lkNormWork_eq_offset_add_base (u : LkLevel) :
    lkNormWork u = 2 * u.getOffset + lkNormWork u.getLevelOffset := by
  induction u with
  | succ _ ih => simp only [lkNormWork, LkLevel.getOffset, LkLevel.getLevelOffset]; omega
  | _ => simp [LkLevel.getOffset, LkLevel.getLevelOffset]
@[expose] def lkNormPendWork : List (LkLevel × BitVec 64) → Nat
  | [] => 0 | (p, _) :: rest => (2 + lkNormWork p) + lkNormPendWork rest
theorem lkNormPendWork_append (a b : List (LkLevel × BitVec 64)) :
    lkNormPendWork (a ++ b) = lkNormPendWork a + lkNormPendWork b := by
  induction a with
  | nil => simp [lkNormPendWork]
  | cons x _ ih => rcases x with ⟨_, _⟩; simp only [List.cons_append, lkNormPendWork, ih]; omega
@[expose] def lkNormFrameWork : LkNormFrame → Nat
  | .maxFrame _ _ _ _ _ pend => 1 + lkNormPendWork pend
  | .imaxLhs _ _ rhs _ => 3 + lkNormWork rhs
  | .imaxRhs _ _ _ _ _ | .addOff _ _ => 1
@[expose] def lkNormFramesWork : List LkNormFrame → Nat
  | [] => 0 | f :: fs => lkNormFrameWork f + lkNormFramesWork fs
theorem lkNormFramesWork_append (a b : List LkNormFrame) :
    lkNormFramesWork (a ++ b) = lkNormFramesWork a + lkNormFramesWork b := by
  induction a with | nil => simp [lkNormFramesWork]
                   | cons _ _ ih => simp only [List.cons_append, lkNormFramesWork, ih]; omega
@[expose] def lkNormStateWork (oom hasRes : BitVec 32) (cur : LkLevel)
    (fs : List LkNormFrame) : Nat :=
  if oom ≠ 0#32 then 0
  else 1 + lkNormFramesWork fs + (if hasRes = 0#32 then 1 + lkNormWork cur else 0)
/-! ## 5. Low-Level BitVec, `AllocMap`, 1-Word & 4-Word Stack Helpers -/
theorem wpCall {Γ : Env} {as bs cs : List Ty} {nm : Sym} {S : Spec as bs}
    {xs : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont cs} {m : Mem 64} {Q : Post cs}
    {X : XPost} (h : Γ.Has nm S) (hs : S (vals xs) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (Expr.call nm xs k) m := wp_call_of_spec xs k (h _ _ _ _ hs)
theorem jnz_t {b : Bool} {P Q : Prop} (hb : b = true) (hp : P) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun _ => hp, fun h => by rw [hb] at h; cases h⟩
theorem jnz_f {b : Bool} {P Q : Prop} (hb : b = false) (hq : Q) :
    (b = true → P) ∧ (b = false → Q) := ⟨(fun h => by rw [hb] at h; cases h), fun _ => hq⟩
theorem jnz_p {P A B : Prop} (hp : P) (ha : A) : (P → A) ∧ (¬ P → B) :=
  ⟨fun _ => ha, fun h => absurd hp h⟩
theorem jnz_np {P A B : Prop} (hp : ¬ P) (hb : B) : (P → A) ∧ (¬ P → B) :=
  ⟨fun h => absurd h hp, fun _ => hb⟩
theorem jnz_ne_t {α : Type} {a b : α} {A B : Prop} (h : a ≠ b) (ha : A) :
    (¬ a = b → A) ∧ (a = b → B) := ⟨fun _ => ha, fun heq => absurd heq h⟩
theorem jnz_ne_f {α : Type} {a b : α} {A B : Prop} (h : a = b) (hb : B) :
    (¬ a = b → A) ∧ (a = b → B) := ⟨fun hn => absurd h hn, fun _ => hb⟩
theorem wp_fwd_join {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (h : ∀ J : Cont ts, (∀ xs ml, wp Γ Q X (b xs) ml → J xs ml) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons b .nil) entry) m :=
  wp_join_group (fun xs ml => wp Γ Q X (b xs) ml) (fun _ _ _ hb => hb) h
theorem bv64_add_nat {a : BitVec 64} {n : Nat} (h : a.toNat + n < 2 ^ 64) :
    (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt h]
theorem bv64_add1 {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + (1 : BitVec 64)).toNat = a.toNat + 1 := bv64_add_nat h
theorem bv64_add2 {a : BitVec 64} (h : a.toNat + 2 < 2 ^ 64) :
    (a + (2 : BitVec 64)).toNat = a.toNat + 2 := bv64_add_nat h
theorem bv64_add3 {a : BitVec 64} (h : a.toNat + 3 < 2 ^ 64) :
    (a + (3 : BitVec 64)).toNat = a.toNat + 3 := bv64_add_nat h
theorem bv64_sub1 {a : BitVec 64} (h : 0 < a.toNat) :
    (a - (1 : BitVec 64)).toNat = a.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ a.toNat; omega)),
    show (1 : BitVec 64).toNat = 1 from rfl]
theorem bv64_sub_nat {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)
theorem bv64_ult_t {a b : BitVec 64} (h : a.toNat < b.toNat) : a.ult b = true := by
  simp [BitVec.ult, h]
theorem bv64_ult_f {a b : BitVec 64} (h : ¬ a.toNat < b.toNat) : a.ult b = false := by
  simp [BitVec.ult, h]
theorem bv64_ule_f {a b : BitVec 64} (h : ¬ a.toNat ≤ b.toNat) : a.ule b = false := by
  simp [BitVec.ule, h]
theorem bv64_shl1 {c : BitVec 64} (h : c.toNat ≤ 0x01000000) :
    (c <<< (1 : Nat)).toNat = 2 * c.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
theorem bv64_shl1_add2 {c : BitVec 64} (h : c.toNat ≤ 0x01000000) :
    ((c <<< (1 : Nat)) + (2 : BitVec 64)).toNat = 2 * c.toNat + 2 := by
  have h1 := bv64_shl1 h; have h2 := bv64_add2 (a := c <<< (1 : Nat)) (by omega); omega
theorem bv64_mul32 {c : BitVec 64} (h : c.toNat ≤ 0x02000002) :
    (c * (32 : BitVec 64)).toNat = 32 * c.toNat := by
  rw [BitVec.toNat_mul, show (32 : BitVec 64).toNat = 32 from rfl, Nat.mul_comm,
    Nat.mod_eq_of_lt (by omega)]
theorem bv64_shl2 {k : BitVec 64} (h : k.toNat < 2 ^ 58) :
    (k <<< (2 : Nat)).toNat = 4 * k.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
theorem lkQuadAddr (stk k : BitVec 64) (hk : k.toNat < 2 ^ 58) :
    stk + (k <<< (2 : Nat)) * (8 : BitVec 64) = stk + BitVec.ofNat 64 (32 * k.toNat) ∧
    stk + ((k <<< (2 : Nat)) + (1 : BitVec 64)) * (8 : BitVec 64) =
      stk + BitVec.ofNat 64 (32 * k.toNat + 8) ∧
    stk + ((k <<< (2 : Nat)) + (2 : BitVec 64)) * (8 : BitVec 64) =
      stk + BitVec.ofNat 64 (32 * k.toNat + 16) ∧
    stk + ((k <<< (2 : Nat)) + (3 : BitVec 64)) * (8 : BitVec 64) =
      stk + BitVec.ofNat 64 (32 * k.toNat + 24) := by
  have h4 := bv64_shl2 hk; have h41 := bv64_add1 (a := k <<< (2 : Nat)) (by omega)
  have h42 := bv64_add2 (a := k <<< (2 : Nat)) (by omega)
  have h43 := bv64_add3 (a := k <<< (2 : Nat)) (by omega)
  exact ⟨by rw [bv64_mul8_eq _ (by omega), h4]; congr 1; congr 1; omega,
    by rw [bv64_mul8_eq _ (by omega), h41, h4]; congr 1; congr 1; omega,
    by rw [bv64_mul8_eq _ (by omega), h42, h4]; congr 1; congr 1; omega,
    by rw [bv64_mul8_eq _ (by omega), h43, h4]; congr 1; congr 1; omega⟩
/-- Three-buffer allocation map (`frames`, `args`, `pend`) layered over caller `ext`. -/
@[expose] def allocMap3 (ext : AllocMap) (fPtr : BitVec 64) (fCap : Nat)
    (aPtr : BitVec 64) (aCap : Nat) (pPtr : BitVec 64) (pCap : Nat) : AllocMap :=
  AllocMap.insert (AllocMap.insert (AllocMap.insert ext fPtr fCap) aPtr aCap) pPtr pCap
/-- Distinctness + freshness of the 3 scratch buffer pointers relative to caller `ext`. -/
@[expose] def Alloc3Fresh (ext : AllocMap) (fPtr aPtr pPtr : BitVec 64) : Prop :=
  fPtr ≠ 0#64 ∧ aPtr ≠ 0#64 ∧ pPtr ≠ 0#64 ∧
  ext fPtr = none ∧ ext aPtr = none ∧ ext pPtr = none ∧
  fPtr ≠ aPtr ∧ fPtr ≠ pPtr ∧ aPtr ≠ pPtr
theorem allocMap_erase_insert6 {ext : AllocMap} {p : BitVec 64} {cap : Nat}
    (hnone : ext p = none) : AllocMap.erase (AllocMap.insert ext p cap) p = ext := by
  funext q; unfold AllocMap.erase AllocMap.insert; by_cases hq : q = p <;> simp [hq, hnone]
theorem allocMap3_lookup {ext : AllocMap} {fPtr aPtr pPtr : BitVec 64} {fCap aCap pCap : Nat}
    (hf : Alloc3Fresh ext fPtr aPtr pPtr) :
    allocMap3 ext fPtr fCap aPtr aCap pPtr pCap fPtr = some fCap ∧
    allocMap3 ext fPtr fCap aPtr aCap pPtr pCap aPtr = some aCap ∧
    allocMap3 ext fPtr fCap aPtr aCap pPtr pCap pPtr = some pCap := by
  rcases hf with ⟨_, _, _, _, _, _, hfa, hfp, hap⟩
  exact ⟨by simp [allocMap3, AllocMap.insert, hfa, hfp],
    by simp [allocMap3, AllocMap.insert, hap],
    by simp [allocMap3, AllocMap.insert]⟩
theorem allocMap3_realloc_f {ext : AllocMap} {fPtr aPtr pPtr np : BitVec 64}
    {fCap aCap pCap newCap : Nat} (hf : Alloc3Fresh ext fPtr aPtr pPtr) (hnp0 : np ≠ 0#64)
    (hnone : AllocMap.erase (allocMap3 ext fPtr fCap aPtr aCap pPtr pCap) fPtr np = none) :
    Alloc3Fresh ext np aPtr pPtr ∧
    AllocMap.insert (AllocMap.erase (allocMap3 ext fPtr fCap aPtr aCap pPtr pCap) fPtr) np newCap =
      allocMap3 ext np newCap aPtr aCap pPtr pCap := by
  rcases hf with ⟨_, ha0, hp0, hfN, haN, hpN, hfa, hfp, hap⟩
  have hnpA : np ≠ aPtr := fun h => by
    subst h; simp [AllocMap.erase, allocMap3, AllocMap.insert, Ne.symm hfa, hap] at hnone
  have hnpP : np ≠ pPtr := fun h => by
    subst h; simp [AllocMap.erase, allocMap3, AllocMap.insert, Ne.symm hfp] at hnone
  have hnpE : ext np = none := by
    by_cases hnf : np = fPtr; · subst hnf; exact hfN
    · simpa [AllocMap.erase, allocMap3, AllocMap.insert, hnf, hnpA, hnpP] using hnone
  refine ⟨⟨hnp0, ha0, hp0, hnpE, haN, hpN, hnpA, hnpP, hap⟩, ?_⟩
  funext q; unfold AllocMap.insert AllocMap.erase allocMap3
  by_cases hqn : q = np; · subst hqn; simp [hnpA, hnpP]
  · by_cases hqp : q = pPtr; · subst hqp; simp [hqn, Ne.symm hfp]
    · by_cases hqa : q = aPtr; · subst hqa; simp [hqn, hqp, Ne.symm hfa]
      · by_cases hqf : q = fPtr; · subst hqf; simp [hqn, hqp, hqa, hfN]
        · simp [hqn, hqp, hqa, hqf]
theorem allocMap3_realloc_a {ext : AllocMap} {fPtr aPtr pPtr np : BitVec 64}
    {fCap aCap pCap newCap : Nat} (hf : Alloc3Fresh ext fPtr aPtr pPtr) (hnp0 : np ≠ 0#64)
    (hnone : AllocMap.erase (allocMap3 ext fPtr fCap aPtr aCap pPtr pCap) aPtr np = none) :
    Alloc3Fresh ext fPtr np pPtr ∧
    AllocMap.insert (AllocMap.erase (allocMap3 ext fPtr fCap aPtr aCap pPtr pCap) aPtr) np newCap =
      allocMap3 ext fPtr fCap np newCap pPtr pCap := by
  rcases hf with ⟨hf0, _, hp0, hfN, haN, hpN, hfa, hfp, hap⟩
  have hnpF : fPtr ≠ np := fun h => by
    subst h; simp [AllocMap.erase, allocMap3, AllocMap.insert, hfa, hfp] at hnone
  have hnpP : np ≠ pPtr := fun h => by
    subst h; simp [AllocMap.erase, allocMap3, AllocMap.insert, Ne.symm hap] at hnone
  have hnpE : ext np = none := by
    by_cases hna : np = aPtr; · subst hna; exact haN
    · simpa [AllocMap.erase, allocMap3, AllocMap.insert, hna, Ne.symm hnpF, hnpP] using hnone
  refine ⟨⟨hf0, hnp0, hp0, hfN, hnpE, hpN, hnpF, hfp, hnpP⟩, ?_⟩
  funext q; unfold AllocMap.insert AllocMap.erase allocMap3
  by_cases hqn : q = np; · subst hqn; simp [hnpP]
  · by_cases hqp : q = pPtr; · subst hqp; simp [hqn, Ne.symm hap]
    · by_cases hqa : q = aPtr; · subst hqa; simp [hqn, hqp, Ne.symm hfa, haN]
      · by_cases hqf : q = fPtr; · subst hqf; simp [hqn, hqp, hqa]
        · simp [hqn, hqp, hqa, hqf]
theorem allocMap3_realloc_p {ext : AllocMap} {fPtr aPtr pPtr np : BitVec 64}
    {fCap aCap pCap newCap : Nat} (hf : Alloc3Fresh ext fPtr aPtr pPtr) (hnp0 : np ≠ 0#64)
    (hnone : AllocMap.erase (allocMap3 ext fPtr fCap aPtr aCap pPtr pCap) pPtr np = none) :
    Alloc3Fresh ext fPtr aPtr np ∧
    AllocMap.insert (AllocMap.erase (allocMap3 ext fPtr fCap aPtr aCap pPtr pCap) pPtr) np newCap =
      allocMap3 ext fPtr fCap aPtr aCap np newCap := by
  rcases hf with ⟨hf0, ha0, _, hfN, haN, hpN, hfa, hfp, hap⟩
  have hnpF : fPtr ≠ np := fun h => by
    subst h; simp [AllocMap.erase, allocMap3, AllocMap.insert, hfp, hfa] at hnone
  have hnpA : aPtr ≠ np := fun h => by
    subst h; simp [AllocMap.erase, allocMap3, AllocMap.insert, hap] at hnone
  have hnpE : ext np = none := by
    by_cases hnp : np = pPtr; · subst hnp; exact hpN
    · simpa [AllocMap.erase, allocMap3, AllocMap.insert, hnp, Ne.symm hnpF,
        Ne.symm hnpA] using hnone
  refine ⟨⟨hf0, ha0, hnp0, hfN, haN, hnpE, hfa, hnpF, hnpA⟩, ?_⟩
  funext q; unfold AllocMap.insert AllocMap.erase allocMap3
  by_cases hqn : q = np; · subst hqn; simp
  · by_cases hqp : q = pPtr; · subst hqp; simp [hqn, Ne.symm hfp, Ne.symm hap, hpN]
    · simp [hqn, hqp]
theorem allocMap4_realloc_a {ext : AllocMap} {fPtr aPtr pPtr fsPtr np : BitVec 64}
    {fCap aCap pCap fsCap newCap : Nat} (hf : Alloc3Fresh ext fPtr aPtr pPtr)
    (hfsNone : allocMap3 ext fPtr fCap aPtr aCap pPtr pCap fsPtr = none) (hnp0 : np ≠ 0#64)
    (hnone : AllocMap.erase
      (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aCap pPtr pCap) fsPtr fsCap) aPtr np = none) :
    Alloc3Fresh ext fPtr np pPtr ∧
    allocMap3 ext fPtr fCap np newCap pPtr pCap fsPtr = none ∧
    AllocMap.insert (AllocMap.erase
      (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aCap pPtr pCap) fsPtr fsCap) aPtr) np newCap =
    AllocMap.insert (allocMap3 ext fPtr fCap np newCap pPtr pCap) fsPtr fsCap := by
  have hfa_fs : aPtr ≠ fsPtr := fun h => by
    subst h; rw [(allocMap3_lookup hf).2.1] at hfsNone; cases hfsNone
  have hnp_fs : np ≠ fsPtr := fun h => by
    subst h; simp [AllocMap.erase, AllocMap.insert, Ne.symm hfa_fs] at hnone
  have hnone3 : AllocMap.erase (allocMap3 ext fPtr fCap aPtr aCap pPtr pCap) aPtr np = none := by
    by_cases hna : np = aPtr; · subst hna; simp [AllocMap.erase]
    · simpa [AllocMap.erase, AllocMap.insert, hna, hnp_fs] using hnone
  obtain ⟨hf', heq3⟩ := allocMap3_realloc_a (newCap := newCap) hf hnp0 hnone3
  have hfsNone' : allocMap3 ext fPtr fCap np newCap pPtr pCap fsPtr = none := by
    rw [← heq3]; simp [AllocMap.insert, AllocMap.erase, Ne.symm hnp_fs, Ne.symm hfa_fs, hfsNone]
  refine ⟨hf', hfsNone', ?_⟩; rw [← heq3]; funext q; unfold AllocMap.insert AllocMap.erase
  by_cases hqn : q = np; · subst hqn; simp [hnp_fs]
  · by_cases hqf : q = fsPtr; · subst hqf; simp [hqn, Ne.symm hfa_fs]
    · simp [hqn, hqf]
theorem allocMap4_lookup_a {ext : AllocMap} {fPtr aPtr pPtr fsPtr : BitVec 64}
    {fCap aCap pCap fsCap : Nat} (hf : Alloc3Fresh ext fPtr aPtr pPtr)
    (hfsNone : allocMap3 ext fPtr fCap aPtr aCap pPtr pCap fsPtr = none) :
    AllocMap.insert (allocMap3 ext fPtr fCap aPtr aCap pPtr pCap) fsPtr fsCap aPtr = some aCap := by
  have hne : aPtr ≠ fsPtr := fun h => by
    subst h; rw [(allocMap3_lookup hf).2.1] at hfsNone; cases hfsNone
  simp [AllocMap.insert, hne, (allocMap3_lookup hf).2.1]
theorem lkBaseFreeBytes6 {rt pool p : BitVec 64} {σ : Type} {W : LkBaseWorld rt pool σ}
    {s : σ} {ext : AllocMap} {cap : Nat} {bs : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post []} {X : XPost} (hp0 : p ≠ 0#64) (hnone : ext p = none) (hlen : bs.length = cap)
    (hm : (W.Inv s (AllocMap.insert ext p cap) ⋆ bytes p bs ⋆ F) m)
    (hQ : ∀ m', (W.Inv s ext ⋆ F) m' → Q () m') : c0MheapFreeSpec (rt, p, ()) m Q X :=
  W.free_ok hp0 (by simp [AllocMap.insert]) (bytes_to_region_sep hlen hm) fun m' hm' =>
    hQ m' (by rwa [allocMap_erase_insert6 hnone] at hm')
private theorem bytes_pop8_6 {a : BitVec 64} {tl : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    (h8 : 8 ≤ tl.length) (hfit : tl.length ≤ 2 ^ 64) (hm : (bytes a tl ⋆ F) m) :
    ∃ v, (bytes (a + BitVec.ofNat 64 8) (tl.drop 8) ⋆ (cell64 a v ⋆ F)) m := by
  rw [bytes_prefix a tl 8 h8 hfit, sep_assoc] at hm
  obtain ⟨v, h⟩ := sep_ex_l.mp (sep_mono (fun _ => bytes8_to_cell64 (by simp; omega)) hm)
  change (cell64 a v ⋆ _) m at h; exact ⟨v, (by fperm h)⟩
theorem lkQuadSlotEq (stk w0 w1 w2 w3 : BitVec 64) (ws : List (BitVec 64)) (tl : List UInt8)
    (hmod : ws.length % 4 = 0) (hfit : 8 * (ws.length + 4) + tl.length ≤ 2 ^ 64) :
    bytes stk (bytes64 (ws ++ [w0, w1, w2, w3]) ++ tl) =
      (cell64 (stk + BitVec.ofNat 64 (8 * ws.length)) w0 ⋆
       cell64 (stk + BitVec.ofNat 64 (8 * ws.length + 8)) w1 ⋆
       cell64 (stk + BitVec.ofNat 64 (8 * ws.length + 16)) w2 ⋆
       cell64 (stk + BitVec.ofNat 64 (8 * ws.length + 24)) w3 ⋆
       (bytes stk (bytes64 ws) ⋆
        bytes (stk + BitVec.ofNat 64 (8 * (ws.length + 4))) tl)) := by
  have h1 : bytes64 (ws ++ [w0, w1, w2, w3]) ++ tl =
      bytes64 ws ++ (Int.toBytes 8 w0.toInt ++ (Int.toBytes 8 w1.toInt ++
        (Int.toBytes 8 w2.toInt ++ (Int.toBytes 8 w3.toInt ++ tl)))) := by
    rw [bytes64_append]; simp [bytes64, List.append_assoc]
  rw [h1, bytes_append_split stk _ _ (8 * ws.length) (bytes64_length ws)
      (by simp [bytes64_length, Int.toBytes_length]; omega),
    bytes_append_split _ _ _ 8 (by simp [Int.toBytes_length]) (by simp [Int.toBytes_length]; omega),
    bytes_append_split _ _ _ 8 (by simp [Int.toBytes_length]) (by simp [Int.toBytes_length]; omega),
    bytes_append_split _ _ _ 8 (by simp [Int.toBytes_length]) (by simp [Int.toBytes_length]; omega),
    bytes_append_split _ _ _ 8 (by simp [Int.toBytes_length]) (by simp [Int.toBytes_length]; omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add,
    show 8 * ws.length + 8 + 8 = 8 * ws.length + 16 by omega,
    show 8 * ws.length + 16 + 8 = 8 * ws.length + 24 by omega,
    show 8 * ws.length + 24 + 8 = 8 * (ws.length + 4) by omega]
  change (bytes stk _ ⋆ (cell64 _ w0 ⋆ (cell64 _ w1 ⋆
    (cell64 _ w2 ⋆ (cell64 _ w3 ⋆ bytes _ tl))))) = _; ac_rfl
theorem lkQuadPushPrep {stk : BitVec 64} {ws : List (BitVec 64)} {tail : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64}
    (htail32 : 32 ≤ tail.length) (hfit : 8 * ws.length + tail.length ≤ 2 ^ 64)
    (hm : (bytes stk (bytes64 ws ++ tail) ⋆ F) m) :
    ∃ v0 v1 v2 v3 : BitVec 64,
      (cell64 (stk + BitVec.ofNat 64 (8 * ws.length)) v0 ⋆
        cell64 (stk + BitVec.ofNat 64 (8 * ws.length + 8)) v1 ⋆
        cell64 (stk + BitVec.ofNat 64 (8 * ws.length + 16)) v2 ⋆
        cell64 (stk + BitVec.ofNat 64 (8 * ws.length + 24)) v3 ⋆
        (bytes stk (bytes64 ws) ⋆
         bytes (stk + BitVec.ofNat 64 (8 * (ws.length + 4))) (tail.drop 32) ⋆ F)) m := by
  rw [bytes_append_split stk _ _ (8 * ws.length) (bytes64_length ws)
      (by rw [List.length_append, bytes64_length]; omega)] at hm
  obtain ⟨v0, h1⟩ := bytes_pop8_6 (by omega) (by omega)
    (by fperm hm : (bytes (stk + BitVec.ofNat 64 (8 * ws.length)) tail ⋆
      (bytes stk (bytes64 ws) ⋆ F)) m)
  obtain ⟨v1, h2⟩ := bytes_pop8_6 (by simp; omega) (by simp; omega) h1
  obtain ⟨v2, h3⟩ := bytes_pop8_6 (by simp; omega) (by simp; omega) h2
  obtain ⟨v3, h4⟩ := bytes_pop8_6 (by simp; omega) (by simp; omega) h3
  refine ⟨v0, v1, v2, v3, ?_⟩
  simp only [List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 8 * ws.length + 8 + 8 = 8 * ws.length + 16 by omega,
    show 8 * ws.length + 16 + 8 = 8 * ws.length + 24 by omega,
    show 8 * ws.length + 24 + 8 = 8 * (ws.length + 4) by omega] at h4
  fperm h4
theorem lkQuadPushFinish {stk w0 w1 w2 w3 : BitVec 64} {ws : List (BitVec 64)} {tl : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hmod : ws.length % 4 = 0) (hfit : 8 * (ws.length + 4) + tl.length ≤ 2 ^ 64)
    (hm : (cell64 (stk + BitVec.ofNat 64 (8 * ws.length)) w0 ⋆
      cell64 (stk + BitVec.ofNat 64 (8 * ws.length + 8)) w1 ⋆
      cell64 (stk + BitVec.ofNat 64 (8 * ws.length + 16)) w2 ⋆
      cell64 (stk + BitVec.ofNat 64 (8 * ws.length + 24)) w3 ⋆
      (bytes stk (bytes64 ws) ⋆
       bytes (stk + BitVec.ofNat 64 (8 * (ws.length + 4))) tl ⋆ F)) m) :
    (bytes stk (bytes64 (ws ++ [w0, w1, w2, w3]) ++ tl) ⋆ F) m := by
  rw [lkQuadSlotEq stk w0 w1 w2 w3 ws tl hmod hfit]; fperm hm
section QuadCellHelpers
variable {a0 a1 a2 a3 v0 v1 v2 v3 a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
theorem lkQuadStore0 (w : BitVec 64)
    (hm : (cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ cell64 a3 v3 ⋆ R) m) (ha : a = a0) :
    storeOk m i64 a ∧ (cell64 a0 w ⋆ cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ cell64 a3 v3 ⋆ R)
      (storeMem m i64 a w) := by
  rw [ha]; obtain ⟨h1, h2⟩ := store_cell64 (a := a0) (v0 := v0)
    (R := cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ cell64 a3 v3 ⋆ R) w (by fperm hm); exact ⟨h1, by fperm h2⟩
theorem lkQuadStore1 (w : BitVec 64)
    (hm : (cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ cell64 a3 v3 ⋆ R) m) (ha : a = a1) :
    storeOk m i64 a ∧ (cell64 a0 v0 ⋆ cell64 a1 w ⋆ cell64 a2 v2 ⋆ cell64 a3 v3 ⋆ R)
      (storeMem m i64 a w) := by
  rw [ha]; obtain ⟨h1, h2⟩ := store_cell64 (a := a1) (v0 := v1)
    (R := cell64 a0 v0 ⋆ cell64 a2 v2 ⋆ cell64 a3 v3 ⋆ R) w (by fperm hm); exact ⟨h1, by fperm h2⟩
theorem lkQuadStore2 (w : BitVec 64)
    (hm : (cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ cell64 a3 v3 ⋆ R) m) (ha : a = a2) :
    storeOk m i64 a ∧ (cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ cell64 a2 w ⋆ cell64 a3 v3 ⋆ R)
      (storeMem m i64 a w) := by
  rw [ha]; obtain ⟨h1, h2⟩ := store_cell64 (a := a2) (v0 := v2)
    (R := cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ cell64 a3 v3 ⋆ R) w (by fperm hm); exact ⟨h1, by fperm h2⟩
theorem lkQuadStore3 (w : BitVec 64)
    (hm : (cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ cell64 a3 v3 ⋆ R) m) (ha : a = a3) :
    storeOk m i64 a ∧ (cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ cell64 a3 w ⋆ R)
      (storeMem m i64 a w) := by
  rw [ha]; obtain ⟨h1, h2⟩ := store_cell64 (a := a3) (v0 := v3)
    (R := cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ R) w (by fperm hm); exact ⟨h1, by fperm h2⟩
theorem lkQuadLoad0 {P : BitVec 64 → Prop}
    (hm : (cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ cell64 a3 v3 ⋆ R) m)
    (ha : a = a0) (hk : P v0) : ∃ v, loadVal m i64 a = some v ∧ P v :=
  load_cell64_step (R := cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ cell64 a3 v3 ⋆ R) _ (by fperm hm) ha hk
theorem lkQuadLoad1 {P : BitVec 64 → Prop}
    (hm : (cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ cell64 a3 v3 ⋆ R) m)
    (ha : a = a1) (hk : P v1) : ∃ v, loadVal m i64 a = some v ∧ P v :=
  load_cell64_step (R := cell64 a0 v0 ⋆ cell64 a2 v2 ⋆ cell64 a3 v3 ⋆ R) _ (by fperm hm) ha hk
theorem lkQuadLoad2 {P : BitVec 64 → Prop}
    (hm : (cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ cell64 a3 v3 ⋆ R) m)
    (ha : a = a2) (hk : P v2) : ∃ v, loadVal m i64 a = some v ∧ P v :=
  load_cell64_step (R := cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ cell64 a3 v3 ⋆ R) _ (by fperm hm) ha hk
theorem lkQuadLoad3 {P : BitVec 64 → Prop}
    (hm : (cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ cell64 a3 v3 ⋆ R) m)
    (ha : a = a3) (hk : P v3) : ∃ v, loadVal m i64 a = some v ∧ P v :=
  load_cell64_step (R := cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ R) _ (by fperm hm) ha hk
end QuadCellHelpers
private theorem lkU64SliceEq (base : BitVec 64) (pref mid : List (BitVec 64)) (tail : List UInt8)
    (hfit : 8 * (pref.length + mid.length) + tail.length ≤ 2 ^ 64) :
    bytes base (bytes64 (pref ++ mid) ++ tail) =
      (bytes (base + BitVec.ofNat 64 (8 * pref.length)) (bytes64 mid) ⋆
       bytes base (bytes64 pref) ⋆
       bytes (base + BitVec.ofNat 64 (8 * (pref.length + mid.length))) tail) := by
  rw [bytes64_append, List.append_assoc,
    bytes_append_split base _ _ (8 * pref.length) (bytes64_length pref)
      (by simp [bytes64_length]; omega),
    bytes_append_split (base + BitVec.ofNat 64 (8 * pref.length)) _ _ (8 * mid.length)
      (bytes64_length mid) (by simp [bytes64_length]; omega),
    addr_off_add, show 8 * pref.length + 8 * mid.length = 8 * (pref.length + mid.length) by omega]
  ac_rfl
theorem lkU64SliceSplit {base : BitVec 64} {pref mid : List (BitVec 64)} {tail : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64} (hfit : 8 * (pref.length + mid.length) + tail.length ≤ 2 ^ 64)
    (hm : (bytes base (bytes64 (pref ++ mid) ++ tail) ⋆ F) m) :
    (bytes (base + BitVec.ofNat 64 (8 * pref.length)) (bytes64 mid) ⋆ bytes base (bytes64 pref) ⋆
      bytes (base + BitVec.ofNat 64 (8 * (pref.length + mid.length))) tail ⋆ F) m := by
  rw [lkU64SliceEq base pref mid tail hfit] at hm; fperm hm
theorem lkU64SliceMerge {base : BitVec 64} {pref mid' : List (BitVec 64)} {tail : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64} (hfit : 8 * (pref.length + mid'.length) + tail.length ≤ 2 ^ 64)
    (hm : (bytes (base + BitVec.ofNat 64 (8 * pref.length)) (bytes64 mid') ⋆
      bytes base (bytes64 pref) ⋆
      bytes (base + BitVec.ofNat 64 (8 * (pref.length + mid'.length))) tail ⋆ F) m) :
    (bytes base (bytes64 (pref ++ mid') ++ tail) ⋆ F) m := by
  rw [lkU64SliceEq base pref mid' tail hfit]; fperm hm
theorem lkU64LoadAt {base idx : BitVec 64} {ws : List (BitVec 64)} {tail : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64} {P : BitVec 64 → Prop}
    (hk : idx.toNat < ws.length) (hfit : 8 * ws.length + tail.length < 2 ^ 64)
    (hm : (bytes base (bytes64 ws ++ tail) ⋆ F) m) (hP : P (ws[idx.toNat]'hk)) :
    ∃ v, loadVal m i64 (base + idx * 8#64) = some v ∧ P v := by
  have hsp := bytes64_split_word hk hfit hm
  have haddr : base + idx * 8#64 = base + BitVec.ofNat 64 (8 * idx.toNat) := by
    change base + idx * (8 : BitVec 64) = _; rw [bv64_mul8_eq idx (by omega)]
  have hsp' : (cell64 (base + BitVec.ofNat 64 (8 * idx.toNat)) (ws[idx.toNat]'hk) ⋆
      (bytes base (bytes64 (ws.take idx.toNat)) ⋆
        bytes (base + BitVec.ofNat 64 (8 * (idx.toNat + 1)))
          (bytes64 (ws.drop (idx.toNat + 1)) ++ tail) ⋆ F)) m := by fperm hsp
  exact load_cell64_step (base + BitVec.ofNat 64 (8 * idx.toNat)) hsp' haddr hP
theorem lkU64Push1 {stk top w : BitVec 64} {ws : List (BitVec 64)} {tail : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Mem 64 → Prop}
    (hlen : ws.length = top.toNat) (h8 : 8 ≤ tail.length)
    (hfit : 8 * ws.length + tail.length ≤ 2 ^ 64)
    (hm : (bytes stk (bytes64 ws ++ tail) ⋆ F) m)
    (hQ : ∀ m', (bytes stk (bytes64 (ws ++ [w]) ++ tail.drop 8) ⋆ F) m' → Q m') :
    storeOk m i64 (stk + top * 8#64) ∧ Q (storeMem m i64 (stk + top * 8#64) w) := by
  obtain ⟨_, hsp⟩ := bytes_u64_push_split (stk := stk) (xs := ws) (tail := tail) (F := F)
    h8 hfit hm
  have haddr : stk + top * 8#64 = stk + BitVec.ofNat 64 (8 * ws.length) := by
    change stk + top * (8 : BitVec 64) = _; rw [bv64_mul8_eq top (by omega), hlen]
  refine store_cell64_step _ w hsp haddr fun m' hm' => hQ m' ?_
  exact bytes_u64_push_merge (stk := stk) (x := w) (xs := ws) (tail' := tail.drop 8) (F := F)
    (by simp [List.length_drop]; omega) hm'
theorem lkU64PopLoad {stk top : BitVec 64} {ws : List (BitVec 64)} {w : BitVec 64}
    {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64} {P : BitVec 64 → Prop}
    (hlen : ws.length + 1 = top.toNat) (hfit : 8 * (ws.length + 1) + tail.length ≤ 2 ^ 64)
    (hm : (bytes stk (bytes64 (ws ++ [w]) ++ tail) ⋆ F) m)
    (hP : (bytes stk (bytes64 ws ++ (Int.toBytes 8 w.toInt ++ tail)) ⋆ F) m → P w) :
    ∃ v, loadVal m i64 (stk + (top - (1 : BitVec 64)) * (8 : BitVec 64)) = some v ∧ P v := by
  have hsub := bv64_sub1 (a := top) (by omega)
  have hsp := bytes_u64_pop_split (stk := stk) (x := w) (xs := ws) (tail := tail) (F := F) hfit hm
  have hmg := bytes_u64_pop_merge (stk := stk) (x := w) (xs := ws) (tail := tail) (F := F) hfit hsp
  have haddr : stk + (top - (1 : BitVec 64)) * (8 : BitVec 64) =
      stk + BitVec.ofNat 64 (8 * ws.length) := by
    rw [bv64_mul8_eq (top - (1 : BitVec 64)) (by omega), hsub]; congr 1; congr 1; omega
  exact load_cell64_step _ hsp haddr (hP hmg)
/-! ## 6. Main Loop State, CPS Shorthands, & Generic Buffer-Grow WP Lemmas -/
/-- Well-formedness of the logical `LkNormFrame` stack (bottom-to-top) and slice bases. -/
@[expose] def LkNormFramesWf {rt pool : BitVec 64} {σ : Type} (W : LkBaseWorld rt pool σ)
    (s : σ) (lu0 : LkLevel) : List LkNormFrame → Nat → Nat → Prop
  | [], _, _ => True
  | f :: rest, aOff, pOff =>
    (match f with
     | .maxFrame k ab pb orig args pend =>
       ab.toNat = aOff ∧ pb.toNat = pOff ∧
       k.toNat < lkLevelSize lu0 ∧ lkLevelSize orig ≤ lkLevelSize lu0 ∧
       (∀ e ∈ args, W.RealL s e.1 e.2 ∧ e.1.getOffset < lkLevelSize lu0) ∧
       (∀ e ∈ pend, W.RealL s e.1 e.2 ∧ lkLevelSize e.1 ≤ lkLevelSize orig)
     | .imaxLhs k orig rhs rp =>
       k.toNat < lkLevelSize lu0 ∧ lkLevelSize orig ≤ lkLevelSize lu0 ∧
       W.RealL s rhs rp ∧ lkLevelSize rhs ≤ lkLevelSize orig
     | .imaxRhs k orig lhsNorm lp _ =>
       k.toNat < lkLevelSize lu0 ∧ lkLevelSize orig ≤ lkLevelSize lu0 ∧
       W.RealL s lhsNorm lp
     | .addOff k orig =>
       k.toNat < lkLevelSize lu0 ∧ lkLevelSize orig ≤ lkLevelSize lu0) ∧
    LkNormFramesWf W s lu0 rest (aOff + f.argSlice.length) (pOff + f.pendSlice.length)
theorem LkNormFramesWf.mono {rt pool : BitVec 64} {σ : Type} {W : LkBaseWorld rt pool σ}
    {s1 s2 : σ} {lu0 : LkLevel} (hst : W.Step s1 s2) :
    ∀ {fs : List LkNormFrame} {aOff pOff : Nat},
      LkNormFramesWf W s1 lu0 fs aOff pOff → LkNormFramesWf W s2 lu0 fs aOff pOff
  | [], _, _, _ => trivial
  | f :: rest, aOff, pOff, ⟨hf, hrest⟩ => by
    refine ⟨?_, LkNormFramesWf.mono hst hrest⟩
    cases f with
    | maxFrame _ _ _ _ _ _ =>
      rcases hf with ⟨h1, h2, h3, h4, ha, hp⟩
      exact ⟨h1, h2, h3, h4,
        fun e he => ⟨W.realL_mono hst (ha e he).1, (ha e he).2⟩,
        fun e he => ⟨W.realL_mono hst (hp e he).1, (hp e he).2⟩⟩
    | imaxLhs _ _ _ _ =>
      rcases hf with ⟨h1, h2, hr, hs⟩; exact ⟨h1, h2, W.realL_mono hst hr, hs⟩
    | imaxRhs _ _ _ _ _ =>
      rcases hf with ⟨h1, h2, hl⟩; exact ⟨h1, h2, W.realL_mono hst hl⟩
    | addOff _ _ => exact hf
theorem lkNormFramesWf_append {rt pool : BitVec 64} {σ : Type} {W : LkBaseWorld rt pool σ}
    {s : σ} {lu0 : LkLevel} :
    ∀ {fs1 fs2 : List LkNormFrame} {aOff pOff : Nat},
      LkNormFramesWf W s lu0 (fs1 ++ fs2) aOff pOff ↔
        LkNormFramesWf W s lu0 fs1 aOff pOff ∧
        LkNormFramesWf W s lu0 fs2 (aOff + (lkNormAllArgs fs1).length)
          (pOff + (lkNormAllPend fs1).length)
  | [], fs2, aOff, pOff => by simp [LkNormFramesWf, lkNormAllArgs, lkNormAllPend]
  | f :: rest, fs2, aOff, pOff => by
    simp only [List.cons_append, LkNormFramesWf, lkNormAllArgs, lkNormAllPend, List.length_append,
      lkNormFramesWf_append, Nat.add_assoc, and_assoc]
structure LkNormSt (σ : Type) where
  (fcap fPtr ftop acap aPtr atop pcap pPtr ptop cur res : BitVec 64) (hasRes oom : BitVec 32)
  (fRawCap aRawCap pRawCap : Nat) (fWords aWords pWords : List (BitVec 64))
  (fTail aTail pTail : List UInt8) (s : σ) (curLvl resOrig : LkLevel) (frames : List LkNormFrame)
abbrev J13 := Cont [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i32, i64, i32]
section SepHelpers
variable {A B C D E : Mem 64 → Prop} {m : Mem 64}
theorem sep_h3 (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by fperm h
theorem sep_uh3 (h : (A ⋆ (B ⋆ C)) m) : (A ⋆ B ⋆ C) m := by fperm h
theorem sep_h4 (h : (A ⋆ B ⋆ C ⋆ D) m) : (A ⋆ (B ⋆ C ⋆ D)) m := by fperm h
theorem sep_uh4 (h : (A ⋆ (B ⋆ C ⋆ D)) m) : (A ⋆ B ⋆ C ⋆ D) m := by fperm h
theorem sep_h5 (h : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) : (A ⋆ (B ⋆ C ⋆ D ⋆ E)) m := by fperm h
theorem sep_uh5 (h : (A ⋆ (B ⋆ C ⋆ D ⋆ E)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E) m := by fperm h
theorem sep_2of3 (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m := by fperm h
theorem sep_2of4 (h : (A ⋆ B ⋆ C ⋆ D) m) : (B ⋆ (A ⋆ C ⋆ D)) m := by fperm h
theorem sep_3of4 (h : (A ⋆ B ⋆ C ⋆ D) m) : (C ⋆ (A ⋆ B ⋆ D)) m := by fperm h
theorem sep_2of5 (h : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) : (B ⋆ (A ⋆ C ⋆ D ⋆ E)) m := by fperm h
theorem sep_3of5 (h : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) : (C ⋆ (A ⋆ B ⋆ D ⋆ E)) m := by fperm h
theorem sep_4of5 (h : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) : (D ⋆ (A ⋆ B ⋆ C ⋆ E)) m := by fperm h
end SepHelpers
theorem jump_apply {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {J : Cont ts}
    {xs : Tup (Arg Val) ts} {m : Mem 64} (h : J (vals xs) m) : wp Γ Q X (.jump J xs) m := by
  rw [wp_jump]; exact h
theorem lkQuadPush4Step {stk k w0 w1 w2 w3 : BitVec 64} {ws : List (BitVec 64)}
    {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64} {Q : Mem 64 → Prop}
    (hlen : ws.length = 4 * k.toNat) (hk : k.toNat < 2 ^ 58) (h32 : 32 ≤ tail.length)
    (hfit : 8 * ws.length + tail.length ≤ 2 ^ 64)
    (hm : (bytes stk (bytes64 ws ++ tail) ⋆ F) m)
    (hQ : ∀ m', (bytes stk (bytes64 (ws ++ [w0, w1, w2, w3]) ++ tail.drop 32) ⋆ F) m' → Q m') :
    let fi := k <<< (2 : Nat); let a0 := stk + fi * (8 : BitVec 64)
    let a1 := stk + (fi + (1 : BitVec 64)) * (8 : BitVec 64)
    let a2 := stk + (fi + (2 : BitVec 64)) * (8 : BitVec 64)
    let a3 := stk + (fi + (3 : BitVec 64)) * (8 : BitVec 64)
    storeOk m i64 a0 ∧ let m1 := storeMem m i64 a0 w0
    storeOk m1 i64 a1 ∧ let m2 := storeMem m1 i64 a1 w1
    storeOk m2 i64 a2 ∧ let m3 := storeMem m2 i64 a2 w2
    storeOk m3 i64 a3 ∧ Q (storeMem m3 i64 a3 w3) := by
  obtain ⟨ha0, ha1, ha2, ha3⟩ := lkQuadAddr stk k hk
  obtain ⟨_, _, _, _, hsp⟩ := lkQuadPushPrep h32 hfit hm
  obtain ⟨h0, hm1⟩ := lkQuadStore0 (a := stk + (k <<< (2 : Nat)) * (8 : BitVec 64)) w0 hsp
    (by rw [ha0, hlen]; congr 1; congr 1; omega)
  obtain ⟨h1, hm2⟩ := lkQuadStore1
    (a := stk + ((k <<< (2 : Nat)) + (1 : BitVec 64)) * (8 : BitVec 64)) w1 hm1
    (by rw [ha1, hlen]; congr 1; congr 1; omega)
  obtain ⟨h2, hm3⟩ := lkQuadStore2
    (a := stk + ((k <<< (2 : Nat)) + (2 : BitVec 64)) * (8 : BitVec 64)) w2 hm2
    (by rw [ha2, hlen]; congr 1; congr 1; omega)
  obtain ⟨h3, hm4⟩ := lkQuadStore3
    (a := stk + ((k <<< (2 : Nat)) + (3 : BitVec 64)) * (8 : BitVec 64)) w3 hm3
    (by rw [ha3, hlen]; congr 1; congr 1; omega)
  exact ⟨h0, h1, h2, h3, hQ _ (lkQuadPushFinish (by omega)
    (by simp [List.length_drop]; omega) hm4)⟩
@[expose] def LkNormSt.args {σ : Type} (st : LkNormSt σ) :
    Tup Val [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i32, i64, i32] :=
  (st.fcap, st.fPtr, st.ftop, st.acap, st.aPtr, st.atop, st.pcap, st.pPtr, st.ptop,
    st.cur, st.hasRes, st.res, st.oom, ())
@[expose] def LkNormSt.work {σ : Type} (st : LkNormSt σ) : Nat :=
  lkNormStateWork st.oom st.hasRes st.curLvl st.frames
@[expose] def LkNormSt.Mem {rt pool : BitVec 64} {σ : Type} (W : LkBaseWorld rt pool σ)
    (ext : AllocMap) (F : Mem 64 → Prop) (st : LkNormSt σ) : Mem 64 → Prop :=
  W.Inv st.s (allocMap3 ext st.fPtr st.fRawCap st.aPtr st.aRawCap st.pPtr st.pRawCap) ⋆
    bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆
    bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆
    bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F
@[expose] def LkNormSt.RawInv {rt pool : BitVec 64} {σ : Type} (W : LkBaseWorld rt pool σ)
    (s0 : σ) (ext : AllocMap) (st : LkNormSt σ) : Prop :=
  W.Step s0 st.s ∧
  Alloc3Fresh ext st.fPtr st.aPtr st.pPtr ∧
  st.fWords.length = 4 * st.ftop.toNat ∧ st.ftop.toNat ≤ st.fcap.toNat ∧
  0 < st.fcap.toNat ∧ st.fcap.toNat ≤ 0x01000000 ∧
  32 * st.fcap.toNat ≤ st.fRawCap ∧ st.fRawCap < 2 ^ 64 ∧
  8 * st.fWords.length + st.fTail.length = st.fRawCap ∧
  st.aWords.length = st.atop.toNat ∧ st.atop.toNat ≤ st.acap.toNat ∧
  0 < st.acap.toNat ∧ st.acap.toNat ≤ 0x01000000 ∧
  8 * st.acap.toNat ≤ st.aRawCap ∧ st.aRawCap < 2 ^ 64 ∧
  8 * st.aWords.length + st.aTail.length = st.aRawCap ∧
  st.pWords.length = st.ptop.toNat ∧ st.ptop.toNat ≤ st.pcap.toNat ∧
  0 < st.pcap.toNat ∧ st.pcap.toNat ≤ 0x01000000 ∧
  8 * st.pcap.toNat ≤ st.pRawCap ∧ st.pRawCap < 2 ^ 64 ∧
  8 * st.pWords.length + st.pTail.length = st.pRawCap
@[expose] def LkNormSt.SemInv {rt pool : BitVec 64} {σ : Type} (W : LkBaseWorld rt pool σ)
    (lu0 : LkLevel) (st : LkNormSt σ) : Prop :=
  st.fWords = lkNormQuadWords st.frames ∧
  st.aWords = (lkNormAllArgs st.frames).map Prod.snd ∧
  st.pWords = (lkNormAllPend st.frames).map Prod.snd ∧
  LkNormFramesWf W st.s lu0 st.frames 0 0 ∧
  (st.hasRes = 0#32 ∨ st.hasRes = 1#32) ∧
  (st.hasRes = 0#32 → W.RealL st.s st.curLvl st.cur ∧
    LkNormChainRev lu0 st.frames.reverse st.curLvl) ∧
  (st.hasRes = 1#32 → W.RealL st.s (lkLevelNormalizeLex st.resOrig) st.res ∧
    LkNormChainRev lu0 st.frames.reverse st.resOrig)
section WordsValid
variable {rt pool : BitVec 64} {σ : Type}
@[expose] def LkNormWordsValid (W : LkBaseWorld rt pool σ) (s : σ)
    (aWords fWords : List (BitVec 64)) : Prop :=
  (∀ w ∈ aWords, W.ValidObj s w) ∧
  (∀ i (h : 4 * i + 3 < fWords.length),
    fWords[4 * i]'(by omega) = 2#64 → W.ValidObj s (fWords[4 * i + 3]'h))
theorem lkNormFramesWf_argsValid {W : LkBaseWorld rt pool σ} {s : σ} {lu0 : LkLevel} :
    ∀ {fs : List LkNormFrame} {aOff pOff : Nat}, LkNormFramesWf W s lu0 fs aOff pOff →
      ∀ w ∈ (lkNormAllArgs fs).map Prod.snd, W.ValidObj s w
  | [], _, _, _, _, hw => by simp [lkNormAllArgs] at hw
  | f :: rest, _, _, ⟨hf, hrest⟩, w, hw => by
    simp only [lkNormAllArgs, List.map_append, List.mem_append] at hw
    rcases hw with h1 | h2
    · cases f with
      | maxFrame _ _ _ _ _ _ =>
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1; exact W.valid_of_realL (hf.2.2.2.2.1 e he).1
      | _ => simp [LkNormFrame.argSlice] at h1
    · exact lkNormFramesWf_argsValid hrest w h2
theorem lkNormFramesWf_quadsValid {W : LkBaseWorld rt pool σ} {s : σ} {lu0 : LkLevel} :
    ∀ {fs : List LkNormFrame} {aOff pOff : Nat}, LkNormFramesWf W s lu0 fs aOff pOff →
      ∀ i (h : 4 * i + 3 < (lkNormQuadWords fs).length),
        (lkNormQuadWords fs)[4 * i]'(by omega) = 2#64 →
        W.ValidObj s ((lkNormQuadWords fs)[4 * i + 3]'h)
  | [], _, _, _, _, h, _ => by simp [lkNormQuadWords] at h
  | f :: rest, _, _, ⟨hf, hrest⟩, i, h, h2 => by
    cases i with
    | zero =>
      cases f with
      | imaxRhs _ _ _ _ _ => exact W.valid_of_realL hf.2.2
      | _ => simp [lkNormQuadWords, LkNormFrame.words] at h2
    | succ j =>
      simp only [lkNormQuadWords, show 4 * (j + 1) = 4 * j + 4 by omega,
        show 4 * j + 4 + 3 = (4 * j + 3) + 4 by omega, List.getElem_cons_succ] at h2 ⊢
      exact lkNormFramesWf_quadsValid hrest j (by simp [lkNormQuadWords] at h; omega) h2
theorem lkNormWordsValid_of_wf {W : LkBaseWorld rt pool σ} {s s' : σ} {lu0 : LkLevel}
    {fs : List LkNormFrame} (hst : W.Step s s') (hwf : LkNormFramesWf W s lu0 fs 0 0) :
    LkNormWordsValid W s' ((lkNormAllArgs fs).map Prod.snd) (lkNormQuadWords fs) :=
  ⟨fun w hw => W.valid_mono hst (lkNormFramesWf_argsValid hwf w hw),
   fun i h h2 => W.valid_mono hst (lkNormFramesWf_quadsValid hwf i h h2)⟩
theorem lkNormWordsValid_push0 {W : LkBaseWorld rt pool σ} {s : σ}
    {aW fW : List (BitVec 64)} {w1 w2 w3 : BitVec 64} {n : Nat} (hlen : fW.length = 4 * n)
    (hv : LkNormWordsValid W s aW fW) : LkNormWordsValid W s aW (fW ++ [0#64, w1, w2, w3]) := by
  refine ⟨hv.1, fun i h h2 => ?_⟩
  by_cases hi : i < n
  · rw [List.getElem_append_left (by omega)] at h2 ⊢; exact hv.2 i (by omega) h2
  · have hin : i = n := by simp [List.length_append] at h; omega
    subst hin; rw [List.getElem_append_right (by omega)] at h2; simp [hlen] at h2
end WordsValid
@[expose] def LkNormSt.Inv {rt pool : BitVec 64} {σ : Type} (W : LkBaseWorld rt pool σ)
    (s0 : σ) (ext : AllocMap) (lu0 : LkLevel) (st : LkNormSt σ) : Prop :=
  st.RawInv W s0 ext ∧ (st.oom = 0#32 → st.SemInv W lu0) ∧
  (st.oom ≠ 0#32 → LkNormWordsValid W st.s st.aWords st.fWords)
abbrev nBin64 (op : OpCode [i64, i64] [i64]) (a b : Arg Val i64)
    {rs : List Ty} (k : BitVec 64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i64, i64], code := op, args := (a, b, ()) } fun p => k p.1
abbrev nCmp64 (c : CmpOp) (a b : Arg Val i64)
    {rs : List Ty} (k : Val Ty.bool → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp c i64 Ty.bool (by decide), args := (a, b, ()) }
    fun p => k p.1
abbrev nCmp32 (c : CmpOp) (a b : Arg Val i32)
    {rs : List Ty} (k : Val Ty.bool → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp c i32 Ty.bool (by decide), args := (a, b, ()) }
    fun p => k p.1
abbrev nLdIdx8 (base idx : Arg Val i64) {rs : List Ty} (k : BitVec 64 → Expr Val Cont rs) :
    Expr Val Cont rs :=
  nBin64 (OpCode.mul i64) idx (Arg.imm 8) fun off =>
  nBin64 (OpCode.add i64) base (Arg.var off) fun ad => Expr.load i64 (Arg.var ad) k
abbrev nStIdx8 (base idx val : Arg Val i64) {rs : List Ty} (k : Expr Val Cont rs) :
    Expr Val Cont rs :=
  nBin64 (OpCode.mul i64) idx (Arg.imm 8) fun off =>
  nBin64 (OpCode.add i64) base (Arg.var off) fun ad => Expr.store val (Arg.var ad) k
/-- Shared realloc check-and-grow body for both 1-word (`shl 3`) and 4-word (`mul 32`) buffers. -/
abbrev eGrowBody (rt cap ptr nc : BitVec 64) (opSz : OpCode [i64, i64] [i64]) (szArg : BitVec 64)
    (onOomBound onOomNull : Expr Val Cont [i64])
    (onOk : BitVec 64 → BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  nCmp64 CmpOp.ule (Arg.var nc) (Arg.var cap) fun cov => Expr.jnz (Arg.var cov) onOomBound
    (nCmp64 CmpOp.ugt (Arg.var nc) (Arg.imm 16777216) fun cbg => Expr.jnz (Arg.var cbg) onOomBound
      (nBin64 opSz (Arg.var nc) (Arg.imm szArg) fun sz =>
        Expr.call (as := [i64, i64, i64]) (bs := [i64]) "c0_mheap_realloc"
          (Arg.var rt, Arg.var ptr, Arg.var sz, ()) fun np =>
        nCmp64 CmpOp.eq (Arg.var np.1) (Arg.imm 0) fun cz =>
        Expr.jnz (Arg.var cz) onOomNull (onOk nc np.1)))
abbrev eGrowU64Plus2 (rt cap ptr idx : BitVec 64) (onOomBound onOomNull : Expr Val Cont [i64])
    (onOk : BitVec 64 → BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  nBin64 (OpCode.add i64) (Arg.var idx) (Arg.imm 2) fun need =>
  nCmp64 CmpOp.ugt (Arg.var need) (Arg.var cap) fun cgt =>
  Expr.jnz (Arg.var cgt)
    (nBin64 (OpCode.shl i64) (Arg.var cap) (Arg.imm 1) fun sh =>
      nBin64 (OpCode.add i64) (Arg.var sh) (Arg.imm 2) fun nc =>
      eGrowBody rt cap ptr nc (OpCode.shl i64) 3 onOomBound onOomNull onOk) (onOk cap ptr)
abbrev eGrowFramesPlus2 (rt fcap fPtr ftop : BitVec 64) (onOom : Expr Val Cont [i64])
    (onOk : BitVec 64 → BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  nBin64 (OpCode.add i64) (Arg.var ftop) (Arg.imm 2) fun need =>
  nCmp64 CmpOp.ugt (Arg.var need) (Arg.var fcap) fun cgt =>
  Expr.jnz (Arg.var cgt)
    (nBin64 (OpCode.shl i64) (Arg.var fcap) (Arg.imm 1) fun sh =>
      nBin64 (OpCode.add i64) (Arg.var sh) (Arg.imm 2) fun nc =>
      eGrowBody rt fcap fPtr nc (OpCode.mul i64) 32 onOom onOom onOk) (onOk fcap fPtr)
abbrev eGrowFramesEq (rt fcap fPtr ftop : BitVec 64) (onOom : Expr Val Cont [i64])
    (onOk : BitVec 64 → BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  nCmp64 CmpOp.eq (Arg.var ftop) (Arg.var fcap) fun ceq =>
  Expr.jnz (Arg.var ceq)
    (nBin64 (OpCode.shl i64) (Arg.var fcap) (Arg.imm 1) fun nc =>
      eGrowBody rt fcap fPtr nc (OpCode.mul i64) 32 onOom onOom onOk) (onOk fcap fPtr)
section GrowHelpers
variable {Γ : Env} {rt pool : BitVec 64} {σ : Type} {W : LkBaseWorld rt pool σ} {s : σ}
  {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
  {onOk : BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
theorem lkGrowRealloc_wp {ptr nc sz : BitVec 64} {stride rawCap : Nat}
    {ws : List (BitVec 64)} {tail : List UInt8} {onOomNull : Expr Val Cont [i64]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hext : ext ptr = some rawCap) (husedLe : 8 * ws.length ≤ stride * nc.toNat)
    (htot : 8 * ws.length + tail.length = rawCap)
    (hszVal : sz.toNat = stride * nc.toNat) (hszPos : 0 < sz.toNat)
    (hm : (W.Inv s ext ⋆ bytes ptr (bytes64 ws ++ tail) ⋆ F) m)
    (hNull : ∀ m', (W.Inv s ext ⋆ bytes ptr (bytes64 ws ++ tail) ⋆ F) m' → wp Γ Q X onOomNull m')
    (hOk : ∀ np newCap tail' m', np ≠ 0#64 → AllocMap.erase ext ptr np = none →
      stride * nc.toNat ≤ newCap → newCap < 2 ^ 64 → 8 * ws.length + tail'.length = newCap →
      (W.Inv s (AllocMap.insert (AllocMap.erase ext ptr) np newCap) ⋆
        bytes np (bytes64 ws ++ tail') ⋆ F) m' → wp Γ Q X (onOk nc np) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "c0_mheap_realloc"
      (Arg.var rt, Arg.var ptr, Arg.var sz, ()) fun np =>
      nCmp64 CmpOp.eq (Arg.var np.1) (Arg.imm 0) fun cz =>
      Expr.jnz (Arg.var cz) onOomNull (onOk nc np.1)) m := by
  have hbsLen : (bytes64 ws ++ tail).length = rawCap := by
    rw [List.length_append, bytes64_length]; omega
  have hszNe : sz ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h; change sz.toNat = 0 at this; omega
  refine wpCall hRealloc <| W.realloc_ok hext hbsLen hszNe hm fun np m' hres => ?_
  rcases hres with ⟨rfl, hm'⟩ | ⟨newCap, bs', hnp0, hnewLe, hnewLt, _, hnone', hbsLen', hpre', hm'⟩
  · fsimp [wpU]; exact jnz_p rfl (hNull m' hm')
  · dsimp only [vals, Arg.val] at hnewLe hpre' hnone' hm'
    rw [bytes_u64_realloc_eq hpre' (by omega) (by omega)] at hm'
    fsimp [wpU]; refine jnz_np hnp0 (hOk np newCap (bs'.drop (8 * ws.length)) m' hnp0 hnone'
      (by omega) hnewLt (by simp [List.length_drop, hbsLen']; omega) hm')
theorem lkGrowU64Plus2_wp {fPtr aPtr pcap pPtr idx : BitVec 64} {fCap aCap pRawCap : Nat}
    {ws : List (BitVec 64)} {tail : List UInt8} {onOomBound onOomNull : Expr Val Cont [i64]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hfresh : Alloc3Fresh ext fPtr aPtr pPtr) (hlen : ws.length = idx.toNat)
    (hcapPos : 0 < pcap.toNat) (hcapLe : pcap.toNat ≤ 0x01000000) (hidxLe : idx.toNat ≤ pcap.toNat)
    (hrawGe : 8 * pcap.toNat ≤ pRawCap) (hrawLt : pRawCap < 2 ^ 64)
    (htot : 8 * ws.length + tail.length = pRawCap)
    (hm : (W.Inv s (allocMap3 ext fPtr fCap aPtr aCap pPtr pRawCap) ⋆
      bytes pPtr (bytes64 ws ++ tail) ⋆ F) m) (hBound : wp Γ Q X onOomBound m)
    (hNull : ∀ m', (W.Inv s (allocMap3 ext fPtr fCap aPtr aCap pPtr pRawCap) ⋆
      bytes pPtr (bytes64 ws ++ tail) ⋆ F) m' → wp Γ Q X onOomNull m')
    (hOk : ∀ pcap' pPtr' pRawCap' tail' m', Alloc3Fresh ext fPtr aPtr pPtr' →
      idx.toNat + 2 ≤ pcap'.toNat → 0 < pcap'.toNat → pcap'.toNat ≤ 0x01000000 →
      8 * pcap'.toNat ≤ pRawCap' → pRawCap' < 2 ^ 64 →
      8 * ws.length + tail'.length = pRawCap' → 16 ≤ tail'.length →
      (W.Inv s (allocMap3 ext fPtr fCap aPtr aCap pPtr' pRawCap') ⋆
        bytes pPtr' (bytes64 ws ++ tail') ⋆ F) m' → wp Γ Q X (onOk pcap' pPtr') m') :
    wp Γ Q X (eGrowU64Plus2 rt pcap pPtr idx onOomBound onOomNull onOk) m := by
  have hadd2 := bv64_add2 (a := idx) (by omega)
  by_cases hneed : pcap.toNat < idx.toNat + 2
  · have hnc := bv64_shl1_add2 hcapLe
    fsimp [wpU]; refine jnz_t (bv64_ult_t (by omega))
      (jnz_f (bv64_ule_f (a := (pcap <<< (1 : Nat)) + (2 : BitVec 64)) (b := pcap) (by omega)) ?_)
    by_cases hbig : 0x01000000 < 2 * pcap.toNat + 2
    · exact jnz_t (bv64_ult_t (by change 0x01000000 < _; omega)) hBound
    · refine jnz_f (bv64_ult_f (by change ¬ 0x01000000 < _; omega)) <|
        lkGrowRealloc_wp (stride := 8) hRealloc (allocMap3_lookup hfresh).2.2 (by omega) htot
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) hm hNull
          fun np newCap tail' m' hnp0 hnone' hle' hlt' htot' hm' => by
            obtain ⟨hf', heq'⟩ := allocMap3_realloc_p (newCap := newCap) hfresh hnp0 hnone'
            rw [heq'] at hm'
            exact hOk _ np newCap tail' m' hf' (by omega) (by omega) (by omega) hle' hlt' htot'
              (by omega) hm'
  · fsimp [wpU]; exact jnz_f (bv64_ult_f (by omega)) (hOk pcap pPtr pRawCap tail m hfresh
      (by omega) hcapPos hcapLe hrawGe hrawLt htot (by omega) hm)
theorem lkGrowFramesPlus2_wp {fcap fPtr ftop aPtr pPtr : BitVec 64} {fRawCap aCap pCap : Nat}
    {fWords : List (BitVec 64)} {fTail : List UInt8} {onOom : Expr Val Cont [i64]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hfresh : Alloc3Fresh ext fPtr aPtr pPtr) (hlen : fWords.length = 4 * ftop.toNat)
    (hcapPos : 0 < fcap.toNat) (hcapLe : fcap.toNat ≤ 0x01000000) (htopLe : ftop.toNat ≤ fcap.toNat)
    (hrawGe : 32 * fcap.toNat ≤ fRawCap) (hrawLt : fRawCap < 2 ^ 64)
    (htot : 8 * fWords.length + fTail.length = fRawCap)
    (hm : (W.Inv s (allocMap3 ext fPtr fRawCap aPtr aCap pPtr pCap) ⋆
      bytes fPtr (bytes64 fWords ++ fTail) ⋆ F) m)
    (hOom : ∀ m', (W.Inv s (allocMap3 ext fPtr fRawCap aPtr aCap pPtr pCap) ⋆
      bytes fPtr (bytes64 fWords ++ fTail) ⋆ F) m' → wp Γ Q X onOom m')
    (hOk : ∀ fcap' fPtr' fRawCap' fTail' m', Alloc3Fresh ext fPtr' aPtr pPtr →
      ftop.toNat + 2 ≤ fcap'.toNat → 0 < fcap'.toNat → fcap'.toNat ≤ 0x01000000 →
      32 * fcap'.toNat ≤ fRawCap' → fRawCap' < 2 ^ 64 →
      8 * fWords.length + fTail'.length = fRawCap' → 64 ≤ fTail'.length →
      (W.Inv s (allocMap3 ext fPtr' fRawCap' aPtr aCap pPtr pCap) ⋆
        bytes fPtr' (bytes64 fWords ++ fTail') ⋆ F) m' → wp Γ Q X (onOk fcap' fPtr') m') :
    wp Γ Q X (eGrowFramesPlus2 rt fcap fPtr ftop onOom onOk) m := by
  have hadd2 := bv64_add2 (a := ftop) (by omega)
  by_cases hneed : fcap.toNat < ftop.toNat + 2
  · have hnc := bv64_shl1_add2 hcapLe
    fsimp [wpU]; refine jnz_t (bv64_ult_t (by omega))
      (jnz_f (bv64_ule_f (a := (fcap <<< (1 : Nat)) + (2 : BitVec 64)) (b := fcap) (by omega)) ?_)
    by_cases hbig : 0x01000000 < 2 * fcap.toNat + 2
    · exact jnz_t (bv64_ult_t (by change 0x01000000 < _; omega)) (hOom m hm)
    · refine jnz_f (bv64_ult_f (by change ¬ 0x01000000 < _; omega)) ?_
      have hsz := bv64_mul32 (c := (fcap <<< (1 : Nat)) + (2 : BitVec 64)) (by omega)
      exact lkGrowRealloc_wp (stride := 32) hRealloc (allocMap3_lookup hfresh).1 (by omega) htot hsz
        (by omega) hm hOom fun np newCap tail' m' hnp0 hnone' hle' hlt' htot' hm' => by
          obtain ⟨hf', heq'⟩ := allocMap3_realloc_f (newCap := newCap) hfresh hnp0 hnone'
          rw [heq'] at hm'
          exact hOk _ np newCap tail' m' hf' (by omega) (by omega) (by omega) hle' hlt' htot'
            (by omega) hm'
  · fsimp [wpU]; exact jnz_f (bv64_ult_f (by omega)) (hOk fcap fPtr fRawCap fTail m hfresh
      (by omega) hcapPos hcapLe hrawGe hrawLt htot (by omega) hm)
theorem lkGrowFramesEq_wp {fcap fPtr ftop aPtr pPtr : BitVec 64} {fRawCap aCap pCap : Nat}
    {fWords : List (BitVec 64)} {fTail : List UInt8} {onOom : Expr Val Cont [i64]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hfresh : Alloc3Fresh ext fPtr aPtr pPtr) (hlen : fWords.length = 4 * ftop.toNat)
    (hcapPos : 0 < fcap.toNat) (hcapLe : fcap.toNat ≤ 0x01000000) (htopLe : ftop.toNat ≤ fcap.toNat)
    (hrawGe : 32 * fcap.toNat ≤ fRawCap) (hrawLt : fRawCap < 2 ^ 64)
    (htot : 8 * fWords.length + fTail.length = fRawCap)
    (hm : (W.Inv s (allocMap3 ext fPtr fRawCap aPtr aCap pPtr pCap) ⋆
      bytes fPtr (bytes64 fWords ++ fTail) ⋆ F) m)
    (hOom : ∀ m', (W.Inv s (allocMap3 ext fPtr fRawCap aPtr aCap pPtr pCap) ⋆
      bytes fPtr (bytes64 fWords ++ fTail) ⋆ F) m' → wp Γ Q X onOom m')
    (hOk : ∀ fcap' fPtr' fRawCap' fTail' m', Alloc3Fresh ext fPtr' aPtr pPtr →
      ftop.toNat + 1 ≤ fcap'.toNat → 0 < fcap'.toNat → fcap'.toNat ≤ 0x01000000 →
      32 * fcap'.toNat ≤ fRawCap' → fRawCap' < 2 ^ 64 →
      8 * fWords.length + fTail'.length = fRawCap' → 32 ≤ fTail'.length →
      (W.Inv s (allocMap3 ext fPtr' fRawCap' aPtr aCap pPtr pCap) ⋆
        bytes fPtr' (bytes64 fWords ++ fTail') ⋆ F) m' → wp Γ Q X (onOk fcap' fPtr') m') :
    wp Γ Q X (eGrowFramesEq rt fcap fPtr ftop onOom onOk) m := by
  by_cases heq : ftop = fcap
  · have hnc := bv64_shl1 hcapLe; fsimp [wpU]
    refine jnz_p heq (jnz_f (bv64_ule_f (a := fcap <<< (1 : Nat)) (b := fcap) (by omega)) ?_)
    by_cases hbig : 0x01000000 < 2 * fcap.toNat
    · exact jnz_t (bv64_ult_t (by change 0x01000000 < _; omega)) (hOom m hm)
    · refine jnz_f (bv64_ult_f (by change ¬ 0x01000000 < _; omega)) ?_
      have hsz := bv64_mul32 (c := fcap <<< (1 : Nat)) (by omega)
      exact lkGrowRealloc_wp (stride := 32) hRealloc (allocMap3_lookup hfresh).1 (by omega) htot hsz
        (by omega) hm hOom fun np newCap tail' m' hnp0 hnone' hle' hlt' htot' hm' => by
          obtain ⟨hf', heq'⟩ := allocMap3_realloc_f (newCap := newCap) hfresh hnp0 hnone'
          rw [heq'] at hm'
          exact hOk _ np newCap tail' m' hf' (by omega) (by omega) (by omega) hle' hlt' htot'
            (by omega) hm'
  · have hlt : ftop.toNat < fcap.toNat :=
      Nat.lt_of_le_of_ne htopLe (fun h => heq (BitVec.eq_of_toNat_eq h))
    fsimp [wpU]; exact jnz_np heq (hOk fcap fPtr fRawCap fTail m hfresh (by omega) hcapPos hcapLe
      hrawGe hrawLt htot (by omega) hm)
end GrowHelpers
/-! ## 7. Sub-Loop WP Lemmas: OOM Exit & `finish_max` + Dec -/
abbrev eNormExit (rt fPtr ftop aPtr atop pPtr res : BitVec 64) (oom : BitVec 32) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64, i64]]) (fun _ => Blocks.cons (fun p =>
    Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var pPtr, ()) fun _ =>
    Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var aPtr, ()) fun _ =>
    Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var fPtr, ()) fun _ =>
    Expr.ret (Arg.var p.2.2.1, ())) Blocks.nil) fun Jret =>
  nCmp32 CmpOp.ne (Arg.var oom) (Arg.imm 0) fun coom =>
  Expr.jnz (Arg.var coom)
    (Expr.group (sig := [[i64]]) (fun Ja => Blocks.cons (fun pa =>
      nCmp64 CmpOp.ugt (Arg.var pa.1) (Arg.imm 0) fun c1 =>
      Expr.jnz (Arg.var c1)
        (nBin64 (OpCode.sub i64) (Arg.var pa.1) (Arg.imm 1) fun am1 =>
          nLdIdx8 (Arg.var aPtr) (Arg.var am1) fun ld =>
          Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var ld, ()) fun _ =>
          Expr.jump Ja.1 (Arg.var am1, ()))
        (Expr.group (sig := [[i64]]) (fun Jf => Blocks.cons (fun pf =>
          nCmp64 CmpOp.ugt (Arg.var pf.1) (Arg.imm 0) fun c2 =>
          Expr.jnz (Arg.var c2)
            (nBin64 (OpCode.sub i64) (Arg.var pf.1) (Arg.imm 1) fun fm1 =>
              nBin64 (OpCode.shl i64) (Arg.var fm1) (Arg.imm 2) fun fi =>
              Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                Expr.jump Jf.1 (Arg.var fm1, ())) Blocks.nil) fun Jnext =>
              nLdIdx8 (Arg.var fPtr) (Arg.var fi) fun ld0 =>
              nCmp64 CmpOp.eq (Arg.var ld0) (Arg.imm 2) fun c2eq =>
              Expr.jnz (Arg.var c2eq)
                (nBin64 (OpCode.add i64) (Arg.var fi) (Arg.imm 3) fun fi3 =>
                  nLdIdx8 (Arg.var fPtr) (Arg.var fi3) fun ld3 =>
                  Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var ld3, ())
                    fun _ => Expr.jump Jnext.1 ())
                (Expr.jump Jnext.1 ()))
            (Expr.jump Jret.1 (Arg.var pf.1, Arg.var pa.1, Arg.imm 0, ()))) Blocks.nil)
          fun Jf => Expr.jump Jf.1 (Arg.var ftop, ()))) Blocks.nil)
      fun Ja => Expr.jump Ja.1 (Arg.var atop, ()))
    (Expr.jump Jret.1 (Arg.var ftop, Arg.var atop, Arg.var res, ()))
theorem lkNormExit_wp {Γ : Env} {rt pool : BitVec 64} {σ : Type}
    {W : LkBaseWorld rt pool σ} {s0 : σ} {ext : AllocMap} {lu0 : LkLevel}
    {st : LkNormSt σ} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hRaw : st.RawInv W s0 ext) (hm : st.Mem W ext F m)
    (hVal : st.oom ≠ 0#32 → LkNormWordsValid W st.s st.aWords st.fWords)
    (hDone : st.oom = 0#32 →
      st.res = 0#64 ∨ (st.res ≠ 0#64 ∧ W.RealL st.s (lkLevelNormalizeLex lu0) st.res))
    (hQ : ∀ r s' m', W.Step s0 s' → (W.Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealL s' (lkLevelNormalizeLex lu0) r)) → Q (r, ()) m') :
    wp Γ Q X (eNormExit rt st.fPtr st.ftop st.aPtr st.atop st.pPtr st.res st.oom) m := by
  rcases hRaw with ⟨hst0, hfresh, hflen, hftopLe, _, hfcapLe, hfRawGe, hfRawLt, hfTot,
    halen, hatopLe, _, hacapLe, haRawGe, haRawLt, haTot, hplen, hptopLe, _, hpcapLe, hpRawGe,
    hpRawLt, hpTot⟩
  rcases hfresh with ⟨hf0, ha0, hp0, hfN, haN, hpN, hfa, hfp, hap⟩
  have hfBsLen : (bytes64 st.fWords ++ st.fTail).length = st.fRawCap := by
    rw [List.length_append, bytes64_length]; omega
  have haBsLen : (bytes64 st.aWords ++ st.aTail).length = st.aRawCap := by
    rw [List.length_append, bytes64_length]; omega
  have hpBsLen : (bytes64 st.pWords ++ st.pTail).length = st.pRawCap := by
    rw [List.length_append, bytes64_length]; omega
  have hpNone : AllocMap.insert (AllocMap.insert ext st.fPtr st.fRawCap) st.aPtr st.aRawCap
      st.pPtr = none := by simp [AllocMap.insert, Ne.symm hfp, Ne.symm hap, hpN]
  have haNone : AllocMap.insert ext st.fPtr st.fRawCap st.aPtr = none := by
    simp [AllocMap.insert, Ne.symm hfa, haN]
  let M3 := fun (s' : σ) =>
    W.Inv s' (allocMap3 ext st.fPtr st.fRawCap st.aPtr st.aRawCap st.pPtr st.pRawCap) ⋆
      bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆
      bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆
      bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F
  refine wp_join_state (ts := [i64, i64, i64]) (α := BitVec 64 × BitVec 64 × BitVec 64 × σ)
    (fun x => (x.1, x.2.1, x.2.2.1, ()))
    (fun x m1 => W.Step s0 x.2.2.2 ∧
      (x.2.2.1 = 0#64 ∨ (x.2.2.1 ≠ 0#64 ∧ W.RealL x.2.2.2 (lkLevelNormalizeLex lu0) x.2.2.1)) ∧
      M3 x.2.2.2 m1) ?_ ?_
  · rintro _ ⟨_, _, rOut, sEnd⟩ m1 ⟨hstEnd, hrOut, hm1⟩; dsimp only [M3] at hstEnd hrOut hm1
    refine wpCall hFree <| lkBaseFreeBytes6 (W := W) (s := sEnd)
        (F := bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆
          bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆ F) hp0 hpNone hpBsLen
        (by unfold allocMap3 at hm1; dsimp only [vals, Arg.val]; fperm hm1) fun m2 hm2 =>
      wpCall hFree <| lkBaseFreeBytes6 (W := W) (s := sEnd)
        (F := bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆ F) ha0 haNone haBsLen
        (by dsimp only [vals, Arg.val] at hm2 ⊢; fperm hm2) fun m3 hm3 =>
      wpCall hFree <| lkBaseFreeBytes6 (W := W) (s := sEnd) (F := F) hf0 hfN hfBsLen
        (by dsimp only [vals, Arg.val] at hm3 ⊢; fperm hm3) fun m4 hm4 =>
      hQ rOut sEnd m4 hstEnd hm4 hrOut
  · intro Jret hJret
    by_cases hoom0 : st.oom = 0#32
    · fsimp [wpU]; exact jnz_ne_f hoom0 (hJret (st.ftop, st.atop, st.res, st.s) m
        ⟨hst0, hDone hoom0, hm⟩)
    · obtain ⟨haVal, hfVal⟩ := hVal hoom0
      fsimp [wpU]; refine jnz_ne_t hoom0 <| wp_while_record (ts := [i64]) (α := BitVec 64 × σ)
        (fun x => (x.1, ())) (fun x => x.1.toNat)
        (fun x => x.1.toNat ≤ st.atop.toNat ∧ W.Step st.s x.2) (fun x => M3 x.2) emp
        (fun _ hLa => hLa (st.atop, st.s) m ⟨Nat.le_refl _, W.step_refl _⟩
          (by rw [sep_emp]; exact hm))
        fun _ ⟨ai, sa⟩ m1 ⟨haiLe, hsta⟩ hm1 iha => ?_
      rw [sep_emp] at hm1; dsimp only [M3] at haiLe hsta hm1; dsimp only [Blocks.get] at ⊢
      by_cases haPos : 0 < ai.toNat
      · have ham1 := bv64_sub1 haPos
        fsimp [wpU]; exact jnz_t (bv64_ult_t (by change 0 < ai.toNat; exact haPos)) (lkU64LoadAt
          (idx := ai - (1 : BitVec 64)) (ws := st.aWords) (tail := st.aTail) (by omega) (by omega)
          (sep_3of5 hm1) <| wpCall hDec <| W.dec_ok
            (W.valid_mono hsta (haVal _ (List.getElem_mem _))) (sep_h5 hm1)
            fun _ sa' m2 hst' hm2 => iha (ai - (1 : BitVec 64), sa') m2 (by dsimp only; omega)
              ⟨by dsimp only; omega, W.step_trans hsta hst'⟩ (by rw [sep_emp]; exact sep_uh5 hm2))
      · clear iha; fsimp [wpU]
        refine jnz_f (bv64_ult_f (by change ¬ 0 < ai.toNat; exact haPos)) <|
          wp_while_record (ts := [i64]) (α := BitVec 64 × σ) (fun x => (x.1, ()))
          (fun x => x.1.toNat) (fun x => x.1.toNat ≤ st.ftop.toNat ∧ W.Step st.s x.2)
          (fun x => M3 x.2) emp
          (fun _ hLf => hLf (st.ftop, sa) m1 ⟨Nat.le_refl _, hsta⟩ (by rw [sep_emp]; exact hm1))
          fun _ ⟨fi, sf⟩ m2 ⟨hfiLe, hstf⟩ hm2 ihf => ?_
        rw [sep_emp] at hm2; dsimp only [M3] at hfiLe hstf hm2; dsimp only [Blocks.get] at ⊢
        by_cases hfPos : 0 < fi.toNat
        · have hfm1 := bv64_sub1 hfPos
          have hsh := bv64_shl2 (k := fi - (1 : BitVec 64)) (by omega)
          have hsh3 := bv64_add3 (a := (fi - (1 : BitVec 64)) <<< (2 : Nat)) (by omega)
          fsimp [wpU]; refine jnz_t (bv64_ult_t (by change 0 < fi.toNat; exact hfPos)) <|
            wp_join_state0 (α := σ) (fun sf' m3 => W.Step st.s sf' ∧ M3 sf' m3)
            (fun _ sf' m3 ⟨hst', hm3⟩ => ihf (fi - (1 : BitVec 64), sf') m3 (by dsimp only; omega)
              ⟨by dsimp only; omega, hst'⟩ (by rw [sep_emp]; exact hm3)) fun _ hJn => ?_
          fsimp [wpU]; refine lkU64LoadAt (idx := (fi - (1 : BitVec 64)) <<< (2 : Nat))
            (ws := st.fWords) (tail := st.fTail) (by omega) (by omega) (sep_2of5 hm2) ?_
          by_cases hk2 : st.fWords[((fi - (1 : BitVec 64)) <<< (2 : Nat)).toNat]'(by omega) = 2#64
          · have hv3 : W.ValidObj sf (st.fWords[(((fi - (1 : BitVec 64)) <<< (2 : Nat)) +
                (3 : BitVec 64)).toNat]'(by omega)) := by
              simp only [hsh3, hsh]
              exact W.valid_mono hstf (hfVal (fi - (1 : BitVec 64)).toNat (by omega)
                (by simp only [hsh] at hk2; exact hk2))
            exact jnz_p hk2 (lkU64LoadAt (idx := ((fi - (1 : BitVec 64)) <<< (2 : Nat)) +
                (3 : BitVec 64)) (ws := st.fWords) (tail := st.fTail) (by omega) (by omega)
                (sep_2of5 hm2) <| wpCall hDec <| W.dec_ok hv3 (sep_h5 hm2) fun _ sf' m3 hst' hm3 =>
              hJn sf' m3 ⟨W.step_trans hstf hst', sep_uh5 hm3⟩)
          · exact jnz_np hk2 (hJn sf m2 ⟨hstf, hm2⟩)
        · clear ihf; fsimp [wpU]; exact jnz_f (bv64_ult_f (by change ¬ 0 < fi.toNat; exact hfPos))
            (hJret (fi, ai, 0#64, sf) m2 ⟨W.step_trans hst0 hstf, Or.inl rfl, hm2⟩)
abbrev eNormFinishMaxDec (rt pool fcap fPtr ftop acap aPtr atop pcap pPtr ptop
    cur abase k : BitVec 64) (hasRes oom : BitVec 32)
    (Jloop : J13) (Jret : Cont [i64, i64, i64, i32]) : Expr Val Cont [i64] :=
  nBin64 (OpCode.sub i64) (Arg.var atop) (Arg.var abase) fun cnt =>
  nBin64 (OpCode.mul i64) (Arg.var abase) (Arg.imm 8) fun aoff =>
  nBin64 (OpCode.add i64) (Arg.var aPtr) (Arg.var aoff) fun astart =>
  Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "lk_level_finish_max"
    (Arg.var rt, Arg.var pool, Arg.var astart, Arg.var cnt, Arg.var k, ()) fun out =>
  Expr.group (sig := [[i64]]) (fun Jd => Blocks.cons (fun pd =>
    nCmp64 CmpOp.ult (Arg.var pd.1) (Arg.var atop) fun clt =>
    Expr.jnz (Arg.var clt)
      (nLdIdx8 (Arg.var aPtr) (Arg.var pd.1) fun ld =>
        Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var ld, ()) fun _ =>
        nBin64 (OpCode.add i64) (Arg.var pd.1) (Arg.imm 1) fun dp1 =>
        Expr.jump Jd.1 (Arg.var dp1, ()))
      (nBin64 (OpCode.sub i64) (Arg.var ftop) (Arg.imm 1) fun fm1 =>
        nCmp64 CmpOp.eq (Arg.var out.1) (Arg.imm 0) fun cz =>
        Expr.jnz (Arg.var cz)
          (Expr.jump Jloop (Arg.var fcap, Arg.var fPtr, Arg.var fm1, Arg.var acap, Arg.var aPtr,
            Arg.var abase, Arg.var pcap, Arg.var pPtr, Arg.var ptop, Arg.var cur, Arg.var hasRes,
            Arg.imm 0, Arg.imm 1, ()))
          (Expr.jump Jret (Arg.var fm1, Arg.var abase, Arg.var out.1, Arg.var oom, ()))))
    Blocks.nil) fun Jd => Expr.jump Jd.1 (Arg.var abase, ())
theorem lkNormFinishMaxDec_wp {Γ : Env} {rt pool fcap fPtr ftop acap aPtr atop pcap pPtr
    ptop cur abase k : BitVec 64} {hasRes : BitVec 32} {σ : Type}
    {W : LkBaseWorld rt pool σ} (ops : LkLevelWorldOps W) (hNlt : LkLevelNormLtOk W)
    {s0 s : σ} {ext : AllocMap} {lu0 : LkLevel}
    {fRawCap aRawCap pRawCap : Nat} {aBelow : List (BitVec 64)}
    {topArgs : List (LkLevel × BitVec 64)} {aTail : List UInt8}
    {F : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]} {X : XPost}
    {Jloop : J13} {Jret : Cont [i64, i64, i64, i32]}
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hFinish : Γ.Has "lk_level_finish_max" lkLevelFinishMaxSpec)
    (hst0 : W.Step s0 s) (hsize : lkLevelSize lu0 < 2 ^ 60)
    (habase : aBelow.length = abase.toNat) (hatop : aBelow.length + topArgs.length = atop.toNat)
    (haRawLt : aRawCap < 2 ^ 64)
    (haTot : 8 * (aBelow.length + topArgs.length) + aTail.length = aRawCap)
    (hkLt : k.toNat < lkLevelSize lu0)
    (hargsOk : ∀ e ∈ topArgs, W.RealL s e.1 e.2 ∧ e.1.getOffset < lkLevelSize lu0)
    (hm0 : (W.Inv s (allocMap3 ext fPtr fRawCap aPtr aRawCap pPtr pRawCap) ⋆
      bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆ F) m0)
    (hOom : ∀ s' aTail' m', W.Step s s' → W.Step s0 s' →
      8 * aBelow.length + aTail'.length = aRawCap →
      (W.Inv s' (allocMap3 ext fPtr fRawCap aPtr aRawCap pPtr pRawCap) ⋆
        bytes aPtr (bytes64 aBelow ++ aTail') ⋆ F) m' →
      Jloop (fcap, fPtr, ftop - (1 : BitVec 64), acap, aPtr, abase, pcap, pPtr, ptop, cur, hasRes,
        0#64, 1#32, ()) m')
    (hOk : ∀ out s' aTail' m', W.Step s s' → W.Step s0 s' → out ≠ 0#64 →
      W.RealL s' (lkFinishMaxLex (topArgs.map Prod.fst) k.toNat) out →
      8 * aBelow.length + aTail'.length = aRawCap →
      (W.Inv s' (allocMap3 ext fPtr fRawCap aPtr aRawCap pPtr pRawCap) ⋆
        bytes aPtr (bytes64 aBelow ++ aTail') ⋆ F) m' →
      Jret (ftop - (1 : BitVec 64), abase, out, 0#32, ()) m') :
    wp Γ Q X (eNormFinishMaxDec rt pool fcap fPtr ftop acap aPtr atop pcap pPtr ptop
      cur abase k hasRes 0#32 Jloop Jret) m0 := by
  have hcnt := bv64_sub_nat (a := atop) (b := abase) (by omega)
  have hfitA : 8 * (aBelow.length + (topArgs.map Prod.snd).length) + aTail.length ≤ 2 ^ 64 := by
    rw [List.length_map]; omega
  have hsp := lkU64SliceSplit (base := aPtr) (pref := aBelow) (mid := topArgs.map Prod.snd)
    (tail := aTail) (F := W.Inv s (allocMap3 ext fPtr fRawCap aPtr aRawCap pPtr pRawCap) ⋆ F)
    hfitA (by fperm hm0)
  have haddrA : aPtr + abase * (8 : BitVec 64) = aPtr + BitVec.ofNat 64 (8 * aBelow.length) := by
    rw [bv64_mul8_eq abase (by omega), habase]
  fsimp [wpU]
  refine wpCall hFinish ⟨σ, W, ops, hNlt, s, allocMap3 ext fPtr fRawCap aPtr aRawCap pPtr pRawCap,
    topArgs.map Prod.fst, topArgs.map Prod.snd,
    bytes aPtr (bytes64 aBelow) ⋆
      bytes (aPtr + BitVec.ofNat 64 (8 * (aBelow.length + (topArgs.map Prod.snd).length)))
        aTail ⋆ F,
    by dsimp only [vals, Arg.val]; rw [List.length_map, hcnt]; omega,
    by rw [List.length_map]; omega,
    fun u hu => by
      dsimp only [vals, Arg.val]; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
      have := (hargsOk e he).2; omega,
    LkLevelListReal.of_zip_all topArgs (fun e he => (hargsOk e he).1),
    by dsimp only [vals, Arg.val]; rw [haddrA]; fperm hsp,
    fun out s1 ptrs' m1 hst1 hplen' hperm _ hm1 hout => ?_⟩
  dsimp only [vals, Arg.val] at hm1; rw [haddrA] at hm1
  have hplen_eq : ptrs'.length = topArgs.length := by rw [List.length_map] at hplen'; exact hplen'
  have hmerge1 : (W.Inv s1 (allocMap3 ext fPtr fRawCap aPtr aRawCap pPtr pRawCap) ⋆
      bytes aPtr (bytes64 (aBelow ++ ptrs') ++ aTail) ⋆ F) m1 := by
    have h := lkU64SliceMerge (base := aPtr) (pref := aBelow) (mid' := ptrs') (tail := aTail)
      (F := W.Inv s1 (allocMap3 ext fPtr fRawCap aPtr aRawCap pPtr pRawCap) ⋆ F) (m := m1)
      (by omega) (by rw [hplen_eq]; rw [List.length_map] at hm1; fperm hm1)
    fperm h
  have htot' : 8 * (aBelow ++ ptrs').length + aTail.length = aRawCap := by
    simp [List.length_append, hplen_eq]; omega
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × σ)
    (fun x => (x.1, ())) (fun x => atop.toNat - x.1.toNat)
    (fun x => abase.toNat ≤ x.1.toNat ∧ x.1.toNat ≤ atop.toNat ∧ W.Step s1 x.2)
    (fun x => W.Inv x.2 (allocMap3 ext fPtr fRawCap aPtr aRawCap pPtr pRawCap) ⋆
      bytes aPtr (bytes64 (aBelow ++ ptrs') ++ aTail) ⋆ F) emp
    (fun _ hLd => hLd (abase, s1) m1 ⟨Nat.le_refl _, by dsimp only; omega, W.step_refl s1⟩
      (by rw [sep_emp]; exact hmerge1))
    fun _ ⟨di, sd⟩ m2 ⟨hdiGe, hdiLe, hstd⟩ hm2 ihd => ?_
  rw [sep_emp] at hm2; dsimp only at hdiGe hdiLe hstd hm2; dsimp only [Blocks.get] at ⊢
  by_cases hlt : di.toNat < atop.toNat
  · have hd1 := bv64_add1 (a := di) (by omega)
    have hdiVal : W.ValidObj sd
        ((aBelow ++ ptrs')[di.toNat]'(by simp [List.length_append, hplen_eq]; omega)) := by
      rw [List.getElem_append_right (by omega)]
      obtain ⟨e, he, hEq⟩ := List.mem_map.mp (hperm.subset (List.getElem_mem _))
      exact hEq ▸ W.valid_mono (W.step_trans hst1 hstd) (W.valid_of_realL (hargsOk e he).1)
    fsimp [wpU]; refine jnz_t (bv64_ult_t hlt) <|
      lkU64LoadAt (idx := di) (ws := aBelow ++ ptrs') (tail := aTail)
        (by simp [List.length_append, hplen_eq]; omega) (by omega) (sep_2of3 hm2) <|
      wpCall hDec <| W.dec_ok hdiVal (sep_h3 hm2) fun _ sd' m3 hst' hm3 =>
      ihd (di + (1 : BitVec 64), sd') m3 (by dsimp only; omega)
        ⟨by dsimp only; omega, by dsimp only; omega, W.step_trans hstd hst'⟩
        (by rw [sep_emp]; exact sep_uh3 hm3)
  · clear ihd; let aTail' := bytes64 ptrs' ++ aTail
    have haTail'Len : 8 * aBelow.length + aTail'.length = aRawCap := by
      simp [aTail', List.length_append, bytes64_length, hplen_eq]; omega
    have hm2' : (W.Inv sd (allocMap3 ext fPtr fRawCap aPtr aRawCap pPtr pRawCap) ⋆
        bytes aPtr (bytes64 aBelow ++ aTail') ⋆ F) m2 := by
      simpa only [aTail', bytes64_append, List.append_assoc] using hm2
    have hst_sd := W.step_trans hst1 hstd; have hst0_sd := W.step_trans hst0 hst_sd
    fsimp [wpU]; refine jnz_f (bv64_ult_f hlt) ?_
    rcases hout with rfl | ⟨hout0, houtReal⟩
    · exact jnz_p rfl (hOom sd aTail' m2 hst_sd hst0_sd haTail'Len hm2')
    · exact jnz_np hout0 (hOk out sd aTail' m2 hst_sd hst0_sd hout0
        (by dsimp only [vals, Arg.val] at houtReal; exact W.realL_mono hstd houtReal)
        haTail'Len hm2')
abbrev eNormPendPushMax (pPtr pm1 item : BitVec 64)
    (k : BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  nBin64 (OpCode.mul i64) (Arg.var pm1) (Arg.imm 8) fun o1 =>
  nBin64 (OpCode.add i64) (Arg.var pPtr) (Arg.var o1) fun a1 =>
  Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get" (Arg.var item, Arg.imm 1, ()) fun s1 =>
  Expr.store (Arg.var s1.1) (Arg.var a1)
    (nBin64 (OpCode.add i64) (Arg.var pm1) (Arg.imm 1) fun pt1 =>
      nBin64 (OpCode.mul i64) (Arg.var pt1) (Arg.imm 8) fun o2 =>
      nBin64 (OpCode.add i64) (Arg.var pPtr) (Arg.var o2) fun a2 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
        (Arg.var item, Arg.imm 0, ()) fun s0 =>
      Expr.store (Arg.var s0.1) (Arg.var a2)
        (nBin64 (OpCode.add i64) (Arg.var pt1) (Arg.imm 1) fun pt2 => k pt2))
theorem lkNormPendPushMax_wp {Γ : Env} {rt pool fPtr aPtr pPtr' pm1 item : BitVec 64}
    {σ : Type} {W : LkBaseWorld rt pool σ} (ops : LkLevelWorldOps W) {s : σ}
    {ext : AllocMap} {fCap aCap pRawCap' : Nat} {l1 l2 orig : LkLevel}
    {pBelow : List (BitVec 64)} {pInit pend0 : List (LkLevel × BitVec 64)} {pTail' : List UInt8}
    {F : Mem 64 → Prop} {m2 : Mem 64} {Q : Post [i64]} {X : XPost}
    {k : BitVec 64 → Expr Val Cont [i64]} (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hitem : W.RealL s (.max l1 l2) item ∧ lkLevelSize (.max l1 l2) ≤ lkLevelSize orig)
    (hpm1Len : (pBelow ++ pInit.map Prod.snd).length = pm1.toNat) (hpm1Cap : pm1.toNat + 2 < 2 ^ 64)
    (h16 : 16 ≤ pTail'.length) (hrawLt' : pRawCap' < 2 ^ 64)
    (htot' : 8 * (pBelow ++ pInit.map Prod.snd).length + pTail'.length = pRawCap')
    (hreal : ∀ e ∈ pInit ++ [(.max l1 l2, item)],
      W.RealL s e.1 e.2 ∧ lkLevelSize e.1 ≤ lkLevelSize orig)
    (hred : lkReduceMax (lkNormPendFlat (pInit ++ [(.max l1 l2, item)])) =
      lkReduceMax (lkNormPendFlat pend0))
    (hm2 : (W.Inv s (allocMap3 ext fPtr fCap aPtr aCap pPtr' pRawCap') ⋆
      bytes pPtr' (bytes64 (pBelow ++ pInit.map Prod.snd) ++ pTail') ⋆ F) m2)
    (hK : ∀ s1 s0 m4, ((pm1 + (1 : BitVec 64)) + (1 : BitVec 64)).toNat = pm1.toNat + 2 →
      8 * (pBelow.length + (pInit ++ [(l2, s1), (l1, s0)]).length) + (pTail'.drop 16).length =
        pRawCap' →
      (∀ e ∈ pInit ++ [(l2, s1), (l1, s0)],
        W.RealL s e.1 e.2 ∧ lkLevelSize e.1 ≤ lkLevelSize orig) →
      lkReduceMax (lkNormPendFlat (pInit ++ [(l2, s1), (l1, s0)])) =
        lkReduceMax (lkNormPendFlat pend0) →
      lkNormPendWork (pInit ++ [(l2, s1), (l1, s0)]) <
        lkNormPendWork (pInit ++ [(.max l1 l2, item)]) →
      (W.Inv s (allocMap3 ext fPtr fCap aPtr aCap pPtr' pRawCap') ⋆
        bytes pPtr' (bytes64 (pBelow ++ (pInit ++ [(l2, s1), (l1, s0)]).map Prod.snd) ++
          pTail'.drop 16) ⋆ F) m4 →
      wp Γ Q X (k ((pm1 + (1 : BitVec 64)) + (1 : BitVec 64))) m4) :
    wp Γ Q X (eNormPendPushMax pPtr' pm1 item k) m2 := by
  fsimp [wpU]
  refine wpCall hGet <| ops.level_max_rhs_ok hitem.1 (sep_h3 hm2) fun s1 hs1 =>
    lkU64Push1 (ws := pBelow ++ pInit.map Prod.snd) (top := pm1) (w := s1) hpm1Len (by omega)
      (by omega) (sep_2of3 hm2) fun m3 hm3 => ?_
  have hpt1 := bv64_add1 (a := pm1) (by omega)
  have hpt2 := bv64_add1 (a := pm1 + (1 : BitVec 64)) (by omega)
  fsimp [wpU]
  refine wpCall hGet <| ops.level_max_lhs_ok hitem.1
    (by fperm hm3 : (W.Inv s (allocMap3 ext fPtr fCap aPtr aCap pPtr' pRawCap') ⋆
      (bytes pPtr' (bytes64 ((pBelow ++ pInit.map Prod.snd) ++ [s1]) ++ pTail'.drop 8) ⋆ F)) m3)
    fun s0 hs0 => lkU64Push1 (ws := (pBelow ++ pInit.map Prod.snd) ++ [s1])
      (top := pm1 + (1 : BitVec 64)) (w := s0)
      (by rw [List.length_append, List.length_singleton, hpm1Len, hpt1])
      (by simp [List.length_drop]; omega)
      (by rw [List.length_append, List.length_singleton, List.length_drop]; omega) hm3
      fun m4 hm4 => ?_
  have hm4' : (W.Inv s (allocMap3 ext fPtr fCap aPtr aCap pPtr' pRawCap') ⋆
      bytes pPtr' (bytes64 (pBelow ++ (pInit ++ [(l2, s1), (l1, s0)]).map Prod.snd) ++
        pTail'.drop 16) ⋆ F) m4 := by
    rw [List.drop_drop] at hm4; simp only [List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append] at hm4 ⊢; fperm hm4
  have hszOrig : lkLevelSize (.max l1 l2) ≤ lkLevelSize orig := hitem.2
  simp only [lkLevelSize] at hszOrig
  refine hK s1 s0 m4 (by omega) (by simp [List.length_drop] at htot' ⊢; omega) (fun e he => by
      rcases List.mem_append.mp he with h1 | h2
      · exact hreal e (List.mem_append_left _ h1)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl
        · exact ⟨hs1, by dsimp; omega⟩
        · exact ⟨hs0, by dsimp; omega⟩)
    (by rw [← hred, show pInit ++ [(l2, s1), (l1, s0)] = (pInit ++ [(l2, s1)]) ++ [(l1, s0)]
          by simp, lkNormPendFlat_snoc, lkNormPendFlat_snoc, lkNormPendFlat_snoc,
          ← List.append_assoc]
        exact lkReduceMax_append_congr (lkReduceMax_flatten_norm_max l1 l2).symm rfl)
    (by simp only [lkNormPendWork_append, lkNormPendWork, lkNormWork]; omega) hm4'
@[expose] def lkFstkSizeSum : List (LkLevel × BitVec 64) → Nat
  | [] => 0 | (u, _) :: rest => lkLevelSize u + lkFstkSizeSum rest
theorem lkFstkSizeSum_append (a b : List (LkLevel × BitVec 64)) :
    lkFstkSizeSum (a ++ b) = lkFstkSizeSum a + lkFstkSizeSum b := by
  induction a with
  | nil => simp [lkFstkSizeSum]
  | cons x _ ih => rcases x with ⟨_, _⟩; simp only [List.cons_append, lkFstkSizeSum, ih]; omega
@[expose] def lkFstkFlat (xs : List (LkLevel × BitVec 64)) : List LkLevel :=
  xs.reverse.flatMap (fun e => lkFlattenMax e.1)
theorem lkFstkFlat_snoc (xs : List (LkLevel × BitVec 64)) (u : LkLevel) (p : BitVec 64) :
    lkFstkFlat (xs ++ [(u, p)]) = lkFlattenMax u ++ lkFstkFlat xs := by
  simp [lkFstkFlat, List.reverse_append]
end
end LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6Base
