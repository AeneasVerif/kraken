/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.CaField
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Soundness Proofs for Calcium `CaField` (`Flint/Proofs/CaFieldCore.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `Flint/Src/CaField.lean` (`flintCaField_fns`):
* Bump allocator & struct lifecycle (`ca_field_arena_alloc`, `ca_init`, `ca_copy_struct`,
  `ca_structural_equal`, `ca_ctx_init`, `ca_ctx_set_option`, `ca_ext_copy_qqbar`)
* Deduplicated extension & field registry (`ca_ctx_ext_find_or_add_{const,qqbar,unary}`,
  `ca_ctx_field_qq`, `ca_ctx_field_nf_from_ext`, `ca_field_var_pos`).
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
open LeanQbe.T.Examples.Flint.Src.CaField
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

/-! ## Private Helpers -/

private theorem bigRat_atRat_zero {st : PoolState} {p : BitVec 64} {m : Mem 64}
    (hm : (cell64 p 1#64 ⋆ cell64 (p + 8#64) 3#64) m) : BigRat.AtRat st p 0 m :=
  ⟨1#64, 3#64, hm, BigInt.Denotes.zero st, BigInt.Denotes.one st⟩

private theorem caFieldInit_qq {p : BitVec 64} {m : Mem 64}
    (hm : (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
      cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) 3#64 ⋆ cell64 (p + 40#64) 0#64 ⋆
      cell64 (p + 48#64) 0#64 ⋆ cell64 (p + 56#64) 0#64 ⋆ cell64 (p + 64#64) 0#64 ⋆
      cell64 (p + 72#64) 0#64 ⋆ cell64 (p + 80#64) 0#64 ⋆ cell64 (p + 88#64) 3#64) m) :
    ∀ st : PoolState, CaFieldFullAt st p .qq m := by
  intro st; dsimp only [CaFieldFullAt]
  have hnf : (FmpqPolyEmptySlot (p + 24#64) ⋆
      (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
       cell64 (p + 56#64) 0#64 ⋆ cell64 (p + 64#64) 0#64 ⋆ cell64 (p + 72#64) 0#64 ⋆
       cell64 (p + 80#64) 0#64 ⋆ cell64 (p + 88#64) 3#64)) m := by
    obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp
      (by framecalc using hm :
        ((cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) 3#64 ⋆
          cell64 (p + 40#64) 0#64 ⋆ cell64 (p + 48#64) 0#64) ⋆
         (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
          cell64 (p + 56#64) 0#64 ⋆ cell64 (p + 64#64) 0#64 ⋆ cell64 (p + 72#64) 0#64 ⋆
          cell64 (p + 80#64) 0#64 ⋆ cell64 (p + 88#64) 3#64)) m)
    have hnf1 : FmpqPolyEmptySlot (p + 24#64) m1 :=
      ⟨0#64, 3#64, by
        rw [show p + 24#64 + 8#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl,
            show p + 24#64 + 16#64 = p + 40#64 by rw [BitVec.add_assoc]; rfl,
            show p + 24#64 + 24#64 = p + 48#64 by rw [BitVec.add_assoc]; rfl]
        framecalc using h1⟩
    exact sep_iff.mpr ⟨m1, m2, rfl, hd, hnf1, h2⟩
  framecalc using hnf

private theorem caCtxState_init_wf {L : CaCtxLayout} (hL : L.Wf) : CaCtxState.init.Wf L := by
  refine ⟨hL, by simp [CaCtxState.init], by simp [CaCtxState.init]; exact hL.2.2.2.2.2.1,
    by simp [CaCtxState.init], rfl, ?_, ?_, ?_, ?_⟩
  · intro i hi; simp [CaCtxState.init] at hi
  · intro f hf
    simp only [CaCtxState.init, List.mem_singleton] at hf; subst hf
    dsimp only [CaFieldEntry.Wf, CaFieldEntry.toRef, CaFieldRef.Valid]
    exact ⟨⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩, trivial⟩
  · intro a ha; simp [CaCtxState.init] at ha
  · intro i hi; cases i with
    | zero => rfl
    | succ k => simp [CaCtxState.init] at hi

private theorem fmpzPolyReads_mono_mem {st : PoolState} {m1 m2 : Mem 64} {p : BitVec 64}
    {P : FmpzPoly} (hsub : memSub m1 m2) (h : FmpzPolyReads st m1 p P) :
    FmpzPolyReads st m2 p P := by
  obtain ⟨cPtr, hs, alloc, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨cPtr, hs, alloc, h1, h2, h3, h4, h5,
    loadVal_of_memSub hsub h6, loadVal_of_memSub hsub h7, loadVal_of_memSub hsub h8,
    fun i hi => loadVal_of_memSub hsub (h9 i hi)⟩

private theorem acbSlot_ne_acbReads {st : PoolState} {p q : BitVec 64} {v : AcbVal}
    {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (AcbSlot p ⋆ (fun mR => AcbReads st mR q v ∧ P mR)) m) : p ≠ q := by
  intro heq; subst heq
  obtain ⟨mA, mB, _, hd, hA, ⟨mSub, hsub, hAcbS⟩, _⟩ := sep_iff.mp hm
  obtain ⟨mArb, mB1, hSubEq, _, ⟨mv, rv, _, hAM⟩, _⟩ := sep_iff.mp hAcbS
  obtain ⟨mArf, mB2, hArbEq, _, ⟨mant, _, _, _, hC⟩, _⟩ := sep_iff.mp hAM
  obtain ⟨mCell, mB3, hArfEq, _, hCell, _⟩ := sep_iff.mp
    (by framecalc using hC : (cell64 p mant ⋆ _) mArf)
  obtain ⟨mAS1, mA2, hAEq, _, hAS1, _⟩ := sep_iff.mp hA
  obtain ⟨mASf, mA3, hAS1Eq, _, ⟨w, _, _, hSC⟩, _⟩ := sep_iff.mp hAS1
  obtain ⟨mSCell, mA4, hASfEq, _, hSCell, _⟩ := sep_iff.mp
    (by framecalc using hSC : (cell64 p w ⋆ _) mASf)
  have hp1 : p ∈ mSCell := by
    rw [← hSCell, mem_At_iff]; exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  have hp2 : p ∈ mCell := by
    rw [← hCell, mem_At_iff]; exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  have hmemA : p ∈ mA := by
    rw [← hAEq, ← hAS1Eq, ← hASfEq]; simp only [union_eq, mem_union_iff]
    exact Or.inl (Or.inl (Or.inl hp1))
  have hmemSub : p ∈ mSub := by
    rw [← hSubEq, ← hArbEq, ← hArfEq]; simp only [union_eq, mem_union_iff]
    exact Or.inl (Or.inl (Or.inl hp2))
  have hmemB : p ∈ mB := by
    obtain ⟨b, hb⟩ :=
      Option.isSome_iff_exists.mp (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hmemSub)
    exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hsub _ b hb]; rfl)
  exact (eq_empty_iff_forall_not_mem.mp hd p)
    (by rw [inter_eq, mem_inter_iff]; exact ⟨hmemA, hmemB⟩)

private theorem ca_init_cells_to_at (st : PoolState) {x : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (cell64 x 0#64 ⋆ cell64 (x + 8#64) 0#64 ⋆ cell64 (x + 16#64) 1#64 ⋆
      cell64 (x + 24#64) 3#64 ⋆ cell64 (x + 32#64) 0#64 ⋆ cell64 (x + 40#64) 3#64 ⋆
      cell64 (x + 48#64) 0#64 ⋆ cell64 (x + 56#64) 0#64 ⋆ cell64 (x + 64#64) 0#64 ⋆
      cell64 (x + 72#64) 0#64 ⋆ cell64 (x + 80#64) 0#64 ⋆ cell64 (x + 88#64) 0#64 ⋆
      cell64 (x + 96#64) 0#64 ⋆ cell64 (x + 104#64) 0#64 ⋆ cell64 (x + 112#64) 0#64 ⋆
      cell64 (x + 120#64) 0#64 ⋆ cell64 (x + 128#64) 0#64 ⋆ cell64 (x + 136#64) 0#64 ⋆ R) m) :
    (CaInitAt st x ⋆ R) m := by
  unfold CaInitAt
  have hbr : (BigRat.AtRat st (x + 16#64) 0 ⋆
      (cell64 x 0#64 ⋆ cell64 (x + 8#64) 0#64 ⋆
       cell64 (x + 32#64) 0#64 ⋆ cell64 (x + 40#64) 3#64 ⋆ cell64 (x + 48#64) 0#64 ⋆
       cell64 (x + 56#64) 0#64 ⋆ cell64 (x + 64#64) 0#64 ⋆ cell64 (x + 72#64) 0#64 ⋆
       cell64 (x + 80#64) 0#64 ⋆ cell64 (x + 88#64) 0#64 ⋆ cell64 (x + 96#64) 0#64 ⋆
       cell64 (x + 104#64) 0#64 ⋆ cell64 (x + 112#64) 0#64 ⋆ cell64 (x + 120#64) 0#64 ⋆
       cell64 (x + 128#64) 0#64 ⋆ cell64 (x + 136#64) 0#64 ⋆ R)) m := by
    have h0 : ((cell64 (x + 16#64) 1#64 ⋆ cell64 (x + 16#64 + 8#64) 3#64) ⋆
        (cell64 x 0#64 ⋆ cell64 (x + 8#64) 0#64 ⋆
         cell64 (x + 32#64) 0#64 ⋆ cell64 (x + 40#64) 3#64 ⋆ cell64 (x + 48#64) 0#64 ⋆
         cell64 (x + 56#64) 0#64 ⋆ cell64 (x + 64#64) 0#64 ⋆ cell64 (x + 72#64) 0#64 ⋆
         cell64 (x + 80#64) 0#64 ⋆ cell64 (x + 88#64) 0#64 ⋆ cell64 (x + 96#64) 0#64 ⋆
         cell64 (x + 104#64) 0#64 ⋆ cell64 (x + 112#64) 0#64 ⋆ cell64 (x + 120#64) 0#64 ⋆
         cell64 (x + 128#64) 0#64 ⋆ cell64 (x + 136#64) 0#64 ⋆ R)) m := by framecalc using hm
    exact sep_mono (P' := BigRat.AtRat st (x + 16#64) 0) (fun _ h => bigRat_atRat_zero h) h0
  have hnf : (FmpqPolyEmptySlot (x + 32#64) ⋆
      (cell64 x 0#64 ⋆ cell64 (x + 8#64) 0#64 ⋆ BigRat.AtRat st (x + 16#64) 0 ⋆
       cell64 (x + 64#64) 0#64 ⋆ cell64 (x + 72#64) 0#64 ⋆ cell64 (x + 80#64) 0#64 ⋆
       cell64 (x + 88#64) 0#64 ⋆ cell64 (x + 96#64) 0#64 ⋆ cell64 (x + 104#64) 0#64 ⋆
       cell64 (x + 112#64) 0#64 ⋆ cell64 (x + 120#64) 0#64 ⋆ cell64 (x + 128#64) 0#64 ⋆
       cell64 (x + 136#64) 0#64 ⋆ R)) m := by
    have h0 : ((cell64 (x + 32#64) 0#64 ⋆ cell64 (x + 32#64 + 8#64) 3#64 ⋆
        cell64 (x + 32#64 + 16#64) 0#64 ⋆ cell64 (x + 32#64 + 24#64) 0#64) ⋆
        (cell64 x 0#64 ⋆ cell64 (x + 8#64) 0#64 ⋆ BigRat.AtRat st (x + 16#64) 0 ⋆
         cell64 (x + 64#64) 0#64 ⋆ cell64 (x + 72#64) 0#64 ⋆ cell64 (x + 80#64) 0#64 ⋆
         cell64 (x + 88#64) 0#64 ⋆ cell64 (x + 96#64) 0#64 ⋆ cell64 (x + 104#64) 0#64 ⋆
         cell64 (x + 112#64) 0#64 ⋆ cell64 (x + 120#64) 0#64 ⋆ cell64 (x + 128#64) 0#64 ⋆
         cell64 (x + 136#64) 0#64 ⋆ R)) m := by framecalc using hbr
    exact sep_mono (P' := FmpqPolyEmptySlot (x + 32#64)) (fun _ h => ⟨0#64, 3#64, h⟩) h0
  framecalc using hnf

private theorem caCtxInit_pack_cells {L : CaCtxLayout} {ctx bufs : BitVec 64}
    {st : PoolState} {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hL : L.Wf)
    (hm : (cell64 ctx L.polyPtr ⋆ cell64 (ctx + 8#64) L.arbPtr ⋆ cell64 (ctx + 16#64) L.qctxPtr ⋆
      cell64 (ctx + 24#64) L.extsPtr ⋆ cell64 (ctx + 32#64) 0#64 ⋆
      cell64 (ctx + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
      cell64 (ctx + 48#64) L.fieldsPtr ⋆ cell64 (ctx + 56#64) 1#64 ⋆
      cell64 (ctx + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
      cell64 (ctx + 72#64) L.argsPtr ⋆ cell64 (ctx + 80#64) 0#64 ⋆
      cell64 (ctx + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
      cell64 (ctx + 96#64) 4096#64 ⋆ cell64 (ctx + 104#64) 8#64 ⋆ cell64 (ctx + 112#64) 0#64 ⋆
      cell64 L.fieldsPtr 0#64 ⋆ cell64 (L.fieldsPtr + 8#64) 0#64 ⋆
      cell64 (L.fieldsPtr + 16#64) 0#64 ⋆ cell64 (L.fieldsPtr + 24#64) 0#64 ⋆
      cell64 (L.fieldsPtr + 32#64) 3#64 ⋆ cell64 (L.fieldsPtr + 40#64) 0#64 ⋆
      cell64 (L.fieldsPtr + 48#64) 0#64 ⋆ cell64 (L.fieldsPtr + 56#64) 0#64 ⋆
      cell64 (L.fieldsPtr + 64#64) 0#64 ⋆ cell64 (L.fieldsPtr + 72#64) 0#64 ⋆
      cell64 (L.fieldsPtr + 80#64) 0#64 ⋆ cell64 (L.fieldsPtr + 88#64) 3#64 ⋆
      region (L.fieldsPtr + 96#64) (96 * (L.fieldCap - 1)) ⋆
      cell64 bufs L.extsPtr ⋆ cell64 (bufs + 8#64) (BitVec.ofNat 64 L.extCap) ⋆
      cell64 (bufs + 16#64) L.fieldsPtr ⋆ cell64 (bufs + 24#64) (BitVec.ofNat 64 L.fieldCap) ⋆
      cell64 (bufs + 32#64) L.argsPtr ⋆ cell64 (bufs + 40#64) (BitVec.ofNat 64 L.argCap) ⋆
      CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
      region L.extsPtr (224 * L.extCap) ⋆ region L.argsPtr (144 * L.argCap) ⋆ R) m) :
    (CaCtxFullAt L ctx st ar CaCtxState.init ⋆ CaCtxBufsAt bufs L ⋆ R) m := by
  have hf0 : (CaFieldFullAt st L.fieldsPtr .qq ⋆
      (cell64 ctx L.polyPtr ⋆ cell64 (ctx + 8#64) L.arbPtr ⋆ cell64 (ctx + 16#64) L.qctxPtr ⋆
       cell64 (ctx + 24#64) L.extsPtr ⋆ cell64 (ctx + 32#64) 0#64 ⋆
       cell64 (ctx + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
       cell64 (ctx + 48#64) L.fieldsPtr ⋆ cell64 (ctx + 56#64) 1#64 ⋆
       cell64 (ctx + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
       cell64 (ctx + 72#64) L.argsPtr ⋆ cell64 (ctx + 80#64) 0#64 ⋆
       cell64 (ctx + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
       cell64 (ctx + 96#64) 4096#64 ⋆ cell64 (ctx + 104#64) 8#64 ⋆ cell64 (ctx + 112#64) 0#64 ⋆
       region (L.fieldsPtr + 96#64) (96 * (L.fieldCap - 1)) ⋆
       CaCtxBufsAt bufs L ⋆
       CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
       region L.extsPtr (224 * L.extCap) ⋆ region L.argsPtr (144 * L.argCap) ⋆ R)) m := by
    have h0 : ((cell64 L.fieldsPtr 0#64 ⋆ cell64 (L.fieldsPtr + 8#64) 0#64 ⋆
        cell64 (L.fieldsPtr + 16#64) 0#64 ⋆ cell64 (L.fieldsPtr + 24#64) 0#64 ⋆
        cell64 (L.fieldsPtr + 32#64) 3#64 ⋆ cell64 (L.fieldsPtr + 40#64) 0#64 ⋆
        cell64 (L.fieldsPtr + 48#64) 0#64 ⋆ cell64 (L.fieldsPtr + 56#64) 0#64 ⋆
        cell64 (L.fieldsPtr + 64#64) 0#64 ⋆ cell64 (L.fieldsPtr + 72#64) 0#64 ⋆
        cell64 (L.fieldsPtr + 80#64) 0#64 ⋆ cell64 (L.fieldsPtr + 88#64) 3#64) ⋆
        (cell64 ctx L.polyPtr ⋆ cell64 (ctx + 8#64) L.arbPtr ⋆ cell64 (ctx + 16#64) L.qctxPtr ⋆
         cell64 (ctx + 24#64) L.extsPtr ⋆ cell64 (ctx + 32#64) 0#64 ⋆
         cell64 (ctx + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
         cell64 (ctx + 48#64) L.fieldsPtr ⋆ cell64 (ctx + 56#64) 1#64 ⋆
         cell64 (ctx + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
         cell64 (ctx + 72#64) L.argsPtr ⋆ cell64 (ctx + 80#64) 0#64 ⋆
         cell64 (ctx + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
         cell64 (ctx + 96#64) 4096#64 ⋆ cell64 (ctx + 104#64) 8#64 ⋆ cell64 (ctx + 112#64) 0#64 ⋆
         region (L.fieldsPtr + 96#64) (96 * (L.fieldCap - 1)) ⋆
         CaCtxBufsAt bufs L ⋆
         CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
         region L.extsPtr (224 * L.extCap) ⋆ region L.argsPtr (144 * L.argCap) ⋆ R)) m := by
      unfold CaCtxBufsAt; framecalc using hm
    exact sep_mono (P' := CaFieldFullAt st L.fieldsPtr .qq) (fun _ h => caFieldInit_qq h st) h0
  have hCtx := caCtxFullAt_pack (L := L) (ctxPtr := ctx) (st := st) (ar := ar)
    (cs := CaCtxState.init) (R := CaCtxBufsAt bufs L ⋆ R) (m := m) (caCtxState_init_wf hL)
    (by simp only [CaCtxState.init, List.length_nil, List.length_cons, Nat.mul_zero,
          Nat.sub_zero, CaExtArrayAt, CaFieldArrayAt, CaArgArrayAt]
        framecalc using hf0)
  framecalc using hCtx

private def qqbarCopyFrame (st : PoolState) (src : BitVec 64) (P : FmpzPoly) (enc : AcbVal)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  fun mR => FmpzPolyReads st mR src P ∧ AcbReads st mR (src + 24#64) enc ∧ R mR

public section

/-! ## Shared Public `CaField` Heap & Context Helpers -/

@[expose] def caFieldKindBv : CaFieldEntry → BitVec 64
  | .qq => 0#64
  | .nf _ _ => 1#64
  | .mpoly _ _ _ _ _ => 2#64

theorem bv64_mul_nat_ofNat (c i : Nat) :
    BitVec.ofNat 64 i * BitVec.ofNat 64 c = BitVec.ofNat 64 (c * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [← Nat.mul_mod, Nat.mul_comm]

theorem bv64_add_ofNat_step (p : BitVec 64) (s i : Nat) :
    p + BitVec.ofNat 64 (s * i) + BitVec.ofNat 64 s = p + BitVec.ofNat 64 (s * (i + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [← Nat.add_mod, ← Nat.mul_succ]

def sepAnd (P Q : Mem 64 → Prop) : Mem 64 → Prop := fun m => P m ∧ Q m

theorem sepAnd_merge_right {A B P F : Mem 64 → Prop} {m : Mem 64}
    (hMono : ∀ {m1 m2}, memSub m1 m2 → P m1 → P m2)
    (h : (F ⋆ (sepAnd P A ⋆ B)) m) :
    (F ⋆ (fun mR => P mR ∧ (A ⋆ B) mR)) m := by
  obtain ⟨mF, mAB, rfl, hd, hF, hAB⟩ := sep_iff.mp h
  obtain ⟨mA, mB, rfl, hdAB, ⟨hPA, hA⟩, hB⟩ := sep_iff.mp hAB
  exact sep_iff.mpr ⟨mF, mA.union mB, rfl, hd, hF,
    ⟨hMono (memSub_union_left hdAB) hPA, sep_iff.mpr ⟨mA, mB, rfl, hdAB, hA, hB⟩⟩⟩

theorem bv64_ofNat_toNat_eq (k : BitVec 64) : BitVec.ofNat 64 k.toNat = k :=
  BitVec.eq_of_toNat_eq (by simp)

theorem list_set_eq_take_cons_drop {α : Type _} (xs : List α) {i : Nat} (hi : i < xs.length)
    (a : α) : xs.set i a = xs.take i ++ a :: xs.drop (i + 1) := by
  apply List.ext_getElem
  · simp [List.length_take_of_le (Nat.le_of_lt hi)]; omega
  · intro k hk1 hk2
    by_cases hlt : k < i
    · rw [List.getElem_set_ne (by omega), List.getElem_append_left
        (by rw [List.length_take_of_le (Nat.le_of_lt hi)]; exact hlt), List.getElem_take]
    · by_cases heq : k = i
      · subst heq
        rw [List.getElem_set_self, List.getElem_append_right
          (by rw [List.length_take_of_le (Nat.le_of_lt hi)]; exact Nat.le_refl k)]
        simp [List.length_take_of_le (Nat.le_of_lt hi)]
      · rw [List.getElem_set_ne (by omega), List.getElem_append_right
          (by rw [List.length_take_of_le (Nat.le_of_lt hi)]; omega)]
        have htk : (xs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
        have hsub : k - (xs.take i).length = (k - i - 1) + 1 := by omega
        simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
        congr 1; omega

theorem caFieldFullAt_load_kind {st : PoolState} {p : BitVec 64} {f : CaFieldEntry}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (CaFieldFullAt st p f ⋆ R) m) :
    loadVal m i64 p = some (caFieldKindBv f) := by
  cases f with
  | qq =>
    dsimp only [CaFieldFullAt, caFieldKindBv] at hm ⊢
    exact loadVal_cell64 (by framecalc using hm)
  | nf e nfMod =>
    dsimp only [caFieldKindBv]
    obtain ⟨m1, m2, rfl, hd, ⟨extPtr, hf⟩, hR⟩ := sep_iff.mp hm
    have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, hf, hR⟩
    exact loadVal_cell64 (by framecalc using h0)
  | mpoly es id iv sc vp =>
    dsimp only [caFieldKindBv]
    obtain ⟨m1, m2, rfl, hd, ⟨extPtr, idPtr, hSc, idCap, _, _, _, hf⟩, hR⟩ := sep_iff.mp hm
    have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, hf, hR⟩
    exact loadVal_cell64 (by framecalc using h0)

theorem caFieldFullAt_load_len {st : PoolState} {p : BitVec 64} {f : CaFieldEntry}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (CaFieldFullAt st p f ⋆ R) m) :
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 f.extIdxs.length) := by
  cases f with
  | qq =>
    dsimp only [CaFieldFullAt, CaFieldEntry.extIdxs, List.length_nil] at hm ⊢
    exact loadVal_cell64 (by framecalc using hm)
  | nf e nfMod =>
    dsimp only [CaFieldEntry.extIdxs, List.length_singleton]
    obtain ⟨m1, m2, rfl, hd, ⟨extPtr, hf⟩, hR⟩ := sep_iff.mp hm
    have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, hf, hR⟩
    exact loadVal_cell64 (by framecalc using h0)
  | mpoly es id iv sc vp =>
    dsimp only [CaFieldEntry.extIdxs]
    obtain ⟨m1, m2, rfl, hd, ⟨extPtr, idPtr, hSc, idCap, _, _, _, hf⟩, hR⟩ := sep_iff.mp hm
    have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, hf, hR⟩
    exact loadVal_cell64 (by framecalc using h0)

theorem array64_length_lt {p : BitVec 64} {ws : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (array64 p ws ⋆ R) m) : ws.length ≤ 2 ^ 61 := by
  apply Classical.byContradiction; intro hgt
  have hlt : 2 ^ 61 < ws.length := by omega
  have h0 : 0 < ws.length := by omega
  have h1 : ws = ws.take (2 ^ 61) ++ (ws[2 ^ 61]'hlt) :: ws.drop (2 ^ 61 + 1) := by
    have ha := List.take_append_drop (2 ^ 61) ws
    have hb : ws.drop (2 ^ 61) = (ws[2 ^ 61]'hlt) :: ws.drop (2 ^ 61 + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [← hb]; exact ha.symm
  have htk : (ws.take (2 ^ 61)).length = 2 ^ 61 := List.length_take_of_le (by omega)
  have htk0 : ∃ w0 rest, ws.take (2 ^ 61) = w0 :: rest := by
    cases ht : ws.take (2 ^ 61) with
    | nil => simp [ht] at htk
    | cons w0 rest => exact ⟨w0, rest, rfl⟩
  obtain ⟨w0, rest, htkEq⟩ := htk0
  rw [h1] at hm
  obtain ⟨ma, mb, rfl, hd, ha, hb⟩ := sep_iff.mp hm
  rw [array64_append, htk, htkEq] at ha
  simp only [array64] at ha
  have hzero : p + BitVec.ofNat 64 (8 * 2 ^ 61) = p := by
    rw [show BitVec.ofNat 64 (8 * 2 ^ 61) = 0#64 by decide, BitVec.add_zero]
  rw [hzero] at ha
  obtain ⟨mA, mB, _, hdAB, hA, hB⟩ := sep_iff.mp
    (by framecalc using ha : (cell64 p w0 ⋆ (cell64 p (ws[2 ^ 61]'hlt) ⋆
      (array64 (p + 8#64) rest ⋆ array64 (p + 8#64) (ws.drop (2 ^ 61 + 1))))) ma)
  obtain ⟨mC, mD, hBeq, _, hC, _⟩ := sep_iff.mp hB
  have hp1 : p ∈ mA := by
    rw [← hA, mem_At_iff]; exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  have hp2 : p ∈ mC := by
    rw [← hC, mem_At_iff]; exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  have hpB : p ∈ mB := by rw [← hBeq, union_eq, mem_union_iff]; exact Or.inl hp2
  exact (eq_empty_iff_forall_not_mem.mp hdAB p) (by rw [inter_eq, mem_inter_iff]; exact ⟨hp1, hpB⟩)

theorem caFieldFullAt_load_extIdx {st : PoolState} {p : BitVec 64} {f : CaFieldEntry}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (CaFieldFullAt st p f ⋆ R) m) :
    ∃ extPtr : BitVec 64, loadVal m i64 (p + 16#64) = some extPtr ∧
      f.extIdxs.length ≤ 2 ^ 61 ∧
      ∀ (k : Nat) (hk : k < f.extIdxs.length),
        loadVal m i64 (extPtr + BitVec.ofNat 64 k * 8#64) =
          some (BitVec.ofNat 64 (f.extIdxs[k]'hk)) := by
  cases f with
  | qq =>
    dsimp only [CaFieldFullAt, CaFieldEntry.extIdxs] at hm ⊢
    exact ⟨0#64, loadVal_cell64 (by framecalc using hm), by decide, fun _ hk => nomatch hk⟩
  | nf e nfMod =>
    obtain ⟨m1, m2, rfl, hd, ⟨extPtr, hf⟩, hR⟩ := sep_iff.mp hm
    have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, hf, hR⟩
    refine ⟨extPtr, loadVal_cell64 (by framecalc using h0),
      by simp [CaFieldEntry.extIdxs], fun k hk => ?_⟩
    simp only [CaFieldEntry.extIdxs, List.length_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    have hld := loadVal_array64 (i := 0) (by simp)
      (by framecalc using h0 : (array64 extPtr [BitVec.ofNat 64 e] ⋆ _) (m1.union m2))
    simpa [CaFieldEntry.extIdxs] using hld
  | mpoly es id iv sc vp =>
    obtain ⟨m1, m2, rfl, hd, ⟨extPtr, idPtr, hSc, idCap, _, _, _, hf⟩, hR⟩ := sep_iff.mp hm
    have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, hf, hR⟩
    have hle61 : (es.map (BitVec.ofNat 64)).length ≤ 2 ^ 61 :=
      array64_length_lt (m := m1.union m2) (by framecalc using h0)
    have hlenLe : es.length ≤ 2 ^ 61 := by simpa using hle61
    refine ⟨extPtr, loadVal_cell64 (by framecalc using h0), hlenLe, fun k hk => ?_⟩
    have hlt : k < (es.map (BitVec.ofNat 64)).length := by simpa [CaFieldEntry.extIdxs] using hk
    have hld := loadVal_array64 (i := k) hlt
      (by framecalc using h0 : (array64 extPtr (es.map (BitVec.ofNat 64)) ⋆ _) (m1.union m2))
    rw [bv64_mul_nat_ofNat 8 k]
    simpa [CaFieldEntry.extIdxs] using hld

theorem caFieldArrayAt_split_idx {st : PoolState} {p : BitVec 64} {fs : List CaFieldEntry}
    {i : Nat} (hi : i < fs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFieldArrayAt st p fs ⋆ R) m) :
    ∃ F : PoolState → Mem 64 → Prop,
      (CaFieldFullAt st (p + BitVec.ofNat 64 (96 * i)) (fs[i]'hi) ⋆ F st) m ∧
      (∀ (s1 s2 : PoolState) (m0 : Mem 64), s1.Extends s2 → F s1 m0 → F s2 m0) ∧
      ∀ (s' : PoolState) (f' : CaFieldEntry) (m' : Mem 64),
        (CaFieldFullAt s' (p + BitVec.ofNat 64 (96 * i)) f' ⋆ F s') m' →
        (CaFieldArrayAt s' p (fs.set i f') ⋆ R) m' := by
  have hsplit : fs = fs.take i ++ (fs[i]'hi) :: fs.drop (i + 1) := by
    have h1 := List.take_append_drop i fs
    have h2 : fs.drop i = (fs[i]'hi) :: fs.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [← h2]; exact h1.symm
  have htk : (fs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  let F : PoolState → Mem 64 → Prop := fun s =>
    CaFieldArrayAt s p (fs.take i) ⋆
    CaFieldArrayAt s (p + BitVec.ofNat 64 (96 * i) + 96#64) (fs.drop (i + 1)) ⋆ R
  refine ⟨F, ?_, ?_, fun s' f' m' hm' => ?_⟩
  · rw [hsplit] at hm
    obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
    rw [caFieldArrayAt_append, htk] at h1; simp only [CaFieldArrayAt] at h1
    have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩
    dsimp only [F]; framecalc using h0
  · intro s1 s2 m0 hExt hF0; dsimp only [F] at hF0 ⊢
    have h1 := sep_mono (P' := CaFieldArrayAt s2 p (fs.take i))
      (fun _ h => CaFieldArrayAt.mono hExt h)
      (by framecalc using hF0 : (CaFieldArrayAt s1 p (fs.take i) ⋆ _) m0)
    have h2 := sep_mono
      (P' := CaFieldArrayAt s2 (p + BitVec.ofNat 64 (96 * i) + 96#64) (fs.drop (i + 1)))
      (fun _ h => CaFieldArrayAt.mono hExt h)
      (by framecalc using h1 :
        (CaFieldArrayAt s1 (p + BitVec.ofNat 64 (96 * i) + 96#64) (fs.drop (i + 1)) ⋆ _) m0)
    framecalc using h2
  · dsimp only [F] at hm'
    have hset : fs.set i f' = fs.take i ++ f' :: fs.drop (i + 1) :=
      list_set_eq_take_cons_drop fs hi f'
    rw [hset]
    obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp
      (by framecalc using hm' :
        ((CaFieldArrayAt s' p (fs.take i) ⋆
          (CaFieldFullAt s' (p + BitVec.ofNat 64 (96 * i)) f' ⋆
           CaFieldArrayAt s' (p + BitVec.ofNat 64 (96 * i) + 96#64) (fs.drop (i + 1)))) ⋆ R) m')
    have h1' : CaFieldArrayAt s' p (fs.take i ++ f' :: fs.drop (i + 1)) m1 := by
      rw [caFieldArrayAt_append, htk]; exact h1
    exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1', h2⟩

theorem caCtxFullAt_load_field_kind {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {fi : Nat} (hi : fi < cs.fields.length)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi)) =
      some (caFieldKindBv (cs.fields[fi]'hi)) := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm
  obtain ⟨F, hSp, _, _⟩ := caFieldArrayAt_split_idx hi
    (by framecalc using hu : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m)
  exact caFieldFullAt_load_kind hSp

theorem caExtArrayAt_split_idx {st : PoolState} {p : BitVec 64} {es : List CaExtEntry}
    {i : Nat} (hi : i < es.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaExtArrayAt st p es ⋆ R) m) :
    ∃ F : PoolState → Mem 64 → Prop,
      (CaExtFullAt st (p + BitVec.ofNat 64 (224 * i)) (es[i]'hi) ⋆ F st) m ∧
      (∀ (s1 s2 : PoolState) (m0 : Mem 64), s1.Extends s2 → F s1 m0 → F s2 m0) ∧
      ∀ (s' : PoolState) (e' : CaExtEntry) (m' : Mem 64),
        (CaExtFullAt s' (p + BitVec.ofNat 64 (224 * i)) e' ⋆ F s') m' →
        (CaExtArrayAt s' p (es.set i e') ⋆ R) m' := by
  have hsplit : es = es.take i ++ (es[i]'hi) :: es.drop (i + 1) := by
    have h1 := List.take_append_drop i es
    have h2 : es.drop i = (es[i]'hi) :: es.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [← h2]; exact h1.symm
  have htk : (es.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  let F : PoolState → Mem 64 → Prop := fun s =>
    CaExtArrayAt s p (es.take i) ⋆
    CaExtArrayAt s (p + BitVec.ofNat 64 (224 * i) + 224#64) (es.drop (i + 1)) ⋆ R
  refine ⟨F, ?_, ?_, fun s' e' m' hm' => ?_⟩
  · rw [hsplit] at hm
    obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
    rw [caExtArrayAt_append, htk] at h1; simp only [CaExtArrayAt] at h1
    have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩
    dsimp only [F]; framecalc using h0
  · intro s1 s2 m0 hExt hF0; dsimp only [F] at hF0 ⊢
    have h1 := sep_mono (P' := CaExtArrayAt s2 p (es.take i))
      (fun _ h => CaExtArrayAt.mono hExt h)
      (by framecalc using hF0 : (CaExtArrayAt s1 p (es.take i) ⋆ _) m0)
    have h2 := sep_mono
      (P' := CaExtArrayAt s2 (p + BitVec.ofNat 64 (224 * i) + 224#64) (es.drop (i + 1)))
      (fun _ h => CaExtArrayAt.mono hExt h)
      (by framecalc using h1 :
        (CaExtArrayAt s1 (p + BitVec.ofNat 64 (224 * i) + 224#64) (es.drop (i + 1)) ⋆ _) m0)
    framecalc using h2
  · dsimp only [F] at hm'
    rw [list_set_eq_take_cons_drop es hi e']
    obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp
      (by framecalc using hm' :
        ((CaExtArrayAt s' p (es.take i) ⋆
          (CaExtFullAt s' (p + BitVec.ofNat 64 (224 * i)) e' ⋆
           CaExtArrayAt s' (p + BitVec.ofNat 64 (224 * i) + 224#64) (es.drop (i + 1)))) ⋆ R) m')
    have h1' : CaExtArrayAt s' p (es.take i ++ e' :: es.drop (i + 1)) m1 := by
      rw [caExtArrayAt_append, htk]; exact h1
    exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1', h2⟩

theorem caElemWf_field_lt {L : CaCtxLayout} {cs : CaCtxState} {x : CaElemRef}
    (hwf : cs.Wf L) (hx : CaElemWf cs x) :
    caElemFieldIdx x < cs.fields.length ∧ caElemFieldIdx x < 2 ^ 24 := by
  have hcap : cs.fields.length ≤ L.fieldCap := hwf.2.2.1
  have hlt24 : L.fieldCap < 2 ^ 24 := hwf.1.2.2.2.2.2.2.1
  cases x with
  | rat q =>
    have h0 : 0 < cs.fields.length := by
      by_cases h : cs.fields.length = 0
      · have := hwf.2.2.2.2.1; rw [List.getElem?_eq_none (by omega)] at this; cases this
      · omega
    simpa only [caElemFieldIdx] using And.intro h0 (by omega : 0 < 2 ^ 24)
  | nf fi poly =>
    have hfi : fi < cs.fields.length := hx.1
    simpa only [caElemFieldIdx] using And.intro hfi (by omega : fi < 2 ^ 24)
  | mpolyQ fi num den =>
    obtain ⟨es, id, iv, sc, vp, hget, _⟩ := hx
    have hlt : fi < cs.fields.length := by
      apply Classical.byContradiction; intro h
      rw [List.getElem?_eq_none (by omega)] at hget; cases hget
    simpa only [caElemFieldIdx] using And.intro hlt (by omega : fi < 2 ^ 24)
  | special tag =>
    have h0 : 0 < cs.fields.length := by
      by_cases h : cs.fields.length = 0
      · have := hwf.2.2.2.2.1; rw [List.getElem?_eq_none (by omega)] at this; cases this
      · omega
    simpa only [caElemFieldIdx] using And.intro h0 (by omega : 0 < 2 ^ 24)

theorem caInitAt_to_nf_parts {st : PoolState} {p : BitVec 64} {m : Mem 64}
    (hm : CaInitAt st p m) :
    (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ BigRat.Slot (p + 16#64) ⋆
     FmpqPolySlot (p + 32#64) ⋆ region (p + 64#64) 80) m := by
  unfold CaInitAt at hm
  have h1 := sep_mono (P' := BigRat.Slot (p + 16#64)) (fun _ h => bigRatAtRat_to_slot h)
    (by framecalc using hm : (BigRat.AtRat st (p + 16#64) 0 ⋆ _) m)
  have h2 := sep_mono (P' := FmpqPolySlot (p + 32#64))
    (fun _ ⟨cPtr, hd, hf⟩ => ⟨0, cPtr, hd, 0, [], Nat.le_refl 0, rfl, by decide,
      by simp only [array64]; framecalc using hf⟩)
    (by framecalc using h1 : (FmpqPolyEmptySlot (p + 32#64) ⋆ _) m)
  have h3 : (array64 (p + 64#64) [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] ⋆
      (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ BigRat.Slot (p + 16#64) ⋆
       FmpqPolySlot (p + 32#64))) m := by simp only [array64]; framecalc using h2
  have h4 := sep_mono (P' := region (p + 64#64) 80)
    (fun _ h => array64_to_region (by decide) h) h3
  framecalc using h4

theorem caInitAt_to_mpolyQ_parts {st : PoolState} {p : BitVec 64} {m : Mem 64}
    (hm : CaInitAt st p m) :
    (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ BigRat.Slot (p + 16#64) ⋆
     region (p + 32#64) 32 ⋆ FmpzMpolyQSlot (p + 64#64)) m := by
  unfold CaInitAt at hm
  have h1 := sep_mono (P' := BigRat.Slot (p + 16#64)) (fun _ h => bigRatAtRat_to_slot h)
    (by framecalc using hm : (BigRat.AtRat st (p + 16#64) 0 ⋆ _) m)
  have h2 := sep_mono (P' := region (p + 32#64) 32)
    (fun m0 ⟨cPtr, hd, hf⟩ => by
      have ha : array64 (p + 32#64) [cPtr, hd, 0#64, 0#64] m0 := by
        simp only [array64]; framecalc using hf
      exact array64_to_region (by simp) ha)
    (by framecalc using h1 : (FmpqPolyEmptySlot (p + 32#64) ⋆ _) m)
  have hmk : ∀ q : BitVec 64, ∀ m0 : Mem 64,
      (cell64 q 0#64 ⋆ cell64 (q + 8#64) 0#64 ⋆ cell64 (q + 16#64) 0#64 ⋆
       cell64 (q + 24#64) 0#64 ⋆ cell64 (q + 32#64) 0#64) m0 → FmpzMpolySlot q m0 :=
    fun q m0 h5 => ⟨0, 0#64, 0#64, 0#64, 0, [], [], Nat.le_refl 0, rfl, by decide, rfl,
      by simp only [array64, array]; framecalc using h5⟩
  have h3 := sep_mono (P' := FmpzMpolySlot (p + 64#64)) (hmk (p + 64#64))
    (by framecalc using h2 :
      ((cell64 (p + 64#64) 0#64 ⋆ cell64 (p + 64#64 + 8#64) 0#64 ⋆
        cell64 (p + 64#64 + 16#64) 0#64 ⋆ cell64 (p + 64#64 + 24#64) 0#64 ⋆
        cell64 (p + 64#64 + 32#64) 0#64) ⋆ _) m)
  have h4 := sep_mono (P' := FmpzMpolySlot (p + 64#64 + 40#64)) (hmk (p + 64#64 + 40#64))
    (by framecalc using h3 :
      ((cell64 (p + 64#64 + 40#64) 0#64 ⋆ cell64 (p + 64#64 + 40#64 + 8#64) 0#64 ⋆
        cell64 (p + 64#64 + 40#64 + 16#64) 0#64 ⋆ cell64 (p + 64#64 + 40#64 + 24#64) 0#64 ⋆
        cell64 (p + 64#64 + 40#64 + 32#64) 0#64) ⋆ _) m)
  unfold FmpzMpolyQSlot; framecalc using h4

/-! ## 1. `ca_field_arena_alloc_wp` (Fn 1) -/

theorem ca_field_arena_alloc_wp (Γ : Env) :
    ∀ xs m Q X, caFieldArenaAllocSpec xs m Q X →
      Func.wp Γ ca_field_arena_alloc.body xs m Q X := by
  rintro ⟨arena, bytes, ⟨⟩⟩ m Q X ⟨ar, R, hwf, hm, hQ⟩
  have ⟨htop, hcap, htm, hpos, hfit⟩ := hwf
  have htopNat : (BitVec.ofNat 64 ar.top).toNat = ar.top := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcapNat : (BitVec.ofNat 64 ar.cap).toNat = ar.cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldBuf : loadVal m i64 arena = some ar.bufPtr :=
    loadVal_cell64 (by unfold FlintArenaAt at hm; framecalc using hm)
  have hldTop : loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
    loadVal_cell64 (by unfold FlintArenaAt at hm; framecalc using hm)
  have hldCap : loadVal m i64 (arena + 16#64) = some (BitVec.ofNat 64 ar.cap) :=
    loadVal_cell64 (by unfold FlintArenaAt at hm; framecalc using hm)
  let req := if bytes.toNat = 0 then 8 else bytes.toNat
  let al := ((req + 7) / 8) * 8
  dsimp only [Func.wp, ca_field_arena_alloc, ca_field_arena_alloc_body]
  fjoin_vars (inv := fun b m0 => m = m0 ∧ b.toNat = req)
  · rintro ⟨rfl, hbEq⟩
    wp_unfold; refine ⟨BitVec.ofNat 64 ar.cap, hldCap, BitVec.ofNat 64 ar.top, hldTop, ?_⟩
    have hremNat : (BitVec.ofNat 64 ar.cap - BitVec.ofNat 64 ar.top).toNat = ar.cap - ar.top := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, htopNat, hcapNat]; exact htop),
        hcapNat, htopNat]
    fbranch hgt hle
    · exact hQ 0#64 m (Or.inl ⟨rfl, hm⟩)
    · have hbLeRem : req ≤ ar.cap - ar.top := by rw [← hbEq, ← hremNat]; omega
      have hmask : (0xFFFFFFFFFFFFFFF8#64 : BitVec 64) = ~~~7#64 := by decide
      have halToNat : ((b + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64).toNat = al := by
        rw [hmask, bv64_align8_toNat b (by unfold align8; omega), hbEq]; rfl
      fbranch hbad1 hok1
      · exact hQ 0#64 m (Or.inl ⟨rfl, hm⟩)
      · fbranch hbad2 hok2
        · exact hQ 0#64 m (Or.inl ⟨rfl, hm⟩)
        · have halLeRem : al ≤ ar.cap - ar.top := by
            rw [show (7 : BitVec 64) = 7#64 from rfl,
              show (0xFFFFFFFFFFFFFFF8 : BitVec 64) = 0xFFFFFFFFFFFFFFF8#64 from rfl,
              halToNat, hremNat] at hok2
            exact hok2
          have htopAdd : BitVec.ofNat 64 ar.top + ((b + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) =
              BitVec.ofNat 64 (ar.top + al) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, htopNat, halToNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega)]
          obtain ⟨hstOk, hm1⟩ := arena_alloc_step (al := al) hwf halLeRem hm
          have hptrNe : ar.bufPtr + BitVec.ofNat 64 ar.top ≠ 0#64 := by
            intro h0; have := congrArg BitVec.toNat h0
            rw [BitVec.toNat_add, htopNat, Nat.mod_eq_of_lt (by omega),
              show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
          refine ⟨ar.bufPtr, hldBuf, BitVec.ofNat 64 ar.top, hldTop,
            BitVec.ofNat 64 ar.top, hldTop, hstOk, ?_⟩
          rw [show (7 : BitVec 64) = 7#64 from rfl,
            show (0xFFFFFFFFFFFFFFF8 : BitVec 64) = 0xFFFFFFFFFFFFFFF8#64 from rfl, htopAdd]
          exact hQ (ar.bufPtr + BitVec.ofNat 64 ar.top) _ (Or.inr ⟨rfl, hptrNe, halLeRem,
            ArenaState.Wf.bump hwf halLeRem (by omega),
            ArenaState.Extends.bump ar al, hm1⟩)
  · fbranch h0 hnz
    · have hb0 : bytes.toNat = 0 := bv64_eq_zero_toNat h0
      wp_unfold; exact hJ 8#64 m ⟨rfl, by simp [req, hb0]⟩
    · have hbnz : bytes.toNat ≠ 0 := fun h => hnz (BitVec.eq_of_toNat_eq h)
      wp_unfold; exact hJ bytes m ⟨rfl, by simp [req, hbnz]⟩

/-! ## 2. `ca_init_wp` (Fn 2) -/

theorem ca_init_wp (Γ : Env) :
    ∀ xs m Q X, caInitFullSpec xs m Q X → Func.wp Γ ca_init.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨st, R, _hwf, hm, hQ⟩
  dsimp only [Func.wp, ca_init, ca_init_body]
  unfold CaHdrSlot at hm
  have h18 : (region x (8 * 18) ⋆ R) m := hm
  obtain ⟨m1, m2, rfl, hd, hreg, hR⟩ := sep_iff.mp h18
  obtain ⟨ws, hlen, harr⟩ := region_to_array64C 18 x (by decide) hreg
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7,
    _ | ⟨w8, _ | ⟨w9, _ | ⟨w10, _ | ⟨w11, _ | ⟨w12, _ | ⟨w13, _ | ⟨w14, _ | ⟨w15, _ | ⟨w16,
    _ | ⟨w17, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first | simp at hlen | skip
  have hcells : (cell64 x w0 ⋆ cell64 (x + 8#64) w1 ⋆ cell64 (x + 16#64) w2 ⋆
      cell64 (x + 24#64) w3 ⋆ cell64 (x + 32#64) w4 ⋆ cell64 (x + 40#64) w5 ⋆
      cell64 (x + 48#64) w6 ⋆ cell64 (x + 56#64) w7 ⋆ cell64 (x + 64#64) w8 ⋆
      cell64 (x + 72#64) w9 ⋆ cell64 (x + 80#64) w10 ⋆ cell64 (x + 88#64) w11 ⋆
      cell64 (x + 96#64) w12 ⋆ cell64 (x + 104#64) w13 ⋆ cell64 (x + 112#64) w14 ⋆
      cell64 (x + 120#64) w15 ⋆ cell64 (x + 128#64) w16 ⋆ cell64 (x + 136#64) w17 ⋆ R)
      (m1.union m2) := by
    simp only [array64] at harr
    have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, harr, hR⟩
    framecalc using h0
  clear hm h18 hreg harr hR hd
  sym =>
    fsteps
    ftactic =>
      exact ca_init_cells_to_at st (by framecalc)

/-! ## 5–6 & 11. `ca_ctx_init_wp`, `ca_ctx_set_option_wp`, `ca_ctx_field_qq_wp` -/

theorem ca_ctx_init_wp (Γ : Env) :
    ∀ xs m Q X, caCtxInitFullSpec xs m Q X → Func.wp Γ ca_ctx_init.body xs m Q X := by
  rintro ⟨ctx, poly, arb, qctx, bufs, ⟨⟩⟩ m Q X ⟨L, st, ar, R, hP, hA, hQctx, hst, har, hL, hm, hQ⟩
  subst hP; subst hA; subst hQctx
  dsimp only [Func.wp, ca_ctx_init, ca_ctx_init_body]
  unfold CaCtxBufsAt at hm
  have hldEC : loadVal m i64 (bufs + 8#64) = some (BitVec.ofNat 64 L.extCap) :=
    loadVal_cell64 (by framecalc using hm)
  have hldFC : loadVal m i64 (bufs + 24#64) = some (BitVec.ofNat 64 L.fieldCap) :=
    loadVal_cell64 (by framecalc using hm)
  have h15 : (region ctx (8 * 15) ⋆
      (cell64 bufs L.extsPtr ⋆ cell64 (bufs + 8#64) (BitVec.ofNat 64 L.extCap) ⋆
       cell64 (bufs + 16#64) L.fieldsPtr ⋆ cell64 (bufs + 24#64) (BitVec.ofNat 64 L.fieldCap) ⋆
       cell64 (bufs + 32#64) L.argsPtr ⋆ cell64 (bufs + 40#64) (BitVec.ofNat 64 L.argCap) ⋆
       CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
       region L.extsPtr (224 * L.extCap) ⋆ region L.fieldsPtr (96 * L.fieldCap) ⋆
       region L.argsPtr (144 * L.argCap) ⋆ R)) m := by framecalc using hm
  obtain ⟨mC, mRest0, rfl, hd0, hregC, hRest0⟩ := sep_iff.mp h15
  obtain ⟨wsC, hlenC, harrC⟩ := region_to_array64C 15 ctx (by decide) hregC
  rcases wsC with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ | ⟨c7,
    _ | ⟨c8, _ | ⟨c9, _ | ⟨c10, _ | ⟨c11, _ | ⟨c12, _ | ⟨c13, _ | ⟨c14, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first | simp at hlenC | skip
  have hfc_ge : 1 ≤ L.fieldCap := hL.2.2.2.2.2.1
  have hfc_lt : L.fieldCap < 2 ^ 24 := hL.2.2.2.2.2.2.1
  have hec_ge : 1 ≤ L.extCap := hL.2.2.2.1
  have hec_lt : L.extCap < 2 ^ 24 := hL.2.2.2.2.1
  have hfSplit : 96 * L.fieldCap = 96 + 96 * (L.fieldCap - 1) := by omega
  have hRest1 : (region L.fieldsPtr (8 * 12) ⋆
      (region (L.fieldsPtr + 96#64) (96 * (L.fieldCap - 1)) ⋆
       cell64 bufs L.extsPtr ⋆ cell64 (bufs + 8#64) (BitVec.ofNat 64 L.extCap) ⋆
       cell64 (bufs + 16#64) L.fieldsPtr ⋆ cell64 (bufs + 24#64) (BitVec.ofNat 64 L.fieldCap) ⋆
       cell64 (bufs + 32#64) L.argsPtr ⋆ cell64 (bufs + 40#64) (BitVec.ofNat 64 L.argCap) ⋆
       CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
       region L.extsPtr (224 * L.extCap) ⋆ region L.argsPtr (144 * L.argCap) ⋆ R)) mRest0 := by
    have hr : (region L.fieldsPtr (96 * L.fieldCap) ⋆
      (cell64 bufs L.extsPtr ⋆ cell64 (bufs + 8#64) (BitVec.ofNat 64 L.extCap) ⋆
       cell64 (bufs + 16#64) L.fieldsPtr ⋆ cell64 (bufs + 24#64) (BitVec.ofNat 64 L.fieldCap) ⋆
       cell64 (bufs + 32#64) L.argsPtr ⋆ cell64 (bufs + 40#64) (BitVec.ofNat 64 L.argCap) ⋆
       CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
       region L.extsPtr (224 * L.extCap) ⋆ region L.argsPtr (144 * L.argCap) ⋆ R)) mRest0 := by
      framecalc using hRest0
    rw [hfSplit, region_split (by omega)] at hr
    framecalc using hr
  obtain ⟨mF0, mRest2, rfl, hd1, hregF0, hRest2⟩ := sep_iff.mp hRest1
  obtain ⟨wsF, hlenF, harrF⟩ := region_to_array64C 12 L.fieldsPtr (by decide) hregF0
  rcases wsF with _ | ⟨f0, _ | ⟨f1, _ | ⟨f2, _ | ⟨f3, _ | ⟨f4, _ | ⟨f5, _ | ⟨f6, _ | ⟨f7,
    _ | ⟨f8, _ | ⟨f9, _ | ⟨f10, _ | ⟨f11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first | simp at hlenF | skip
  have hReady : (cell64 ctx c0 ⋆ cell64 (ctx + 8#64) c1 ⋆ cell64 (ctx + 16#64) c2 ⋆
      cell64 (ctx + 24#64) c3 ⋆ cell64 (ctx + 32#64) c4 ⋆ cell64 (ctx + 40#64) c5 ⋆
      cell64 (ctx + 48#64) c6 ⋆ cell64 (ctx + 56#64) c7 ⋆ cell64 (ctx + 64#64) c8 ⋆
      cell64 (ctx + 72#64) c9 ⋆ cell64 (ctx + 80#64) c10 ⋆ cell64 (ctx + 88#64) c11 ⋆
      cell64 (ctx + 96#64) c12 ⋆ cell64 (ctx + 104#64) c13 ⋆ cell64 (ctx + 112#64) c14 ⋆
      cell64 L.fieldsPtr f0 ⋆ cell64 (L.fieldsPtr + 8#64) f1 ⋆
      cell64 (L.fieldsPtr + 16#64) f2 ⋆ cell64 (L.fieldsPtr + 24#64) f3 ⋆
      cell64 (L.fieldsPtr + 32#64) f4 ⋆ cell64 (L.fieldsPtr + 40#64) f5 ⋆
      cell64 (L.fieldsPtr + 48#64) f6 ⋆ cell64 (L.fieldsPtr + 56#64) f7 ⋆
      cell64 (L.fieldsPtr + 64#64) f8 ⋆ cell64 (L.fieldsPtr + 72#64) f9 ⋆
      cell64 (L.fieldsPtr + 80#64) f10 ⋆ cell64 (L.fieldsPtr + 88#64) f11 ⋆
      region (L.fieldsPtr + 96#64) (96 * (L.fieldCap - 1)) ⋆
      cell64 bufs L.extsPtr ⋆ cell64 (bufs + 8#64) (BitVec.ofNat 64 L.extCap) ⋆
      cell64 (bufs + 16#64) L.fieldsPtr ⋆ cell64 (bufs + 24#64) (BitVec.ofNat 64 L.fieldCap) ⋆
      cell64 (bufs + 32#64) L.argsPtr ⋆ cell64 (bufs + 40#64) (BitVec.ofNat 64 L.argCap) ⋆
      CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
      region L.extsPtr (224 * L.extCap) ⋆ region L.argsPtr (144 * L.argCap) ⋆ R)
      (mC.union (mF0.union mRest2)) := by
    simp only [array64] at harrC harrF
    have h0 := sep_iff.mpr ⟨mC, mF0.union mRest2, rfl, hd0, harrC,
      sep_iff.mpr ⟨mF0, mRest2, rfl, hd1, harrF, hRest2⟩⟩
    framecalc using h0
  clear hm h15 hRest0 hRest1 hregC hregF0 harrC harrF hRest2 hd0 hd1 hldEC hldFC
  sym =>
    fsteps
    ftactic =>
      try (exfalso; simp only [BitVec.toNat_ofNat] at *; omega)
      try exact caCtxInit_pack_cells hL (by framecalc)

theorem ca_ctx_set_option_wp (Γ : Env) :
    ∀ xs m Q X, caCtxSetOptionFullSpec xs m Q X → Func.wp Γ ca_ctx_set_option.body xs m Q X := by
  rintro ⟨ctx, opt, val, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, R, _, _, hm, hQ⟩
  obtain ⟨hwf, hu⟩ := caCtxFullAt_unpack hm
  have hwf_upd : ∀ p v t, CaCtxState.Wf L { cs with precLim := p, vietaLim := v, trigForm := t } :=
    fun _ _ _ => hwf
  let valP : BitVec 64 := if 16777216 < val.toNat then 16777216#64 else val
  let cs' : CaCtxState :=
    if opt = 0#64 then { cs with vietaLim := val }
    else if opt = 1#64 then { cs with precLim := valP }
    else if opt = 2#64 then { cs with trigForm := val }
    else cs
  let Inv : Cont [] := fun _ m0 => (CaCtxFullAt L ctx st ar cs' ⋆ R) m0
  dsimp only [Func.wp, ca_ctx_set_option, ca_ctx_set_option_body]
  refine wp_join_group Inv (fun _ _ m0 hm0 => by wp_unfold; exact hQ m0 hm0) (fun J hJ => ?_)
  fbranch h0 hn0
  · sym =>
      fsteps
      ftactic =>
        dsimp only [Inv, cs']
        have h0' : opt = 0#64 := h0
        simp only [h0', ↓reduceIte]
        exact caCtxFullAt_pack (L := L) (ctxPtr := ctx) (st := st) (ar := ar)
          (cs := { cs with vietaLim := val }) (R := R) (hwf_upd _ _ _) (by framecalc)
  · refine wp_join_group Inv (fun _ _ m0 hm0 => by wp_unfold; exact hJ () m0 hm0) (fun J1 hJ1 => ?_)
    fbranch h1 hn1
    · refine wp_join_group (fun (v : Tup Val [i64]) m0 => m0 = m ∧ v = (valP, ()))
        (fun _ v m0 hvm => ?_) (fun Jp hJp => ?_)
      · rcases hvm with ⟨rfl, rfl⟩
        sym =>
          fsteps
          ftactic =>
            dsimp only [Inv, cs']
            have h1' : opt = 1#64 := h1
            simp only [h1', ↓reduceIte]
            exact caCtxFullAt_pack (L := L) (ctxPtr := ctx) (st := st) (ar := ar)
              (cs := { cs with precLim := valP }) (R := R) (hwf_upd _ _ _) (by framecalc)
      · fbranch hGt hLe
        · have hgt : 16777216 < val.toNat := by simpa using hGt
          exact hJp (16777216#64, ()) m ⟨rfl, by simp [valP, hgt]⟩
        · have hle : ¬ (16777216 < val.toNat) := by
            have : val.toNat ≤ 16777216 := by simpa using hLe
            omega
          exact hJp (val, ()) m ⟨rfl, by simp [valP, hle]⟩
    · refine wp_join_group Inv
        (fun _ _ m0 hm0 => by wp_unfold; exact hJ1 () m0 hm0) (fun J2 hJ2 => ?_)
      fbranch h2 hn2
      · sym =>
          fsteps
          ftactic =>
            dsimp only [Inv, cs']
            have h2' : opt = 2#64 := h2
            simp only [h2', ↓reduceIte]
            exact caCtxFullAt_pack (L := L) (ctxPtr := ctx) (st := st) (ar := ar)
              (cs := { cs with trigForm := val }) (R := R) (hwf_upd _ _ _) (by framecalc)
      · wp_unfold
        have hn0' : opt ≠ 0#64 := hn0
        have hn1' : opt ≠ 1#64 := hn1
        have hn2' : opt ≠ 2#64 := hn2
        exact hJ2 () m (by
          dsimp only [Inv, cs']; simp only [hn0', hn1', hn2', ↓reduceIte]; exact hm)

theorem ca_ctx_field_qq_wp (Γ : Env) :
    ∀ xs m Q X, caCtxFieldQqFullSpec xs m Q X → Func.wp Γ ca_ctx_field_qq.body xs m Q X := by
  rintro ⟨ctx, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, R, _, _, hm, hQ⟩
  have hld := caCtxFullAt_load_fieldLen hm
  dsimp only [Func.wp, ca_ctx_field_qq, ca_ctx_field_qq_body]
  fjoin_vars (inv := fun rc m0 => m = m0 ∧ rc = 0#64)
  · rintro ⟨rfl, rfl⟩; wp_unfold; exact hQ
  · wp_unfold; refine ⟨BitVec.ofNat 64 cs.fields.length, hld, ?_⟩
    fbranch _h1 _h2
    · exact hJ 0#64 m ⟨rfl, rfl⟩
    · exact hJ 0#64 m ⟨rfl, rfl⟩

theorem ca_ext_copy_qqbar_wp (Γ : Env)
    (hZpSet : Γ.Has "fmpz_poly_set" fmpzPolySetFromReadsSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetReadsSpec) :
    ∀ xs m Q X, caExtCopyQqbarFullSpec xs m Q X → Func.wp Γ ca_ext_copy_qqbar.body xs m Q X := by
  rintro ⟨arena, dst, src, ⟨⟩⟩ m Q X ⟨st, ar, P, z, enc, R, hst, har, hlen, hev, hsep, hm, hQ⟩
  dsimp only [Func.wp, ca_ext_copy_qqbar, ca_ext_copy_qqbar_body]
  have hmF : (FlintArenaAt arena ar ⋆ QqbarHdrSlot dst ⋆ qqbarCopyFrame st src P enc R) m := hm
  obtain ⟨mH, mRest, rfl, hdH, hHdr, hRest⟩ := sep_iff.mp
    (by framecalc using hmF :
      (QqbarHdrSlot dst ⋆ (FlintArenaAt arena ar ⋆ qqbarCopyFrame st src P enc R)) m)
  obtain ⟨mP, mA, rfl, hdPA, ⟨w0, w1, w2, hPcells⟩, hAcb⟩ := sep_iff.mp hHdr
  have hm0 : (cell64 dst w0 ⋆ (cell64 (dst + 8#64) w1 ⋆ cell64 (dst + 16#64) w2 ⋆
      AcbSlot (dst + 24#64) ⋆ FlintArenaAt arena ar ⋆ qqbarCopyFrame st src P enc R))
      ((mP.union mA).union mRest) := by
    have h0 := sep_iff.mpr ⟨mP.union mA, mRest, rfl, hdH,
      sep_iff.mpr ⟨mP, mA, rfl, hdPA, hPcells, hAcb⟩, hRest⟩
    framecalc using h0
  clear hm hmF hHdr hRest hPcells hAcb hdH hdPA
  obtain ⟨hok0, hst0⟩ := store_cell64 0#64 hm0
  obtain ⟨hok1, hst1⟩ := store_cell64 0#64
    (by framecalc using hst0 :
      (cell64 (dst + 8#64) w1 ⋆ (cell64 dst 0#64 ⋆ cell64 (dst + 16#64) w2 ⋆
       AcbSlot (dst + 24#64) ⋆ FlintArenaAt arena ar ⋆ qqbarCopyFrame st src P enc R))
      (storeMem ((mP.union mA).union mRest) i64 dst 0#64))
  obtain ⟨hok2, hst2⟩ := store_cell64 0#64
    (by framecalc using hst1 :
      (cell64 (dst + 16#64) w2 ⋆ (cell64 dst 0#64 ⋆ cell64 (dst + 8#64) 0#64 ⋆
       AcbSlot (dst + 24#64) ⋆ FlintArenaAt arena ar ⋆ qqbarCopyFrame st src P enc R))
      (storeMem (storeMem ((mP.union mA).union mRest) i64 dst 0#64) i64 (dst + 8#64) 0#64))
  wp_unfold; refine ⟨hok0, hok1, hok2, ?_⟩
  have hmEmpty : (FlintArenaAt arena ar ⋆ FmpzPolyEmptySlot dst ⋆
      (fun mR => FmpzPolyReads st mR src P ∧
        (AcbSlot (dst + 24#64) ⋆ qqbarCopyFrame st src P enc R) mR))
      (storeMem (storeMem (storeMem ((mP.union mA).union mRest) i64 dst 0#64)
        i64 (dst + 8#64) 0#64) i64 (dst + 16#64) 0#64) := by
    obtain ⟨mE, mB, hu, hd, hE, hB⟩ := sep_iff.mp
      (by framecalc using hst2 :
        ((cell64 dst 0#64 ⋆ cell64 (dst + 8#64) 0#64 ⋆ cell64 (dst + 16#64) 0#64) ⋆
         (FlintArenaAt arena ar ⋆ (AcbSlot (dst + 24#64) ⋆ qqbarCopyFrame st src P enc R)))
        (storeMem (storeMem (storeMem ((mP.union mA).union mRest) i64 dst 0#64)
          i64 (dst + 8#64) 0#64) i64 (dst + 16#64) 0#64))
    have hEmp : FmpzPolyEmptySlot dst mE := ⟨0#64, hE⟩
    obtain ⟨mAr, mRest1, hu1, hd1, hAr, hRest1⟩ := sep_iff.mp hB
    have hPR : FmpzPolyReads st mRest1 src P := by
      obtain ⟨_, mSub, rfl, _, _, hPR0, _, _⟩ := sep_iff.mp hRest1
      exact fmpzPolyReads_mono_mem memSub_union_right hPR0
    have hTot : (FmpzPolyEmptySlot dst ⋆ (FlintArenaAt arena ar ⋆
        (fun mR => FmpzPolyReads st mR src P ∧
          (AcbSlot (dst + 24#64) ⋆ qqbarCopyFrame st src P enc R) mR)))
        (storeMem (storeMem (storeMem ((mP.union mA).union mRest) i64 dst 0#64)
          i64 (dst + 8#64) 0#64) i64 (dst + 16#64) 0#64) :=
      sep_iff.mpr ⟨mE, mB, hu, hd, hEmp,
        sep_iff.mpr ⟨mAr, mRest1, hu1, hd1, hAr, ⟨hPR, hRest1⟩⟩⟩
    rw [← sep_assoc] at hTot
    exact sep_mono (P' := FlintArenaAt arena ar ⋆ FmpzPolyEmptySlot dst)
      (fun _ h => by rw [sep_comm]; exact h) hTot
  refine wp_call_spec hZpSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, ar, P, AcbSlot (dst + 24#64) ⋆ qqbarCopyFrame st src P enc R, hst, har, hmEmpty,
    fun rc ar1 m1 hrc har1 hExt1 => ?_⟩
  dsimp only; refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
  · subst h1
    fbranch hbad _h; · exact absurd hbad (by decide)
    wp_unfold
    have hAsep : (AcbSlot (dst + 24#64) ⋆
        (fun mR => AcbReads st mR (src + 24#64) enc ∧
          (FlintArenaAt arena ar1 ⋆ FmpzPolyAt st dst P ⋆ R) mR)) m1 := by
      obtain ⟨mA, mRest2, rfl, hd2, hA, hRest2⟩ := sep_iff.mp
        (by framecalc using hm1 :
          (AcbSlot (dst + 24#64) ⋆
            (qqbarCopyFrame st src P enc R ⋆ (FlintArenaAt arena ar1 ⋆ FmpzPolyAt st dst P))) m1)
      obtain ⟨mR0, mAF, rfl, hd3, ⟨_, hRead, hR0⟩, hAF⟩ := sep_iff.mp hRest2
      have hRead' : AcbReads st (mR0.union mAF) (src + 24#64) enc :=
        AcbReads.mono_mem (memSub_union_left hd3) hRead
      have hFrame : (FlintArenaAt arena ar1 ⋆ FmpzPolyAt st dst P ⋆ R) (mR0.union mAF) := by
        have h0 : (R ⋆ (FlintArenaAt arena ar1 ⋆ FmpzPolyAt st dst P)) (mR0.union mAF) :=
          sep_iff.mpr ⟨mR0, mAF, rfl, hd3, hR0, hAF⟩
        rw [sep_comm]; exact h0
      exact sep_iff.mpr ⟨mA, mR0.union mAF, rfl, hd2, hA, ⟨hRead', hFrame⟩⟩
    have hne : dst + 24#64 ≠ src + 24#64 := acbSlot_ne_acbReads hAsep
    refine wp_call_spec hAcbSet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, enc, FlintArenaAt arena ar1 ⋆ FmpzPolyAt st dst P ⋆ R, hst, ?_, fun m2 hm2 => ?_⟩
    · rw [show (24 : BitVec 64) = 24#64 from rfl]
      simp only [hne, ↓reduceIte]
      obtain ⟨mA, mRest2, rfl, hd2, hA, hRead', hFrame⟩ := sep_iff.mp hAsep
      exact sep_iff.mpr ⟨mA, mRest2, rfl, hd2, hA, ⟨fun _ => hRead', hFrame⟩⟩
    · dsimp only; wp_unfold
      exact (hQ 1#64 ar1 m2 (Or.inr rfl) har1 hExt1).1 rfl (by framecalc using hm2)
  · subst h0
    fbranch _h hbad
    · wp_unfold
      have hSlot : (FlintArenaAt arena ar1 ⋆ QqbarSlot dst ⋆ R) m1 := by
        obtain ⟨mR0, mRest2, rfl, hd2, ⟨_, _, hR0⟩, hRest2⟩ := sep_iff.mp
          (by framecalc using hm1 :
            (qqbarCopyFrame st src P enc R ⋆
              (FlintArenaAt arena ar1 ⋆ FmpzPolySlot dst ⋆ AcbSlot (dst + 24#64))) m1)
        have h1 : (R ⋆ (FlintArenaAt arena ar1 ⋆ FmpzPolySlot dst ⋆ AcbSlot (dst + 24#64)))
            (mR0.union mRest2) := sep_iff.mpr ⟨mR0, mRest2, rfl, hd2, hR0, hRest2⟩
        unfold QqbarSlot; framecalc using h1
      exact (hQ 0#64 ar1 m1 (Or.inl rfl) har1 hExt1).2 rfl hSlot
    · exact absurd rfl hbad

theorem caCtxCoreAt_unpack {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {fSkip aSkip : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ R) m) :
    cs.Wf L ∧ cs.fields.length + fSkip ≤ L.fieldCap ∧ cs.args.length + aSkip ≤ L.argCap ∧
    (cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
     cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
     cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
     cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆ cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
     cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
     cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆ cell64 (ctxPtr + 72#64) L.argsPtr ⋆
     cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
     cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
     cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
     cell64 (ctxPtr + 112#64) cs.trigForm ⋆
     CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
     CaExtArrayAt st L.extsPtr cs.exts ⋆ region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
       (224 * (L.extCap - cs.exts.length)) ⋆ CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
     region (L.fieldsPtr + BitVec.ofNat 64 (96 * (cs.fields.length + fSkip)))
       (96 * (L.fieldCap - (cs.fields.length + fSkip))) ⋆
     CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆
     region (L.argsPtr + BitVec.ofNat 64 (144 * (cs.args.length + aSkip)))
       (144 * (L.argCap - (cs.args.length + aSkip))) ⋆ R) m := by
  obtain ⟨m1, m2, rfl, hd, ⟨hwf, hfs, has, h1⟩, h2⟩ := sep_iff.mp hm
  refine ⟨hwf, hfs, has, ?_⟩; have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩; framecalc using h0

theorem caCtxCoreAt_pack {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {fSkip aSkip : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : cs.Wf L) (hfs : cs.fields.length + fSkip ≤ L.fieldCap)
    (has : cs.args.length + aSkip ≤ L.argCap)
    (hm : (cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
     cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
     cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
     cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆ cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
     cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
     cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆ cell64 (ctxPtr + 72#64) L.argsPtr ⋆
     cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
     cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
     cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
     cell64 (ctxPtr + 112#64) cs.trigForm ⋆
     CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
     CaExtArrayAt st L.extsPtr cs.exts ⋆ region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
       (224 * (L.extCap - cs.exts.length)) ⋆ CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
     region (L.fieldsPtr + BitVec.ofNat 64 (96 * (cs.fields.length + fSkip)))
       (96 * (L.fieldCap - (cs.fields.length + fSkip))) ⋆
     CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆
     region (L.argsPtr + BitVec.ofNat 64 (144 * (cs.args.length + aSkip)))
       (144 * (L.argCap - (cs.args.length + aSkip))) ⋆ R) m) :
    (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ R) m := by
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp
    (by framecalc using hm :
      ((cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
        cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
        cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
        cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆ cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
        cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
        cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆ cell64 (ctxPtr + 72#64) L.argsPtr ⋆
        cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
        cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
        cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
        cell64 (ctxPtr + 112#64) cs.trigForm ⋆
        CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
        CaExtArrayAt st L.extsPtr cs.exts ⋆
        region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
          (224 * (L.extCap - cs.exts.length)) ⋆ CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
        region (L.fieldsPtr + BitVec.ofNat 64 (96 * (cs.fields.length + fSkip)))
          (96 * (L.fieldCap - (cs.fields.length + fSkip))) ⋆
     CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆
        region (L.argsPtr + BitVec.ofNat 64 (144 * (cs.args.length + aSkip)))
          (144 * (L.argCap - (cs.args.length + aSkip)))) ⋆ R) m)
  exact sep_iff.mpr ⟨m1, m2, rfl, hd, ⟨hwf, hfs, has, h1⟩, h2⟩

theorem caCtxFullAt_to_core00 {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {m : Mem 64} (hm : CaCtxFullAt L ctxPtr st ar cs m) :
    CaCtxCoreAt L ctxPtr st ar cs 0 0 m :=
  ⟨hm.1, by simpa using hm.1.2.2.1, by simpa using hm.1.2.2.2.1, by simpa using hm.2⟩

theorem caCtxCoreAt_00_to_full {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {m : Mem 64} (hm : CaCtxCoreAt L ctxPtr st ar cs 0 0 m) :
    CaCtxFullAt L ctxPtr st ar cs m :=
  ⟨hm.1, by simpa using hm.2.2.2⟩

theorem caCtxCoreAt_load_poly {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {fSkip aSkip : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ R) m) :
    loadVal m i64 ctxPtr = some L.polyPtr := by
  obtain ⟨_, _, _, hu⟩ := caCtxCoreAt_unpack hm; exact loadVal_cell64 (by framecalc using hu)

theorem caCtxCoreAt_load_fields {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {fSkip aSkip : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ R) m) :
    loadVal m i64 (ctxPtr + 48#64) = some L.fieldsPtr := by
  obtain ⟨_, _, _, hu⟩ := caCtxCoreAt_unpack hm; exact loadVal_cell64 (by framecalc using hu)

theorem caCtxCoreAt_load_arena {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {fSkip aSkip : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ R) m) :
    loadVal m i64 (L.polyPtr + 8#64) = some L.arenaPtr := by
  obtain ⟨_, _, _, hu⟩ := caCtxCoreAt_unpack hm
  obtain ⟨mQ, mT, rfl, hdQ, ⟨_, _, _, hQm⟩, hT⟩ := sep_iff.mp
    (by framecalc using hu :
      (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
       _) m)
  exact loadVal_of_memSub (memSub_union_left hdQ) (loadVal_cell64 (by framecalc using hQm))

theorem caCtxCoreAt_load_field_kind {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {fSkip aSkip fi : Nat} (hi : fi < cs.fields.length)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ R) m) :
    loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi)) =
      some (caFieldKindBv (cs.fields[fi]'hi)) := by
  obtain ⟨_, _, _, hu⟩ := caCtxCoreAt_unpack hm
  obtain ⟨F, hSp, _, _⟩ := caFieldArrayAt_split_idx hi
    (by framecalc using hu : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m)
  exact caFieldFullAt_load_kind hSp

theorem caCtxCoreAt_split_arena {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {fSkip aSkip : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (FlintArenaAt L.arenaPtr ar ⋆ F ⋆ R) m ∧
      ∀ (ar' : ArenaState) (R' : Mem 64 → Prop) (m' : Mem 64),
        (FlintArenaAt L.arenaPtr ar' ⋆ F ⋆ R') m' →
        (CaCtxCoreAt L ctxPtr st ar' cs fSkip aSkip ⋆ R') m' := by
  obtain ⟨hwf, hfs, has, hu⟩ := caCtxCoreAt_unpack hm
  obtain ⟨mQ, mT, rfl, hdQ, ⟨h1, h2, h3, hQm⟩, hT⟩ := sep_iff.mp
    (by framecalc using hu :
      (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
       _) m)
  let F : Mem 64 → Prop :=
    cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
    cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
    cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
    cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
    BiPool.At L.poolPtr st ⋆ region L.scrPtr L.scrCap ⋆
    cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
    cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
    cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
    cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
    cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
    cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
    cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
    cell64 (ctxPtr + 72#64) L.argsPtr ⋆
    cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
    cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
    cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
    cell64 (ctxPtr + 112#64) cs.trigForm ⋆
    CaExtArrayAt st L.extsPtr cs.exts ⋆
    region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
      (224 * (L.extCap - cs.exts.length)) ⋆
    CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
    region (L.fieldsPtr + BitVec.ofNat 64 (96 * (cs.fields.length + fSkip)))
      (96 * (L.fieldCap - (cs.fields.length + fSkip))) ⋆
    CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆
    region (L.argsPtr + BitVec.ofNat 64 (144 * (cs.args.length + aSkip)))
      (144 * (L.argCap - (cs.args.length + aSkip)))
  refine ⟨F, ?_, fun ar' R' m' hm' => ?_⟩
  · have hTot := sep_iff.mpr ⟨mQ, mT, rfl, hdQ, hQm, hT⟩; dsimp only [F]; framecalc using hTot
  · dsimp only [F] at hm'
    have hq' := caQqbarCtxPtrs_pack (qctx := L.qctxPtr) (poly := L.polyPtr) (arb := L.arbPtr)
      (pool := L.poolPtr) (arena := L.arenaPtr) (scr := L.scrPtr) (cap := L.scrCap)
      h1 h2 h3 (by framecalc using hm' : (cell64 L.qctxPtr L.polyPtr ⋆
        cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆ cell64 L.polyPtr L.poolPtr ⋆
        cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆ cell64 L.arbPtr L.poolPtr ⋆
        cell64 (L.arbPtr + 8#64) L.scrPtr ⋆ cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
        BiPool.At L.poolPtr st ⋆ FlintArenaAt L.arenaPtr ar' ⋆ region L.scrPtr L.scrCap ⋆ _) m')
    exact caCtxCoreAt_pack hwf hfs has (by framecalc using hq')

theorem caCtxCoreAt_retire_slot {L : CaCtxLayout} {ctxPtr p : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {fSkip aSkip : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hm : (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ CaFullSlot p ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧
      (CaCtxCoreAt L ctxPtr st ar' cs fSkip aSkip ⋆ CaHdrSlot p ⋆ R) m := by
  obtain ⟨F, hSp, hRe⟩ := caCtxCoreAt_split_arena (R := CaFullSlot p ⋆ R)
    (by framecalc using hm : (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ (CaFullSlot p ⋆ R)) m)
  obtain ⟨ar', har', hExt, ha'⟩ := caFullSlot_retire_to_hdr har
    (by framecalc using hSp : (FlintArenaAt L.arenaPtr ar ⋆ CaFullSlot p ⋆ (F ⋆ R)) m)
  have hRet := hRe ar' (CaHdrSlot p ⋆ R) m
    (by framecalc using ha' : (FlintArenaAt L.arenaPtr ar' ⋆ F ⋆ (CaHdrSlot p ⋆ R)) m)
  exact ⟨ar', har', hExt, by framecalc using hRet⟩

theorem caReadable_to_caReads_core {L : CaCtxLayout} {ctxPtr xPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fSkip aSkip : Nat} {x : CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ CaReadPre L st cs xPtr x R) m) :
    CaReads st m xPtr x := by
  obtain ⟨mCtx, mR, rfl, hd, hCtx, ⟨hRead, _⟩⟩ := sep_iff.mp hm
  rcases hRead with hr | ⟨aidx, hlt, hp, ha⟩ |
    ⟨fi, aidx, Nx, Dx, P, hlt, ha, _hP, rfl, h0, h8, hq, hcan, hden, hnum⟩
  · exact CaReads.mono_mem memSub_union_right hr
  · have hmCtx : (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ emp) mCtx := by framecalc using hCtx
    obtain ⟨_, _, _, hu⟩ := caCtxCoreAt_unpack hmCtx
    have harg := caArgArrayAt_getElem_reads (i := aidx) hlt
      (by framecalc using hu : (CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆ _) mCtx)
    have hxeq : cs.args[aidx]'hlt = x :=
      Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans ha)
    rw [hp, ← hxeq]
    exact CaReads.mono_mem (memSub_union_left hd) harg
  · have hmCtx : (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ emp) mCtx := by framecalc using hCtx
    obtain ⟨_, _, _, hu⟩ := caCtxCoreAt_unpack hmCtx
    obtain ⟨hsubA, _⟩ := caArgArrayAt_extract_snap (i := aidx) hlt
      (by framecalc using hu : (CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆ _) mCtx)
    have hdAR : (cs.argSnap aidx).inter mR = ∅ := by
      rw [inter_eq]; ext k; simp only [getElem?_inter]
      by_cases hmR : k ∈ mR
      · have hna : (cs.argSnap aidx)[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hmA => by
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
            (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hmA)
          have hc : mCtx[k]? = some v := hsubA k v hv
          exact (eq_empty_iff_forall_not_mem.mp hd k) (by
            rw [inter_eq, mem_inter_iff]
            exact ⟨Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hc]; rfl), hmR⟩)
        simp only [hmR, ↓reduceIte, hna, getElem?_empty]
      · simp only [hmR, ↓reduceIte, getElem?_empty]
    have hsubAR : memSub ((cs.argSnap aidx).union mR) (mCtx.union mR) := by
      intro k v hk; simp only [union_eq, getElem?_union] at hk ⊢
      cases hr : mR[k]? with
      | some w => rw [hr] at hk; exact hk
      | none => rw [hr] at hk; dsimp only [Option.or] at hk ⊢; exact hsubA k v hk
    have ha104 : xPtr + 64#64 + 40#64 = xPtr + 104#64 := by rw [BitVec.add_assoc]; rfl
    obtain ⟨qn, qd, hqn, hqd⟩ := hq
    exact ⟨loadVal_of_memSub memSub_union_right h0, loadVal_of_memSub memSub_union_right h8,
      ⟨qn, qd, loadVal_of_memSub memSub_union_right hqn, loadVal_of_memSub memSub_union_right hqd⟩,
      hcan, FmpzMpolyReads.mono_mem hsubAR (hnum hdAR),
      by rw [ha104]; exact FmpzMpolyReads.mono_mem memSub_union_right hden⟩

theorem caCtxCoreAt_split_arena_read {L : CaCtxLayout} {ctxPtr xPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fSkip aSkip : Nat} {x : CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ CaReadPre L st cs xPtr x R) m) :
    ∃ F : Mem 64 → Prop,
      (FlintArenaAt L.arenaPtr ar ⋆ (fun mR => CaReads st mR xPtr x ∧ (F ⋆ R) mR)) m ∧
      ∀ (ar' : ArenaState) (R' : Mem 64 → Prop) (m' : Mem 64),
        (FlintArenaAt L.arenaPtr ar' ⋆ F ⋆ R') m' →
        (CaCtxCoreAt L ctxPtr st ar' cs fSkip aSkip ⋆ R') m' := by
  obtain ⟨mCtx, mR, rfl, hdR, hCtx, hRd, hR⟩ := sep_iff.mp hm
  have hmCtx : (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ emp) mCtx := by framecalc using hCtx
  obtain ⟨hwf, hfs, has, hu⟩ := caCtxCoreAt_unpack hmCtx
  obtain ⟨mQ, mT, rfl, hdQT, ⟨h1, h2, h3, hQm⟩, hT⟩ := sep_iff.mp
    (by framecalc using hu :
      (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
       (cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
        cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
        cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
        cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
        cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
        cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
        cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
        cell64 (ctxPtr + 72#64) L.argsPtr ⋆
        cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
        cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
        cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
        cell64 (ctxPtr + 112#64) cs.trigForm ⋆
        CaExtArrayAt st L.extsPtr cs.exts ⋆
        region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
          (224 * (L.extCap - cs.exts.length)) ⋆
        CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
        region (L.fieldsPtr + BitVec.ofNat 64 (96 * (cs.fields.length + fSkip)))
          (96 * (L.fieldCap - (cs.fields.length + fSkip))) ⋆
        CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆
        region (L.argsPtr + BitVec.ofNat 64 (144 * (cs.args.length + aSkip)))
          (144 * (L.argCap - (cs.args.length + aSkip))))) mCtx)
  let F : Mem 64 → Prop :=
    cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
    cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
    cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
    cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
    BiPool.At L.poolPtr st ⋆ region L.scrPtr L.scrCap ⋆
    cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
    cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
    cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
    cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
    cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
    cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
    cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
    cell64 (ctxPtr + 72#64) L.argsPtr ⋆
    cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
    cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
    cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
    cell64 (ctxPtr + 112#64) cs.trigForm ⋆
    CaExtArrayAt st L.extsPtr cs.exts ⋆
    region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
      (224 * (L.extCap - cs.exts.length)) ⋆
    CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
    region (L.fieldsPtr + BitVec.ofNat 64 (96 * (cs.fields.length + fSkip)))
      (96 * (L.fieldCap - (cs.fields.length + fSkip))) ⋆
    CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆
    region (L.argsPtr + BitVec.ofNat 64 (144 * (cs.args.length + aSkip)))
      (144 * (L.argCap - (cs.args.length + aSkip)))
  refine ⟨F, ?_, fun ar' R' m' hm' => ?_⟩
  · rcases hRd with hr | ⟨aidx, hlt, hp, ha⟩ |
      ⟨fi, aidx, Nx, Dx, P, hlt, ha, _hP, rfl, h0, h8, hq, hcan, hden, hnum⟩
    · have h0 : ((FlintArenaAt L.arenaPtr ar ⋆ F) ⋆
          (fun m0 => CaReads st m0 xPtr x ∧ R m0)) ((mQ.union mT).union mR) :=
        sep_iff.mpr ⟨mQ.union mT, mR, rfl, hdR,
          by have h1 := sep_iff.mpr ⟨mQ, mT, rfl, hdQT, hQm, hT⟩
             dsimp only [F]; framecalc using h1, ⟨hr, hR⟩⟩
      rw [sep_assoc] at h0
      obtain ⟨mA, mB, huB, hdB, hA, hB⟩ := sep_iff.mp h0
      obtain ⟨mF, mR0, huF, hdF, hF, hRd0, hR0⟩ := sep_iff.mp hB
      have hRdB : CaReads st mB xPtr x :=
        CaReads.mono_mem (by rw [← huF]; exact memSub_union_right) hRd0
      exact sep_iff.mpr ⟨mA, mB, huB, hdB, hA, ⟨hRdB, sep_iff.mpr ⟨mF, mR0, huF, hdF, hF, hR0⟩⟩⟩
    · have hAll : (FlintArenaAt L.arenaPtr ar ⋆ (F ⋆ R)) ((mQ.union mT).union mR) := by
        have h0 := sep_iff.mpr ⟨mQ.union mT, mR, rfl, hdR,
          sep_iff.mpr ⟨mQ, mT, rfl, hdQT, hQm, hT⟩, hR⟩
        dsimp only [F]; framecalc using h0
      obtain ⟨mA, mB, huB, hdB, hA, hB⟩ := sep_iff.mp hAll
      have harg := caArgArrayAt_getElem_reads (i := aidx) hlt
        (by dsimp only [F] at hB; framecalc using hB :
          (CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆ _) mB)
      have hxeq : cs.args[aidx]'hlt = x :=
        Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans ha)
      rw [← hp, hxeq] at harg
      exact sep_iff.mpr ⟨mA, mB, huB, hdB, hA, ⟨harg, hB⟩⟩
    · have h0s : ((FlintArenaAt L.arenaPtr ar ⋆ F) ⋆ Eq mR) ((mQ.union mT).union mR) :=
        sep_iff.mpr ⟨mQ.union mT, mR, rfl, hdR,
          by have h1 := sep_iff.mpr ⟨mQ, mT, rfl, hdQT, hQm, hT⟩
             dsimp only [F]; framecalc using h1, rfl⟩
      rw [sep_assoc] at h0s
      obtain ⟨mA, mB, huB, hdB, hA, hB⟩ := sep_iff.mp h0s
      obtain ⟨mF, mR0, huF, hdF, hF, hmr⟩ := sep_iff.mp hB; subst mR0
      obtain ⟨hsubArg, _⟩ := caArgArrayAt_extract_snap (i := aidx) hlt
        (by dsimp only [F] at hF; framecalc using hF :
          (CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆ _) mF)
      have hdArg : (cs.argSnap aidx).inter mR = ∅ := by
        rw [inter_eq]; ext k; simp only [getElem?_inter]
        by_cases hmR : k ∈ mR
        · have hna : (cs.argSnap aidx)[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hmA => by
            obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
              (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hmA)
            have hf : mF[k]? = some v := hsubArg k v hv
            exact (eq_empty_iff_forall_not_mem.mp hdF k) (by
              rw [inter_eq, mem_inter_iff]
              exact ⟨Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hf]; rfl), hmR⟩)
          simp only [hmR, ↓reduceIte, hna, getElem?_empty]
        · simp only [hmR, ↓reduceIte, getElem?_empty]
      have hsubAR : memSub ((cs.argSnap aidx).union mR) mB := by
        rw [← huF]; intro k v hk; simp only [union_eq, getElem?_union] at hk ⊢
        cases hr : mR[k]? with
        | some w => rw [hr] at hk; exact hk
        | none => rw [hr] at hk; dsimp only [Option.or] at hk ⊢; exact hsubArg k v hk
      have hsubR : memSub mR mB := by rw [← huF]; exact memSub_union_right
      have ha104 : xPtr + 64#64 + 40#64 = xPtr + 104#64 := by rw [BitVec.add_assoc]; rfl
      obtain ⟨qn, qd, hqn, hqd⟩ := hq
      have hRdB : CaReads st mB xPtr (.mpolyQ fi P ⟨P.nvars, [⟨1, List.replicate P.nvars 0⟩]⟩) :=
        ⟨loadVal_of_memSub hsubR h0, loadVal_of_memSub hsubR h8,
         ⟨qn, qd, loadVal_of_memSub hsubR hqn, loadVal_of_memSub hsubR hqd⟩,
         hcan, FmpzMpolyReads.mono_mem hsubAR (hnum hdArg),
         by rw [ha104]; exact FmpzMpolyReads.mono_mem hsubR hden⟩
      exact sep_iff.mpr ⟨mA, mB, huB, hdB, hA, ⟨hRdB, sep_iff.mpr ⟨mF, mR, huF, hdF, hF, hR⟩⟩⟩
  · dsimp only [F] at hm'
    have hq' := caQqbarCtxPtrs_pack (qctx := L.qctxPtr) (poly := L.polyPtr) (arb := L.arbPtr)
      (pool := L.poolPtr) (arena := L.arenaPtr) (scr := L.scrPtr) (cap := L.scrCap)
      h1 h2 h3 (by framecalc using hm' : (cell64 L.qctxPtr L.polyPtr ⋆
        cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆ cell64 L.polyPtr L.poolPtr ⋆
        cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆ cell64 L.arbPtr L.poolPtr ⋆
        cell64 (L.arbPtr + 8#64) L.scrPtr ⋆ cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
        BiPool.At L.poolPtr st ⋆ FlintArenaAt L.arenaPtr ar' ⋆ region L.scrPtr L.scrCap ⋆ _) m')
    exact caCtxCoreAt_pack hwf hfs has (by framecalc using hq')

theorem caCtxFullAt_split_arena_read {L : CaCtxLayout} {ctxPtr xPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {x : CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ CaReadPre L st cs xPtr x R) m) :
    ∃ F : Mem 64 → Prop,
      (FlintArenaAt L.arenaPtr ar ⋆ (fun mR => CaReads st mR xPtr x ∧ (F ⋆ R) mR)) m ∧
      ∀ (ar' : ArenaState) (R' : Mem 64 → Prop) (m' : Mem 64),
        (FlintArenaAt L.arenaPtr ar' ⋆ F ⋆ R') m' → (CaCtxFullAt L ctxPtr st ar' cs ⋆ R') m' := by
  obtain ⟨F, hSp, hRe⟩ := caCtxCoreAt_split_arena_read (fSkip := 0) (aSkip := 0)
    (sep_mono (P' := CaCtxCoreAt L ctxPtr st ar cs 0 0) (fun _ h => caCtxFullAt_to_core00 h) hm)
  exact ⟨F, hSp, fun ar' R' m' hm' =>
    sep_mono (P' := CaCtxFullAt L ctxPtr st ar' cs) (fun _ h => caCtxCoreAt_00_to_full h)
      (hRe ar' R' m' hm')⟩

theorem caCtxFullAt_split_pool_read2 {L : CaCtxLayout} {ctxPtr aPtr bPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {xa xb : CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ CaReadPairPre L st cs aPtr bPtr xa xb R) m) :
    ∃ F : PoolState → Mem 64 → Prop,
      (BiPool.At L.poolPtr st ⋆
        (fun mR => CaReads st mR aPtr xa ∧ CaReads st mR bPtr xb ∧ (F st ⋆ R) mR)) m := by
  obtain ⟨mCtx, mR, rfl, hdR, hCtx, hRa, hRb, hR⟩ := sep_iff.mp hm
  have hmCtx : (CaCtxFullAt L ctxPtr st ar cs ⋆ emp) mCtx := by framecalc using hCtx
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hmCtx
  obtain ⟨mQ, mT, rfl, hdQT, ⟨_, _, _, hQm⟩, hT⟩ := sep_iff.mp
    (by framecalc using hu :
      (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
       (cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
        cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
        cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
        cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
        cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
        cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
        cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
        cell64 (ctxPtr + 72#64) L.argsPtr ⋆
        cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
        cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
        cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
        cell64 (ctxPtr + 112#64) cs.trigForm ⋆
        CaExtArrayAt st L.extsPtr cs.exts ⋆
        region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
          (224 * (L.extCap - cs.exts.length)) ⋆
        CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
        region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
          (96 * (L.fieldCap - cs.fields.length)) ⋆
        CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆
        region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
          (144 * (L.argCap - cs.args.length)))) mCtx)
  let F : PoolState → Mem 64 → Prop := fun s =>
    cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
    cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
    cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
    cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
    FlintArenaAt L.arenaPtr ar ⋆ region L.scrPtr L.scrCap ⋆
    cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
    cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
    cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
    cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
    cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
    cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
    cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
    cell64 (ctxPtr + 72#64) L.argsPtr ⋆
    cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
    cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
    cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
    cell64 (ctxPtr + 112#64) cs.trigForm ⋆
    CaExtArrayAt s L.extsPtr cs.exts ⋆
    region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
      (224 * (L.extCap - cs.exts.length)) ⋆
    CaFieldArrayAt s L.fieldsPtr cs.fields ⋆
    region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
      (96 * (L.fieldCap - cs.fields.length)) ⋆
    CaArgArrayAt s L.argsPtr cs.args cs.argSnap ⋆
    region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
      (144 * (L.argCap - cs.args.length))
  refine ⟨F, ?_⟩
  have h0 : ((BiPool.At L.poolPtr st ⋆ F st) ⋆
      CaReadPairPre L st cs aPtr bPtr xa xb R) ((mQ.union mT).union mR) :=
    sep_iff.mpr ⟨mQ.union mT, mR, rfl, hdR,
      by have h1 := sep_iff.mpr ⟨mQ, mT, rfl, hdQT, hQm, hT⟩
         dsimp only [F]; framecalc using h1, ⟨hRa, hRb, hR⟩⟩
  rw [sep_assoc] at h0
  obtain ⟨mP, mB, huB, hdB, hP, hB⟩ := sep_iff.mp h0
  obtain ⟨mF, mR0, huF, hdF, hF, hRa0, hRb0, hR0⟩ := sep_iff.mp hB
  have hmk : ∀ (p : BitVec 64) (x : CaElemRef), CaReadable L st cs mR0 p x →
      CaReads st mB p x := by
    intro p x hr
    rcases hr with hr1 | ⟨aidx, hlt, hp, ha⟩ |
      ⟨fi, aidx, Nx, Dx, P, hlt, ha, _hP, rfl, h0, h8, hq, hcan, hden, hnum⟩
    · exact CaReads.mono_mem (by rw [← huF]; exact memSub_union_right) hr1
    · have harg := caArgArrayAt_getElem_reads (i := aidx) hlt
        (by dsimp only [F] at hF; framecalc using hF :
          (CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆ _) mF)
      have hxeq : cs.args[aidx]'hlt = x :=
        Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans ha)
      rw [← hp, hxeq] at harg
      exact CaReads.mono_mem (by rw [← huF]; exact memSub_union_left hdF) harg
    · obtain ⟨hsubArg, _⟩ := caArgArrayAt_extract_snap (i := aidx) hlt
        (by dsimp only [F] at hF; framecalc using hF :
          (CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆ _) mF)
      have hdArg : (cs.argSnap aidx).inter mR0 = ∅ := by
        rw [inter_eq]; ext k; simp only [getElem?_inter]
        by_cases hmR : k ∈ mR0
        · have hna : (cs.argSnap aidx)[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hmA => by
            obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
              (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hmA)
            have hf : mF[k]? = some v := hsubArg k v hv
            exact (eq_empty_iff_forall_not_mem.mp hdF k) (by
              rw [inter_eq, mem_inter_iff]
              exact ⟨Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hf]; rfl), hmR⟩)
          simp only [hmR, ↓reduceIte, hna, getElem?_empty]
        · simp only [hmR, ↓reduceIte, getElem?_empty]
      have hsubAR : memSub ((cs.argSnap aidx).union mR0) mB := by
        rw [← huF]; intro k v hk; simp only [union_eq, getElem?_union] at hk ⊢
        cases hr : mR0[k]? with
        | some w => rw [hr] at hk; exact hk
        | none => rw [hr] at hk; dsimp only [Option.or] at hk ⊢; exact hsubArg k v hk
      have hsubR : memSub mR0 mB := by rw [← huF]; exact memSub_union_right
      have ha104 : p + 64#64 + 40#64 = p + 104#64 := by rw [BitVec.add_assoc]; rfl
      obtain ⟨qn, qd, hqn, hqd⟩ := hq
      exact ⟨loadVal_of_memSub hsubR h0, loadVal_of_memSub hsubR h8,
        ⟨qn, qd, loadVal_of_memSub hsubR hqn, loadVal_of_memSub hsubR hqd⟩,
        hcan, FmpzMpolyReads.mono_mem hsubAR (hnum hdArg),
        by rw [ha104]; exact FmpzMpolyReads.mono_mem hsubR hden⟩
  exact sep_iff.mpr ⟨mP, mB, huB, hdB, hP,
    ⟨hmk aPtr xa hRa0, hmk bPtr xb hRb0, sep_iff.mpr ⟨mF, mR0, huF, hdF, hF, hR0⟩⟩⟩

private def caReadFrame (L : CaCtxLayout) (st : PoolState) (cs : CaCtxState)
    (src : BitVec 64) (x : CaElemRef) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  fun mR => CaReadable L st cs mR src x ∧ R mR

private theorem caInitAt_rat0_unpack4 {st : PoolState} {p : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (CaInitAt st p ⋆ R) m) :
    ∃ qn qd : BitVec 64,
      (cell64 p 0#64 ⋆ (cell64 (p + 8#64) 0#64 ⋆ (cell64 (p + 16#64) qn ⋆
       (cell64 (p + 24#64) qd ⋆ (region (p + 32#64) 112 ⋆ R))))) m := by
  have hm1 := sep_mono (P' := CaFullAt st p (.rat 0)) (fun _ h => caInitAt_to_rat0 h) hm
  dsimp only [CaFullAt] at hm1
  obtain ⟨mQ, mRest, rfl, hd, ⟨qn, qd, hq, _, _⟩, hRest⟩ := sep_iff.mp
    (by framecalc using hm1 :
      (BigRat.AtRat st (p + 16#64) 0 ⋆
        (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ region (p + 32#64) 112 ⋆ R)) m)
  rw [show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at hq
  have h0 := sep_iff.mpr ⟨mQ, mRest, rfl, hd, hq, hRest⟩
  exact ⟨qn, qd, by framecalc using h0⟩

private theorem caInitAt_nf_unpack4 {st : PoolState} {p : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (CaInitAt st p ⋆ R) m) :
    ∃ qn qd : BitVec 64,
      (cell64 p 0#64 ⋆ (cell64 (p + 8#64) 0#64 ⋆ (cell64 (p + 16#64) qn ⋆
       (cell64 (p + 24#64) qd ⋆ (FmpqPolySlot (p + 32#64) ⋆ region (p + 64#64) 80 ⋆ R))))) m := by
  have hm1 := sep_mono (P' := cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ BigRat.Slot (p + 16#64) ⋆
      FmpqPolySlot (p + 32#64) ⋆ region (p + 64#64) 80)
    (fun _ h => caInitAt_to_nf_parts h) hm
  obtain ⟨mQ, mRest, rfl, hd, ⟨qn, qd, hq⟩, hRest⟩ := sep_iff.mp
    (by framecalc using hm1 :
      (BigRat.Slot (p + 16#64) ⋆
        (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ FmpqPolySlot (p + 32#64) ⋆
         region (p + 64#64) 80 ⋆ R)) m)
  rw [show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at hq
  have h0 := sep_iff.mpr ⟨mQ, mRest, rfl, hd, hq, hRest⟩
  exact ⟨qn, qd, by framecalc using h0⟩

private theorem caInitAt_mq_unpack4 {st : PoolState} {p : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (CaInitAt st p ⋆ R) m) :
    ∃ qn qd : BitVec 64,
      (cell64 p 0#64 ⋆ (cell64 (p + 8#64) 0#64 ⋆ (cell64 (p + 16#64) qn ⋆
       (cell64 (p + 24#64) qd ⋆ (region (p + 32#64) 32 ⋆ FmpzMpolyQSlot (p + 64#64) ⋆ R))))) m := by
  have hm1 := sep_mono (P' := cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ BigRat.Slot (p + 16#64) ⋆
      region (p + 32#64) 32 ⋆ FmpzMpolyQSlot (p + 64#64))
    (fun _ h => caInitAt_to_mpolyQ_parts h) hm
  obtain ⟨mQ, mRest, rfl, hd, ⟨qn, qd, hq⟩, hRest⟩ := sep_iff.mp
    (by framecalc using hm1 :
      (BigRat.Slot (p + 16#64) ⋆
        (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ region (p + 32#64) 32 ⋆
         FmpzMpolyQSlot (p + 64#64) ⋆ R)) m)
  rw [show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at hq
  have h0 := sep_iff.mpr ⟨mQ, mRest, rfl, hd, hq, hRest⟩
  exact ⟨qn, qd, by framecalc using h0⟩

private theorem ca_store4_hdr {p w0 w1 w2 w3 v0 v1 v2 v3 : BitVec 64} {F : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (cell64 p w0 ⋆ (cell64 (p + 8#64) w1 ⋆ (cell64 (p + 16#64) w2 ⋆
      (cell64 (p + 24#64) w3 ⋆ F)))) m) :
    let m1 := storeMem m i64 p v0
    let m2 := storeMem m1 i64 (p + 8#64) v1
    let m3 := storeMem m2 i64 (p + 16#64) v2
    let m4 := storeMem m3 i64 (p + 24#64) v3
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧
    storeOk m2 i64 (p + 16#64) ∧ storeOk m3 i64 (p + 24#64) ∧
    (∃ mF : Mem 64, F mF ∧ memSub mF m ∧ memSub mF m1 ∧ memSub mF m2 ∧
      memSub mF m3 ∧ memSub mF m4) ∧
    (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ cell64 (p + 16#64) v2 ⋆
     cell64 (p + 24#64) v3 ⋆ F) m4 := by
  obtain ⟨mA, mF, hu0, hd0, hA, hF⟩ := sep_iff.mp
    (by framecalc using hm :
      ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3) ⋆ F) m)
  obtain ⟨hok0, hst0⟩ := store_cell64 v0
    (by framecalc using hA : (cell64 p w0 ⋆ (cell64 (p + 8#64) w1 ⋆
      cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3)) mA)
  obtain ⟨hok1, hst1⟩ := store_cell64 v1
    (by framecalc using hst0 : (cell64 (p + 8#64) w1 ⋆ (cell64 p v0 ⋆
      cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3)) (storeMem mA i64 p v0))
  obtain ⟨hok2, hst2⟩ := store_cell64 v2
    (by framecalc using hst1 : (cell64 (p + 16#64) w2 ⋆ (cell64 p v0 ⋆
      cell64 (p + 8#64) v1 ⋆ cell64 (p + 24#64) w3))
      (storeMem (storeMem mA i64 p v0) i64 (p + 8#64) v1))
  obtain ⟨hok3, hst3⟩ := store_cell64 v3
    (by framecalc using hst2 : (cell64 (p + 24#64) w3 ⋆ (cell64 p v0 ⋆
      cell64 (p + 8#64) v1 ⋆ cell64 (p + 16#64) v2))
      (storeMem (storeMem (storeMem mA i64 p v0) i64 (p + 8#64) v1) i64 (p + 16#64) v2))
  have hEq0 : (Eq mA ⋆ Eq mF) m := sep_iff.mpr ⟨mA, mF, hu0, hd0, rfl, rfl⟩
  have hEq1 := storeMem_frame hEq0 hok0 v0
  have hEq2 := storeMem_frame hEq1 hok1 v1
  have hEq3 := storeMem_frame hEq2 hok2 v2
  have hEq4 := storeMem_frame hEq3 hok3 v3
  have hsubEq : ∀ {mX M : Mem 64}, (Eq mX ⋆ Eq mF) M → memSub mF M := fun h => by
    obtain ⟨_, m2, hu, _, _, rfl⟩ := sep_iff.mp h
    rw [← hu]; exact memSub_union_right
  refine ⟨storeOk_frame hEq0 hok0, storeOk_frame hEq1 hok1, storeOk_frame hEq2 hok2,
    storeOk_frame hEq3 hok3,
    ⟨mF, hF, hsubEq hEq0, hsubEq hEq1, hsubEq hEq2, hsubEq hEq3, hsubEq hEq4⟩, ?_⟩
  obtain ⟨m1, m2, hu4, hd4, rfl, rfl⟩ := sep_iff.mp hEq4
  have hTot := sep_iff.mpr ⟨_, mF, hu4, hd4, hst3, hF⟩
  framecalc using hTot

theorem ca_nf_slot_to_fullSlot {dst fi : BitVec 64} {m : Mem 64}
    (hS : (cell64 dst fi ⋆ cell64 (dst + 8#64) 0#64 ⋆ BigRat.Slot (dst + 16#64) ⋆
      FmpqPolySlot (dst + 32#64) ⋆ region (dst + 64#64) 80) m) : CaFullSlot dst m := by
  obtain ⟨mQp, mRestS, rfl, hdQ, ⟨alloc, cPtr, hd, n, ws, _, _, _, hQp⟩, hRestS⟩ := sep_iff.mp
    (by framecalc using hS : (FmpqPolySlot (dst + 32#64) ⋆ _) m)
  obtain ⟨D, hBuf⟩ := withDom_intro (R := cell64 (dst + 32#64) cPtr ⋆
    cell64 (dst + 32#64 + 8#64) hd ⋆ cell64 (dst + 32#64 + 16#64) (BitVec.ofNat 64 n) ⋆
    cell64 (dst + 32#64 + 24#64) (BitVec.ofNat 64 alloc))
    (by framecalc using hQp : (array64 cPtr ws ⋆ _) mQp)
  have hBufD := withDom_toMemDom hBuf
  have hS' : (cell64 dst fi ⋆ cell64 (dst + 8#64) 0#64 ⋆ BigRat.Slot (dst + 16#64) ⋆
      cell64 (dst + 32#64) cPtr ⋆ cell64 (dst + 32#64 + 8#64) hd ⋆
      cell64 (dst + 32#64 + 16#64) (BitVec.ofNat 64 n) ⋆
      cell64 (dst + 32#64 + 24#64) (BitVec.ofNat 64 alloc) ⋆
      region (dst + 64#64) 80 ⋆ MemDom D) (mQp.union mRestS) := by
    have h0 := sep_iff.mpr ⟨mQp, mRestS, rfl, hdQ, hBufD, hRestS⟩; framecalc using h0
  have r0 := sep_mono (P' := region dst 8) (fun _ h => cell64_to_region h)
    (by framecalc using hS' : (cell64 dst fi ⋆ _) (mQp.union mRestS))
  have r1 := sep_mono (P' := region (dst + 8#64) 8) (fun _ h => cell64_to_region h)
    (by framecalc using r0 : (cell64 (dst + 8#64) 0#64 ⋆ _) (mQp.union mRestS))
  have r2 := sep_mono (P' := region (dst + 16#64) 16) (fun _ h => bigRatSlot_to_region16 h)
    (by framecalc using r1 : (BigRat.Slot (dst + 16#64) ⋆ _) (mQp.union mRestS))
  have r3 := sep_mono (P' := region (dst + 32#64) 8) (fun _ h => cell64_to_region h)
    (by framecalc using r2 : (cell64 (dst + 32#64) cPtr ⋆ _) (mQp.union mRestS))
  have r4 := sep_mono (P' := region (dst + 32#64 + 8#64) 8) (fun _ h => cell64_to_region h)
    (by framecalc using r3 : (cell64 (dst + 32#64 + 8#64) hd ⋆ _) (mQp.union mRestS))
  have r5 := sep_mono (P' := region (dst + 32#64 + 16#64) 8) (fun _ h => cell64_to_region h)
    (by framecalc using r4 :
      (cell64 (dst + 32#64 + 16#64) (BitVec.ofNat 64 n) ⋆ _) (mQp.union mRestS))
  have r6 := sep_mono (P' := region (dst + 32#64 + 24#64) 8) (fun _ h => cell64_to_region h)
    (by framecalc using r5 :
      (cell64 (dst + 32#64 + 24#64) (BitVec.ofNat 64 alloc) ⋆ _) (mQp.union mRestS))
  have rm1 := region_merge_step (p := dst) (a := 8) (b := 8) (by decide)
    (by framecalc using r6 : (region dst 8 ⋆ region (dst + 8#64) 8 ⋆ _) (mQp.union mRestS))
  have rm2 := region_merge_step (p := dst) (a := 16) (b := 16) (by decide)
    (by framecalc using rm1 : (region dst 16 ⋆ region (dst + 16#64) 16 ⋆ _) (mQp.union mRestS))
  have rm3 := region_merge_step (p := dst + 32#64) (a := 8) (b := 8) (by decide)
    (by framecalc using rm2 :
      (region (dst + 32#64) 8 ⋆ region (dst + 32#64 + 8#64) 8 ⋆ _) (mQp.union mRestS))
  have rm4 := region_merge_step (p := dst + 48#64) (a := 8) (b := 8) (by decide)
    (by rw [show dst + 32#64 + 16#64 = dst + 48#64 by rw [BitVec.add_assoc]; rfl,
            show dst + 32#64 + 24#64 = dst + 48#64 + 8#64 by
              rw [BitVec.add_assoc, BitVec.add_assoc]; rfl] at rm3
        framecalc using rm3 :
          (region (dst + 48#64) 8 ⋆ region (dst + 48#64 + 8#64) 8 ⋆ _) (mQp.union mRestS))
  have rm5 := region_merge_step (p := dst + 32#64) (a := 16) (b := 16) (by decide)
    (by rw [show dst + 48#64 = dst + 32#64 + 16#64 by rw [BitVec.add_assoc]; rfl] at rm4
        framecalc using rm4 :
          (region (dst + 32#64) 16 ⋆ region (dst + 32#64 + 16#64) 16 ⋆ _) (mQp.union mRestS))
  have rm6 := region_merge_step (p := dst) (a := 32) (b := 32) (by decide)
    (by framecalc using rm5 : (region dst 32 ⋆ region (dst + 32#64) 32 ⋆ _) (mQp.union mRestS))
  have rm7 := region_merge_step (p := dst) (a := 64) (b := 80) (by decide)
    (by framecalc using rm6 : (region dst 64 ⋆ region (dst + 64#64) 80 ⋆ _) (mQp.union mRestS))
  exact ⟨D, by unfold CaHdrSlot; framecalc using rm7⟩

theorem ca_mq_slot_to_fullSlot {dst fi : BitVec 64} {m : Mem 64}
    (hS : (cell64 dst fi ⋆ cell64 (dst + 8#64) 0#64 ⋆ BigRat.Slot (dst + 16#64) ⋆
      region (dst + 32#64) 32 ⋆ FmpzMpolyQSlot (dst + 64#64)) m) : CaFullSlot dst m := by
  have h40 : ∀ q : BitVec 64, ∀ m0 : Mem 64, FmpzMpolySlot q m0 →
      ∃ D : BitVec 64 → Prop, (region q 40 ⋆ MemDom D) m0 := by
    intro q m0 ⟨alloc, cPtr, ePtr, nv, n, ws, es, _, _, _, _, h5⟩
    obtain ⟨D, hD0⟩ := withDom_intro (R := cell64 q cPtr ⋆ cell64 (q + 8#64) ePtr ⋆
        cell64 (q + 16#64) (BitVec.ofNat 64 n) ⋆ cell64 (q + 24#64) (BitVec.ofNat 64 alloc) ⋆
        cell64 (q + 32#64) nv)
      (by framecalc using h5 : ((array64 cPtr ws ⋆ array (t := i32) ePtr es) ⋆ _) m0)
    have hDD := withDom_toMemDom hD0
    have s0 := sep_mono (P' := region q 8) (fun _ h => cell64_to_region h)
      (by framecalc using hDD : (cell64 q cPtr ⋆ _) m0)
    have s1 := sep_mono (P' := region (q + 8#64) 8) (fun _ h => cell64_to_region h)
      (by framecalc using s0 : (cell64 (q + 8#64) ePtr ⋆ _) m0)
    have s2 := sep_mono (P' := region (q + 16#64) 8) (fun _ h => cell64_to_region h)
      (by framecalc using s1 : (cell64 (q + 16#64) (BitVec.ofNat 64 n) ⋆ _) m0)
    have s3 := sep_mono (P' := region (q + 24#64) 8) (fun _ h => cell64_to_region h)
      (by framecalc using s2 : (cell64 (q + 24#64) (BitVec.ofNat 64 alloc) ⋆ _) m0)
    have s4 := sep_mono (P' := region (q + 32#64) 8) (fun _ h => cell64_to_region h)
      (by framecalc using s3 : (cell64 (q + 32#64) nv ⋆ _) m0)
    have u1 := region_merge_step (p := q) (a := 8) (b := 8) (by decide)
      (by framecalc using s4 : (region q 8 ⋆ region (q + 8#64) 8 ⋆ _) m0)
    have u2 := region_merge_step (p := q) (a := 16) (b := 8) (by decide)
      (by framecalc using u1 : (region q 16 ⋆ region (q + 16#64) 8 ⋆ _) m0)
    have u3 := region_merge_step (p := q) (a := 24) (b := 8) (by decide)
      (by framecalc using u2 : (region q 24 ⋆ region (q + 24#64) 8 ⋆ _) m0)
    have u4 := region_merge_step (p := q) (a := 32) (b := 8) (by decide)
      (by framecalc using u3 : (region q 32 ⋆ region (q + 32#64) 8 ⋆ _) m0)
    exact ⟨D, by framecalc using u4⟩
  obtain ⟨mQ, mRest, rfl, hd, hQ, hRest⟩ := sep_iff.mp
    (by framecalc using hS : (FmpzMpolyQSlot (dst + 64#64) ⋆ _) m)
  obtain ⟨mN, mD, rfl, hdND, hN, hD⟩ := sep_iff.mp hQ
  obtain ⟨Dn, hNn⟩ := h40 (dst + 64#64) mN hN
  obtain ⟨Dd, hDd⟩ := h40 (dst + 64#64 + 40#64) mD hD
  have hAll : (cell64 dst fi ⋆ cell64 (dst + 8#64) 0#64 ⋆ BigRat.Slot (dst + 16#64) ⋆
      region (dst + 32#64) 32 ⋆ region (dst + 64#64) 40 ⋆ region (dst + 64#64 + 40#64) 40 ⋆
      MemDom Dn ⋆ MemDom Dd) ((mN.union mD).union mRest) := by
    have hND' : ((region (dst + 64#64) 40 ⋆ MemDom Dn) ⋆
        (region (dst + 64#64 + 40#64) 40 ⋆ MemDom Dd)) (mN.union mD) :=
      sep_iff.mpr ⟨mN, mD, rfl, hdND, hNn, hDd⟩
    have h0 := sep_iff.mpr ⟨mN.union mD, mRest, rfl, hd, hND', hRest⟩; framecalc using h0
  have r0 := sep_mono (P' := region dst 8) (fun _ h => cell64_to_region h)
    (by framecalc using hAll : (cell64 dst fi ⋆ _) ((mN.union mD).union mRest))
  have r1 := sep_mono (P' := region (dst + 8#64) 8) (fun _ h => cell64_to_region h)
    (by framecalc using r0 : (cell64 (dst + 8#64) 0#64 ⋆ _) ((mN.union mD).union mRest))
  have r2 := sep_mono (P' := region (dst + 16#64) 16) (fun _ h => bigRatSlot_to_region16 h)
    (by framecalc using r1 : (BigRat.Slot (dst + 16#64) ⋆ _) ((mN.union mD).union mRest))
  have rD := sep_mono (P' := MemDom (fun k => Dn k ∨ Dd k)) (fun _ h => memDom_sep_merge h)
    (by framecalc using r2 : ((MemDom Dn ⋆ MemDom Dd) ⋆ _) ((mN.union mD).union mRest))
  have rm1 := region_merge_step (p := dst) (a := 8) (b := 8) (by decide)
    (by framecalc using rD : (region dst 8 ⋆ region (dst + 8#64) 8 ⋆ _) ((mN.union mD).union mRest))
  have rm2 := region_merge_step (p := dst) (a := 16) (b := 16) (by decide)
    (by framecalc using rm1 :
      (region dst 16 ⋆ region (dst + 16#64) 16 ⋆ _) ((mN.union mD).union mRest))
  have rm3 := region_merge_step (p := dst) (a := 32) (b := 32) (by decide)
    (by framecalc using rm2 :
      (region dst 32 ⋆ region (dst + 32#64) 32 ⋆ _) ((mN.union mD).union mRest))
  have rm4 := region_merge_step (p := dst + 64#64) (a := 40) (b := 40) (by decide)
    (by framecalc using rm3 :
      (region (dst + 64#64) 40 ⋆ region (dst + 64#64 + 40#64) 40 ⋆ _) ((mN.union mD).union mRest))
  have rm5 := region_merge_step (p := dst) (a := 64) (b := 80) (m := (mN.union mD).union mRest)
    (by decide)
    (by framecalc using rm4 : (region dst 64 ⋆ region (dst + 64#64) 80 ⋆
      MemDom (fun k => Dn k ∨ Dd k)) ((mN.union mD).union mRest))
  exact ⟨fun k => Dn k ∨ Dd k, by simpa only [CaHdrSlot] using rm5⟩

/-! ## 3. `ca_copy_struct_wp` (Fn 3) -/

private def caCopyStructCoreSpec (aSkip : Nat) : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, dstPtr, srcPtr, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (x : CaElemRef)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ CaElemWf cs x ∧
      (CaCtxCoreAt L ctxPtr st ar cs 0 aSkip ⋆ CaUnaryPre L st cs dstPtr srcPtr x R) m ∧
      ∀ (rc : BitVec 64) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 → (CaCtxCoreAt L ctxPtr st ar' cs 0 aSkip ⋆ CaFullAt st dstPtr x ⋆ R) m' →
          Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxCoreAt L ctxPtr st ar' cs 0 aSkip ⋆ CaFullSlot dstPtr ⋆ R) m' →
          Q (0#64, ()) m')

private theorem ca_copy_struct_core_wp (Γ : Env)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hQpSet : Γ.Has "fmpq_poly_set" fmpqPolySetReadsSpec)
    (hMqSet : Γ.Has "fmpz_mpoly_q_set" fmpzMpolyQSetReadsSpec)
    (aSkip : Nat) :
    ∀ xs m Q X, caCopyStructCoreSpec aSkip xs m Q X → Func.wp Γ ca_copy_struct.body xs m Q X := by
  rintro ⟨ctx, dst, src, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, x, R, hst, har, hxwf, hm, hQ⟩
  dsimp only [Func.wp, ca_copy_struct, ca_copy_struct_body]
  fbranch hEq hNe
  · unfold CaUnaryPre at hm; simp only [hEq, ↓reduceIte] at hm
    obtain ⟨mC, mRest, rfl, hd, hC, hRest⟩ := sep_iff.mp hm
    obtain ⟨mS, mR, rfl, hd2, hS, _, hR⟩ := sep_iff.mp hRest
    have hm' : (CaCtxCoreAt L ctx st ar cs 0 aSkip ⋆ CaFullAt st src x ⋆ R)
        (mC.union (mS.union mR)) := by
      have h0 : (CaCtxCoreAt L ctx st ar cs 0 aSkip ⋆ (CaFullAt st src x ⋆ R))
          (mC.union (mS.union mR)) :=
        sep_iff.mpr ⟨mC, mS.union mR, rfl, hd, hC, sep_iff.mpr ⟨mS, mR, rfl, hd2, hS, hR⟩⟩
      rw [← sep_assoc] at h0; exact h0
    wp_unfold
    exact (hQ 1#64 ar (mC.union (mS.union mR)) (Or.inr rfl) har (ArenaState.Extends.refl ar)).1 rfl
      (by simpa only [hEq] using hm')
  · unfold CaUnaryPre at hm; simp only [hNe, ↓reduceIte] at hm
    have hmF : (CaCtxCoreAt L ctx st ar cs 0 aSkip ⋆
        CaFullSlot dst ⋆ caReadFrame L st cs src x R) m := by
      obtain ⟨mC, mRest, rfl, hd, hC, hRest⟩ := sep_iff.mp hm
      obtain ⟨mS, mR, rfl, hd2, hS, hRd, hR⟩ := sep_iff.mp hRest
      have h0 : (CaCtxCoreAt L ctx st ar cs 0 aSkip ⋆
          (CaFullSlot dst ⋆ caReadFrame L st cs src x R)) (mC.union (mS.union mR)) :=
        sep_iff.mpr ⟨mC, mS.union mR, rfl, hd, hC,
          sep_iff.mpr ⟨mS, mR, rfl, hd2, hS, ⟨hRd hNe, hR⟩⟩⟩
      rw [← sep_assoc] at h0; exact h0
    obtain ⟨ar1, har1, hExt1, hmH⟩ := caCtxCoreAt_retire_slot har hmF
    refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
    refine ⟨st, CaCtxCoreAt L ctx st ar1 cs 0 aSkip ⋆ caReadFrame L st cs src x R, hst,
      by framecalc using hmH, fun m1 hm1 => ?_⟩
    dsimp only
    have hctxWf : cs.Wf L := (caCtxCoreAt_unpack (by framecalc using hm1 :
      (CaCtxCoreAt L ctx st ar1 cs 0 aSkip ⋆ _) m1)).1
    have hSrcR : CaReads st m1 src x := by
      obtain ⟨mD, mB, rfl, _, _, hB⟩ := sep_iff.mp hm1
      exact CaReads.mono_mem memSub_union_right (caReadable_to_caReads_core hB)
    cases x with
    | rat q =>
      obtain ⟨w2, w3, hu4⟩ := caInitAt_rat0_unpack4 hm1
      have ⟨_, _, mSub, hsub, qn, qd, hqAt, hqnD, hqdD⟩ := hSrcR
      obtain ⟨hok0, hok1, hok2, hok3, ⟨mP, hFP, hsub0, hsub1, hsub2, hsub3, hsub4⟩, hst4⟩ :=
        ca_store4_hdr (v0 := 0#64) (v1 := 0#64) (v2 := qn) (v3 := qd) hu4
      obtain ⟨_, mF1, huFP, _, _, hF1⟩ := sep_iff.mp hFP
      have hRF1 : CaReads st mF1 src (.rat q) := caReadable_to_caReads_core hF1
      have hsubF : ∀ {mx}, memSub mP mx → memSub mF1 mx := fun hs =>
        memSub_trans (by rw [← huFP]; exact memSub_union_right) hs
      have hldQn : loadVal mF1 i64 (src + 16#64) = some qn := by
        obtain ⟨mSub1, hsub1', qn1, qd1, hqAt1, _, _⟩ := hRF1.2.2
        have h1 : loadVal mF1 i64 (src + 16#64) = some qn1 :=
          loadVal_of_memSub hsub1' (loadVal_cell64 (by framecalc using hqAt1))
        have h2 : loadVal m1 i64 (src + 16#64) = some qn :=
          loadVal_of_memSub hsub (loadVal_cell64 (by framecalc using hqAt))
        have h3 : loadVal m1 i64 (src + 16#64) = some qn1 := loadVal_of_memSub (hsubF hsub0) h1
        exact Option.some.inj (h3.symm.trans h2) ▸ h1
      have hldQd : loadVal mF1 i64 (src + 24#64) = some qd := by
        obtain ⟨mSub1, hsub1', qn1, qd1, hqAt1, _, _⟩ := hRF1.2.2
        have h1 : loadVal mF1 i64 (src + 24#64) = some qd1 := by
          have ha : loadVal mSub1 i64 (src + 16#64 + 8#64) = some qd1 :=
            loadVal_cell64 (by framecalc using hqAt1)
          rw [show src + 16#64 + 8#64 = src + 24#64 by rw [BitVec.add_assoc]; rfl] at ha
          exact loadVal_of_memSub hsub1' ha
        have h2 : loadVal m1 i64 (src + 24#64) = some qd := by
          have ha : loadVal mSub i64 (src + 16#64 + 8#64) = some qd :=
            loadVal_cell64 (by framecalc using hqAt)
          rw [show src + 16#64 + 8#64 = src + 24#64 by rw [BitVec.add_assoc]; rfl] at ha
          exact loadVal_of_memSub hsub ha
        have h3 : loadVal m1 i64 (src + 24#64) = some qd1 := loadVal_of_memSub (hsubF hsub0) h1
        exact Option.some.inj (h3.symm.trans h2) ▸ h1
      obtain ⟨mD, mF, hu4Eq, hd4, hD4, hF4⟩ := sep_iff.mp
        (by framecalc using hst4 :
          ((cell64 dst 0#64 ⋆ cell64 (dst + 8#64) 0#64 ⋆ cell64 (dst + 16#64) qn ⋆
            cell64 (dst + 24#64) qd ⋆ region (dst + 32#64) 112) ⋆
           (CaCtxCoreAt L ctx st ar1 cs 0 aSkip ⋆ caReadFrame L st cs src (.rat q) R))
          (storeMem (storeMem (storeMem (storeMem m1 i64 dst 0#64) i64 (dst + 8#64) 0#64)
            i64 (dst + 16#64) qn) i64 (dst + 24#64) qd))
      have hm4 : (CaCtxCoreAt L ctx st ar1 cs 0 aSkip ⋆ (CaFullAt st dst (.rat q) ⋆ R))
          (mD.union mF) := by
        have hRat : CaFullAt st dst (.rat q) mD := by
          dsimp only [CaFullAt]
          have hq : ((cell64 (dst + 16#64) qn ⋆ cell64 (dst + 16#64 + 8#64) qd) ⋆
              (cell64 dst 0#64 ⋆ cell64 (dst + 8#64) 0#64 ⋆ region (dst + 32#64) 112)) mD := by
            rw [show dst + 16#64 + 8#64 = dst + 24#64 by rw [BitVec.add_assoc]; rfl]
            framecalc using hD4
          have hbr := sep_mono (P' := BigRat.AtRat st (dst + 16#64) q)
            (fun _ h => ⟨qn, qd, h, hqnD, hqdD⟩) hq
          framecalc using hbr
        have hFR := sep_mono (P' := R) (fun _ h => h.2)
          (by framecalc using hF4 : (caReadFrame L st cs src (.rat q) R ⋆
            CaCtxCoreAt L ctx st ar1 cs 0 aSkip) mF)
        have hTot := sep_iff.mpr ⟨mD, mF, rfl, hd4, hRat, hFR⟩; framecalc using hTot
      rw [hu4Eq] at hm4
      have h0lt : 0 < cs.fields.length := (caElemWf_field_lt hctxWf hxwf).1
      have hldFk : loadVal (storeMem (storeMem (storeMem (storeMem m1 i64 dst 0#64)
          i64 (dst + 8#64) 0#64) i64 (dst + 16#64) qn) i64 (dst + 24#64) qd)
          i64 (L.fieldsPtr + 0#64 * 96#64) = some 0#64 := by
        have h0 := caCtxCoreAt_load_field_kind h0lt hm4
        have hqq : cs.fields[0]'h0lt = .qq :=
          Option.some.inj ((List.getElem?_eq_getElem h0lt).symm.trans hctxWf.2.2.2.2.1)
        simpa [hqq, caFieldKindBv] using h0
      wp_unfold
      refine ⟨0#64, loadVal_of_memSub (hsubF hsub0) hRF1.1, hok0,
        0#64, loadVal_of_memSub (hsubF hsub1) hRF1.2.1, hok1,
        qn, loadVal_of_memSub (hsubF hsub2) hldQn, hok2,
        qd, loadVal_of_memSub (hsubF hsub3) hldQd, hok3,
        0#64, loadVal_of_memSub (hsubF hsub4) hRF1.2.1, ?_⟩
      fbranch hbad _h; · exact absurd rfl hbad
      refine ⟨L.fieldsPtr, caCtxCoreAt_load_fields hm4,
        0#64, loadVal_of_memSub (hsubF hsub4) hRF1.1,
        0#64, hldFk, L.polyPtr, caCtxCoreAt_load_poly hm4, L.arenaPtr,
        caCtxCoreAt_load_arena hm4, ?_⟩
      fbranch _h hbad
      · exact (hQ 1#64 ar1 _ (Or.inr rfl) har1 hExt1).1 rfl (by framecalc using hm4)
      · exact absurd rfl hbad
    | special tag =>
      have ⟨⟨fIdx, hldF0⟩, _, ⟨qn, qd, hldQn0, hldQd0⟩⟩ := hSrcR
      obtain ⟨w2, w3, hu4⟩ := caInitAt_rat0_unpack4 hm1
      obtain ⟨hok0, hok1, hok2, hok3, ⟨mP, hFP, hsub0, hsub1, hsub2, hsub3, hsub4⟩, hst4⟩ :=
        ca_store4_hdr (v0 := fIdx) (v1 := BitVec.ofNat 64 tag) (v2 := qn) (v3 := qd) hu4
      obtain ⟨_, mF1, huFP, _, _, hF1⟩ := sep_iff.mp hFP
      have hRF1 : CaReads st mF1 src (.special tag) := caReadable_to_caReads_core hF1
      have hsubF : ∀ {mx}, memSub mP mx → memSub mF1 mx := fun hs =>
        memSub_trans (by rw [← huFP]; exact memSub_union_right) hs
      obtain ⟨⟨fIdx1, hldF1⟩, hldS1, ⟨qn1, qd1, hldQn1, hldQd1⟩⟩ := hRF1
      have hfEq : fIdx1 = fIdx :=
        Option.some.inj ((loadVal_of_memSub (hsubF hsub0) hldF1).symm.trans hldF0)
      have hqnEq : qn1 = qn :=
        Option.some.inj ((loadVal_of_memSub (hsubF hsub0) hldQn1).symm.trans hldQn0)
      have hqdEq : qd1 = qd :=
        Option.some.inj ((loadVal_of_memSub (hsubF hsub0) hldQd1).symm.trans hldQd0)
      subst hfEq; subst hqnEq; subst hqdEq
      have htagNe : BitVec.ofNat 64 tag ≠ 0#64 := by
        intro h0; have := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxwf.2,
          show (0#64 : BitVec 64).toNat = 0 from rfl] at this
        have := hxwf.1; omega
      obtain ⟨mD, mF, hu4Eq, hd4, hD4, hF4⟩ := sep_iff.mp
        (by framecalc using hst4 :
          ((cell64 dst fIdx1 ⋆ cell64 (dst + 8#64) (BitVec.ofNat 64 tag) ⋆
            cell64 (dst + 16#64) qn1 ⋆ cell64 (dst + 24#64) qd1 ⋆ region (dst + 32#64) 112) ⋆
           (CaCtxCoreAt L ctx st ar1 cs 0 aSkip ⋆ caReadFrame L st cs src (.special tag) R))
          (storeMem (storeMem (storeMem (storeMem m1 i64 dst fIdx1)
            i64 (dst + 8#64) (BitVec.ofNat 64 tag)) i64 (dst + 16#64) qn1) i64 (dst + 24#64) qd1))
      have hm4 : (CaCtxCoreAt L ctx st ar1 cs 0 aSkip ⋆ CaFullAt st dst (.special tag) ⋆ R)
          (mD.union mF) := by
        have hSp : CaFullAt st dst (.special tag) mD := by
          refine ⟨fIdx1, ?_⟩
          have r1 := sep_mono (P' := region (dst + 16#64) 8) (fun _ h => cell64_to_region h)
            (by framecalc using hD4 : (cell64 (dst + 16#64) qn1 ⋆ _) mD)
          have r2 := sep_mono (P' := region (dst + 24#64) 8) (fun _ h => cell64_to_region h)
            (by framecalc using r1 : (cell64 (dst + 24#64) qd1 ⋆ _) mD)
          have rm1 := region_merge_step (p := dst + 16#64) (a := 8) (b := 8) (m := mD) (by decide)
            (by rw [show dst + 16#64 + 8#64 = dst + 24#64 by rw [BitVec.add_assoc]; rfl]
                framecalc using r2)
          have rm2 := region_merge_step (p := dst + 16#64) (a := 16) (b := 112) (m := mD)
            (by decide)
            (by rw [show dst + 16#64 + 16#64 = dst + 32#64 by rw [BitVec.add_assoc]; rfl]
                framecalc using rm1)
          framecalc using rm2
        have hFR := sep_mono (P' := R) (fun _ h => h.2)
          (by framecalc using hF4 : (caReadFrame L st cs src (.special tag) R ⋆
            CaCtxCoreAt L ctx st ar1 cs 0 aSkip) mF)
        have hTot := sep_iff.mpr ⟨mD, mF, rfl, hd4, hSp, hFR⟩; framecalc using hTot
      rw [hu4Eq] at hm4
      wp_unfold
      refine ⟨fIdx1, loadVal_of_memSub (hsubF hsub0) hldF1, hok0,
        BitVec.ofNat 64 tag, loadVal_of_memSub (hsubF hsub1) hldS1, hok1,
        qn1, loadVal_of_memSub (hsubF hsub2) hldQn1, hok2,
        qd1, loadVal_of_memSub (hsubF hsub3) hldQd1, hok3,
        BitVec.ofNat 64 tag, loadVal_of_memSub (hsubF hsub4) hldS1, ?_⟩
      fbranch _h hbad
      · exact (hQ 1#64 ar1 _ (Or.inr rfl) har1 hExt1).1 rfl hm4
      · exact absurd hbad htagNe
    | nf fi poly =>
      have ⟨_, _, ⟨qn, qd, hldQn0, hldQd0⟩, _⟩ := hSrcR
      obtain ⟨w2, w3, hu4⟩ := caInitAt_nf_unpack4 hm1
      obtain ⟨hok0, hok1, hok2, hok3, ⟨mP, hFP, hsub0, hsub1, hsub2, hsub3, hsub4⟩, hst4⟩ :=
        ca_store4_hdr (v0 := BitVec.ofNat 64 fi) (v1 := 0#64) (v2 := qn) (v3 := qd) hu4
      obtain ⟨_, mF1, huFP, _, _, hF1⟩ := sep_iff.mp hFP
      have hsubF : ∀ {mx}, memSub mP mx → memSub mF1 mx := fun hs =>
        memSub_trans (by rw [← huFP]; exact memSub_union_right) hs
      have hRF1 : CaReads st mF1 src (.nf fi poly) := caReadable_to_caReads_core hF1
      obtain ⟨hldF1, hldS1, ⟨qn1, qd1, hldQn1, hldQd1⟩, _⟩ := hRF1
      have hqnEq : qn1 = qn :=
        Option.some.inj ((loadVal_of_memSub (hsubF hsub0) hldQn1).symm.trans hldQn0)
      have hqdEq : qd1 = qd :=
        Option.some.inj ((loadVal_of_memSub (hsubF hsub0) hldQd1).symm.trans hldQd0)
      subst hqnEq; subst hqdEq
      obtain ⟨mD, mF, hu4Eq, hd4, hD4, hF4⟩ := sep_iff.mp
        (by framecalc using hst4 :
          ((cell64 dst (BitVec.ofNat 64 fi) ⋆ cell64 (dst + 8#64) 0#64 ⋆
            cell64 (dst + 16#64) qn1 ⋆ cell64 (dst + 24#64) qd1 ⋆
            FmpqPolySlot (dst + 32#64) ⋆ region (dst + 64#64) 80) ⋆
           (CaCtxCoreAt L ctx st ar1 cs 0 aSkip ⋆ caReadFrame L st cs src (.nf fi poly) R))
          (storeMem (storeMem (storeMem (storeMem m1 i64 dst (BitVec.ofNat 64 fi))
            i64 (dst + 8#64) 0#64) i64 (dst + 16#64) qn1) i64 (dst + 24#64) qd1))
      have hfiLt : fi < cs.fields.length := hxwf.1
      have hldFk : loadVal (storeMem (storeMem (storeMem (storeMem m1 i64 dst (BitVec.ofNat 64 fi))
          i64 (dst + 8#64) 0#64) i64 (dst + 16#64) qn1) i64 (dst + 24#64) qd1)
          i64 (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64) = some 1#64 := by
        have h0 := loadVal_of_memSub (hsubF hsub4) (caCtxCoreAt_load_field_kind hfiLt hF1)
        obtain ⟨e, mMod, hget⟩ := hxwf.2.1
        have hnf : cs.fields[fi]'hfiLt = .nf e mMod :=
          Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hget)
        rw [bv64_mul_nat_ofNat 96 fi]; simpa [hnf, caFieldKindBv] using h0
      wp_unfold
      refine ⟨BitVec.ofNat 64 fi, loadVal_of_memSub (hsubF hsub0) hldF1, hok0,
        0#64, loadVal_of_memSub (hsubF hsub1) hldS1, hok1,
        qn1, loadVal_of_memSub (hsubF hsub2) hldQn1, hok2,
        qd1, loadVal_of_memSub (hsubF hsub3) hldQd1, hok3,
        0#64, loadVal_of_memSub (hsubF hsub4) hldS1, ?_⟩
      fbranch hbad _h; · exact absurd rfl hbad
      refine ⟨L.fieldsPtr, loadVal_of_memSub (hsubF hsub4) (caCtxCoreAt_load_fields hF1),
        BitVec.ofNat 64 fi, loadVal_of_memSub (hsubF hsub4) hldF1, 1#64, hldFk,
        L.polyPtr, loadVal_of_memSub (hsubF hsub4) (caCtxCoreAt_load_poly hF1),
        L.arenaPtr, loadVal_of_memSub (hsubF hsub4) (caCtxCoreAt_load_arena hF1), ?_⟩
      fbranch hbad1 _h1; · exact absurd hbad1 (by decide)
      fbranch _h2 hbad2
      · obtain ⟨FA, hSpA, hReA⟩ := caCtxCoreAt_split_arena_read hF4
        have hDbr : (FmpqPolySlot (dst + 32#64) ⋆
            (cell64 dst (BitVec.ofNat 64 fi) ⋆ cell64 (dst + 8#64) 0#64 ⋆
             BigRat.Slot (dst + 16#64) ⋆ region (dst + 64#64) 80)) mD := by
          have hbr : ((cell64 (dst + 16#64) qn1 ⋆ cell64 (dst + 16#64 + 8#64) qd1) ⋆
              (cell64 dst (BitVec.ofNat 64 fi) ⋆ cell64 (dst + 8#64) 0#64 ⋆
               FmpqPolySlot (dst + 32#64) ⋆ region (dst + 64#64) 80)) mD := by
            rw [show dst + 16#64 + 8#64 = dst + 24#64 by rw [BitVec.add_assoc]; rfl]
            framecalc using hD4
          have hbr' := sep_mono (P' := BigRat.Slot (dst + 16#64)) (fun _ h => ⟨qn1, qd1, h⟩) hbr
          framecalc using hbr'
        have hSpA' : (FlintArenaAt L.arenaPtr ar1 ⋆
            sepAnd (fun mR => FmpqPolyReads st mR (src + 32#64) poly) (FA ⋆ R)) mF := by
          have h1 : ((fun mR => CaReads st mR src (.nf fi poly) ∧ (FA ⋆ R) mR) ⋆
              FlintArenaAt L.arenaPtr ar1) mF := by rw [sep_comm]; exact hSpA
          have h2 := sep_mono
            (P' := sepAnd (fun mR => FmpqPolyReads st mR (src + 32#64) poly) (FA ⋆ R))
            (fun _ h => ⟨h.1.2.2.2, h.2⟩) h1
          rw [sep_comm] at h2; exact h2
        have hTot := sep_iff.mpr ⟨mD, mF, hu4Eq, hd4, hDbr, hSpA'⟩
        have hPre := sepAnd_merge_right (fun hsub h => FmpqPolyReads.mono_mem hsub h)
          (by framecalc using hTot :
            ((FlintArenaAt L.arenaPtr ar1 ⋆ FmpqPolySlot (dst + 32#64)) ⋆
             (sepAnd (fun mR => FmpqPolyReads st mR (src + 32#64) poly) (FA ⋆ R) ⋆
              (cell64 dst (BitVec.ofNat 64 fi) ⋆ cell64 (dst + 8#64) 0#64 ⋆
               BigRat.Slot (dst + 16#64) ⋆ region (dst + 64#64) 80)))
            (storeMem (storeMem (storeMem (storeMem m1 i64 dst (BitVec.ofNat 64 fi))
              i64 (dst + 8#64) 0#64) i64 (dst + 16#64) qn1) i64 (dst + 24#64) qd1))
        refine wp_call_spec hQpSet ?_; dsimp only [vals, Arg.val]
        refine ⟨st, ar1, poly, (FA ⋆ R) ⋆ (cell64 dst (BitVec.ofNat 64 fi) ⋆
          cell64 (dst + 8#64) 0#64 ⋆ BigRat.Slot (dst + 16#64) ⋆ region (dst + 64#64) 80),
          hst, har1, hPre, fun rc ar2 m2 hrc har2 hExt2 => ?_⟩
        dsimp only; refine ⟨fun h1 hm2 => ?_, fun h0 hm2 => ?_⟩
        · subst h1; wp_unfold
          have hCtx2 := hReA ar2 (CaFullAt st dst (.nf fi poly) ⋆ R) m2
            (by dsimp only [CaFullAt]; framecalc using hm2)
          exact (hQ 1#64 ar2 m2 (Or.inr rfl) har2 (ArenaState.Extends.trans hExt1 hExt2)).1 rfl
            (by framecalc using hCtx2)
        · subst h0; wp_unfold
          have hSl := sep_mono (P' := CaFullSlot dst) (fun _ h => ca_nf_slot_to_fullSlot h)
            (by framecalc using hm2 :
              ((cell64 dst (BitVec.ofNat 64 fi) ⋆ cell64 (dst + 8#64) 0#64 ⋆
                BigRat.Slot (dst + 16#64) ⋆ FmpqPolySlot (dst + 32#64) ⋆
                region (dst + 64#64) 80) ⋆
               (FlintArenaAt L.arenaPtr ar2 ⋆ FA ⋆ R)) m2)
          have hCtx2 := hReA ar2 (CaFullSlot dst ⋆ R) m2 (by framecalc using hSl)
          exact (hQ 0#64 ar2 m2 (Or.inl rfl) har2 (ArenaState.Extends.trans hExt1 hExt2)).2 rfl
            (by framecalc using hCtx2)
      · exact absurd rfl hbad2
    | mpolyQ fi num den =>
      have ⟨_, _, ⟨qn, qd, hldQn0, hldQd0⟩, _⟩ := hSrcR
      obtain ⟨w2, w3, hu4⟩ := caInitAt_mq_unpack4 hm1
      obtain ⟨hok0, hok1, hok2, hok3, ⟨mP, hFP, hsub0, hsub1, hsub2, hsub3, hsub4⟩, hst4⟩ :=
        ca_store4_hdr (v0 := BitVec.ofNat 64 fi) (v1 := 0#64) (v2 := qn) (v3 := qd) hu4
      obtain ⟨_, mF1, huFP, _, _, hF1⟩ := sep_iff.mp hFP
      have hsubF : ∀ {mx}, memSub mP mx → memSub mF1 mx := fun hs =>
        memSub_trans (by rw [← huFP]; exact memSub_union_right) hs
      have hRF1 : CaReads st mF1 src (.mpolyQ fi num den) := caReadable_to_caReads_core hF1
      obtain ⟨hldF1, hldS1, ⟨qn1, qd1, hldQn1, hldQd1⟩, _⟩ := hRF1
      have hqnEq : qn1 = qn :=
        Option.some.inj ((loadVal_of_memSub (hsubF hsub0) hldQn1).symm.trans hldQn0)
      have hqdEq : qd1 = qd :=
        Option.some.inj ((loadVal_of_memSub (hsubF hsub0) hldQd1).symm.trans hldQd0)
      subst hqnEq; subst hqdEq
      obtain ⟨mD, mF, hu4Eq, hd4, hD4, hF4⟩ := sep_iff.mp
        (by framecalc using hst4 :
          ((cell64 dst (BitVec.ofNat 64 fi) ⋆ cell64 (dst + 8#64) 0#64 ⋆
            cell64 (dst + 16#64) qn1 ⋆ cell64 (dst + 24#64) qd1 ⋆
            region (dst + 32#64) 32 ⋆ FmpzMpolyQSlot (dst + 64#64)) ⋆
           (CaCtxCoreAt L ctx st ar1 cs 0 aSkip ⋆ caReadFrame L st cs src (.mpolyQ fi num den) R))
          (storeMem (storeMem (storeMem (storeMem m1 i64 dst (BitVec.ofNat 64 fi))
            i64 (dst + 8#64) 0#64) i64 (dst + 16#64) qn1) i64 (dst + 24#64) qd1))
      have hfiLt : fi < cs.fields.length := (caElemWf_field_lt hctxWf hxwf).1
      have hldFk : loadVal (storeMem (storeMem (storeMem (storeMem m1 i64 dst (BitVec.ofNat 64 fi))
          i64 (dst + 8#64) 0#64) i64 (dst + 16#64) qn1) i64 (dst + 24#64) qd1)
          i64 (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64) = some 2#64 := by
        have h0 := loadVal_of_memSub (hsubF hsub4) (caCtxCoreAt_load_field_kind hfiLt hF1)
        obtain ⟨es, id, iv, sc, vp, hget, _⟩ := hxwf
        have hmp : cs.fields[fi]'hfiLt = .mpoly es id iv sc vp :=
          Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hget)
        rw [bv64_mul_nat_ofNat 96 fi]; simpa [hmp, caFieldKindBv] using h0
      wp_unfold
      refine ⟨BitVec.ofNat 64 fi, loadVal_of_memSub (hsubF hsub0) hldF1, hok0,
        0#64, loadVal_of_memSub (hsubF hsub1) hldS1, hok1,
        qn1, loadVal_of_memSub (hsubF hsub2) hldQn1, hok2,
        qd1, loadVal_of_memSub (hsubF hsub3) hldQd1, hok3,
        0#64, loadVal_of_memSub (hsubF hsub4) hldS1, ?_⟩
      fbranch hbad _h; · exact absurd rfl hbad
      refine ⟨L.fieldsPtr, loadVal_of_memSub (hsubF hsub4) (caCtxCoreAt_load_fields hF1),
        BitVec.ofNat 64 fi, loadVal_of_memSub (hsubF hsub4) hldF1, 2#64, hldFk,
        L.polyPtr, loadVal_of_memSub (hsubF hsub4) (caCtxCoreAt_load_poly hF1),
        L.arenaPtr, loadVal_of_memSub (hsubF hsub4) (caCtxCoreAt_load_arena hF1), ?_⟩
      fbranch hbad1 _h1; · exact absurd hbad1 (by decide)
      fbranch hbad2 _h2; · exact absurd hbad2 (by decide)
      obtain ⟨FA, hSpA, hReA⟩ := caCtxCoreAt_split_arena_read hF4
      have hDbr : (FmpzMpolyQSlot (dst + 64#64) ⋆
          (cell64 dst (BitVec.ofNat 64 fi) ⋆ cell64 (dst + 8#64) 0#64 ⋆
           BigRat.Slot (dst + 16#64) ⋆ region (dst + 32#64) 32)) mD := by
        have hbr : ((cell64 (dst + 16#64) qn1 ⋆ cell64 (dst + 16#64 + 8#64) qd1) ⋆
            (cell64 dst (BitVec.ofNat 64 fi) ⋆ cell64 (dst + 8#64) 0#64 ⋆
             region (dst + 32#64) 32 ⋆ FmpzMpolyQSlot (dst + 64#64))) mD := by
          rw [show dst + 16#64 + 8#64 = dst + 24#64 by rw [BitVec.add_assoc]; rfl]
          framecalc using hD4
        have hbr' := sep_mono (P' := BigRat.Slot (dst + 16#64)) (fun _ h => ⟨qn1, qd1, h⟩) hbr
        framecalc using hbr'
      have hSpA' : (FlintArenaAt L.arenaPtr ar1 ⋆
          sepAnd (fun mR => FmpzMpolyQReads st mR (src + 64#64) ⟨num, den⟩) (FA ⋆ R)) mF := by
        have h1 : ((fun mR => CaReads st mR src (.mpolyQ fi num den) ∧ (FA ⋆ R) mR) ⋆
            FlintArenaAt L.arenaPtr ar1) mF := by rw [sep_comm]; exact hSpA
        have h2 := sep_mono
          (P' := sepAnd (fun mR => FmpzMpolyQReads st mR (src + 64#64) ⟨num, den⟩) (FA ⋆ R))
          (fun _ h => ⟨h.1.2.2.2, h.2⟩) h1
        rw [sep_comm] at h2; exact h2
      have hTot := sep_iff.mpr ⟨mD, mF, hu4Eq, hd4, hDbr, hSpA'⟩
      have hPre := sepAnd_merge_right (fun hsub h => FmpzMpolyQReads.mono_mem hsub h)
        (by framecalc using hTot :
          ((FlintArenaAt L.arenaPtr ar1 ⋆ FmpzMpolyQSlot (dst + 64#64)) ⋆
           (sepAnd (fun mR => FmpzMpolyQReads st mR (src + 64#64) ⟨num, den⟩) (FA ⋆ R) ⋆
            (cell64 dst (BitVec.ofNat 64 fi) ⋆ cell64 (dst + 8#64) 0#64 ⋆
             BigRat.Slot (dst + 16#64) ⋆ region (dst + 32#64) 32)))
          (storeMem (storeMem (storeMem (storeMem m1 i64 dst (BitVec.ofNat 64 fi))
            i64 (dst + 8#64) 0#64) i64 (dst + 16#64) qn1) i64 (dst + 24#64) qd1))
      refine wp_call_spec hMqSet ?_; dsimp only [vals, Arg.val]
      refine ⟨st, ar1, ⟨num, den⟩, (FA ⋆ R) ⋆ (cell64 dst (BitVec.ofNat 64 fi) ⋆
        cell64 (dst + 8#64) 0#64 ⋆ BigRat.Slot (dst + 16#64) ⋆ region (dst + 32#64) 32),
        hst, har1, hPre, fun rc ar2 m2 hrc har2 hExt2 => ?_⟩
      dsimp only; refine ⟨fun h1 hm2 => ?_, fun h0 hm2 => ?_⟩
      · subst h1; wp_unfold
        have hCtx2 := hReA ar2 (CaFullAt st dst (.mpolyQ fi num den) ⋆ R) m2
          (by dsimp only [CaFullAt]; framecalc using hm2)
        exact (hQ 1#64 ar2 m2 (Or.inr rfl) har2 (ArenaState.Extends.trans hExt1 hExt2)).1 rfl
          (by framecalc using hCtx2)
      · subst h0; wp_unfold
        have hSl := sep_mono (P' := CaFullSlot dst) (fun _ h => ca_mq_slot_to_fullSlot h)
          (by framecalc using hm2 :
            ((cell64 dst (BitVec.ofNat 64 fi) ⋆ cell64 (dst + 8#64) 0#64 ⋆
              BigRat.Slot (dst + 16#64) ⋆ region (dst + 32#64) 32 ⋆
              FmpzMpolyQSlot (dst + 64#64)) ⋆
             (FlintArenaAt L.arenaPtr ar2 ⋆ FA ⋆ R)) m2)
        have hCtx2 := hReA ar2 (CaFullSlot dst ⋆ R) m2 (by framecalc using hSl)
        exact (hQ 0#64 ar2 m2 (Or.inl rfl) har2 (ArenaState.Extends.trans hExt1 hExt2)).2 rfl
          (by framecalc using hCtx2)

theorem ca_copy_struct_wp (Γ : Env)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hQpSet : Γ.Has "fmpq_poly_set" fmpqPolySetReadsSpec)
    (hMqSet : Γ.Has "fmpz_mpoly_q_set" fmpzMpolyQSetReadsSpec) :
    ∀ xs m Q X, caCopyStructFullSpec xs m Q X → Func.wp Γ ca_copy_struct.body xs m Q X := by
  rintro ⟨ctx, dst, src, ⟨⟩⟩ m Q X hPre
  rcases hPre with ⟨L, st, ar, cs, x, R, hst, har, hxwf, hm, hQ⟩ | hCore
  · exact ca_copy_struct_core_wp Γ hInit hQpSet hMqSet 0 (ctx, dst, src, ()) m Q X
      ⟨L, st, ar, cs, x, R, hst, har, hxwf,
        sep_mono (P' := CaCtxCoreAt L ctx st ar cs 0 0) (fun _ h => caCtxFullAt_to_core00 h) hm,
        fun rc ar' m' hrc har' hExt =>
          ⟨fun h1 hm' => (hQ rc ar' m' hrc har' hExt).1 h1
             (by have h := sep_mono (P' := CaCtxFullAt L ctx st ar' cs)
                   (fun _ h => caCtxCoreAt_00_to_full h)
                   (by framecalc using hm' :
                     (CaCtxCoreAt L ctx st ar' cs 0 0 ⋆ (CaFullAt st dst x ⋆ R)) m')
                 framecalc using h),
           fun h0 hm' => (hQ rc ar' m' hrc har' hExt).2 h0
             (by have h := sep_mono (P' := CaCtxFullAt L ctx st ar' cs)
                   (fun _ h => caCtxCoreAt_00_to_full h)
                   (by framecalc using hm' :
                     (CaCtxCoreAt L ctx st ar' cs 0 0 ⋆ (CaFullSlot dst ⋆ R)) m')
                 framecalc using h)⟩⟩
  · exact ca_copy_struct_core_wp Γ hInit hQpSet hMqSet 1 (ctx, dst, src, ()) m Q X hCore

/-! ## 4. `ca_structural_equal_wp` (Fn 4) -/

theorem ca_structural_equal_wp (Γ : Env)
    (hBiCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hQpEq : Γ.Has "fmpq_poly_equal" fmpqPolyEqualReadsSpec)
    (hMpEq : Γ.Has "fmpz_mpoly_equal" fmpzMpolyEqualReadsSpec) :
    ∀ xs m Q X, caStructuralEqualFullSpec xs m Q X →
      Func.wp Γ ca_structural_equal.body xs m Q X := by
  rintro ⟨ctx, a, b, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, xa, xb, R, hst, _har, hawf, hbwf, hm, hQ⟩
  have hctxWf : cs.Wf L := (caCtxFullAt_unpack hm).1
  obtain ⟨FP, hSpP⟩ := caCtxFullAt_split_pool_read2 hm
  obtain ⟨mP, mB, huP, hdP, _, hRaB, hRbB, _⟩ := sep_iff.mp hSpP
  have hSubB : memSub mB m := by rw [← huP]; exact memSub_union_right
  have hRa : CaReads st m a xa := CaReads.mono_mem hSubB hRaB
  have hRb : CaReads st m b xb := CaReads.mono_mem hSubB hRbB
  have hsp : ∀ (p : BitVec 64) (x : CaElemRef), CaReads st m p x →
      ∃ fi sp : BitVec 64, loadVal m i64 p = some fi ∧ loadVal m i64 (p + 8#64) = some sp ∧
        (match x with
         | .rat _ => fi = 0#64 ∧ sp = 0#64
         | .nf i _ => fi = BitVec.ofNat 64 i ∧ sp = 0#64
         | .mpolyQ i _ _ => fi = BitVec.ofNat 64 i ∧ sp = 0#64
         | .special t => sp = BitVec.ofNat 64 t) := by
    intro p x hr
    cases x with
    | rat q => exact ⟨0#64, 0#64, hr.1, hr.2.1, rfl, rfl⟩
    | nf i P => exact ⟨BitVec.ofNat 64 i, 0#64, hr.1, hr.2.1, rfl, rfl⟩
    | mpolyQ i n d => exact ⟨BitVec.ofNat 64 i, 0#64, hr.1, hr.2.1, rfl, rfl⟩
    | special t =>
      obtain ⟨⟨fi, hfi⟩, hsp0, _⟩ := hr; exact ⟨fi, BitVec.ofNat 64 t, hfi, hsp0, rfl⟩
  obtain ⟨fia, spa, hldFa, hldSa, hAinfo⟩ := hsp a xa hRa
  obtain ⟨fib, spb, hldFb, hldSb, hBinfo⟩ := hsp b xb hRb
  dsimp only [Func.wp, ca_structural_equal, ca_structural_equal_body]
  wp_unfold; refine ⟨spa, hldSa, spb, hldSb, ?_⟩
  fbranch hspNe hspEq
  · exact hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  · refine ⟨fia, hldFa, fib, hldFb, ?_⟩
    fbranch hfiNe hfiEq
    · exact hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
    · refine ⟨spa, hldSa, ?_⟩
      fbranch hspNz hsp0
      · cases xa with
        | rat _ => exfalso; exact hspNz hAinfo.2
        | nf _ _ => exfalso; exact hspNz hAinfo.2
        | mpolyQ _ _ _ => exfalso; exact hspNz hAinfo.2
        | special ta =>
          cases xb with
          | rat _ => exfalso; exact hspNz (hspEq.trans hBinfo.2)
          | nf _ _ => exfalso; exact hspNz (hspEq.trans hBinfo.2)
          | mpolyQ _ _ _ => exfalso; exact hspNz (hspEq.trans hBinfo.2)
          | special tb =>
            have hteq : ta = tb := by
              have h1 := hAinfo.symm.trans (hspEq.trans hBinfo)
              have h2 := congrArg BitVec.toNat h1
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hawf.2,
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbwf.2] at h2
              exact h2
            subst hteq
            exact hQ 1#64 (Or.inr rfl) (fun _ => rfl)
      · have hldP : loadVal m i64 ctx = some L.polyPtr := caCtxFullAt_load_poly hm
        have hldPool : loadVal m i64 L.polyPtr = some L.poolPtr := caCtxFullAt_load_pool hm
        have hldFs : loadVal m i64 (ctx + 48#64) = some L.fieldsPtr := caCtxFullAt_load_fields hm
        have hspNe0 : ∀ t, 0 < t → t < 2 ^ 64 → BitVec.ofNat 64 t ≠ 0#64 := fun t h1 h2 h0 => by
          have := congrArg BitVec.toNat h0
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2,
            show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
        cases xa with
        | special ta => exfalso; exact hspNe0 ta hawf.1 hawf.2 (hAinfo.symm.trans hsp0)
        | rat qa =>
          have h0lt : 0 < cs.fields.length := (caElemWf_field_lt hctxWf hawf).1
          have hqq : cs.fields[0]'h0lt = .qq :=
            Option.some.inj ((List.getElem?_eq_getElem h0lt).symm.trans hctxWf.2.2.2.2.1)
          have hldFk : loadVal m i64 (L.fieldsPtr + fia * 96#64) = some 0#64 := by
            have h0 := caCtxFullAt_load_field_kind h0lt hm
            simpa [hAinfo.1, hqq, caFieldKindBv] using h0
          cases xb with
          | special tb =>
            exfalso; exact hspNe0 tb hbwf.1 hbwf.2 (hBinfo.symm.trans (hspEq.symm.trans hsp0))
          | nf fb _ =>
            exfalso
            have hfb0 : fb = 0 := by
              have h1 := congrArg BitVec.toNat (hAinfo.1.symm.trans (hfiEq.trans hBinfo.1))
              have hlt : fb < 2 ^ 24 := (caElemWf_field_lt hctxWf hbwf).2
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : fb < 2 ^ 64)] at h1
              exact h1.symm
            subst hfb0; obtain ⟨e, fm, hget⟩ := hbwf.2.1
            rw [hctxWf.2.2.2.2.1] at hget; cases hget
          | mpolyQ fb _ _ =>
            exfalso
            have hfb0 : fb = 0 := by
              have h1 := congrArg BitVec.toNat (hAinfo.1.symm.trans (hfiEq.trans hBinfo.1))
              have hlt : fb < 2 ^ 24 := (caElemWf_field_lt hctxWf hbwf).2
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : fb < 2 ^ 64)] at h1
              exact h1.symm
            subst hfb0; obtain ⟨_, _, _, _, _, hget, _⟩ := hbwf
            rw [hctxWf.2.2.2.2.1] at hget; cases hget
          | rat qb =>
            refine ⟨L.polyPtr, hldP, L.poolPtr, hldPool, L.fieldsPtr, hldFs, fia, hldFa,
              0#64, hldFk, ?_⟩
            fbranch _h hbad
            · obtain ⟨mA0, hSubA0, hna, hda, hCellsA, hDenNa, hDenDa⟩ := hRa.2.2
              obtain ⟨mB0, hSubB0, hnb, hdb, hCellsB, hDenNb, hDenDb⟩ := hRb.2.2
              have hldNa : loadVal m i64 (a + 16#64) = some hna :=
                loadVal_of_memSub hSubA0 (loadVal_cell64 (by framecalc using hCellsA))
              have hldDa : loadVal m i64 (a + 24#64) = some hda := by
                have h0 : loadVal m i64 (a + 16#64 + 8#64) = some hda :=
                  loadVal_of_memSub hSubA0 (loadVal_cell64 (by framecalc using hCellsA))
                rwa [BitVec.add_assoc, show (16#64 : BitVec 64) + 8#64 = 24#64 by decide] at h0
              have hldNb : loadVal m i64 (b + 16#64) = some hnb :=
                loadVal_of_memSub hSubB0 (loadVal_cell64 (by framecalc using hCellsB))
              have hldDb : loadVal m i64 (b + 24#64) = some hdb := by
                have h0 : loadVal m i64 (b + 16#64 + 8#64) = some hdb :=
                  loadVal_of_memSub hSubB0 (loadVal_cell64 (by framecalc using hCellsB))
                rwa [BitVec.add_assoc, show (16#64 : BitVec 64) + 8#64 = 24#64 by decide] at h0
              have hPoolM : (BiPool.At L.poolPtr st ⋆ (FP st ⋆ R)) m := by
                obtain ⟨mP0, mB1, hu0, hd0, hP0, _, _, hFR0⟩ := sep_iff.mp hSpP
                exact sep_iff.mpr ⟨mP0, mB1, hu0, hd0, hP0, hFR0⟩
              refine ⟨hna, hldNa, hnb, hldNb, ?_⟩
              refine wp_call_spec hBiCmp ?_; dsimp only [vals, Arg.val]
              refine ⟨st, qa.num, qb.num, FP st ⋆ R, hst, hDenNa, hDenNb, hPoolM, ?_⟩
              dsimp only; fbranch hNumNe hNumEq
              · exact hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
              · have hNumVal : qa.num = qb.num := by
                  unfold cmpInt64 at hNumEq
                  split at hNumEq
                  · exact absurd hNumEq (by decide)
                  · split at hNumEq
                    · exact absurd hNumEq (by decide)
                    · omega
                fjoin_vars (inv := fun rv m1 =>
                  m = m1 ∧ (rv = 0#64 ∨ rv = 1#64) ∧ (rv = 1#64 → qa = qb))
                · rintro ⟨rfl, h01, h1eq⟩; wp_unfold
                  exact hQ _ h01 (fun h1 => by rw [h1eq h1])
                · wp_unfold; refine ⟨hda, hldDa, hdb, hldDb, ?_⟩
                  refine wp_call_spec hBiCmp ?_; dsimp only [vals, Arg.val]
                  refine ⟨st, (qa.den : Int), (qb.den : Int), FP st ⋆ R, hst, hDenDa, hDenDb,
                    hPoolM, ?_⟩
                  dsimp only; fbranch hDenEq hDenNe
                  · have hDenVal : qa.den = qb.den := by
                      unfold cmpInt64 at hDenEq
                      split at hDenEq
                      · exact absurd hDenEq (by decide)
                      · split at hDenEq
                        · exact absurd hDenEq (by decide)
                        · omega
                    have hqEq : qa = qb := by
                      cases qa; cases qb; simp only at hNumVal hDenVal; subst hNumVal hDenVal; rfl
                    exact hJ 1#64 m ⟨rfl, Or.inr rfl, fun _ => hqEq⟩
                  · exact hJ 0#64 m ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩
            · exact absurd rfl hbad
        | nf fi Pa =>
          have hfiLt : fi < cs.fields.length := hawf.1
          obtain ⟨e, fm, hget⟩ := hawf.2.1
          have hnf : cs.fields[fi]'hfiLt = .nf e fm :=
            Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hget)
          have hldFk : loadVal m i64 (L.fieldsPtr + fia * 96#64) = some 1#64 := by
            have h0 := caCtxFullAt_load_field_kind hfiLt hm
            rw [hAinfo.1, bv64_mul_nat_ofNat 96 fi]; simpa [hnf, caFieldKindBv] using h0
          cases xb with
          | special tb =>
            exfalso; exact hspNe0 tb hbwf.1 hbwf.2 (hBinfo.symm.trans (hspEq.symm.trans hsp0))
          | rat _ =>
            exfalso
            have hfi0 : fi = 0 := by
              have h1 := congrArg BitVec.toNat (hAinfo.1.symm.trans (hfiEq.trans hBinfo.1))
              have hlt : fi < 2 ^ 24 := (caElemWf_field_lt hctxWf hawf).2
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                show (0#64 : BitVec 64).toNat = 0 from rfl] at h1; exact h1
            subst hfi0; rw [hctxWf.2.2.2.2.1] at hget; cases hget
          | mpolyQ fb _ _ =>
            exfalso
            have hfeq : fi = fb := by
              have h1 := congrArg BitVec.toNat (hAinfo.1.symm.trans (hfiEq.trans hBinfo.1))
              have hlt1 : fi < 2 ^ 24 := (caElemWf_field_lt hctxWf hawf).2
              have hlt2 : fb < 2 ^ 24 := (caElemWf_field_lt hctxWf hbwf).2
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact h1
            subst hfeq; obtain ⟨_, _, _, _, _, hgetB, _⟩ := hbwf
            rw [hget] at hgetB; cases hgetB
          | nf fb Pb =>
            have hfeq : fi = fb := by
              have h1 := congrArg BitVec.toNat (hAinfo.1.symm.trans (hfiEq.trans hBinfo.1))
              have hlt1 : fi < 2 ^ 24 := (caElemWf_field_lt hctxWf hawf).2
              have hlt2 : fb < 2 ^ 24 := (caElemWf_field_lt hctxWf hbwf).2
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact h1
            subst hfeq
            refine ⟨L.polyPtr, hldP, L.poolPtr, hldPool, L.fieldsPtr, hldFs, fia, hldFa,
              1#64, hldFk, ?_⟩
            fbranch hbad1 _h1; · exact absurd hbad1 (by decide)
            fbranch _h2 hbad2
            · refine wp_call_spec hQpEq ?_; dsimp only [vals, Arg.val]
              have hQpPre : (BiPool.At L.poolPtr st ⋆
                  (fun mR => FmpqPolyReads st mR (a + 32#64) Pa ∧
                    FmpqPolyReads st mR (b + 32#64) Pb ∧ (FP st ⋆ R) mR)) m := by
                obtain ⟨mP0, mB0, hu0, hd0, hP0, hRa0, hRb0, hFR0⟩ := sep_iff.mp hSpP
                exact sep_iff.mpr ⟨mP0, mB0, hu0, hd0, hP0, ⟨hRa0.2.2.2, hRb0.2.2.2, hFR0⟩⟩
              refine ⟨st, Pa, Pb, FP st ⋆ R, hst, hQpPre, ?_⟩
              dsimp only
              by_cases hPeq : Pa = Pb
              · simp only [hPeq, ↓reduceIte]; exact hQ 1#64 (Or.inr rfl) (fun _ => by rw [hPeq])
              · simp only [hPeq, ↓reduceIte]
                exact hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
            · exact absurd rfl hbad2
        | mpolyQ fi na da =>
          have hfiLt : fi < cs.fields.length := (caElemWf_field_lt hctxWf hawf).1
          have ⟨es, id, iv, sc, vp, hget, hNaNv, hDaNv, _⟩ := hawf
          have hesLt : es.length < 2 ^ 24 :=
            (hctxWf.2.2.2.2.2.2.1 _ (List.mem_of_getElem? hget)).2.2.1
          have hmp : cs.fields[fi]'hfiLt = .mpoly es id iv sc vp :=
            Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hget)
          have hldFk : loadVal m i64 (L.fieldsPtr + fia * 96#64) = some 2#64 := by
            have h0 := caCtxFullAt_load_field_kind hfiLt hm
            rw [hAinfo.1, bv64_mul_nat_ofNat 96 fi]; simpa [hmp, caFieldKindBv] using h0
          cases xb with
          | special tb =>
            exfalso; exact hspNe0 tb hbwf.1 hbwf.2 (hBinfo.symm.trans (hspEq.symm.trans hsp0))
          | rat _ =>
            exfalso
            have hfi0 : fi = 0 := by
              have h1 := congrArg BitVec.toNat (hAinfo.1.symm.trans (hfiEq.trans hBinfo.1))
              have hlt : fi < 2 ^ 24 := (caElemWf_field_lt hctxWf hawf).2
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                show (0#64 : BitVec 64).toNat = 0 from rfl] at h1; exact h1
            subst hfi0; rw [hctxWf.2.2.2.2.1] at hget; cases hget
          | nf fb _ =>
            exfalso
            have hfeq : fi = fb := by
              have h1 := congrArg BitVec.toNat (hAinfo.1.symm.trans (hfiEq.trans hBinfo.1))
              have hlt1 : fi < 2 ^ 24 := (caElemWf_field_lt hctxWf hawf).2
              have hlt2 : fb < 2 ^ 24 := (caElemWf_field_lt hctxWf hbwf).2
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact h1
            subst hfeq; obtain ⟨_, _, hgetB⟩ := hbwf.2.1
            rw [hget] at hgetB; cases hgetB
          | mpolyQ fb nb db =>
            have hfeq : fi = fb := by
              have h1 := congrArg BitVec.toNat (hAinfo.1.symm.trans (hfiEq.trans hBinfo.1))
              have hlt1 : fi < 2 ^ 24 := (caElemWf_field_lt hctxWf hawf).2
              have hlt2 : fb < 2 ^ 24 := (caElemWf_field_lt hctxWf hbwf).2
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact h1
            subst hfeq
            have ⟨esB, _, _, _, _, hgetB, hNbNv, hDbNv, _⟩ := hbwf
            have hesEq : esB = es := by
              rw [hget] at hgetB; cases hgetB; rfl
            rw [hesEq] at hNbNv hDbNv
            refine ⟨L.polyPtr, hldP, L.poolPtr, hldPool, L.fieldsPtr, hldFs, fia, hldFa,
              2#64, hldFk, ?_⟩
            fbranch hbad1 _h1; · exact absurd hbad1 (by decide)
            fbranch hbad2 _h2; · exact absurd hbad2 (by decide)
            refine wp_call_spec hMpEq ?_; dsimp only [vals, Arg.val]
            have hNumPre : (BiPool.At L.poolPtr st ⋆
                (fun mR => FmpzMpolyReads st mR (a + 64#64) na ∧
                  FmpzMpolyReads st mR (b + 64#64) nb ∧ (FP st ⋆ R) mR)) m := by
              obtain ⟨mP0, mB0, hu0, hd0, hP0, hRa0, hRb0, hFR0⟩ := sep_iff.mp hSpP
              exact sep_iff.mpr ⟨mP0, mB0, hu0, hd0, hP0, ⟨hRa0.2.2.2.2.1, hRb0.2.2.2.2.1, hFR0⟩⟩
            refine ⟨st, na, nb, FP st ⋆ R, hst, by omega, by omega, hNumPre, ?_⟩
            dsimp only
            by_cases hNeq : na = nb
            · simp only [hNeq, ↓reduceIte]
              fbranch hbad _h; · exact absurd hbad (by decide)
              wp_unfold
              refine wp_call_spec hMpEq ?_; dsimp only [vals, Arg.val]
              have hDenPre : (BiPool.At L.poolPtr st ⋆
                  (fun mR => FmpzMpolyReads st mR (a + 104#64) da ∧
                    FmpzMpolyReads st mR (b + 104#64) db ∧ (FP st ⋆ R) mR)) m := by
                obtain ⟨mP0, mB0, hu0, hd0, hP0, hRa0, hRb0, hFR0⟩ := sep_iff.mp hSpP
                have hda := hRa0.2.2.2.2.2
                have hdb := hRb0.2.2.2.2.2
                rw [show a + 64#64 + 40#64 = a + 104#64 by rw [BitVec.add_assoc]; rfl] at hda
                rw [show b + 64#64 + 40#64 = b + 104#64 by rw [BitVec.add_assoc]; rfl] at hdb
                exact sep_iff.mpr ⟨mP0, mB0, hu0, hd0, hP0, ⟨hda, hdb, hFR0⟩⟩
              refine ⟨st, da, db, FP st ⋆ R, hst, by omega, by omega, hDenPre, ?_⟩
              dsimp only
              by_cases hDeq : da = db
              · simp only [hDeq, ↓reduceIte]
                exact hQ 1#64 (Or.inr rfl) (fun _ => by rw [hNeq, hDeq])
              · simp only [hDeq, ↓reduceIte]
                exact hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
            · simp only [hNeq, ↓reduceIte]
              fbranch _h hbad
              · exact hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
              · exact absurd rfl hbad

/-! ## 13. `ca_field_var_pos_wp` (Fn 13) -/

theorem ca_field_var_pos_wp (Γ : Env) :
    ∀ xs m Q X, caFieldVarPosFullSpec xs m Q X → Func.wp Γ ca_field_var_pos.body xs m Q X := by
  rintro ⟨fPtr, extIdx, ⟨⟩⟩ m Q X ⟨st, f, _hst, hLt64, ⟨mSub, hsub, hSub⟩, hQ⟩
  have hSub' : (CaFieldFullAt st fPtr f ⋆ emp) mSub := by framecalc using hSub
  have hldLen : loadVal m i64 (fPtr + 8#64) = some (BitVec.ofNat 64 f.extIdxs.length) :=
    loadVal_of_memSub hsub (caFieldFullAt_load_len hSub')
  obtain ⟨extPtr, hldExtPtr0, hlenLe61, hldExtIdx0⟩ := caFieldFullAt_load_extIdx hSub'
  have hldExtPtr : loadVal m i64 (fPtr + 16#64) = some extPtr :=
    loadVal_of_memSub hsub hldExtPtr0
  have hldExtIdx : ∀ (k : Nat) (hk : k < f.extIdxs.length),
      loadVal m i64 (extPtr + BitVec.ofNat 64 k * 8#64) =
        some (BitVec.ofNat 64 (f.extIdxs[k]'hk)) :=
    fun k hk => loadVal_of_memSub hsub (hldExtIdx0 k hk)
  have hlenLt : f.extIdxs.length < 2 ^ 64 := by omega
  have hlenNat : (BitVec.ofNat 64 f.extIdxs.length).toNat = f.extIdxs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt]
  dsimp only [Func.wp, ca_field_var_pos, ca_field_var_pos_body]
  fwhile_vars (μ := fun k => f.extIdxs.length - k.toNat)
    (inv := fun k ml => m = ml ∧ k.toNat ≤ f.extIdxs.length ∧
      ∀ j, j < k.toNat → ∀ hj : j < f.extIdxs.length, f.extIdxs[j]'hj ≠ extIdx.toNat)
  · rintro ⟨rfl, hkle, hprev⟩
    wp_unfold; refine ⟨BitVec.ofNat 64 f.extIdxs.length, hldLen, ?_⟩
    fbranch hklt hkge
    · rw [hlenNat] at hklt
      have hkEq : BitVec.ofNat 64 k.toNat = k := bv64_ofNat_toNat_eq k
      have hldK : loadVal m i64 (extPtr + k * 8#64) =
          some (BitVec.ofNat 64 (f.extIdxs[k.toNat]'hklt)) := by
        simpa [hkEq] using hldExtIdx k.toNat hklt
      refine ⟨extPtr, hldExtPtr, BitVec.ofNat 64 (f.extIdxs[k.toNat]'hklt), hldK, ?_⟩
      fbranch heq hne
      · have hek : f.extIdxs[k.toNat]? = some extIdx.toNat := by
          rw [List.getElem?_eq_getElem hklt]; congr 1
          have h1 := congrArg BitVec.toNat heq
          have hlt64 : f.extIdxs[k.toNat]'hklt < 2 ^ 64 := hLt64 _ (List.getElem_mem hklt)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at h1
          exact h1
        rw [← hkEq]
        exact hQ k.toNat (Nat.le_of_lt hklt) (fun _ => hek) (fun h => absurd h (by omega))
      · have hneNat : f.extIdxs[k.toNat]'hklt ≠ extIdx.toNat := fun h =>
          hne (by rw [h, bv64_ofNat_toNat_eq])
        have hk1 : (k + 1#64).toNat = k.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        refine hBack (k + 1#64) m (by omega) ⟨rfl, by omega, fun j hj hjl => ?_⟩
        by_cases hjk : j = k.toNat
        · subst hjk; exact hneNat
        · exact hprev j (by omega) hjl
    · rw [hlenNat] at hkge
      refine ⟨BitVec.ofNat 64 f.extIdxs.length, hldLen, ?_⟩
      exact hQ f.extIdxs.length (Nat.le_refl _) (fun h => absurd h (Nat.lt_irrefl _))
        (fun _ i hi => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
          exact hprev j (by omega) hj)
  · wp_unfold; exact hJ 0#64 m ⟨rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩

end

end LeanQbe.T.Examples.Flint.Proofs
