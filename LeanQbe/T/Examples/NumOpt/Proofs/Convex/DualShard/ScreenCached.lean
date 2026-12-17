/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualShard.ScreenCached`: Cached-Dot Gap-Safe Screening WP Proof (`<= std3`)

Verifies `bwen_ds_screen_cached` (`bwen_dual_shard.h`) using `c0_subexpr!` structural splits
and `cell64` field focusing for the three block kinds (`BWEN`, `GROUP_SGL`, `ELITIST`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk false
set_option framecalc.normIdx false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShard.ScreenCached

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.DualShard
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Helpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf

/-! ## 1. Memory Predicates & Pure Bounds -/

private def DsScrCaps (Γ : Env) : Prop :=
  Γ.Has "f64_add_hi" f64AddHiSpec ∧ Γ.Has "f64_sub_lo" f64SubLoSpec ∧
  Γ.Has "f64_sub_hi" f64SubHiSpec ∧ Γ.Has "f64_mul_hi" f64MulHiSpec ∧
  Γ.Has "f64_sqrt_hi" f64SqrtHiSpec ∧ Γ.Has "bwen_ds_group_is_pure" bwenDsGroupIsPureSpec ∧
  Γ.Has "bwen_ds_screen_coord_bwen" bwenDsScreenCoordBwenSpec

private def DsScrMem (probPtr vloPtr vhiPtr cnPtr scrPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (vloWs vhiWs cnWs : List (BitVec 64))
    (out0 : BwenDsOutStruct) (R : Mem 64 → Prop) (scrBs : List (BitVec 8)) : Mem 64 → Prop :=
  ProbMem probPtr ps pb ⋆ array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆
    array64 cnPtr cnWs ⋆ array (t := i8) scrPtr scrBs ⋆ BwenDsOutMem outPtr out0 ⋆ R

private def DsScrInv (probPtr vloPtr vhiPtr cnPtr scrPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (vloWs vhiWs cnWs : List (BitVec 64))
    (out0 : BwenDsOutStruct) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ sc : List (BitVec 8), sc.length = ps.p.toNat ∧
    DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R sc m

private theorem bwenProbMem_eq_cells (a : BitVec 64) (ps : BwenProbStruct) :
    BwenProbMem a ps =
      (cell64 a ps.n ⋆ cell64 (a + 8#64) ps.p ⋆ cell64 (a + 16#64) ps.nGroups ⋆
       cell64 (a + 24#64) ps.pX ⋆ cell64 (a + 32#64) ps.pY ⋆
       cell64 (a + 40#64) ps.pLamPos ⋆ cell64 (a + 48#64) ps.pLamNeg ⋆
       cell64 (a + 56#64) ps.pRho ⋆ cell64 (a + 64#64) ps.pLo ⋆
       cell64 (a + 72#64) ps.pHi ⋆ cell64 (a + 80#64) ps.pGroupPtr ⋆
       cell64 (a + 88#64) ps.pGroupKind ⋆ cell64 (a + 96#64) ps.pGroupW) := by
  simp only [BwenProbMem, BwenProbStruct.toWords, array64_cons, array64_nil, sep_emp,
    BitVec.add_assoc]
  sep_perm!

private theorem p_lt_pow58 {ps : BwenProbStruct} {pb : ProbBufs}
    (hMeta : ValidatedMeta ps pb) : ps.p.toNat < 2 ^ 58 :=
  Nat.lt_of_le_of_lt hMeta.2.2.2.1 (by decide)

private theorem meta_col_lens {ps : BwenProbStruct} {pb : ProbBufs}
    (hMeta : ValidatedMeta ps pb) :
    pb.lpWs.length = ps.p.toNat ∧ pb.lnWs.length = ps.p.toNat ∧
    pb.rhoWs.length = ps.p.toNat ∧ pb.loWs.length = ps.p.toNat ∧
    pb.hiWs.length = ps.p.toNat ∧ ps.p.toNat < 2 ^ 58 :=
  ⟨hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   p_lt_pow58 hMeta⟩

private theorem bv64_inc58 {j : BitVec 64} {hi : Nat}
    (hj : j.toNat < hi) (hhi : hi < 2 ^ 58) : (j + 1#64).toNat = j.toNat + 1 :=
  bv64_add1_toNat j (Nat.lt_of_le_of_lt hj (Nat.lt_trans hhi (by decide)))

private theorem bv64_dec58 {j : BitVec 64} {hi : Nat}
    (hj : j.toNat < hi) (hhi : hi < 2 ^ 58) : hi - (j + 1#64).toNat < hi - j.toNat :=
  bv64_inc58 hj hhi ▸ Nat.sub_lt_sub_left hj (Nat.lt_succ_self _)

private theorem bv64_le58 {j : BitVec 64} {hi : Nat}
    (hj : j.toNat < hi) (hhi : hi < 2 ^ 58) : (j + 1#64).toNat ≤ hi :=
  bv64_inc58 hj hhi ▸ hj

private theorem psEffNg_le_p {ps : BwenProbStruct} {pb : ProbBufs}
    (hMeta : ValidatedMeta ps pb) : psEffNg ps ≤ ps.p.toNat := by
  dsimp only [psEffNg]; split
  · exact hMeta.2.2.1
  · exact hMeta.2.2.2.2.1

private theorem bv32_zext64_getElem_toNat {xs : List (BitVec 32)} {i : Nat}
    (hi : i < xs.length) :
    (BitVec.zeroExtend 64 (xs[i]'hi)).toNat = (xs.getD i 0#32).toNat := by
  have hlt : (xs[i]'hi).toNat < 2 ^ 64 := Nat.lt_trans (BitVec.isLt _) (by decide)
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt, getElem_eq_getD _ 0#32 hi rfl]

/-! ## 2. Structural Sub-ASTs (`c0_subexpr!`) for the Three Block Branches -/

private c0_subexpr! dsScrMainLoopSub from bwen_ds_screen_cached_body at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0]

private c0_subexpr! dsScrGrpBodySub from dsScrMainLoopSub at
  [to_group, body 0, to_jnz, jnzT]

private c0_subexpr! dsScrDispatchSub from dsScrGrpBodySub at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0, to_group, entry]

private c0_subexpr! dsScrBwenSub from dsScrDispatchSub at [to_group, body 0]

private c0_subexpr! dsScrSglSub from dsScrDispatchSub at
  [to_group, entry, to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]

private c0_subexpr! dsScrSglSc0Sub from dsScrSglSub at
  [to_group, body 0, to_jnz, jnzT, to_group, body 0, to_group, entry, to_jnz, jnzT, to_group]

private c0_subexpr! dsScrElitistSub from dsScrDispatchSub at
  [to_group, entry, to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzF,
   to_group, entry, to_jnz, jnzT]

private c0_subexpr! dsScrElitistJ2Sub from dsScrElitistSub at [to_group, body 0]

/-! ## 3. Shared Context Section: `cell64` Focus Lenses & Branch WP Proofs -/

section ScrProofs

variable {Γ : Env} {Q : Post [i64]} {X : XPost}
  {probPtr vloPtr vhiPtr cnPtr scrPtr outPtr : BitVec 64}
  {ps : BwenProbStruct} {pb : ProbBufs}
  {vloWs vhiWs cnWs : List (BitVec 64)} {out0 : BwenDsOutStruct} {R : Mem 64 → Prop}

private theorem dsScr_ro_probMem {sc : List (BitVec 8)} {m : Mem 64}
    (hm : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R sc m) :
    ∃ Rf : Mem 64 → Prop, (ProbMem probPtr ps pb ⋆ Rf) m :=
  ⟨_, fperm% [DsScrMem] hm⟩

private theorem dsScr_ro_bwen_call {sc : List (BitVec 8)} {m : Mem 64}
    (hm : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R sc m) :
    ∃ Rf : Mem 64 → Prop, (ProbMem probPtr ps pb ⋆ BwenDsOutMem outPtr out0 ⋆ Rf) m :=
  ⟨_, fperm% [DsScrMem] hm⟩

private theorem dsScr_focus_bwen {sc : List (BitVec 8)} {m : Mem 64}
    (hm : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R sc m) :
    ∃ Rb : Mem 64 → Prop,
      (array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆ array64 cnPtr cnWs ⋆
        array (t := i8) scrPtr sc ⋆ Rb) m ∧
      ∀ sc' m', (array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆ array64 cnPtr cnWs ⋆
        array (t := i8) scrPtr sc' ⋆ Rb) m' →
        DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R sc' m' :=
  ⟨_, fperm% [DsScrMem] hm, fun _ _ h => fperm% [DsScrMem] h⟩

private theorem dsScr_focus_scr {sc : List (BitVec 8)} {m : Mem 64}
    (hm : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R sc m) :
    ∃ Rz : Mem 64 → Prop, (array (t := i8) scrPtr sc ⋆ Rz) m ∧
      ∀ sc' m', (array (t := i8) scrPtr sc' ⋆ Rz) m' →
        DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R sc' m' :=
  ⟨_, fperm% [DsScrMem] hm, fun _ _ h => fperm% [DsScrMem] h⟩

private theorem dsScr_ro_lp_ln {sc : List (BitVec 8)} {m : Mem 64}
    (hm : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R sc m) :
    ∃ Rf : Mem 64 → Prop,
      (cell64 (probPtr + 40#64) ps.pLamPos ⋆ cell64 (probPtr + 48#64) ps.pLamNeg ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆ Rf) m := by
  dsimp only [DsScrMem, ProbMem] at hm; rw [bwenProbMem_eq_cells] at hm
  exact ⟨_, fperm% hm⟩

private theorem dsScr_focus_cols {sc : List (BitVec 8)} {m : Mem 64}
    (hm : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R sc m) :
    ∃ Rc : Mem 64 → Prop,
      (cell64 (probPtr + 40#64) ps.pLamPos ⋆ cell64 (probPtr + 48#64) ps.pLamNeg ⋆
        cell64 (probPtr + 64#64) ps.pLo ⋆ cell64 (probPtr + 72#64) ps.pHi ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆ array64 cnPtr cnWs ⋆
        array (t := i8) scrPtr sc ⋆ Rc) m ∧
      ∀ sc' m', (cell64 (probPtr + 40#64) ps.pLamPos ⋆ cell64 (probPtr + 48#64) ps.pLamNeg ⋆
        cell64 (probPtr + 64#64) ps.pLo ⋆ cell64 (probPtr + 72#64) ps.pHi ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆ array64 cnPtr cnWs ⋆
        array (t := i8) scrPtr sc' ⋆ Rc) m' →
        DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb
          vloWs vhiWs cnWs out0 R sc' m' := by
  dsimp only [DsScrMem, ProbMem] at hm; rw [bwenProbMem_eq_cells] at hm
  refine ⟨_, fperm% hm, fun _ _ h => ?_⟩
  dsimp only [DsScrMem, ProbMem]; rw [bwenProbMem_eq_cells]; exact fperm% h

private theorem dsScr_ro_sgl_outer {sc : List (BitVec 8)} {m : Mem 64}
    (hm : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R sc m) :
    ∃ Rs : Mem 64 → Prop,
      (cell64 (probPtr + 56#64) ps.pRho ⋆ cell64 (probPtr + 64#64) ps.pLo ⋆
        cell64 (probPtr + 72#64) ps.pHi ⋆ array64 ps.pRho pb.rhoWs ⋆
        array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        array64 cnPtr cnWs ⋆ array (t := i8) scrPtr sc ⋆ Rs) m := by
  dsimp only [DsScrMem, ProbMem] at hm; rw [bwenProbMem_eq_cells] at hm
  exact ⟨_, fperm% hm⟩

private theorem dsScr_ro_elitist {sc : List (BitVec 8)} {m : Mem 64}
    (hm : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R sc m) :
    ∃ Re : Mem 64 → Prop,
      (cell64 (probPtr + 40#64) ps.pLamPos ⋆ cell64 (probPtr + 48#64) ps.pLamNeg ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆ array64 cnPtr cnWs ⋆ Re) m := by
  dsimp only [DsScrMem, ProbMem] at hm; rw [bwenProbMem_eq_cells] at hm
  exact ⟨_, fperm% hm⟩

private theorem dsScr_ro_prob {sc : List (BitVec 8)} {m : Mem 64}
    (hm : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R sc m) :
    ∃ Rt : Mem 64 → Prop,
      (cell64 (probPtr + 8#64) ps.p ⋆ cell64 (probPtr + 16#64) ps.nGroups ⋆ Rt) m := by
  dsimp only [DsScrMem, ProbMem] at hm; rw [bwenProbMem_eq_cells] at hm
  exact ⟨_, fperm% hm⟩

private theorem dsScr_ro_grp {sc : List (BitVec 8)} {m : Mem 64} (hngNe : ps.nGroups ≠ 0#64)
    (hm : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R sc m) :
    ∃ Rt : Mem 64 → Prop,
      (cell64 (probPtr + 16#64) ps.nGroups ⋆ cell64 (probPtr + 80#64) ps.pGroupPtr ⋆
        cell64 (probPtr + 88#64) ps.pGroupKind ⋆ cell64 (probPtr + 96#64) ps.pGroupW ⋆
        array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
        array64 ps.pGroupW pb.gWws ⋆ Rt) m := by
  dsimp only [DsScrMem, ProbMem] at hm; simp only [hngNe, ↓reduceIte] at hm
  rw [bwenProbMem_eq_cells] at hm; exact ⟨_, fperm% hm⟩

private theorem dsScr_focus_out_scr {sc : List (BitVec 8)} {m : Mem 64}
    (hm : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R sc m) :
    ∃ Rexit : Mem 64 → Prop,
      (array (t := i8) scrPtr sc ⋆ cell64 (outPtr + 152#64) out0.screenedCount ⋆ Rexit) m ∧
      ∀ (cnt : BitVec 64) (m' : Mem 64),
        (array (t := i8) scrPtr sc ⋆ cell64 (outPtr + 152#64) cnt ⋆ Rexit) m' →
        (ProbMem probPtr ps pb ⋆ array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆
          array64 cnPtr cnWs ⋆ array (t := i8) scrPtr sc ⋆
          BwenDsOutMem outPtr { out0 with screenedCount := cnt } ⋆ R) m' := by
  dsimp only [DsScrMem, BwenDsOutMem] at hm
  rw [array64_cell_out outPtr out0.toWords 19 (show 19 < 21 from by decide)] at hm
  refine ⟨_, fperm% hm, fun cnt m' hm' => ?_⟩
  have hset : out0.toWords.set 19 cnt =
      ({ out0 with screenedCount := cnt } : BwenDsOutStruct).toWords := rfl
  dsimp only [BwenDsOutMem]
  rw [← hset, ← array64_cell_in outPtr out0.toWords 19 cnt (show 19 < 21 from by decide)]
  exact fperm% hm'

private theorem dsScr_focus_entry {sc : List (BitVec 8)} {m : Mem 64}
    (hm : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R sc m) :
    ∃ R0 : Mem 64 → Prop,
      (cell64 (probPtr + 8#64) ps.p ⋆ cell64 (probPtr + 16#64) ps.nGroups ⋆
        array (t := i8) scrPtr sc ⋆ cell64 (outPtr + 24#64) out0.rad_hi ⋆
        cell64 (outPtr + 152#64) out0.screenedCount ⋆ R0) m ∧
      ∀ (cnt : BitVec 64) (m' : Mem 64),
        (cell64 (probPtr + 8#64) ps.p ⋆ cell64 (probPtr + 16#64) ps.nGroups ⋆
          array (t := i8) scrPtr sc ⋆ cell64 (outPtr + 24#64) out0.rad_hi ⋆
          cell64 (outPtr + 152#64) cnt ⋆ R0) m' →
        (ProbMem probPtr ps pb ⋆ array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆
          array64 cnPtr cnWs ⋆ array (t := i8) scrPtr sc ⋆
          BwenDsOutMem outPtr { out0 with screenedCount := cnt } ⋆ R) m' := by
  dsimp only [DsScrMem, ProbMem, BwenDsOutMem] at hm
  rw [bwenProbMem_eq_cells,
    array64_cell_out outPtr out0.toWords 19 (show 19 < 21 from by decide),
    array64_cell_out outPtr (out0.toWords.take 19) 3 (show 3 < 19 from by decide)] at hm
  refine ⟨_, fperm% hm, fun cnt m' hm' => ?_⟩
  have hset : out0.toWords.set 19 cnt =
      ({ out0 with screenedCount := cnt } : BwenDsOutStruct).toWords := rfl
  dsimp only [ProbMem, BwenDsOutMem]
  rw [bwenProbMem_eq_cells, ← hset,
    ← array64_cell_in outPtr out0.toWords 19 cnt (show 19 < 21 from by decide),
    array64_cell_out outPtr (out0.toWords.take 19) 3 (show 3 < 19 from by decide)]
  exact fperm% hm'

/-! ### Branch 1: BWEN Coordinate Screening Loop (`dsScrBwenSub`) -/

private theorem ds_scr_bwen_wp {Jout : Cont []} {g0 g1 : BitVec 64}
    {scr0 : List (BitVec 8)} {m0 : Mem 64}
    (hScrCoord : Γ.Has "bwen_ds_screen_coord_bwen" bwenDsScreenCoordBwenSpec)
    (hMeta : ValidatedMeta ps pb)
    (hvloL : vloWs.length = ps.p.toNat) (hvhiL : vhiWs.length = ps.p.toNat)
    (hcnL : cnWs.length = ps.p.toNat) (hscr0L : scr0.length = ps.p.toNat)
    (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ ps.p.toNat)
    (hm0 : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R scr0 m0)
    (hDone : ∀ m1 : Mem 64,
      DsScrInv probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R m1 →
      Jout () m1) :
    wp Γ Q X (dsScrBwenSub probPtr vloPtr vhiPtr cnPtr scrPtr outPtr g0 g1 (Jout, ())) m0 := by
  dsimp only [dsScrBwenSub]
  have hp58 := p_lt_pow58 hMeta
  have hg1_58 := Nat.lt_of_le_of_lt hg1p hp58
  refine wp_loop_inv (ts := [i64])
    (fun (j, ()) mJ => j.toNat ≤ g1.toNat ∧
      DsScrInv probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R mJ)
    (fun (j, ()) _ => g1.toNat - j.toNat)
    (fun Jl hJl => by sym => fsteps_nogrp; tactic => exact ⟨hg01, scr0, hscr0L, hm0⟩)
    (fun Jl (j, ()) mJ hinvJ ihJ => ?_)
  clear hm0
  rcases hinvJ with ⟨hjLe, sc, hscL, hmJ⟩
  have hDoneJ : Jout () mJ := hDone mJ ⟨sc, hscL, hmJ⟩
  obtain ⟨Rb, hmB, hBack⟩ := dsScr_focus_bwen hmJ
  clear hmJ
  sym =>
    fsteps
    · ftactic =>
        have hjLt : j.toNat < g1.toNat := by assumption
        have hjP : j.toNat < ps.p.toNat := Nat.lt_of_lt_of_le hjLt hg1p
        obtain ⟨Rf, hmPack⟩ := dsScr_ro_bwen_call (hBack sc mJ hmB)
        refine head_wp_call
          (vs := (probPtr, j, vloWs[j.toNat]'(hvloL.symm ▸ hjP),
            vhiWs[j.toNat]'(hvhiL.symm ▸ hjP), cnWs[j.toNat]'(hcnL.symm ▸ hjP), outPtr, ())) rfl
          (hScrCoord _ mJ _ X ⟨ps, pb, out0, Rf, hmPack, hMeta, hjP, fun scNew => ?_⟩)
        clear hmPack
        set_option framecalc.foldPk true in set_option framecalc.normIdx true in
        sym =>
          fsteps
          · tactic => exact bv64_dec58 hjLt hg1_58
          · tactic =>
              refine ⟨bv64_le58 hjLt hg1_58, _, Eq.trans (by assumption) hscL, ?_⟩
              exact hBack _ _ (by fperm)
    · tactic => exact bv64_dec58 (by assumption) hg1_58
    · tactic => exact ⟨bv64_le58 (by assumption) hg1_58, sc, hscL, hBack sc mJ hmB⟩
    · tactic => exact hDoneJ

/-! ### Branch 2: Group-SGL Screening Loop (`dsScrSglSc0Sub` / `dsScrSglSub`) -/

private theorem ds_scr_sgl_sc0_wp {Jsc : Cont [.bool, f64]} {radHi gsq j cn : BitVec 64}
    {azo1 : Bool} {sc : List (BitVec 8)} {mJ : Mem 64}
    (hCaps : DsScrCaps Γ) (hMeta : ValidatedMeta ps pb)
    (hvloL : vloWs.length = ps.p.toNat) (hvhiL : vhiWs.length = ps.p.toNat)
    (hscL : sc.length = ps.p.toNat) (hjLt : j.toNat < ps.p.toNat)
    (hmJ : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R sc mJ)
    (hDone : ∀ (azo2 : Bool) (gsq2 : BitVec 64) (m2 : Mem 64),
      DsScrInv probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R m2 →
      Jsc (azo2, gsq2, ()) m2) :
    wp Γ Q X (dsScrSglSc0Sub probPtr vloPtr vhiPtr scrPtr radHi gsq j azo1
      (Jsc, ()) cn) mJ := by
  dsimp only [dsScrSglSc0Sub]
  obtain ⟨hAddHi, hSubLo, hSubHi, hMulHi, _, _, _⟩ := hCaps
  obtain ⟨hlpL, hlnL, _, hloL, hhiL, hp58⟩ := meta_col_lens hMeta
  have hInvJ :
      DsScrInv probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R mJ :=
    ⟨sc, hscL, hmJ⟩
  obtain ⟨Rsgl, hmPackSgl, hRestSgl⟩ := dsScr_focus_cols hmJ
  clear hmJ
  refine wp_join_group (ts := [.bool, f64])
    (fun _ m2 =>
      DsScrInv probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R m2)
    (fun _ _ _ h2 => by sym => fsteps_nogrp; tactic => exact h2)
    (fun Ja hJa => by
      sym =>
        fsteps_nogrp
        all_goals ftactic => try exact hInvJ
        · fcall hMulHi; rename_i _ _
          fsteps_nogrp
          fcall hSubLo; rename_i _ _
          fsteps_nogrp
          fcall hAddHi; rename_i _ _
          fsteps_nogrp
          ftactic =>
            refine wp_join_group (ts := [.bool, f64])
              (fun _ m3 =>
                DsScrInv probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R m3)
              (fun _ _ m3 h3 => by sym => fsteps_nogrp; tactic => exact h3)
              (fun Jf3 hJf3 => by
                sym =>
                  fsteps_nogrp
                  all_goals ftactic => try exact hInvJ
                  · ftactic =>
                      refine wp_join0
                        (DsScrInv probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb
                          vloWs vhiWs cnWs out0 R)
                        (fun _ m1 ⟨sc1, hL1, hm1⟩ => by
                          clear hmPackSgl hRestSgl
                          obtain ⟨_, hmSoft⟩ := dsScr_ro_lp_ln hm1
                          sym =>
                            fjoin_same
                            · fsteps_nogrp
                              fcall hMulHi; rename_i _ _
                              fsteps_nogrp
                              fcall hAddHi; rename_i _ _
                              fsteps_nogrp
                              tactic => exact ⟨sc1, hL1, hm1⟩
                            · fsteps_nogrp
                              fcall hSubHi; rename_i _ _
                              fsteps_nogrp
                              fcall hSubHi; rename_i _ _
                              fsteps_nogrp
                              ftactic => clear hmSoft hm1 hL1 hDone
                              fjoin0_same
                              · fsteps_nogrp
                              · fsteps_nogrp
                                all_goals try (fjoin_same; all_goals fsteps))
                        (fun Jps hJps => by
                          set_option framecalc.foldPk true in set_option framecalc.normIdx true in
                          sym =>
                            fsteps_nogrp
                            all_goals ftactic =>
                              first
                              | exact hInvJ
                              | (refine ⟨_, Eq.trans (by assumption) hscL, hRestSgl _ _ ?_⟩
                                 fperm))))

private theorem ds_scr_sgl_wp {Jout : Cont []} {g0 g1 radHi gw : BitVec 64}
    {scr0 : List (BitVec 8)} {m0 : Mem 64}
    (hCaps : DsScrCaps Γ) (hMeta : ValidatedMeta ps pb)
    (hvloL : vloWs.length = ps.p.toNat) (hvhiL : vhiWs.length = ps.p.toNat)
    (hcnL : cnWs.length = ps.p.toNat) (hscr0L : scr0.length = ps.p.toNat)
    (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ ps.p.toNat)
    (hm0 : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R scr0 m0)
    (hDone : ∀ m1 : Mem 64,
      DsScrInv probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R m1 →
      Jout () m1) :
    wp Γ Q X (dsScrSglSub probPtr vloPtr vhiPtr cnPtr scrPtr radHi g0 g1 gw (Jout, ())) m0 := by
  dsimp only [dsScrSglSub]
  obtain ⟨_, _, hrhoL, hloL, hhiL, hp58⟩ := meta_col_lens hMeta
  have hg1_58 := Nat.lt_of_le_of_lt hg1p hp58
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [.bool, f64, i64])
        (fun (_, _, j, ()) mJ => j.toNat ≤ g1.toNat ∧
          DsScrInv probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R mJ)
        (fun (_, _, j, ()) _ => g1.toNat - j.toNat)
        (fun Jl hJl => by sym => fsteps_nogrp; tactic => exact ⟨hg01, scr0, hscr0L, hm0⟩)
        (fun Jl (azo, gsq, j, ()) mJ hinvJ ihJ => ?_)
      clear hm0
      rcases hinvJ with ⟨hjLe, sc, hscL, hmJ⟩
      obtain ⟨_, hmPackSgl⟩ := dsScr_ro_sgl_outer hmJ
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hjLt : j.toNat < g1.toNat := by assumption
            have hStepJ : ∀ (azo' : Bool) (gsq' : BitVec 64) (m' : Mem 64),
                DsScrInv probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb
                  vloWs vhiWs cnWs out0 R m' →
                Jl (azo', gsq', j + 1#64, ()) m' := fun azo' gsq' m' hInv' =>
              ihJ (azo', gsq', j + 1#64, ()) m' (bv64_dec58 hjLt hg1_58)
                ⟨bv64_le58 hjLt hg1_58, hInv'⟩
            sym =>
              fstep
              ftactic =>
                have hAzoCont : ∀ azo1 : Bool, J (azo1, ()) mJ := fun azo1 => by
                  apply hJ (azo1, ()) mJ
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_group (ts := [.bool, f64])
                        (fun _ m2 =>
                          DsScrInv probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb
                            vloWs vhiWs cnWs out0 R m2)
                        (fun _ (azo2, gsq2, ()) m2 h2 => by
                          sym => fsteps_nogrp; tactic => exact hStepJ azo2 gsq2 m2 h2)
                        (fun Jsc hJsc => by
                          sym =>
                            fsteps_nogrp
                            · fsplit_wp (ds_scr_sgl_sc0_wp hCaps hMeta hvloL hvhiL hscL
                                (Nat.lt_of_lt_of_le hjLt hg1p) hmJ
                                fun azo2 gsq2 m2 h2 => hJsc (azo2, gsq2, ()) m2 h2)
                            · fsteps; all_goals tactic => exact ⟨sc, hscL, hmJ⟩)
                clear hJ
                sym =>
                  fsteps
                  all_goals ftactic => try (guard_target = J _ mJ; exact hAzoCont _)
        · ftactic =>
            clear hmPackSgl
            have hDoneJ : Jout () mJ := hDone mJ ⟨sc, hscL, hmJ⟩
            have hSqrtHi := hCaps.2.2.2.2.1
            sym =>
              fsteps
              all_goals ftactic => try (guard_target = Jout () mJ; exact hDoneJ)
              · fcall hSqrtHi; rename_i _ _
                fsteps_nogrp
                all_goals ftactic => try (guard_target = Jout () mJ; exact hDoneJ)
                · ftactic =>
                    refine wp_loop_inv (ts := [i64])
                      (fun (j2, ()) m2 => j2.toNat ≤ g1.toNat ∧
                        DsScrInv probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb
                          vloWs vhiWs cnWs out0 R m2)
                      (fun (j2, ()) _ => g1.toNat - j2.toNat)
                      (fun Jz hJz => by
                        sym => fsteps_nogrp; tactic => exact ⟨hg01, sc, hscL, hmJ⟩)
                      (fun Jz (j2, ()) m2 hinv2 ih2 => ?_)
                    clear hmJ
                    rcases hinv2 with ⟨hj2Le, sc2, hsc2L, hm2⟩
                    have hDone2 : Jout () m2 := hDone m2 ⟨sc2, hsc2L, hm2⟩
                    obtain ⟨Rz, hm2U, hBack⟩ := dsScr_focus_scr hm2
                    clear hm2
                    set_option framecalc.foldPk true in set_option framecalc.normIdx true in
                    sym =>
                      fsteps
                      · tactic => exact bv64_dec58 (by assumption) hg1_58
                      · tactic =>
                          refine ⟨bv64_le58 (by assumption) hg1_58, _,
                            Eq.trans (by assumption) hsc2L, ?_⟩
                          exact hBack _ _ (by fperm)
                      · tactic => exact bv64_dec58 (by assumption) hg1_58
                      · tactic =>
                          exact ⟨bv64_le58 (by assumption) hg1_58, sc2, hsc2L, hBack sc2 m2 hm2U⟩
                      · tactic => exact hDone2

/-! ### Branch 3: Elitist Screening Loops (`dsScrElitistJ2Sub` / `dsScrElitistSub`) -/

private theorem ds_scr_elitist_j2_wp {Jout : Cont []} {g0 g1 radHi mgLo : BitVec 64}
    {scr0 : List (BitVec 8)} {m0 : Mem 64}
    (hCaps : DsScrCaps Γ) (hMeta : ValidatedMeta ps pb)
    (hvloL : vloWs.length = ps.p.toNat) (hvhiL : vhiWs.length = ps.p.toNat)
    (hcnL : cnWs.length = ps.p.toNat) (hscr0L : scr0.length = ps.p.toNat)
    (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ ps.p.toNat)
    (hm0 : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R scr0 m0)
    (hDone : ∀ m1 : Mem 64,
      DsScrInv probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R m1 →
      Jout () m1) :
    wp Γ Q X (dsScrElitistJ2Sub probPtr vloPtr vhiPtr cnPtr scrPtr
      radHi g0 g1 (Jout, ()) mgLo) m0 := by
  dsimp only [dsScrElitistJ2Sub]
  obtain ⟨hAddHi, hSubLo, hSubHi, hMulHi, _, _, _⟩ := hCaps
  obtain ⟨hlpL, hlnL, _, hloL, hhiL, hp58⟩ := meta_col_lens hMeta
  have hg1_58 := Nat.lt_of_le_of_lt hg1p hp58
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (j2, ()) m2 => j2.toNat ≤ g1.toNat ∧
          DsScrInv probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R m2)
        (fun (j2, ()) _ => g1.toNat - j2.toNat)
        (fun Je hJe => by sym => fsteps_nogrp; tactic => exact ⟨hg01, scr0, hscr0L, hm0⟩)
        (fun Je (j2, ()) m2 hinv2 ih2 => ?_)
      clear hm0
      rcases hinv2 with ⟨hj2Le, sc2, hsc2L, hm2⟩
      have hInv2 :
          DsScrInv probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R m2 :=
        ⟨sc2, hsc2L, hm2⟩
      have hDone2 : Jout () m2 := hDone m2 hInv2
      obtain ⟨Re2, hm2Pack, hRestE2⟩ := dsScr_focus_cols hm2
      clear hm2
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hj2Lt : j2.toNat < g1.toNat := by assumption
            have hStepE : ∀ m' : Mem 64,
                DsScrInv probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb
                  vloWs vhiWs cnWs out0 R m' →
                Je (j2 + 1#64, ()) m' := fun m' h' =>
              ih2 (j2 + 1#64, ()) m' (bv64_dec58 hj2Lt hg1_58) ⟨bv64_le58 hj2Lt hg1_58, h'⟩
            have hStepE2 : Je (j2 + 1#64, ()) m2 := hStepE m2 hInv2
            sym =>
              fsteps_nogrp
              all_goals ftactic => try (guard_target = Je _ m2; exact hStepE2)
              · fstep
                ftactic =>
                  have hAfterE : ∀ m' : Mem 64,
                      DsScrInv probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb
                        vloWs vhiWs cnWs out0 R m' →
                      J () m' := fun m' h' => by
                    apply hJ () m'; sym => fsteps_nogrp; tactic => exact hStepE m' h'
                  have hAfterE2 : J () m2 := hAfterE m2 hInv2
                  clear hJ
                  sym =>
                    fsteps
                    all_goals ftactic => try exact hAfterE2
                    · fcall hMulHi; rename_i _ _
                      fsteps_nogrp
                      fcall hSubLo; rename_i _ _
                      fsteps_nogrp
                      fcall hAddHi; rename_i _ _
                      fsteps
                      all_goals ftactic => try exact hAfterE2
                      · fcall hSubHi; rename_i _ _
                        fsteps_nogrp
                        fcall hSubHi; rename_i _ _
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join0
                            (DsScrInv probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb
                              vloWs vhiWs cnWs out0 R)
                            (fun _ m' h' => by
                              sym => fsteps_nogrp; tactic => exact hAfterE m' h')
                            (fun Ji hJi => by
                              set_option framecalc.foldPk true in
                              set_option framecalc.normIdx true in
                              sym =>
                                fsteps_nogrp
                                all_goals ftactic =>
                                  first
                                  | exact hInv2
                                  | (refine ⟨_, Eq.trans (by assumption) hsc2L, hRestE2 _ _ ?_⟩
                                     fperm))
        · tactic => exact hDone2

private theorem ds_scr_elitist_wp {Jout : Cont []} {g0 g1 radHi : BitVec 64}
    {scr0 : List (BitVec 8)} {m0 : Mem 64}
    (hCaps : DsScrCaps Γ) (hMeta : ValidatedMeta ps pb)
    (hvloL : vloWs.length = ps.p.toNat) (hvhiL : vhiWs.length = ps.p.toNat)
    (hcnL : cnWs.length = ps.p.toNat) (hscr0L : scr0.length = ps.p.toNat)
    (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ ps.p.toNat)
    (hm0 : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R scr0 m0)
    (hDone : ∀ m1 : Mem 64,
      DsScrInv probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R m1 →
      Jout () m1) :
    wp Γ Q X (dsScrElitistSub probPtr vloPtr vhiPtr cnPtr scrPtr
      radHi g0 g1 (Jout, ())) m0 := by
  dsimp only [dsScrElitistSub]
  obtain ⟨hlpL, hlnL, _, _, _, hp58⟩ := meta_col_lens hMeta
  have hg1_58 := Nat.lt_of_le_of_lt hg1p hp58
  refine wp_join_same_uncond (ts := [f64])
    (fun _ (mgLo, ()) => by
      fsplit_wp (ds_scr_elitist_j2_wp hCaps hMeta hvloL hvhiL hcnL hscr0L hg01 hg1p hm0 hDone))
    (fun Jmg hJmg => by
      obtain ⟨hAddHi, hSubLo, _, hMulHi, _, hPure, _⟩ := hCaps
      obtain ⟨Rf, hmPack⟩ := dsScr_ro_probMem hm0
      refine head_wp_call (vs := (probPtr, g0, g1, ())) rfl
        (hPure _ m0 _ X ⟨ps, pb, Rf, hmPack, hMeta, hg01, hg1p, fun _ _ => ?_⟩)
      clear hmPack
      obtain ⟨_, hm0Pack⟩ := dsScr_ro_elitist hm0
      clear hm0
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_loop_inv_same (ts := [f64, i64])
            (fun (_, k, ()) => k.toNat ≤ g1.toNat)
            (fun (_, k, ()) => g1.toNat - k.toNat)
            (fun Jk hJk => by sym => fsteps_nogrp; tactic => exact hg01)
            (fun Jk (mg, k, ()) hinvK ihK => ?_)
          sym =>
            fsteps_nogrp
            ftactic =>
              have hkLt : k.toNat < g1.toNat := by assumption
              have hStepK : ∀ mg', Jk (mg', k + 1#64, ()) m0 := fun mg' =>
                ihK (mg', k + 1#64, ()) (bv64_dec58 hkLt hg1_58) (bv64_le58 hkLt hg1_58)
              sym =>
                fstep
                ftactic =>
                  have hAfterK : ∀ mg', J (mg', ()) m0 := fun mg' => by
                    apply hJ (mg', ()) m0; sym => fsteps_nogrp; tactic => exact hStepK mg'
                  clear hJ
                  sym =>
                    fsteps
                    all_goals ftactic => try (guard_target = J _ m0; exact hAfterK _)
                    · fcall hMulHi; rename_i _ _
                      fsteps_nogrp
                      fcall hSubLo; rename_i _ _
                      fsteps_nogrp
                      fcall hAddHi; rename_i _ _
                      fsteps
                      all_goals ftactic => try (guard_target = J _ m0; exact hAfterK _)
                      · fcall hSubLo; rename_i _ _
                        fsteps_nogrp
                        fcall hSubLo; rename_i _ _
                        fsteps_nogrp
                        ftactic => clear hm0Pack hStepK hJmg
                        fjoin_same
                        · fjoin_same
                          · fsteps; all_goals tactic => exact hAfterK _
                          · fsteps
                        · fsteps)

/-! ### Group Dispatcher (`dsScrDispatchSub`), Group Steps & Main Loop -/

private theorem ds_scr_dispatch_wp {Jout : Cont []} {g0 g1 radHi gw : BitVec 64} {kd : BitVec 32}
    {scr0 : List (BitVec 8)} {m0 : Mem 64}
    (hCaps : DsScrCaps Γ) (hMeta : ValidatedMeta ps pb)
    (hvloL : vloWs.length = ps.p.toNat) (hvhiL : vhiWs.length = ps.p.toNat)
    (hcnL : cnWs.length = ps.p.toNat) (hscr0L : scr0.length = ps.p.toNat)
    (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ ps.p.toNat)
    (hm0 : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R scr0 m0)
    (hDone : ∀ m1 : Mem 64,
      DsScrInv probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R m1 →
      Jout () m1) :
    wp Γ Q X (dsScrDispatchSub probPtr vloPtr vhiPtr cnPtr scrPtr outPtr
      radHi g0 g1 kd gw (Jout, ())) m0 := by
  dsimp only [dsScrDispatchSub]
  sym =>
    fstep
    ftactic =>
      have hBwen : ∀ m',
          DsScrInv probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R m' →
          J () m' := fun m' ⟨sc', hl', hm'⟩ => by
        apply hJ () m'
        fsplit_wp (ds_scr_bwen_wp hCaps.2.2.2.2.2.2 hMeta hvloL hvhiL hcnL hl' hg01 hg1p hm' hDone)
      clear hJ
      sym =>
        fsteps_nogrp
        · tactic => exact ⟨scr0, hscr0L, hm0⟩
        · tactic => exact ⟨scr0, hscr0L, hm0⟩
        · fstep
          ftactic =>
            have hJ2Done : ∀ m1,
                DsScrInv probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb
                  vloWs vhiWs cnWs out0 R m1 →
                J () m1 := fun m1 h1 => by apply hJ () m1; sym => fsteps; tactic => exact h1
            clear hJ
            sym =>
              fsteps_nogrp
              · fsplit_wp (ds_scr_sgl_wp hCaps hMeta hvloL hvhiL hcnL hscr0L hg01 hg1p hm0 hJ2Done)
              · fstep
                ftactic =>
                  have hJ3Done : ∀ m1,
                      DsScrInv probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb
                        vloWs vhiWs cnWs out0 R m1 →
                      J () m1 := fun m1 h1 => by apply hJ () m1; sym => fsteps; tactic => exact h1
                  clear hJ
                  sym =>
                    fsteps_nogrp
                    · fsplit_wp (ds_scr_elitist_wp hCaps hMeta hvloL hvhiL hcnL hscr0L
                        hg01 hg1p hm0 hJ3Done)
                    · tactic => exact ⟨scr0, hscr0L, hm0⟩

private theorem ds_scr_grp_step_t1_wp {Jg : Cont [i64]} {g : BitVec 64}
    {scrCur : List (BitVec 8)} {mG : Mem 64}
    (hCaps : DsScrCaps Γ) (hMeta : ValidatedMeta ps pb)
    (hvloL : vloWs.length = ps.p.toNat) (hvhiL : vhiWs.length = ps.p.toNat)
    (hcnL : cnWs.length = ps.p.toNat) (hscrCurL : scrCur.length = ps.p.toNat)
    (hng0 : ps.nGroups = 0#64)
    (hmG : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb
      vloWs vhiWs cnWs out0 R scrCur mG)
    (hStep : ∀ m1 : Mem 64,
      DsScrInv probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R m1 →
      Jg (g + 1#64, ()) m1) :
    wp Γ Q X (dsScrGrpBodySub probPtr vloPtr vhiPtr cnPtr scrPtr outPtr
      out0.rad_hi (Jg, ()) g) mG := by
  dsimp only [dsScrGrpBodySub]
  obtain ⟨_, hmGPack⟩ := dsScr_ro_prob hmG
  refine wp_join_same (ts := [i64]) (fun xs => xs = (0#64, ())) ?_ ?_
  · rintro _ _ rfl
    refine wp_join_same (ts := [i64]) (fun xs => xs = (ps.p, ())) ?_ ?_
    · rintro _ _ rfl
      refine wp_join_same_uncond (ts := [i32]) ?_ ?_
      · intro _ (kd, ())
        refine wp_join_same_uncond (ts := [f64]) ?_ ?_
        · intro _ (gw, ())
          refine wp_join0
            (DsScrInv probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R)
            (fun _ _ h5 => by sym => fsteps_nogrp; tactic => exact h5)
            (fun Jd hJd => by
              fsplit_wp (ds_scr_dispatch_wp hCaps hMeta hvloL hvhiL hcnL hscrCurL
                (Nat.zero_le _) (Nat.le_refl _) hmG hJd))
        · intro Jw hJw; sym => fsteps_nogrp
      · intro Jk hJk; sym => fsteps_nogrp
    · intro J1 hJ1; sym => fsteps_nogrp; tactic => exact rfl
  · intro J0 hJ0; sym => fsteps_nogrp; tactic => exact rfl

set_option framecalc.normIdx true in
private theorem ds_scr_grp_step_t2_wp {Jg : Cont [i64]} {g : BitVec 64}
    {scrCur : List (BitVec 8)} {mG : Mem 64}
    (hCaps : DsScrCaps Γ) (hMeta : ValidatedMeta ps pb)
    (hvloL : vloWs.length = ps.p.toNat) (hvhiL : vhiWs.length = ps.p.toNat)
    (hcnL : cnWs.length = ps.p.toNat) (hscrCurL : scrCur.length = ps.p.toNat)
    (hngNe : ps.nGroups ≠ 0#64) (hgLt : g.toNat < psEffNg ps)
    (hmG : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb
      vloWs vhiWs cnWs out0 R scrCur mG)
    (hStep : ∀ m1 : Mem 64,
      DsScrInv probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R m1 →
      Jg (g + 1#64, ()) m1) :
    wp Γ Q X (dsScrGrpBodySub probPtr vloPtr vhiPtr cnPtr scrPtr outPtr
      out0.rad_hi (Jg, ()) g) mG := by
  dsimp only [dsScrGrpBodySub]
  have hGrpBds := psGrp_bounds_of_meta hMeta hgLt
  have hneN : ps.nGroups.toNat ≠ 0 := fun h => hngNe (BitVec.eq_of_toNat_eq h)
  have hG := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (Nat.pos_of_ne_zero hneN)
  have hF : (ps.nGroups.toNat == 0) = false := beq_false_of_ne hneN
  have hgLtN : g.toNat < ps.nGroups.toNat := by
    simp only [psEffNg, hF, Bool.false_eq_true, ↓reduceIte] at hgLt; exact hgLt
  have hgpL := hG.2.2.2.1; have hgkL := hG.2.2.2.2.1; have hgwL := hG.2.2.2.2.2.1
  have hng58 : ps.nGroups.toNat < 2 ^ 58 :=
    Nat.lt_of_le_of_lt hMeta.2.2.2.2.1 (p_lt_pow58 hMeta)
  have hgPtr0 : g.toNat < pb.gPtrWs.length := hgpL.symm ▸ Nat.lt_succ_of_lt hgLtN
  have hgPtr1 : g.toNat + 1 < pb.gPtrWs.length := hgpL.symm ▸ Nat.add_lt_add_right hgLtN 1
  let g0Bv := BitVec.zeroExtend 64 (pb.gPtrWs[g.toNat]'hgPtr0)
  let g1Bv := BitVec.zeroExtend 64 (pb.gPtrWs[g.toNat + 1]'hgPtr1)
  have hg0E : g0Bv.toNat = psGrpStart ps pb g.toNat := by
    simp only [g0Bv, psGrpStart, hF, Bool.false_eq_true, ↓reduceIte]
    exact bv32_zext64_getElem_toNat hgPtr0
  have hg1E : g1Bv.toNat = psGrpEnd ps pb g.toNat := by
    simp only [g1Bv, psGrpEnd, hF, Bool.false_eq_true, ↓reduceIte]
    exact bv32_zext64_getElem_toNat hgPtr1
  obtain ⟨_, hmGPack⟩ := dsScr_ro_grp hngNe hmG
  refine wp_join_same (ts := [i64]) (fun xs => xs = (g0Bv, ())) ?_ ?_
  · rintro _ _ rfl
    refine wp_join_same (ts := [i64]) (fun xs => xs = (g1Bv, ())) ?_ ?_
    · rintro _ _ rfl
      refine wp_join_same_uncond (ts := [i32]) ?_ ?_
      · intro _ (kd, ())
        refine wp_join_same_uncond (ts := [f64]) ?_ ?_
        · intro _ (gw, ())
          refine wp_join0
            (DsScrInv probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R)
            (fun _ _ h5 => by sym => fsteps_nogrp; tactic => exact h5)
            (fun Jd hJd => by
              fsplit_wp (ds_scr_dispatch_wp hCaps hMeta hvloL hvhiL hcnL hscrCurL
                (hg0E.symm ▸ hg1E.symm ▸ Nat.le_of_lt hGrpBds.1)
                (hg1E.symm ▸ hGrpBds.2) hmG hJd))
        · intro Jw hJw; sym => fsteps_nogrp
      · intro Jk hJk; sym => fsteps_nogrp
    · intro J1 hJ1; sym => fsteps_nogrp; tactic => exact rfl
  · intro J0 hJ0; sym => fsteps_nogrp; tactic => exact rfl

private theorem ds_scr_main_loop_wp {ngBv : BitVec 64} {scrBs : List (BitVec 8)} {mem : Mem 64}
    (hCaps : DsScrCaps Γ) (hMeta : ValidatedMeta ps pb)
    (hvloL : vloWs.length = ps.p.toNat) (hvhiL : vhiWs.length = ps.p.toNat)
    (hcnL : cnWs.length = ps.p.toNat) (hscrL : scrBs.length = ps.p.toNat)
    (hngToNat : ngBv.toNat = psEffNg ps)
    (hmU : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb
      vloWs vhiWs cnWs out0 R scrBs mem)
    (hQ : ∀ (cnt : BitVec 64) (scr' : List (BitVec 8)) (out' : BwenDsOutStruct) (m' : Mem 64),
      scr'.length = ps.p.toNat →
      out'.D_lo = out0.D_lo → out'.P_hi = out0.P_hi → out'.gap_hi = out0.gap_hi →
      out'.rad_hi = out0.rad_hi → out'.certified = out0.certified →
      out'.errCode = out0.errCode → out'.screenedCount = cnt →
      (ProbMem probPtr ps pb ⋆ array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆
        array64 cnPtr cnWs ⋆ array (t := i8) scrPtr scr' ⋆ BwenDsOutMem outPtr out' ⋆ R) m' →
      Q (cnt, ()) m') :
    wp Γ Q X (dsScrMainLoopSub probPtr vloPtr vhiPtr cnPtr scrPtr outPtr
      ps.p out0.rad_hi ngBv) mem := by
  dsimp only [dsScrMainLoopSub]
  have hp58 := p_lt_pow58 hMeta
  have hEff58 : psEffNg ps < 2 ^ 58 := Nat.lt_of_le_of_lt (psEffNg_le_p hMeta) hp58
  refine wp_loop_inv (ts := [i64])
    (fun (g, ()) mG => g.toNat ≤ psEffNg ps ∧
      DsScrInv probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R mG)
    (fun (g, ()) _ => psEffNg ps - g.toNat)
    (fun Jg hJg => by sym => fsteps_nogrp; tactic => exact ⟨Nat.zero_le _, scrBs, hscrL, hmU⟩)
    (fun Jg (g, ()) mG hinvG ihG => ?_)
  clear hmU
  rcases hinvG with ⟨hgLe, scrCur, hscrCurL, hmG⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hgLt : g.toNat < psEffNg ps := hngToNat ▸ (by assumption)
        have hStepG : ∀ m1,
            DsScrInv probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb vloWs vhiWs cnWs out0 R m1 →
            Jg (g + 1#64, ()) m1 := fun m1 h1 =>
          ihG (g + 1#64, ()) m1 (bv64_dec58 hgLt hEff58) ⟨bv64_le58 hgLt hEff58, h1⟩
        by_cases hng0 : ps.nGroups = 0#64
        · fsplit_wp (ds_scr_grp_step_t1_wp hCaps hMeta hvloL hvhiL hcnL hscrCurL hng0 hmG hStepG)
        · fsplit_wp
            (ds_scr_grp_step_t2_wp hCaps hMeta hvloL hvhiL hcnL hscrCurL hng0 hgLt hmG hStepG)
    · ftactic =>
        obtain ⟨Rexit, hmExit, hExit⟩ := dsScr_focus_out_scr hmG
        clear hmG
        refine wp_loop_inv_same (ts := [i64, i64])
          (fun (_, j, ()) => j.toNat ≤ ps.p.toNat)
          (fun (_, j, ()) => ps.p.toNat - j.toNat)
          (fun Jc hJc => by sym => fsteps_nogrp; tactic => exact Nat.zero_le _)
          (fun Jc (tot, j, ()) hinvC ihC => ?_)
        sym =>
          fsteps
          · tactic => exact bv64_dec58 (by assumption) hp58
          · tactic => exact bv64_le58 (by assumption) hp58
          · tactic => exact bv64_dec58 (by assumption) hp58
          · tactic => exact bv64_le58 (by assumption) hp58
          · tactic =>
              exact hQ tot scrCur { out0 with screenedCount := tot } _ hscrCurL
                rfl rfl rfl rfl rfl rfl rfl (hExit tot _ (by fperm))

end ScrProofs

/-! ## 4. Public Entry Theorem (`bwen_ds_screen_cached_wp`) -/

public theorem bwen_ds_screen_cached_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hPure : Γ.Has "bwen_ds_group_is_pure" bwenDsGroupIsPureSpec)
    (hScrCoord : Γ.Has "bwen_ds_screen_coord_bwen" bwenDsScreenCoordBwenSpec) :
    ∀ xs m Q X, bwenDsScreenCachedSpec xs m Q X →
      Func.wp Γ bwen_ds_screen_cached_body xs m Q X := by
  rintro ⟨probPtr, vloPtr, vhiPtr, cnPtr, scrPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, vloWs, vhiWs, cnWs, scrBs, out0, R, hm, hMeta, hvloL, hvhiL, hcnL, hscrL, hQ⟩
  dsimp only [Func.wp, bwen_ds_screen_cached_body]
  have hCaps : DsScrCaps Γ := ⟨hAddHi, hSubLo, hSubHi, hMulHi, hSqrtHi, hPure, hScrCoord⟩
  have hp58 := p_lt_pow58 hMeta
  have hmU : DsScrMem probPtr vloPtr vhiPtr cnPtr scrPtr outPtr ps pb
      vloWs vhiWs cnWs out0 R scrBs mem := hm
  obtain ⟨R0, hmPack0, hExit0⟩ := dsScr_focus_entry hmU
  clear hm
  sym =>
    fsteps_nogrp
    fstep
    ftactic =>
      have hJret : J () mem := by
        apply hJ () mem
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_loop_inv_same (ts := [i64, i64])
              (fun (_, j, ()) => j.toNat ≤ ps.p.toNat)
              (fun (_, j, ()) => ps.p.toNat - j.toNat)
              (fun Jc hJc => by sym => fsteps_nogrp; tactic => exact Nat.zero_le _)
              (fun Jc (cnt, j, ()) hinvC ihC => ?_)
            sym =>
              fsteps
              · tactic => exact bv64_dec58 (by assumption) hp58
              · tactic => exact bv64_le58 (by assumption) hp58
              · tactic => exact bv64_dec58 (by assumption) hp58
              · tactic => exact bv64_le58 (by assumption) hp58
              · tactic =>
                  exact hQ cnt scrBs { out0 with screenedCount := cnt } _ hscrL
                    rfl rfl rfl rfl rfl rfl rfl (hExit0 cnt _ (by fperm))
      clear hJ
      sym =>
        fsteps_nogrp
        fstep
        ftactic =>
          have hJng : ∀ ngBv : BitVec 64, ngBv.toNat = psEffNg ps → J (ngBv, ()) mem := by
            intro ngBv hngToNat
            apply hJ (ngBv, ()) mem
            clear hJret
            fsplit_wp (ds_scr_main_loop_wp hCaps hMeta hvloL hvhiL hcnL hscrL hngToNat hmU hQ)
          clear hJ
          sym =>
            fsteps_nogrp
            · tactic =>
                have h0 : ps.nGroups = 0#64 := by assumption
                rw [psEffNg, h0]; rfl
            · tactic =>
                have hne : ps.nGroups ≠ 0#64 := by assumption
                have hF : (ps.nGroups.toNat == 0) = false :=
                  beq_false_of_ne fun h => hne (BitVec.eq_of_toNat_eq h)
                simp only [psEffNg, hF, Bool.false_eq_true, ↓reduceIte]

#assert_std3 bwen_ds_screen_cached_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.ScreenCached
