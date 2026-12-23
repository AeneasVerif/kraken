/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAlg
public import LeanQbe.T.Examples.BRep.Spec.VKernelAlg
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgWpBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgGcdBallWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgRatPolyWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBufHelpers
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgCycloTopHelpers
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgPolyMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgCycloMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgRealHelpers
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Cyclotomic Bracket Isolation & Top-Level `Q(cos 2pi/n)` Minpoly WPs
  (`BRep/Proofs/VKernelAlgCycloTopWp.lean`)

FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`, `0 sorry`) WP proofs:
1. `brep_vkalg_cyclo_bracket_frame_wp` (Sturm + sqrt isolating brackets for `cos(2pi/n)` & `sin`).
2. `brep_vkalg_cyclotomic_cos_minpoly_wp` (exact `Psi_n(x)` minimal polynomial & isolating frame).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Src.VKernelAlg

private theorem vk_cb_loop_upd_wp {Γ : Env}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hCopyRat : Γ.Has "brep_vkalg_copy_rat" brepVkAlgCopyRatSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr : BitVec 64}
    {dstCopyPtr dstDblPtr smPtr upPtr : BitVec 64} {vSm vUp : BitVec 64}
    {outCap : Nat} {st st5 : VkAlgArenaState}
    {psi : List VkAlgNumModel} {rCopy rDbl rmid : VkAlgRatModel}
    {mR m5 : Mem 64} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {Jif : Cont [i64]} {hc : _}
    (hWf5 : st5.Wf) (hExt05 : st.Extends st5)
    (hInDbl5 : VkAlgRatInArena st5 rDbl) (hInMid5 : VkAlgRatInArena st5 rmid)
    (hQ : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ cLo' cHi' sLo' sHi',
        vkAlgCycloBracketOk (psi.map (vkAlgNumVal st.limbs))
          (cLo'.toRat st'.limbs) (cHi'.toRat st'.limbs)
          (sLo'.toRat st'.limbs) (sHi'.toRat st'.limbs) ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgCycloFrameAt outPtr outCPtr outCap st' psi cLo' cHi' sLo' sHi' ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgCycloFrameSlot outPtr outCPtr outCap ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m') →
      Q (rc, ()) m')
    (hHeapErr : ∀ (stE : VkAlgArenaState) (mE : Mem 64),
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 16 ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap stE psi ⋆
       VkAlgRatSlot (outPtr + 32#64) ⋆ VkAlgRatSlot (outPtr + 96#64) ⋆
       VkAlgRatSlot (outPtr + 160#64) ⋆ VkAlgRatSlot (outPtr + 224#64) ⋆
       VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
       VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
       VkAlgRatAt dstCopyPtr
         (⟨{ rmid.num with pad := 0 }, { rmid.den with pad := 0 }⟩ : VkAlgRatModel) ⋆
       VkAlgRatAt dstDblPtr rDbl ⋆
       VkAlgRatSlot (ratsPtr + 768#64) ⋆ VkAlgRatSlot (ratsPtr + 832#64) ⋆
       VkAlgRatSlot (ratsPtr + 896#64) ⋆ VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ Eq mR) mE →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 16 ⋆
       VkAlgCycloFrameSlot outPtr outCPtr outCap ⋆
       VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
       VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
       VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) mE)
    (hJif : ∀ (st7 : VkAlgArenaState) (rDblNew : VkAlgRatModel) (m9 : Mem 64),
      st7.Wf → st.Extends st7 →
      VkAlgRatInArena st7 ⟨{ rmid.num with pad := 0 }, { rmid.den with pad := 0 }⟩ →
      VkAlgRatInArena st7 rDblNew →
      (⟨{ rmid.num with pad := 0 }, { rmid.den with pad := 0 }⟩ : VkAlgRatModel).toRat st7.limbs =
        rmid.toRat st5.limbs →
      rDblNew.toRat st7.limbs =
        ⟨vkAlgNumVal st5.limbs rDbl.num + vkAlgNumVal st5.limbs rDbl.num,
         vkAlgNumVal st5.limbs rmid.den⟩ →
      (cell64 smPtr vSm ⋆ cell64 upPtr vUp ⋆
       VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st7 16 ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap st7 psi ⋆
       VkAlgRatSlot (outPtr + 32#64) ⋆ VkAlgRatSlot (outPtr + 96#64) ⋆
       VkAlgRatSlot (outPtr + 160#64) ⋆ VkAlgRatSlot (outPtr + 224#64) ⋆
       VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
       VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
       VkAlgRatAt dstCopyPtr
         (⟨{ rmid.num with pad := 0 }, { rmid.den with pad := 0 }⟩ : VkAlgRatModel) ⋆
       VkAlgRatAt dstDblPtr rDblNew ⋆
       VkAlgRatSlot (ratsPtr + 768#64) ⋆ VkAlgRatSlot (ratsPtr + 832#64) ⋆
       VkAlgRatSlot (ratsPtr + 896#64) ⋆ VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ Eq mR) m9 →
      wp Γ (fun r m_out => ∃ m', (Eq m' ⋆ region smPtr 8) m_out ∧
          (fun r m_out => ∃ m', (Eq m' ⋆ region upPtr 8) m_out ∧ Q r m') r m')
        (fun f cs xs => (fun f cs xs => X f cs xs ⋆ region upPtr 8) f cs xs ⋆ region smPtr 8)
        (Expr.jump Jif (Arg.var 1#64, ())) m9)
    (hm5 : (cell64 smPtr vSm ⋆ cell64 upPtr vUp ⋆
      VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st5 12 ⋆
      VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
      VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
      VkAlgPoly1BufAt outPtr outCPtr outCap st5 psi ⋆
      VkAlgRatSlot (outPtr + 32#64) ⋆ VkAlgRatSlot (outPtr + 96#64) ⋆
      VkAlgRatSlot (outPtr + 160#64) ⋆ VkAlgRatSlot (outPtr + 224#64) ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
      VkAlgRatAt dstCopyPtr rCopy ⋆ VkAlgRatAt dstDblPtr rDbl ⋆
      VkAlgRatAt (ratsPtr + 768#64) rmid ⋆ VkAlgRatSlot (ratsPtr + 832#64) ⋆
      VkAlgRatSlot (ratsPtr + 896#64) ⋆ VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ Eq mR) m5) :
    wp Γ (fun r m_out => ∃ m', (Eq m' ⋆ region smPtr 8) m_out ∧
        (fun r m_out => ∃ m', (Eq m' ⋆ region upPtr 8) m_out ∧ Q r m') r m')
      (fun f cs xs => (fun f cs xs => X f cs xs ⋆ region upPtr 8) f cs xs ⋆ region smPtr 8)
      (Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_rat"
         (Arg.var dstCopyPtr, Arg.var (ratsPtr + 768#64), ()) fun _ =>
       Expr.let_ (op2 (OpCode.add i64) (Arg.var arenaPtr) (Arg.imm 24)) fun p1 =>
       Expr.load i64 (Arg.var p1.fst) fun ld1 =>
       Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 12)) fun p2 =>
       Expr.let_ (op2 (OpCode.mul i64) (Arg.var p2.fst) (Arg.imm 32)) fun p3 =>
       Expr.let_ (op2 (OpCode.add i64) (Arg.var ld1) (Arg.var p3.fst)) fun p4 =>
       Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_add_sub"
         (Arg.var arenaPtr, Arg.var dstDblPtr, Arg.var dstDblPtr, Arg.imm 0, Arg.var p4.fst, ())
         fun rc =>
       Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1)) fun c =>
       Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ()))
         (Expr.let_ (op2 (OpCode.add i64) (Arg.var arenaPtr) (Arg.imm 24)) fun p5 =>
          Expr.load i64 (Arg.var p5.fst) fun ld2 =>
          Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 12)) fun p6 =>
          Expr.let_ (op2 (OpCode.mul i64) (Arg.var p6.fst) (Arg.imm 32)) fun p7 =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var ld2) (Arg.var p7.fst)) fun p8 =>
          Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
            (Arg.var dstDblPtr, Arg.var p8.fst, ()) fun _ =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var dstDblPtr) (Arg.imm 32)) fun p9 =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var (ratsPtr + 768#64)) (Arg.imm 32)) fun p10 =>
          Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
            (Arg.var p9.fst, Arg.var p10.fst, ()) fun _ =>
          Expr.jump Jif (Arg.var rc.fst, ()))) m5 := by
  have hm5Hide : VkAlgHide _ := ⟨hm5⟩; clear hm5
  sym =>
  ftactic =>
    have sCp := vkAlgRatAt_to_slot_sep (fperm% hm5Hide.val : (VkAlgRatAt dstCopyPtr rCopy ⋆ _) m5)
    apply wp_call_of_spec; apply hCopyRat; dsimp only [vals, Arg.val, brepVkAlgCopyRatSpec]
    refine ⟨rmid, _, fperm% sCp, fun mF hmF =>
      vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 768#64) rmid ⋆ _) mF), ?_⟩
    intro m6 hm6; clear hm5Hide
    have hP16 := vkAlg_prefix16_close12 (fperm% hm6)
    have hLdTmp6 := (vk_ct_arena_hdr_lds (fperm% hP16)).2.2.2
    have hLim6 := vk_ct_prefix16_to_limbs (fperm% hP16)
    have hm6Hide : VkAlgHide _ := ⟨hLim6⟩; clear hm6 hP16 hLim6
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdTmp6
  fsteps_nogrp; ftactic =>
    (try dsimp only); rw [show tmpPtr + 12#64 * 32 = tmpPtr + 384#64 by rfl]
    apply vk_ct_call_add_ret (hAdd := hAdd) (hInA := hInDbl5.1) (hInB := hInDbl5.1)
    · exact fperm% hm6Hide.val
    · intro mF hmF
      have hR := (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt dstDblPtr rDbl ⋆ _) mF)).1
      exact ⟨hR, hR⟩
    · intro st7 m7 hWf7 hExt7 hmE
      exact vk_ct_stack8_exit (fperm% hmE : (cell64 smPtr _ ⋆ _) m7) fun m7' hm7' =>
        vk_ct_stack8_exit (fperm% hm7' : (cell64 upPtr _ ⋆ _) m7') fun m7'' hm7'' => by
          have sM := vkAlgRatAt_to_slot_sep
            (fperm% hm7'' : (VkAlgRatAt (ratsPtr + 768#64) rmid ⋆ _) m7'')
          have hP16 := vk_ct_limbs_to_prefix16 (fperm% sM)
          have hPsi7 := vkAlgPoly1BufAt_extends hWf5 hWf7 hExt7
            (fperm% hP16 : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m7'')
          exact hQ 5#64 st7 m7'' vkAlg_statusOk_5 hWf7 (vkAlgArenaExtends_trans hExt05 hExt7)
            (fun h => absurd h (by decide)) (fun _ => hHeapErr st7 m7'' (fperm% hPsi7))
    intro st7 dblN2 m7 hWf7 hExt7 hInDblN2 hValDblN2 hm7; clear hm6Hide
    have hLdTmp7 : loadVal m7 i64 (arenaPtr + 24#64) = some tmpPtr := by
      obtain ⟨_, hmAr7⟩ := vkAlgArenaLimbsAt_open
        (fperm% hm7 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st7 ⋆ _) m7)
      simpa using loadVal_array64 (i := 3) (by simp) (fperm% hmAr7 : (array64 arenaPtr _ ⋆ _) m7)
    have hDbO := vk_ct_ratAt_open (fperm% hm7 : (VkAlgRatAt dstDblPtr rDbl ⋆ _) m7)
    have sDbN := vkAlgNumAt_to_slot_sep (fperm% hDbO : (VkAlgNumAt dstDblPtr rDbl.num ⋆ _) m7)
    have hm7Hide : VkAlgHide _ := ⟨sDbN⟩; clear hm7 hDbO sDbN
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdTmp7
  fsteps_nogrp; ftactic =>
    (try dsimp only); rw [show tmpPtr + 12#64 * 32 = tmpPtr + 384#64 by rfl]
    apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
    refine ⟨dblN2, _, fperm% hm7Hide.val, fun mF hmF =>
      vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 384#64) dblN2 ⋆ _) mF), ?_⟩
    intro m8 hm8; clear hm7Hide
    have s12 := vkAlgNumAt_to_slot_sep (fperm% hm8 : (VkAlgNumAt (tmpPtr + 384#64) dblN2 ⋆ _) m8)
    have sDbD := vkAlgNumAt_to_slot_sep
      (fperm% s12 : (VkAlgNumAt (dstDblPtr + 32#64) rDbl.den ⋆ _) m8)
    have hm8Hide : VkAlgHide _ := ⟨sDbD⟩; clear hm8 s12 sDbD
  fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
    refine ⟨rmid.den, _, fperm% hm8Hide.val, fun mF hmF =>
      (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 768#64) rmid ⋆ _) mF)).2, ?_⟩
    intro m9 hm9; clear hm8Hide
    have hDbC := vk_ct_ratAt_close (fperm% hm9 :
      (VkAlgNumAt dstDblPtr _ ⋆ VkAlgNumAt (dstDblPtr + 32#64) _ ⋆ _) m9)
    have sM := vkAlgRatAt_to_slot_sep (fperm% hDbC : (VkAlgRatAt (ratsPtr + 768#64) rmid ⋆ _) m9)
    have hP16 := vk_ct_limbs_to_prefix16 (fperm% sM)
    have hPsi7 := vkAlgPoly1BufAt_extends hWf5 hWf7 hExt7
      (fperm% hP16 : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m9)
    obtain ⟨hInMid7, hMidEq7'⟩ := vkAlgRatInArena_extends hWf5 hWf7 hExt7 hInMid5
    have hMidN7 : vkAlgNumVal st7.limbs rmid.num = vkAlgNumVal st5.limbs rmid.num :=
      congrArg VkAlgRat.num hMidEq7'
    have hMidD7 : vkAlgNumVal st7.limbs rmid.den = vkAlgNumVal st5.limbs rmid.den :=
      congrArg VkAlgRat.den hMidEq7'
    have hInDbl7 : VkAlgRatInArena st7 ⟨{ dblN2 with pad := 0 }, { rmid.den with pad := 0 }⟩ :=
      ⟨vkAlgNumInArena_zeroPad hInDblN2, vkAlgNumInArena_zeroPad hInMid7.2.1,
       hInMid7.2.2.1, hInMid7.2.2.2⟩
    have hMidEq7 :
        (⟨{ rmid.num with pad := 0 }, { rmid.den with pad := 0 }⟩ : VkAlgRatModel).toRat st7.limbs =
        rmid.toRat st5.limbs := by
      unfold VkAlgRatModel.toRat; simp only [vkAlgNumVal_zeroPad, hMidN7, hMidD7]
    have hDblEq7 :
        (⟨{ dblN2 with pad := 0 }, { rmid.den with pad := 0 }⟩ : VkAlgRatModel).toRat st7.limbs =
        ⟨vkAlgNumVal st5.limbs rDbl.num + vkAlgNumVal st5.limbs rDbl.num,
         vkAlgNumVal st5.limbs rmid.den⟩ := by
      unfold VkAlgRatModel.toRat
      simp only [vkAlgNumVal_zeroPad, hValDblN2, hMidD7,
        show ((0 : BitVec 64).toNat % 2 = 1) = False by decide, ↓reduceIte]
    exact hJif st7 _ m9 hWf7 (vkAlgArenaExtends_trans hExt05 hExt7)
      (vkAlgRatInArena_zeroPad hInMid7) hInDbl7 hMidEq7 hDblEq7 (fperm% hPsi7)

private theorem vk_cb_cos_wp {Γ : Env}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr : BitVec 64}
    {outCap : Nat} {st stP : VkAlgArenaState}
    {psi : List VkAlgNumModel} {rloP rhiP : VkAlgRatModel}
    {mR mPost : Mem 64} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {kNext : Expr Val Cont [i64]} {hc1 hc2 : _}
    (hRm : R mR) (hWfP : stP.Wf) (hExtP : st.Extends stP)
    (hInLoP : VkAlgRatInArena stP rloP) (hInHiP : VkAlgRatInArena stP rhiP)
    (hQ : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ cLo' cHi' sLo' sHi',
        vkAlgCycloBracketOk (psi.map (vkAlgNumVal st.limbs))
          (cLo'.toRat st'.limbs) (cHi'.toRat st'.limbs)
          (sLo'.toRat st'.limbs) (sHi'.toRat st'.limbs) ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgCycloFrameAt outPtr outCPtr outCap st' psi cLo' cHi' sLo' sHi' ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgCycloFrameSlot outPtr outCPtr outCap ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m') →
      Q (rc, ()) m')
    (hmP : VkCbLoopHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr
      outCap stP psi rloP rhiP mR mPost)
    (hCont : ∀ (st4 : VkAlgArenaState) (cLo cHi : VkAlgRatModel) (m4 : Mem 64),
      st4.Wf → stP.Extends st4 → VkAlgRatInArena st4 cLo → VkAlgRatInArena st4 cHi →
      cLo.toRat st4.limbs =
        ⟨vkAlgNumVal stP.limbs rloP.num,
         vkAlgNumVal stP.limbs rloP.den + vkAlgNumVal stP.limbs rloP.den⟩ →
      cHi.toRat st4.limbs =
        ⟨vkAlgNumVal stP.limbs rhiP.num,
         vkAlgNumVal stP.limbs rhiP.den + vkAlgNumVal stP.limbs rhiP.den⟩ →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st4 ⋆ VkAlgWordSlots tmpPtr 48 ⋆
       VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
       VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap stP psi ⋆
       VkAlgRatAt (outPtr + 32#64) cLo ⋆ VkAlgRatAt (outPtr + 96#64) cHi ⋆
       VkAlgRatSlot (outPtr + 160#64) ⋆ VkAlgRatSlot (outPtr + 224#64) ⋆
       VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
       VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
       VkAlgRatSlot (ratsPtr + 640#64) ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
       VkAlgRatSlot (ratsPtr + 768#64) ⋆ VkAlgRatSlot (ratsPtr + 832#64) ⋆
       VkAlgRatSlot (ratsPtr + 896#64) ⋆ VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ Eq mR) m4 →
      wp Γ Q X kNext m4) :
    wp Γ Q X
      (Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
         (Arg.var (outPtr + 32#64), Arg.var (ratsPtr + 640#64), ()) fun _ =>
       Expr.let_ (op2 (OpCode.add i64) (Arg.var (ratsPtr + 640#64)) (Arg.imm 32#64)) fun p1 =>
       Expr.let_ (op2 (OpCode.add i64) (Arg.var (ratsPtr + 640#64)) (Arg.imm 32#64)) fun p2 =>
       Expr.let_ (op2 (OpCode.add i64) (Arg.var outPtr) (Arg.imm 64)) fun p3 =>
       Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_add_sub"
         (Arg.var arenaPtr, Arg.var p1.fst, Arg.var p2.fst, Arg.imm 0, Arg.var p3.fst, ()) fun rc =>
       Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc1) (Arg.var rc.fst) (Arg.imm 1)) fun c =>
       Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ()))
         (Expr.let_ (op2 (OpCode.add i64) (Arg.var outPtr) (Arg.imm 96)) fun p4 =>
          Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
            (Arg.var p4.fst, Arg.var (ratsPtr + 704#64), ()) fun _ =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var (ratsPtr + 704#64)) (Arg.imm 32#64)) fun p5 =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var (ratsPtr + 704#64)) (Arg.imm 32#64)) fun p6 =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var outPtr) (Arg.imm 128)) fun p7 =>
          Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_add_sub"
            (Arg.var arenaPtr, Arg.var p5.fst, Arg.var p6.fst, Arg.imm 0, Arg.var p7.fst, ())
            fun rc2 =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc2) (Arg.var rc2.fst) (Arg.imm 1))
            fun c2 => Expr.jnz (Arg.var c2.fst) (Expr.ret (Arg.var rc2.fst, ())) kNext))
      mPost := by
  have hmPU := hmP; unfold VkCbLoopHeap at hmPU
  have hCO1 := vk_ct_ratSlot_open (fperm% hmPU : (VkAlgRatSlot (outPtr + 32#64) ⋆ _) mPost)
  have hCO2 := vk_ct_ratSlot_open (fperm% hCO1 : (VkAlgRatSlot (outPtr + 96#64) ⋆ _) mPost)
  have hCO2Hide : VkAlgHide _ := ⟨hCO2⟩; clear hmP hmPU hCO1 hCO2
  sym =>
  ftactic =>
    apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
    refine ⟨rloP.num, _, fperm% hCO2Hide.val, fun mF hmF =>
      (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 640#64) rloP ⋆ _) mF)).1, ?_⟩
    intro m1 hm1; clear hCO2Hide
    have hLim1 := vk_ct_prefix16_to_limbs (fperm% hm1)
    have hLim1Hide : VkAlgHide _ := ⟨hLim1⟩; clear hm1 hLim1
  fsteps_nogrp; ftactic =>
    (try dsimp only)
    have hO64 : outPtr + 32#64 + 32#64 = outPtr + 64#64 := by rw [BitVec.add_assoc]; rfl
    rw [show (64 : BitVec 64) = 64#64 from rfl]
    apply vk_ct_call_add_ret (hAdd := hAdd) (hInA := hInLoP.2.1) (hInB := hInLoP.2.1)
    · have hL := hLim1Hide.val; rw [hO64] at hL; exact fperm% hL
    · intro mF hmF
      have hR := (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 640#64) rloP ⋆ _) mF)).2
      exact ⟨hR, hR⟩
    · intro st2 m2 hWf2 hExt2 hmE
      rw [← hO64] at hmE
      have sN := vkAlgNumAt_to_slot_sep (fperm% hmE : (VkAlgNumAt (outPtr + 32#64) _ ⋆ _) m2)
      have hC1 := vk_ct_ratSlot_close (fperm% sN :
        (VkAlgNumSlot (outPtr + 32#64) ⋆ VkAlgNumSlot (outPtr + 32#64 + 32#64) ⋆ _) m2)
      have hC2 := vk_ct_ratSlot_close (fperm% hC1 :
        (VkAlgNumSlot (outPtr + 96#64) ⋆ VkAlgNumSlot (outPtr + 96#64 + 32#64) ⋆ _) m2)
      have hP16 := vk_ct_limbs_to_prefix16 (fperm% hC2)
      have hPsi2 := vkAlgPoly1BufAt_extends hWfP hWf2 hExt2
        (fperm% hP16 : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m2)
      exact hQ 5#64 st2 m2 vkAlg_statusOk_5 hWf2 (vkAlgArenaExtends_trans hExtP hExt2)
        (fun h => absurd h (by decide))
        (fun _ => vk_cb_loop_heap_err hRm (by unfold VkCbLoopHeap; exact fperm% hPsi2))
    intro st2 cLoDen m2 hWf2 hExt2 hInCLoD hValCLoD hm2; clear hLim1Hide
    rw [← hO64] at hm2
    have hCLoDPos := vk_ct_pos_dbl (vkAlgNumInArena_extends hWfP hWf2 hExt2 hInLoP.2.1).1.2
      hInCLoD.2 hInLoP.2.2.1 hInLoP.2.2.2
      (by rw [(vkAlgNumInArena_extends hWfP hWf2 hExt2 hInLoP.2.1).2]; exact hValCLoD)
    let cLo : VkAlgRatModel := ⟨{ rloP.num with pad := 0 }, cLoDen⟩
    have hInCLo2 : VkAlgRatInArena st2 cLo :=
      ⟨vkAlgNumInArena_zeroPad (vkAlgNumInArena_extends hWfP hWf2 hExt2 hInLoP.1).1,
       hInCLoD, hCLoDPos.1, hCLoDPos.2⟩
    have hC1 := vk_ct_ratAt_close (fperm% hm2 :
      (VkAlgNumAt (outPtr + 32#64) _ ⋆ VkAlgNumAt (outPtr + 32#64 + 32#64) cLoDen ⋆ _) m2)
    have hm2Hide : VkAlgHide _ := ⟨hC1⟩; clear hm2 hC1
  fsteps_nogrp; ftactic =>
    (try dsimp only); rw [show (96 : BitVec 64) = 96#64 from rfl]
    apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
    refine ⟨rhiP.num, _, fperm% hm2Hide.val, fun mF hmF =>
      (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 704#64) rhiP ⋆ _) mF)).1, ?_⟩
    intro m3 hm3; clear hm2Hide
    obtain ⟨hInHi2, _⟩ := vkAlgRatInArena_extends hWfP hWf2 hExt2 hInHiP
    have hm3Hide : VkAlgHide _ := ⟨hm3⟩; clear hm3
  fsteps_nogrp; ftactic =>
    (try dsimp only)
    have hO128 : outPtr + 96#64 + 32#64 = outPtr + 128#64 := by rw [BitVec.add_assoc]; rfl
    rw [show (128 : BitVec 64) = 128#64 from rfl]
    apply vk_ct_call_add_ret (hAdd := hAdd) (hInA := hInHi2.2.1) (hInB := hInHi2.2.1)
    · have hL := hm3Hide.val; rw [hO128] at hL; exact fperm% hL
    · intro mF hmF
      have hR := (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 704#64) rhiP ⋆ _) mF)).2
      exact ⟨hR, hR⟩
    · intro st4 m4 hWf4 hExt4 hmE
      rw [← hO128] at hmE
      have sLo := vkAlgRatAt_to_slot_sep (fperm% hmE : (VkAlgRatAt (outPtr + 32#64) cLo ⋆ _) m4)
      have sHN := vkAlgNumAt_to_slot_sep (fperm% sLo : (VkAlgNumAt (outPtr + 96#64) _ ⋆ _) m4)
      have hC2 := vk_ct_ratSlot_close (fperm% sHN :
        (VkAlgNumSlot (outPtr + 96#64) ⋆ VkAlgNumSlot (outPtr + 96#64 + 32#64) ⋆ _) m4)
      have hP16 := vk_ct_limbs_to_prefix16 (fperm% hC2)
      have hPsi4 := vkAlgPoly1BufAt_extends hWfP hWf4 (vkAlgArenaExtends_trans hExt2 hExt4)
        (fperm% hP16 : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m4)
      exact hQ 5#64 st4 m4 vkAlg_statusOk_5 hWf4
        (vkAlgArenaExtends_trans (vkAlgArenaExtends_trans hExtP hExt2) hExt4)
        (fun h => absurd h (by decide))
        (fun _ => vk_cb_loop_heap_err hRm (by unfold VkCbLoopHeap; exact fperm% hPsi4))
    intro st4 cHiDen m4 hWf4 hExt4 hInCHiD hValCHiD hm4; clear hm3Hide
    rw [← hO128] at hm4
    have hCHiDPos := vk_ct_pos_dbl (vkAlgNumInArena_extends hWf2 hWf4 hExt4 hInHi2.2.1).1.2
      hInCHiD.2 hInHi2.2.2.1 hInHi2.2.2.2
      (by rw [(vkAlgNumInArena_extends hWf2 hWf4 hExt4 hInHi2.2.1).2]; exact hValCHiD)
    let cHi : VkAlgRatModel := ⟨{ rhiP.num with pad := 0 }, cHiDen⟩
    have hInCHi4 : VkAlgRatInArena st4 cHi :=
      ⟨vkAlgNumInArena_zeroPad (vkAlgNumInArena_extends hWf2 hWf4 hExt4 hInHi2.1).1,
       hInCHiD, hCHiDPos.1, hCHiDPos.2⟩
    obtain ⟨hInCLo4, hCLoExt4⟩ := vkAlgRatInArena_extends hWf2 hWf4 hExt4 hInCLo2
    have hCLoN4 : vkAlgNumVal st4.limbs cLo.num = vkAlgNumVal st2.limbs cLo.num :=
      congrArg VkAlgRat.num hCLoExt4
    have hCLoD4 : vkAlgNumVal st4.limbs cLo.den = vkAlgNumVal st2.limbs cLo.den :=
      congrArg VkAlgRat.den hCLoExt4
    have hCLoEq4 : cLo.toRat st4.limbs =
        ⟨vkAlgNumVal stP.limbs rloP.num,
         vkAlgNumVal stP.limbs rloP.den + vkAlgNumVal stP.limbs rloP.den⟩ := by
      unfold VkAlgRatModel.toRat
      simp only [hCLoN4, hCLoD4, cLo, vkAlgNumVal_zeroPad,
        (vkAlgNumInArena_extends hWfP hWf2 hExt2 hInLoP.1).2, hValCLoD,
        show ((0 : BitVec 64).toNat % 2 = 1) = False by decide, ↓reduceIte]
    have hCHiEq4 : cHi.toRat st4.limbs =
        ⟨vkAlgNumVal stP.limbs rhiP.num,
         vkAlgNumVal stP.limbs rhiP.den + vkAlgNumVal stP.limbs rhiP.den⟩ := by
      obtain ⟨_, hHiExt2⟩ := vkAlgRatInArena_extends hWfP hWf2 hExt2 hInHiP
      have hHiN2 : vkAlgNumVal st2.limbs rhiP.num = vkAlgNumVal stP.limbs rhiP.num :=
        congrArg VkAlgRat.num hHiExt2
      have hHiD2 : vkAlgNumVal st2.limbs rhiP.den = vkAlgNumVal stP.limbs rhiP.den :=
        congrArg VkAlgRat.den hHiExt2
      unfold VkAlgRatModel.toRat
      simp only [cHi, vkAlgNumVal_zeroPad,
        (vkAlgNumInArena_extends hWf2 hWf4 hExt4 hInHi2.1).2, hHiN2, hValCHiD, hHiD2,
        show ((0 : BitVec 64).toNat % 2 = 1) = False by decide, ↓reduceIte]
    have hC2 := vk_ct_ratAt_close (fperm% hm4 :
      (VkAlgNumAt (outPtr + 96#64) _ ⋆ VkAlgNumAt (outPtr + 96#64 + 32#64) cHiDen ⋆ _) m4)
    have hRloS := vkAlgRatAt_to_slot_sep
      (fperm% hC2 : (VkAlgRatAt (ratsPtr + 640#64) rloP ⋆ _) m4)
    have hRhiS := vkAlgRatAt_to_slot_sep
      (fperm% hRloS : (VkAlgRatAt (ratsPtr + 704#64) rhiP ⋆ _) m4)
    exact hCont st4 cLo cHi m4 hWf4 (vkAlgArenaExtends_trans hExt2 hExt4) hInCLo4 hInCHi4
      hCLoEq4 hCHiEq4 (fperm% hRhiS)

private theorem vk_cb_mul3_wp {Γ : Env}
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr : BitVec 64}
    {outCap : Nat} {st stP st4 : VkAlgArenaState}
    {psi : List VkAlgNumModel} {cLo cHi : VkAlgRatModel}
    {mR m4 : Mem 64} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {kNext : Expr Val Cont [i64]} {hc1 hc2 hc3 : _}
    (hRm : R mR) (hWfP : stP.Wf) (hWf4 : st4.Wf)
    (hExt04 : st.Extends st4) (hExtP4 : stP.Extends st4)
    (hInCLo4 : VkAlgRatInArena st4 cLo) (hInCHi4 : VkAlgRatInArena st4 cHi)
    (hQ : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ cLo' cHi' sLo' sHi',
        vkAlgCycloBracketOk (psi.map (vkAlgNumVal st.limbs))
          (cLo'.toRat st'.limbs) (cHi'.toRat st'.limbs)
          (sLo'.toRat st'.limbs) (sHi'.toRat st'.limbs) ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgCycloFrameAt outPtr outCPtr outCap st' psi cLo' cHi' sLo' sHi' ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgCycloFrameSlot outPtr outCPtr outCap ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m') →
      Q (rc, ()) m')
    (hm4 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st4 ⋆ VkAlgWordSlots tmpPtr 48 ⋆
      VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
      VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
      VkAlgPoly1BufAt outPtr outCPtr outCap stP psi ⋆
      VkAlgRatAt (outPtr + 32#64) cLo ⋆ VkAlgRatAt (outPtr + 96#64) cHi ⋆
      VkAlgRatSlot (outPtr + 160#64) ⋆ VkAlgRatSlot (outPtr + 224#64) ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
      VkAlgRatSlot (ratsPtr + 640#64) ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
      VkAlgRatSlot (ratsPtr + 768#64) ⋆ VkAlgRatSlot (ratsPtr + 832#64) ⋆
      VkAlgRatSlot (ratsPtr + 896#64) ⋆ VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ Eq mR) m4)
    (hCont : ∀ (st7 : VkAlgArenaState) (t12 t13 t14 : VkAlgNumModel) (m7 : Mem 64),
      st7.Wf → st4.Extends st7 → VkAlgNumInArena st7 t12 → 0 < t12.len → t12.neg = 0 →
      VkAlgNumInArena st7 t13 → VkAlgNumInArena st7 t14 →
      vkAlgNumVal st7.limbs t12 = vkAlgNumVal st4.limbs cLo.den * vkAlgNumVal st4.limbs cLo.den →
      vkAlgNumVal st7.limbs t13 = vkAlgNumVal st4.limbs cLo.num * vkAlgNumVal st4.limbs cLo.num →
      vkAlgNumVal st7.limbs t14 = vkAlgNumVal st4.limbs cHi.num * vkAlgNumVal st4.limbs cHi.num →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st7 ⋆ VkAlgWordSlots tmpPtr 48 ⋆
       VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ VkAlgNumAt (tmpPtr + 416#64) t13 ⋆
       VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap stP psi ⋆
       VkAlgRatAt (outPtr + 32#64) cLo ⋆ VkAlgRatAt (outPtr + 96#64) cHi ⋆
       VkAlgRatSlot (outPtr + 160#64) ⋆ VkAlgRatSlot (outPtr + 224#64) ⋆
       VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
       VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
       VkAlgRatSlot (ratsPtr + 640#64) ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
       VkAlgRatSlot (ratsPtr + 768#64) ⋆ VkAlgRatSlot (ratsPtr + 832#64) ⋆
       VkAlgRatSlot (ratsPtr + 896#64) ⋆ VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ Eq mR) m7 →
      wp Γ Q X kNext m7) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_mul"
         (Arg.var arenaPtr, Arg.var (outPtr + 64#64), Arg.var (outPtr + 64#64),
          Arg.var (tmpPtr + 384#64), ()) fun rc =>
       Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc1) (Arg.var rc.fst) (Arg.imm 1)) fun c =>
       Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ()))
         (Expr.let_ (op2 (OpCode.add i64) (Arg.var outPtr) (Arg.imm 32#64)) fun p1 =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var outPtr) (Arg.imm 32#64)) fun p2 =>
          Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 13)) fun p3 =>
          Expr.let_ (op2 (OpCode.mul i64) (Arg.var p3.fst) (Arg.imm 32#64)) fun p4 =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var tmpPtr) (Arg.var p4.fst)) fun p5 =>
          Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_mul"
            (Arg.var arenaPtr, Arg.var p1.fst, Arg.var p2.fst, Arg.var p5.fst, ()) fun rc2 =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc2) (Arg.var rc2.fst) (Arg.imm 1))
            fun c2 => Expr.jnz (Arg.var c2.fst) (Expr.ret (Arg.var rc2.fst, ()))
              (Expr.let_ (op2 (OpCode.add i64) (Arg.var outPtr) (Arg.imm 96#64)) fun p6 =>
               Expr.let_ (op2 (OpCode.add i64) (Arg.var outPtr) (Arg.imm 96#64)) fun p7 =>
               Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 14)) fun p8 =>
               Expr.let_ (op2 (OpCode.mul i64) (Arg.var p8.fst) (Arg.imm 32#64)) fun p9 =>
               Expr.let_ (op2 (OpCode.add i64) (Arg.var tmpPtr) (Arg.var p9.fst)) fun p10 =>
               Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_mul"
                 (Arg.var arenaPtr, Arg.var p6.fst, Arg.var p7.fst, Arg.var p10.fst, ()) fun rc3 =>
               Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc3) (Arg.var rc3.fst) (Arg.imm 1))
                 fun c3 => Expr.jnz (Arg.var c3.fst) (Expr.ret (Arg.var rc3.fst, ())) kNext)))
      m4 := by
  have hO64 : outPtr + 32#64 + 32#64 = outPtr + 64#64 := by rw [BitVec.add_assoc]; rfl
  have hm4Hide : VkAlgHide _ := ⟨hm4⟩; clear hm4
  sym =>
  ftactic =>
    apply vk_ct_call_mul_ret (hMul := hMul) (hInA := hInCLo4.2.1) (hInB := hInCLo4.2.1)
    · exact fperm% hm4Hide.val
    · intro mF hmF
      have hR := (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (outPtr + 32#64) cLo ⋆ _) mF)).2
      rw [hO64] at hR; exact ⟨hR, hR⟩
    · intro st5 m5 hWf5 hExt5 hmE
      have sLo := vkAlgRatAt_to_slot_sep (fperm% hmE : (VkAlgRatAt (outPtr + 32#64) cLo ⋆ _) m5)
      have sHi := vkAlgRatAt_to_slot_sep (fperm% sLo : (VkAlgRatAt (outPtr + 96#64) cHi ⋆ _) m5)
      have hP16 := vk_ct_limbs_to_prefix16 (fperm% sHi)
      have hPsi5 := vkAlgPoly1BufAt_extends hWfP hWf5 (vkAlgArenaExtends_trans hExtP4 hExt5)
        (fperm% hP16 : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m5)
      have sPsi := vkAlgPoly1BufAt_to_slot_sep
        (fperm% hPsi5 : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m5)
      exact hQ 5#64 st5 m5 vkAlg_statusOk_5 hWf5 (vkAlgArenaExtends_trans hExt04 hExt5)
        (fun h => absurd h (by decide)) (fun _ =>
          fperm% (vkAlg_sep_eq_to_pred hRm
            (fperm% (vk_cb_join_rats48 (fperm% (vk_cb_join_frame_slot (fperm% sPsi)))))))
    intro st5 t12 m5 hWf5 hExt5 hInT12 hValT12 hm5; clear hm4Hide
    obtain ⟨hInCLo5, _⟩ := vkAlgRatInArena_extends hWf4 hWf5 hExt5 hInCLo4
    have hm5Hide : VkAlgHide _ := ⟨hm5⟩; clear hm5
  fsteps_nogrp; ftactic =>
    (try dsimp only); try rw [show tmpPtr + 13#64 * 32#64 = tmpPtr + 416#64 by rfl]
    apply vk_ct_call_mul_ret (hMul := hMul) (hInA := hInCLo5.1) (hInB := hInCLo5.1)
    · exact fperm% hm5Hide.val
    · intro mF hmF
      have hR := (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (outPtr + 32#64) cLo ⋆ _) mF)).1
      exact ⟨hR, hR⟩
    · intro st6 m6 hWf6 hExt6 hmE
      have s12 := vkAlgNumAt_to_slot_sep
        (fperm% hmE : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) m6)
      have sLo := vkAlgRatAt_to_slot_sep (fperm% s12 : (VkAlgRatAt (outPtr + 32#64) cLo ⋆ _) m6)
      have sHi := vkAlgRatAt_to_slot_sep (fperm% sLo : (VkAlgRatAt (outPtr + 96#64) cHi ⋆ _) m6)
      have hP16 := vk_ct_limbs_to_prefix16 (fperm% sHi)
      have sPsi := vkAlgPoly1BufAt_to_slot_sep
        (fperm% hP16 : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m6)
      exact hQ 5#64 st6 m6 vkAlg_statusOk_5 hWf6
        (vkAlgArenaExtends_trans (vkAlgArenaExtends_trans hExt04 hExt5) hExt6)
        (fun h => absurd h (by decide)) (fun _ =>
          fperm% (vkAlg_sep_eq_to_pred hRm
            (fperm% (vk_cb_join_rats48 (fperm% (vk_cb_join_frame_slot (fperm% sPsi)))))))
    intro st6 t13 m6 hWf6 hExt6 hInT13 hValT13 hm6; clear hm5Hide
    obtain ⟨hInCHi6, hCHiExt6⟩ := vkAlgRatInArena_extends hWf4 hWf6
      (vkAlgArenaExtends_trans hExt5 hExt6) hInCHi4
    have hCHiN6 : vkAlgNumVal st6.limbs cHi.num = vkAlgNumVal st4.limbs cHi.num :=
      congrArg VkAlgRat.num hCHiExt6
    have hm6Hide : VkAlgHide _ := ⟨hm6⟩; clear hm6
  fsteps_nogrp; ftactic =>
    (try dsimp only); try rw [show tmpPtr + 14#64 * 32#64 = tmpPtr + 448#64 by rfl]
    apply vk_ct_call_mul_ret (hMul := hMul) (hInA := hInCHi6.1) (hInB := hInCHi6.1)
    · exact fperm% hm6Hide.val
    · intro mF hmF
      have hR := (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (outPtr + 96#64) cHi ⋆ _) mF)).1
      exact ⟨hR, hR⟩
    · intro st7 m7 hWf7 hExt7 hmE
      have s12 := vkAlgNumAt_to_slot_sep
        (fperm% hmE : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) m7)
      have s13 := vkAlgNumAt_to_slot_sep
        (fperm% s12 : (VkAlgNumAt (tmpPtr + 416#64) t13 ⋆ _) m7)
      have sLo := vkAlgRatAt_to_slot_sep (fperm% s13 : (VkAlgRatAt (outPtr + 32#64) cLo ⋆ _) m7)
      have sHi := vkAlgRatAt_to_slot_sep (fperm% sLo : (VkAlgRatAt (outPtr + 96#64) cHi ⋆ _) m7)
      have hP16 := vk_ct_limbs_to_prefix16 (fperm% sHi)
      have sPsi := vkAlgPoly1BufAt_to_slot_sep
        (fperm% hP16 : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m7)
      exact hQ 5#64 st7 m7 vkAlg_statusOk_5 hWf7
        (vkAlgArenaExtends_trans (vkAlgArenaExtends_trans
          (vkAlgArenaExtends_trans hExt04 hExt5) hExt6) hExt7)
        (fun h => absurd h (by decide)) (fun _ =>
          fperm% (vkAlg_sep_eq_to_pred hRm
            (fperm% (vk_cb_join_rats48 (fperm% (vk_cb_join_frame_slot (fperm% sPsi)))))))
    intro st7 t14 m7 hWf7 hExt7 hInT14 hValT14 hm7; clear hm6Hide
    have hExt57 := vkAlgArenaExtends_trans hExt6 hExt7
    have hT12Pos := vk_ct_pos_mul (vkAlgNumInArena_extends hWf4 hWf5 hExt5 hInCLo4.2.1).1.2
      (vkAlgNumInArena_extends hWf4 hWf5 hExt5 hInCLo4.2.1).1.2 hInT12.2
      hInCLo4.2.2.1 hInCLo4.2.2.2 hInCLo4.2.2.1 hInCLo4.2.2.2
      (by rw [(vkAlgNumInArena_extends hWf4 hWf5 hExt5 hInCLo4.2.1).2]; exact hValT12)
    obtain ⟨hInT12_7, hValT12_7⟩ := vkAlgNumInArena_extends hWf5 hWf7 hExt57 hInT12
    obtain ⟨hInT13_7, hValT13_7⟩ := vkAlgNumInArena_extends hWf6 hWf7 hExt7 hInT13
    have hCLoN5 := (vkAlgNumInArena_extends hWf4 hWf5 hExt5 hInCLo4.1).2
    exact hCont st7 t12 t13 t14 m7 hWf7 (vkAlgArenaExtends_trans hExt5 hExt57)
      hInT12_7 hT12Pos.1 hT12Pos.2 hInT13_7 hInT14
      (by rw [hValT12_7, hValT12]) (by rw [hValT13_7, hValT13, hCLoN5])
      (by rw [hValT14, hCHiN6]) (fperm% hm7)

private theorem vk_cb_s2_lo_wp {Γ : Env}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr maxPtr : BitVec 64}
    {outCap : Nat} {st stP st7 : VkAlgArenaState}
    {psi : List VkAlgNumModel} {cLo cHi : VkAlgRatModel}
    {t12 t13 t14 : VkAlgNumModel} {mR m7 : Mem 64} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {kNext : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hRm : R mR) (hWf7 : st7.Wf) (hExt07 : st.Extends st7)
    (hInT12_7 : VkAlgNumInArena st7 t12) (hT12Len : 0 < t12.len) (hT12Neg : t12.neg = 0)
    (hInT13_7 : VkAlgNumInArena st7 t13) (hInT14 : VkAlgNumInArena st7 t14)
    (hMaxP : maxPtr = tmpPtr + 416#64 ∨ maxPtr = tmpPtr + 448#64)
    (hQ : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ cLo' cHi' sLo' sHi',
        vkAlgCycloBracketOk (psi.map (vkAlgNumVal st.limbs))
          (cLo'.toRat st'.limbs) (cHi'.toRat st'.limbs)
          (sLo'.toRat st'.limbs) (sHi'.toRat st'.limbs) ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgCycloFrameAt outPtr outCPtr outCap st' psi cLo' cHi' sLo' sHi' ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgCycloFrameSlot outPtr outCPtr outCap ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m') →
      Q (rc, ()) m')
    (hm7 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st7 ⋆ VkAlgWordSlots tmpPtr 48 ⋆
      VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ VkAlgNumAt (tmpPtr + 416#64) t13 ⋆
      VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
      VkAlgPoly1BufAt outPtr outCPtr outCap stP psi ⋆
      VkAlgRatAt (outPtr + 32#64) cLo ⋆ VkAlgRatAt (outPtr + 96#64) cHi ⋆
      VkAlgRatSlot (outPtr + 160#64) ⋆ VkAlgRatSlot (outPtr + 224#64) ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
      VkAlgRatSlot (ratsPtr + 640#64) ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
      VkAlgRatSlot (ratsPtr + 768#64) ⋆ VkAlgRatSlot (ratsPtr + 832#64) ⋆
      VkAlgRatSlot (ratsPtr + 896#64) ⋆ VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ Eq mR) m7)
    (hCont : ∀ (st8 : VkAlgArenaState) (s2Lo : VkAlgRatModel) (m9 : Mem 64),
      st8.Wf → st7.Extends st8 → VkAlgRatInArena st8 s2Lo →
      s2Lo.toRat st8.limbs =
        ⟨vkAlgNumVal st7.limbs t12 -
          vkAlgNumVal st7.limbs (if maxPtr = tmpPtr + 416#64 then t13 else t14),
         vkAlgNumVal st7.limbs t12⟩ →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st8 ⋆ VkAlgWordSlots tmpPtr 48 ⋆
       VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ VkAlgNumAt (tmpPtr + 416#64) t13 ⋆
       VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap stP psi ⋆
       VkAlgRatAt (outPtr + 32#64) cLo ⋆ VkAlgRatAt (outPtr + 96#64) cHi ⋆
       VkAlgRatSlot (outPtr + 160#64) ⋆ VkAlgRatSlot (outPtr + 224#64) ⋆
       VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
       VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
       VkAlgRatSlot (ratsPtr + 640#64) ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
       VkAlgRatSlot (ratsPtr + 768#64) ⋆ VkAlgRatAt (ratsPtr + 832#64) s2Lo ⋆
       VkAlgNumSlot (ratsPtr + 896#64) ⋆ VkAlgNumSlot (ratsPtr + 896#64 + 32#64) ⋆
       VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ Eq mR) m9 →
      wp Γ Q X (kNext (1#64, ())) m9) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_add_sub"
         (Arg.var arenaPtr, Arg.var (tmpPtr + 384#64), Arg.var maxPtr, Arg.imm 1,
          Arg.var (ratsPtr + 832#64), ()) fun rc =>
       Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1)) fun c =>
       Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ()))
         (Expr.let_ (op2 (OpCode.add i64) (Arg.var (ratsPtr + 832#64)) (Arg.imm 32#64)) fun p1 =>
          Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 12)) fun p2 =>
          Expr.let_ (op2 (OpCode.mul i64) (Arg.var p2.fst) (Arg.imm 32#64)) fun p3 =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var tmpPtr) (Arg.var p3.fst)) fun p4 =>
          Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
            (Arg.var p1.fst, Arg.var p4.fst, ()) fun _ => kNext rc)) m7 := by
  have hS2LoOp := vk_ct_ratSlot_open (fperm% hm7 : (VkAlgRatSlot (ratsPtr + 832#64) ⋆ _) m7)
  have hS2HiOp := vk_ct_ratSlot_open (fperm% hS2LoOp : (VkAlgRatSlot (ratsPtr + 896#64) ⋆ _) m7)
  let maxM : VkAlgNumModel := if maxPtr = tmpPtr + 416#64 then t13 else t14
  have hInMax : VkAlgNumInArena st7 maxM := by
    dsimp [maxM]; split
    · exact hInT13_7
    · exact hInT14
  have hS2OpHide : VkAlgHide _ := ⟨hS2HiOp⟩; clear hm7 hS2LoOp hS2HiOp
  sym =>
  ftactic =>
    apply vk_ct_call_add_ret (hAdd := hAdd) (hInA := hInT12_7) (hInB := hInMax)
    · exact fperm% hS2OpHide.val
    · intro mF hmF
      refine ⟨vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) mF), ?_⟩
      rcases hMaxP with rfl | rfl
      · simp only [maxM, ↓reduceIte]
        exact vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 416#64) t13 ⋆ _) mF)
      · have hNe : tmpPtr + 448#64 ≠ tmpPtr + 416#64 := fun h => by
          have : (448#64 : BitVec 64) = 416#64 := by
            have := congrArg (fun x => x - tmpPtr) h; simp at this
          exact absurd this (by decide)
        simp only [maxM, hNe, ↓reduceIte]
        exact vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) mF)
    · intro st8 m8 hWf8 hExt8 hmE
      have s12 := vkAlgNumAt_to_slot_sep
        (fperm% hmE : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) m8)
      have s13 := vkAlgNumAt_to_slot_sep
        (fperm% s12 : (VkAlgNumAt (tmpPtr + 416#64) t13 ⋆ _) m8)
      have s14 := vkAlgNumAt_to_slot_sep
        (fperm% s13 : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) m8)
      have cL := vk_ct_ratSlot_close (fperm% s14 :
        (VkAlgNumSlot (ratsPtr + 832#64) ⋆ VkAlgNumSlot (ratsPtr + 832#64 + 32#64) ⋆ _) m8)
      have cH := vk_ct_ratSlot_close (fperm% cL :
        (VkAlgNumSlot (ratsPtr + 896#64) ⋆ VkAlgNumSlot (ratsPtr + 896#64 + 32#64) ⋆ _) m8)
      have sLo := vkAlgRatAt_to_slot_sep (fperm% cH : (VkAlgRatAt (outPtr + 32#64) cLo ⋆ _) m8)
      have sHi := vkAlgRatAt_to_slot_sep (fperm% sLo : (VkAlgRatAt (outPtr + 96#64) cHi ⋆ _) m8)
      have hP16 := vk_ct_limbs_to_prefix16 (fperm% sHi)
      have sPsi := vkAlgPoly1BufAt_to_slot_sep
        (fperm% hP16 : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m8)
      exact hQ 5#64 st8 m8 vkAlg_statusOk_5 hWf8 (vkAlgArenaExtends_trans hExt07 hExt8)
        (fun h => absurd h (by decide)) (fun _ =>
          fperm% (vkAlg_sep_eq_to_pred hRm
            (fperm% (vk_cb_join_rats48 (fperm% (vk_cb_join_frame_slot (fperm% sPsi)))))))
    intro st8 s2LoN m8 hWf8 hExt8 hInS2LoN hValS2LoN hm8; clear hS2OpHide
    have hm8Hide : VkAlgHide _ := ⟨hm8⟩; clear hm8
  fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
    refine ⟨t12, _, fperm% hm8Hide.val, fun mF hmF =>
      vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) mF), ?_⟩
    intro m9 hm9; clear hm8Hide
    let s2Lo : VkAlgRatModel := ⟨s2LoN, { t12 with pad := 0 }⟩
    obtain ⟨hInT12_8, hValT12_8⟩ := vkAlgNumInArena_extends hWf7 hWf8 hExt8 hInT12_7
    have hInS2Lo8 : VkAlgRatInArena st8 s2Lo :=
      ⟨hInS2LoN, vkAlgNumInArena_zeroPad hInT12_8, hT12Len, hT12Neg⟩
    have hS2LoEq8 : s2Lo.toRat st8.limbs =
        ⟨vkAlgNumVal st7.limbs t12 -
          vkAlgNumVal st7.limbs (if maxPtr = tmpPtr + 416#64 then t13 else t14),
         vkAlgNumVal st7.limbs t12⟩ := by
      unfold VkAlgRatModel.toRat
      simp only [s2Lo, hValS2LoN, vkAlgNumVal_zeroPad, hValT12_8,
        show ((1 : BitVec 64).toNat % 2 = 1) = True by decide, ↓reduceIte, maxM]
    have hCLoS2 := vk_ct_ratAt_close (fperm% hm9 :
      (VkAlgNumAt (ratsPtr + 832#64) s2LoN ⋆
       VkAlgNumAt (ratsPtr + 832#64 + 32#64) { t12 with pad := 0 } ⋆ _) m9)
    exact hCont st8 s2Lo m9 hWf8 hExt8 hInS2Lo8 hS2LoEq8 (fperm% hCLoS2)

private theorem vk_cb_tail_brk_proof {psiZ : List Int} {stP st4 st7 st8 stS st10 : VkAlgArenaState}
    {rloP rhiP cLo cHi s2Lo sLo sHi : VkAlgRatModel} {t12 t13 t14 s2HiN : VkAlgNumModel}
    {maxPtr minPtr tmpPtr : BitVec 64}
    (_hWfP : stP.Wf) (hWf4 : st4.Wf) (hWf7 : st7.Wf) (hWf8 : st8.Wf) (hWfS : stS.Wf)
    (hWf10 : st10.Wf) (hExt47 : st4.Extends st7) (hExt8 : st7.Extends st8)
    (hExtS : st8.Extends stS) (hExtS10 : stS.Extends st10)
    (hInLoP : VkAlgRatInArena stP rloP) (hInCLo4 : VkAlgRatInArena st4 cLo)
    (hInCHi4 : VkAlgRatInArena st4 cHi) (hInT12_7 : VkAlgNumInArena st7 t12)
    (hT12Len : 0 < t12.len) (hT12Neg : t12.neg = 0)
    (hInS2Lo8 : VkAlgRatInArena st8 s2Lo) (hInS2HiN : VkAlgNumInArena stS s2HiN)
    (hInvP : VkCbInv psiZ 20 (rloP.toRat stP.limbs) (rhiP.toRat stP.limbs))
    (hCLoEq4 : cLo.toRat st4.limbs =
      ⟨vkAlgNumVal stP.limbs rloP.num,
       vkAlgNumVal stP.limbs rloP.den + vkAlgNumVal stP.limbs rloP.den⟩)
    (hCHiEq4 : cHi.toRat st4.limbs =
      ⟨vkAlgNumVal stP.limbs rhiP.num,
       vkAlgNumVal stP.limbs rhiP.den + vkAlgNumVal stP.limbs rhiP.den⟩)
    (hT12Val : vkAlgNumVal st7.limbs t12 =
      vkAlgNumVal st4.limbs cLo.den * vkAlgNumVal st4.limbs cLo.den)
    (hT13Val : vkAlgNumVal st7.limbs t13 =
      vkAlgNumVal st4.limbs cLo.num * vkAlgNumVal st4.limbs cLo.num)
    (hT14Val : vkAlgNumVal st7.limbs t14 =
      vkAlgNumVal st4.limbs cHi.num * vkAlgNumVal st4.limbs cHi.num)
    (hMaxDef : (vkAlgNumVal st7.limbs t14 ≤ vkAlgNumVal st7.limbs t13 →
        vkAlgNumVal st7.limbs (if maxPtr = tmpPtr + 416#64 then t13 else t14) =
          vkAlgNumVal st7.limbs t13) ∧
      (vkAlgNumVal st7.limbs t13 ≤ vkAlgNumVal st7.limbs t14 →
        vkAlgNumVal st7.limbs (if maxPtr = tmpPtr + 416#64 then t13 else t14) =
          vkAlgNumVal st7.limbs t14))
    (hMinDef : (vkAlgNumVal st7.limbs t13 ≤ vkAlgNumVal st7.limbs t14 →
        vkAlgNumVal st7.limbs (if minPtr = tmpPtr + 416#64 then t13 else t14) =
          vkAlgNumVal st7.limbs t13) ∧
      (vkAlgNumVal st7.limbs t14 ≤ vkAlgNumVal st7.limbs t13 →
        vkAlgNumVal st7.limbs (if minPtr = tmpPtr + 416#64 then t13 else t14) =
          vkAlgNumVal st7.limbs t14))
    (hS2LoEq8 : s2Lo.toRat st8.limbs =
      ⟨vkAlgNumVal st7.limbs t12 -
        vkAlgNumVal st7.limbs (if maxPtr = tmpPtr + 416#64 then t13 else t14),
       vkAlgNumVal st7.limbs t12⟩)
    (hS2HiStr : cLo.num.neg = 1 → cHi.num.neg = 0 →
      vkAlgNumVal stS.limbs s2HiN = vkAlgNumVal st7.limbs t12)
    (hS2HiNo : ¬ (cLo.num.neg = 1 ∧ cHi.num.neg = 0) →
      vkAlgNumVal stS.limbs s2HiN = vkAlgNumVal st7.limbs t12 -
        vkAlgNumVal st7.limbs (if minPtr = tmpPtr + 416#64 then t13 else t14))
    (hSqLo : vkAlgSqrtBoundOk (vkAlgRatToReal (s2Lo.toRat stS.limbs))
      (vkAlgRatToReal (sLo.toRat st10.limbs)) 0)
    (hSqHi : vkAlgSqrtBoundOk
      (vkAlgRatToReal ((⟨s2HiN, { t12 with pad := 0 }⟩ : VkAlgRatModel).toRat stS.limbs))
      (vkAlgRatToReal (sHi.toRat st10.limbs)) 1) :
    vkAlgCycloBracketOk psiZ (cLo.toRat st10.limbs) (cHi.toRat st10.limbs)
      (sLo.toRat st10.limbs) (sHi.toRat st10.limbs) := by
  have hExt7S := vkAlgArenaExtends_trans hExt8 hExtS
  have hExt410 := vkAlgArenaExtends_trans hExt47 (vkAlgArenaExtends_trans hExt7S hExtS10)
  obtain ⟨hInCLo10, _⟩ := vkAlgRatInArena_extends hWf4 hWf10 hExt410 hInCLo4
  obtain ⟨hInCHi10, _⟩ := vkAlgRatInArena_extends hWf4 hWf10 hExt410 hInCHi4
  have hDenP : vkAlgNumVal stP.limbs rhiP.den = vkAlgNumVal stP.limbs rloP.den := hInvP.1.symm
  have hCLo10 := (vkReal_rat_extends hWf4 hWf10 hExt410 hInCLo4).trans hCLoEq4
  have hCHi10 := (vkReal_rat_extends hWf4 hWf10 hExt410 hInCHi4).trans
    (by rw [hCHiEq4, hDenP])
  have hDenEq : vkAlgNumVal st4.limbs cLo.den =
      vkAlgNumVal stP.limbs rloP.den + vkAlgNumVal stP.limbs rloP.den :=
    congrArg VkAlgRat.den hCLoEq4
  have hCLoN10 := (vkAlgNumInArena_extends hWf4 hWf10 hExt410 hInCLo4.1).2
  have hCHiN10 := (vkAlgNumInArena_extends hWf4 hWf10 hExt410 hInCHi4.1).2
  have hT12S := (vkAlgNumInArena_extends hWf7 hWfS hExt7S hInT12_7).2
  have hS2LoS := (vkReal_rat_extends hWf8 hWfS hExtS hInS2Lo8).trans hS2LoEq8
  have hS2Lo10 := (vkReal_rat_extends hWfS hWf10 hExtS10
    (vkAlgRatInArena_extends hWf8 hWfS hExtS hInS2Lo8).1).trans hS2LoS
  have hInS2HiS : VkAlgRatInArena stS ⟨s2HiN, { t12 with pad := 0 }⟩ :=
    ⟨hInS2HiN, vkAlgNumInArena_zeroPad
      (vkAlgNumInArena_extends hWf7 hWfS hExt7S hInT12_7).1, hT12Len, hT12Neg⟩
  have hS2Hi10 := vkReal_rat_extends hWfS hWf10 hExtS10 hInS2HiS
  exact vk_cb_bracket_finish
    (maxVal := vkAlgNumVal st7.limbs (if maxPtr = tmpPtr + 416#64 then t13 else t14))
    (minVal := vkAlgNumVal st7.limbs (if minPtr = tmpPtr + 416#64 then t13 else t14))
    hInvP (vkReal_rat_valid hInLoP)
    ⟨hInCLo10.1.2, hInCLo10.2.1.2, hInCLo10.2.2.1, hInCLo10.2.2.2⟩
    ⟨hInCHi10.1.2, hInCHi10.2.1.2, hInCHi10.2.2.1, hInCHi10.2.2.2⟩
    hCLo10 hCHi10
    ⟨fun h => by
       rw [hCLoN10, hCHiN10, ← hT13Val, ← hT14Val] at h
       rw [hCLoN10, ← hT13Val]; exact hMaxDef.1 h,
     fun h => by
       rw [hCLoN10, hCHiN10, ← hT13Val, ← hT14Val] at h
       rw [hCHiN10, ← hT14Val]; exact hMaxDef.2 h⟩
    ⟨fun h => by
       rw [hCLoN10, hCHiN10, ← hT13Val, ← hT14Val] at h
       rw [hCLoN10, ← hT13Val]; exact hMinDef.1 h,
     fun h => by
       rw [hCLoN10, hCHiN10, ← hT13Val, ← hT14Val] at h
       rw [hCHiN10, ← hT14Val]; exact hMinDef.2 h⟩
    (by rw [hS2Lo10, hT12Val, hDenEq]; rfl)
    (fun h1 h2 => by
      rw [hS2Hi10]; unfold VkAlgRatModel.toRat
      simp only [hS2HiStr h1 h2, vkAlgNumVal_zeroPad, hT12S, hT12Val, hDenEq])
    (fun hN => by
      rw [hS2Hi10]; unfold VkAlgRatModel.toRat
      simp only [hS2HiNo hN, vkAlgNumVal_zeroPad, hT12S, hT12Val, hDenEq])
    (by rw [hS2Lo10, ← hS2LoS]; exact hSqLo)
    (by rw [hS2Hi10]; exact hSqHi)

private theorem vk_cb_cmp_le_of_not_sgt {a b : Int}
    (h : ¬ (0#64 : BitVec 64).slt (BitVec.ofInt 64 (vkAlgIntSign (a - b)))) : a ≤ b := by
  have h1 : ¬ (0 < vkAlgIntSign (a - b)) := fun hp =>
    h ((vkReal_bv_ofInt_sgt0 (vk_intSign_cases (a - b))).mpr hp)
  unfold vkAlgIntSign at h1
  split at h1
  · omega
  · split at h1 <;> omega

private theorem vk_cb_cmp_gt_of_sgt {a b : Int}
    (h : (0#64 : BitVec 64).slt (BitVec.ofInt 64 (vkAlgIntSign (a - b)))) : b < a := by
  have h1 := (vkReal_bv_ofInt_sgt0 (vk_intSign_cases (a - b))).mp h
  unfold vkAlgIntSign at h1
  split at h1
  · omega
  · split at h1 <;> omega

private theorem vk_cb_cmp_ge_of_not_slt {a b : Int}
    (h : ¬ (BitVec.ofInt 64 (vkAlgIntSign (a - b))).slt 0#64) : b ≤ a := by
  have h1 : ¬ (vkAlgIntSign (a - b) < 0) := fun hn =>
    h ((vkReal_bv_ofInt_slt0 (vk_intSign_cases (a - b))).mpr hn)
  unfold vkAlgIntSign at h1
  split at h1
  · omega
  · split at h1 <;> omega

private theorem vk_cb_cmp_lt_of_slt {a b : Int}
    (h : (BitVec.ofInt 64 (vkAlgIntSign (a - b))).slt 0#64) : a < b := by
  have h1 := (vkReal_bv_ofInt_slt0 (vk_intSign_cases (a - b))).mp h
  unfold vkAlgIntSign at h1
  split at h1
  · omega
  · split at h1 <;> omega

private theorem vk_cb_init_rats_steps {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr
    ratsPtr : BitVec 64} {outCap : Nat} {st : VkAlgArenaState} {psi : List VkAlgNumModel}
    {mR m3 : Mem 64} (hWf : st.Wf)
    (hm3 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr
        ⟨(st.limbs.set st.len 1).set (st.len + 1) 2, st.len + 2, st.cap⟩ 16 ⋆
      VkAlgPoly1BufAt outPtr outCPtr outCap
        ⟨(st.limbs.set st.len 1).set (st.len + 1) 2, st.len + 2, st.cap⟩ psi ⋆
      VkAlgRatSlot (outPtr + 32#64) ⋆ VkAlgRatSlot (outPtr + 96#64) ⋆
      VkAlgRatSlot (outPtr + 160#64) ⋆ VkAlgRatSlot (outPtr + 224#64) ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
      VkAlgRatSlot (ratsPtr + 640#64) ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
      VkAlgRatSlot (ratsPtr + 768#64) ⋆ VkAlgRatSlot (ratsPtr + 832#64) ⋆
      VkAlgRatSlot (ratsPtr + 896#64) ⋆ VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ Eq mR) m3) :
    let b0 := BitVec.ofNat 64 st.len
    let b1 := b0 + 1#64
    let m1 := storeMem m3 i64 (ratsPtr + 640#64) b1
    let m2 := storeMem m1 i64 (ratsPtr + 640#64 + 8#64) 1#64
    let m3' := storeMem m2 i64 (ratsPtr + 640#64 + 16#64) 1#64
    let m4 := storeMem m3' i64 (ratsPtr + 640#64 + 24#64) 0#64
    let m5 := storeMem m4 i64 (ratsPtr + 640#64 + 32#64) b0
    let m6 := storeMem m5 i64 (ratsPtr + 640#64 + 40#64) 1#64
    let m7 := storeMem m6 i64 (ratsPtr + 640#64 + 48#64) 0#64
    let m8 := storeMem m7 i64 (ratsPtr + 640#64 + 56#64) 0#64
    let m9 := storeMem m8 i64 (ratsPtr + 704#64) b1
    let m10 := storeMem m9 i64 (ratsPtr + 704#64 + 8#64) 1#64
    let m11 := storeMem m10 i64 (ratsPtr + 704#64 + 16#64) 0#64
    let m12 := storeMem m11 i64 (ratsPtr + 704#64 + 24#64) 0#64
    let m13 := storeMem m12 i64 (ratsPtr + 704#64 + 32#64) b0
    let m14 := storeMem m13 i64 (ratsPtr + 704#64 + 40#64) 1#64
    let m15 := storeMem m14 i64 (ratsPtr + 704#64 + 48#64) 0#64
    let m16 := storeMem m15 i64 (ratsPtr + 704#64 + 56#64) 0#64
    storeOk m3 i64 (ratsPtr + 640#64) ∧ storeOk m1 i64 (ratsPtr + 640#64 + 8#64) ∧
    storeOk m2 i64 (ratsPtr + 640#64 + 16#64) ∧ storeOk m3' i64 (ratsPtr + 640#64 + 24#64) ∧
    storeOk m4 i64 (ratsPtr + 640#64 + 32#64) ∧ storeOk m5 i64 (ratsPtr + 640#64 + 40#64) ∧
    storeOk m6 i64 (ratsPtr + 640#64 + 48#64) ∧ storeOk m7 i64 (ratsPtr + 640#64 + 56#64) ∧
    storeOk m8 i64 (ratsPtr + 704#64) ∧ storeOk m9 i64 (ratsPtr + 704#64 + 8#64) ∧
    storeOk m10 i64 (ratsPtr + 704#64 + 16#64) ∧ storeOk m11 i64 (ratsPtr + 704#64 + 24#64) ∧
    storeOk m12 i64 (ratsPtr + 704#64 + 32#64) ∧ storeOk m13 i64 (ratsPtr + 704#64 + 40#64) ∧
    storeOk m14 i64 (ratsPtr + 704#64 + 48#64) ∧ storeOk m15 i64 (ratsPtr + 704#64 + 56#64) ∧
    VkCbLoopHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr
      outCap ⟨(st.limbs.set st.len 1).set (st.len + 1) 2, st.len + 2, st.cap⟩ psi
      ⟨⟨st.len + 1, 1, 1, 0⟩, ⟨st.len, 1, 0, 0⟩⟩
      ⟨⟨st.len + 1, 1, 0, 0⟩, ⟨st.len, 1, 0, 0⟩⟩ mR m16 := by
  have hO1 := vk_ct_ratSlot_open (fperm% hm3 : (VkAlgRatSlot (ratsPtr + 640#64) ⋆ _) m3)
  have hO2 := vk_ct_ratSlot_open (fperm% hO1 : (VkAlgRatSlot (ratsPtr + 704#64) ⋆ _) m3)
  have hB0Lt : st.len + 1 < 2 ^ 64 := by
    have := hWf.1; have := hWf.2.1; have : vkAlgMaxCount = 0x0FFFFFFF := rfl; omega
  have hB01 : BitVec.ofNat 64 st.len + 1#64 = BitVec.ofNat 64 (st.len + 1) :=
    BitVec.eq_of_toNat_eq (by
      rw [vkAlg_bv64_add1_toNat (by rw [vkAlg_bv64_ofNat_toNat (by omega)]; omega),
        vkAlg_bv64_ofNat_toNat (by omega), vkAlg_bv64_ofNat_toNat hB0Lt])
  obtain ⟨o0, o1, o2, o3, _, _, _, hM4⟩ := vkAlgNumSlot_store_steps ⟨st.len + 1, 1, 1, 0⟩
    hB0Lt (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    (fperm% hO2 : (VkAlgNumSlot (ratsPtr + 640#64) ⋆ _) m3)
  rw [← hB01] at o1 o2 o3 hM4
  obtain ⟨o4, o5, o6, o7, _, _, _, hM8⟩ := vkAlgNumSlot_store_steps ⟨st.len, 1, 0, 0⟩
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    (fperm% hM4 : (VkAlgNumSlot (ratsPtr + 640#64 + 32#64) ⋆ _) _)
  have hA40 : ratsPtr + 640#64 + 32#64 + 8#64 = ratsPtr + 640#64 + 40#64 := by
    rw [BitVec.add_assoc]; rfl
  have hA48 : ratsPtr + 640#64 + 32#64 + 16#64 = ratsPtr + 640#64 + 48#64 := by
    rw [BitVec.add_assoc]; rfl
  have hA56 : ratsPtr + 640#64 + 32#64 + 24#64 = ratsPtr + 640#64 + 56#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [hA40] at o5 o6 o7 hM8; rw [hA48] at o6 o7 hM8; rw [hA56] at o7 hM8
  obtain ⟨o8, o9, o10, o11, _, _, _, hM12⟩ := vkAlgNumSlot_store_steps ⟨st.len + 1, 1, 0, 0⟩
    hB0Lt (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    (fperm% hM8 : (VkAlgNumSlot (ratsPtr + 704#64) ⋆ _) _)
  rw [← hB01] at o9 o10 o11 hM12
  obtain ⟨o12, o13, o14, o15, _, _, _, hM16⟩ := vkAlgNumSlot_store_steps ⟨st.len, 1, 0, 0⟩
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    (fperm% hM12 : (VkAlgNumSlot (ratsPtr + 704#64 + 32#64) ⋆ _) _)
  have hB40 : ratsPtr + 704#64 + 32#64 + 8#64 = ratsPtr + 704#64 + 40#64 := by
    rw [BitVec.add_assoc]; rfl
  have hB48 : ratsPtr + 704#64 + 32#64 + 16#64 = ratsPtr + 704#64 + 48#64 := by
    rw [BitVec.add_assoc]; rfl
  have hB56 : ratsPtr + 704#64 + 32#64 + 24#64 = ratsPtr + 704#64 + 56#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [hB40] at o13 o14 o15 hM16; rw [hB48] at o14 o15 hM16; rw [hB56] at o15 hM16
  have hC1 := vk_ct_ratAt_close (fperm% hM16 :
    (VkAlgNumAt (ratsPtr + 640#64) _ ⋆ VkAlgNumAt (ratsPtr + 640#64 + 32#64) _ ⋆ _) _)
  have hC2 := vk_ct_ratAt_close (fperm% hC1 :
    (VkAlgNumAt (ratsPtr + 704#64) _ ⋆ VkAlgNumAt (ratsPtr + 704#64 + 32#64) _ ⋆ _) _)
  exact ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15,
    by unfold VkCbLoopHeap; exact fperm% hC2⟩

private theorem vk_ct_limbs_ld0 {arenaPtr limbsPtr tmpPtr : BitVec 64} {st : VkAlgArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ R) m) :
    loadVal m i64 arenaPtr = some limbsPtr := by
  obtain ⟨_, hmAr⟩ := vkAlgArenaLimbsAt_open hm
  simpa using loadVal_array64 (i := 0) (by simp) (fperm% hmAr : (array64 arenaPtr _ ⋆ _) m)

private theorem vk_ct_limbs_ld3 {arenaPtr limbsPtr tmpPtr : BitVec 64} {st : VkAlgArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ R) m) :
    loadVal m i64 (arenaPtr + 24#64) = some tmpPtr := by
  obtain ⟨_, hmAr⟩ := vkAlgArenaLimbsAt_open hm
  simpa using loadVal_array64 (i := 3) (by simp) (fperm% hmAr : (array64 arenaPtr _ ⋆ _) m)

private theorem vk_cb_sle0_true_le {a b : Int}
    (h : (BitVec.ofInt 64 (vkAlgIntSign (a - b))).sle 0 = true) : a ≤ b :=
  vk_cb_cmp_le_of_not_sgt (by
    simp only [BitVec.sle, BitVec.slt, decide_eq_true_eq,
      show (0 : BitVec 64).toInt = 0 from rfl, show (0#64).toInt = 0 from rfl] at h ⊢; omega)

private theorem vk_cb_sle0_false_gt {a b : Int}
    (h : (BitVec.ofInt 64 (vkAlgIntSign (a - b))).sle 0 = false) : b < a :=
  vk_cb_cmp_gt_of_sgt (by
    simp only [BitVec.sle, BitVec.slt, decide_eq_false_iff_not, decide_eq_true_eq,
      show (0 : BitVec 64).toInt = 0 from rfl, show (0#64).toInt = 0 from rfl] at h ⊢; omega)

private theorem vk_cb_0sle_true_ge {a b : Int}
    (h : BitVec.sle 0 (BitVec.ofInt 64 (vkAlgIntSign (a - b))) = true) : b ≤ a :=
  vk_cb_cmp_ge_of_not_slt (by
    simp only [BitVec.sle, BitVec.slt, decide_eq_true_eq,
      show (0 : BitVec 64).toInt = 0 from rfl, show (0#64).toInt = 0 from rfl] at h ⊢; omega)

private theorem vk_cb_0sle_false_lt {a b : Int}
    (h : BitVec.sle 0 (BitVec.ofInt 64 (vkAlgIntSign (a - b))) = false) : a < b :=
  vk_cb_cmp_lt_of_slt (by
    simp only [BitVec.sle, BitVec.slt, decide_eq_false_iff_not, decide_eq_true_eq,
      show (0 : BitVec 64).toInt = 0 from rfl, show (0#64).toInt = 0 from rfl] at h ⊢; omega)

public theorem brep_vkalg_cyclo_bracket_frame_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hCopyRat : Γ.Has "brep_vkalg_copy_rat" brepVkAlgCopyRatSpec)
    (hCmp : Γ.Has "brep_vkalg_bi_cmp" brepVkAlgBiCmpSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    (hSturm : Γ.Has "brep_vkalg_poly1_sturm_count" brepVkAlgPoly1SturmCountSpec)
    (hSqrt : Γ.Has "brep_vkalg_bisect_sqrt_bound" brepVkAlgBisectSqrtBoundSpec) :
    ∀ xs m Q X, brepVkAlgCycloBracketFrameSpec xs m Q X →
      Func.wp Γ brep_vkalg_cyclo_bracket_frame.body xs m Q X := by
  dsimp [brep_vkalg_cyclo_bracket_frame]
  rintro ⟨arenaPtr, outPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, outCPtr, numsPtr, polysPtr, bivsPtr, ratsPtr,
      nCap, pCap, bCap, rCap, outCap, st, psi, R, hm0, hRoR, hQ⟩
  unfold Func.wp brep_vkalg_cyclo_bracket_frame_body
  have hWf := vk_ct_wf_of_prefix16 (fperm% hm0)
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
      VkAlgPoly1BufAt outPtr outCPtr outCap st psi ⋆ VkAlgWordSlots (outPtr + 32#64) 32 ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48) ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
      VkAlgPoly1BufAt outPtr outCPtr outCap st psi ⋆ VkAlgWordSlots (outPtr + 32#64) 32 ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  have hSRoR := hRoR mR hRm
  have hPsiIn0 : ∀ n ∈ psi, VkAlgNumInArena st n :=
    (vk_ct_poly1BufAt_ro (fperm% hmEq0 : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m)).2.2.1
  obtain ⟨_, hLdALen0, hLdACap0, _⟩ := vk_ct_arena_hdr_lds (fperm% hmEq0)
  have hRet5 : Q (5#64, ()) m := hQ 5#64 st m vkAlg_statusOk_5 hWf (vkAlgArenaExtends_refl st)
    (fun h => absurd h (by decide)) (fun _ => by
      have sP := vkAlgPoly1BufAt_to_slot_sep (fperm% hm0 : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m)
      unfold VkAlgCycloFrameSlot; exact fperm% sP)
  have hmHide0 : VkAlgHide _ := ⟨hmEq0⟩; clear hmEq0 hm0
  sym =>
  ftactic => apply vkAlg_wp_load64 hLdALen0
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdACap0
  fsteps_nogrp
  · ftactic => exact hRet5
  ftactic =>
    have hFit : 2 ≤ st.cap - st.len :=
      vkAlg_bv64_fit_of_not_ult hWf (need := 2) (by decide) (by assumption)
    obtain ⟨hWf1, hExt1, hInLo0, hInHi0, hVal1, hVal2N, hVal2P, hLdLP0, okL0, hLdLP1, okL1,
        okALen, hmSt1⟩ :=
      vk_ct_push_1_2 hFit (fperm% hmHide0.val)
    have hmSt1P := vkAlgPoly1BufAt_extends hWf hWf1 hExt1
      (fperm% hmSt1 : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) _)
    have hSp1 := vk_cb_split_slots (fperm% hmSt1P)
    clear hmSt1 hmSt1P hmHide0
  fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 hLdLP0; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_store64_imm okL0; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 hLdLP1; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_store64_imm okL1; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_store64 okALen; sym => fsteps_nogrp; ftactic =>
    apply vk_cb_with_mem hSp1; intro m3 hm3; clear hSp1 okL0 okL1 okALen hLdLP0 hLdLP1
    have hLdRats := vk_ct_scr_rats_ld
      (vkAlgScratchHdrRoAt_lift (fperm% hm3 : (_ ⋆ Eq mR) m3) hSRoR)
    obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, hmInitH⟩ :=
      vk_cb_init_rats_steps hWf (fperm% hm3)
    have hmInitHide : VkAlgHide _ := ⟨hmInitH⟩; clear hm3 hmInitH
    apply vkAlg_wp_load64 hLdRats; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 hLdRats; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 hLdRats; sym => fsteps_nogrp; ftactic =>
    (try dsimp only)
    rw [show ratsPtr + 10#64 * 64 = ratsPtr + 640#64 by rfl,
      show ratsPtr + 11#64 * 64 = ratsPtr + 704#64 by rfl,
      show ratsPtr + 12#64 * 64 = ratsPtr + 768#64 by rfl]
    apply vkAlg_wp_store64 o0; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_store64_imm o1; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_store64_imm o2; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_store64_imm o3; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_store64 o4; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_store64_imm o5; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_store64_imm o6; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_store64_imm o7; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_store64 o8; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_store64_imm o9; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_store64_imm o10; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_store64_imm o11; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_store64 o12; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_store64_imm o13; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_store64_imm o14; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_store64_imm o15; sym => fsteps_nogrp; ftactic =>
    let st1 : VkAlgArenaState := ⟨(st.limbs.set st.len 1).set (st.len + 1) 2, st.len + 2, st.cap⟩
    clear o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15
    apply wp_join_group (ts := [i64]) (P := fun (_step, ()) mPost =>
      ∃ (stP : VkAlgArenaState) (rloP rhiP : VkAlgRatModel),
        stP.Wf ∧ st.Extends stP ∧ VkAlgRatInArena stP rloP ∧ VkAlgRatInArena stP rhiP ∧
        VkAlgHide (VkCbInv (psi.map (vkAlgNumVal st.limbs)) 20
          (rloP.toRat stP.limbs) (rhiP.toRat stP.limbs)) ∧
        VkCbLoopHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr
          outCap stP psi rloP rhiP mR mPost)
    · rintro _Jp ⟨_step, ⟨⟩⟩ mPost ⟨stP, rloP, rhiP, hWfP, hExtP, hInLoP, hInHiP, hInvP, hmP⟩
      sym => fsteps_nogrp; ftactic =>
        (try dsimp only); rw [show (32 : BitVec 64) = 32#64 from rfl]
        apply vk_cb_cos_wp hCopy hAdd hRm hWfP hExtP hInLoP hInHiP hQ hmP
        intro st4 cLo cHi m4 hWf4 hExtP4 hInCLo4 hInCHi4 hCLoEq4 hCHiEq4 hm4
        have hLdTmp4 := vk_ct_limbs_ld3 (fperm% hm4 : (VkAlgArenaLimbsAt _ _ _ _ ⋆ _) m4)
        have hLdRats4 := vk_ct_scr_rats_ld
          (vkAlgScratchHdrRoAt_lift (fperm% hm4 : (_ ⋆ Eq mR) m4) hSRoR)
        have hExt04 := vkAlgArenaExtends_trans hExtP hExtP4
        have hm4Hide : VkAlgHide _ := ⟨hm4⟩; clear hm4
        sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_load64 hLdTmp4; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_load64 hLdRats4; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_load64 hLdRats4; sym => fsteps_nogrp; ftactic =>
        (try dsimp only)
        rw [show (64 : BitVec 64) = 64#64 from rfl, show (96 : BitVec 64) = 96#64 from rfl,
          show tmpPtr + 12#64 * 32#64 = tmpPtr + 384#64 by rfl,
          show ratsPtr + 13#64 * 64#64 = ratsPtr + 832#64 by rfl,
          show ratsPtr + 14#64 * 64#64 = ratsPtr + 896#64 by rfl]
        apply vk_cb_mul3_wp hMul hRm hWfP hWf4 hExt04 hExtP4 hInCLo4 hInCHi4 hQ hm4Hide.val
        intro st7 t12 t13 t14 m7 hWf7 hExt47 hInT12_7 hT12Len hT12Neg hInT13_7 hInT14
          hT12Val hT13Val hT14Val hm7
        have hExt07 := vkAlgArenaExtends_trans hExt04 hExt47
        have hLdLP7 := vk_ct_limbs_ld0 (fperm% hm7 : (VkAlgArenaLimbsAt _ _ _ _ ⋆ _) m7)
        have hm7Hide : VkAlgHide _ := ⟨hm7⟩; clear hm7
        sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_load64 hLdLP7; sym => fsteps_nogrp; ftactic =>
        (try dsimp only)
        try rw [show tmpPtr + 13#64 * 32#64 = tmpPtr + 416#64 by rfl]
        try rw [show tmpPtr + 14#64 * 32#64 = tmpPtr + 448#64 by rfl]
        apply wp_call_of_spec; apply hCmp; dsimp only [vals, Arg.val, brepVkAlgBiCmpSpec]
        obtain ⟨_, hmAr7⟩ := vkAlgArenaLimbsAt_open
          (fperm% hm7Hide.val : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st7 ⋆ _) m7)
        have hLim7Lt : st7.limbs.length < 2 ^ 60 := by
          have := hWf7.2.2.1; have := hWf7.2.1; have : vkAlgMaxCount = 0x0FFFFFFF := rfl; omega
        refine ⟨st7.limbs, t13, t14,
          vkAlgU64ArrayAt_to_ro hLim7Lt (fperm% hmAr7 : (VkAlgU64ArrayAt limbsPtr _ ⋆ _) m7),
          vkAlgNumAt_to_ro (fperm% hm7Hide.val : (VkAlgNumAt (tmpPtr + 416#64) t13 ⋆ _) m7),
          vkAlgNumAt_to_ro (fperm% hm7Hide.val : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) m7),
          hInT13_7.2, hInT14.2, ?_⟩
        clear hmAr7; let v13 := vkAlgNumVal st7.limbs t13; let v14 := vkAlgNumVal st7.limbs t14
        apply wp_join_group (ts := [i64]) (P := fun (maxPtr, ()) mA =>
          mA = m7 ∧ (maxPtr = tmpPtr + 416#64 ∨ maxPtr = tmpPtr + 448#64) ∧
          VkAlgHide ((v14 ≤ v13 →
              vkAlgNumVal st7.limbs (if maxPtr = tmpPtr + 416#64 then t13 else t14) = v13) ∧
            (v13 ≤ v14 →
              vkAlgNumVal st7.limbs (if maxPtr = tmpPtr + 416#64 then t13 else t14) = v14)))
        · rintro _Jmx ⟨maxPtr, ⟨⟩⟩ mA ⟨hEqA, hMaxP, hMaxDef⟩
          subst hEqA; sym => ftactic =>
            apply wp_join_group (ts := [i64]) (P := fun (minPtr, ()) mB =>
              mB = mA ∧ (minPtr = tmpPtr + 416#64 ∨ minPtr = tmpPtr + 448#64) ∧
              VkAlgHide ((v13 ≤ v14 →
                  vkAlgNumVal st7.limbs (if minPtr = tmpPtr + 416#64 then t13 else t14) = v13) ∧
                (v14 ≤ v13 →
                  vkAlgNumVal st7.limbs (if minPtr = tmpPtr + 416#64 then t13 else t14) = v14)))
            · rintro _Jmn ⟨minPtr, ⟨⟩⟩ mB ⟨hEqB, hMinP, hMinDef⟩
              subst hEqB; sym => fsteps_nogrp; ftactic =>
                (try dsimp only); try rw [show tmpPtr + 12#64 * 32#64 = tmpPtr + 384#64 by rfl]
                apply vk_cb_s2_lo_wp hCopy hAdd hRm hWf7 hExt07 hInT12_7 hT12Len hT12Neg
                  hInT13_7 hInT14 hMaxP hQ hm7Hide.val
                intro st8 s2Lo m9 hWf8 hExt8 hInS2Lo8 hS2LoEq8 hm9
                apply wp_join_group (ts := [i64]) (P := fun (_rcS, ()) mS =>
                  ∃ (stS : VkAlgArenaState) (s2HiN : VkAlgNumModel),
                    stS.Wf ∧ st8.Extends stS ∧ VkAlgNumInArena stS s2HiN ∧
                    (cLo.num.neg = 1 → cHi.num.neg = 0 →
                      vkAlgNumVal stS.limbs s2HiN = vkAlgNumVal st7.limbs t12) ∧
                    (¬ (cLo.num.neg = 1 ∧ cHi.num.neg = 0) →
                      vkAlgNumVal stS.limbs s2HiN = vkAlgNumVal st7.limbs t12 -
                        vkAlgNumVal st7.limbs (if minPtr = tmpPtr + 416#64 then t13 else t14)) ∧
                    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stS ⋆ VkAlgWordSlots tmpPtr 48 ⋆
                     VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ VkAlgNumAt (tmpPtr + 416#64) t13 ⋆
                     VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
                     VkAlgPoly1BufAt outPtr outCPtr outCap stP psi ⋆
                     VkAlgRatAt (outPtr + 32#64) cLo ⋆ VkAlgRatAt (outPtr + 96#64) cHi ⋆
                     VkAlgRatSlot (outPtr + 160#64) ⋆ VkAlgRatSlot (outPtr + 224#64) ⋆
                     VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
                     VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
                     VkAlgRatSlot (ratsPtr + 640#64) ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
                     VkAlgRatSlot (ratsPtr + 768#64) ⋆ VkAlgRatAt (ratsPtr + 832#64) s2Lo ⋆
                     VkAlgNumAt (ratsPtr + 896#64) s2HiN ⋆ VkAlgNumSlot (ratsPtr + 896#64 + 32#64) ⋆
                     VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ Eq mR) mS)
                · rintro _Js ⟨_rcS, ⟨⟩⟩ mS
                    ⟨stS, s2HiN, hWfS, hExtS, hInS2HiN, hS2HiStr, hS2HiNo, hmS⟩
                  exact vk_cb_tail_sin_wp hCopy hSqrt hRm hSRoR hWfP hWf4 hWf7 hWf8 hWfS hExt07
                    hExtP4 hExt47 hExt8 hExtS hInCLo4 hInCHi4 hInT12_7 hT12Len hT12Neg hInS2Lo8
                    hInS2HiN hQ (fun st10 sLo sHi hWf10 hExtS10 hSqLo hSqHi =>
                      vk_cb_tail_brk_proof hWfP hWf4 hWf7 hWf8 hWfS hWf10 hExt47 hExt8 hExtS
                        hExtS10 hInLoP hInCLo4 hInCHi4 hInT12_7 hT12Len hT12Neg hInS2Lo8 hInS2HiN
                        hInvP.val hCLoEq4 hCHiEq4 hT12Val hT13Val hT14Val hMaxDef.val hMinDef.val
                        hS2LoEq8 hS2HiStr hS2HiNo hSqLo hSqHi) hmS
                intro Js hJs
                exact vk_cb_s2_if_wp hCopy hAdd hRm hWf7 hWf8 hExt07 hExt8 hInT12_7 hInT13_7
                  hInT14 hMinP hQ (fun x mS h => by rw [wp_jump]; exact hJs (x, ()) mS h) hm9
            intro Jmn hJmn; sym =>
              fsteps_nogrp
              · ftactic =>
                  have hLe := vk_cb_sle0_true_le (a := v13) (b := v14) (by assumption)
                  exact ⟨rfl, Or.inl rfl, ⟨fun _ => by simp [v13], fun _ => by simp; omega⟩⟩
              · ftactic =>
                  have hGt := vk_cb_sle0_false_gt (a := v13) (b := v14) (by assumption)
                  have hNe : tmpPtr + 448#64 ≠ tmpPtr + 416#64 := fun h => by
                    have := congrArg (fun x => x - tmpPtr) h; simp at this
                  exact ⟨rfl, Or.inr rfl, ⟨fun _ => by omega, fun _ => by simp [hNe, v14]⟩⟩
        intro Jmx hJmx; sym =>
          fsteps_nogrp
          · ftactic =>
              have hGe := vk_cb_0sle_true_ge (a := v13) (b := v14) (by assumption)
              exact ⟨rfl, Or.inl rfl, ⟨fun _ => by simp [v13], fun _ => by simp; omega⟩⟩
          · ftactic =>
              have hLt := vk_cb_0sle_false_lt (a := v13) (b := v14) (by assumption)
              have hNe : tmpPtr + 448#64 ≠ tmpPtr + 416#64 := fun h => by
                have := congrArg (fun x => x - tmpPtr) h; simp at this
              exact ⟨rfl, Or.inr rfl, ⟨fun _ => by omega, fun _ => by simp [hNe, v14]⟩⟩
    intro Jp hJp
    floop_inv
      (inv := fun (step, ()) ml => step.toNat ≤ 20 ∧
        ∃ (stL : VkAlgArenaState) (rlo rhi : VkAlgRatModel),
          stL.Wf ∧ st.Extends stL ∧ VkAlgRatInArena stL rlo ∧ VkAlgRatInArena stL rhi ∧
          VkAlgHide (VkCbInv (psi.map (vkAlgNumVal st.limbs)) step.toNat
            (rlo.toRat stL.limbs) (rhi.toRat stL.limbs)) ∧
          VkCbLoopHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr
            outCap stL psi rlo rhi mR ml)
      (μ := fun (step, ()) => 20 - step.toNat)
    · fjump
      refine ⟨Nat.zero_le _, st1, _, _, hWf1, hExt1, hInLo0, hInHi0, ⟨?_⟩, hmInitHide.val⟩
      change VkCbInv _ 0 ⟨vkAlgNumVal st1.limbs _, vkAlgNumVal st1.limbs _⟩
        ⟨vkAlgNumVal st1.limbs _, vkAlgNumVal st1.limbs _⟩
      rw [hVal1, hVal2N, hVal2P]; exact vk_cb_inv_init _
    rename_i ml ihL hStLe stL rlo rhi hWfL hExtL hInLoL hInHiL hInvL hmL
    have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hStLt : step.toNat < 20 := by
            have : BitVec.toNat (20 : BitVec 64) = 20 := rfl; omega
          have hSt1 : (step + 1).toNat = step.toNat + 1 :=
            vkAlg_bv64_add1_toNat (x := step) (by omega)
          have hmLU := hmLHide.val; unfold VkCbLoopHeap at hmLU
          have hLimL := vk_ct_prefix16_to_limbs (fperm% (vk_ct_ratSlot_open
            (fperm% hmLU : (VkAlgRatSlot (ratsPtr + 768#64) ⋆ _) ml)))
          clear hmLU hmLHide
          apply vk_ct_call_add_ret (hAdd := hAdd) (hInA := hInLoL.1) (hInB := hInHiL.1)
          · exact fperm% hLimL
          · intro mF hmF
            exact ⟨(vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 640#64) rlo ⋆ _) mF)).1,
              (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 704#64) rhi ⋆ _) mF)).1⟩
          · intro st2 m2 hWf2 hExt2 hmE
            have hP16 := vk_ct_limbs_to_prefix16 (fperm% (vk_ct_ratSlot_close (fperm% hmE :
              (VkAlgNumSlot (ratsPtr + 768#64) ⋆ VkAlgNumSlot (ratsPtr + 768#64 + 32#64) ⋆ _) m2)))
            have hPsi2 := vkAlgPoly1BufAt_extends hWfL hWf2 hExt2
              (fperm% hP16 : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m2)
            exact hQ 5#64 st2 m2 vkAlg_statusOk_5 hWf2 (vkAlgArenaExtends_trans hExtL hExt2)
              (fun h => absurd h (by decide))
              (fun _ => vk_cb_loop_heap_err hRm (by unfold VkCbLoopHeap; exact fperm% hPsi2))
          intro st2 midN m2 hWf2 hExt2 hInMidN hValMidN hm2; clear hLimL
          obtain ⟨hInLoD2, hValLoD2⟩ := vkAlgNumInArena_extends hWfL hWf2 hExt2 hInLoL.2.1
          have hm2Hide : VkAlgHide _ := ⟨hm2⟩; clear hm2
        fsteps_nogrp; ftactic =>
          apply vk_ct_call_add_ret (hAdd := hAdd) (hInA := hInLoD2) (hInB := hInLoD2)
          · exact fperm% hm2Hide.val
          · intro mF hmF
            have hR :=
              (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 640#64) rlo ⋆ _) mF)).2
            exact ⟨hR, hR⟩
          · intro st3 m3 hWf3 hExt3 hmE
            have sMN := vkAlgNumAt_to_slot_sep
              (fperm% hmE : (VkAlgNumAt (ratsPtr + 768#64) midN ⋆ _) m3)
            have hP16 := vk_ct_limbs_to_prefix16 (fperm% (vk_ct_ratSlot_close (fperm% sMN :
              (VkAlgNumSlot (ratsPtr + 768#64) ⋆ VkAlgNumSlot (ratsPtr + 768#64 + 32#64) ⋆ _) m3)))
            have hPsi3 := vkAlgPoly1BufAt_extends hWfL hWf3 (vkAlgArenaExtends_trans hExt2 hExt3)
              (fperm% hP16 : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m3)
            exact hQ 5#64 st3 m3 vkAlg_statusOk_5 hWf3
              (vkAlgArenaExtends_trans (vkAlgArenaExtends_trans hExtL hExt2) hExt3)
              (fun h => absurd h (by decide))
              (fun _ => vk_cb_loop_heap_err hRm (by unfold VkCbLoopHeap; exact fperm% hPsi3))
          intro st3 midD m3 hWf3 hExt3 hInMidD hValMidD hm3; clear hm2Hide
          have hMidDPos := vk_ct_pos_dbl (vkAlgNumInArena_extends hWf2 hWf3 hExt3 hInLoD2).1.2
            hInMidD.2 hInLoL.2.2.1 hInLoL.2.2.2
            (by rw [(vkAlgNumInArena_extends hWf2 hWf3 hExt3 hInLoD2).2]; exact hValMidD)
          let rmid : VkAlgRatModel := ⟨midN, midD⟩
          have hExtL3 := vkAlgArenaExtends_trans hExt2 hExt3
          have hExt03 := vkAlgArenaExtends_trans hExtL hExtL3
          obtain ⟨hInMidN3, hValMidN3⟩ := vkAlgNumInArena_extends hWf2 hWf3 hExt3 hInMidN
          have hInMid3 : VkAlgRatInArena st3 rmid := ⟨hInMidN3, hInMidD, hMidDPos.1, hMidDPos.2⟩
          obtain ⟨hInLo3, _⟩ := vkAlgRatInArena_extends hWfL hWf3 hExtL3 hInLoL
          obtain ⟨hInHi3, _⟩ := vkAlgRatInArena_extends hWfL hWf3 hExtL3 hInHiL
          have hMidEq3 : rmid.toRat st3.limbs =
              ⟨vkAlgNumVal stL.limbs rlo.num + vkAlgNumVal stL.limbs rhi.num,
               vkAlgNumVal stL.limbs rlo.den + vkAlgNumVal stL.limbs rlo.den⟩ := by
            unfold VkAlgRatModel.toRat; simp only [rmid, hValMidN3, hValMidN, hValMidD, hValLoD2,
              show ((0 : BitVec 64).toNat % 2 = 1) = False by decide, ↓reduceIte]
          have hP12 := vkAlg_prefix16_open12 (fperm% (vk_ct_limbs_to_prefix16 (fperm%
            (vk_ct_ratAt_close (fperm% hm3 : (VkAlgNumAt (ratsPtr + 768#64) midN ⋆
              VkAlgNumAt (ratsPtr + 768#64 + 32#64) midD ⋆ _) m3)))))
          have hPsi3 := vkAlgPoly1BufAt_extends hWfL hWf3 hExtL3
            (fperm% hP12 : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m3)
          have hPsiEq3 : psi.map (vkAlgNumVal st3.limbs) = psi.map (vkAlgNumVal st.limbs) :=
            vkAlgNumVal_map_extends hWf hWf3 hExt03 hPsiIn0
          have hm3Hide : VkAlgHide _ := ⟨hPsi3⟩; clear hm3 hP12 hPsi3
        fsteps_nogrp; ftactic =>
          rename_i upPtr _bsU _hAlU _hBsU _mAllU _hAllU doneU hDoneU mU hEqU
          have hmU := vk_ct_stack8_of_eq_bytes0 hm3Hide.val hEqU; clear hEqU _hAllU hm3Hide
          have hPtrNe : ratsPtr + 768#64 ≠ ratsPtr + 704#64 := fun h => by
            have := congrArg (fun x => x - ratsPtr) h; simp at this
          apply vk_ct_call_sturm_buf_ret (hSturm := hSturm) (hInA := hInMid3) (hInB := hInHi3)
            (hPtrNe := hPtrNe)
          · exact fperm% hmU
          · exact fun mF hmF => vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSRoR
          · intro rc4 st4 m4 hRc4 hNe4 hWf4 hExt4 hmE
            exact vk_ct_stack8_exit (fperm% hmE : (cell64 upPtr _ ⋆ _) m4) fun m4' hm4' => by
              have hP16 := vkAlg_prefix16_close12 (fperm% (vkAlgRatAt_to_slot_sep
                (fperm% hm4' : (VkAlgRatAt (ratsPtr + 768#64) rmid ⋆ _) m4')))
              exact hQ rc4 st4 m4' hRc4 hWf4 (vkAlgArenaExtends_trans hExt03 hExt4)
                (fun h => absurd h hNe4)
                (fun _ => vk_cb_loop_heap_err hRm (by unfold VkCbLoopHeap; exact fperm% hP16))
          intro st4 upCnt m4 hWf4 hExt4 hUpLt hUpRoots hm4; clear hmU
          rw [hPsiEq3, hMidEq3, vkReal_rat_extends hWfL hWf3 hExtL3 hInHiL] at hUpRoots
          obtain ⟨hInMid4, _⟩ := vkAlgRatInArena_extends hWf3 hWf4 hExt4 hInMid3
          have hMidEq4 := (vkReal_rat_extends hWf3 hWf4 hExt4 hInMid3).trans hMidEq3
          have hPsiEq4 : psi.map (vkAlgNumVal st4.limbs) = psi.map (vkAlgNumVal st.limbs) :=
            vkAlgNumVal_map_extends hWf hWf4 (vkAlgArenaExtends_trans hExt03 hExt4) hPsiIn0
          have hm4Hide : VkAlgHide _ := ⟨hm4⟩; clear hm4
        fsteps_nogrp; ftactic =>
          rename_i smPtr _bsS _hAlS _hBsS _mAllS _hAllS doneS hDoneS mS hEqS
          have hmS := vk_ct_stack8_of_eq_bytes0 hm4Hide.val hEqS; clear hEqS _hAllS hm4Hide
          apply vk_ct_call_eval_buf_ret (hEval := hEval) (hInX := hInMid4)
          · exact fperm% hmS
          · intro rc5 st5 m5 hRc5 hNe5 hWf5 hExt5 hmE
            exact vk_ct_stack8_exit (fperm% hmE : (cell64 smPtr _ ⋆ _) m5) fun m5' hm5' =>
              vk_ct_stack8_exit (fperm% hm5' : (cell64 upPtr _ ⋆ _) m5') fun m5'' hm5'' => by
                have hP16 := vkAlg_prefix16_close12 (fperm% (vkAlgRatAt_to_slot_sep
                  (fperm% hm5'' : (VkAlgRatAt (ratsPtr + 768#64) rmid ⋆ _) m5'')))
                exact hQ rc5 st5 m5'' hRc5 hWf5
                  (vkAlgArenaExtends_trans (vkAlgArenaExtends_trans hExt03 hExt4) hExt5)
                  (fun h => absurd h hNe5)
                  (fun _ => vk_cb_loop_heap_err hRm (by unfold VkCbLoopHeap; exact fperm% hP16))
          intro st5 m5 hWf5 hExt5 _ hm5; clear hmS
          let smInt := vkAlgIntSign (vkAlgEvalPoly1Hom (psi.map (vkAlgNumVal st4.limbs))
            (vkAlgNumVal st4.limbs rmid.num) (vkAlgNumVal st4.limbs rmid.den))
          have hSmIntEq : smInt = vkAlgIntSign (vkAlgEvalPoly1Hom (psi.map (vkAlgNumVal st.limbs))
              (vkAlgNumVal stL.limbs rlo.num + vkAlgNumVal stL.limbs rhi.num)
              (vkAlgNumVal stL.limbs rlo.den + vkAlgNumVal stL.limbs rlo.den)) := by
            dsimp only [smInt]
            rw [hPsiEq4, show vkAlgNumVal st4.limbs rmid.num = _ from congrArg VkAlgRat.num hMidEq4,
              show vkAlgNumVal st4.limbs rmid.den = _ from congrArg VkAlgRat.den hMidEq4]
          let smV : BitVec 64 := BitVec.ofInt 64 smInt
          have hExt35 := vkAlgArenaExtends_trans hExt4 hExt5
          have hExtL5 := vkAlgArenaExtends_trans hExtL3 hExt35
          have hExt05 := vkAlgArenaExtends_trans hExt03 hExt35
          have hInLo5 := (vkAlgRatInArena_extends hWf3 hWf5 hExt35 hInLo3).1
          have hInHi5 := (vkAlgRatInArena_extends hWf3 hWf5 hExt35 hInHi3).1
          have hInMid5 := (vkAlgRatInArena_extends hWf4 hWf5 hExt5 hInMid4).1
          have hLoEq5 := vkReal_rat_extends hWfL hWf5 hExtL5 hInLoL
          have hHiEq5 := vkReal_rat_extends hWfL hWf5 hExtL5 hInHiL
          have hMidEq5 := (vkReal_rat_extends hWf4 hWf5 hExt5 hInMid4).trans hMidEq4
          have hLdUp5 := loadVal_cell64 (fperm% hm5 : (cell64 upPtr _ ⋆ _) m5)
          have hLdSm5 := loadVal_cell64 (fperm% hm5 : (cell64 smPtr _ ⋆ _) m5)
          have hm5Hide : VkAlgHide _ := ⟨hm5⟩; clear hm5
        fsteps_nogrp; ftactic =>
          apply wp_join_group (ts := [i64]) (P := fun (_rcJ, ()) mJ =>
            ∃ (stJ : VkAlgArenaState) (rloJ rhiJ : VkAlgRatModel) (vSm vUp : BitVec 64),
              stJ.Wf ∧ st.Extends stJ ∧ VkAlgRatInArena stJ rloJ ∧ VkAlgRatInArena stJ rhiJ ∧
              VkAlgHide (VkCbInv (psi.map (vkAlgNumVal st.limbs)) (step.toNat + 1)
                (rloJ.toRat stJ.limbs) (rhiJ.toRat stJ.limbs)) ∧
              (cell64 smPtr vSm ⋆ cell64 upPtr vUp ⋆ VkCbLoopHeap arenaPtr limbsPtr tmpPtr outPtr
                outCPtr numsPtr polysPtr ratsPtr outCap stJ psi rloJ rhiJ mR) mJ)
          · rintro _Jif ⟨_rcJ, ⟨⟩⟩ mJ
              ⟨stJ, rloJ, rhiJ, vSm, vUp, hWfJ, hExtJ, hInLoJ, hInHiJ, hInvJ, hmJ⟩
            sym => fsteps_nogrp; ftactic =>
            exact vk_ct_stack8_exit (fperm% hmJ : (cell64 smPtr _ ⋆ _) mJ) fun mJ' hmJ' => by
              sym => fsteps_nogrp; ftactic =>
              exact vk_ct_stack8_exit (fperm% hmJ' : (cell64 upPtr _ ⋆ _) mJ') fun mJ'' hmJ'' => by
                sym =>
                  fsteps_nogrp
                  · ftactic => rw [hSt1]; omega
                  · ftactic => exact ⟨by rw [hSt1]; omega, stJ, rloJ, rhiJ, hWfJ, hExtJ, hInLoJ,
                      hInHiJ, ⟨by rw [hSt1]; exact hInvJ.val⟩, fperm% hmJ''⟩
          intro _Jif2 hJif2; apply vkAlg_wp_load64 hLdUp5
        fsteps_nogrp
        · ftactic =>
            have hUpPos : 0 < upCnt := by
              have := vkAlg_bv64_ofNat_toNat hUpLt; have : (0 : BitVec 64).toNat = 0 := rfl; omega
            exact vk_cb_loop_upd_wp hCopy hCopyRat hAdd hWf5 hExt05 hInHi5 hInMid5 hQ
              (fun _ _ hmE => vk_cb_loop_heap_err hRm (by unfold VkCbLoopHeap; exact fperm% hmE))
              (fun st7 rhi7 m9 hWf7 hExt7 hInMid7 hInRhi7 hMidEq7 hRhiEq7 hm9 => by
                rw [wp_jump]; exact hJif2 _ _ ⟨st7, _, rhi7, smV, BitVec.ofNat 64 upCnt, hWf7,
                  hExt7, hInMid7, hInRhi7, ⟨by
                    rw [hMidEq7, hMidEq5, hRhiEq7,
                      show vkAlgNumVal st5.limbs rhi.num = _ from congrArg VkAlgRat.num hHiEq5,
                      show vkAlgNumVal st5.limbs rmid.den = _ from congrArg VkAlgRat.den hMidEq5]
                    exact vk_cb_inv_up hInvL.val (vkReal_rat_valid hInLoL) hUpPos hUpRoots⟩,
                  by unfold VkCbLoopHeap; exact fperm% hm9⟩) (fperm% hm5Hide.val)
        · ftactic =>
            have hUp0 : upCnt = 0 := by
              have := vkAlg_bv64_ofNat_toNat hUpLt; have : (0 : BitVec 64).toNat = 0 := rfl; omega
            apply vkAlg_wp_load64 hLdSm5
          fsteps_nogrp
          · ftactic =>
              have hSm0 : vkAlgIntSign (vkAlgEvalPoly1Hom (psi.map (vkAlgNumVal st.limbs))
                  (vkAlgNumVal stL.limbs rlo.num + vkAlgNumVal stL.limbs rhi.num)
                  (vkAlgNumVal stL.limbs rlo.den + vkAlgNumVal stL.limbs rlo.den)) = 0 := by
                rw [← hSmIntEq]; exact (vkReal_bv_ofInt_inj (vk_intSign_cases _)
                  (Or.inr (Or.inl rfl))).mp (by assumption : BitVec.ofInt 64 smInt = 0)
              have sLo := vkAlgRatAt_to_slot_sep
                (fperm% hm5Hide.val : (VkAlgRatAt (ratsPtr + 640#64) rlo ⋆ _) m5)
              apply wp_call_of_spec; apply hCopyRat
              dsimp only [vals, Arg.val, brepVkAlgCopyRatSpec]
              refine ⟨rmid, _, fperm% sLo, fun mF hmF =>
                vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 768#64) rmid ⋆ _) mF), ?_⟩
              intro m6 hm6; clear hm5Hide
              have hm6Hide : VkAlgHide _ := ⟨vkAlgRatAt_to_slot_sep
                (fperm% hm6 : (VkAlgRatAt (ratsPtr + 704#64) rhi ⋆ _) m6)⟩; clear hm6
            fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hCopyRat
              dsimp only [vals, Arg.val, brepVkAlgCopyRatSpec]
              refine ⟨rmid, _, fperm% hm6Hide.val, fun mF hmF =>
                vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 768#64) rmid ⋆ _) mF), ?_⟩
              intro m7 hm7; clear hm6Hide
              have hm7Hide : VkAlgHide _ := ⟨vkAlg_prefix16_close12 (fperm% (vkAlgRatAt_to_slot_sep
                (fperm% hm7 : (VkAlgRatAt (ratsPtr + 768#64) rmid ⋆ _) m7)))⟩; clear hm7
            fsteps_nogrp; ftactic =>
              exact vk_ct_stack8_exit (fperm% hm7Hide.val : (cell64 smPtr _ ⋆ _) _) fun m7' hm7' =>
                by sym => fsteps_nogrp; ftactic =>
                   exact vk_ct_stack8_exit (fperm% hm7' : (cell64 upPtr _ ⋆ _) _) fun m7'' hm7'' =>
                     by sym => fsteps_nogrp; ftactic =>
                        exact ⟨st5, _, _, hWf5, hExt05, vkAlgRatInArena_zeroPad hInMid5,
                          vkAlgRatInArena_zeroPad hInMid5, ⟨by
                            rw [vkReal_rat_zeroPad, hMidEq5]
                            exact vk_cb_inv_eq hInvL.val (vkReal_rat_valid hInLoL)
                              (hUp0 ▸ hUpRoots) hSm0⟩,
                          by unfold VkCbLoopHeap; exact fperm% hm7''⟩
          · ftactic =>
              have hSmNe : vkAlgIntSign (vkAlgEvalPoly1Hom (psi.map (vkAlgNumVal st.limbs))
                  (vkAlgNumVal stL.limbs rlo.num + vkAlgNumVal stL.limbs rhi.num)
                  (vkAlgNumVal stL.limbs rlo.den + vkAlgNumVal stL.limbs rlo.den)) ≠ 0 :=
                fun h0 => (by assumption : BitVec.ofInt 64 smInt ≠ 0) (by rw [hSmIntEq, h0]; rfl)
              exact vk_cb_loop_upd_wp hCopy hCopyRat hAdd hWf5 hExt05 hInLo5 hInMid5 hQ
                (fun _ _ hmE => vk_cb_loop_heap_err hRm (by unfold VkCbLoopHeap; exact fperm% hmE))
                (fun st7 rlo7 m9 hWf7 hExt7 hInMid7 hInRlo7 hMidEq7 hRloEq7 hm9 => by
                  rw [wp_jump]; exact hJif2 _ _ ⟨st7, rlo7, _, smV, BitVec.ofNat 64 upCnt, hWf7,
                    hExt7, hInRlo7, hInMid7, ⟨by
                      rw [hMidEq7, hMidEq5, hRloEq7,
                        show vkAlgNumVal st5.limbs rlo.num = _ from congrArg VkAlgRat.num hLoEq5,
                        show vkAlgNumVal st5.limbs rmid.den = _ from congrArg VkAlgRat.den hMidEq5]
                      exact vk_cb_inv_lo hInvL.val (vkReal_rat_valid hInLoL)
                        (hUp0 ▸ hUpRoots) hSmNe⟩,
                    by unfold VkCbLoopHeap; exact fperm% hm9⟩) (fperm% hm5Hide.val)
      ftactic =>
        have hSt20 : step.toNat = 20 := by have : BitVec.toNat (20 : BitVec 64) = 20 := rfl; omega
        exact ⟨stL, rlo, rhi, hWfL, hExtL, hInLoL, hInHiL, ⟨hSt20 ▸ hInvL.val⟩, hmLHide.val⟩

#assert_std3 brep_vkalg_cyclo_bracket_frame_wp

end LeanQbe.T.Examples.BRep.Proofs
