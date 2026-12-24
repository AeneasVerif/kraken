/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAlg
public import LeanQbe.T.Examples.BRep.Spec.VKernelAlg
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgWpBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBufHelpers
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgCertHelpers
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgPolyMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBivMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgRealHelpers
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
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Layer 3 Curve-in-Halfspace Certifier WP (`BRep/Proofs/VKernelAlgCertWp.lean`)

FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`, `0 sorry`) WP proof:
* `brep_vkalg_cert_curve_in_halfspace_wp` (fn 22)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelAlg
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

private theorem vk_hs_linp_init_wp {Γ : Env}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {arenaPtr limbsPtr tmpPtr linPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {st5 : VkAlgArenaState} {lin : VkAlgLinHalfModel}
    {mR m5 : Mem 64} {F : Mem 64 → Prop} {Q3 : Post [i64]} {X3 : XPost}
    {kNext : Expr Val Cont [i64]}
    (hN1 : 3584 ≤ nCap) (hN2 : nCap ≤ vkAlgMaxCount)
    (hP1 : 32 ≤ pCap) (hP2 : pCap ≤ vkAlgMaxCount)
    (hB1 : 8 ≤ bCap) (hB2 : bCap ≤ vkAlgMaxCount)
    (hR1 : 16 ≤ rCap) (hR2 : rCap ≤ vkAlgMaxCount)
    (hWf5 : st5.Wf) (hLinRoR : VkAlgLinHalfRoAt linPtr lin mR)
    (hm5 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st5 ⋆ VkAlgWordSlots tmpPtr (4 * 12) ⋆
      VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
      VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
      VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆
      VkAlgWordSlots (bivsPtr + 192#64) 4 ⋆
      VkAlgWordSlots (numsPtr + 70944#64) (4 * 169) ⋆ F ⋆ Eq mR) m5)
    (hCont : ∀ mC4 : Mem 64,
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st5 16 ⋆
       VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆
       array64 (bivsPtr + 192#64) [numsPtr + 70944#64, 2#64, 2#64, 2#64] ⋆
       VkAlgNumAt (numsPtr + 70944#64) { lin.c with pad := 0 } ⋆
       VkAlgNumAt (numsPtr + 70944#64 + 32#64) { lin.a with pad := 0 } ⋆
       VkAlgNumAt (numsPtr + 70944#64 + 64#64) { lin.b with pad := 0 } ⋆
       VkAlgNumAt (numsPtr + 70944#64 + 96#64) ⟨st5.len, 0, 0, 0⟩ ⋆
       VkAlgWordSlots (numsPtr + 70944#64 + 128#64) (4 * 165) ⋆ F ⋆ Eq mR) mC4 →
      wp Γ Q3 X3 kNext mC4) :
    let pLP := bivsPtr + 192#64
    wp Γ Q3 X3
      (Expr.load i64 (Arg.var scrPtr) fun ldN =>
       Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 2217)) fun p3 =>
       Expr.let_ (op2 (OpCode.mul i64) (Arg.var p3.fst) (Arg.imm 32)) fun p4 =>
       Expr.let_ (op2 (OpCode.add i64) (Arg.var ldN) (Arg.var p4.fst)) fun pBuf =>
       Expr.store (Arg.var pBuf.fst) (Arg.var pLP)
         (Expr.let_ (op2 (OpCode.add i64) (Arg.var pLP) (Arg.imm 8)) fun p5 =>
          Expr.store (t := i64) (Arg.imm 2) (Arg.var p5.fst)
            (Expr.let_ (op2 (OpCode.add i64) (Arg.var pLP) (Arg.imm 16)) fun p6 =>
             Expr.store (t := i64) (Arg.imm 2) (Arg.var p6.fst)
               (Expr.let_ (op2 (OpCode.add i64) (Arg.var pLP) (Arg.imm 24)) fun p7 =>
                Expr.store (t := i64) (Arg.imm 2) (Arg.var p7.fst)
                  (Expr.let_ (op2 (OpCode.add i64) (Arg.var arenaPtr) (Arg.imm 8)) fun p8 =>
                   Expr.load i64 (Arg.var p8.fst) fun ldZ0 =>
                   Expr.load i64 (Arg.var pLP) fun ldC0 =>
                   Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 0)) fun q0 =>
                   Expr.let_ (op2 (OpCode.mul i64) (Arg.var q0.fst) (Arg.imm 32)) fun q1 =>
                   Expr.let_ (op2 (OpCode.add i64) (Arg.var ldC0) (Arg.var q1.fst)) fun q2 =>
                   Expr.let_ (op2 (OpCode.add i64) (Arg.var linPtr) (Arg.imm 64)) fun q3 =>
                   Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
                     (Arg.var q2.fst, Arg.var q3.fst, ()) fun _ =>
                   Expr.load i64 (Arg.var pLP) fun ldC1 =>
                   Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 1)) fun q4 =>
                   Expr.let_ (op2 (OpCode.mul i64) (Arg.var q4.fst) (Arg.imm 32)) fun q5 =>
                   Expr.let_ (op2 (OpCode.add i64) (Arg.var ldC1) (Arg.var q5.fst)) fun q6 =>
                   Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
                     (Arg.var q6.fst, Arg.var linPtr, ()) fun _ =>
                   Expr.load i64 (Arg.var pLP) fun ldC2 =>
                   Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 2)) fun q7 =>
                   Expr.let_ (op2 (OpCode.mul i64) (Arg.var q7.fst) (Arg.imm 32)) fun q8 =>
                   Expr.let_ (op2 (OpCode.add i64) (Arg.var ldC2) (Arg.var q8.fst)) fun q9 =>
                   Expr.let_ (op2 (OpCode.add i64) (Arg.var linPtr) (Arg.imm 32)) fun q10 =>
                   Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
                     (Arg.var q9.fst, Arg.var q10.fst, ()) fun _ =>
                   Expr.load i64 (Arg.var pLP) fun ldC3 =>
                   Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 3)) fun r0 =>
                   Expr.let_ (op2 (OpCode.mul i64) (Arg.var r0.fst) (Arg.imm 32)) fun r1 =>
                   Expr.let_ (op2 (OpCode.add i64) (Arg.var ldC3) (Arg.var r1.fst)) fun r2 =>
                   Expr.store (Arg.var ldZ0) (Arg.var r2.fst)
                     (Expr.load i64 (Arg.var pLP) fun ldC4 =>
                      Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 3)) fun r3 =>
                      Expr.let_ (op2 (OpCode.mul i64) (Arg.var r3.fst) (Arg.imm 32)) fun r4 =>
                      Expr.let_ (op2 (OpCode.add i64) (Arg.var ldC4) (Arg.var r4.fst)) fun r5 =>
                      Expr.let_ (op2 (OpCode.add i64) (Arg.var r5.fst) (Arg.imm 8)) fun r6 =>
                      Expr.store (t := i64) (Arg.imm 0) (Arg.var r6.fst)
                        (Expr.load i64 (Arg.var pLP) fun ldC5 =>
                         Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 3)) fun r7 =>
                         Expr.let_ (op2 (OpCode.mul i64) (Arg.var r7.fst) (Arg.imm 32)) fun r8 =>
                         Expr.let_ (op2 (OpCode.add i64) (Arg.var ldC5) (Arg.var r8.fst)) fun r9 =>
                         Expr.let_ (op2 (OpCode.add i64) (Arg.var r9.fst) (Arg.imm 16)) fun r10 =>
                         Expr.store (t := i64) (Arg.imm 0) (Arg.var r10.fst)
                           (Expr.load i64 (Arg.var pLP) fun ldC6 =>
                            Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 3)) fun r11 =>
                            Expr.let_ (op2 (OpCode.mul i64) (Arg.var r11.fst) (Arg.imm 32))
                              fun r12 =>
                            Expr.let_ (op2 (OpCode.add i64) (Arg.var ldC6) (Arg.var r12.fst))
                              fun r13 =>
                            Expr.let_ (op2 (OpCode.add i64) (Arg.var r13.fst) (Arg.imm 24))
                              fun r14 =>
                            Expr.store (t := i64) (Arg.imm 0) (Arg.var r14.fst)
                              kNext)))))))) m5 := by
  dsimp only
  have hN2217 := vkAlg_bv64_idx32_k (k := 2217#64) (c := 70944#64)
  have hI1 := vkAlg_bv64_idx32_k (k := 1#64) (c := 32#64)
  have hI2 := vkAlg_bv64_idx32_k (k := 2#64) (c := 64#64)
  have hI3 := vkAlg_bv64_idx32_k (k := 3#64) (c := 96#64)
  have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hScrRo5 := vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hm5)
  have hm5_16 := vkAlg_prefix16_close12 (fperm% (vk_limbs_to_prefix12 (fperm% hm5)))
  obtain ⟨olp0, olp1, olp2, olp3, hmLP0⟩ := vk_cert_linp_init
    (hdrPtr := bivsPtr + 192#64) (bufPtr := numsPtr + 70944#64) (fperm% hm5_16)
  have hLP_Ar := vkAlgArenaLimbsAt_open (fperm% (vk_prefix12_to_limbs (fperm%
    (vkAlg_prefix16_open12 (fperm% hmLP0 : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) _)) :
      (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) _)) :
    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st5 ⋆ _) _)
  have hLdALenLP := (vkAlg_arena_hdr_loads (fperm% hLP_Ar.2 : (array64 arenaPtr _ ⋆ _) _)).2.1
  have hLdLPc0 := loadVal_array64 (i := 0) (by simp)
    (fperm% hmLP0 : (array64 (bivsPtr + 192#64) _ ⋆ _) _)
  simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at hLdLPc0
  have hmLP0Hide : VkAlgHide _ := ⟨hmLP0⟩; clear hmLP0 hm5_16 hm5 hLP_Ar
  apply vkAlg_wp_load64 hScrRo5.2.2.2.2.2.2.2.2.1
  fsteps_straight; rw [hN2217]; apply vkAlg_wp_store64 olp0
  fsteps_straight; apply vkAlg_wp_store64_imm olp1
  fsteps_straight; apply vkAlg_wp_store64_imm olp2
  fsteps_straight; apply vkAlg_wp_store64_imm olp3
  fsteps_straight; apply vkAlg_wp_load64 hLdALenLP
  fsteps_straight; apply vkAlg_wp_load64 hLdLPc0
  fsteps_straight; rw [vkAlg_bv64_idx32_0]
  apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
  refine ⟨lin.c, _, fperm% hmLP0Hide.val,
    fun mF hmF => (vkAlgLinHalfRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hLinRoR).2.2, ?_⟩
  intro mC1 hmC1
  have hLdLPc1 : loadVal mC1 i64 (bivsPtr + 192#64) = some (numsPtr + 70944#64) := by
    simpa using loadVal_array64 (i := 0) (by simp)
      (fperm% hmC1 : (array64 (bivsPtr + 192#64) _ ⋆ _) mC1)
  fsteps_straight; apply vkAlg_wp_load64 hLdLPc1
  fsteps_straight; rw [hI1]
  apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
  refine ⟨lin.a, _, fperm% hmC1,
    fun mF hmF => (vkAlgLinHalfRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hLinRoR).1, ?_⟩
  intro mC2 hmC2
  have hLdLPc2 : loadVal mC2 i64 (bivsPtr + 192#64) = some (numsPtr + 70944#64) := by
    simpa using loadVal_array64 (i := 0) (by simp)
      (fperm% hmC2 : (array64 (bivsPtr + 192#64) _ ⋆ _) mC2)
  fsteps_straight; apply vkAlg_wp_load64 hLdLPc2
  fsteps_straight; rw [hI2]
  apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
  refine ⟨lin.b, _, fperm% hmC2,
    fun mF hmF => (vkAlgLinHalfRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hLinRoR).2.1, ?_⟩
  intro mC3 hmC3
  have hLen5 := hWf5.1; have hCap5 := hWf5.2.1
  let z0N : VkAlgNumModel := ⟨st5.len, 0, 0, 0⟩
  obtain ⟨oz0, oz1, oz2, oz3, ⟨_, hK1⟩, ⟨_, hK2⟩, ⟨_, hK3⟩, hmC4⟩ := vk_numSlot_store_keep
    (p := numsPtr + 70944#64 + 96#64)
    (P := array64 (bivsPtr + 192#64) [numsPtr + 70944#64, 2#64, 2#64, 2#64])
    z0N (by dsimp [z0N]; omega) (by dsimp [z0N]; decide) (by dsimp [z0N]; decide)
    (by dsimp [z0N]; decide) (fperm% hmC3)
  have hLdLPc3 := loadVal_array64 (i := 0) (by simp)
    (fperm% hmC3 : (array64 (bivsPtr + 192#64) _ ⋆ _) mC3)
  have hLdLPc4 := loadVal_array64 (i := 0) (by simp) hK1
  have hLdLPc5 := loadVal_array64 (i := 0) (by simp) hK2
  have hLdLPc6 := loadVal_array64 (i := 0) (by simp) hK3
  simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at hLdLPc3 hLdLPc4
  simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at hLdLPc5 hLdLPc6
  fsteps_straight; apply vkAlg_wp_load64 hLdLPc3
  fsteps_straight; rw [hI3]; apply vkAlg_wp_store64 oz0
  fsteps_straight; apply vkAlg_wp_load64 hLdLPc4
  fsteps_straight; rw [hI3]; apply vkAlg_wp_store64_imm oz1
  fsteps_straight; apply vkAlg_wp_load64 hLdLPc5
  fsteps_straight; rw [hI3]; apply vkAlg_wp_store64_imm oz2
  fsteps_straight; apply vkAlg_wp_load64 hLdLPc6
  fsteps_straight; rw [hI3]; apply vkAlg_wp_store64_imm oz3
  fsteps_straight
  exact hCont _ (fperm% hmC4)

private theorem vk_hs_linp_a0_wp {Γ : Env}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {linPtr numsPtr bivsPtr : BitVec 64} {lin : VkAlgLinHalfModel} {z0N : VkAlgNumModel}
    {mR mC4 : Mem 64} {F : Mem 64 → Prop} {Q3 : Post [i64]} {X3 : XPost} {Jlp : Cont []}
    (hLinRoR : VkAlgLinHalfRoAt linPtr lin mR)
    (hmC4 : (array64 (bivsPtr + 192#64) [numsPtr + 70944#64, 2#64, 2#64, 2#64] ⋆
      VkAlgNumAt (numsPtr + 70944#64) { lin.c with pad := 0 } ⋆
      VkAlgNumAt (numsPtr + 70944#64 + 32#64) { lin.a with pad := 0 } ⋆
      VkAlgNumAt (numsPtr + 70944#64 + 64#64) { lin.b with pad := 0 } ⋆
      VkAlgNumAt (numsPtr + 70944#64 + 96#64) z0N ⋆
      VkAlgWordSlots (numsPtr + 70944#64 + 128#64) (4 * 165) ⋆ F ⋆ Eq mR) mC4)
    (hJlp : ∀ mB2 : Mem 64,
      (array64 (bivsPtr + 192#64) [numsPtr + 70944#64, 1#64, 2#64, 1#64] ⋆
       VkAlgNumArrayAt (numsPtr + 70944#64) [{ lin.c with pad := 0 }, { lin.b with pad := 0 }] ⋆
       VkAlgWordSlots (numsPtr + 70944#64 + BitVec.ofNat 64 (32 * (2 * 1)))
         (4 * (169 - 2 * 1)) ⋆ F ⋆ Eq mR) mB2 →
      wp Γ Q3 X3 (Expr.jump Jlp ()) mB2) :
    wp Γ Q3 X3
      (Expr.let_ (op2 (OpCode.add i64) (Arg.var (bivsPtr + 192#64)) (Arg.imm 8)) fun p1 =>
       Expr.store (t := i64) (Arg.imm 1) (Arg.var p1.fst)
         (Expr.let_ (op2 (OpCode.add i64) (Arg.var (bivsPtr + 192#64)) (Arg.imm 24)) fun p2 =>
          Expr.store (t := i64) (Arg.imm 1) (Arg.var p2.fst)
            (Expr.load i64 (Arg.var (bivsPtr + 192#64)) fun ld =>
             Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 1)) fun p3 =>
             Expr.let_ (op2 (OpCode.mul i64) (Arg.var p3.fst) (Arg.imm 32)) fun p4 =>
             Expr.let_ (op2 (OpCode.add i64) (Arg.var ld) (Arg.var p4.fst)) fun p5 =>
             Expr.let_ (op2 (OpCode.add i64) (Arg.var linPtr) (Arg.imm 32)) fun p6 =>
             Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
               (Arg.var p5.fst, Arg.var p6.fst, ()) fun _ =>
             Expr.jump Jlp ()))) mC4 := by
  have hI1 := vkAlg_bv64_idx32_k (k := 1#64) (c := 32#64)
  obtain ⟨ou1, hmU1⟩ := store_array64 1#64 (i := 1) (by simp)
    (fperm% hmC4 : (array64 (bivsPtr + 192#64) _ ⋆ _) mC4)
  simp only [List.set_cons_succ, List.set_cons_zero] at hmU1
  obtain ⟨ou3, hmU3⟩ := store_array64 1#64 (i := 3) (by simp) hmU1
  simp only [List.set_cons_succ, List.set_cons_zero] at hmU3
  have hLdLPu := loadVal_array64 (i := 0) (by simp) hmU3
  simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at hLdLPu
  have hmU3Sl := vkAlgNumAt_to_slot_sep
    (fperm% hmU3 : (VkAlgNumAt (numsPtr + 70944#64 + 32#64) { lin.a with pad := 0 } ⋆ _) _)
  fsteps_straight; apply vkAlg_wp_store64_imm ou1
  fsteps_straight; apply vkAlg_wp_store64_imm ou3
  fsteps_straight; apply vkAlg_wp_load64 hLdLPu
  fsteps_straight; rw [hI1]
  apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
  refine ⟨lin.b, _, fperm% hmU3Sl,
    fun mF hmF => (vkAlgLinHalfRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hLinRoR).2.1, ?_⟩
  intro mB2 hmB2
  have hmPk2 := vk_cert_linp_pack2 (fperm% hmB2 :
    (VkAlgNumAt (numsPtr + 70944#64) _ ⋆ VkAlgNumAt (numsPtr + 70944#64 + 32#64) _ ⋆
     VkAlgNumAt (numsPtr + 70944#64 + 64#64) _ ⋆ VkAlgNumAt (numsPtr + 70944#64 + 96#64) _ ⋆
     VkAlgWordSlots (numsPtr + 70944#64 + 128#64) (4 * 165) ⋆ _) mB2)
  exact hJlp mB2 (fperm% hmPk2)

private abbrev VkHsLcvHeap (arenaPtr limbsPtr tmpPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
    sLcPtr pCntPtr : BitVec 64) (nCap pCap bCap rCap luF lvF : Nat)
    (st : VkAlgArenaState) (gridF : List VkAlgNumModel) (sLcV pCntV : BitVec 64)
    (F : Mem 64 → Prop) (mR : Mem 64) : Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
  VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆
  VkAlgWordSlots numsPtr (4 * 1710) ⋆
  array64 (bivsPtr + 160#64)
    [numsPtr + 65536#64, BitVec.ofNat 64 luF, BitVec.ofNat 64 lvF, 13#64] ⋆
  VkAlgNumArrayAt (numsPtr + 65536#64) gridF ⋆
  VkAlgPoly1BufSlot (polysPtr + 704#64) (numsPtr + 85984#64) 33 ⋆
  VkAlgWordSlots polysPtr (4 * 22) ⋆
  cell64 sLcPtr sLcV ⋆ cell64 pCntPtr pCntV ⋆ F ⋆ Eq mR

private theorem vk_hs_lcv_loop_wp {Γ : Env}
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    (hSturm : Γ.Has "brep_vkalg_poly1_sturm_count" brepVkAlgPoly1SturmCountSpec)
    (hLcV : Γ.Has "brep_vkalg_poly2_lc_v" brepVkAlgPoly2LcVSpec)
    {arenaPtr limbsPtr tmpPtr segPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
      sLcPtr pCntPtr rcInit : BitVec 64}
    {nCap pCap bCap rCap lu lv su luF lvF : Nat}
    {st st2 : VkAlgArenaState} {grid gridF : List VkAlgNumModel} {u0 u1 : VkAlgRatModel}
    {F : Mem 64 → Prop} {mR m0 : Mem 64} {Q3 : Post [i64]} {X3 : XPost} {doneP : Cont [i64]}
    {kNext : Expr Val Cont [i64]}
    (hN1 : 3584 ≤ nCap) (hN2 : nCap ≤ vkAlgMaxCount)
    (hP1 : 32 ≤ pCap) (hP2 : pCap ≤ vkAlgMaxCount)
    (hB1 : 8 ≤ bCap) (hB2 : bCap ≤ vkAlgMaxCount)
    (hR1 : 16 ≤ rCap) (hR2 : rCap ≤ vkAlgMaxCount)
    (hWf : st.Wf) (hWf2 : st2.Wf) (hExt02 : st.Extends st2)
    (hGridIn : VkAlgPoly2GridInArena st lu lv su grid)
    (hLuF : luF ≤ 13) (hSuF : 13 ≤ vkAlgMaxBivLen) (hLvF : lvF ≤ vkAlgMaxBivLen)
    (hGFLen : gridF.length = lvF * 13)
    (hGFIn : VkAlgPoly2GridInArena st2 luF lvF 13 gridF)
    (hU0In : VkAlgRatInArena st u0) (hU1In : VkAlgRatInArena st u1)
    (hSegRoR : VkAlgCurveSegRoAt segPtr lu lv su grid u0 u1 mR)
    (hm0 : VkHsLcvHeap arenaPtr limbsPtr tmpPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
      sLcPtr pCntPtr nCap pCap bCap rCap luF lvF st2 gridF 0#64 0#64 F mR m0)
    (hExit : ∀ (rcE : BitVec 64) (stE : VkAlgArenaState) (mE : Mem 64) (sLcV pCntV : BitVec 64),
      vkAlgStatusOk rcE → stE.Wf → st.Extends stE →
      VkHsLcvHeap arenaPtr limbsPtr tmpPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
        sLcPtr pCntPtr nCap pCap bCap rCap luF lvF stE gridF sLcV pCntV F mR mE →
      wp Γ Q3 X3 (Expr.jump doneP (Arg.var rcE, ())) mE)
    (hCont : ∀ (st5 : VkAlgArenaState) (sLcV pCntV : BitVec 64) (m5 : Mem 64),
      st5.Wf → st2.Extends st5 → 0 < lu → 0 < lv → 0 < luF →
      (∀ u : CReal, vkAlgRatToReal (u0.toRat st.limbs) ≤ u →
        u ≤ vkAlgRatToReal (u1.toRat st.limbs) →
        vkAlgEvalPoly1Real (vkAlgPoly2LcV (vkAlgGridToPoly2 st2.limbs luF lvF 13 gridF)) u ≠ 0) →
      VkHsLcvHeap arenaPtr limbsPtr tmpPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
        sLcPtr pCntPtr nCap pCap bCap rCap luF lvF st5 gridF sLcV pCntV F mR m5 →
      wp Γ Q3 X3 kNext m5) :
    wp Γ Q3 X3
      (Expr.group (sig := [[i64, i64]])
        (fun Js =>
          Blocks.cons
            (fun (p : Tup Val [i64, i64]) =>
              Expr.let_ (op2 (OpCode.cmp .ult i64 .bool rfl) (Arg.var p.snd.fst) (Arg.imm 2))
                fun p_1 =>
              Expr.jnz (Arg.var p_1.fst)
                (Expr.group (sig := [[i64]])
                  (fun _ =>
                    Blocks.cons
                      (fun (p_2 : Tup Val [i64]) =>
                        Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_poly2_lc_v"
                          (Arg.var p_2.fst, Arg.var (polysPtr + 704#64), ()) fun p_3 =>
                        Expr.let_ (op2 (OpCode.cmp .ne i64 .bool rfl) (Arg.var p_3.fst) (Arg.imm 1))
                          fun p_4 =>
                        Expr.jnz (Arg.var p_4.fst) (Expr.jump doneP (Arg.var p_3.fst, ()))
                          (Expr.let_
                            (op2 (OpCode.add i64) (Arg.var (polysPtr + 704#64)) (Arg.imm 8))
                            fun p_5 =>
                          Expr.load i64 (Arg.var p_5.fst) fun ld =>
                          Expr.let_ (op2 (OpCode.cmp .eq i64 .bool rfl) (Arg.var ld) (Arg.imm 0))
                            fun p_6 =>
                          Expr.jnz (Arg.var p_6.fst) (Expr.jump doneP (Arg.imm 1, ()))
                            (Expr.store (t := i64) (Arg.imm 0) (Arg.var sLcPtr)
                              (Expr.let_ (op2 (OpCode.add i64) (Arg.var segPtr) (Arg.imm 32))
                                fun p_7 =>
                              Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                                "brep_vkalg_poly1_eval_rat_sgn"
                                (Arg.var arenaPtr, Arg.var (polysPtr + 704#64),
                                  Arg.var p_7.fst, Arg.var sLcPtr, ()) fun p_8 =>
                              Expr.let_
                                (op2 (OpCode.cmp .ne i64 .bool rfl) (Arg.var p_8.fst) (Arg.imm 1))
                                fun p_9 =>
                              Expr.jnz (Arg.var p_9.fst) (Expr.jump doneP (Arg.var p_8.fst, ()))
                                (Expr.load i64 (Arg.var sLcPtr) fun ld_1 =>
                                Expr.let_
                                  (op2 (OpCode.cmp .eq i64 .bool rfl) (Arg.var ld_1) (Arg.imm 0))
                                  fun p_10 =>
                                Expr.jnz (Arg.var p_10.fst) (Expr.jump doneP (Arg.imm 1, ()))
                                  (Expr.store (t := i64) (Arg.imm 0) (Arg.var pCntPtr)
                                    (Expr.let_
                                      (op2 (OpCode.add i64) (Arg.var segPtr) (Arg.imm 32))
                                      fun p_11 =>
                                    Expr.let_
                                      (op2 (OpCode.add i64) (Arg.var segPtr) (Arg.imm 96))
                                      fun p_12 =>
                                    Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                                      "brep_vkalg_poly1_sturm_count"
                                      (Arg.var arenaPtr, Arg.var (polysPtr + 704#64),
                                        Arg.var p_11.fst, Arg.var p_12.fst, Arg.var pCntPtr,
                                        Arg.var scrPtr, ()) fun p_13 =>
                                    Expr.let_
                                      (op2 (OpCode.cmp .ne i64 .bool rfl)
                                        (Arg.var p_13.fst) (Arg.imm 1)) fun p_14 =>
                                    Expr.jnz (Arg.var p_14.fst)
                                      (Expr.jump doneP (Arg.var p_13.fst, ()))
                                      (Expr.load i64 (Arg.var pCntPtr) fun ld_2 =>
                                      Expr.let_
                                        (op2 (OpCode.cmp .ugt i64 .bool rfl)
                                          (Arg.var ld_2) (Arg.imm 0)) fun p_15 =>
                                      Expr.jnz (Arg.var p_15.fst)
                                        (Expr.jump doneP (Arg.imm 1, ()))
                                        (Expr.let_
                                          (op2 (OpCode.add i64) (Arg.var p.snd.fst) (Arg.imm 1))
                                          fun p_16 =>
                                        Expr.jump Js.fst
                                          (Arg.var p_13.fst, Arg.var p_16.fst, ()))))))))))
                      Blocks.nil)
                  fun Js_1 =>
                    Expr.let_ (op2 (OpCode.cmp .eq i64 .bool rfl) (Arg.var p.snd.fst) (Arg.imm 0))
                      fun p_c =>
                    Expr.jnz (Arg.var p_c.fst) (Expr.jump Js_1.fst (Arg.var segPtr, ()))
                      (Expr.jump Js_1.fst (Arg.var (bivsPtr + 160#64), ())))
                kNext)
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.var rcInit, Arg.imm 0, ())) m0 := by
  floop_inv
    (inv := fun (_, lci, ()) ml => lci.toNat ≤ 2 ∧
      ∃ (stL : VkAlgArenaState) (sLcV pCntV : BitVec 64),
        stL.Wf ∧ st2.Extends stL ∧
        VkAlgHide ((1 ≤ lci.toNat → 0 < lu ∧ 0 < lv) ∧
          (2 ≤ lci.toNat → 0 < luF ∧ ∀ u : CReal, vkAlgRatToReal (u0.toRat st.limbs) ≤ u →
            u ≤ vkAlgRatToReal (u1.toRat st.limbs) →
            vkAlgEvalPoly1Real (vkAlgPoly2LcV (vkAlgGridToPoly2 st2.limbs luF lvF 13 gridF)) u ≠
              0)) ∧
        VkHsLcvHeap arenaPtr limbsPtr tmpPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
          sLcPtr pCntPtr nCap pCap bCap rCap luF lvF stL gridF sLcV pCntV F mR ml)
    (μ := fun (_, lci, ()) => 2 - lci.toNat)
  · fjump; exact ⟨Nat.zero_le 2, st2, 0#64, 0#64, hWf2, vkAlgArenaExtends_refl st2,
      ⟨fun h => by simp at h, fun h => by simp at h⟩, hm0⟩
  rename_i ml ihL hLciLe stL sLcV pCntV hWfL hExt2L hLcInv hmL
  have hExt0L := vkAlgArenaExtends_trans hExt02 hExt2L
  have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
  fsteps_straight; fguard => hLciLt _
  · have hLciLt2 : lci.toNat < 2 := by have : (2#64 : BitVec 64).toNat = 2 := rfl; omega
    have hLci1 : (lci + 1).toNat = lci.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
    apply wp_join_group (ts := [i64]) (P := fun (lcp, ()) mP => mP = ml ∧
      ∃ luC lvC suC gC, VkAlgPoly2GridInArena stL luC lvC suC gC ∧
        VkAlgHide ((lci.toNat = 0 → luC = lu ∧ lvC = lv ∧
            vkAlgGridToPoly2 stL.limbs luC lvC suC gC = vkAlgGridToPoly2 st.limbs lu lv su grid) ∧
          (lci.toNat = 1 → luC = luF ∧ lvC = lvF ∧
            vkAlgGridToPoly2 stL.limbs luC lvC suC gC =
              vkAlgGridToPoly2 st2.limbs luF lvF 13 gridF)) ∧
        (∀ mF, (array64 (bivsPtr + 160#64)
            [numsPtr + 65536#64, BitVec.ofNat 64 luF, BitVec.ofNat 64 lvF, 13#64] ⋆
          VkAlgNumArrayAt (numsPtr + 65536#64) gridF ⋆ Eq mR ⋆
          (fun _ => True)) mF → VkAlgPoly2RoAt lcp luC lvC suC gC mF))
    · rintro _Jlcp ⟨lcp, ⟨⟩⟩ mP ⟨rfl, luC, lvC, suC, gC, hGCIn, hCurEq, hGCRo⟩
      have hGCRo' : ∀ {F : Mem 64 → Prop} {mF : Mem 64},
          (array64 (bivsPtr + 160#64)
            [numsPtr + 65536#64, BitVec.ofNat 64 luF, BitVec.ofNat 64 lvF, 13#64] ⋆
           VkAlgNumArrayAt (numsPtr + 65536#64) gridF ⋆ Eq mR ⋆ F) mF →
          VkAlgPoly2RoAt lcp luC lvC suC gC mF := fun {F} {mF} hmF => by
        apply hGCRo mF
        obtain ⟨m1, m2, hu, hdj, h1, _⟩ := sep_iff.mp (fperm% hmF :
          ((array64 (bivsPtr + 160#64) _ ⋆ VkAlgNumArrayAt (numsPtr + 65536#64) gridF ⋆
            Eq mR) ⋆ F) mF)
        have hT : ((array64 (bivsPtr + 160#64) _ ⋆ VkAlgNumArrayAt (numsPtr + 65536#64) gridF ⋆
            Eq mR) ⋆ (fun _ => True)) mF := sep_iff.mpr ⟨m1, m2, hu, hdj, h1, trivial⟩
        exact fperm% hT
      apply wp_call_of_spec; apply hLcV; dsimp only [vals, Arg.val, brepVkAlgPoly2LcVSpec]
      by_cases hNullL : lcp = 0#64 ∨ polysPtr + 704#64 = 0#64
      · refine Or.inl ⟨hNullL, ?_⟩
        fguard; fsteps_straight
        exact hExit 3#64 stL mP sLcV pCntV vkAlg_statusOk_3 hWfL hExt0L hmLHide.val
      refine Or.inr ⟨fun h => hNullL (Or.inl h), fun h => hNullL (Or.inr h),
        numsPtr + 85984#64, stL, luC, lvC, suC, 33, gC, _, hGCIn, fperm% hmLHide.val,
        fun mF hmF => hGCRo' (fperm% hmF), ?_⟩
      intro rc3 m3 hRc3 h3Ok h3Err
      fguard => hNe3 hEq3
      · exact hExit rc3 stL m3 sLcV pCntV hRc3 hWfL hExt0L (fperm% (h3Err hNe3))
      obtain ⟨lcCs, hLcMapEq, hm3⟩ := h3Ok hEq3
      obtain ⟨hLcLen, hLcCap, hLcIn, hLcTop, lcPad, hm3Lo⟩ := vk_poly1BufAt_open
        (fperm% hm3 : (VkAlgPoly1BufAt (polysPtr + 704#64) (numsPtr + 85984#64) 33 stL lcCs ⋆ _) m3)
      rcases vk_poly1Buf_parts_to_ro hLcLen hLcCap (fperm% hm3Lo) with
        ⟨_, _, _, _, _, hLdLcLen, _, _, _⟩
      have hm3Hide : VkAlgHide _ := ⟨hm3Lo⟩; clear hm3 hm3Lo
      fsteps_straight; apply vkAlg_wp_load64 hLdLcLen; fguard => _ hLcNe0
      · exact hExit 1#64 stL m3 sLcV pCntV vkAlg_statusOk_1 hWfL hExt0L
          (fperm% (vk_poly1Buf_parts_to_slot hLcLen hLcCap (fperm% hm3Hide.val)))
      have hLcPos : 0 < lcCs.length := vkAlg_bv64_ne0_pos hLcNe0
      have hLcNeNil : lcCs ≠ [] := fun h0 => by rw [h0] at hLcPos; simp at hLcPos
      have hLcNormNe : VkAlgHide (vkAlgPoly1Norm (lcCs.map (vkAlgNumVal stL.limbs)) ≠ []) :=
        ⟨vk_cw_norm_ne_of_top_pos hLcIn hLcNeNil (hLcTop hLcPos)⟩
      obtain ⟨okS0, hmS0⟩ := store_cell64 0#64
        (fperm% hm3Hide.val : (cell64 sLcPtr sLcV ⋆ _) m3)
      have hmS0Hide : VkAlgHide _ := ⟨hmS0⟩; clear hmS0 hm3Hide
      fsteps_straight; apply vkAlg_wp_store64_imm okS0; fsteps_straight
      apply wp_call_of_spec; apply hEval; dsimp only [vals, Arg.val, brepVkAlgPoly1EvalRatSgnSpec]
      by_cases hNullE1 :
          arenaPtr = 0#64 ∨ polysPtr + 704#64 = 0#64 ∨ segPtr + 32#64 = 0#64 ∨ sLcPtr = 0#64
      · refine Or.inl ⟨hNullE1, ?_⟩
        fguard
        exact hExit 3#64 stL _ 0#64 pCntV vkAlg_statusOk_3 hWfL hExt0L
          (fperm% (vk_poly1Buf_parts_to_slot hLcLen hLcCap (fperm% hmS0Hide.val)))
      obtain ⟨hU0NL, _⟩ := vkAlgNumInArena_extends hWf hWfL hExt0L hU0In.1
      obtain ⟨hU0DL, _⟩ := vkAlgNumInArena_extends hWf hWfL hExt0L hU0In.2.1
      refine Or.inr ⟨fun h => hNullE1 (Or.inl h), fun h => hNullE1 (Or.inr (Or.inl h)),
        fun h => hNullE1 (Or.inr (Or.inr (Or.inl h))),
        fun h => hNullE1 (Or.inr (Or.inr (Or.inr h))),
        limbsPtr, tmpPtr, stL, ⟨lcCs, 33, lcPad.toNat⟩, u0, 0#64, _, hLcIn, hU0NL, hU0DL,
        fperm% hmS0Hide.val,
        fun mF hmF => ⟨vk_poly1Buf_parts_to_ro hLcLen hLcCap (fperm% hmF),
          (vkAlgCurveSegRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR).2.1⟩, ?_⟩
      intro rc4 st4 m4 hRc4 hWf4 hExt4 h4Ok h4Err
      have hExt24 := vkAlgArenaExtends_trans hExt2L hExt4
      have hExt04 := vkAlgArenaExtends_trans hExt0L hExt4
      fguard => hNe4 hEq4
      · exact hExit rc4 st4 m4 0#64 pCntV (vkAlg_statusOk_of_1356 hRc4) hWf4 hExt04
          (fperm% (vk_poly1Buf_parts_to_slot hLcLen hLcCap (fperm% (h4Err hNe4))))
      obtain ⟨_, _, hm4⟩ := h4Ok hEq4
      let sLcBv := BitVec.ofInt 64 (vkAlgIntSign (vkAlgEvalPoly1Hom
        (lcCs.map (vkAlgNumVal stL.limbs)) (vkAlgNumVal stL.limbs u0.num)
        (vkAlgNumVal stL.limbs u0.den)))
      have hLdSLc := loadVal_cell64 (fperm% hm4 : (cell64 sLcPtr sLcBv ⋆ _) m4)
      have hm4Hide : VkAlgHide _ := ⟨hm4⟩; clear hm4
      fsteps_straight; apply vkAlg_wp_load64 hLdSLc; fguard => _ hSLcNe0
      · exact hExit 1#64 st4 m4 _ pCntV vkAlg_statusOk_1 hWf4 hExt04
          (fperm% (vk_poly1Buf_parts_to_slot hLcLen hLcCap (fperm% hm4Hide.val)))
      have hEvalU0Ne : VkAlgHide (vkAlgEvalPoly1Real (lcCs.map (vkAlgNumVal stL.limbs))
          (vkAlgRatToReal (u0.toRat st.limbs)) ≠ 0) := ⟨fun h0 => by
        apply hSLcNe0
        dsimp only [sLcBv]
        rw [(vkAlgNumInArena_extends hWf hWfL hExt0L hU0In.1).2,
          (vkAlgNumInArena_extends hWf hWfL hExt0L hU0In.2.1).2]
        have hSgn := vkReal_eval_sgn_real (lcCs.map (vkAlgNumVal stL.limbs))
          (vkReal_rat_valid hU0In)
        unfold VkAlgRatModel.toRat at hSgn h0; dsimp only at hSgn h0
        rw [hSgn, h0, vkReal_realSign_eq_iff.2.1.mpr rfl]; rfl⟩
      obtain ⟨okP0, hmP0⟩ := store_cell64 0#64
        (fperm% hm4Hide.val : (cell64 pCntPtr pCntV ⋆ _) m4)
      have hmPSt := vk_cert_sturm_carve
        (fperm% hmP0 : (VkAlgWordSlots numsPtr (4 * 1710) ⋆ VkAlgWordSlots polysPtr (4 * 22) ⋆ _) _)
      have hmPHide : VkAlgHide _ := ⟨hmPSt⟩; clear hmP0 hmPSt hm4Hide
      fsteps_straight; apply vkAlg_wp_store64_imm okP0; fsteps_straight
      apply wp_call_of_spec; apply hSturm; dsimp only [vals, Arg.val, brepVkAlgPoly1SturmCountSpec]
      by_cases hNullP : arenaPtr = 0#64 ∨ polysPtr + 704#64 = 0#64 ∨ pCntPtr = 0#64 ∨ scrPtr = 0#64
      · refine Or.inl ⟨hNullP, ?_⟩
        fguard
        exact hExit 3#64 st4 _ _ 0#64 vkAlg_statusOk_3 hWf4 hExt04
          (fperm% (vk_poly1Buf_parts_to_slot hLcLen hLcCap
            (fperm% (vk_cert_sturm_uncarve (fperm% hmPHide.val)))))
      obtain ⟨hLcIn4, _⟩ := vkAlgListNumInArena_extends hWfL hWf4 hExt4 hLcIn
      obtain ⟨hU0N4, _⟩ := vkAlgNumInArena_extends hWf hWf4 hExt04 hU0In.1
      obtain ⟨hU0D4, _⟩ := vkAlgNumInArena_extends hWf hWf4 hExt04 hU0In.2.1
      obtain ⟨hU1N4, _⟩ := vkAlgNumInArena_extends hWf hWf4 hExt04 hU1In.1
      obtain ⟨hU1D4, _⟩ := vkAlgNumInArena_extends hWf hWf4 hExt04 hU1In.2.1
      refine Or.inr ⟨fun h => hNullP (Or.inl h), fun h => hNullP (Or.inr (Or.inl h)),
        fun h => hNullP (Or.inr (Or.inr (Or.inl h))),
        fun h => hNullP (Or.inr (Or.inr (Or.inr h))),
        limbsPtr, tmpPtr, numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap,
        st4, ⟨lcCs, 33, lcPad.toNat⟩, u0, u1, 0#64, _, hLcIn4, fperm% hmPHide.val,
        fun mF hmF => ⟨vk_poly1Buf_parts_to_ro hLcLen hLcCap (fperm% hmF),
          vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hmF),
          fun _ _ => ⟨hU0N4, hU0D4, hU1N4, hU1D4,
            (vkAlgCurveSegRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR).2.1,
            (vkAlgCurveSegRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR).2.2⟩⟩, ?_⟩
      intro rc5 pCntN st5 m5 hRc5 hWf5 hExt5 h5Ok h5Err
      have hExt25 := vkAlgArenaExtends_trans hExt24 hExt5
      have hExt05 := vkAlgArenaExtends_trans hExt04 hExt5
      fguard => hNe5 hEq5
      · exact hExit rc5 st5 m5 _ 0#64 hRc5 hWf5 hExt05
          (fperm% (vk_poly1Buf_parts_to_slot hLcLen hLcCap
            (fperm% (vk_cert_sturm_uncarve (fperm% (h5Err hNe5))))))
      obtain ⟨hPCntLt, hPtrs, _, hBnd, hm5⟩ := h5Ok hEq5
      have hm5Slot := vk_poly1Buf_parts_to_slot hLcLen hLcCap (fperm% (vk_cert_sturm_uncarve
        (fperm% hm5)))
      have hLdPCnt :=
        loadVal_cell64 (fperm% hm5Slot : (cell64 pCntPtr (BitVec.ofNat 64 pCntN) ⋆ _) m5)
      have hm5Hide : VkAlgHide _ := ⟨hm5Slot⟩; clear hm5 hm5Slot
      fsteps_straight; apply vkAlg_wp_load64 hLdPCnt; fguard => _ hPCnt0
      · exact hExit 1#64 st5 m5 _ (BitVec.ofNat 64 pCntN) vkAlg_statusOk_1 hWf5 hExt05
          (fperm% hm5Hide.val)
      · have hP0 : pCntN = 0 := by
          have := vkAlg_bv64_ofNat_toNat hPCntLt
          have : (0#64 : BitVec 64).toNat = 0 := rfl; omega
        have hLcNoRoot : VkAlgHide (∀ u : CReal, vkAlgRatToReal (u0.toRat st.limbs) ≤ u →
            u ≤ vkAlgRatToReal (u1.toRat st.limbs) →
            vkAlgEvalPoly1Real (lcCs.map (vkAlgNumVal stL.limbs)) u ≠ 0) := ⟨by
          have ⟨hANe, hBNe⟩ := hPtrs.elim
            (fun ⟨hA, hB⟩ => absurd (hA.trans hB.symm) (vk_cw_seg_ptrs_ne segPtr)) id
          have hR := (hBnd hANe hBNe).2.2.2
          rw [hP0, vkReal_rat_extends hWf hWf4 hExt04 hU0In,
            vkReal_rat_extends hWf hWf4 hExt04 hU1In,
            show (⟨lcCs, 33, lcPad.toNat⟩ : VkAlgPoly1Model).toIntList st4.limbs =
              lcCs.map (vkAlgNumVal stL.limbs) from vkAlgNumVal_map_extends hWfL hWf4 hExt4 hLcIn]
            at hR
          obtain ⟨rs, _, hlen, hiff⟩ := hR.2 hLcNormNe.val
          have hnil : rs = [] := List.eq_nil_of_length_eq_zero hlen
          intro u hu0 hu1 h0
          by_cases heq : u = vkAlgRatToReal (u0.toRat st.limbs)
          · exact hEvalU0Ne.val (heq ▸ h0)
          · have hmem : u ∈ rs := (hiff u).mpr ⟨⟨hu0, Ne.symm heq⟩, hu1, h0⟩
            rw [hnil] at hmem; simp at hmem⟩
        fsteps_straight; apply ihL
        · dsimp only; rw [hLci1]; omega
        · refine ⟨by dsimp only; rw [hLci1]; omega, st5, _, BitVec.ofNat 64 pCntN, hWf5, hExt25,
            ⟨fun h1 => ?_, fun h2 => ?_⟩, fperm% hm5Hide.val⟩
          · by_cases hi0 : lci.toNat = 0
            · have ⟨_, _, hgEq⟩ := hCurEq.val.1 hi0
              rw [hgEq] at hLcMapEq
              exact vk_cw_grid_pos_of_lcV_ne (by
                rw [← hLcMapEq]; intro h0; exact hLcNeNil (List.map_eq_nil_iff.mp h0))
            · exact hLcInv.val.1 (by omega)
          · have hi1 : lci.toNat = 1 := by dsimp only at h2; rw [hLci1] at h2; omega
            have ⟨_, _, hgEq⟩ := hCurEq.val.2 hi1
            rw [hgEq] at hLcMapEq
            exact ⟨(vk_cw_grid_pos_of_lcV_ne (by
              rw [← hLcMapEq]; intro h0; exact hLcNeNil (List.map_eq_nil_iff.mp h0))).1,
              by rw [← hLcMapEq]; exact hLcNoRoot.val⟩
    intro Jlcp hJlcp
    fsteps_straight; fguard => hLci0 hLciNe0
    · fsteps_straight; apply hJlcp
      refine ⟨rfl, lu, lv, su, grid, vkAlgPoly2GridInArena_extends hWf hWfL hExt0L hGridIn,
        ⟨fun _ => ⟨rfl, rfl, by
          rcases hSegRoR.1 with ⟨_, h1, _, _, hgl, _⟩
          exact vkAlgGridToPoly2_extends hWf hWfL hExt0L h1 hgl hGridIn⟩,
         fun h1 => by rw [hLci0] at h1; simp at h1⟩,
        fun mF hmF => (vkAlgCurveSegRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR).1⟩
    · fsteps_straight; apply hJlcp
      refine ⟨rfl, luF, lvF, 13, gridF, vkAlgPoly2GridInArena_extends hWf2 hWfL hExt2L hGFIn,
        ⟨fun h0 => absurd (BitVec.eq_of_toNat_eq (by exact h0)) hLciNe0,
         fun _ => ⟨rfl, rfl, vkAlgGridToPoly2_extends hWf2 hWfL hExt2L hLuF hGFLen hGFIn⟩⟩,
        fun mF hmF => vk_poly2Buf_parts_to_ro hLuF hSuF hLvF hGFLen (fperm% hmF)⟩
  · have hLci2 : lci.toNat = 2 := by have : (2#64 : BitVec 64).toNat = 2 := rfl; omega
    have ⟨hLuP, hLvP⟩ := hLcInv.val.1 (by omega)
    have ⟨hLuFP, hLcNe⟩ := hLcInv.val.2 (by omega)
    exact hCont stL sLcV pCntV ml hWfL hExt2L hLuP hLvP hLuFP hLcNe hmLHide.val

public theorem brep_vkalg_cert_curve_in_halfspace_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    (hRatCmp : Γ.Has "brep_vkalg_rat_cmp" brepVkAlgRatCmpSpec)
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    (hSturm : Γ.Has "brep_vkalg_poly1_sturm_count" brepVkAlgPoly1SturmCountSpec)
    (hLcV : Γ.Has "brep_vkalg_poly2_lc_v" brepVkAlgPoly2LcVSpec)
    (hDerivUv : Γ.Has "brep_vkalg_poly2_deriv_uv" brepVkAlgPoly2DerivUvSpec)
    (hResV : Γ.Has "brep_vkalg_poly2_resultant_v" brepVkAlgPoly2ResultantVSpec)
    (hVsf : Γ.Has "brep_vkalg_poly2_v_squarefree" brepVkAlgPoly2VSquarefreeSpec)
    (hFib : Γ.Has "brep_vkalg_cert_curve_fibers" brepVkAlgCertCurveFibersSpec) :
    ∀ xs m Q X, brepVkAlgCertCurveInHalfspaceSpec xs m Q X →
      Func.wp Γ brep_vkalg_cert_curve_in_halfspace.body xs m Q X := by
  dsimp [brep_vkalg_cert_curve_in_halfspace]
  rintro ⟨arenaPtr, segPtr, linPtr, certOutPtr, scrPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp brep_vkalg_cert_curve_in_halfspace_body
  rcases hSpec with ⟨hNull, hQ3⟩ | ⟨hAP, hSP, hLP, hCP, hScP,
      lu, lv, su, st, grid, u0, u1, lin, oldCert, R,
      hGridIn, hU0N, hU0D, hU1N, hU1D, hLinA, hLinB, hLinC, hm0, hRoR, hQ⟩
  · sym => fsteps_nogrp <;> (ftactic => exact hQ3)
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((VkAlgArenaAt arenaPtr st ⋆ cell64 certOutPtr oldCert ⋆
      VkAlgScratchAt scrPtr) ⋆ R) m)
  have hmEq0 : (VkAlgArenaAt arenaPtr st ⋆ cell64 certOutPtr oldCert ⋆
      VkAlgScratchAt scrPtr ⋆ Eq mR) m := fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨hSegRoR, hLinRoR⟩ := hRoR mR hRm
  obtain ⟨limbsPtr, tmpPtr, hmAr⟩ :=
    vkAlgArenaAt_open (fperm% hmEq0 : (VkAlgArenaAt arenaPtr st ⋆ _) m)
  obtain ⟨numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap,
    hN1, hN2, hP1, hP2, hB1, hB2, hR1, hR2, hmScr⟩ :=
    vk_cert_scr_open (fperm% hmAr : (VkAlgScratchAt scrPtr ⋆ _) m)
  have hScrRo0 := vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hmScr)
  have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hNCap64 := vkAlg_bv64_ofNat_toNat (n := nCap) (by omega)
  have hPCap64 := vkAlg_bv64_ofNat_toNat (n := pCap) (by omega)
  have hBCap64 := vkAlg_bv64_ofNat_toNat (n := bCap) (by omega)
  have hRCap64 := vkAlg_bv64_ofNat_toNat (n := rCap) (by omega)
  have hClose : ∀ {st' : VkAlgArenaState} {cv : Nat} {m' : Mem 64},
      VkHsBaseHeap arenaPtr limbsPtr tmpPtr certOutPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
        nCap pCap bCap rCap cv st' mR m' →
      (VkAlgArenaAt arenaPtr st' ⋆ cell64 certOutPtr (BitVec.ofNat 64 cv) ⋆
       VkAlgScratchAt scrPtr ⋆ R) m' := fun hm' => by
    unfold VkHsBaseHeap at hm'
    have hS := vk_cert_scr_close hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hm')
    have hA := vkAlgArenaAt_close
      (fperm% hS : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr _ 16 ⋆ _) _)
    exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hA : (_ ⋆ Eq mR) _))
  obtain ⟨okC0, hmC0⟩ := store_cell64 0#64 (fperm% hmScr : (cell64 certOutPtr oldCert ⋆ _) m)
  have hP12_0 := vkAlg_prefix16_open12 (fperm% hmC0 : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) _)
  have hWf : st.Wf := by
    have hL := vk_prefix12_to_limbs (fperm% hP12_0 : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) _)
    exact (vkAlgArenaLimbsAt_open
      (fperm% hL : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) _)).1
  have hB5 := vkAlg_bv64_idx32_k (k := 5#64) (c := 160#64)
  have hB6 := vkAlg_bv64_idx32_k (k := 6#64) (c := 192#64)
  have hN2048 := vkAlg_bv64_idx32_k (k := 2048#64) (c := 65536#64)
  have hP22 := vkAlg_bv64_idx32_k (k := 22#64) (c := 704#64)
  have hN2687 := vkAlg_bv64_idx32_k (k := 2687#64) (c := 85984#64)
  have hI14 := vkAlg_bv64_idx32_k (k := 14#64) (c := 448#64)
  have hmP12Hide : VkAlgHide _ := ⟨hP12_0⟩
  clear hm0 hmEq0 hmAr hmScr hmC0 hP12_0
  fguard; fguard; fguard; fguard; fguard
  fsteps_straight; apply vkAlg_wp_load64 hScrRo0.2.2.2.2.2.2.2.2.2.1; fguard
  fsteps_straight; apply vkAlg_wp_load64 hScrRo0.2.2.2.2.2.2.2.2.2.2.2.1; fguard
  fsteps_straight; apply vkAlg_wp_load64 hScrRo0.2.2.2.2.2.2.2.2.2.2.2.2.2.1; fguard
  fsteps_straight; apply vkAlg_wp_load64 hScrRo0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; fguard
  fsteps_straight; apply vkAlg_wp_store64_imm okC0; fsteps_straight
  rename_i uCmpPtr bsU _ hLenU mU0 hmU0 doneU hdoneU
  obtain ⟨okU0, hmU⟩ := vk_stack8_enter0 hLenU hmP12Hide.val hmU0
  have hmUHide : VkAlgHide _ := ⟨hmU⟩; clear hmU hmU0 hmP12Hide
  apply vkAlg_wp_store64_imm okU0; fsteps_straight
  apply wp_call_of_spec; apply hRatCmp; dsimp only [vals, Arg.val, brepVkAlgRatCmpSpec]
  refine ⟨limbsPtr, tmpPtr, st, u0, u1, 0#64, _, hU0N, hU0D, hU1N, hU1D, fperm% hmUHide.val,
    fun mF hmF => ⟨vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR.2.1,
      vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR.2.2⟩, ?_⟩
  intro rc1 st1 m1 hRc1 hWf1 hExt1 h1Ok h1Err
  fguard => hNe1 hEq1
  · fsteps_straight
    exact vk_stack8_exit (fperm% (h1Err hNe1) : (cell64 uCmpPtr 0#64 ⋆ _) m1) fun m' hm' =>
      hQ rc1 0 st1 m' (vkAlg_statusOk_of_135 hRc1) hWf1 hExt1
        ⟨Nat.zero_le 1, fun _ h => absurd h (by decide),
         hClose (fperm% (vkAlg_prefix16_close12 (fperm% hm')))⟩
  obtain ⟨hU0DPos, hU0DNeg, hU1DPos, hU1DNeg, hm1⟩ := h1Ok hEq1
  have hU0In : VkAlgRatInArena st u0 := ⟨hU0N, hU0D, hU0DPos, hU0DNeg⟩
  have hU1In : VkAlgRatInArena st u1 := ⟨hU1N, hU1D, hU1DPos, hU1DNeg⟩
  have hm1_16 := vkAlg_prefix16_close12 (fperm% hm1)
  have hLdUcmp := loadVal_cell64 (fperm% hm1_16 : (cell64 uCmpPtr _ ⋆ _) m1)
  have hLinRo1 := vkAlgLinHalfRoAt_lift (fperm% hm1_16 : (_ ⋆ Eq mR) m1) hLinRoR
  have hm1Hide : VkAlgHide _ := ⟨hm1_16⟩; clear hm1 hm1_16
  fsteps_straight; apply vkAlg_wp_load64 hLdUcmp; fguard => _ hUCmpLt
  · fsteps_straight
    exact vk_stack8_exit (fperm% hm1Hide.val : (cell64 uCmpPtr _ ⋆ _) m1) fun m' hm' =>
      hQ 3#64 0 st1 m' vkAlg_statusOk_3 hWf1 hExt1
        ⟨Nat.zero_le 1, fun _ h => absurd h (by decide), hClose (fperm% hm')⟩
  have hULtR : VkAlgHide (vkAlgRatToReal (u0.toRat st.limbs) <
      vkAlgRatToReal (u1.toRat st.limbs)) := ⟨by
    have h3 := vk_intSign_cases ((u0.toRat st.limbs).num * (u1.toRat st.limbs).den -
      (u1.toRat st.limbs).num * (u0.toRat st.limbs).den)
    have hm1 : vkAlgRatCmp (u0.toRat st.limbs) (u1.toRat st.limbs) = -1 := by
      unfold vkAlgRatCmp at hUCmpLt ⊢
      rcases h3 with h | h | h <;> rw [h] at hUCmpLt ⊢ <;>
        first | rfl | exact absurd hUCmpLt (by decide)
    exact vkReal_ratCmp_lt_real (vkReal_rat_valid hU0In) (vkReal_rat_valid hU1In) hm1⟩
  fsteps_straight
  apply wp_join_group (ts := []) (P := fun () mJ => mJ = m1 ∧
    VkAlgHide (vkAlgNumVal st.limbs lin.a ≠ 0 ∨ vkAlgNumVal st.limbs lin.b ≠ 0))
  · rintro _Ja ⟨⟩ mJa ⟨rfl, hABNe⟩
    have hScrRo1 := vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hm1Hide.val)
    obtain ⟨of0, of1, of2, of3, hmF0⟩ := vkAlgPoly2BufSlot_init4_steps (hdrPtr := bivsPtr + 160#64)
      (bufPtr := numsPtr + 65536#64) (su := 13) (by decide)
      (fperm% hm1Hide.val : (VkAlgWordSlots (bivsPtr + 160#64) 4 ⋆
        VkAlgWordSlots (numsPtr + 65536#64) (4 * (vkAlgMaxBivLen * 13)) ⋆ _) mJa)
    have hmF0Hide : VkAlgHide _ := ⟨hmF0⟩; clear hmF0
    fsteps_straight; apply vkAlg_wp_load64 hScrRo1.2.2.2.2.2.2.2.2.2.2.2.2.1; fsteps_straight
    apply vkAlg_wp_load64 hScrRo1.2.2.2.2.2.2.2.2.1; fsteps_straight; rw [hB5, hN2048]
    apply vkAlg_wp_store64 of0; fsteps_straight; apply vkAlg_wp_store64_imm of1; fsteps_straight
    apply vkAlg_wp_store64_imm of2; fsteps_straight; apply vkAlg_wp_store64_imm of3; fsteps_straight
    have hGridIn1 := vkAlgPoly2GridInArena_extends hWf hWf1 hExt1 hGridIn
    apply wp_call_of_spec; apply hVsf; dsimp only [vals, Arg.val, brepVkAlgPoly2VSquarefreeSpec]
    by_cases hNullF : arenaPtr = 0#64 ∨ segPtr = 0#64 ∨ bivsPtr + 160#64 = 0#64 ∨ scrPtr = 0#64
    · refine Or.inl ⟨hNullF, ?_⟩
      fguard; fsteps_straight
      exact vk_stack8_exit (fperm% hmF0Hide.val : (cell64 uCmpPtr _ ⋆ _) _) fun m' hm' =>
        hQ 3#64 0 st1 m' vkAlg_statusOk_3 hWf1 hExt1 ⟨Nat.zero_le 1,
          fun _ h => absurd h (by decide), hClose (fperm% (vkAlgPoly2BufSlot_to_words (fperm% hm' :
            (VkAlgPoly2BufSlot (bivsPtr + 160#64) _ _ ⋆ _) m')))⟩
    refine Or.inr ⟨fun h => hNullF (Or.inl h), fun h => hNullF (Or.inr (Or.inl h)),
      fun h => hNullF (Or.inr (Or.inr (Or.inl h))), fun h => hNullF (Or.inr (Or.inr (Or.inr h))),
      limbsPtr, tmpPtr, numsPtr + 65536#64, numsPtr, polysPtr, bivsPtr, ratsPtr,
      nCap, pCap, bCap, rCap, lu, lv, su, 13, st1, grid, _, hGridIn1, fperm% hmF0Hide.val,
      fun mF hmF => ⟨(vkAlgCurveSegRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR).1,
        vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hmF)⟩, ?_⟩
    intro rc2 st2 m2 hRc2 hWf2 hExt2 h2Ok h2Err
    have hExt02 := vkAlgArenaExtends_trans hExt1 hExt2
    fguard => hNe2 hEq2
    · fsteps_straight
      exact vk_stack8_exit (fperm% (h2Err hNe2) : (cell64 uCmpPtr _ ⋆ _) m2) fun m' hm' =>
        hQ rc2 0 st2 m' hRc2 hWf2 hExt02 ⟨Nat.zero_le 1, fun _ h => absurd h (by decide),
          hClose (fperm% (vkAlgPoly2BufSlot_to_words (fperm% hm' :
            (VkAlgPoly2BufSlot (bivsPtr + 160#64) _ _ ⋆ _) m')))⟩
    obtain ⟨luF, lvF, gridF, hVsfRel2, hm2⟩ := h2Ok hEq2
    obtain ⟨hLuF, hSuF, hLvF, hGFLen, hGFIn, hm2Fo⟩ := vk_cw_poly2BufGridAt_open
      (fperm% hm2 : (VkAlgPoly2BufGridAt (bivsPtr + 160#64) (numsPtr + 65536#64) 13 st2
        luF lvF gridF ⋆ _) m2)
    have hVsfRel : VkAlgHide (vkAlgPoly2VSqfreeRel (vkAlgGridToPoly2 st.limbs lu lv su grid)
        (vkAlgGridToPoly2 st2.limbs luF lvF 13 gridF) lu lv luF lvF) := ⟨by
      rcases hSegRoR.1 with ⟨_, h1, _, _, hgl, _⟩
      rwa [vkAlgGridToPoly2_extends hWf hWf1 hExt1 h1 hgl hGridIn] at hVsfRel2⟩
    rcases vk_poly2Buf_parts_to_ro hLuF hSuF hLvF hGFLen (fperm% hm2Fo) with
      ⟨_, _, _, _, _, _, _, hLdFsfLv, _, _⟩
    have hScrRo2 := vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hm2Fo)
    have hCloseF : ∀ {stE : VkAlgArenaState} {cv : Nat} {mE : Mem 64},
        VkHsFsfHeap arenaPtr limbsPtr tmpPtr certOutPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
          nCap pCap bCap rCap luF lvF cv stE gridF mR mE →
        (VkAlgArenaAt arenaPtr stE ⋆ cell64 certOutPtr (BitVec.ofNat 64 cv) ⋆
         VkAlgScratchAt scrPtr ⋆ R) mE := fun hmE => by
      unfold VkHsFsfHeap at hmE
      exact hClose (by
        unfold VkHsBaseHeap; exact fperm% (vk_poly2Buf_parts_to_words hLvF hGFLen (fperm% hmE)))
    have hm2Hide : VkAlgHide _ := ⟨hm2Fo⟩; clear hm2 hm2Fo
    fsteps_straight; apply vkAlg_wp_load64 hLdFsfLv; fguard => _ hLvFGe2
    · fsteps_straight
      exact vk_stack8_exit (fperm% hm2Hide.val : (cell64 uCmpPtr _ ⋆ _) m2) fun m' hm' =>
        hQ 1#64 0 st2 m' vkAlg_statusOk_1 hWf2 hExt02
          ⟨Nat.zero_le 1, fun _ h => absurd h (by decide), hCloseF (fperm% hm')⟩
    have hLvF2 : 2 ≤ lvF := by
      have hMaxB : vkAlgMaxBivLen = 13 := rfl
      have := vkAlg_bv64_ofNat_toNat (n := lvF) (by omega)
      have : (2#64 : BitVec 64).toNat = 2 := rfl; omega
    obtain ⟨ol0, ol2, ol1, hmL0⟩ := vkAlgPoly1BufSlot_init3_steps (hdrPtr := polysPtr + 704#64)
      (bufPtr := numsPtr + 85984#64) (cap := 33) (by decide)
      (fperm% hm2Hide.val : (VkAlgWordSlots (polysPtr + 704#64) 4 ⋆
        VkAlgWordSlots (numsPtr + 85984#64) (4 * 33) ⋆ _) m2)
    have hmL0Hide : VkAlgHide _ := ⟨hmL0⟩; clear hmL0 hm2Hide
    fsteps_straight; apply vkAlg_wp_load64 hScrRo2.2.2.2.2.2.2.2.2.2.2.1; fsteps_straight
    apply vkAlg_wp_load64 hScrRo2.2.2.2.2.2.2.2.2.1; fsteps_straight; rw [hP22, hN2687]
    apply vkAlg_wp_store64 ol0; fsteps_straight; apply vkAlg_wp_store64_imm ol2; fsteps_straight
    apply vkAlg_wp_store64_imm ol1; fsteps_straight
    rename_i sLcPtr bsS _ hLenS mS0 hmS0 doneS hdoneS
    obtain ⟨okS0, hmS⟩ := vk_stack8_enter0 hLenS hmL0Hide.val hmS0
    apply vkAlg_wp_store64_imm okS0; fsteps_straight
    rename_i pCntPtr bsP _ hLenP mP0 hmP0 doneP hdoneP
    obtain ⟨okP0, hmP⟩ := vk_stack8_enter0 hLenP hmS hmP0
    have hmP12 := vkAlg_prefix16_open12 (fperm% hmP : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) _)
    have hmPHide : VkAlgHide _ := ⟨hmP12⟩; clear hmS hmS0 hmP hmP12 hmP0 hmL0Hide
    apply vkAlg_wp_store64_imm okP0; fsteps_straight
    apply vk_hs_lcv_loop_wp hEval hSturm hLcV
      (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
      (numsPtr := numsPtr) (ratsPtr := ratsPtr)
      (sLcPtr := sLcPtr) (pCntPtr := pCntPtr)
      (F := VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
        VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
        cell64 certOutPtr 0#64 ⋆
        VkAlgWordSlots (numsPtr + 65536#64 + BitVec.ofNat 64 (32 * (lvF * 13)))
          (4 * ((vkAlgMaxBivLen - lvF) * 13)) ⋆
        VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2217)) (4 * 169) ⋆
        VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
        VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
        VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
        VkAlgWordSlots bivsPtr (4 * 2) ⋆
        VkAlgWordSlots (bivsPtr + BitVec.ofNat 64 (32 * 6)) 4 ⋆
        VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆
        VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 16 ⋆
        VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆
        cell64 uCmpPtr (BitVec.ofInt 64 (vkAlgRatCmp (u0.toRat st.limbs) (u1.toRat st.limbs))))
      hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2
      hWf hWf2 hExt02 hGridIn hLuF hSuF hLvF hGFLen hGFIn hU0In hU1In hSegRoR
      (fperm% hmPHide.val)
      (fun rcE stE mE sLcE pCntE hRcE hWfE hExtE hmE => by
        fsteps_straight
        exact vk_stack8_exit3 hdoneU hdoneS (fperm% hmE) fun m''' hm''' =>
          hQ rcE 0 stE m''' hRcE hWfE hExtE ⟨Nat.zero_le 1, fun _ h => absurd h (by decide),
            hCloseF (by unfold VkHsFsfHeap
                        exact fperm% (vkAlgPoly1BufSlot_to_words (fperm%
                          (vkAlg_prefix16_close12 (fperm% hm''')))))⟩)
    intro st5 sLcV pCntV m5 hWf5 hExt25 hLuPos hLvPos hLuFPos hLcNe2 hm5
    have hExt05 := vkAlgArenaExtends_trans hExt02 hExt25
    have hm5Limbs := vk_prefix12_to_limbs (fperm% hm5 : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m5)
    obtain ⟨_, hmAr5⟩ := vkAlgArenaLimbsAt_open
      (fperm% hm5Limbs : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st5 ⋆ _) m5)
    obtain ⟨_, hLdALen5, _, hLdTmp5⟩ :=
      vkAlg_arena_hdr_loads (fperm% hmAr5 : (array64 arenaPtr _ ⋆ _) m5)
    have hLinRo5 := vkAlgLinHalfRoAt_lift (fperm% hm5Limbs : (_ ⋆ Eq mR) m5) hLinRoR
    have hClose5 : ∀ {stE : VkAlgArenaState} {cv : Nat} {mE : Mem 64},
        (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stE ⋆ VkAlgWordSlots tmpPtr 48 ⋆
         VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
         VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
         cell64 certOutPtr (BitVec.ofNat 64 cv) ⋆
         VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆
         VkAlgWordSlots numsPtr (4 * 1710) ⋆
         array64 (bivsPtr + 160#64)
         [numsPtr + 65536#64, BitVec.ofNat 64 luF, BitVec.ofNat 64 lvF, 13#64] ⋆
         VkAlgNumArrayAt (numsPtr + 65536#64) gridF ⋆
         VkAlgWordSlots (numsPtr + 65536#64 + BitVec.ofNat 64 (32 * (lvF * 13)))
           (4 * ((vkAlgMaxBivLen - lvF) * 13)) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2217)) (4 * 169) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
         VkAlgPoly1BufSlot (polysPtr + 704#64) (numsPtr + 85984#64) 33 ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
         VkAlgWordSlots polysPtr (4 * 22) ⋆
         VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
         VkAlgWordSlots bivsPtr (4 * 2) ⋆
         VkAlgWordSlots (bivsPtr + BitVec.ofNat 64 (32 * 6)) 4 ⋆
         VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 16 ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ Eq mR) mE →
        (VkAlgArenaAt arenaPtr stE ⋆ cell64 certOutPtr (BitVec.ofNat 64 cv) ⋆
         VkAlgScratchAt scrPtr ⋆ R) mE := fun hmE =>
      hCloseF (fperm% (vkAlgPoly1BufSlot_to_words (fperm%
        (vkAlg_prefix16_close12 (fperm% (vk_limbs_to_prefix12 (fperm% hmE)))))))
    have hm5Hide : VkAlgHide _ := ⟨hm5Limbs⟩; clear hm5 hm5Limbs hmAr5
    fsteps_straight; apply vkAlg_wp_load64 hLdTmp5
    fsteps_straight; apply vkAlg_wp_load64_add hLinRo5.2.1.2.2.2.2.2.1; fguard => hBLen0 hBLenNe0
    · -- Vertical half-space lin->b.len == 0
      have hB0 : vkAlgNumVal st.limbs lin.b = 0 :=
        vk_cw_numVal_zero_of_len0 hLinB.2 (vkAlg_bv64_eq0_nat hLinRo5.2.1.2.1 hBLen0)
      have hANe : vkAlgNumVal st.limbs lin.a ≠ 0 := hABNe.val.resolve_right (fun h => h hB0)
      obtain ⟨hLinA5, hVLinA5⟩ := vkAlgNumInArena_extends hWf hWf5 hExt05 hLinA
      obtain ⟨hLinC5, hVLinC5⟩ := vkAlgNumInArena_extends hWf hWf5 hExt05 hLinC
      obtain ⟨hU0N5, hVU0N5⟩ := vkAlgNumInArena_extends hWf hWf5 hExt05 hU0N
      obtain ⟨hU0D5, hVU0D5⟩ := vkAlgNumInArena_extends hWf hWf5 hExt05 hU0D
      have hRoU0D : VkAlgNumRoAt (segPtr + 64#64) u0.den mR := by
        rw [show (64#64 : BitVec 64) = 32#64 + 32#64 from rfl, ← BitVec.add_assoc]
        exact hSegRoR.2.1.2
      have hRoU1D : VkAlgNumRoAt (segPtr + 128#64) u1.den mR := by
        rw [show (128#64 : BitVec 64) = 96#64 + 32#64 from rfl, ← BitVec.add_assoc]
        exact hSegRoR.2.2.2
      apply vk_hs_vert_step_wp hAdd hMul (offNum := 32#64) (offDen := 64#64)
        hWf5 hLinA5 hLinC5 hU0N5 hU0D5 hLinRoR.1 hLinRoR.2.2 hSegRoR.2.1.1 hRoU0D
        (fun rcE stE mE hRcE _ hWfE hExtE hmE => by
          fsteps_straight
          exact vk_stack8_exit3 hdoneU hdoneS (fperm% hmE) fun m''' hm''' =>
            hQ rcE 0 stE m''' (vkAlg_statusOk_of_15 hRcE) hWfE
              (vkAlgArenaExtends_trans hExt05 hExtE)
              ⟨Nat.zero_le 1, fun _ h => absurd h (by decide), hClose5 (fperm% hm''')⟩)
        (fperm% hm5Hide.val)
      intro stC tc0 mC hWfC hExt5C hInTc0 hValTc0 hTc0Ro hmC
      have hExt0C := vkAlgArenaExtends_trans hExt05 hExt5C
      have hmCHide : VkAlgHide _ := ⟨hmC⟩; clear hmC
      fsteps_straight
      apply wp_join_group (ts := []) (P := fun () mJ => mJ = mC ∧
        VkAlgHide ((0 : CReal) ≤ CReal.ofRat (vkAlgNumVal st.limbs lin.a : Rat) *
          vkAlgRatToReal (u0.toRat st.limbs) + CReal.ofRat (vkAlgNumVal st.limbs lin.c : Rat)))
      · rintro _Jc ⟨⟩ _ ⟨rfl, hGe0⟩
        obtain ⟨hLinAC, hVLinAC⟩ := vkAlgNumInArena_extends hWf hWfC hExt0C hLinA
        obtain ⟨hLinCC, hVLinCC⟩ := vkAlgNumInArena_extends hWf hWfC hExt0C hLinC
        obtain ⟨hU1NC, hVU1NC⟩ := vkAlgNumInArena_extends hWf hWfC hExt0C hU1N
        obtain ⟨hU1DC, hVU1DC⟩ := vkAlgNumInArena_extends hWf hWfC hExt0C hU1D
        apply vk_hs_vert_step_wp hAdd hMul (offNum := 96#64) (offDen := 128#64)
          hWfC hLinAC hLinCC hU1NC hU1DC hLinRoR.1 hLinRoR.2.2 hSegRoR.2.2.1 hRoU1D
          (fun rcE stE mE hRcE _ hWfE hExtE hmE => by
            fsteps_straight
            exact vk_stack8_exit3 hdoneU hdoneS (fperm% hmE) fun m''' hm''' =>
              hQ rcE 0 stE m''' (vkAlg_statusOk_of_15 hRcE) hWfE
                (vkAlgArenaExtends_trans hExt0C hExtE)
                ⟨Nat.zero_le 1, fun _ h => absurd h (by decide), hClose5 (fperm% hm''')⟩)
          (fperm% hmCHide.val)
        intro stF tc1 mF hWfF hExtCF hInTc1 hValTc1 hTc1Ro hmF
        have hExt0F := vkAlgArenaExtends_trans hExt0C hExtCF
        have hmFHide : VkAlgHide _ := ⟨hmF⟩; clear hmF
        fsteps_straight
        apply wp_join_group (ts := []) (P := fun () mJ => mJ = mF ∧
          VkAlgHide ((0 : CReal) ≤ CReal.ofRat (vkAlgNumVal st.limbs lin.a : Rat) *
            vkAlgRatToReal (u1.toRat st.limbs) + CReal.ofRat (vkAlgNumVal st.limbs lin.c : Rat)))
        · rintro _Jf ⟨⟩ mJf ⟨rfl, hGe1⟩
          obtain ⟨ok1, hm1⟩ := store_cell64 1#64
            (fperm% hmFHide.val : (cell64 certOutPtr 0#64 ⋆ _) mJf)
          fsteps_straight; apply vkAlg_wp_store64_imm ok1; fsteps_straight
          exact vk_stack8_exit3 hdoneU hdoneS (fperm% hm1) fun m''' hm''' =>
            hQ 1#64 1 stF m''' vkAlg_statusOk_1 hWfF hExt0F ⟨Nat.le_refl 1, fun _ _ =>
              ⟨vkReal_rat_valid hU0In, vkReal_rat_valid hU1In, hULtR.val, hABNe.val,
                vk_cw_halfspace_sound hLuPos hLvPos (vkAlgGridToPoly2_length ..) hVsfRel.val (by
                  rw [hB0]
                  exact vkAlg_cert_curve_in_halfspace_b_zero hULtR.val hANe hGe0.val hGe1.val)⟩,
              hClose5 (fperm% hm''')⟩
        intro Jf hJf
        fsteps_straight; rw [hI14]; apply vkAlg_wp_load64 hTc1Ro.2.2.2.2.2.1; fguard => _ hT1L0
        · fsteps_straight; rw [hI14]; apply vkAlg_wp_load64 hTc1Ro.2.2.2.2.2.2.1
          fguard => _ hT1NNe
          · fsteps_straight
            exact vk_stack8_exit3 hdoneU hdoneS (fperm% hmFHide.val) fun m''' hm''' =>
              hQ 1#64 0 stF m''' vkAlg_statusOk_1 hWfF hExt0F
                ⟨Nat.zero_le 1, fun _ h => absurd h (by decide), hClose5 (fperm% hm''')⟩
          · fsteps_straight; exact hJf () mF ⟨rfl, ⟨by
              have hnn := vk_cw_numVal_nonneg_of_not_neg hInTc1.2
                (Or.inr fun h1 => hT1NNe (by rw [h1]))
              rw [hValTc1, hVLinAC, hVLinCC, hVU1NC, hVU1DC] at hnn
              exact vk_cw_vert_nonneg (vkReal_rat_valid hU1In) hnn⟩⟩
        · fsteps_straight; exact hJf () mF ⟨rfl, ⟨by
            have hl0 : tc1.len = 0 := by
              have := vkAlg_bv64_ofNat_toNat hTc1Ro.2.1
              have : (0#64 : BitVec 64).toNat = 0 := rfl; omega
            have hnn := vk_cw_numVal_nonneg_of_not_neg hInTc1.2 (Or.inl hl0)
            rw [hValTc1, hVLinAC, hVLinCC, hVU1NC, hVU1DC] at hnn
            exact vk_cw_vert_nonneg (vkReal_rat_valid hU1In) hnn⟩⟩
      intro Jc hJc
      fsteps_straight; rw [hI14]; apply vkAlg_wp_load64 hTc0Ro.2.2.2.2.2.1; fguard => _ hT0L0
      · fsteps_straight; rw [hI14]; apply vkAlg_wp_load64 hTc0Ro.2.2.2.2.2.2.1
        fguard => _ hT0NNe
        · fsteps_straight
          exact vk_stack8_exit3 hdoneU hdoneS (fperm% hmCHide.val) fun m''' hm''' =>
            hQ 1#64 0 stC m''' vkAlg_statusOk_1 hWfC hExt0C
              ⟨Nat.zero_le 1, fun _ h => absurd h (by decide), hClose5 (fperm% hm''')⟩
        · fsteps_straight; exact hJc () mC ⟨rfl, ⟨by
            have hnn := vk_cw_numVal_nonneg_of_not_neg hInTc0.2
              (Or.inr fun h1 => hT0NNe (by rw [h1]))
            rw [hValTc0, hVLinA5, hVLinC5, hVU0N5, hVU0D5] at hnn
            exact vk_cw_vert_nonneg (vkReal_rat_valid hU0In) hnn⟩⟩
      · fsteps_straight; exact hJc () mC ⟨rfl, ⟨by
          have hl0 : tc0.len = 0 := by
            have := vkAlg_bv64_ofNat_toNat hTc0Ro.2.1
            have : (0#64 : BitVec 64).toNat = 0 := rfl; omega
          have hnn := vk_cw_numVal_nonneg_of_not_neg hInTc0.2 (Or.inl hl0)
          rw [hValTc0, hVLinA5, hVLinC5, hVU0N5, hVU0D5] at hnn
          exact vk_cw_vert_nonneg (vkReal_rat_valid hU0In) hnn⟩⟩
    · -- Non-vertical half-space lin->b.len != 0
      have hLinBPos : 0 < lin.b.len := vkAlg_bv64_ne0_pos hBLenNe0
      have hScrRo5 := vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hm5Hide.val)
      fsteps_straight; apply vkAlg_wp_load64 hScrRo5.2.2.2.2.2.2.2.2.2.2.2.2.1
      fsteps_straight; rw [hB6]
      apply vk_hs_linp_init_wp hCopy hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 hWf5 hLinRoR
      · exact fperm% hm5Hide.val
      intro mC4 hmC4
      have hLinRoC4 := vkAlgLinHalfRoAt_lift (fperm% hmC4 : (_ ⋆ Eq mR) mC4) hLinRoR
      have hmC4Hide : VkAlgHide _ := ⟨hmC4⟩; clear hmC4
      let z0N : VkAlgNumModel := ⟨st5.len, 0, 0, 0⟩
      obtain ⟨hLinA5, hVLinA5⟩ := vkAlgNumInArena_extends hWf hWf5 hExt05 hLinA
      obtain ⟨hLinB5, hVLinB5⟩ := vkAlgNumInArena_extends hWf hWf5 hExt05 hLinB
      obtain ⟨hLinC5, hVLinC5⟩ := vkAlgNumInArena_extends hWf hWf5 hExt05 hLinC
      have hZ0In5 : VkAlgNumInArena st5 z0N := vk_numInArena_zero hWf5 (Nat.le_refl _)
      apply wp_join_group (ts := []) (P := fun () mLp =>
        ∃ (lu2 su2 : Nat) (g2 : List VkAlgNumModel) (uCmpV sLcV : BitVec 64),
          lu2 ≤ su2 ∧ su2 ≤ 2 ∧ 0 < lu2 ∧ g2.length = 2 * su2 ∧
          VkAlgPoly2GridInArena st5 lu2 2 su2 g2 ∧
          VkAlgHide (vkAlgPoly2Eq (vkAlgGridToPoly2 st5.limbs lu2 2 su2 g2)
            (vkAlgLinPoly2 (vkAlgNumVal st.limbs lin.a) (vkAlgNumVal st.limbs lin.b)
              (vkAlgNumVal st.limbs lin.c))) ∧
          VkHsLpHeap arenaPtr limbsPtr tmpPtr certOutPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
            uCmpPtr sLcPtr pCntPtr nCap pCap bCap rCap luF lvF lu2 su2 st5 gridF g2
            uCmpV sLcV pCntV mR mLp)
      · rintro _Jlp ⟨⟩ mLp ⟨lu2, su2, g2, uCmpV, sLcV, hLu2, hSu2, hLu2Pos, hG2Len, hG2In,
          hLinPEq, hmLp⟩
        have hGFIn5 := vkAlgPoly2GridInArena_extends hWf2 hWf5 hExt25 hGFIn
        have hGEq5 := vkAlgGridToPoly2_extends hWf2 hWf5 hExt25 hLuF hGFLen hGFIn
        exact vk_hs_res_tail_wp hEval hSturm hDerivUv hResV hFib hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2
          hWf hWf5 hExt05 hLuF hSuF hLvF hLuFPos hLvF2 hGFLen hGFIn5 hLu2 hSu2 hLu2Pos hG2Len hG2In
          hU0In hU1In hULtR.val hLinA hLinB hLinC hLinBPos hLinPEq.val
          (by rw [hGEq5]; exact hLcNe2) hSegRoR hLinRoR
          (fun rcE cvE stE mE _ _ _ hRcE hCvE hWfE hExtE hSoundSf hmE => by
            fsteps_straight
            exact vk_stack8_exit3 hdoneU hdoneS (fperm% hmE) fun m''' hm''' =>
              hQ rcE cvE stE m''' hRcE hWfE hExtE ⟨hCvE, fun h1 hcv1 =>
                ⟨vkReal_rat_valid hU0In, vkReal_rat_valid hU1In, hULtR.val, hABNe.val,
                  vk_cw_halfspace_sound hLuPos hLvPos (vkAlgGridToPoly2_length ..) hVsfRel.val
                    (by have hS := hSoundSf h1 hcv1; rwa [hGEq5] at hS)⟩,
                hCloseF (fperm% hm''')⟩)
          hmLp
      intro Jlp hJlp
      fsteps_straight; apply vkAlg_wp_load64 hLinRoC4.1.2.2.2.2.2.1; fguard => hAL0 _
      · exact vk_hs_linp_a0_wp hCopy (z0N := z0N) hLinRoR (fperm% hmC4Hide.val) fun mB2 hmB2 => by
          fsteps_straight; apply hJlp
          refine ⟨1, 1, [{ lin.c with pad := 0 }, { lin.b with pad := 0 }], _, _,
            by decide, by decide, by decide, rfl,
            vkAlgPoly2GridInArena_of_forall fun x hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · exact vkAlgNumInArena_zeroPad hLinC5
              · exact vkAlgNumInArena_zeroPad hLinB5,
            ⟨by have hA0 := vk_cw_numVal_zero_of_len0 hLinA.2
                  (vkAlg_bv64_eq0_nat hLinRoC4.1.2.1 hAL0)
                rw [hA0, ← hVLinB5, ← hVLinC5]; exact vk_cw_linP_eq_a0 rfl⟩,
            fperm% hmB2⟩
      · have hmPk4 := vk_cert_linp_pack4 (fperm% hmC4Hide.val :
          (VkAlgNumAt (numsPtr + 70944#64) _ ⋆ VkAlgNumAt (numsPtr + 70944#64 + 32#64) _ ⋆
           VkAlgNumAt (numsPtr + 70944#64 + 64#64) _ ⋆ VkAlgNumAt (numsPtr + 70944#64 + 96#64) _ ⋆
           VkAlgWordSlots (numsPtr + 70944#64 + 128#64) (4 * 165) ⋆ _) _)
        fsteps_straight; apply hJlp
        refine ⟨2, 2,
          [{ lin.c with pad := 0 }, { lin.a with pad := 0 }, { lin.b with pad := 0 }, z0N],
          _, _, by decide, by decide, by decide, rfl,
          vkAlgPoly2GridInArena_of_forall fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact vkAlgNumInArena_zeroPad hLinC5
            · exact vkAlgNumInArena_zeroPad hLinA5
            · exact vkAlgNumInArena_zeroPad hLinB5
            · exact hZ0In5,
          ⟨by rw [← hVLinA5, ← hVLinB5, ← hVLinC5]
              exact vk_cw_linP_eq_ane (vk_cw_numVal_zero_of_len0 hZ0In5.2 rfl)⟩,
          fperm% hmPk4⟩
  intro Ja hJa
  fsteps_straight; apply vkAlg_wp_load64 hLinRo1.1.2.2.2.2.2.1; fguard => _ hANe0
  · fsteps_straight; apply vkAlg_wp_load64_add hLinRo1.2.1.2.2.2.2.2.1; fguard => _ hBNe0
    · fsteps_straight
      exact vk_stack8_exit (fperm% hm1Hide.val : (cell64 uCmpPtr _ ⋆ _) m1) fun m' hm' =>
        hQ 3#64 0 st1 m' vkAlg_statusOk_3 hWf1 hExt1
          ⟨Nat.zero_le 1, fun _ h => absurd h (by decide), hClose (fperm% hm')⟩
    · fsteps_straight; exact hJa () m1 ⟨rfl, ⟨Or.inr (vk_cw_numVal_ne0_of_len_pos hLinB.2
        (vkAlg_bv64_ne0_pos hBNe0))⟩⟩
  · fsteps_straight; exact hJa () m1 ⟨rfl, ⟨Or.inl (vk_cw_numVal_ne0_of_len_pos hLinA.2
      (vkAlg_bv64_ne0_pos hANe0))⟩⟩

#assert_std3 brep_vkalg_cert_curve_in_halfspace_wp

end LeanQbe.T.Examples.BRep.Proofs
