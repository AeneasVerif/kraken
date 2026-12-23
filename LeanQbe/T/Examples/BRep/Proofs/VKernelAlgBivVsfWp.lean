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
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBivVsfHelpers
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgMathBase
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgPolyMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBivMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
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
# Bivariate `v`-Squarefree Stripping & Exact `v`-Discriminant WPs
  (`BRep/Proofs/VKernelAlgBivVsfWp.lean`)

FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`, `0 sorry`) WP proofs:
1. `brep_vkalg_poly2_v_squarefree_wp` (automatic `v`-squarefree stripping `F -> F_sf`)
2. `brep_vkalg_poly2_disc_v_wp` (exact `v`-discriminant `Disc_v(F) = Res_v(F_sf, dF_sf/dv)`)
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
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelAlg
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

private theorem vk_vsf_ucontent_verify_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hDeriv : Γ.Has "brep_vkalg_poly2_deriv_uv" brepVkAlgPoly2DerivUvSpec)
    (hRes : Γ.Has "brep_vkalg_poly2_resultant_v" brepVkAlgPoly2ResultantVSpec)
    (hUcont : Γ.Has "brep_vkalg_poly2_vsf_ucontent" brepVkAlgPoly2VsfUcontentSpec)
    {arenaPtr outPtr scrPtr limbsPtr tmpPtr outCPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap lu lv su outSu luD1 lvD1 dMax x0 hMaxU : Nat}
    {st st1 st2 st3 st4 : VkAlgArenaState}
    {grid gD1 hGrid : List VkAlgNumModel} {lcCs : List VkAlgNumModel}
    {samp : List VkAlgNumModel} {degHBv : BitVec 64} {R : Mem 64 → Prop} {mR m7 : Mem 64}
    {hc1 hc2 hc3 hc4 : Ty.bool = Ty.bool}
    (hRm : R mR) (hScrR : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr
      nCap pCap bCap rCap mR)
    (hLuPos : 0 < lu) (hLvPos : 0 < lv) (hLuSu : lu ≤ su) (hFGLen : grid.length = lv * su)
    (hGridIn : VkAlgPoly2GridInArena st lu lv su grid)
    (hNotSqfF : ¬ vkAlgPoly2IsVSqfree (vkAlgGridToPoly2 st.limbs lu lv su grid))
    (hWf : st.Wf) (hWf2 : st2.Wf) (_hWf4 : st4.Wf)
    (hExt02 : st.Extends st2) (hExt04 : st.Extends st4)
    (hDLo : 2 ≤ dMax) (hDHi : dMax ≤ vkAlgMaxBivLen) (hX0Lt : x0 < 256)
    (hDegHEq : degHBv.toNat =
      (vkAlgPoly2LcV (vkAlgGridToPoly2 st.limbs lu lv su grid)).length - 1 + (lu - 1))
    (hSampOk : ∀ k, k ≤ degHBv.toNat →
      let uM : CReal := CReal.ofRat (((x0 + k : Nat) : Int) : Rat)
      let fP := vkAlgGridToPoly2 st2.limbs lu lv su grid
      let sPoly : List Int := (List.range dMax).map fun j =>
        vkAlgNumVal st3.limbs (samp.getD (j * 13 + k) default)
      vkAlgEvalPoly1Real (vkAlgPoly2LcV fP) uM ≠ (0 : CReal) ∧
      vkAlgNumVal st3.limbs (samp.getD ((dMax - 1) * 13 + k) default) =
        vkAlgEvalPoly1Int (vkAlgPoly2LcV fP) ((x0 + k : Nat) : Int) ∧
      (∀ v : CReal, vkAlgEvalPoly1Real sPoly v = (0 : CReal) ↔
        vkAlgEvalPoly2Real fP uM v = (0 : CReal)) ∧
      (∀ v : CReal, vkAlgEvalPoly1Real sPoly v = (0 : CReal) →
        vkAlgEvalPoly1Real (vkAlgPoly1Deriv sPoly) v ≠ (0 : CReal)))
    (hInterpOk : ∀ j k, j < dMax → k ≤ degHBv.toNat →
      vkAlgEvalPoly1Int
        ((vkAlgGridToPoly2 st4.limbs hMaxU dMax vkAlgMaxBivLen hGrid).getD j [])
        (((BitVec.ofNat 64 x0).toNat + k : Nat) : Int) =
      vkAlgNumVal st3.limbs (samp.getD (j * 13 + k) default))
    (hQ : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ (lu' lv' : Nat) (outGrid : List VkAlgNumModel),
        vkAlgPoly2VSqfreeRel (vkAlgGridToPoly2 st.limbs lu lv su grid)
          (vkAlgGridToPoly2 st'.limbs lu' lv' outSu outGrid) lu lv lu' lv' ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgPoly2BufGridAt outPtr outCPtr outSu st' lu' lv' outGrid ⋆
         VkAlgWordSlots numsPtr (4 * 1710) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
         VkAlgWordSlots polysPtr (4 * 22) ⋆ VkAlgWordSlots bivsPtr (4 * 2) ⋆
         VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆
         VkAlgWordSlots numsPtr (4 * 1710) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
         VkAlgWordSlots polysPtr (4 * 22) ⋆ VkAlgWordSlots bivsPtr (4 * 2) ⋆
         VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ R) m') → Q (rc, ()) m')
    (hm7 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st4 16 ⋆
      VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆
      VkAlgPoly2BufGridAt (bivsPtr + 32#64) (numsPtr + BitVec.ofNat 64 (32 * 1372))
        vkAlgMaxBivLen st4 hMaxU dMax hGrid ⋆
      VkAlgPoly2BufGridAt bivsPtr (numsPtr + BitVec.ofNat 64 (32 * 1203)) 13 st1 luD1 lvD1 gD1 ⋆
      VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 18))
        (numsPtr + BitVec.ofNat 64 (32 * 2555)) 33 st2 lcCs ⋆
      VkAlgWordSlots numsPtr (4 * 165) ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 165)) (4 * 99) ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 264)) (4 * 198) ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 462)) (4 * 642) ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 99) ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1541)) (4 * 169) ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 99) ⋆
      VkAlgWordSlots polysPtr (4 * 5) ⋆
      VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 5)) (4 * 3) ⋆
      VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 8)) (4 * 6) ⋆
      VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 14)) (4 * 2) ⋆
      VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 16)) (4 * 2) ⋆
      VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) (4 * 3) ⋆
      VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ Eq mR) m7) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly2_vsf_ucontent"
        (Arg.var arenaPtr, Arg.var outPtr, Arg.var scrPtr, ()) fun rc =>
       eVChkRc (hc := hc1) rc.fst
         (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly2_deriv_uv"
           (Arg.var arenaPtr, Arg.var outPtr, Arg.imm 1, Arg.var bivsPtr, ()) fun rc2 =>
          eVChkRc (hc := hc2) rc2.fst
            (eVAdd (Arg.var scrPtr) (Arg.imm 16) fun p16 =>
             Expr.load i64 (Arg.var p16) fun polys =>
             Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 19, ()) }
               fun s19 =>
             eVIdx32 (Arg.var polys) (Arg.var s19.fst) fun pv =>
             Expr.load i64 (Arg.var scrPtr) fun nums =>
             Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 2588, ()) }
               fun s2588 =>
             eVIdx32 (Arg.var nums) (Arg.var s2588.fst) fun buf =>
             Expr.store (t := i64) (Arg.var buf) (Arg.var pv)
               (eVAdd (Arg.var pv) (Arg.imm 16) fun pv16 =>
                Expr.store (t := i64) (Arg.imm 33) (Arg.var pv16)
                  (eVAdd (Arg.var pv) (Arg.imm 8) fun pv8 =>
                   Expr.store (t := i64) (Arg.imm 0) (Arg.var pv8)
                     (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                        "brep_vkalg_poly2_resultant_v"
                        (Arg.var arenaPtr, Arg.var outPtr, Arg.var bivsPtr, Arg.var pv,
                          Arg.var scrPtr, ()) fun rc3 =>
                      eVChkRc (hc := hc3) rc3.fst
                        (eVAdd (Arg.var pv) (Arg.imm 8) fun pv8b =>
                         Expr.load i64 (Arg.var pv8b) fun pvLen =>
                         Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc4)
                           (Arg.var pvLen) (Arg.imm 0)) fun c0 =>
                         Expr.jnz (Arg.var c0.fst) (Expr.ret (Arg.imm 6, ()))
                           (Expr.ret (Arg.imm 1, ()))))))))) m7 := by
  have hI19 := vkAlg_bv64_idx32_k (k := 19#64) (c := BitVec.ofNat 64 (32 * 19))
  have hI2588 := vkAlg_bv64_idx32_k (k := 2588#64) (c := BitVec.ofNat 64 (32 * 2588))
  apply vk_vsf_call_ucont_chk hUcont (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
    (outCPtr := outCPtr) (numsPtr := numsPtr) (polysPtr := polysPtr)
    (bivsPtr := bivsPtr) (ratsPtr := ratsPtr) (hMaxU := hMaxU) (dMax := dMax)
    (outSu := outSu) (hGrid := hGrid) (fperm% hm7)
    (fun mF hmF => vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hScrR)
    (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
      have s4 := vk_vsf_ucont_split (numsPtr := numsPtr) (polysPtr := polysPtr)
        (fperm% hmE)
      have hDfvW := vk_vsf_p2_13_grid_w (fperm% s4 :
        (VkAlgPoly2BufGridAt bivsPtr _ 13 st1 luD1 lvD1 gD1 ⋆ _) mE)
      have hLcW := vkAlgPoly1BufAt_to_words (fperm% hDfvW :
        (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 18)) _ 33 st2 lcCs ⋆ _) mE)
      have hUnc := vk_vsf_sqf_uncarve (fperm% hLcW)
      exact hQ rcE stE mE hRcE hWfE (vkAlgArenaExtends_trans hExt04 hExtE)
        (fun h => absurd h hNeE)
        (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hUnc : (_ ⋆ Eq mR) mE))))
  intro st5 luO lvO gOut ucont m8 hWf5 hExt5 hLvOEq hUcontOk hm8
  have hExt05 := vkAlgArenaExtends_trans hExt04 hExt5
  have s4 := vk_vsf_ucont_split (numsPtr := numsPtr) (polysPtr := polysPtr) (fperm% hm8)
  have hDfvSl := vkAlgPoly2BufGridAt_to_slot_sep (fperm% s4 :
    (VkAlgPoly2BufGridAt bivsPtr _ 13 st1 luD1 lvD1 gD1 ⋆ _) m8)
  have hSp16_8 := vk_vsf_p16_split
    (fperm% hDfvSl : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st5 16 ⋆ _) m8)
  obtain ⟨mOut, hOutM8, hGOutIn, hOutRo, hm8Fr⟩ := vk_vsf_poly2_grid_freeze
    (fperm% hSp16_8 : (VkAlgPoly2BufGridAt outPtr outCPtr outSu st5 luO lvO gOut ⋆ _) m8)
  clear hm8 s4 hDfvSl hSp16_8
  sym => fsteps_nogrp; ftactic =>
  apply vk_vsf_call_deriv_chk hDeriv (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
    (outCPtr := numsPtr + BitVec.ofNat 64 (32 * 1203)) (outSu := 13) hWf5 hGOutIn
    (fperm% hm8Fr) (fun mF hmF =>
      vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mOut) mF) hOutRo)
    (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
      have hUnf := vkAlg_sep_eq_to_pred hOutM8 (fperm% hmE : (_ ⋆ Eq mOut) mE)
      have h16 := vk_vsf_p12_join (fperm% hUnf :
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆
         VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆ _) mE)
      have hOutSl := vkAlgPoly2BufGridAt_to_slot_sep (fperm% h16 :
        (VkAlgPoly2BufGridAt outPtr outCPtr outSu st5 luO lvO gOut ⋆ _) mE)
      have hDfvW := vk_vsf_p2_13_slot_w (fperm% hOutSl :
        (VkAlgPoly2BufSlot bivsPtr _ 13 ⋆ _) mE)
      have hLcW := vkAlgPoly1BufAt_to_words (fperm% hDfvW :
        (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 18)) _ 33 st2 lcCs ⋆ _) mE)
      have hUnc := vk_vsf_sqf_uncarve (fperm% hLcW)
      exact hQ rcE stE mE hRcE hWfE (vkAlgArenaExtends_trans hExt05 hExtE)
        (fun h => absurd h hNeE)
        (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hUnc : (_ ⋆ Eq mR) mE))))
  intro st6 luD6 lvD6 gD6 m9 hWf6 hExt6 _ hAxD6 hm9
  have ⟨hDf6Eq, hLvD6Eq⟩ := hAxD6 rfl
  have hExt06 := vkAlgArenaExtends_trans hExt05 hExt6
  have h16_9 := vk_vsf_p12_join (fperm% hm9 :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st6 12 ⋆
     VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆ _) m9)
  have hScr9 := vkAlgScratchHdrRoAt_lift (fperm% h16_9 : (_ ⋆ Eq mR) m9) hScrR
  have h16_9H : VkAlgHide _ := ⟨h16_9⟩; clear hm9 h16_9 hm8Fr
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 (vk_vsf_scr_polys hScr9); sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 (vk_vsf_scr_nums hScr9); sym => fsteps_nogrp; ftactic =>
  (try dsimp only); rw [hI19, hI2588]
  apply vk_vsf_wp_init3_poly1 (hdrPtr := polysPtr + BitVec.ofNat 64 (32 * 19))
    (bufPtr := numsPtr + BitVec.ofNat 64 (32 * 2588)) (cap := 33) (Nat.le_refl _)
    (fperm% h16_9H.val)
  intro m10 hm10
  have hJ741_10 := vk_vsf_pair_join_off (base := numsPtr) (off := 462) (a := 642)
    (b := 99) (fperm% hm10)
  obtain ⟨mD6, hDfvM6, hGD6In, hDfvRo6, hm10Fr⟩ := vk_vsf_poly2_grid_freeze
    (fperm% hJ741_10 : (VkAlgPoly2BufGridAt bivsPtr _ 13 st6 luD6 lvD6 gD6 ⋆ _) m10)
  have hGOut6 := vkAlgPoly2GridInArena_extends hWf5 hWf6 hExt6 hGOutIn
  clear hm10 hJ741_10 h16_9H hScr9
  apply vk_vsf_call_res_chk hRes (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
    (outCPtr := numsPtr + BitVec.ofNat 64 (32 * 2588)) (outCap := 33) hWf6 hGOut6
    hGD6In (fperm% hm10Fr) (fun mF hmF =>
      ⟨vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mOut) mF) hOutRo,
       vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mD6) mF) hDfvRo6,
       vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hScrR⟩)
    (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
      have hUnf1 := vkAlg_sep_eq_to_pred hOutM8 (fperm% hmE : (_ ⋆ Eq mOut) mE)
      have hUnf2 := vkAlg_sep_eq_to_pred hDfvM6 (fperm% hUnf1 : (_ ⋆ Eq mD6) mE)
      have hS741 := vk_vsf_pair_split_off (base := numsPtr) (off := 462) (a := 642)
        (b := 99) (fperm% hUnf2)
      have hOutSl := vkAlgPoly2BufGridAt_to_slot_sep (fperm% hS741 :
        (VkAlgPoly2BufGridAt outPtr outCPtr outSu st5 luO lvO gOut ⋆ _) mE)
      have hDfvW := vk_vsf_p2_13_grid_w (fperm% hOutSl :
        (VkAlgPoly2BufGridAt bivsPtr _ 13 st6 luD6 lvD6 gD6 ⋆ _) mE)
      have hLcW := vkAlgPoly1BufAt_to_words (fperm% hDfvW :
        (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 18)) _ 33 st2 lcCs ⋆ _) mE)
      have hPvW := vkAlgPoly1BufSlot_to_words (fperm% hLcW :
        (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 ⋆ _) mE)
      have hUnc := vk_vsf_sqf_uncarve (fperm% hPvW)
      exact hQ rcE stE mE hRcE hWfE (vkAlgArenaExtends_trans hExt06 hExtE)
        (fun h => absurd h hNeE)
        (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hUnc : (_ ⋆ Eq mR) mE))))
  intro st7 pvCs m11 hWf7 hExt7 hPvZ7 hPvEq7 hm11
  have hExt07 := vkAlgArenaExtends_trans hExt06 hExt7
  have hExt57 := vkAlgArenaExtends_trans hExt6 hExt7
  have hUnf1 := vkAlg_sep_eq_to_pred hOutM8 (fperm% hm11 : (_ ⋆ Eq mOut) m11)
  have hUnf2 := vkAlg_sep_eq_to_pred hDfvM6 (fperm% hUnf1 : (_ ⋆ Eq mD6) m11)
  have hS741 := vk_vsf_pair_split_off (base := numsPtr) (off := 462) (a := 642)
    (b := 99) (fperm% hUnf2)
  obtain ⟨_, _, hPvM7, hPvIn7, _, _⟩ := vk_vsf_poly1_freeze (fperm% hS741 :
    (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 st7 pvCs ⋆ _) m11)
  have hPvTop7 := hPvM7.2.2.2.1
  obtain ⟨_, hPvRo⟩ := vkAlgPoly1BufAt_to_ro (fperm% hS741 :
    (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 st7 pvCs ⋆ _) m11)
  rcases hPvRo with ⟨_, _, _, _, _, hLdPvLen, _, _, _⟩
  have hOutExt := vkAlgPoly2BufGridAt_extends hWf5 hWf7 hExt57 (fperm% hS741 :
    (VkAlgPoly2BufGridAt outPtr outCPtr outSu st5 luO lvO gOut ⋆ _) m11)
  have hDfvW := vk_vsf_p2_13_grid_w (fperm% hOutExt :
    (VkAlgPoly2BufGridAt bivsPtr _ 13 st6 luD6 lvD6 gD6 ⋆ _) m11)
  have hLcW := vkAlgPoly1BufAt_to_words (fperm% hDfvW :
    (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 18)) _ 33 st2 lcCs ⋆ _) m11)
  have hPvW := vkAlgPoly1BufAt_to_words (fperm% hLcW :
    (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 st7 pvCs ⋆ _) m11)
  have hUnc := vk_vsf_sqf_uncarve (fperm% hPvW)
  have hFinal : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st7 16 ⋆
      VkAlgPoly2BufGridAt outPtr outCPtr outSu st7 luO lvO gOut ⋆
      VkAlgWordSlots numsPtr (4 * 1710) ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
      VkAlgWordSlots polysPtr (4 * 22) ⋆ VkAlgWordSlots bivsPtr (4 * 2) ⋆
      VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ R) m11 :=
    fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hUnc : (_ ⋆ Eq mR) m11))
  have hFinalH : VkAlgHide _ := ⟨hFinal⟩
  have hOutMeta := hOutM8.1; have hOutGLen := hOutM8.2.2.2.1
  clear hm11 hUnf1 hUnf2 hS741 hOutExt hDfvW hLcW hPvW hUnc hFinal hm10Fr
    hOutM8 hDfvM6 hPvM7
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdPvLen; sym =>
    fsteps_nogrp
    · ftactic =>
      have hSl := vkAlgPoly2BufGridAt_to_slot_sep (fperm% hFinalH.val :
        (VkAlgPoly2BufGridAt outPtr outCPtr outSu st7 luO lvO gOut ⋆ _) m11)
      exact hQ 6#64 st7 m11 vkAlg_statusOk_6 hWf7 hExt07
        (fun h => absurd h (by decide)) (fun _ => fperm% hSl)
    · ftactic =>
      have hPvPos7 : 0 < pvCs.length := vkAlg_bv64_ne0_pos
        (by assumption : BitVec.ofNat 64 pvCs.length ≠ 0)
      have hSfExt56 := vkAlgGridToPoly2_extends hWf5 hWf6 hExt6 hOutMeta hOutGLen hGOutIn
      have hSfExt57 := vkAlgGridToPoly2_extends hWf5 hWf7 hExt57 hOutMeta hOutGLen hGOutIn
      have hFPExt2 := vkAlgGridToPoly2_extends hWf hWf2 hExt02 hLuSu hFGLen hGridIn
      have hPos4 : 0 < luO ∧ 0 < lvO ∧ 0 < luD6 ∧ 0 < lvD6 := by
        refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, Nat.pos_of_ne_zero fun h0 => ?_,
          Nat.pos_of_ne_zero fun h0 => ?_, Nat.pos_of_ne_zero fun h0 => ?_⟩
        · have := hPvZ7 (Or.inl h0); rw [this] at hPvPos7; simp at hPvPos7
        · have := hPvZ7 (Or.inr (Or.inl h0)); rw [this] at hPvPos7; simp at hPvPos7
        · have := hPvZ7 (Or.inr (Or.inr (Or.inl h0))); rw [this] at hPvPos7; simp at hPvPos7
        · have := hPvZ7 (Or.inr (Or.inr (Or.inr h0))); rw [this] at hPvPos7; simp at hPvPos7
      obtain ⟨u0, hu0⟩ := vk_vw_poly1_exists_ne hPvIn7 hPvPos7 (hPvTop7 hPvPos7)
      have hRel7 : vkAlgPoly2VSqfreeRel
          (vkAlgGridToPoly2 st.limbs lu lv su grid)
          (vkAlgGridToPoly2 st7.limbs luO lvO outSu gOut) lu lv luO lvO := by
        rw [hSfExt57]
        refine vk_vw_pipeline_rel hLuPos hLvPos hNotSqfF hDLo hDHi hLvOEq
          (vkAlgGridToPoly2_length ..) (fun j hj => by
            unfold vkAlgGridToPoly2
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hj]),
              Option.getD_some, List.getElem_map, List.getElem_range]; simp)
          hDegHEq (by rw [← hFPExt2]; exact hSampOk)
          (fun j k hj hk => by
            have h := hInterpOk j k hj hk
            rw [vkAlg_bv64_ofNat_toNat (by omega)] at h; exact h)
          hUcontOk (by rw [← hLvD6Eq]; exact hPos4.2.2.2) ⟨u0, ?_⟩
        rw [← hLvD6Eq, ← vkAlgPoly2Eq_resultant (vkAlgPoly2Eq_refl _) hDf6Eq,
          ← hSfExt56, ← hPvEq7 hPos4.1 hPos4.2.1 hPos4.2.2.1 hPos4.2.2.2 u0]
        exact hu0
      exact hQ 1#64 st7 m11 vkAlg_statusOk_1 hWf7 hExt07
        (fun _ => ⟨luO, lvO, gOut, hRel7, hFinalH.val⟩) (fun h => absurd rfl h)

public theorem brep_vkalg_poly2_v_squarefree_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hDeriv : Γ.Has "brep_vkalg_poly2_deriv_uv" brepVkAlgPoly2DerivUvSpec)
    (hRes : Γ.Has "brep_vkalg_poly2_resultant_v" brepVkAlgPoly2ResultantVSpec)
    (hLc : Γ.Has "brep_vkalg_poly2_lc_v" brepVkAlgPoly2LcVSpec)
    (hSample : Γ.Has "brep_vkalg_poly2_vsf_sample" brepVkAlgPoly2VsfSampleSpec)
    (hInterp : Γ.Has "brep_vkalg_poly2_vsf_interp" brepVkAlgPoly2VsfInterpSpec)
    (hUcont : Γ.Has "brep_vkalg_poly2_vsf_ucontent" brepVkAlgPoly2VsfUcontentSpec) :
    ∀ xs m Q X, brepVkAlgPoly2VSquarefreeSpec xs m Q X →
      Func.wp Γ brep_vkalg_poly2_v_squarefree.body xs m Q X := by
  dsimp [brep_vkalg_poly2_v_squarefree]
  rintro ⟨arenaPtr, fPtr, outPtr, scrPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp brep_vkalg_poly2_v_squarefree_body
  rcases hSpec with ⟨hNull, hQ3⟩ | ⟨hAP, hFP, hOP, hSP, limbsPtr, tmpPtr, outCPtr, numsPtr,
      polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap, lu, lv, su, outSu, st, grid, R,
      hGridIn, hm0, hRoR, hQ⟩
  · sym => fsteps_nogrp <;> (ftactic => exact hQ3)
  · obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
      (fperm% hm0 : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
        VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ VkAlgWordSlots numsPtr (4 * 1710) ⋆
        VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
        VkAlgWordSlots polysPtr (4 * 22) ⋆ VkAlgWordSlots bivsPtr (4 * 2) ⋆
        VkAlgWordSlots (ratsPtr + 64#64) 8) ⋆ R) m)
    have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
        VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ VkAlgWordSlots numsPtr (4 * 1710) ⋆
        VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
        VkAlgWordSlots polysPtr (4 * 22) ⋆ VkAlgWordSlots bivsPtr (4 * 2) ⋆
        VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ Eq mR) m :=
      fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
    obtain ⟨hFRoR, hScrR⟩ := hRoR mR hRm
    have hFRo := vkAlgPoly2RoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hFRoR
    have hScr := vkAlgScratchHdrRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hScrR
    rcases hFRo with ⟨_, hLuSu, hSuLe, hLvLe, _, _, hLdLu, hLdLv, hLdSu, _⟩
    rcases hScr with ⟨_, _, _, _, _, _, _, _, hLdNums, _, hLdPolys, _, hLdBivs, _, _, _⟩
    obtain ⟨hWf, _⟩ := vkAlgArenaLimbsAt_open
      (fperm% [VkAlgArenaPrefixAt] hmEq0 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
    obtain ⟨mB0, mRest0, huB0, hdjB0, ⟨hOSuLe, olu0, olv0, hOSep0⟩, hRest0⟩ := sep_iff.mp
      (fperm% hmEq0 : (VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ _) m)
    have hLdOSu : loadVal m i64 (outPtr + 24#64) = some (BitVec.ofNat 64 outSu) := by
      have hA : (array64 outPtr [outCPtr, olu0, olv0, BitVec.ofNat 64 outSu] ⋆ _) m :=
        fperm% (sep_iff.mpr ⟨mB0, mRest0, huB0, hdjB0, hOSep0, hRest0⟩)
      simpa using loadVal_array64 (i := 3) (by simp) hA
    have hMaxB : vkAlgMaxBivLen = 13 := rfl
    have hRet5_0 : Q (5#64, ()) m := hQ 5#64 st m vkAlg_statusOk_5 hWf (vkAlgArenaExtends_refl st)
      (fun h => absurd h (by decide)) (fun _ => hm0)
    obtain ⟨okZ1, okZ2, hmZ0⟩ := vk_vsf_poly2_zero_ok (st := st) (fperm% hm0)
    have hQZero : (lu = 0 ∨ lv = 0) → Q (1#64, ()) (storeMem (storeMem m i64 (outPtr + 8#64) 0#64)
        i64 (outPtr + 16#64) 0#64) := fun hZero =>
      hQ 1#64 st _ vkAlg_statusOk_1 hWf (vkAlgArenaExtends_refl st)
        (fun _ => ⟨0, 0, [], ⟨fun _ => ⟨rfl, rfl⟩, fun h1 h2 => by omega, fun h1 h2 => by omega⟩,
          fperm% hmZ0⟩) (fun h => absurd rfl h)
    have hmEq0H : VkAlgHide _ := ⟨hmEq0⟩; clear hmEq0 hm0 hOSep0 hRest0 hmZ0
    sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 hLdLu
    apply vk_vsf_cmp_ugt_false (lim := 13) (by omega) (by omega) (by decide)
    apply vk_vsf_load_ugt_false (lim := 13) hLdLv (by omega) (by omega) (by decide)
    apply vk_vsf_load2_ugt_false hLdLu hLdSu hLuSu (by omega) (by omega)
    apply vk_vsf_load_ugt_false (lim := 13) hLdOSu (by omega) (by omega) (by decide)
    apply wp_join_group (ts := []) (P := fun () mZ => mZ = m ∧ (lu = 0 ∨ lv = 0))
    · rintro _Jz ⟨⟩ _ ⟨rfl, hZero⟩
      sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_store64_imm okZ1; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_store64_imm okZ2; exact hQZero hZero
    intro Jz hJz
    sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 hLdLv; sym =>
      fsteps_nogrp
      · ftactic =>
        have hLv0 : lv = 0 := by
          have := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 lv = 0)
          rw [vkAlg_bv64_ofNat_toNat (by omega)] at this; exact this
        exact ⟨rfl, Or.inr hLv0⟩
      ftactic =>
      have hLvPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 lv ≠ 0)
      apply vkAlg_wp_load64 hLdLu; sym =>
        fsteps_nogrp
        · ftactic =>
          have hLu0 : lu = 0 := by
            have := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 lu = 0)
            rw [vkAlg_bv64_ofNat_toNat (by omega)] at this; exact this
          exact ⟨rfl, Or.inl hLu0⟩
        ftactic =>
        have hLuPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 lu ≠ 0)
        apply vkAlg_wp_load64 hLdLv; sym =>
          fsteps_nogrp
          · ftactic =>
            have hLvLe2 : lv ≤ 2 := by
              have := vkAlg_bv64_ofNat_toNat (n := lv) (by omega)
              have : (2 : BitVec 64).toNat = 2 := rfl; omega
            have hSqf2 : vkAlgPoly2IsVSqfree (vkAlgGridToPoly2 st.limbs lu lv su grid) :=
              Or.inl (by rw [vkAlgGridToPoly2_length]; exact hLvLe2)
            exact vk_vsf_copy_poly2_wp hCopy hGridIn hFRoR (fperm% hmEq0H.val) hRet5_0
              (fun outG m' hCopyEq hm' =>
                hQ 1#64 st m' vkAlg_statusOk_1 hWf (vkAlgArenaExtends_refl st)
                  (fun _ => ⟨lu, lv, outG,
                    ⟨fun h => by omega, fun _ _ _ => ⟨rfl, rfl, hCopyEq⟩,
                     fun _ _ hNot => absurd hSqf2 hNot⟩,
                    fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hm' : (_ ⋆ Eq mR) m'))⟩)
                  (fun h => absurd rfl h))
          ftactic =>
          have hLvGe3 : 3 ≤ lv := by
            have := vkAlg_bv64_ofNat_toNat (n := lv) (by omega)
            have : (2 : BitVec 64).toNat = 2 := rfl; omega
          -- Main non-trivial path (lv >= 3): carve scratch bands!
          have hCarve := vk_vsf_sqf_carve (numsPtr := numsPtr) (polysPtr := polysPtr)
            (bivsPtr := bivsPtr) (fperm% hmEq0H.val)
          have hCarveH : VkAlgHide _ := ⟨hCarve⟩; clear hCarve hmEq0H
          have hI1203 := vkAlg_bv64_idx32_k (k := 1203#64) (c := BitVec.ofNat 64 (32 * 1203))
          have hI2555 := vkAlg_bv64_idx32_k (k := 2555#64) (c := BitVec.ofNat 64 (32 * 2555))
          have hI2588 := vkAlg_bv64_idx32_k (k := 2588#64) (c := BitVec.ofNat 64 (32 * 2588))
          have hI18 := vkAlg_bv64_idx32_k (k := 18#64) (c := BitVec.ofNat 64 (32 * 18))
          have hI19 := vkAlg_bv64_idx32_k (k := 19#64) (c := BitVec.ofNat 64 (32 * 19))
          -- Init dfv = &scr->bivs[0]
          apply vkAlg_wp_load64 hLdBivs; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdNums; sym => fsteps_nogrp; ftactic =>
          (try dsimp only); rw [vkAlg_bv64_idx32_0, hI1203]
          apply vk_vsf_wp_init4_poly2 (hdrPtr := bivsPtr)
            (bufPtr := numsPtr + BitVec.ofNat 64 (32 * 1203)) (su := 13) (Nat.le_refl _)
            (fperm% hCarveH.val)
          intro m1 hm1
          have hSp16 := vk_vsf_p16_split
            (fperm% hm1 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ _) m1)
          clear hm1 hCarveH
          -- Call deriv_uv(arena, f, 1, dfv)
          apply vk_vsf_call_deriv_chk hDeriv (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
            (outCPtr := numsPtr + BitVec.ofNat 64 (32 * 1203)) (outSu := 13) hWf hGridIn
            (fperm% hSp16) (fun mF hmF => vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hFRoR)
            (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
              have h16 := vk_vsf_p12_join (fperm% hmE :
                (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆
                 VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆ _) mE)
              have hDfvW := vk_vsf_p2_13_slot_w
                (fperm% h16 : (VkAlgPoly2BufSlot bivsPtr _ 13 ⋆ _) mE)
              have hUnc := vk_vsf_sqf_uncarve (fperm% hDfvW)
              exact hQ rcE stE mE hRcE hWfE hExtE (fun h => absurd h hNeE)
                (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hUnc : (_ ⋆ Eq mR) mE))))
          intro st1 luD1 lvD1 gD1 m2 hWf1 hExt1 hZeroD1 hAxD1 hm2
          have ⟨hDf1Eq, hLvD1Eq⟩ := hAxD1 rfl
          have h16_2 := vk_vsf_p12_join (fperm% hm2 :
            (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st1 12 ⋆
             VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆ _) m2)
          have hScr2 := vkAlgScratchHdrRoAt_lift (fperm% h16_2 : (_ ⋆ Eq mR) m2) hScrR
          have hm2H : VkAlgHide _ := ⟨h16_2⟩; clear hm2 h16_2
          sym => fsteps_nogrp; ftactic =>
          -- Init disc = &scr->polys[18]
          apply vkAlg_wp_load64 (vk_vsf_scr_polys hScr2); sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 (vk_vsf_scr_nums hScr2); sym => fsteps_nogrp; ftactic =>
          (try dsimp only); rw [hI18, hI2555]
          apply vk_vsf_wp_init3_poly1 (hdrPtr := polysPtr + BitVec.ofNat 64 (32 * 18))
            (bufPtr := numsPtr + BitVec.ofNat 64 (32 * 2555)) (cap := 33) (Nat.le_refl _)
            (fperm% hm2H.val)
          intro m3 hm3
          have hJ741 := vk_vsf_pair_join_off (base := numsPtr) (off := 462) (a := 642) (b := 99)
            (fperm% hm3)
          obtain ⟨mD1, hDfvM1, hGD1In, hDfvRo1, hm3Fr⟩ := vk_vsf_poly2_grid_freeze
            (fperm% hJ741 : (VkAlgPoly2BufGridAt bivsPtr _ 13 st1 luD1 lvD1 gD1 ⋆ _) m3)
          have hG1_1 := vkAlgPoly2GridInArena_extends hWf hWf1 hExt1 hGridIn
          clear hm3 hm2H hScr2 hJ741
          -- Call resultant_v(arena, f, dfv, disc, scr)
          apply vk_vsf_call_res_chk hRes (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
            (outCPtr := numsPtr + BitVec.ofNat 64 (32 * 2555)) (outCap := 33) hWf1 hG1_1 hGD1In
            (fperm% hm3Fr) (fun mF hmF =>
              ⟨vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hFRoR,
               vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mD1) mF) hDfvRo1,
               vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hScrR⟩)
            (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
              have hUnf := vkAlg_sep_eq_to_pred hDfvM1 (fperm% hmE : (_ ⋆ Eq mD1) mE)
              have hS741 := vk_vsf_pair_split_off (base := numsPtr) (off := 462) (a := 642)
                (b := 99) (fperm% hUnf)
              have hDfvW := vk_vsf_p2_13_grid_w (fperm% hS741 :
                (VkAlgPoly2BufGridAt bivsPtr _ 13 st1 luD1 lvD1 gD1 ⋆ _) mE)
              have hDiscW := vkAlgPoly1BufSlot_to_words (fperm% hDfvW :
                (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 18)) _ 33 ⋆ _) mE)
              have hUnc := vk_vsf_sqf_uncarve (fperm% hDiscW)
              exact hQ rcE stE mE hRcE hWfE (vkAlgArenaExtends_trans hExt1 hExtE)
                (fun h => absurd h hNeE)
                (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hUnc : (_ ⋆ Eq mR) mE))))
          intro st2 discCs m4 hWf2 hExt2 hDiscZ hDiscEq hm4
          have hExt02 := vkAlgArenaExtends_trans hExt1 hExt2
          have hUnf4 := vkAlg_sep_eq_to_pred hDfvM1 (fperm% hm4 : (_ ⋆ Eq mD1) m4)
          have hS741_4 := vk_vsf_pair_split_off (base := numsPtr) (off := 462) (a := 642) (b := 99)
            (fperm% hUnf4)
          obtain ⟨mDisc4, _, hDiscM4, hDiscIn4, hDiscRo4, _⟩ := vk_vsf_poly1_freeze
            (fperm% hS741_4 :
              (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 18)) _ 33 st2 discCs ⋆ _) m4)
          have hDiscCap4 : discCs.length ≤ 33 := hDiscM4.1
          have hDiscTop4 := hDiscM4.2.2.2.1
          obtain ⟨_, hDiscRo4L⟩ := vkAlgPoly1BufAt_to_ro (fperm% hS741_4 :
            (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 18)) _ 33 st2 discCs ⋆ _) m4)
          rcases hDiscRo4L with ⟨_, _, _, _, _, hLdDiscLen, _, _, _⟩
          dsimp only at hLdDiscLen
          have hS4Slot := vkAlgPoly1BufAt_to_slot_sep (fperm% hS741_4 :
            (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 18)) _ 33 st2 discCs ⋆ _) m4)
          have hScr4 := vkAlgScratchHdrRoAt_lift (fperm% hS4Slot : (_ ⋆ Eq mR) m4) hScrR
          have hS4H : VkAlgHide _ := ⟨hS4Slot⟩
          have hFGLen : grid.length = lv * su := by rcases hFRoR with ⟨_, _, _, _, h, _⟩; exact h
          have hFPExt1 := vkAlgGridToPoly2_extends hWf hWf1 hExt1 hLuSu hFGLen hGridIn
          clear hm4 hUnf4 hS741_4 hS4Slot hm3Fr hDfvM1 hDfvRo1 hDiscM4 hDiscRo4
          sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdDiscLen; sym =>
            fsteps_nogrp
            · ftactic =>
              have hDiscPos : 0 < discCs.length := by
                have := vkAlg_bv64_ofNat_toNat (n := discCs.length) (by omega)
                have : (0 : BitVec 64).toNat = 0 := rfl; omega
              have hG1_2 := vkAlgPoly2GridInArena_extends hWf hWf2 hExt02 hGridIn
              have hUncErr : Q (5#64, ()) m4 := by
                have hDfvW := vk_vsf_p2_13_grid_w (fperm% hS4H.val :
                  (VkAlgPoly2BufGridAt bivsPtr _ 13 st1 luD1 lvD1 gD1 ⋆ _) m4)
                have hDiscW := vkAlgPoly1BufSlot_to_words (fperm% hDfvW :
                  (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 18)) _ 33 ⋆ _) m4)
                have hUnc := vk_vsf_sqf_uncarve (fperm% hDiscW)
                exact hQ 5#64 st2 m4 vkAlg_statusOk_5 hWf2 hExt02 (fun h => absurd h (by decide))
                  (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hUnc : (_ ⋆ Eq mR) m4)))
              have hSqfF : vkAlgPoly2IsVSqfree (vkAlgGridToPoly2 st.limbs lu lv su grid) := by
                have hDPos : 0 < luD1 ∧ 0 < lvD1 := by
                  constructor
                  · apply Nat.pos_of_ne_zero; intro h0
                    have := hDiscZ (Or.inr (Or.inr (Or.inl h0)))
                    rw [this] at hDiscPos; simp at hDiscPos
                  · apply Nat.pos_of_ne_zero; intro h0
                    have := hDiscZ (Or.inr (Or.inr (Or.inr h0)))
                    rw [this] at hDiscPos; simp at hDiscPos
                obtain ⟨u0, hu0⟩ := vk_vw_poly1_exists_ne hDiscIn4 hDiscPos (hDiscTop4 hDiscPos)
                right; refine ⟨by rw [← hLvD1Eq]; exact hDPos.2, u0, ?_⟩
                rw [vkAlgGridToPoly2_length, ← hLvD1Eq,
                  ← vkAlgPoly2Eq_resultant (vkAlgPoly2Eq_refl _) hDf1Eq, ← hFPExt1,
                  ← hDiscEq hLuPos hLvPos hDPos.1 hDPos.2 u0]
                exact hu0
              exact vk_vsf_copy_poly2_wp hCopy hG1_2 hFRoR (fperm% hS4H.val) hUncErr
                (fun outG m' hCopyEq hm' => by
                  have hDfvW := vk_vsf_p2_13_grid_w (fperm% hm' :
                    (VkAlgPoly2BufGridAt bivsPtr _ 13 st1 luD1 lvD1 gD1 ⋆ _) m')
                  have hDiscW := vkAlgPoly1BufSlot_to_words (fperm% hDfvW :
                    (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 18)) _ 33 ⋆ _) m')
                  have hUnc := vk_vsf_sqf_uncarve (fperm% hDiscW)
                  have hFPExt2 := vkAlgGridToPoly2_extends hWf hWf2 hExt02 hLuSu hFGLen hGridIn
                  have hCopyEq0 : vkAlgPoly2Eq (vkAlgGridToPoly2 st2.limbs lu lv outSu outG)
                      (vkAlgGridToPoly2 st.limbs lu lv su grid) := by
                    rw [← hFPExt2]; exact hCopyEq
                  exact hQ 1#64 st2 m' vkAlg_statusOk_1 hWf2 hExt02
                    (fun _ => ⟨lu, lv, outG,
                      ⟨fun h => by omega, fun _ _ _ => ⟨rfl, rfl, hCopyEq0⟩,
                       fun _ _ hNot => absurd hSqfF hNot⟩,
                      fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hUnc : (_ ⋆ Eq mR) m'))⟩)
                    (fun h => absurd rfl h))
            ftactic =>
            have hNotSqfF : ¬ vkAlgPoly2IsVSqfree (vkAlgGridToPoly2 st.limbs lu lv su grid) := by
              have hDiscNil : discCs = [] := by
                have hLen0 : discCs.length = 0 := by
                  have := vkAlg_bv64_ofNat_toNat (n := discCs.length) (by omega)
                  have : (0 : BitVec 64).toNat = 0 := rfl; omega
                exact List.eq_nil_of_length_eq_zero hLen0
              rintro (hLe2 | ⟨hTrimPos, u0, hu0⟩)
              · rw [vkAlgGridToPoly2_length] at hLe2; omega
              · have hLvD1Pos : 0 < lvD1 := by rw [hLvD1Eq]; exact hTrimPos
                have hLuD1Pos : 0 < luD1 := Nat.pos_of_ne_zero fun h0 => by
                  have := hZeroD1.mp h0; omega
                have hEq0 := hDiscEq hLuPos hLvPos hLuD1Pos hLvD1Pos u0
                rw [hDiscNil] at hEq0
                simp only [List.map_nil, vkAlgEvalPoly1Real] at hEq0
                rw [vkAlgGridToPoly2_length, ← hLvD1Eq,
                  ← vkAlgPoly2Eq_resultant (vkAlgPoly2Eq_refl _) hDf1Eq, ← hFPExt1] at hu0
                exact hu0 hEq0.symm
            -- Pipeline: lc_v -> vsf_sample -> vsf_interp -> vsf_ucontent -> deriv_uv -> resultant_v
            have hG1_2 := vkAlgPoly2GridInArena_extends hWf hWf2 hExt02 hGridIn
            apply vkAlg_wp_load64 (vk_vsf_scr_polys hScr4); sym => fsteps_nogrp; ftactic =>
            (try dsimp only); rw [hI18]
            apply vk_vsf_call_lc_chk hLc (outCPtr := numsPtr + BitVec.ofNat 64 (32 * 2555))
              (outCap := 33) hG1_2 (fperm% hS4H.val)
              (fun mF hmF => vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hFRoR)
              (fun rcE mE hRcE hNeE hmE => by
                have hDfvW := vk_vsf_p2_13_grid_w (fperm% hmE :
                  (VkAlgPoly2BufGridAt bivsPtr _ 13 st1 luD1 lvD1 gD1 ⋆ _) mE)
                have hLcW := vkAlgPoly1BufSlot_to_words (fperm% hDfvW :
                  (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 18)) _ 33 ⋆ _) mE)
                have hUnc := vk_vsf_sqf_uncarve (fperm% hLcW)
                exact hQ rcE st2 mE hRcE hWf2 hExt02 (fun h => absurd h hNeE)
                  (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hUnc : (_ ⋆ Eq mR) mE))))
            intro lcCs m5 hLcEq5 hm5
            obtain ⟨mLc, lcPad, hLcM5, hLcIn, hLcRo, hm5Fr⟩ := vk_vsf_poly1_freeze (fperm% hm5 :
              (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 18)) _ 33 st2 lcCs ⋆ _) m5)
            have hLcRo5 := vkAlgPoly1RoAt_lift (fperm% hm5Fr : (_ ⋆ Eq mLc) m5) hLcRo
            rcases hLcRo5 with ⟨_, hLcLeCap, _, _, _, hLdLcLen, _, _, _⟩
            have hFRo5 := vkAlgPoly2RoAt_lift (fperm% hm5Fr : (_ ⋆ Eq mR) m5) hFRoR
            rcases hFRo5 with ⟨_, _, _, _, _, _, hLdLu5, _, _, _⟩
            have hLcLeCap' : lcCs.length ≤ 33 := by dsimp only at hLcLeCap; exact hLcLeCap
            have hRetErr5 : ∀ (rcE : BitVec 64), vkAlgStatusOk rcE → rcE ≠ 1#64 → Q (rcE, ()) m5 :=
              fun rcE hRcE hNeE => by
                have hDfvW := vk_vsf_p2_13_grid_w (fperm% hm5 :
                  (VkAlgPoly2BufGridAt bivsPtr _ 13 st1 luD1 lvD1 gD1 ⋆ _) m5)
                have hLcW := vkAlgPoly1BufAt_to_words (fperm% hDfvW :
                  (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 18)) _ 33 st2 lcCs ⋆ _) m5)
                have hUnc := vk_vsf_sqf_uncarve (fperm% hLcW)
                exact hQ rcE st2 m5 hRcE hWf2 hExt02 (fun h => absurd h hNeE)
                  (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hUnc : (_ ⋆ Eq mR) m5)))
            have hm5FrH : VkAlgHide _ := ⟨hm5Fr⟩; clear hm5 hm5Fr hS4H hScr4
            sym => fsteps_nogrp; ftactic =>
            apply vkAlg_wp_load64 hLdLcLen; sym =>
              fsteps_nogrp
              · ftactic => exact hRetErr5 3#64 vkAlg_statusOk_3 (by decide)
              ftactic =>
              have hLcPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 lcCs.length ≠ 0)
              apply vkAlg_wp_load64 hLdLcLen; sym => fsteps_nogrp; ftactic =>
              apply vkAlg_wp_load64 hLdLu5; sym =>
                fsteps_nogrp
                · ftactic => exact hRetErr5 5#64 vkAlg_statusOk_5 (by decide)
                ftactic =>
                let degHBv := (BitVec.ofNat 64 lcCs.length - 1) + (BitVec.ofNat 64 lu - 1)
                have hDegHLe : degHBv.toNat ≤ vkAlgMaxBivDeg :=
                  vk_vsf_degH_le hLcPos hLcLeCap' hLuPos (by omega) (by assumption)
                have hDegHEq : degHBv.toNat =
                    (vkAlgPoly2LcV (vkAlgGridToPoly2 st.limbs lu lv su grid)).length - 1 +
                    (lu - 1) := by
                  have hFPExt2 := vkAlgGridToPoly2_extends hWf hWf2 hExt02 hLuSu hFGLen hGridIn
                  have hLcLenEq : lcCs.length =
                      (vkAlgPoly2LcV (vkAlgGridToPoly2 st.limbs lu lv su grid)).length := by
                    have h := congrArg List.length hLcEq5
                    rw [List.length_map, hFPExt2] at h; exact h
                  have hL1 : (BitVec.ofNat 64 lcCs.length - 1).toNat = lcCs.length - 1 := by
                    change (BitVec.ofNat 64 lcCs.length - 1#64).toNat = _
                    rw [vkAlg_bv64_sub1_toNat
                      (by rw [vkAlg_bv64_ofNat_toNat (by omega)]; exact hLcPos),
                      vkAlg_bv64_ofNat_toNat (by omega)]
                  have hU1 : (BitVec.ofNat 64 lu - 1).toNat = lu - 1 := by
                    change (BitVec.ofNat 64 lu - 1#64).toNat = _
                    rw [vkAlg_bv64_sub1_toNat
                      (by rw [vkAlg_bv64_ofNat_toNat (by omega)]; exact hLuPos),
                      vkAlg_bv64_ofNat_toNat (by omega)]
                  dsimp only [degHBv]
                  rw [BitVec.toNat_add, hL1, hU1, Nat.mod_eq_of_lt (by omega), hLcLenEq]
                have hJP2 := vk_vsf_sample_join (numsPtr := numsPtr) (polysPtr := polysPtr)
                  (fperm% hm5FrH.val)
                clear hm5FrH
                apply vk_vsf_call_sample_chk hSample (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
                  (numsPtr := numsPtr) (polysPtr := polysPtr) (bivsPtr := bivsPtr)
                  (ratsPtr := ratsPtr) (lcv := ⟨lcCs, 33, lcPad⟩) hDegHLe hLvPos hG1_2 hLcIn
                  (fperm% hJP2) (fun mF hmF =>
                    ⟨vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hFRoR,
                     vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mLc) mF) hLcRo,
                     vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hScrR⟩)
                  (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
                    have hUnf := vkAlg_sep_eq_to_pred hLcM5 (fperm% hmE : (_ ⋆ Eq mLc) mE)
                    have s4 := vk_vsf_sample_split (numsPtr := numsPtr) (polysPtr := polysPtr)
                      (fperm% hUnf)
                    have hDfvW := vk_vsf_p2_13_grid_w (fperm% s4 :
                      (VkAlgPoly2BufGridAt bivsPtr _ 13 st1 luD1 lvD1 gD1 ⋆ _) mE)
                    have hLcW := vkAlgPoly1BufAt_to_words (fperm% hDfvW :
                      (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 18)) _ 33 st2 lcCs ⋆ _) mE)
                    have hUnc := vk_vsf_sqf_uncarve (fperm% hLcW)
                    exact hQ rcE stE mE hRcE hWfE (vkAlgArenaExtends_trans hExt02 hExtE)
                      (fun h => absurd h hNeE)
                      (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hUnc : (_ ⋆ Eq mR) mE))))
                intro st3 dMax x0 samp hC hSu m6 hWf3 hExt3 hDLo hDHi hX0Lt hSLen hSIn hSampOk hm6
                have hExt03 := vkAlgArenaExtends_trans hExt02 hExt3
                have hUnf6 := vkAlg_sep_eq_to_pred hLcM5 (fperm% hm6 : (_ ⋆ Eq mLc) m6)
                have hSP2 := vk_vsf_sample_split (numsPtr := numsPtr) (polysPtr := polysPtr)
                  (fperm% hUnf6)
                have hScr6 := vkAlgScratchHdrRoAt_lift (fperm% hSP2 : (_ ⋆ Eq mR) m6) hScrR
                have hLdX0 : loadVal m6 i64 (bivsPtr + 32#64 + 8#64) =
                    some (BitVec.ofNat 64 x0) := by
                  simpa using loadVal_array64 (i := 1) (by simp)
                    (fperm% hSP2 : (array64 (bivsPtr + 32#64) _ ⋆ _) m6)
                have hSP2H : VkAlgHide _ := ⟨hSP2⟩
                clear hm6 hUnf6 hSP2 hJP2 hLcM5 hLcRo
                sym => fsteps_nogrp; ftactic =>
                apply vkAlg_wp_load64 (vk_vsf_scr_bivs hScr6); sym => fsteps_nogrp; ftactic =>
                rw [vkAlg_bv64_idx32_k (k := 1#64) (c := 32#64)]
                apply vkAlg_wp_load64 hLdX0; sym => fsteps_nogrp; ftactic =>
                -- Call vsf_interp(arena, deg_h, x0, scr)
                apply vk_vsf_call_interp_chk hInterp (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
                  (numsPtr := numsPtr) (polysPtr := polysPtr) (bivsPtr := bivsPtr)
                  (ratsPtr := ratsPtr) (hC := hC) (hSu := hSu) (dMax := dMax) (x0H := x0)
                  hDegHLe (by rw [vkAlg_bv64_ofNat_toNat (by omega)]; exact hX0Lt) hDLo hDHi hSLen
                  hSIn (fperm% hSP2H.val)
                  (fun mF hmF => vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hScrR)
                  (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
                    have hS338 := vk_vsf_pair_split_off (base := numsPtr) (off := 1372) (a := 169)
                      (b := 169) (fperm% hmE)
                    have hDfvW := vk_vsf_p2_13_grid_w (fperm% hS338 :
                      (VkAlgPoly2BufGridAt bivsPtr _ 13 st1 luD1 lvD1 gD1 ⋆ _) mE)
                    have hLcW := vkAlgPoly1BufAt_to_words (fperm% hDfvW :
                      (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 18)) _ 33 st2 lcCs ⋆ _) mE)
                    have hUnc := vk_vsf_sqf_uncarve (fperm% hLcW)
                    exact hQ rcE stE mE hRcE hWfE (vkAlgArenaExtends_trans hExt03 hExtE)
                      (fun h => absurd h hNeE)
                      (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hUnc : (_ ⋆ Eq mR) mE))))
                intro st4 hMaxU hGrid m7 hWf4 hExt4 _ hInterpOk hm7
                have hExt04 := vkAlgArenaExtends_trans hExt03 hExt4
                have hJP3_7 := vk_vsf_ucont_join (numsPtr := numsPtr) (polysPtr := polysPtr)
                  (fperm% hm7)
                clear hm7 hSP2H hScr6
                sym => fsteps_nogrp; ftactic =>
                exact vk_vsf_ucontent_verify_tail_wp hDeriv hRes hUcont hRm hScrR hLuPos hLvPos
                  hLuSu hFGLen hGridIn hNotSqfF hWf hWf2 hWf4 hExt02 hExt04 hDLo hDHi hX0Lt
                  hDegHEq (hSampOk hLuPos) hInterpOk hQ (fperm% hJP3_7)

/-! ## 3. Function 21: `brep_vkalg_poly2_disc_v_wp` -/

private theorem vk_vsf_disc_carve {numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hn : 3584 ≤ nCap) (hp : 32 ≤ pCap) (hb : 8 ≤ bCap) (hr : 16 ≤ rCap)
    (hm : (VkAlgWordSlots numsPtr (4 * nCap) ⋆ VkAlgWordSlots polysPtr (4 * pCap) ⋆
           VkAlgWordSlots bivsPtr (4 * bCap) ⋆ VkAlgWordSlots ratsPtr (8 * rCap) ⋆ F) m) :
    (VkAlgWordSlots numsPtr (4 * 1710) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1710)) (4 * 169) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1879)) (4 * 169) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2048)) (4 * 507) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2687)) (4 * (nCap - 2687)) ⋆
     VkAlgWordSlots polysPtr (4 * 22) ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 22)) (4 * (pCap - 22)) ⋆
     VkAlgWordSlots bivsPtr (4 * 2) ⋆
     VkAlgWordSlots (bivsPtr + 64#64) 4 ⋆
     VkAlgWordSlots (bivsPtr + 96#64) 4 ⋆
     VkAlgWordSlots (bivsPtr + 128#64) 4 ⋆
     VkAlgWordSlots (bivsPtr + 160#64) (4 * (bCap - 5)) ⋆
     VkAlgWordSlots ratsPtr 8 ⋆
     VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆
     VkAlgWordSlots (ratsPtr + 128#64) (8 * (rCap - 2)) ⋆ F) m := by
  have n1 := vkAlgWordSlots_split_sep (n := 4 * nCap) (4 * 1710) (by omega) (fperm% hm)
  rw [show 8 * (4 * 1710) = 32 * 1710 by decide, show 4 * nCap - 4 * 1710 = 4 * (nCap - 1710) by
    omega] at n1
  have n2 := vkAlgWordSlots_split_sep (n := 4 * (nCap - 1710)) (4 * 169) (by omega)
    (fperm% n1 : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1710)) _ ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 1710 + 8 * (4 * 169) = 32 * 1879 by decide,
    show 4 * (nCap - 1710) - 4 * 169 = 4 * (nCap - 1879) by omega] at n2
  have n3 := vkAlgWordSlots_split_sep (n := 4 * (nCap - 1879)) (4 * 169) (by omega)
    (fperm% n2 : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1879)) _ ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 1879 + 8 * (4 * 169) = 32 * 2048 by decide,
    show 4 * (nCap - 1879) - 4 * 169 = 4 * (nCap - 2048) by omega] at n3
  have n4 := vkAlgWordSlots_split_sep (n := 4 * (nCap - 2048)) (4 * 507) (by omega)
    (fperm% n3 : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2048)) _ ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 2048 + 8 * (4 * 507) = 32 * 2555 by decide,
    show 4 * (nCap - 2048) - 4 * 507 = 4 * (nCap - 2555) by omega] at n4
  have n5 := vkAlgWordSlots_split_sep (n := 4 * (nCap - 2555)) (4 * 132) (by omega)
    (fperm% n4 : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) _ ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 2555 + 8 * (4 * 132) = 32 * 2687 by decide,
    show 4 * (nCap - 2555) - 4 * 132 = 4 * (nCap - 2687) by omega] at n5
  have p1 := vkAlgWordSlots_split_sep (n := 4 * pCap) (4 * 22) (by omega)
    (fperm% n5 : (VkAlgWordSlots polysPtr _ ⋆ _) m)
  rw [show 8 * (4 * 22) = 32 * 22 by decide,
    show 4 * pCap - 4 * 22 = 4 * (pCap - 22) by omega] at p1
  have b1 := vkAlgWordSlots_split_sep (n := 4 * bCap) (4 * 2) (by omega)
    (fperm% p1 : (VkAlgWordSlots bivsPtr _ ⋆ _) m)
  rw [show BitVec.ofNat 64 (8 * (4 * 2)) = 64#64 from rfl,
    show 4 * bCap - 4 * 2 = 4 * (bCap - 2) by omega] at b1
  have b2 := vkAlgWordSlots_split_sep (n := 4 * (bCap - 2)) 4 (by omega)
    (fperm% b1 : (VkAlgWordSlots (bivsPtr + 64#64) _ ⋆ _) m)
  rw [show bivsPtr + 64#64 + BitVec.ofNat 64 (8 * 4) = bivsPtr + 96#64 by
      rw [BitVec.add_assoc]; rfl,
    show 4 * (bCap - 2) - 4 = 4 * (bCap - 3) by omega] at b2
  have b3 := vkAlgWordSlots_split_sep (n := 4 * (bCap - 3)) 4 (by omega)
    (fperm% b2 : (VkAlgWordSlots (bivsPtr + 96#64) _ ⋆ _) m)
  rw [show bivsPtr + 96#64 + BitVec.ofNat 64 (8 * 4) = bivsPtr + 128#64 by
      rw [BitVec.add_assoc]; rfl,
    show 4 * (bCap - 3) - 4 = 4 * (bCap - 4) by omega] at b3
  have b4 := vkAlgWordSlots_split_sep (n := 4 * (bCap - 4)) 4 (by omega)
    (fperm% b3 : (VkAlgWordSlots (bivsPtr + 128#64) _ ⋆ _) m)
  rw [show bivsPtr + 128#64 + BitVec.ofNat 64 (8 * 4) = bivsPtr + 160#64 by
      rw [BitVec.add_assoc]; rfl,
    show 4 * (bCap - 4) - 4 = 4 * (bCap - 5) by omega] at b4
  have r1 := vkAlgWordSlots_split_sep (n := 8 * rCap) 8 (by omega)
    (fperm% b4 : (VkAlgWordSlots ratsPtr _ ⋆ _) m)
  rw [show BitVec.ofNat 64 (8 * 8) = 64#64 from rfl, show 8 * rCap - 8 = 8 * (rCap - 1) by omega]
    at r1
  have r2 := vkAlgWordSlots_split_sep (n := 8 * (rCap - 1)) 8 (by omega)
    (fperm% r1 : (VkAlgWordSlots (ratsPtr + 64#64) _ ⋆ _) m)
  rw [show ratsPtr + 64#64 + BitVec.ofNat 64 (8 * 8) = ratsPtr + 128#64 by
      rw [BitVec.add_assoc]; rfl,
    show 8 * (rCap - 1) - 8 = 8 * (rCap - 2) by omega] at r2
  exact fperm% r2

private theorem vk_vsf_disc_uncarve {numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hn : 3584 ≤ nCap) (hp : 32 ≤ pCap) (hb : 8 ≤ bCap) (hr : 16 ≤ rCap)
    (hm : (VkAlgWordSlots numsPtr (4 * 1710) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1710)) (4 * 169) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1879)) (4 * 169) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2048)) (4 * 507) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2687)) (4 * (nCap - 2687)) ⋆
           VkAlgWordSlots polysPtr (4 * 22) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 22)) (4 * (pCap - 22)) ⋆
           VkAlgWordSlots bivsPtr (4 * 2) ⋆
           VkAlgWordSlots (bivsPtr + 64#64) 4 ⋆
           VkAlgWordSlots (bivsPtr + 96#64) 4 ⋆
           VkAlgWordSlots (bivsPtr + 128#64) 4 ⋆
           VkAlgWordSlots (bivsPtr + 160#64) (4 * (bCap - 5)) ⋆
           VkAlgWordSlots ratsPtr 8 ⋆
           VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆
           VkAlgWordSlots (ratsPtr + 128#64) (8 * (rCap - 2)) ⋆ F) m) :
    (VkAlgWordSlots numsPtr (4 * nCap) ⋆ VkAlgWordSlots polysPtr (4 * pCap) ⋆
     VkAlgWordSlots bivsPtr (4 * bCap) ⋆ VkAlgWordSlots ratsPtr (8 * rCap) ⋆ F) m := by
  have r2 := vkAlgWordSlots_join_sep (base := ratsPtr + 64#64) (n := 8 * (rCap - 1)) 8 (by omega)
    (by rw [show ratsPtr + 64#64 + BitVec.ofNat 64 (8 * 8) = ratsPtr + 128#64 by
          rw [BitVec.add_assoc]; rfl, show 8 * (rCap - 1) - 8 = 8 * (rCap - 2) by omega]
        exact fperm% hm)
  have r1 := vkAlgWordSlots_join_sep (base := ratsPtr) (n := 8 * rCap) 8 (by omega)
    (by rw [show BitVec.ofNat 64 (8 * 8) = 64#64 from rfl, show 8 * rCap - 8 = 8 * (rCap - 1) by
          omega]; exact fperm% r2)
  have b4 := vkAlgWordSlots_join_sep (base := bivsPtr + 128#64) (n := 4 * (bCap - 4)) 4 (by omega)
    (by rw [show bivsPtr + 128#64 + BitVec.ofNat 64 (8 * 4) = bivsPtr + 160#64 by
          rw [BitVec.add_assoc]; rfl, show 4 * (bCap - 4) - 4 = 4 * (bCap - 5) by omega]
        exact fperm% r1)
  have b3 := vkAlgWordSlots_join_sep (base := bivsPtr + 96#64) (n := 4 * (bCap - 3)) 4 (by omega)
    (by rw [show bivsPtr + 96#64 + BitVec.ofNat 64 (8 * 4) = bivsPtr + 128#64 by
          rw [BitVec.add_assoc]; rfl, show 4 * (bCap - 3) - 4 = 4 * (bCap - 4) by omega]
        exact fperm% b4)
  have b2 := vkAlgWordSlots_join_sep (base := bivsPtr + 64#64) (n := 4 * (bCap - 2)) 4 (by omega)
    (by rw [show bivsPtr + 64#64 + BitVec.ofNat 64 (8 * 4) = bivsPtr + 96#64 by
          rw [BitVec.add_assoc]; rfl, show 4 * (bCap - 2) - 4 = 4 * (bCap - 3) by omega]
        exact fperm% b3)
  have b1 := vkAlgWordSlots_join_sep (base := bivsPtr) (n := 4 * bCap) (4 * 2) (by omega)
    (by rw [show BitVec.ofNat 64 (8 * (4 * 2)) = 64#64 from rfl,
          show 4 * bCap - 4 * 2 = 4 * (bCap - 2) by omega]; exact fperm% b2)
  have p1 := vkAlgWordSlots_join_sep (base := polysPtr) (n := 4 * pCap) (4 * 22) (by omega)
    (by rw [show 8 * (4 * 22) = 32 * 22 by decide, show 4 * pCap - 4 * 22 = 4 * (pCap - 22) by
          omega]; exact fperm% b1)
  have n5 := vkAlgWordSlots_join_sep (base := numsPtr + BitVec.ofNat 64 (32 * 2555))
    (n := 4 * (nCap - 2555)) (4 * 132) (by omega)
    (by rw [vkAlg_bv64_add_ofNat, show 32 * 2555 + 8 * (4 * 132) = 32 * 2687 by decide,
          show 4 * (nCap - 2555) - 4 * 132 = 4 * (nCap - 2687) by omega]; exact fperm% p1)
  have n4 := vkAlgWordSlots_join_sep (base := numsPtr + BitVec.ofNat 64 (32 * 2048))
    (n := 4 * (nCap - 2048)) (4 * 507) (by omega)
    (by rw [vkAlg_bv64_add_ofNat, show 32 * 2048 + 8 * (4 * 507) = 32 * 2555 by decide,
          show 4 * (nCap - 2048) - 4 * 507 = 4 * (nCap - 2555) by omega]; exact fperm% n5)
  have n3 := vkAlgWordSlots_join_sep (base := numsPtr + BitVec.ofNat 64 (32 * 1879))
    (n := 4 * (nCap - 1879)) (4 * 169) (by omega)
    (by rw [vkAlg_bv64_add_ofNat, show 32 * 1879 + 8 * (4 * 169) = 32 * 2048 by decide,
          show 4 * (nCap - 1879) - 4 * 169 = 4 * (nCap - 2048) by omega]; exact fperm% n4)
  have n2 := vkAlgWordSlots_join_sep (base := numsPtr + BitVec.ofNat 64 (32 * 1710))
    (n := 4 * (nCap - 1710)) (4 * 169) (by omega)
    (by rw [vkAlg_bv64_add_ofNat, show 32 * 1710 + 8 * (4 * 169) = 32 * 1879 by decide,
          show 4 * (nCap - 1710) - 4 * 169 = 4 * (nCap - 1879) by omega]; exact fperm% n3)
  have n1 := vkAlgWordSlots_join_sep (base := numsPtr) (n := 4 * nCap) (4 * 1710) (by omega)
    (by rw [show 8 * (4 * 1710) = 32 * 1710 by decide,
          show 4 * nCap - 4 * 1710 = 4 * (nCap - 1710) by omega]; exact fperm% n2)
  exact fperm% n1

public theorem brep_vkalg_poly2_disc_v_wp (Γ : Env)
    (hSqf : Γ.Has "brep_vkalg_poly2_v_squarefree" brepVkAlgPoly2VSquarefreeSpec)
    (hDeriv : Γ.Has "brep_vkalg_poly2_deriv_uv" brepVkAlgPoly2DerivUvSpec)
    (hRes : Γ.Has "brep_vkalg_poly2_resultant_v" brepVkAlgPoly2ResultantVSpec) :
    ∀ xs m Q X, brepVkAlgPoly2DiscVSpec xs m Q X →
      Func.wp Γ brep_vkalg_poly2_disc_v.body xs m Q X := by
  dsimp [brep_vkalg_poly2_disc_v]
  rintro ⟨arenaPtr, fPtr, outPtr, scrPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp brep_vkalg_poly2_disc_v_body
  rcases hSpec with ⟨hNull, hQ3⟩ | ⟨hAP, hFP, hOP, hSP, outCPtr, lu, lv, su, outCap, st, grid, R,
      hGridIn, hm0, hRoR, hQ⟩
  · sym => fsteps_nogrp <;> (ftactic => exact hQ3)
  · obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
      (fperm% hm0 : ((VkAlgArenaAt arenaPtr st ⋆ VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
        VkAlgScratchAt scrPtr) ⋆ R) m)
    have hmEq0 : (VkAlgArenaAt arenaPtr st ⋆ VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
        VkAlgScratchAt scrPtr ⋆ Eq mR) m :=
      fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
    have hFRoR := hRoR mR hRm
    obtain ⟨limbsPtr, tmpPtr, hmA0⟩ := vkAlgArenaAt_open (fperm% hmEq0)
    obtain ⟨numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap,
      hn1, hn2, hp1, hp2, hb1, hb2, hr1, hr2, hmS0⟩ := vkAlgScratchAt_open
        (fperm% hmA0 : (VkAlgScratchAt scrPtr ⋆ _) m)
    obtain ⟨hWf, _⟩ := vkAlgArenaLimbsAt_open
      (fperm% [VkAlgArenaPrefixAt] hmS0 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
    obtain ⟨mHdr, mBody, huH, hdjH, hHdr, hBody⟩ := sep_iff.mp
      (fperm% hmS0 : (array64 scrPtr _ ⋆ _) m)
    have hmFr0 : (Eq mHdr ⋆ _) m := sep_iff.mpr ⟨mHdr, mBody, huH, hdjH, rfl, hBody⟩
    have hScrH : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr
        nCap pCap bCap rCap mHdr :=
      vkAlgScratchHdr_to_ro hn1 hn2 hp1 hp2 hb1 hb2 hr1 hr2 (by rwa [sep_emp])
    have hCarve := vk_vsf_disc_carve hn1 hp1 hb1 hr1 (fperm% hmFr0)
    have hScr0 := vkAlgScratchHdrRoAt_lift (fperm% hCarve : (_ ⋆ Eq mHdr) m) hScrH
    rcases hScr0 with ⟨_, _, _, _, _, _, _, _, hLdNums, hLdNCap, _, _, hLdBivs, hLdBCap, _, _⟩
    have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
    have hClose : ∀ {stE : VkAlgArenaState} {P : Mem 64 → Prop} {mE : Mem 64},
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 16 ⋆ P ⋆
         VkAlgWordSlots numsPtr (4 * 1710) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1710)) (4 * 169) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1879)) (4 * 169) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2048)) (4 * 507) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2687)) (4 * (nCap - 2687)) ⋆
         VkAlgWordSlots polysPtr (4 * 22) ⋆
         VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 22)) (4 * (pCap - 22)) ⋆
         VkAlgWordSlots bivsPtr (4 * 2) ⋆ VkAlgWordSlots (bivsPtr + 64#64) 4 ⋆
         VkAlgWordSlots (bivsPtr + 96#64) 4 ⋆ VkAlgWordSlots (bivsPtr + 128#64) 4 ⋆
         VkAlgWordSlots (bivsPtr + 160#64) (4 * (bCap - 5)) ⋆
         VkAlgWordSlots ratsPtr 8 ⋆ VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆
         VkAlgWordSlots (ratsPtr + 128#64) (8 * (rCap - 2)) ⋆ Eq mHdr ⋆ Eq mR) mE →
        (VkAlgArenaAt arenaPtr stE ⋆ P ⋆ VkAlgScratchAt scrPtr ⋆ R) mE := fun {stE P mE} hmE => by
      have hUnc := vk_vsf_disc_uncarve hn1 hp1 hb1 hr1 (fperm% hmE)
      have hHdrBack := vkAlg_sep_eq_to_pred hHdr (fperm% hUnc : (_ ⋆ Eq mHdr) mE)
      have hScrC := vkAlgScratchAt_close hn1 hn2 hp1 hp2 hb1 hb2 hr1 hr2 (fperm% hHdrBack)
      have hArC := vkAlgArenaAt_close (fperm% hScrC)
      exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hArC : (_ ⋆ Eq mR) mE))
    have hCarveH : VkAlgHide _ := ⟨hCarve⟩
    clear hm0 hmEq0 hmA0 hmS0 hmFr0 hCarve hBody
    have hIB3 := vkAlg_bv64_idx32_k (k := 3#64) (c := 96#64)
    have hIB4 := vkAlg_bv64_idx32_k (k := 4#64) (c := 128#64)
    have hI1710 := vkAlg_bv64_idx32_k (k := 1710#64) (c := BitVec.ofNat 64 (32 * 1710))
    have hI1879 := vkAlg_bv64_idx32_k (k := 1879#64) (c := BitVec.ofNat 64 (32 * 1879))
    sym => fsteps_nogrp; ftactic =>
    (try dsimp only); rw [hIB3, hI1710]
    apply vk_vsf_wp_init4_poly2 (hdrPtr := bivsPtr + 96#64)
      (bufPtr := numsPtr + BitVec.ofNat 64 (32 * 1710)) (su := 13) (Nat.le_refl _)
      (fperm% hCarveH.val)
    intro m1 hm1
    have hScr1 := vkAlgScratchHdrRoAt_lift (fperm% hm1 : (_ ⋆ Eq mHdr) m1) hScrH
    have hm1H : VkAlgHide _ := ⟨hm1⟩; clear hm1 hCarveH
    apply vkAlg_wp_load64 hScr1.2.2.2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
    (try dsimp only); rw [hIB4, hI1879]
    apply vk_vsf_wp_init4_poly2 (hdrPtr := bivsPtr + 128#64)
      (bufPtr := numsPtr + BitVec.ofNat 64 (32 * 1879)) (su := 13) (Nat.le_refl _)
      (fperm% hm1H.val)
    intro m2 hm2
    clear hm1H hScr1
    -- Call v_squarefree(arena, f, fsf, scr)
    apply vk_vsf_call_sqf_chk hSqf (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
      (outCPtr := numsPtr + BitVec.ofNat 64 (32 * 1710)) (numsPtr := numsPtr) (polysPtr := polysPtr)
      (bivsPtr := bivsPtr) (ratsPtr := ratsPtr) (outSu := 13) hWf hGridIn (fperm% hm2)
      (fun mF hmF =>
        ⟨vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hFRoR,
         vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mHdr) mF) hScrH⟩)
      (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
        have hFsfW := vkAlgPoly2BufSlot_to_words (fperm% hmE :
          (VkAlgPoly2BufSlot (bivsPtr + 96#64) _ 13 ⋆ _) mE)
        have hDfvW := vkAlgPoly2BufSlot_to_words (fperm% hFsfW :
          (VkAlgPoly2BufSlot (bivsPtr + 128#64) _ 13 ⋆ _) mE)
        exact hQ rcE stE mE hRcE hWfE hExtE (fun h => absurd h hNeE)
          (fun _ => hClose (fperm% hDfvW)))
    intro st1 lu1 lv1 gFsf m3 hWf1 hExt1 hSqfRel1 hm3
    obtain ⟨mFsf, hFsfM3, hGFsfIn, hFsfRo, hm3Fr⟩ := vk_vsf_poly2_grid_freeze (fperm% hm3 :
      (VkAlgPoly2BufGridAt (bivsPtr + 96#64) (numsPtr + BitVec.ofNat 64 (32 * 1710)) 13
        st1 lu1 lv1 gFsf ⋆ _) m3)
    have hFsfRo3 := vkAlgPoly2RoAt_lift (fperm% hm3Fr : (_ ⋆ Eq mFsf) m3) hFsfRo
    rcases hFsfRo3 with ⟨_, hLu1Le, _, hLv1Le, hGFsfLen, _, _, hLdFsfLv, _, _⟩
    have hm3H : VkAlgHide _ := ⟨hm3⟩; have hm3FrH : VkAlgHide _ := ⟨hm3Fr⟩
    clear hm3 hm3Fr
    sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 hLdFsfLv; sym =>
      fsteps_nogrp
      · ftactic =>
        have hLv1Le1 : lv1 ≤ 1 := by
          have hMaxB : vkAlgMaxBivLen = 13 := rfl
          have := vkAlg_bv64_ofNat_toNat (n := lv1) (by omega)
          have : (1 : BitVec 64).toNat = 1 := rfl; omega
        obtain ⟨ok0, hmZ⟩ := vk_vsf_poly1_zero_ok (st := st1) (fperm% hm3H.val)
        apply vkAlg_wp_store64_imm ok0
        have hFsfW := vkAlgPoly2BufGridAt_to_words (fperm% hmZ :
          (VkAlgPoly2BufGridAt (bivsPtr + 96#64) _ 13 st1 lu1 lv1 gFsf ⋆ _) _)
        have hDfvW := vkAlgPoly2BufSlot_to_words (fperm% hFsfW :
          (VkAlgPoly2BufSlot (bivsPtr + 128#64) _ 13 ⋆ _) _)
        exact hQ 1#64 st1 _ vkAlg_statusOk_1 hWf1 hExt1
          (fun _ => ⟨[], ⟨vkAlgGridToPoly2 st1.limbs lu1 lv1 13 gFsf, lu1, lv1,
            vkAlgGridToPoly2_length .., hSqfRel1, fun _ => rfl, fun h => by omega⟩,
            hClose (fperm% hDfvW)⟩)
          (fun h => absurd rfl h)
      ftactic =>
      have hLv1Ge2 : 2 ≤ lv1 := by
        have hMaxB : vkAlgMaxBivLen = 13 := rfl
        have := vkAlg_bv64_ofNat_toNat (n := lv1) (by omega)
        have : (1 : BitVec 64).toNat = 1 := rfl; omega
      -- Call deriv_uv(arena, fsf, 1, dfv)
      have hSp16 := vkAlgArenaPrefixAt_split (k1 := 12) (k2 := 4)
        (fperm% hm3FrH.val : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st1 16 ⋆ _) m3)
      rw [show BitVec.ofNat 64 (32 * 12) = 384#64 from rfl, show 4 * 4 = 16 by decide] at hSp16
      clear hm3H hm3FrH
      apply vk_vsf_call_deriv_chk hDeriv (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
        (outCPtr := numsPtr + BitVec.ofNat 64 (32 * 1879)) (outSu := 13) hWf1 hGFsfIn
        (fperm% hSp16) (fun mF hmF => vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mFsf) mF) hFsfRo)
        (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
          have hUnf := vkAlg_sep_eq_to_pred hFsfM3 (fperm% hmE : (_ ⋆ Eq mFsf) mE)
          have h16 := vkAlgArenaPrefixAt_join (k1 := 12) (k2 := 4)
            (by rw [show BitVec.ofNat 64 (32 * 12) = 384#64 from rfl, show 4 * 4 = 16 by decide]
                exact fperm% hUnf)
          have hFsfW := vkAlgPoly2BufGridAt_to_words (fperm% h16 :
            (VkAlgPoly2BufGridAt (bivsPtr + 96#64) _ 13 st1 lu1 lv1 gFsf ⋆ _) mE)
          have hDfvW := vkAlgPoly2BufSlot_to_words (fperm% hFsfW :
            (VkAlgPoly2BufSlot (bivsPtr + 128#64) _ 13 ⋆ _) mE)
          exact hQ rcE stE mE hRcE hWfE (vkAlgArenaExtends_trans hExt1 hExtE)
            (fun h => absurd h hNeE) (fun _ => hClose (fperm% hDfvW)))
      intro st2 lu2 lv2 gDfv m4 hWf2 hExt2 hZero2 hAx2 hm4
      have ⟨hDf2Eq, hLv2Eq⟩ := hAx2 rfl
      have hExt02 := vkAlgArenaExtends_trans hExt1 hExt2
      have h16_4 := vkAlgArenaPrefixAt_join (k1 := 12) (k2 := 4)
        (by rw [show BitVec.ofNat 64 (32 * 12) = 384#64 from rfl, show 4 * 4 = 16 by decide]
            exact fperm% hm4)
      obtain ⟨mDfv, hDfvM4, hGDfvIn, hDfvRo, hm4Fr⟩ := vk_vsf_poly2_grid_freeze (fperm% h16_4 :
        (VkAlgPoly2BufGridAt (bivsPtr + 128#64) (numsPtr + BitVec.ofNat 64 (32 * 1879)) 13
          st2 lu2 lv2 gDfv ⋆ _) m4)
      -- Carve nums[462..1202] from nums[0..1709] and polys[14..15] from polys[0..21]
      have hCN := vkAlgWordSlots_carve (base := numsPtr) (n := 4 * 1710) (4 * 462) (4 * 741)
        (by decide) (fperm% hm4Fr : (VkAlgWordSlots numsPtr (4 * 1710) ⋆ _) m4)
      rw [show 8 * (4 * 462) = 32 * 462 by decide] at hCN
      have hCP := vkAlgWordSlots_carve (base := polysPtr) (n := 4 * 22) (4 * 14) (4 * 2)
        (by decide) (fperm% hCN : (VkAlgWordSlots polysPtr (4 * 22) ⋆ _) m4)
      rw [show 8 * (4 * 14) = 32 * 14 by decide] at hCP
      have hGFsf2 := vkAlgPoly2GridInArena_extends hWf1 hWf2 hExt2 hGFsfIn
      clear hm4 h16_4 hm4Fr hCN
      sym => fsteps_nogrp; ftactic =>
      -- Tail call: return resultant_v(arena, fsf, dfv, out_disc, scr)
      by_cases hNullR : arenaPtr = 0#64 ∨ bivsPtr + 96#64 = 0#64 ∨ bivsPtr + 128#64 = 0#64 ∨
          outPtr = 0#64 ∨ scrPtr = 0#64
      · apply wp_call_of_spec; apply hRes
        dsimp only [vals, Arg.val, brepVkAlgPoly2ResultantVSpec]
        left; refine ⟨hNullR, ?_⟩
        have hUP := vkAlgWordSlots_uncarve (base := polysPtr) (n := 4 * 22) (4 * 14) (4 * 2)
          (by decide) (by rw [show 8 * (4 * 14) = 32 * 14 by decide]; exact fperm% hCP)
        have hUN := vkAlgWordSlots_uncarve (base := numsPtr) (n := 4 * 1710) (4 * 462) (4 * 741)
          (by decide) (by rw [show 8 * (4 * 462) = 32 * 462 by decide]; exact fperm% hUP)
        have hU1 := vkAlg_sep_eq_to_pred hFsfM3 (fperm% hUN : (_ ⋆ Eq mFsf) m4)
        have hU2 := vkAlg_sep_eq_to_pred hDfvM4 (fperm% hU1 : (_ ⋆ Eq mDfv) m4)
        have hFsfW := vkAlgPoly2BufGridAt_to_words (fperm% hU2 :
          (VkAlgPoly2BufGridAt (bivsPtr + 96#64) _ 13 st1 lu1 lv1 gFsf ⋆ _) m4)
        have hDfvW := vkAlgPoly2BufGridAt_to_words (fperm% hFsfW :
          (VkAlgPoly2BufGridAt (bivsPtr + 128#64) _ 13 st2 lu2 lv2 gDfv ⋆ _) m4)
        exact hQ 3#64 st2 m4 vkAlg_statusOk_3 hWf2 hExt02 (fun h => absurd h (by decide))
          (fun _ => hClose (fperm% hDfvW))
      · have hB3Ne : bivsPtr + 96#64 ≠ 0#64 := fun h => hNullR (Or.inr (Or.inl h))
        have hB4Ne : bivsPtr + 128#64 ≠ 0#64 := fun h => hNullR (Or.inr (Or.inr (Or.inl h)))
        apply wp_call_of_spec; apply hRes
        dsimp only [vals, Arg.val, brepVkAlgPoly2ResultantVSpec]
        right; refine ⟨hAP, hB3Ne, hB4Ne, hOP, hSP, limbsPtr, tmpPtr, outCPtr, numsPtr, polysPtr,
          bivsPtr, ratsPtr, nCap, pCap, bCap, rCap, outCap, lu1, lv1, 13, lu2, lv2, 13, st2, gFsf,
          gDfv, _, hGFsf2, hGDfvIn, fperm% hCP, fun mF hmF =>
            ⟨vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mFsf) mF) hFsfRo,
             vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mDfv) mF) hDfvRo,
             vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mHdr) mF) hScrH⟩, ?_⟩
        intro rc3 st3 m5 hRc3 hWf3 hExt3 h3Ok h3Err
        have hWrap : ∀ {P : Mem 64 → Prop},
            (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st3 16 ⋆ P ⋆
             VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 462)) (4 * 741) ⋆
             VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 14)) (4 * 2) ⋆
             VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆
             VkAlgWordSlots polysPtr (4 * 14) ⋆
             VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (8 * (4 * 14 + 4 * 2)))
               (4 * 22 - (4 * 14 + 4 * 2)) ⋆
             VkAlgWordSlots numsPtr (4 * 462) ⋆
             VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * 462 + 4 * 741)))
               (4 * 1710 - (4 * 462 + 4 * 741)) ⋆
             Eq mDfv ⋆ Eq mFsf ⋆
             VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2048)) (4 * 507) ⋆
             VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
             VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2687)) (4 * (nCap - 2687)) ⋆
             VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 22)) (4 * (pCap - 22)) ⋆
             VkAlgWordSlots bivsPtr (4 * 2) ⋆ VkAlgWordSlots (bivsPtr + 64#64) 4 ⋆
             VkAlgWordSlots (bivsPtr + 160#64) (4 * (bCap - 5)) ⋆
             VkAlgWordSlots ratsPtr 8 ⋆
             VkAlgWordSlots (ratsPtr + 128#64) (8 * (rCap - 2)) ⋆ Eq mHdr ⋆ Eq mR) m5 →
            (VkAlgArenaAt arenaPtr st3 ⋆ P ⋆ VkAlgScratchAt scrPtr ⋆ R) m5 := fun hm5 => by
          have hUP := vkAlgWordSlots_uncarve (base := polysPtr) (n := 4 * 22) (4 * 14) (4 * 2)
            (by decide) (by rw [show 8 * (4 * 14) = 32 * 14 by decide]; exact fperm% hm5)
          have hUN := vkAlgWordSlots_uncarve (base := numsPtr) (n := 4 * 1710) (4 * 462) (4 * 741)
            (by decide) (by rw [show 8 * (4 * 462) = 32 * 462 by decide]; exact fperm% hUP)
          have hU1 := vkAlg_sep_eq_to_pred hFsfM3 (fperm% hUN : (_ ⋆ Eq mFsf) m5)
          have hU2 := vkAlg_sep_eq_to_pred hDfvM4 (fperm% hU1 : (_ ⋆ Eq mDfv) m5)
          have hFsfW := vkAlgPoly2BufGridAt_to_words (fperm% hU2 :
            (VkAlgPoly2BufGridAt (bivsPtr + 96#64) _ 13 st1 lu1 lv1 gFsf ⋆ _) m5)
          have hDfvW := vkAlgPoly2BufGridAt_to_words (fperm% hFsfW :
            (VkAlgPoly2BufGridAt (bivsPtr + 128#64) _ 13 st2 lu2 lv2 gDfv ⋆ _) m5)
          exact hClose (fperm% hDfvW)
        have hFsfExt12 := vkAlgGridToPoly2_extends hWf1 hWf2 hExt2 hLu1Le hGFsfLen hGFsfIn
        exact hQ rc3 st3 m5 hRc3 hWf3 (vkAlgArenaExtends_trans hExt02 hExt3)
          (fun h1 => by
            obtain ⟨cs, hCsZ, hCsEq, hm5⟩ := h3Ok h1
            refine ⟨cs, ⟨vkAlgGridToPoly2 st1.limbs lu1 lv1 13 gFsf, lu1, lv1,
              vkAlgGridToPoly2_length .., hSqfRel1, fun h => by omega, fun _ => ⟨?_, ?_⟩⟩,
              hWrap (fperm% hm5)⟩
            · rintro (h0 | h0)
              · exact hCsZ (Or.inl h0)
              · exact hCsZ (Or.inr (Or.inr (Or.inr (by rw [hLv2Eq]; exact h0))))
            · intro hLu1Pos hTrimPos u
              have hLv2Pos : 0 < lv2 := by rw [hLv2Eq]; exact hTrimPos
              have hLu2Pos : 0 < lu2 := Nat.pos_of_ne_zero fun h0 => by
                have := hZero2.mp h0; omega
              rw [hCsEq hLu1Pos (by omega) hLu2Pos hLv2Pos u, hFsfExt12, ← hLv2Eq]
              exact vkAlgPoly2Eq_resultant (vkAlgPoly2Eq_refl _) hDf2Eq _ _ u)
          (fun hNe => hWrap (fperm% (h3Err hNe)))

#assert_std3 brep_vkalg_poly2_v_squarefree_wp
#assert_std3 brep_vkalg_poly2_disc_v_wp

end LeanQbe.T.Examples.BRep.Proofs
