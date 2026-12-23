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
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgPolyMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgPoly1SturmHelpers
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
# Exact Sturm Real-Root Count WP (`BRep/Proofs/VKernelAlgPoly1SturmCountWp.lean`)

FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`, `0 sorry`) WP proof
of `brep_vkalg_poly1_sturm_count_wp` (exact Sturm distinct real-root count `V(a) - V(b)`).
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

private theorem vk_sc_s0_le1_exit {arenaPtr aPtr bPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr
    oldCnt all_r : BitVec 64} {st stA st1 : VkAlgArenaState} {poly : VkAlgPoly1Model}
    {qa qb : VkAlgRatModel} {s0Cs0 : List VkAlgNumModel} {R : Mem 64 → Prop} {mR m1 : Mem 64}
    {Q : Post [i64]} {X : XPost} {Γ : Env}
    (hRm : R mR) (hWf1 : st1.Wf) (hExtA : st.Extends stA) (hExt1 : stA.Extends st1)
    (hS0In1 : ∀ c ∈ s0Cs0, VkAlgNumInArena st1 c)
    (hS0Norm1 : ∀ _ : 0 < s0Cs0.length, 0 < (s0Cs0[s0Cs0.length - 1]'(by omega)).len)
    (hS0Le1 : s0Cs0.length ≤ 1)
    (hSf0 : vkAlgPoly1IsSquarefreeOf (poly.toIntList st.limbs) (s0Cs0.map (vkAlgNumVal st1.limbs)))
    (hAllR : (all_r = 1#64 ∧ aPtr = 0#64 ∧ bPtr = 0#64) ∨
      (all_r = 0#64 ∧ aPtr ≠ 0#64 ∧ bPtr ≠ 0#64 ∧
       (qa.toRat st.limbs).Valid ∧ (qb.toRat st.limbs).Valid ∧
       vkAlgRatToReal (qa.toRat st.limbs) < vkAlgRatToReal (qb.toRat st.limbs)))
    (hm1 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st1 12 ⋆ cell64 cntOutPtr oldCnt ⋆
      VkAlgWordSlots numsPtr (4 * 264) ⋆ VkAlgWordSlots polysPtr (4 * 8) ⋆
      VkAlgPoly1BufAt (polysPtr + 256#64) (numsPtr + 8448#64) 33 st1 s0Cs0 ⋆
      VkAlgPoly1BufSlot (polysPtr + 288#64) (numsPtr + 9504#64) 33 ⋆
      VkAlgPoly1BufSlot (polysPtr + 320#64) (numsPtr + 10560#64) 33 ⋆
      VkAlgPoly1BufSlot (polysPtr + 352#64) (numsPtr + 11616#64) 33 ⋆ Eq mR) m1)
    (hQ : ∀ (rc : BitVec 64) (cnt : Nat) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → cnt < 2 ^ 64 ∧
        ((aPtr = 0#64 ∧ bPtr = 0#64) ∨ (aPtr ≠ 0#64 ∧ bPtr ≠ 0#64)) ∧
        (aPtr = 0#64 → bPtr = 0#64 → vkAlgRealRootsAll (poly.toIntList st.limbs) cnt) ∧
        (aPtr ≠ 0#64 → bPtr ≠ 0#64 →
          (qa.toRat st.limbs).Valid ∧ (qb.toRat st.limbs).Valid ∧
          vkAlgRatToReal (qa.toRat st.limbs) ≤ vkAlgRatToReal (qb.toRat st.limbs) ∧
          vkAlgRealRootsIn (poly.toIntList st.limbs)
            (vkAlgRatToReal (qa.toRat st.limbs)) (vkAlgRatToReal (qb.toRat st.limbs)) cnt) ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
         cell64 cntOutPtr (BitVec.ofNat 64 cnt) ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) m') →
      (rc ≠ 1#64 → (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆ cell64 cntOutPtr oldCnt ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) m') →
      Q (rc, ()) m') :
    wp Γ Q X (Expr.store (t := i64) (Arg.imm 0#64) (Arg.var cntOutPtr)
      (Expr.ret (Arg.imm 1#64, ()))) m1 := by
  have ⟨hRAll0, hRBnd0⟩ := vk_sc_roots_of_sf_le1 hSf0
    (vk_sc_norm_of_buf hS0In1 hS0Norm1) (by simp [hS0Le1])
  obtain ⟨okC0, hmC0⟩ := store_cell64 0#64 (fperm% hm1 : (cell64 cntOutPtr _ ⋆ _) m1)
  have s0S := vkAlgPoly1BufAt_to_slot_sep
    (fperm% hmC0 : (VkAlgPoly1BufAt (polysPtr + 256#64) _ _ _ _ ⋆ _) _)
  apply vkAlg_wp_store64_imm okC0; rw [wp_ret]
  exact hQ 1#64 0 st1 _ vkAlg_statusOk_1 hWf1 (vkAlgArenaExtends_trans hExtA hExt1)
    (fun _ => ⟨by decide, hAllR.elim (fun h => Or.inl ⟨h.2.1, h.2.2⟩)
      (fun h => Or.inr ⟨h.2.1, h.2.2.1⟩), fun _ _ => hRAll0, fun hA hB =>
      hAllR.elim (fun h => absurd h.2.1 hA) (fun h =>
        ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, hRBnd0 _ _⟩),
      fperm% (vkAlg_sep_eq_to_pred hRm (fperm% (vk_sc_close_4slots (fperm% s0S))))⟩)
    (fun h => absurd rfl h)

private theorem vk_sc_step_inv_pack {p : List Int} {all_r : BitVec 64} {aR bR : CReal}
    {chain : List (List Int)} {stL stM st4 st5 : VkAlgArenaState}
    {s0L s1L spL snL0 done1 done2 : List VkAlgNumModel}
    {la lb va vb : BitVec 64} {step : Nat}
    (hWfL : stL.Wf) (hWfM : stM.Wf) (hWf5 : st5.Wf)
    (hExtLM : stL.Extends stM) (hExtM5 : stM.Extends st5)
    (hS0InL : ∀ c ∈ s0L, VkAlgNumInArena stL c)
    (hS1InL : ∀ c ∈ s1L, VkAlgNumInArena stL c)
    (hS1InM : ∀ c ∈ s1L, VkAlgNumInArena stM c)
    (hD2In : ∀ c ∈ done2, VkAlgNumInArena st5 c)
    (hD2Norm : ∀ _ : 0 < done2.length, 0 < (done2[done2.length - 1]'(by omega)).len)
    (hChInv : VkScChainInv p all_r aR bR chain (s0L.map (vkAlgNumVal stL.limbs))
      (s1L.map (vkAlgNumVal stL.limbs)) la lb va vb step)
    (hS1NeM : s1L.map (vkAlgNumVal stL.limbs) ≠ [])
    (hRemId : ∃ c q, 0 < c ∧
      vkAlgPoly1Eq (vkAlgPoly1Scale c (s0L.map (vkAlgNumVal stM.limbs)))
        (vkAlgPoly1Add (vkAlgPoly1Mul q (s1L.map (vkAlgNumVal stM.limbs)))
          (spL.map (vkAlgNumVal st4.limbs))))
    (hSn0Val : snL0.map (vkAlgNumVal st5.limbs) =
      vkAlgPoly1PrimPart (spL.map (vkAlgNumVal st4.limbs)))
    (hSnNeg : (done2.map (vkAlgNumVal st5.limbs)) =
      vkAlgPoly1Neg (snL0.map (vkAlgNumVal st5.limbs)))
    (hD1Val : done1.map (vkAlgNumVal st5.limbs) = s1L.map (vkAlgNumVal st5.limbs)) :
    let saI := if all_r = 1#64 then
        let lcs := vkAlgIntSign (vkAlgPoly1Lc (s0L.map (vkAlgNumVal stL.limbs)))
        if (s0L.length - 1) % 2 = 1 then -lcs else lcs
      else vkAlgRealSign (vkAlgEvalPoly1Real (s0L.map (vkAlgNumVal stL.limbs)) aR)
    let sbI := if all_r = 1#64 then
        vkAlgIntSign (vkAlgPoly1Lc (s0L.map (vkAlgNumVal stL.limbs)))
      else vkAlgRealSign (vkAlgEvalPoly1Real (s0L.map (vkAlgNumVal stL.limbs)) bR)
    let saList := vk_sc_saList all_r aR chain
    let sbList := vk_sc_sbList all_r bR chain
    VkScChainInv p all_r aR bR (chain ++ [s0L.map (vkAlgNumVal stL.limbs)])
      (done1.map (vkAlgNumVal st5.limbs)) (done2.map (vkAlgNumVal st5.limbs))
      (BitVec.ofInt 64 (if saI = 0 then vk_sc_last saList else saI))
      (BitVec.ofInt 64 (if sbI = 0 then vk_sc_last sbList else sbI))
      (BitVec.ofNat 64 (vkAlgSignVar saList +
        if saI ≠ 0 ∧ vk_sc_last saList ≠ 0 ∧ vk_sc_last saList ≠ saI then 1 else 0))
      (BitVec.ofNat 64 (vkAlgSignVar sbList +
        if sbI ≠ 0 ∧ vk_sc_last sbList ≠ 0 ∧ vk_sc_last sbList ≠ sbI then 1 else 0))
      (step + 1) := by
  have hS1ExtM := vkAlgNumVal_map_extends hWfL hWfM hExtLM hS1InL
  have hS0ExtM := vkAlgNumVal_map_extends hWfL hWfM hExtLM hS0InL
  have hS1ExtL5 := vkAlgNumVal_map_extends hWfM hWf5 hExtM5 hS1InM
  obtain ⟨cR, qR, hcR, hRemEq⟩ := hRemId
  rw [hS0ExtM, hS1ExtM] at hRemEq
  have hD1Eq : done1.map (vkAlgNumVal st5.limbs) = s1L.map (vkAlgNumVal stL.limbs) := by
    rw [hD1Val, hS1ExtL5, hS1ExtM]
  dsimp only; rw [hD1Eq]
  have hLenMap : (s0L.map (vkAlgNumVal stL.limbs)).length = s0L.length := List.length_map ..
  simpa only [hLenMap] using
    vk_sc_inv_step hChInv hS1NeM (vk_sc_norm_of_buf hD2In hD2Norm) hcR hRemEq hSn0Val hSnNeg

private theorem vk_sc_sign_sa {all_r : BitVec 64} {aR : CReal} {s0 : List Int} :
    vk_sc_sign (if all_r = 1#64 then
        let lcs := vkAlgIntSign (vkAlgPoly1Lc s0)
        if (s0.length - 1) % 2 = 1 then -lcs else lcs
      else vkAlgRealSign (vkAlgEvalPoly1Real s0 aR)) := by
  split
  · split
    · rcases vk_sc_intSign_sign (vkAlgPoly1Lc s0) with h | h | h <;> simp [vk_sc_sign, h]
    · exact vk_sc_intSign_sign _
  · exact vk_sc_realSign_sign _

private theorem vk_sc_sign_sb {all_r : BitVec 64} {bR : CReal} {s0 : List Int} :
    vk_sc_sign (if all_r = 1#64 then vkAlgIntSign (vkAlgPoly1Lc s0)
      else vkAlgRealSign (vkAlgEvalPoly1Real s0 bR)) := by
  split
  · exact vk_sc_intSign_sign _
  · exact vk_sc_realSign_sign _

private theorem vk_sc_var_lt {l : List Int} {step : Nat} (hLen : l.length = step)
    (hStLe : step ≤ 64) : vkAlgSignVar l + 1 < 2 ^ 64 := by
  have := vk_sc_signVar_le_len l; omega

private abbrev VkScEndPred (arenaPtr aPtr bPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr
    oldCnt : BitVec 64) (st : VkAlgArenaState) (poly : VkAlgPoly1Model) (qa qb : VkAlgRatModel)
    (mR : Mem 64) (va vb : BitVec 64) (mEnd : Mem 64) : Prop :=
  ∃ (stE : VkAlgArenaState) (s0E s1E : List VkAlgNumModel),
    stE.Wf ∧ st.Extends stE ∧ vb.toNat ≤ va.toNat ∧
    ((aPtr = 0#64 ∧ bPtr = 0#64) ∨ (aPtr ≠ 0#64 ∧ bPtr ≠ 0#64)) ∧
    (aPtr = 0#64 → bPtr = 0#64 →
      vkAlgRealRootsAll (poly.toIntList st.limbs) (va.toNat - vb.toNat)) ∧
    (aPtr ≠ 0#64 → bPtr ≠ 0#64 →
      (qa.toRat st.limbs).Valid ∧ (qb.toRat st.limbs).Valid ∧
      vkAlgRatToReal (qa.toRat st.limbs) ≤ vkAlgRatToReal (qb.toRat st.limbs) ∧
      vkAlgRealRootsIn (poly.toIntList st.limbs)
        (vkAlgRatToReal (qa.toRat st.limbs)) (vkAlgRatToReal (qb.toRat st.limbs))
        (va.toNat - vb.toNat)) ∧
    VkScLoopHeap arenaPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr oldCnt stE s0E s1E mR mEnd

private theorem vk_sc_init_inv0 {st st1 st2 st3 : VkAlgArenaState} {poly : VkAlgPoly1Model}
    {all_r : BitVec 64} {aR bR : CReal} {s0Cs0 spCs s1Cs0 : List VkAlgNumModel}
    (hWf1 : st1.Wf) (hWf3 : st3.Wf) (hExt2 : st1.Extends st2) (hExt3 : st2.Extends st3)
    (hS0In1 : ∀ c ∈ s0Cs0, VkAlgNumInArena st1 c)
    (hS0Norm1 : ∀ _ : 0 < s0Cs0.length, 0 < (s0Cs0[s0Cs0.length - 1]'(by omega)).len)
    (hS0Ge2 : 2 ≤ s0Cs0.length)
    (hS1In3 : ∀ c ∈ s1Cs0, VkAlgNumInArena st3 c)
    (hS1Norm3 : ∀ _ : 0 < s1Cs0.length, 0 < (s1Cs0[s1Cs0.length - 1]'(by omega)).len)
    (hSf0 : vkAlgPoly1IsSquarefreeOf (poly.toIntList st.limbs) (s0Cs0.map (vkAlgNumVal st1.limbs)))
    (hSpVal : spCs.map (vkAlgNumVal st2.limbs) =
      vkAlgPoly1Deriv (s0Cs0.map (vkAlgNumVal st1.limbs)))
    (hS1Val : s1Cs0.map (vkAlgNumVal st3.limbs) =
      vkAlgPoly1PrimPart (spCs.map (vkAlgNumVal st2.limbs))) :
    VkScChainInv (poly.toIntList st.limbs) all_r aR bR []
      (s0Cs0.map (vkAlgNumVal st3.limbs)) (s1Cs0.map (vkAlgNumVal st3.limbs))
      0#64 0#64 0#64 0#64 0 := by
  have hS0Ext3 := vkAlgNumVal_map_extends hWf1 hWf3 (vkAlgArenaExtends_trans hExt2 hExt3) hS0In1
  exact vk_sc_inv_init (by rw [hS0Ext3]; exact hSf0)
    (by rw [hS0Ext3]; exact vk_sc_norm_of_buf hS0In1 hS0Norm1) (by simp [hS0Ge2])
    (by rw [hS1Val, hSpVal, ← hS0Ext3]) (vk_sc_norm_of_buf hS1In3 hS1Norm3)

public theorem brep_vkalg_poly1_sturm_count_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hRatCmp : Γ.Has "brep_vkalg_rat_cmp" brepVkAlgRatCmpSpec)
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    (hDeriv : Γ.Has "brep_vkalg_poly1_deriv" brepVkAlgPoly1DerivSpec)
    (hPrim : Γ.Has "brep_vkalg_poly1_prim_part" brepVkAlgPoly1PrimPartSpec)
    (hPrem : Γ.Has "brep_vkalg_poly1_pseudo_rem" brepVkAlgPoly1PseudoRemSpec)
    (hSf : Γ.Has "brep_vkalg_poly1_squarefree" brepVkAlgPoly1SquarefreeSpec) :
    ∀ xs m Q X, brepVkAlgPoly1SturmCountSpec xs m Q X →
      Func.wp Γ brep_vkalg_poly1_sturm_count.body xs m Q X := by
  dsimp [brep_vkalg_poly1_sturm_count]
  rintro ⟨arenaPtr, pPtr, aPtr, bPtr, cntOutPtr, scrPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp brep_vkalg_poly1_sturm_count_body
  rcases hSpec with ⟨hNull, hQ3⟩ | ⟨hAP, hPP, hCP, hSP, limbsPtr, tmpPtr, numsPtr, polysPtr,
      bivsPtr, ratsPtr, nCap, pCap, bCap, rCap, st, poly, qa, qb, oldCnt, R, hPIn, hm0, hRoR, hQ⟩
  · sym => fsteps_nogrp <;> (ftactic => exact hQ3)
  have hWf := vk_sc_wf_of_prefix12 (fperm% hm0)
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ cell64 cntOutPtr oldCnt ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12)) ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ cell64 cntOutPtr oldCnt ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨hPRoR, hSRoR, hRatRoR⟩ := hRoR mR hRm
  have hSRo := vkAlgScratchHdrRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hSRoR
  have hRet5 : Q (5#64, ()) m := hQ 5#64 0 st m vkAlg_statusOk_5 hWf (vkAlgArenaExtends_refl st)
    (fun h => absurd h (by decide)) (fun _ => hm0)
  have hmHide0 : VkAlgHide _ := ⟨hmEq0⟩; clear hmEq0 hm0
  sym =>
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hSRo.2.2.2.2.2.2.2.2.2.1
  fsteps_nogrp
  · ftactic => exact hRet5
  ftactic => apply vkAlg_wp_load64 hSRo.2.2.2.2.2.2.2.2.2.2.2.1
  fsteps_nogrp
  · ftactic => exact hRet5
  ftactic =>
    apply wp_join_group (ts := [i64]) (P := fun (all_r, ()) mA =>
      ∃ stA : VkAlgArenaState, stA.Wf ∧ st.Extends stA ∧
        ((all_r = 1#64 ∧ aPtr = 0#64 ∧ bPtr = 0#64) ∨
         (all_r = 0#64 ∧ aPtr ≠ 0#64 ∧ bPtr ≠ 0#64 ∧
          (qa.toRat st.limbs).Valid ∧ (qb.toRat st.limbs).Valid ∧
          vkAlgRatToReal (qa.toRat st.limbs) < vkAlgRatToReal (qb.toRat st.limbs))) ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stA 12 ⋆ cell64 cntOutPtr oldCnt ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ Eq mR) mA)
    · rintro _Ja ⟨all_r, ⟨⟩⟩ mA ⟨stA, hWfA, hExtA, hAllR, hmA⟩
      have hAllRH : VkAlgHide _ := ⟨hAllR⟩; clear hAllR
      obtain ⟨hLdP, hLdN0, hLdN1, hLdN2, hLdN3, o00, o01, o02, o03, o10, o11, o12, o13,
        o20, o21, o22, o23, o30, o31, o32, o33, hS3⟩ := vk_sc_init4_prep hSRoR hmA
      have hS3Hide : VkAlgHide _ := ⟨hS3⟩; clear hS3 hmA
      sym =>
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdP
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdP
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdP
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdP
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdN0
      fsteps_nogrp; ftactic =>
        (try dsimp only)
        rw [vkAlg_bv64_idx32_k (k := 8#64) (c := 256#64),
          vkAlg_bv64_idx32_k (k := 9#64) (c := 288#64),
          vkAlg_bv64_idx32_k (k := 10#64) (c := 320#64),
          vkAlg_bv64_idx32_k (k := 11#64) (c := 352#64),
          vkAlg_bv64_idx32_k (k := 264#64) (c := 8448#64)]
        apply vkAlg_wp_store64 o00
      fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o01
      fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o02
      fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o03
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdN1
      fsteps_nogrp; ftactic =>
        (try dsimp only); rw [vkAlg_bv64_idx32_k (k := 297#64) (c := 9504#64)]
        apply vkAlg_wp_store64 o10
      fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o11
      fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o12
      fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o13
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdN2
      fsteps_nogrp; ftactic =>
        (try dsimp only); rw [vkAlg_bv64_idx32_k (k := 330#64) (c := 10560#64)]
        apply vkAlg_wp_store64 o20
      fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o21
      fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o22
      fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o23
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdN3
      fsteps_nogrp; ftactic =>
        (try dsimp only); rw [vkAlg_bv64_idx32_k (k := 363#64) (c := 11616#64)]
        apply vkAlg_wp_store64 o30
      fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o31
      fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o32
      fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o33
      fsteps_nogrp; ftactic =>
        obtain ⟨hPInA, _⟩ := vkAlgListNumInArena_extends hWf hWfA hExtA hPIn
        apply vk_sc_call_squarefree_ret (hSf := hSf) (poly := poly) (hIn := hPInA)
        · exact fperm% hS3Hide.val
        · exact fun mF hmF =>
            ⟨vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hPRoR,
             vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSRoR⟩
        · intro rc1 st1 m1 hRc1 hNe1 hWf1 hExt1 hmE
          exact hQ rc1 0 st1 m1 hRc1 hWf1 (vkAlgArenaExtends_trans hExtA hExt1)
            (fun h => absurd h hNe1) (fun _ =>
              fperm% (vkAlg_sep_eq_to_pred hRm (fperm% (vk_sc_close_4slots (fperm% hmE)))))
        intro st1 s0Cs0 m1 hWf1 hExt1 hSf0 hm1; clear hS3Hide
        have hPExtA := vkAlgNumVal_map_extends hWf hWfA hExtA hPIn
        have hSf0H : VkAlgHide (vkAlgPoly1IsSquarefreeOf (poly.toIntList st.limbs)
            (s0Cs0.map (vkAlgNumVal st1.limbs))) :=
          ⟨by unfold VkAlgPoly1Model.toIntList at hSf0 ⊢; rwa [hPExtA] at hSf0⟩
        have hm1Hide : VkAlgHide _ := ⟨hm1⟩; clear hm1 hSf0
        obtain ⟨hS0Le1, _, hS0In1, hS0Norm1, _, hLdS0Len1, _, _⟩ := vk_sc_poly1BufAt_ro
          (fperm% hm1Hide.val : (VkAlgPoly1BufAt (polysPtr + 256#64) _ _ _ _ ⋆ _) m1)
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdS0Len1
      fsteps_nogrp
      · ftactic =>
          have hS0Le1' : s0Cs0.length ≤ 1 := by
            have hM := Nat.mod_eq_of_lt (a := s0Cs0.length) (b := 2 ^ 64) (by omega)
            have : (1 : BitVec 64).toNat = 1 := rfl; omega
          exact vk_sc_s0_le1_exit hRm hWf1 hExtA hExt1 hS0In1 hS0Norm1 hS0Le1'
            hSf0H.val hAllRH.val (fperm% hm1Hide.val) hQ
      ftactic =>
        have hS0Ge2 : 2 ≤ s0Cs0.length := by
          have hM := Nat.mod_eq_of_lt (a := s0Cs0.length) (b := 2 ^ 64) (by omega)
          have : (1 : BitVec 64).toNat = 1 := rfl; omega
        apply vk_sc_call_deriv_buf_ret (hDeriv := hDeriv)
        · exact fperm% hm1Hide.val
        · intro rc2 st2 m2 hRc2 hNe2 hWf2 hExt2 hmE
          exact hQ rc2 0 st2 m2 hRc2 hWf2
            (vkAlgArenaExtends_trans (vkAlgArenaExtends_trans hExtA hExt1) hExt2)
            (fun h => absurd h hNe2) (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm%
              (vk_sc_close_4slots (fperm% (vkAlgPoly1BufAt_to_slot_sep (fperm% hmE :
                (VkAlgPoly1BufAt (polysPtr + 256#64) _ _ _ _ ⋆ _) m2)))))))
        intro st2 spCs m2 hWf2 hExt2 hSpVal hm2; clear hm1Hide
        have hSpValH : VkAlgHide _ := ⟨hSpVal⟩; have hm2Hide : VkAlgHide _ := ⟨hm2⟩
        clear hm2 hSpVal
      fsteps_nogrp; ftactic =>
        apply vk_sc_call_prim_part_buf_ret (hPrim := hPrim)
        · exact fperm% hm2Hide.val
        · intro rc3 st3 m3 hRc3 hNe3 hWf3 hExt3 hmE
          have sPS := vkAlgPoly1BufAt_to_slot_sep (fperm% (vkAlgPoly1BufAt_to_slot_sep
            (fperm% hmE : (VkAlgPoly1BufAt (polysPtr + 256#64) _ _ _ _ ⋆ _) m3)) :
            (VkAlgPoly1BufAt (polysPtr + 352#64) _ _ _ _ ⋆ _) m3)
          exact hQ rc3 0 st3 m3 hRc3 hWf3
            (vkAlgArenaExtends_trans (vkAlgArenaExtends_trans
              (vkAlgArenaExtends_trans hExtA hExt1) hExt2) hExt3)
            (fun h => absurd h hNe3) (fun _ =>
              fperm% (vkAlg_sep_eq_to_pred hRm (fperm% (vk_sc_close_4slots (fperm% sPS)))))
        intro st3 s1Cs0 m3 hWf3 hExt3 hS1Val hm3; clear hm2Hide
        have sPS := vkAlgPoly1BufAt_to_slot_sep
          (fperm% hm3 : (VkAlgPoly1BufAt (polysPtr + 352#64) _ _ _ _ ⋆ _) m3)
        have hm3S0 := vkAlgPoly1BufAt_extends hWf2 hWf3 hExt3
          (fperm% sPS : (VkAlgPoly1BufAt (polysPtr + 256#64) _ _ _ _ ⋆ _) m3)
        have hExt03 := vkAlgArenaExtends_trans (vkAlgArenaExtends_trans
          (vkAlgArenaExtends_trans hExtA hExt1) hExt2) hExt3
        have hm3H : VkScLoopHeap arenaPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr oldCnt
            st3 s0Cs0 s1Cs0 mR m3 := by unfold VkScLoopHeap; exact fperm% hm3S0
        obtain ⟨_, _, hS1In3, hS1Norm3, _, _, _, _⟩ := vk_sc_poly1BufAt_ro
          (fperm% hm3S0 : (VkAlgPoly1BufAt (polysPtr + 288#64) _ _ _ _ ⋆ _) m3)
        have hInv0H : VkAlgHide _ := ⟨vk_sc_init_inv0 (all_r := all_r)
          (aR := vkAlgRatToReal (qa.toRat st.limbs)) (bR := vkAlgRatToReal (qb.toRat st.limbs))
          hWf1 hWf3 hExt2 hExt3 hS0In1 hS0Norm1 hS0Ge2 hS1In3 hS1Norm3 hSf0H.val hSpValH.val
          hS1Val⟩
        have hm3Hide : VkAlgHide _ := ⟨hm3H⟩; clear hm3 sPS hm3S0 hm3H hS1Val
      fsteps_nogrp; ftactic =>
        apply wp_join_group (ts := [i64, i64, i64, i64, i64, i64])
          (P := fun (_rc, _la, _lb, va, vb, _step, ()) mEnd =>
            VkScEndPred arenaPtr aPtr bPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr oldCnt
              st poly qa qb mR va vb mEnd)
        · rintro _Jb ⟨_rc, _la, _lb, va, vb, _step, ⟨⟩⟩ mEnd
            ⟨stE, s0E, s1E, hWfE, hExtE, hVbLe, hPtrs, hAll, hBnd, hmE⟩
          exact vk_sc_exit_cnt_wp hWfE hExtE hVbLe hPtrs hAll hBnd
            (vk_sc_loop_heap_close hRm hmE) hQ
        intro Jb hJb
        floop_inv
          (inv := fun (_rc, la, lb, va, vb, step, ()) ml => step.toNat ≤ 64 ∧
            ∃ (stL : VkAlgArenaState) (s0L s1L : List VkAlgNumModel) (chain : List (List Int)),
              stL.Wf ∧ st.Extends stL ∧
              VkScChainInv (poly.toIntList st.limbs) all_r
                (vkAlgRatToReal (qa.toRat st.limbs)) (vkAlgRatToReal (qb.toRat st.limbs))
                chain (s0L.map (vkAlgNumVal stL.limbs)) (s1L.map (vkAlgNumVal stL.limbs))
                la lb va vb step.toNat ∧
              VkScLoopHeap arenaPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr oldCnt
                stL s0L s1L mR ml)
          (μ := fun (_, _, _, _, _, step, ()) => 64 - step.toNat)
        · fjump; exact ⟨Nat.zero_le _, st3, s0Cs0, s1Cs0, [], hWf3, hExt03, hInv0H.val, hm3Hide.val⟩
        rename_i ml ihL hStLe stL s0L s1L chain hWfL hExtL hChInv hmL
        have hmLHide : VkAlgHide _ := ⟨hmL⟩; have hChInvH : VkAlgHide _ := ⟨hChInv⟩
        clear hmL hChInv
        have hmLU := hmLHide.val; unfold VkScLoopHeap at hmLU
        obtain ⟨hS0Le, _, hS0InL, _, hLdS0C, hLdS0Len, hS0Arr, _⟩ := vk_sc_poly1BufAt_ro
          (fperm% hmLU : (VkAlgPoly1BufAt (polysPtr + 256#64) _ _ _ _ ⋆ _) ml)
        obtain ⟨_, _, hS1InL, _, _, _, _, _⟩ := vk_sc_poly1BufAt_ro
          (fperm% hmLU : (VkAlgPoly1BufAt (polysPtr + 288#64) _ _ _ _ ⋆ _) ml)
        clear hmLU; apply vkAlg_wp_load64 hLdS0Len
      fsteps_nogrp
      · ftactic =>
          exact hQ 2#64 0 stL ml vkAlg_statusOk_2 hWfL hExtL (fun h => absurd h (by decide))
            (fun _ => vk_sc_loop_heap_close hRm hmLHide.val)
      · ftactic =>
          rename_i saPtr _bsA _hAlA _hBsA _mAllA _hAllA doneA hDoneA mSa hEqSa
            sbPtr _bsB _hAlB _hBsB _mAllB _hAllB doneB hDoneB mSb hEqSb
          have hS0Pos : 0 < s0L.length := by
            have : (0 : BitVec 64).toNat = 0 := rfl
            have hM := Nat.mod_eq_of_lt (a := s0L.length) (b := 2 ^ 64) (by omega); omega
          have hStLt : step.toNat < 64 := by
            have : BitVec.toNat (64 : BitVec 64) = 64 := rfl; omega
          have hSt1 : (step + 1).toNat = step.toNat + 1 := by
            change (step + 1#64).toNat = _; exact vkAlg_bv64_add1_toNat (x := step) (by omega)
          have hmSa := vk_sc_stack8_of_eq_bytes0 hmLHide.val hEqSa
          have hmSb := vk_sc_stack8_of_eq_bytes0 hmSa hEqSb
          clear hEqSa hEqSb _hAllA _hAllB
          have hExitRet : ∀ {rcE : BitVec 64} {stE : VkAlgArenaState} {saV sbV : BitVec 64}
              {s0E s1E : List VkAlgNumModel} {mE : Mem 64},
              vkAlgStatusOk rcE → rcE ≠ 1#64 → stE.Wf → st.Extends stE →
              (cell64 sbPtr sbV ⋆ cell64 saPtr saV ⋆
               VkScLoopHeap arenaPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr oldCnt
                 stE s0E s1E mR) mE →
              ∃ m1, (Eq m1 ⋆ region sbPtr 8) mE ∧ ∃ m2, (Eq m2 ⋆ region saPtr 8) m1 ∧
                Q (rcE, ()) m2 := fun {rcE stE _ _ _ _ _} hRcE hNeE hWfE hExtE hmE =>
            vk_sc_stack8_exit (fperm% hmE : (cell64 sbPtr _ ⋆ _) _) fun m1 hm1 =>
              vk_sc_stack8_exit (fperm% hm1 : (cell64 saPtr _ ⋆ _) _) fun m2 hm2 =>
                hQ rcE 0 stE m2 hRcE hWfE hExtE (fun h => absurd h hNeE)
                  (fun _ => vk_sc_loop_heap_close hRm hm2)
          have hmSbHide : VkAlgHide _ := ⟨hmSb⟩; clear hmSb hmSa hmLHide
          let saI := if all_r = 1#64 then
              let lcs := vkAlgIntSign (vkAlgPoly1Lc (s0L.map (vkAlgNumVal stL.limbs)))
              if (s0L.length - 1) % 2 = 1 then -lcs else lcs
            else vkAlgRealSign (vkAlgEvalPoly1Real (s0L.map (vkAlgNumVal stL.limbs))
              (vkAlgRatToReal (qa.toRat st.limbs)))
          let sbI := if all_r = 1#64 then
              vkAlgIntSign (vkAlgPoly1Lc (s0L.map (vkAlgNumVal stL.limbs)))
            else vkAlgRealSign (vkAlgEvalPoly1Real (s0L.map (vkAlgNumVal stL.limbs))
              (vkAlgRatToReal (qb.toRat st.limbs)))
          sym =>
          ftactic =>
            apply wp_join_group (ts := [i64]) (P := fun (_rcM, ()) mM =>
              ∃ stM : VkAlgArenaState, stM.Wf ∧ stL.Extends stM ∧
                (cell64 sbPtr (BitVec.ofInt 64 sbI) ⋆ cell64 saPtr (BitVec.ofInt 64 saI) ⋆
                 VkScLoopHeap arenaPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr oldCnt
                   stM s0L s1L mR) mM)
            · rintro _Jm ⟨_rcM, ⟨⟩⟩ mM ⟨stM, hWfM, hExtM, hmM⟩
              have hmMHide : VkAlgHide _ := ⟨hmM⟩; clear hmM
              have hLdSa : loadVal mM i64 saPtr = some (BitVec.ofInt 64 saI) :=
                loadVal_cell64 (fperm% hmMHide.val : (cell64 saPtr _ ⋆ _) mM)
              have hLdSb : loadVal mM i64 sbPtr = some (BitVec.ofInt 64 sbI) :=
                loadVal_cell64 (fperm% hmMHide.val : (cell64 sbPtr _ ⋆ _) mM)
              have hExt0M := vkAlgArenaExtends_trans hExtL hExtM
              let saList := vk_sc_saList all_r (vkAlgRatToReal (qa.toRat st.limbs)) chain
              let sbList := vk_sc_sbList all_r (vkAlgRatToReal (qb.toRat st.limbs)) chain
              let laN := BitVec.ofInt 64 (if saI = 0 then vk_sc_last saList else saI)
              let vaN := BitVec.ofNat 64 (vkAlgSignVar saList +
                if saI ≠ 0 ∧ vk_sc_last saList ≠ 0 ∧ vk_sc_last saList ≠ saI then 1 else 0)
              let lbN := BitVec.ofInt 64 (if sbI = 0 then vk_sc_last sbList else sbI)
              let vbN := BitVec.ofNat 64 (vkAlgSignVar sbList +
                if sbI ≠ 0 ∧ vk_sc_last sbList ≠ 0 ∧ vk_sc_last sbList ≠ sbI then 1 else 0)
              sym =>
              ftactic =>
                apply wp_join_group (ts := [i64, i64]) (P := fun (la', va', ()) m1 =>
                  m1 = mM ∧ la' = laN ∧ va' = vaN)
                · rintro _Jva ⟨la', va', ⟨⟩⟩ m1 ⟨rfl, rfl, rfl⟩
                  sym =>
                  ftactic =>
                    apply wp_join_group (ts := [i64, i64]) (P := fun (lb', vb', ()) m2 =>
                      m2 = m1 ∧ lb' = lbN ∧ vb' = vbN)
                    · rintro _Jvb ⟨lb', vb', ⟨⟩⟩ m2 ⟨rfl, rfl, rfl⟩
                      have hmMU := hmMHide.val; unfold VkScLoopHeap at hmMU
                      obtain ⟨_, _, _, _, _, hLdS0LenM, _, _⟩ := vk_sc_poly1BufAt_ro
                        (fperm% hmMU : (VkAlgPoly1BufAt (polysPtr + 256#64) _ _ _ _ ⋆ _) m2)
                      obtain ⟨hS1LeM, _, hS1InM, _, _, hLdS1LenM, _, _⟩ := vk_sc_poly1BufAt_ro
                        (fperm% hmMU : (VkAlgPoly1BufAt (polysPtr + 288#64) _ _ _ _ ⋆ _) m2)
                      sym =>
                      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdS0LenM
                      fsteps_nogrp
                      · ftactic =>
                          have hS0Le1 : s0L.length ≤ 1 := by
                            have hM := Nat.mod_eq_of_lt (a := s0L.length) (b := 2 ^ 64) (by omega)
                            have : (1 : BitVec 64).toNat = 1 := rfl; omega
                          obtain ⟨hVbLe, hPtrs, hAll, hBnd⟩ := vk_sc_inv_finish hStLe hChInvH.val
                            (Or.inl (by simp [hS0Le1])) hAllRH.val
                          have hLenM : (s0L.map (vkAlgNumVal stL.limbs)).length = s0L.length :=
                            List.length_map ..
                          simp only [hLenM] at hVbLe hAll hBnd
                          exact vk_sc_stack8_exit (fperm% hmMHide.val : (cell64 sbPtr _ ⋆ _) _)
                            fun m1 hm1 => by
                              sym => fsteps_nogrp; ftactic =>
                              exact vk_sc_stack8_exit (fperm% hm1 : (cell64 saPtr _ ⋆ _) _)
                                fun m2 hm2 => by
                                  sym => fsteps_nogrp; ftactic =>
                                  exact ⟨stM, s0L, s1L, hWfM, hExt0M, hVbLe, hPtrs, hAll, hBnd, hm2⟩
                      ftactic => apply vkAlg_wp_load64 hLdS1LenM
                      fsteps_nogrp
                      · ftactic =>
                          have hS1Nil : s1L = [] := List.eq_nil_of_length_eq_zero (by
                            have hEq := congrArg BitVec.toNat
                              (by assumption : BitVec.ofNat 64 s1L.length = 0#64)
                            rwa [vkAlg_bv64_ofNat_toNat (by omega)] at hEq)
                          obtain ⟨hVbLe, hPtrs, hAll, hBnd⟩ := vk_sc_inv_finish hStLe hChInvH.val
                            (Or.inr (by simp [hS1Nil])) hAllRH.val
                          have hLenM : (s0L.map (vkAlgNumVal stL.limbs)).length = s0L.length :=
                            List.length_map ..
                          simp only [hLenM] at hVbLe hAll hBnd
                          exact vk_sc_stack8_exit (fperm% hmMHide.val : (cell64 sbPtr _ ⋆ _) _)
                            fun m1 hm1 => by
                              sym => fsteps_nogrp; ftactic =>
                              exact vk_sc_stack8_exit (fperm% hm1 : (cell64 saPtr _ ⋆ _) _)
                                fun m2 hm2 => by
                                  sym => fsteps_nogrp; ftactic =>
                                  exact ⟨stM, s0L, s1L, hWfM, hExt0M, hVbLe, hPtrs, hAll, hBnd, hm2⟩
                      ftactic =>
                        have hS1NeM : s1L.map (vkAlgNumVal stL.limbs) ≠ [] := by
                          intro h0; have hL0 := congrArg List.length h0
                          simp only [List.length_map, List.length_nil] at hL0
                          exact (by assumption : BitVec.ofNat 64 s1L.length ≠ 0#64)
                            (by rw [hL0])
                        have hSpN := vkAlgWordSlots_split_sep (n := 4 * 264) (4 * 33) (by decide)
                          (fperm% hmMU : (VkAlgWordSlots numsPtr (4 * 264) ⋆ _) m2)
                        clear hmMU hmMHide
                        apply vk_sc_call_pseudo_rem_buf_ret (hPrem := hPrem) (numsPtr := numsPtr)
                        · exact fperm% hSpN
                        · exact fun mF hmF =>
                            vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSRoR
                        · intro rc4 st4 m4 hRc4 hNe4 hWf4 hExt4 hmE
                          have hJn := vkAlgWordSlots_join_sep (base := numsPtr) (n := 4 * 264)
                            (4 * 33) (by decide) (fperm% hmE)
                          exact hExitRet hRc4 hNe4 hWf4 (vkAlgArenaExtends_trans hExt0M hExt4)
                            (by unfold VkScLoopHeap; exact fperm% hJn)
                        intro st4 spL m4 hWf4 hExt4 hRemId hm4
                        have hRemIdH : VkAlgHide _ := ⟨hRemId⟩; clear hRemId
                        have hJn := vkAlgWordSlots_join_sep (base := numsPtr) (n := 4 * 264)
                          (4 * 33) (by decide) (fperm% hm4)
                        have hm4Hide : VkAlgHide _ := ⟨hJn⟩; clear hm4 hJn
                      fsteps_nogrp; ftactic =>
                        apply vk_sc_call_prim_part_buf_ret (hPrim := hPrim)
                        · exact fperm% hm4Hide.val
                        · intro rc5 st5 m5 hRc5 hNe5 hWf5 hExt5 hmE
                          have sPS := vkAlgPoly1BufAt_to_slot_sep (fperm% hmE :
                            (VkAlgPoly1BufAt (polysPtr + 352#64) _ _ _ _ ⋆ _) m5)
                          have hm50 := vkAlgPoly1BufAt_extends hWf4 hWf5 hExt5
                            (fperm% sPS : (VkAlgPoly1BufAt (polysPtr + 256#64) _ _ _ _ ⋆ _) m5)
                          have hm51 := vkAlgPoly1BufAt_extends hWf4 hWf5 hExt5
                            (fperm% hm50 : (VkAlgPoly1BufAt (polysPtr + 288#64) _ _ _ _ ⋆ _) m5)
                          exact hExitRet hRc5 hNe5 hWf5
                            (vkAlgArenaExtends_trans (vkAlgArenaExtends_trans hExt0M hExt4) hExt5)
                            (by unfold VkScLoopHeap; exact fperm% hm51)
                        intro st5 snL0 m5 hWf5 hExt5 hSn0Val hm5; clear hm4Hide
                        have hSn0ValH : VkAlgHide _ := ⟨hSn0Val⟩; clear hSn0Val
                        have sPS := vkAlgPoly1BufAt_to_slot_sep (fperm% hm5 :
                          (VkAlgPoly1BufAt (polysPtr + 352#64) _ _ _ _ ⋆ _) m5)
                        have hm50 := vkAlgPoly1BufAt_extends hWf4 hWf5 hExt5
                          (fperm% sPS : (VkAlgPoly1BufAt (polysPtr + 256#64) _ _ _ _ ⋆ _) m5)
                        have hm51 := vkAlgPoly1BufAt_extends hWf4 hWf5 hExt5
                          (fperm% hm50 : (VkAlgPoly1BufAt (polysPtr + 288#64) _ _ _ _ ⋆ _) m5)
                        have hExt05 := vkAlgArenaExtends_trans
                          (vkAlgArenaExtends_trans hExt0M hExt4) hExt5
                        have hm5Hide : VkAlgHide _ := ⟨hm51⟩; clear hm5 sPS hm50 hm51
                      fsteps_nogrp; ftactic =>
                        apply vk_sc_neg_loop_wp
                        · exact fperm% hm5Hide.val
                        intro snL mlN hSnNeg hmN
                        have hSnNegH : VkAlgHide _ := ⟨hSnNeg⟩; clear hSnNeg
                        have s0S := vkAlgPoly1BufAt_to_slot_sep
                          (fperm% hmN : (VkAlgPoly1BufAt (polysPtr + 256#64) _ _ _ _ ⋆ _) mlN)
                        apply vk_sc_copy_buf_loop_wp hCopy
                        · exact fperm% s0S
                        intro done1 mlC1 hD1Full hD1Val hLdS1L ok0L hmC1
                        have hD1ValH : VkAlgHide _ := ⟨hD1Val⟩; clear hD1Val
                        have s1S := vkAlgPoly1BufAt_to_slot_sep
                          (fperm% hmC1 : (VkAlgPoly1BufAt (polysPtr + 288#64) _ _ _ _ ⋆ _) _)
                        have s1SHide : VkAlgHide _ := ⟨s1S⟩; clear hmC1 s1S
                        sym =>
                        fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdS1L
                        fsteps_nogrp; ftactic => rw [← hD1Full]; apply vkAlg_wp_store64 ok0L
                        fsteps_nogrp; ftactic =>
                          apply vk_sc_copy_buf_loop_wp hCopy
                          · exact fperm% s1SHide.val
                          intro done2 mlC2 hD2Full hD2Val hLdSnL ok1L hmC2
                          have hD2ValH : VkAlgHide _ := ⟨hD2Val⟩; clear hD2Val
                          have snS := vkAlgPoly1BufAt_to_slot_sep
                            (fperm% hmC2 : (VkAlgPoly1BufAt (polysPtr + 320#64) _ _ _ _ ⋆ _) _)
                          have snSHide : VkAlgHide _ := ⟨snS⟩; clear hmC2 snS hm5Hide s1SHide
                        fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdSnL
                        fsteps_nogrp; ftactic => rw [← hD2Full]; apply vkAlg_wp_store64 ok1L
                        fsteps_nogrp; ftactic =>
                          exact vk_sc_stack8_exit (fperm% snSHide.val : (cell64 sbPtr _ ⋆ _) _)
                            fun m1 hm1 => by
                              sym => fsteps_nogrp; ftactic =>
                              exact vk_sc_stack8_exit (fperm% hm1 : (cell64 saPtr _ ⋆ _) _)
                                fun m2 hm2 => by
                                  sym =>
                                  fsteps_nogrp
                                  · ftactic => rw [hSt1]; omega
                                  · ftactic =>
                                    obtain ⟨_, _, hD2In, hD2Norm, _, _, _, _⟩ := vk_sc_poly1BufAt_ro
                                      (fperm% hm2 :
                                        (VkAlgPoly1BufAt (polysPtr + 288#64) _ _ _ _ ⋆ _) m2)
                                    have hInvN := vk_sc_step_inv_pack hWfL hWfM hWf5 hExtM
                                      (vkAlgArenaExtends_trans hExt4 hExt5) hS0InL hS1InL hS1InM
                                      hD2In hD2Norm hChInvH.val hS1NeM hRemIdH.val hSn0ValH.val
                                      (hD2ValH.val.trans hSnNegH.val) hD1ValH.val
                                    exact ⟨by rw [hSt1]; omega, st5, done1, done2,
                                      chain ++ [s0L.map (vkAlgNumVal stL.limbs)], hWf5, hExt05,
                                      by rw [hSt1]; exact hInvN,
                                      by unfold VkScLoopHeap; exact fperm% hm2⟩
                    intro Jvb hJvb
                    rw [hChInvH.val.2.2.2.2.2.2.1, hChInvH.val.2.2.2.2.2.2.2.2]
                    exact vk_sc_sign_var_wp vk_sc_sign_sb
                      (vk_sc_last_sign sbList (vk_sc_sbList_sign _ _ _))
                      (vk_sc_var_lt (by unfold vk_sc_sbList; split <;> simp [hChInvH.val.1])
                        hStLe) hLdSb (hJvb _ m1 ⟨rfl, rfl, rfl⟩)
                intro Jva hJva
                rw [hChInvH.val.2.2.2.2.2.1, hChInvH.val.2.2.2.2.2.2.2.1]
                exact vk_sc_sign_var_wp (by simpa [saI] using (vk_sc_sign_sa
                    (all_r := all_r) (aR := vkAlgRatToReal (qa.toRat st.limbs))
                    (s0 := s0L.map (vkAlgNumVal stL.limbs))))
                  (vk_sc_last_sign saList (vk_sc_saList_sign _ _ _))
                  (vk_sc_var_lt (by unfold vk_sc_saList; split <;> simp [hChInvH.val.1])
                    hStLe) hLdSa (hJva _ mM ⟨rfl, rfl, rfl⟩)
            intro Jm hJm
          fsteps_nogrp
          · ftactic =>
              have hEq1 : all_r = 1#64 := by assumption
              exact vk_sc_all_r_inf_wp hS0Pos (fperm% hmSbHide.val) (fun mM hmM =>
                hJm _ mM ⟨stL, hWfL, vkAlgArenaExtends_refl stL, by
                  dsimp only [saI, sbI]; simp only [hEq1, ↓reduceIte]; exact hmM⟩)
          · ftactic =>
              have hNe1 : all_r ≠ 1#64 := by assumption
              rcases hAllRH.val with ⟨hEq1, _, _⟩ | ⟨_, hANe, hBNe, haV, hbV, _⟩
              · exact absurd hEq1 hNe1
              obtain ⟨hInAN, hInAD, hInBN, hInBD, hARo, hBRo⟩ := hRatRoR hANe hBNe
              exact vk_sc_eval_both_wp hEval hWf hWfL hExtL hInAN hInAD hInBN hInBD haV hbV
                hARo hBRo (fperm% hmSbHide.val)
                (fun hRcE hNeE hWfE hExtE hmE => hExitRet hRcE hNeE hWfE hExtE hmE)
                (fun rcM stM mM hWfM hExtM hmM =>
                  hJm (rcM, ()) mM ⟨stM, hWfM, hExtM, by
                    dsimp only [saI, sbI]; simp only [hNe1, ↓reduceIte]; exact hmM⟩)
      ftactic =>
        exfalso
        have hS0Nil : s0L = [] := List.eq_nil_of_length_eq_zero (by
          have hM := Nat.mod_eq_of_lt (a := s0L.length) (b := 2 ^ 64) (by omega)
          have : (0 : BitVec 64).toNat = 0 := rfl; omega)
        have hNe := hChInvH.val.2.2.1.1; simp [hS0Nil] at hNe
    intro Ja hJa
    apply wp_join_group (ts := []) (P := fun () mE => mE = m)
    · rintro _Je ⟨⟩ mE rfl
      exact vk_sc_all_r_else_wp hRatCmp hWf hRm hRatRoR hmHide0.val hQ
        (fun stA mA hWfA hExtA hANe hBNe haV hbV hLtR hmA =>
          hJa _ _ ⟨stA, hWfA, hExtA, Or.inr ⟨rfl, hANe, hBNe, haV, hbV, hLtR⟩, hmA⟩)
    intro Je hJe
  fsteps_nogrp
  · ftactic => exact ⟨st, hWf, vkAlgArenaExtends_refl st,
      Or.inl ⟨rfl, by assumption, by assumption⟩, hmHide0.val⟩
  · ftactic => exact rfl
  · ftactic => exact rfl

#assert_std3 brep_vkalg_poly1_sturm_count_wp

end LeanQbe.T.Examples.BRep.Proofs
