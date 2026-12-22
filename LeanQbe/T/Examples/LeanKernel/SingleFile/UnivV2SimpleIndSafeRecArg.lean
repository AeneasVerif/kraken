/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeSpecs
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeTcAdapters
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeStOps
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafePos
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeRecArg

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv
open TypeChecker.EngineWpState TypeChecker.EngineWpFullCic
open Kernel SimpleInductV2 Wp FullWpL1Env FullWpL1Env2 FullWpL2Plain FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeStOps UnivV2SimpleIndSafePos
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe LiveLctxEntryMemSafe)
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SimpleIndSafeRecArg leaked arch imports: {arch.toList}"

public section

/-! ## 5. `lk_v2_ind_is_rec_arg` (`23/32`) -/

/-- Exact WP spec of `lk_v2_ind_is_rec_arg(st, t)` (`0` leaks, restores `lctx`, returns `0#32` or
`1#32`!). -/
@[expose] def lkV2IndIsRecArgSpec (rt pool : BitVec 64) : Spec [i64, i64] [i32] :=
  fun (st, t, ()) m Q _ =>
    ∃ (envRaw stRaw lh ln : BitVec 64) (tmpErr : BitVec 32)
      (nparams indName indConst ngPfx ngIdx nindices : BitVec 64)
      (params tmpArgs : List (BitVec 64)) (H : LkHeapMap) (ext : AllocMap)
      (envData : LkDecodeEnvData) (td : LkDecodeTcStateData) (lctxNodes : List (BitVec 64))
      (rest : Bag) (pfxNm indNm : LkName) (indConstE tE : LkExpr) (F : Mem 64 → Prop),
      let Rkeep := bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
        rest))
      v2IndPosPre st rt pool envRaw stRaw lh ln tmpErr nparams indName indConst ngPfx ngIdx
        nindices params tmpArgs H ext envData td lctxNodes rest pfxNm indNm indConstE F m ∧
      LiveExprIn H t tE ∧ HeapReach H (rcSupp Rkeep) t ∧
      ∀ (ret : BitVec 32) (tmpErr' : BitVec 32) (ngIdx' : BitVec 64)
        (tmpArgs' : List (BitVec 64)) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
        (ret = 0#32 ∨ ret = 1#32) →
        v2IndPosPost st rt pool envRaw stRaw lh ln tmpErr' nparams indName indConst ngPfx ngIdx
          ngIdx' nindices params tmpArgs' H H' ext ext' envData td' lctxNodes rest F m' →
        Q (ret, ()) m'

private abbrev v2RecKeepPres
    (st rt pool envRaw stRaw nparams indName indConst ngPfx nindices : BitVec 64)
    (params : List (BitVec 64)) (H0 HI : LkHeapMap) (ext0 extI : AllocMap)
    (envData : LkDecodeEnvData) (Rkeep : Bag) (F : Mem 64 → Prop)
    (lhI lnI ngI : BitVec 64) (teI : BitVec 32) (taI : List (BitVec 64)) : Prop :=
  LkDecodePreservesReach (H0, ext0) (HI, extI) Rkeep
    (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lhI lnI teI
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngI nindices params taI F)
        mX → q ∈ mX)

private theorem v2_rec_pres_le
    {st rt pool envRaw stRaw nparams indName indConst ngPfx nindices : BitVec 64}
    {params ta : List (BitVec 64)} {H0 H1 H2 : LkHeapMap} {ext0 ext1 : AllocMap}
    {envData : LkDecodeEnvData} {Rkeep B : Bag} {F : Mem 64 → Prop}
    {lh ln ng : BitVec 64} {te : BitVec 32}
    (hSub : ∀ q, Rkeep q ≤ B q)
    (hPres : v2RecKeepPres st rt pool envRaw stRaw nparams indName indConst ngPfx nindices
      params H0 H1 ext0 ext1 envData Rkeep F lh ln ng te ta)
    (hle : LkHeapLeOn (HeapReach H1 (rcSupp B)) H1 H2) :
    v2RecKeepPres st rt pool envRaw stRaw nparams indName indConst ngPfx nindices
      params H0 H2 ext0 ext1 envData Rkeep F lh ln ng te ta := by
  have hleK : LkHeapLeOn (HeapReach H1 (rcSupp Rkeep)) H1 H2 :=
    hle.anti fun _ hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp] at hq ⊢; have := hSub q; omega) hp
  exact v2_pos_pres_trans hPres ⟨lkDecodePreservesOn_of_heapLeOn hleK (fun _ _ _ h => h), hleK⟩

private theorem v2_rec_pres_whnf
    {st rt pool envRaw stRaw nparams indName indConst ngPfx nindices : BitVec 64}
    {params ta : List (BitVec 64)} {H0 H1 H2 : LkHeapMap} {ext0 ext1 ext2 : AllocMap}
    {envData : LkDecodeEnvData} {Rkeep B : Bag} {F : Mem 64 → Prop}
    {lh ln ng : BitVec 64} {te1 te2 : BitVec 32}
    (hSub : ∀ q, Rkeep q ≤ B q)
    (hPres : v2RecKeepPres st rt pool envRaw stRaw nparams indName indConst ngPfx nindices
      params H0 H1 ext0 ext1 envData Rkeep F lh ln ng te1 ta)
    (hPresW : LkDecodePreservesReach (H1, ext1) (H2, ext2) B
      (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
        ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te2
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices params ta F)
          mX → q ∈ mX)) :
    v2RecKeepPres st rt pool envRaw stRaw nparams indName indConst ngPfx nindices
      params H0 H2 ext0 ext2 envData Rkeep F lh ln ng te2 ta :=
  v2_pos_pres_trans (v2_pos_pres_upd rfl hPres)
    ⟨hPresW.1.mono (fun q hq => by have := hSub q; omega) (fun _ h => h),
     hPresW.2.anti fun _ hp => heapReach_mono_roots (fun q hq => by have := hSub q; omega) hp⟩

private theorem v2_rec_open_te {st rt pool envRaw stRaw lh ln : BitVec 64} {te : BitVec 32}
    {nparams indName indConst ngPfx ng nindices : BitVec 64} {params ta : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxNodes : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hTc : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxNodes rest
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices params ta F) m) :
    (cell (t := i32) (st + 164#64) te ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
       cell64 (st + 16#64) envRaw ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
       v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices params ta F ⋆
       td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw)) m := by
  have hm := hTc.2.2.2.2.2.2.2.2.2.2.2
  unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm

theorem lk_v2_ind_is_rec_arg_wp (Γ : Env) {rt pool : BitVec 64}
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hWhnf : Γ.Has "lk_v2_ind_tc_whnf" (lkV2IndTcWhnfSpec rt pool))
    (hMkLoc : Γ.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec)
    (hInst : Γ.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hValApp : Γ.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec) :
    ∀ xs m Q, lkV2IndIsRecArgSpec rt pool xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ lk_v2_ind_is_rec_arg.body xs m Q (fun _ _ _ _ => False) := by
  dsimp [lk_v2_ind_is_rec_arg]; rintro ⟨st, t, ⟨⟩⟩ m0 Q
    ⟨envRaw, stRaw, lh, ln, tmpErr0, nparams, indName, indConst, ngPfx, ngIdx0, nindices,
      params, tmpArgs0, H0, ext0, envData, td0, lctxNodes, rest, pfxNm, indNm, indConstE, tE, F,
      hPos0, ht0, htR0, hQ⟩
  unfold Func.wp lk_v2_ind_is_rec_arg_body
  have ⟨hNgNe, hNgBud, hnpLe, hniLe, hpL, htaL0, hPfx0, hIndNm0, hIndNmR0, hIndC0, hIndCR0,
    hParLive0, hTc0⟩ := hPos0
  have ⟨hrtNe, hCtxNe, hLctxNe, _, _, _, _, hLctx0, _, _, _, hmTc0⟩ := hTc0
  let Rkeep := bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))
  obtain ⟨hLhNe0, hLhLive0, hLhR⟩ := v2_pos_lctx_live_info hLctx0
  have hLhReach0 : lh = 0#64 ∨ isTaggedScalar lh = true ∨
      HeapReach H0 (rcSupp (bagAdd td0.bag Rkeep)) lh :=
    hLhR.imp id (fun h => h.imp id (fun f => f _ (fun q => by simp only [Rkeep, bagAdd]; omega)))
  have hmInit : (cell64 st rt ⋆ cell (t := i32) (st + 164#64) tmpErr0 ⋆
      cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆ cell64 (st + 16#64) envRaw ⋆
       cell64 (st + 184#64) pool ⋆ sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
       v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params tmpArgs0 F ⋆
       td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ envData.mem (H0, ext0) envRaw)) m0 := by
    unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hmTc0
    simp only [BitVec.add_assoc] at hmTc0; fperm hmTc0
  sym => fsteps; ftactic =>
    rename_i mA hmA
    have hTcA := v2_pos_set_err_pre (e2 := 0#32) hTc0 (by
      unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem; simp only [BitVec.add_assoc]; fperm hmA)
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine v2_pos_inc_step hInc hLhNe0 hTcA hLhLive0 hLhReach0 fun m1 hle01 hTc1 => ?_
    let H1 : LkHeapMap := LkHeapMap.incAtN H0 lh 1
    have ht1 : LiveExprIn H1 t tE := liveExprIn_mono_on hle01 v2Step htR0 ht0
    have htR1 : HeapReach H1 (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) t :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (v2RMono hle01 htR0)
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_pos_whnf_step hWhnf hTc1 ht1 htR1 fun cur0 teW HW extW tdW mW hPres1W hw0 hw1
        hTcW => ?_
      have hPres01 : v2RecKeepPres st rt pool envRaw stRaw nparams indName indConst ngPfx nindices
          params H0 H1 ext0 ext0 envData Rkeep F lh ln ngIdx0 0#32 tmpArgs0 :=
        ⟨lkDecodePreservesOn_of_heapLeOn hle01 (fun _ _ _ h => h), hle01⟩
      have hPres0W :=
        v2_rec_pres_whnf (fun q => by simp only [Rkeep, bagAdd]; omega) hPres01 hPres1W
      by_cases hCur0 : cur0 = 0#64
      · subst hCur0
        -- Early error exit: restore `lctx`, `lk_dec(rt, old_h)`, return `0u`!
        have ⟨_, _, _, hEnvW, hTcWv, hArW, hNgW, hLctxW, hInvW, hSplitW, _, hmW⟩ := hTcW
        have hmW_l : (cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆
            (LkTwoZoneExtInv rt HW LkPersistMap.empty extW ⋆ cell64 st rt ⋆
             cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) teW ⋆
             cell64 (st + 184#64) pool ⋆ sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
             v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params
               tmpArgs0 F ⋆
             tdW.mem (HW, extW) stRaw rt pool envRaw ⋆ envData.mem (HW, extW) envRaw)) mW := by
          unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hmW
          simp only [BitVec.add_assoc] at hmW; fperm hmW
        clear hmW
        sym => fsteps; ftactic =>
          rename_i _ _ mR hmR
          have hTcR : v2IndTcPre st rt pool envRaw stRaw lh ln teW HW extW envData tdW lctxNodes
              (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))
              (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params
                tmpArgs0 F) mR :=
            v2_pos_tcPre_rebag (fun q => by
              simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega)
              ⟨hrtNe, hCtxNe, hLctxNe, hEnvW, hTcWv, hArW, hNgW, hLctxW, hInvW, hSplitW,
               hTcW.2.2.2.2.2.2.2.2.2.2.1, by
                 unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem
                 simp only [BitVec.add_assoc]; fperm hmR⟩
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_pos_dec_extra_step hDec hLhNe0 hTcR fun _ HF mF hleWF hTcF => ?_
          sym => fsteps; ftactic =>
            exact hQ 0#32 teW ngIdx0 tmpArgs0 HF extW tdW mF (Or.inl rfl)
              ⟨htaL0, by omega,
               v2_rec_pres_le (fun q => by simp only [bagAdd]; omega) hPres0W hleWF, hTcF⟩
      -- `cur0 ≠ 0#64`: main `while (lk_obj_tag(cur) == 7 && steps < 256)` + `is_valid_app` +
      -- epilogue!
      · have ⟨_, cur0E, hcur0E⟩ := hw1 hCur0
        sym => fsteps_nogrp; ftactic => {
  -- Outer `Expr.group` joining the `while` loop (`ts := [i64, i64]` for `(cur, steps)`)!
  refine wp_join_group (ts := [i64, i64])
    (fun (curF, stepsF, _) mF =>
      ∃ (lhF lnF ngF : BitVec 64) (tmpErrF : BitVec 32) (taF : List (BitVec 64))
        (HF : LkHeapMap) (extF : AllocMap) (tdF : LkDecodeTcStateData) (lctxNF : List (BitVec 64)),
        taF.length = 32 ∧ ngF.toNat ≤ ngIdx0.toNat + 256 ∧
        (curF ≠ 0#64 → ∃ curFE, LiveExprIn HF curF curFE) ∧
        v2RecKeepPres st rt pool envRaw stRaw nparams indName indConst ngPfx nindices params
          H0 HF ext0 extF envData Rkeep F lhF lnF ngF tmpErrF taF ∧
        v2IndTcPre st rt pool envRaw stRaw lhF lnF tmpErrF HF extF envData tdF lctxNF
          (bagAdd (v2BagOfOptPtr curF) (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr ngPfx) rest)))
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngF nindices params taF F) mF)
    (fun _J (curF, stepsF, _) mF
      ⟨lhF, lnF, ngF, tmpErrF, taF, HF, extF, tdF, lctxNF, htaF, hngF, hcurFLive, hPres0F,
        hTcF⟩ => by
      -- `if (st->tmp_err == 0 && cur != 0 && steps < 256) { vid = is_valid_app(...); ... }`
      refine wp_join_group (ts := [i32])
        (fun (retV, _) mE =>
          (retV = 0#32 ∨ retV = 1#32) ∧
          ∃ (teE : BitVec 32) (taE : List (BitVec 64)),
            taE.length = 32 ∧
            v2RecKeepPres st rt pool envRaw stRaw nparams indName indConst ngPfx nindices params
              H0 HF ext0 extF envData Rkeep F lhF lnF ngF teE taE ∧
            v2IndTcPre st rt pool envRaw stRaw lhF lnF teE HF extF envData tdF lctxNF
              (bagAdd (v2BagOfOptPtr curF) (bagAdd (v2BagOfOptPtr lh)
                (bagAdd (v2BagOfOptPtr ngPfx) rest)))
              (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngF nindices params taE F)
                mE)
        (fun _J2 (retV, _) mE ⟨hretOk, teE, taE, htaE, hPresE, hTcE⟩ => by
          exact v2_pos_epilogue_step hDec htaE hngF hLctx0 hPresE hTcE
            fun Hf mf hPost => hQ retV teE ngF taE Hf extF tdF mf hretOk hPost)
        fun J2 hJ2 => by
          have hmF_te := v2_rec_open_te hTcF
          by_cases hGo : tmpErrF = 0#32 ∧ curF ≠ 0#64 ∧ stepsF.toNat < 256
          · rcases hGo with ⟨rfl, hcurFNe, hsLt⟩
            have hultS : stepsF.ult 256#64 = true := by simpa [BitVec.ult] using hsLt
            have ⟨curFE, hcurFE⟩ := hcurFLive hcurFNe
            have hIndCF : LiveExprIn HF indConst indConstE :=
              liveExprIn_mono_on hPres0F.2 v2Step hIndCR0 hIndC0
            have hIndCRF : HeapReach HF (rcSupp Rkeep) indConst := v2RMono hPres0F.2 hIndCR0
            have hIndNmF : LiveNameIn HF indName indNm :=
              liveNameIn_mono_on hPres0F.2 v2Step hIndNmR0 hIndNm0
            have hIndNmRF : HeapReach HF (rcSupp Rkeep) indName := v2RMono hPres0F.2 hIndNmR0
            sym => fsteps; ftactic =>
              clear hmF_te
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine v2_pos_valid_app_step hValApp hnpLe hniLe hpL htaF hTcF
                hcurFE (TwoZoneReach.root (by
                  simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcurFNe]
                  simp only [bagSingle, ↓reduceIte]; omega))
                hIndCF (heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hIndCRF)
                hIndNmF (heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hIndNmRF)
                (fun k hk hkl => by
                  obtain ⟨pe, hpe0, hpeR0⟩ := hParLive0 k hk hkl
                  exact ⟨pe, liveExprIn_mono_on hPres0F.2 v2Step hpeR0 hpe0,
                    heapReach_mono_roots (fun q hq => by
                      simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega)
                      (v2RMono hPres0F.2 hpeR0)⟩)
                fun vid taV mV hvid htaV hTcV => ?_
              have hPresV := v2_pos_pres_upd (lh2 := lhF) (ln2 := lnF) (e2 := 0#32) (ng2 := ngF)
                (ta2 := taV) (by omega) hPres0F
              rcases hvid with rfl | rfl | rfl
              · sym => fsteps; ftactic => exact ⟨Or.inl rfl, 0#32, taV, htaV, hPresV, hTcV⟩
              · sym => fsteps; ftactic => exact ⟨Or.inr rfl, 0#32, taV, htaV, hPresV, hTcV⟩
              · have hmV_te := v2_rec_open_te hTcV
                sym => fsteps; ftactic =>
                  rename_i mV2 hmV2
                  exact ⟨Or.inl rfl, 15#32, taV, htaV, v2_pos_pres_upd (e2 := 15#32) rfl hPresV,
                    v2_pos_set_err_pre (e2 := 15#32) hTcV (by
                      unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hmV2)⟩
          · by_cases hte0 : tmpErrF = 0#32
            · subst hte0
              by_cases hc0 : curF = 0#64
              · subst hc0; sym => fsteps; ftactic =>
                  exact ⟨Or.inl rfl, 0#32, taF, htaF, hPres0F, hTcF⟩
              · have hge : stepsF.ult 256#64 = false := by
                  simp [BitVec.ult]; exact Classical.byContradiction fun h =>
                    hGo ⟨rfl, hc0, by omega⟩
                sym => fsteps; ftactic => exact ⟨Or.inl rfl, 0#32, taF, htaF, hPres0F, hTcF⟩
            · sym => fsteps; ftactic => exact ⟨Or.inl rfl, tmpErrF, taF, htaF, hPres0F, hTcF⟩)
    fun Jbrk hJbrk => ?_
  -- `while (lk_obj_tag(cur) == 7 && steps < 256)` loop!
  let invR : (BitVec 64 × BitVec 64 × LkExpr × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 ×
      List (BitVec 64) × LkHeapMap × AllocMap × LkDecodeTcStateData × List (BitVec 64)) →
      Mem 64 → Prop :=
    fun ⟨cur, steps, curE, lhI, lnI, ngI, teI, taI, HI, extI, tdI, lctxNI⟩ m =>
      steps.toNat ≤ 256 ∧ taI.length = 32 ∧ ngI.toNat ≤ ngIdx0.toNat + steps.toNat ∧
      cur ≠ 0#64 ∧ LiveExprIn HI cur curE ∧
      v2RecKeepPres st rt pool envRaw stRaw nparams indName indConst ngPfx nindices params
        H0 HI ext0 extI envData Rkeep F lhI lnI ngI teI taI ∧
      v2IndTcPre st rt pool envRaw stRaw lhI lnI teI HI extI envData tdI lctxNI
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
          rest)))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngI nindices params taI F) m
  refine wp_while_record (ts := [i64, i64])
    (fun s => (s.1, s.2.1, ())) (fun s => 256 - s.2.1.toNat) (fun _ => True) invR emp
    (fun _L hL => by
      sym => fsteps; ftactic =>
        exact hL (cur0, 0#64, cur0E, lh, ln, ngIdx0, teW, tmpArgs0, HW, extW, tdW, lctxNodes) mW
          trivial (by rw [sep_emp]; exact ⟨by decide, htaL0, by simp, hCur0, hcur0E, hPres0W,
            hTcW⟩))
    fun _L ⟨cur, steps, curE, lhI, lnI, ngI, teI, taI, HI, extI, tdI, lctxNI⟩ mI _ hmI ihR => ?_
  rw [sep_emp] at hmI
  rcases hmI with ⟨hstepsLe, htaI, hngI, hcurNe, hcurE, hPresI, hTcI⟩
  dsimp only [Blocks.get]
  have hLhI : LkLiveHeapInv rt HI mI :=
    lkTwoZoneExt_to_liveHeapInv (by have hm := hTcI.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
      (LkTwoZoneExtInv rt HI LkPersistMap.empty extI ⋆ _) mI)
      hTcI.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  obtain ⟨_, _, tagI, _, hTagI, _, hFor7I⟩ := v2_pos_expr_info (rt := rt) hcurE
  sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine hTagI mI hLhI _ _ ?_
    by_cases hIsFor : tagI = 7
    · subst hIsFor
      by_cases hLt256 : steps.toNat < 256
      · have hult256 : steps.ult 256#64 = true := by simpa [BitVec.ult] using hLt256
        obtain ⟨unI, domI, bodyI, biI, _, _, _, rfl, _, _, _, _, _, _, _, _⟩ := hFor7I rfl
        have hPfxI : LiveNameIn HI ngPfx pfxNm := liveNameIn_mono_on hPresI.2 v2Step
          (TwoZoneReach.root (by
            have h0 : ngPfx ≠ 0#64 := v2_pos_liveName_ne_zero hPfx0
            simp only [Rkeep, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right h0]
            simp only [bagSingle, ↓reduceIte]; omega)) hPfx0
        have hTcI_s := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ngPfx)
          (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh) rest)))
          (fun q => by simp only [bagAdd]; omega) hTcI
        sym => fsteps; ftactic => {
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine v2_pos_mk_local_step hMkLoc hNgNe (by omega) hPfxI hcurE
    (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcurNe]
      simp only [bagSingle, ↓reduceIte]; omega))
    hTcI_s fun loc HM lhM lnM ngM lctxNM mM hleIM hngM hlocFv hTcM => ?_
  have hPres0M := v2_pos_pres_upd (lh2 := lhM) (ln2 := lnM) (e2 := teI) (ng2 := ngM) (ta2 := taI)
    rfl (v2_rec_pres_le (fun q => by simp only [Rkeep, bagAdd]; omega) hPresI hleIM)
  have hngMLe : ngM.toNat ≤ ngIdx0.toNat + (steps.toNat + 1) := by
    rcases hngM with rfl | rfl
    · omega
    · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hcurEM : LiveExprIn HM cur (.forallE unI domI bodyI biI) := liveExprIn_mono_on hleIM v2Step
    (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcurNe]
      simp only [bagSingle, ↓reduceIte]; omega)) hcurE
  by_cases hLoc0 : loc = 0#64
  · subst hLoc0
    have hTcM' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (fun q => by simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTcM
    have hmM_te := v2_rec_open_te hTcM'
    sym => fsteps; ftactic =>
      rename_i mM2 hmM2
      exact ⟨lhM, lnM, ngM, 15#32, taI, HM, extI, tdI, lctxNM, htaI, by omega,
        fun _ => ⟨_, hcurEM⟩, v2_pos_pres_upd (e2 := 15#32) rfl hPres0M,
        v2_pos_set_err_pre (e2 := 15#32) hTcM' (by
          unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hmM2)⟩
  · have ⟨fid, hlocE⟩ := hlocFv hLoc0
    have hLhM : LkLiveHeapInv rt HM mM :=
      lkTwoZoneExt_to_liveHeapInv (by
        have hm := hTcM.2.2.2.2.2.2.2.2.2.2.2
        fperm hm : (LkTwoZoneExtInv rt HM LkPersistMap.empty extI ⋆ _) mM)
        hTcM.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    obtain ⟨bPM, hbLM, hedBM, hGetBM⟩ := v2_pos_forall_body_get (rt := rt) hcurEM
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine hGetBM mM hLhM _ _ ?_
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine v2_pos_inst1_step hInst hbLM
          (TwoZoneReach.step (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcurNe]
            simp only [bagSingle, ↓reduceIte]; omega)) hedBM)
          hlocE (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLoc0]
            simp only [bagSingle, ↓reduceIte]; omega))
          hTcM fun inst HN mN hleMN hinstE hTcN => ?_
        have hTcN_s1 := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr loc)
          (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr inst)
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))
          (fun q => by simp only [bagAdd]; omega) hTcN
        sym => fsteps; ftactic => {
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine v2_pos_dec_extra_step hDec hLoc0 hTcN_s1 fun _ HN1 mN1 hleNN1 hTcN1 => ?_
  sym => fsteps; ftactic =>
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine v2_pos_dec_extra_step hDec hcurNe hTcN1 fun _ HN2 mN2 hleN12 hTcN2 => ?_
    have hPres0N2 :=
      v2_rec_pres_le (fun q => by simp only [Rkeep, bagAdd]; omega)
        (v2_rec_pres_le (fun q => by simp only [Rkeep, bagAdd]; omega)
          (v2_rec_pres_le (fun _ => Nat.le_refl _) hPres0M (hleMN.anti fun _ _ => trivial))
          hleNN1)
        hleN12
    by_cases hInst0 : inst = 0#64
    · subst hInst0
      have hmN2_te := v2_rec_open_te hTcN2
      sym => fsteps; ftactic =>
        rename_i mN3 hmN3
        exact ⟨lhM, lnM, ngM, 15#32, taI, HN2, extI, tdI, lctxNM, htaI, by omega,
          fun h => absurd rfl h, v2_pos_pres_upd (e2 := 15#32) rfl hPres0N2,
          v2_pos_set_err_pre (e2 := 15#32) hTcN2 (by
            unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hmN3)⟩
    -- `cur' = lk_v2_ind_tc_whnf(st, inst); lk_dec(rt, inst)`
    · have hinstE2 : LiveExprIn HN2 inst (bodyI.instantiatePure 0 [.fvar fid] false) :=
        liveExprIn_mono_on
          (lkHeapLeOn_reach_trans
            (hleNN1.anti fun _ hp => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
            hleN12)
          v2Step
          (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hInst0]
            simp only [bagSingle, ↓reduceIte]; omega))
          (hinstE hInst0)
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine v2_pos_whnf_step hWhnf hTcN2 hinstE2
          (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hInst0]
            simp only [bagSingle, ↓reduceIte]; omega))
          fun curN teN HW2 extW2 tdW2 mW2 hPresNW _ hcurNLive hTcW2 => ?_
        have hPres0W2 :=
          v2_rec_pres_whnf (fun q => by simp only [Rkeep, bagAdd]; omega) hPres0N2 hPresNW
        have hTcW2_s := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr inst)
          (bagAdd (v2BagOfOptPtr curN) (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr ngPfx) rest))))
          (fun q => by simp only [bagAdd]; omega) hTcW2
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_pos_dec_extra_step hDec hInst0 hTcW2_s fun _ HD2 mD2 hleW2D2 hTcD2 => ?_
          have hPres0D2 :=
            v2_rec_pres_le (fun q => by simp only [Rkeep, bagAdd]; omega) hPres0W2 hleW2D2
          by_cases hCurN0 : curN = 0#64
          · subst hCurN0
            sym => fsteps; ftactic =>
              exact ⟨lhM, lnM, ngM, teN, taI, HD2, extW2, tdW2, lctxNM, htaI, by omega,
                fun h => absurd rfl h, hPres0D2, hTcD2⟩
          · have ⟨_, curNE, hcurNEW2⟩ := hcurNLive hCurN0
            have hcurNED2 : LiveExprIn HD2 curN curNE := liveExprIn_mono_on hleW2D2 v2Step
              (TwoZoneReach.root (by
                simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurN0]
                simp only [bagSingle, ↓reduceIte]; omega)) hcurNEW2
            have hs1 : (steps + 1 : BitVec 64).toNat = steps.toNat + 1 := by
              rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            sym => fsteps; ftactic =>
              exact ihR (curN, steps + 1, curNE, lhM, lnM, ngM, teN, taI, HD2, extW2, tdW2, lctxNM)
                mD2 (by dsimp only; rw [hs1]; omega) trivial
                (by rw [sep_emp]; exact ⟨by rw [hs1]; omega, htaI, by rw [hs1]; omega, hCurN0,
                  hcurNED2, hPres0D2, hTcD2⟩)
        }
        }
      · have hult256 : steps.ult 256#64 = false := by simp [BitVec.ult]; omega
        sym => fsteps; ftactic =>
          exact ⟨lhI, lnI, ngI, teI, taI, HI, extI, tdI, lctxNI, htaI, by omega,
            fun _ => ⟨curE, hcurE⟩, hPresI, hTcI⟩
    · have hne7 : BitVec.ofNat 32 tagI ≠ 7#32 := fun h => hIsFor (by
        have := congrArg BitVec.toNat h; simp at this; omega)
      sym => fsteps; ftactic =>
        exact ⟨lhI, lnI, ngI, teI, taI, HI, extI, tdI, lctxNI, htaI, by omega,
          fun _ => ⟨curE, hcurE⟩, hPresI, hTcI⟩
        }


end

#assert_std3 lkV2IndIsRecArgSpec
#assert_std3 lk_v2_ind_is_rec_arg_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeRecArg
