/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypIndS1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargeTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseStages
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireTcVer
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 All-5 Zero-Hyp Inductive Fusion — Shard 2d: Compiled Stage-2 Walk & Pure-Data
  `check_positivity` `envVer` Preservation (`SingleFile/UnivV2All5ZeroHypIndS2`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `set_option framecalc.check true`, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`v2All5ZeroHypSt2` & `v2All5ZeroHyp_stage2_walk`**:
   lifts `v2All5ZeroHypSt1` → `v2Stage2CheckOk ∧ v2All5ZeroHypSt2` via `v2Obs_stage2_full_of_mr171`
   ⊓ `lkV2IndCheckFlagsSpec` (ZERO `tdPfxNm ≠ lkKernelFreshName`!).
2. **`v2All5ZeroHyp_checkPositivity_ver_of_canon`**:
   pure-data walk of `v2IndCheckPositivitySpec` on `sfV2IndCanonPreEnv` using
   `v2ObsWire_tcWhnf_ver_of_canon`, proving `td'.envVer = lkTcEnvVerTag envRaw envData.ver`
   whenever `lk_v2_ind_check_positivity(st, t)` returns `rc = 0#32` (for ANY `LiveExprIn H t tE`,
   ZERO semantic positivity hypotheses!).
-/

set_option autoImplicit false
set_option framecalc.check true

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2All5ZeroHypIndS2 leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypIndS2

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv Env.InductiveCicBridge
open TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndExtractTop
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeTcAdapters
open UnivV2SimpleIndSafeChecks1
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage12
open UnivV2IndObsStage13SemProps (v2Obs_okInd1)
open UnivV2IndObsStage3Walk (V2IndObsFullSt2)
open UnivV2IndObsDischargeTop (v2Obs_stage2_full_of_mr171)
open UnivV2IndObsStage1Loop (v2Obs_obj_tag_liveExpr)
open UnivV2IndObsCalleesCloseSafe
open UnivV2SoundStepLeafCloseInd (v2Obs_posHelperCallees_of_canon)
open UnivV2IndObsFieldBridgeBase (v2ObsEnvSlotsMatch v2Obs_envSlotsMatch_mono
  v2ObsLctxAllCdecl v2Obs_lctxAllCdecl_mono)
open UnivV2IndObsWireBase (v2ObsEnvMetaMatch v2ObsWire_mem_envSlotsMatch_transfer
  v2ObsWire_mem_envMeta_eq v2ObsWire_mem_envData_eq v2ObsWire_mem_lctxAllCdecl_transfer
  v2ObsWire_mem_tdEnvVer_eq)
open UnivV2IndObsWireTcVer (v2ObsWire_tcWhnf_ver_of_canon)
open UnivV2All5ZeroHypIndS1Base UnivV2All5ZeroHypIndS1
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Public Stage-2 Post-State & Compiled Stage-2 Walk -/

public section

/-- Stage-2 post-state invariant immediately after `lk_v2_ind_check_flags_and_elim` returns
`0#32` (ZERO `tdPfxNm ≠ lkKernelFreshName`!): bundles `V2IndObsFullSt2`, exact `envRaw`/`nparams`
loads, `v2ObsEnvSlotsMatch`, `v2ObsEnvMetaMatch`, `v2ObsLctxAllCdecl`, and
`td2.envVer = lkTcEnvVerTag envRaw ed2.ver`. -/
@[expose] def v2All5ZeroHypSt2 (env : Spec.VEnv) (lkenv : LkEnv)
    (rt pool envRaw st : BitVec 64) (lps : List LkName) (lkIt : LkInductiveType)
    (params indices : List VExpr) (resLvl : VLevel)
    (isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool) (m2 : Mem 64) : Prop :=
  V2IndObsFullSt2 env lkenv rt pool st lps lkIt params indices resLvl (v2Obs_okInd1 lps)
    isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m2 ∧
  loadVal m2 i64 (st + 16#64) = some envRaw ∧
  loadVal m2 i64 (st + 48#64) = some (BitVec.ofNat 64 params.length) ∧
  (∀ stRaw lh H2 ext2 ed2 (td2 : LkDecodeTcStateData) lctxN2 R_c R_e R_t,
    (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 168#64) lh ⋆
     cell64 (st + 4912#64) stRaw ⋆ R_c) m2 →
    LkLiveHeapInv rt H2 m2 → sfSafeEnvInv (H2, ext2) envRaw ed2 →
    LiveLctxChainMemSafe H2 lctxN2 lh →
    (ed2.mem (H2, ext2) envRaw ⋆ R_e) m2 →
    (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ R_t) m2 →
    v2ObsEnvSlotsMatch H2 ed2 lkenv ∧ v2ObsEnvMetaMatch ed2 lkenv ∧
    v2ObsLctxAllCdecl H2 lctxN2 ∧ td2.envVer = lkTcEnvVerTag envRaw ed2.ver)

/-- **Compiled Stage-2 Walk (`v2All5ZeroHyp_stage2_walk`)**:
lifts `v2All5ZeroHypSt1` → `v2Stage2CheckOk ∧ v2All5ZeroHypSt2` via `v2Obs_stage2_full_of_mr171`
⊓ `lkV2IndCheckFlagsSpec` (`0` env/lctx/TC mutations!). -/
theorem v2All5ZeroHyp_stage2_walk {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envRaw st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {m1 : Mem 64} {Q1 : Post [i32]} {Γc : Env}
    (hCal2 : V2IndObsStage2Callees Γc)
    (h1 : v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl
      (v2Obs_okInd1 lps))
    (hSt1 : v2All5ZeroHypSt1 env lkenv rt pool envRaw st lps lkIt params indices resLvl m1)
    (hQ1 : Γc "lk_v2_ind_check_flags_and_elim" [i64] [i32] (st, ()) m1 Q1
      (fun _ _ _ _ => False)) :
    Γc "lk_v2_ind_check_flags_and_elim" [i64] [i32] (st, ()) m1
      (fun r m2 => Q1 r m2 ∧ (r.1 = 0#32 →
        ∃ isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB,
          v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
            isNotZeroB ∧
          v2All5ZeroHypSt2 env lkenv rt pool envRaw st lps lkIt params indices resLvl
            isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m2))
      (fun _ _ _ _ => False) := by
  have hMain := v2Obs_stage2_full_of_mr171 hCal2 h1 hSt1.1 hQ1
  obtain ⟨hSt1Raw, hEnv1Ld, hNp1Ld, hData1⟩ := hSt1
  have hTrack : Γc "lk_v2_ind_check_flags_and_elim" [i64] [i32] (st, ()) m1
      (fun _ m2 =>
        loadVal m2 i64 (st + 16#64) = some envRaw ∧
        loadVal m2 i64 (st + 48#64) = some (BitVec.ofNat 64 params.length) ∧
        ∀ stRaw lh H2 ext2 ed2 (td2 : LkDecodeTcStateData) lctxN2 R_c R_e R_t,
          (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 168#64) lh ⋆
           cell64 (st + 4912#64) stRaw ⋆ R_c) m2 →
          LkLiveHeapInv rt H2 m2 → sfSafeEnvInv (H2, ext2) envRaw ed2 →
          LiveLctxChainMemSafe H2 lctxN2 lh →
          (ed2.mem (H2, ext2) envRaw ⋆ R_e) m2 →
          (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ R_t) m2 →
          v2ObsEnvSlotsMatch H2 ed2 lkenv ∧ v2ObsEnvMetaMatch ed2 lkenv ∧
          v2ObsLctxAllCdecl H2 lctxN2 ∧ td2.envVer = lkTcEnvVerTag envRaw ed2.ver)
      (fun _ _ _ _ => False) := by
    obtain ⟨hLpsNd, _, envRaw1, stRaw, lparams, nparams, indType, indName, origTy, ctors, nctors,
      ngPfx, ngIdx', lh', ln', ic', nindices, lv', rl', rn', isNz, isImp0, isK0, hasPrj0, hasEta0,
      hasLE0, isRec0, tmpErr', par', ta, seen0, added0, idx0, min0, H1, ext1, ed1, td1, lctxN',
      pfxNm, uRes, parFids, Δpar, rest, F, hBody⟩ := hSt1Raw
    rcases hBody with ⟨_, _, _, _, _, hncEq, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hLps1, hLpsR1, hIndT1, _, hIndNm1, hIndNmR1, _, _, hCtors1, hCtorsR1, _, _, _, _, _, _,
      hRl1, hRlR1, _, _, _, _, _, _, _, _, _, hPre1, _, _⟩
    have hm1 := hPre1.2.2.2.2.2.2.2.2.2.2.2
    have hEnvEq : envRaw1 = envRaw := Option.some.inj
      ((loadVal_cell64 (by unfold v2IndTcSliceMem v2IndTcOuterMem at hm1; fperm hm1)).symm.trans
        hEnv1Ld)
    have hNpEq : nparams = BitVec.ofNat 64 params.length := Option.some.inj
      ((loadVal_cell64 (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm1
                           fperm hm1)).symm.trans hNp1Ld)
    subst envRaw1; subst hNpEq
    have hLh1 : LkLiveHeapInv rt H1 m1 :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hm1) hPre1.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    have ⟨hSlot1, hMeta1, hCd1, hVer1⟩ := hData1 stRaw lh' H1 ext1 ed1 td1 lctxN' _ _ _
      (by unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem sfCtxMem at hm1; fperm hm1)
      hLh1 hPre1.2.2.2.1 hPre1.2.2.2.2.2.2.2.1
      (by unfold v2IndTcSliceMem at hm1; fperm hm1) (by unfold v2IndTcSliceMem at hm1; fperm hm1)
    let Rown := bagAdd (v2CtOwnedBag par' (BitVec.ofNat 64 params.length) rn' rl' ic' lv' ngPfx)
      rest
    let Rkeep := bagAdd (v2BagOfOptPtr lh') Rown
    let Rall := bagAdd td1.bag (bagAdd ed1.bag Rkeep)
    let Frest := ed1.mem (H1, ext1) envRaw ⋆ td1.mem (H1, ext1) stRaw rt pool envRaw ⋆
      cell64 (st + 16#64) envRaw ⋆ sfLocalCtxMem (st + 168#64) lh' ln' pool ⋆
      cell (t := i32) (st + 164#64) tmpErr' ⋆
      sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
      cell64 (st + 104#64) ic' ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆
      array64 (st + 272#64) par' ⋆ array64 (st + 2096#64) ta ⋆ cell64 (st + 72#64) origTy ⋆
      cell64 (st + 96#64) lv' ⋆ cell64 (st + 128#64) rn' ⋆
      cell64 (st + 208#64) (BitVec.ofNat 64 params.length) ⋆
      v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
    have hLift : ∀ p, HeapReach H1 (rcSupp Rkeep) p → HeapReach H1 (rcSupp Rall) p := fun _ =>
      heapReach_mono_roots fun q hq => by simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega
    refine hCal2.2.2.1 (st, ()) m1 _ _ ⟨rt, pool, lparams, BitVec.ofNat 64 params.length,
      indType, indName, ctors, nctors, rl', isNz, isImp0, isK0, hasPrj0, hasEta0, hasLE0, isRec0,
      nindices, H1, ext1, Rall, lps, lkIt, lkIt.name, uRes, Frest, hLpsNd, hncEq,
      hLps1, hLift _ hLpsR1, hIndT1, hIndNm1, hLift _ hIndNmR1, hCtors1, hLift _ hCtorsR1,
      hRl1, hLift _ hRlR1, hPre1.2.2.2.2.2.2.2.2.1,
      fun q c hq mx hmx => hPre1.2.2.2.2.2.2.2.2.2.2.1 q c hq mx (by
        unfold v2CfSliceMem at hmx; dsimp only [Frest] at hmx
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hmx),
      by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm1
         unfold v2CfSliceMem; dsimp only [Frest]; fperm hm1,
      fun _ _ _ _ _ _ _ _ H' m2 hLe12 hInv2 _ hm2 => ?_⟩
    have hLeE : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed1.bag Rkeep))) H1 H' :=
      hLe12.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega
    have hLeEd : LkHeapLeOn (HeapReach H1 (rcSupp ed1.bag)) H1 H' :=
      hLeE.anti fun _ => heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢
                                                             omega
    have hLh' : LkLiveHeapInv rt H' m2 :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hm2) hInv2.1.2.2.2.2.2.1
    have hEnv' := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hPre1.2.2.2.1
      (lkDecodePreservesOn_of_heapLeOn hLeEd (fun _ _ _ h => h)) hInv2.1.1
    have hLhR1 : lh' ≠ 1#64 → HeapReach H1 (rcSupp (bagAdd ed1.bag Rkeep)) lh' := fun hne => by
      cases hPre1.2.2.2.2.2.2.2.1 with
      | nil => exact absurd rfl hne
      | cons _ hc _ _ =>
        exact TwoZoneReach.root (by
          simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1, bagSingle,
            ↓reduceIte]; omega)
    have hLctx' : LiveLctxChainMemSafe H' lctxN' lh' :=
      zs1_lctx_mono hLeE (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
        hPre1.2.2.2.2.2.2.2.1
    have hSlot' := v2Obs_envSlotsMatch_mono (R := Rkeep) hPre1.2.2.2.1 hInv2.1.1 hLeE hSlot1
    have hCd' := v2Obs_lctxAllCdecl_mono hLeE hPre1.2.2.2.2.2.2.2.1 hLhR1 hCd1
    have hmEd' : (ed1.mem (H', ext1) envRaw ⋆ _) m2 :=
      sep_mono (fun _ => v2_pos_env_mem_mono (HA := H1) (HB := H'))
        (by unfold v2CfSliceMem at hm2; dsimp only [Frest] at hm2; fperm hm2 :
          (ed1.mem (H1, ext1) envRaw ⋆ _) m2)
    have hmTd' : (td1.mem (H', ext1) stRaw rt pool envRaw ⋆ _) m2 :=
      sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H1) (HB := H'))
        (by unfold v2CfSliceMem at hm2; dsimp only [Frest] at hm2; fperm hm2 :
          (td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ _) m2)
    refine ⟨loadVal_cell64 (by unfold v2CfSliceMem at hm2; dsimp only [Frest] at hm2; fperm hm2),
      loadVal_cell64 (by unfold v2CfSliceMem at hm2; dsimp only [Frest] at hm2; fperm hm2), ?_⟩
    intro stRaw2 lh2 H2 ext2 ed2 td2 lctxN2 R_c R_e R_t hCell hLh2 hEnv2 hLc2 hEd2 hTd2
    have hEqLh : lh2 = lh' := Option.some.inj ((loadVal_cell64 (by fperm hCell)).symm.trans
      (loadVal_cell64 (by dsimp only [Frest] at hm2; unfold v2CfSliceMem sfLocalCtxMem at hm2
                          fperm hm2)))
    have hEqSt : stRaw2 = stRaw := Option.some.inj ((loadVal_cell64 (by fperm hCell)).symm.trans
      (loadVal_cell64 (by dsimp only [Frest] at hm2; unfold v2CfSliceMem sfCtxMem at hm2
                          fperm hm2)))
    subst hEqLh; subst hEqSt
    have hEdEq := v2ObsWire_mem_envData_eq hEnv' hEnv2 hmEd' hEd2
    have ⟨hQi, hTl⟩ := v2ObsWire_mem_envMeta_eq hEnv' hEnv2 hmEd' hEd2
    have hTdEq := v2ObsWire_mem_tdEnvVer_eq hmTd' hTd2
    exact ⟨v2ObsWire_mem_envSlotsMatch_transfer hLh' hLh2 hEnv' hEnv2 hmEd' hEd2 hSlot',
      ⟨hQi ▸ hMeta1.1, hTl ▸ hMeta1.2⟩,
      (v2ObsWire_mem_lctxAllCdecl_transfer hLh' hLh2 hLctx' hLc2 hCd').2,
      by rw [← hTdEq, ← hEdEq.2.2.1]; exact hVer1⟩
  exact hCal2.1 _ _ _ _ _ _ _ _ (fun r m2 ⟨⟨hq, hOk⟩, hTr⟩ => ⟨hq, fun h0 => by
    obtain ⟨a, b, c, d, e, f, g, h2Ok, hFull⟩ := hOk h0
    exact ⟨a, b, c, d, e, f, g, h2Ok, hFull, hTr⟩⟩) (hCal2.2.1 hMain hTrack)

end

/-! ## 2. Pure-Data `lk_v2_ind_check_positivity` `envVer` Preservation -/

private theorem zs2_posTail_ver {Γc : Env}
    {st rt pool envRaw stRaw sh sn nparams indName ic ngPfx ng0 nindices : BitVec 64}
    {par ta : List (BitVec 64)} {ed : LkDecodeEnvData}
    {lctxN0 : List (BitVec 64)} {Rrest : Bag} {F : Mem 64 → Prop}
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    {cur lh ln ng steps : BitVec 64} {rc te : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)}
    {m : Mem 64}
    (hNgGe : ng0.toNat ≤ ng.toNat)
    (hVer : rc = 0#32 → steps.ult 256#64 = true → td.envVer = lkTcEnvVerTag envRaw ed.ver)
    (hSav : LiveLctxChainMemSafe H lctxN0 sh)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ng nindices par ta F) m) :
    v2IndPosTail Γc st rt sh sn (fun r m' =>
      (∃ ngV Rng, (cell64 (st + 192#64 + 8#64) ngV ⋆ Rng) m' ∧ ng0.toNat ≤ ngV.toNat) ∧
      (r.1 = 0#32 → ∃ Rv, (cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed.ver) ⋆ Rv) m'))
      cur steps rc m := by
  let rc1 : BitVec 32 := if ¬ (steps.ult 256#64 = true) ∧ rc = 0#32 then 13#32 else rc
  have hAfterCur : ∀ (H1 : LkHeapMap) (m1 : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))))) H H1 →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H1 ext ed td lctxN
        (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ng nindices par ta F) m1 →
      v2Rd64 (st + 168#64) (fun oldH => v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
        (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) fun _ m' =>
          (∃ ngV Rng, (cell64 (st + 192#64 + 8#64) ngV ⋆ Rng) m' ∧ ng0.toNat ≤ ngV.toNat) ∧
          (rc1 = 0#32 →
            ∃ Rv, (cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed.ver) ⋆ Rv) m')))) m1 := by
    intro H1 m1 hLe01 hPre1
    have hm1 := hPre1.2.2.2.2.2.2.2.2.2.2.2
    have hm1Sp : (cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ td.mem (H1, ext) stRaw rt pool envRaw ⋆
         ed.mem (H1, ext) envRaw ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
         cell (t := i32) (st + 164#64) te ⋆ cell64 (st + 184#64) pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
         v2IndPosExtraMem st pool nparams indName ic ngPfx ng nindices par ta F)) m1 := by
      unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm1
      rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
        show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
        show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm1; fperm hm1
    let Frest1 := LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
      td.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H1, ext) envRaw ⋆
      cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
      cell64 (st + 184#64) pool ⋆ sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
      v2IndPosExtraMem st pool nparams indName ic ngPfx ng nindices par ta F
    refine ⟨lh, cell64 (st + 176#64) ln ⋆ Frest1, by dsimp only [Frest1]; fperm hm1Sp,
      ⟨lh, cell64 (st + 176#64) ln ⋆ Frest1, by dsimp only [Frest1]; fperm hm1Sp, fun mA hmA =>
      ⟨ln, cell64 (st + 168#64) sh ⋆ Frest1, by fperm hmA, fun mB hmB => ?_⟩⟩⟩
    have hSav1 : LiveLctxChainMemSafe H1 lctxN0 sh :=
      zs1_lctx_mono hLe01 (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hSav
    let FlcDom := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
      cell64 (st + 184#64) pool ⋆ sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
      v2IndPosExtraMem st pool nparams indName ic ngPfx ng nindices par ta F
    have hPreB : v2IndTcPre st rt pool envRaw stRaw sh sn te H1 ext ed td lctxN0
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ng nindices par ta F) mB := by
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, _, b9, hSp1, _, _⟩ := hPre1
      have hSpB : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
          (v2IndTcOuterMem st rt pool envRaw stRaw sh sn te
            (v2IndPosExtraMem st pool nparams indName ic ngPfx ng nindices par ta F)) :=
        v2Obs_extSplit_dom_eq hSp1 fun q mx hmx hq =>
          v2Obs_cell64_dom_eq (st + 168#64) lh sh (F := cell64 (st + 176#64) sn ⋆ FlcDom) mx
            (by dsimp only [FlcDom]; unfold v2IndTcOuterMem sfLocalCtxMem at hmx
                rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                  show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                  show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hmx; fperm hmx)
            fun mX hmX =>
            v2Obs_cell64_dom_eq (st + 176#64) ln sn (F := cell64 (st + 168#64) lh ⋆ FlcDom) mX
              (by fperm hmX) fun mY hmY =>
              hq mY (by dsimp only [FlcDom] at hmY; unfold v2IndTcOuterMem sfLocalCtxMem
                        rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                          show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                          show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]; fperm hmY)
      exact ⟨b1, b2, b3, b4, b5, b6, b7, hSav1,
        v2HeapInv_weaken (fun q => by simp only [bagAdd]; omega) b9, hSpB,
        fun q c hq mx hmx => v2ExtFramed_of_split (H := H1) (rt := rt) (pool := pool) hSpB q c hq
          mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
        by unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem
           rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
             show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
             show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]; fperm hmB⟩
    have hLhNe0 : lh ≠ 0#64 := by
      cases hPre1.2.2.2.2.2.2.2.1 with
      | nil => decide
      | cons _ hc _ _ => exact hc.1
    refine ⟨_, v2_pos_dec_extra_step hDec hLhNe0 hPreB fun _ _ m2 _ hPre2 => ?_, fun _ _ h => h⟩
    have hm2 := hPre2.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨⟨ng, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem sfNameGenMem at hm2
                       fperm hm2, hNgGe⟩, fun hrc1 => ?_⟩
    have hStp : steps.ult 256#64 = true ∧ rc = 0#32 := by
      dsimp only [rc1] at hrc1
      by_cases hs : steps.ult 256#64 = true
      · rw [ite_eq_right (fun h => h.1 hs)] at hrc1; exact ⟨hs, hrc1⟩
      · by_cases hr0 : rc = 0#32
        · rw [ite_eq_left ⟨hs, hr0⟩] at hrc1; cases hrc1
        · rw [ite_eq_right (fun h => hr0 h.2)] at hrc1; exact absurd hrc1 hr0
    have hV := hVer hStp.2 hStp.1
    rw [← hV]
    exact ⟨_, by unfold v2IndTcSliceMem LkDecodeTcStateData.mem at hm2; fperm hm2⟩
  unfold v2IndPosTail; dsimp only
  by_cases hc0 : cur ≠ 0#64
  · rw [ite_eq_left hc0]
    exact ⟨_, v2_pos_dec_extra_step hDec hc0 hPre fun _ H1 m1 hLe01 hPre1 =>
      hAfterCur H1 m1 hLe01 hPre1, fun _ _ h => h⟩
  · rw [ite_eq_right hc0]
    have hcEq : cur = 0#64 := Classical.not_not.mp hc0; subst hcEq
    have hPre' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))
      (fun q => by simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre
    exact hAfterCur H m (fun _ o _ ho => ⟨o, ho, rfl, rfl, rfl, rfl⟩) hPre'

private theorem zs2_le_trans_sub {H1 H2 H3 : LkHeapMap} {R1 R2 R3 : Bag}
    (h12 : LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2)
    (h23 : LkHeapLeOn (HeapReach H2 (rcSupp R2)) H2 H3)
    (hR1 : ∀ q, rcSupp R3 q → rcSupp R1 q) (hR2 : ∀ q, rcSupp R3 q → rcSupp R2 q) :
    LkHeapLeOn (HeapReach H1 (rcSupp R3)) H1 H3 :=
  let h12' := h12.anti fun _ => heapReach_mono_roots hR1
  LkHeapLeOn.trans h12' (h23.anti fun p hp => heapReach_mono_roots hR2
    (heapReach_mono_leOn_sub (heapClosed_reach H1 _) h12' (fun _ hq => TwoZoneReach.root hq) p hp))

private theorem zs2_arr_dom_eq {q a : BitVec 64} {xs ys : List (BitVec 64)}
    (hl : xs.length = ys.length) {G : Mem 64 → Prop} {mz : Mem 64}
    (hm : (array64 a xs ⋆ G) mz) (hk : ∀ m0, (array64 a ys ⋆ G) m0 → q ∈ m0) : q ∈ mz := by
  induction xs generalizing a ys G mz with
  | nil => cases ys <;> simp at hl; exact hk _ hm
  | cons x xs ihA =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [array64] at hm
      exact v2Obs_cell64_dom_eq a y x (F := array64 (a + 8#64) xs ⋆ G) mz (by fperm hm)
        fun mA hmA => ihA (Nat.succ.inj hl) (G := cell64 a y ⋆ G) (by fperm hmA)
          fun mB hmB => hk mB (by simp only [array64]; fperm hmB)

private theorem zs2_posLoop_ver
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx ngIdx nindices : BitVec 64}
    {par : List (BitVec 64)} {H : LkHeapMap} {ed : LkDecodeEnvData}
    {lctxN : List (BitVec 64)} {Rrest : Bag} {indNm pfxNm : LkName}
    {icE : LkExpr} {F : Mem 64 → Prop}
    (hTag : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_obj_tag" lkObjTagSpec)
    (hGet : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_ctor_get" lkCtorGetSpec)
    (hDec : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_dec" lkDecExtCoreSpec)
    (hInst : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_expr_instantiate1" v2ExprInst1Spec)
    (hMkLoc : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_v2_ind_mk_local_for" UnivV2SimpleIndSafeStOps.lkV2IndMkLocalForSpec)
    (hHasOcc : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_v2_ind_has_occ" lkV2IndHasOccSpec)
    (hValApp : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec)
    (hrtNe : rt ≠ 0#64) (hst4912 : st + 4912#64 ≠ 0#64) (hst168 : st + 168#64 ≠ 0#64)
    (hst192 : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hparL : par.length = 16) (hSav0 : LiveLctxChainMemSafe H lctxN lh)
    (hIndNm : LiveNameIn H indName indNm)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
      indName)
    (hIc : LiveExprIn H ic icE)
    (hIcR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
      ic)
    (hPfx : LiveNameIn H ngPfx pfxNm)
    (hPar : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length),
      ∃ fid, LiveExprIn H (par[j]'hjl) (.fvar fid) ∧ v2FvarInLctx H lctxN fid ∧
        HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
          (par[j]'hjl))
    (k : Nat) {cur lhC lnC ngC steps : BitVec 64} {teC : BitVec 32}
    {taC lctxNC : List (BitVec 64)} {HC : LkHeapMap} {extC : AllocMap}
    {tdC : LkDecodeTcStateData} {curE : LkExpr} {mC : Mem 64}
    (hStp : steps.toNat + k = 256) (htaC : taC.length = 32)
    (hngC : ngC.toNat + k ≤ 0xFFFFFFFF) (hNgGe : ngIdx.toNat ≤ ngC.toNat)
    (hCurNe : cur ≠ 0#64) (hCurL : LiveExprIn HC cur curE)
    (hLe0C : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H HC)
    (hPreC : v2IndTcPre st rt pool envRaw stRaw lhC lnC teC HC extC ed tdC lctxNC
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par taC F) mC) :
    v2IndPosLoop (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt
      (v2IndPosTail (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt lh ln (fun r m' =>
        (∃ ngV Rng, (cell64 (st + 192#64 + 8#64) ngV ⋆ Rng) m' ∧ ngIdx.toNat ≤ ngV.toNat) ∧
        (r.1 = 0#32 → ∃ Rv, (cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed.ver) ⋆ Rv) m')))
      k cur steps 0#32 mC := by
  induction k generalizing cur lhC lnC ngC steps teC taC lctxNC HC extC tdC curE mC with
  | zero =>
    unfold v2IndPosLoop
    have hNotLt : ¬ (steps.ult 256#64 = true) := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]; omega
    have hSavC : LiveLctxChainMemSafe HC lctxN lh :=
      zs1_lctx_mono hLe0C (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hSav0
    exact ⟨hNotLt, zs2_posTail_ver (lctxN0 := lctxN) hDec hNgGe
      (fun _ hlt => absurd hlt hNotLt) hSavC hPreC⟩
  | succ k' ih =>
    unfold v2IndPosLoop
    have hLt : steps.ult 256#64 = true := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]; omega
    rw [ite_eq_left hLt]
    have hCurRC : HeapReach HC (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lhC)
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))))) cur :=
      TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle, ↓reduceIte]
        omega)
    refine v2Call1_mono (v2ObsWire_tcWhnf_ver_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf
      hSemM hSemA hPreC hCurL hCurRC) fun w m1 ⟨te1, H1', ext1', td1', hPost1, hw0, hwNe⟩ => ?_
    have hPre1' := v2Obs_tcPost_to_tcPre hrtNe hst4912 hst168 hPost1
    have hPre1Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
      (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))) (fun q => by simp only [bagAdd]; omega) hPre1'
    refine ⟨_, v2_pos_dec_extra_step hDec hCurNe hPre1Sw fun _ H2' m2 hLe12' hPre2' => ?_,
      fun _ _ h => h⟩
    have hLe01' := zs2_le_trans_sub hLe0C hPost1.1.2 (fun _ h => h)
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
    have hLe02' : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H H2' :=
      zs2_le_trans_sub hLe01' hLe12' (fun _ h => h)
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
    have hSav2' : LiveLctxChainMemSafe H2' lctxN lh :=
      zs1_lctx_mono hLe02' (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hSav0
    by_cases hw : w = 0#64
    · rw [ite_eq_left hw]; subst hw
      have hm2 := hPre2'.2.2.2.2.2.2.2.2.2.2.2
      refine ⟨te1, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm2; fperm hm2, ?_⟩
      exact zs2_posTail_ver (lctxN0 := lctxN) hDec hNgGe (fun h0 _ => absurd h0 (hw0 rfl))
        hSav2' hPre2'
    rw [ite_eq_right hw]
    obtain ⟨_, hTd1Ver, wE, hwL1⟩ := hwNe hw
    have hwL2 : LiveExprIn H2' w wE := liveExprIn_mono_on hLe12' (heapClosed_reach H1' _)
      (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hw, bagSingle, ↓reduceIte]; omega))
      hwL1
    have hIndNm2 : LiveNameIn H2' indName indNm :=
      liveNameIn_mono_on hLe02' (heapClosed_reach H _)
        (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          hIndNmR) hIndNm
    let Rw2 := bagAdd td1'.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lhC)
      (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))))
    have hIndNmR2 : HeapReach H2' (rcSupp Rw2) indName :=
      heapReach_mono_roots (fun q hq => by simp only [Rw2, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02' (fun _ hq => TwoZoneReach.root hq)
          indName (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
            hIndNmR))
    have hwR2 : HeapReach H2' (rcSupp Rw2) w :=
      TwoZoneReach.root (by
        simp only [Rw2, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hw, bagSingle, ↓reduceIte]
        omega)
    have hm2 := hPre2'.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨pool, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm2; fperm hm2,
      ⟨indName, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm2; fperm hm2,
        ?_⟩⟩
    refine v2Call1_mono (v2Obs_call1_of_has
      (k := fun _ m3 => (LkTwoZoneExtInv rt H2' LkPersistMap.empty ext1' ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw lhC lnC te1 H2' ext1' ed td1'
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par taC F)) m3)
      hHasOcc ⟨H2', ext1', _, indNm, wE, _, hPre2'.2.2.2.2.2.2.2.2.1,
        hPre2'.2.2.2.2.2.2.2.2.2.2.1, hIndNm2, hIndNmR2, hwL2, hwR2, hm2,
        fun _ _ _ hm3 => hm3⟩) fun ho m3 hm3 => ?_
    have hPre3 : v2IndTcPre st rt pool envRaw stRaw lhC lnC te1 H2' ext1' ed td1' lctxNC
        (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par taC F) m3 :=
      ⟨hPre2'.1, hPre2'.2.1, hPre2'.2.2.1, hPre2'.2.2.2.1, hPre2'.2.2.2.2.1,
       hPre2'.2.2.2.2.2.1, hPre2'.2.2.2.2.2.2.1, hPre2'.2.2.2.2.2.2.2.1,
       hPre2'.2.2.2.2.2.2.2.2.1, hPre2'.2.2.2.2.2.2.2.2.2.1,
       hPre2'.2.2.2.2.2.2.2.2.2.2.1, hm3⟩
    by_cases hho2 : ho = 2#32
    · rw [ite_eq_left hho2]
      exact zs2_posTail_ver (lctxN0 := lctxN) hDec hNgGe (fun h0 _ => absurd h0 (by decide))
        hSav2' hPre3
    rw [ite_eq_right hho2]
    by_cases hho0 : ho = 0#32
    · rw [ite_eq_left hho0]
      exact zs2_posTail_ver (lctxN0 := lctxN) hDec hNgGe (fun _ _ => hTd1Ver) hSav2' hPre3
    rw [ite_eq_right hho0]
    have hLh3 : LkLiveHeapInv rt H2' m3 :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hm3) hPre3.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    refine v2Call1_mono (v2Obs_obj_tag_liveExpr hTag hLh3 hwL2) fun tag m4 ⟨hm4Eq, htag⟩ => ?_
    cases hm4Eq
    by_cases htg7 : tag = 7#32
    · rw [ite_eq_left htg7]
      obtain ⟨un, domE, bdE, bi, hwEq⟩ := htag.mp htg7; subst hwEq
      rcases hwL2 with ⟨_, domP, bdP, hcW, _, hDomL, hBdL⟩
      have ⟨eDom, _, _, hGetDom⟩ := v2_ctor_obj_cell64 (rt := rt) hcW (k := 1) (by simp) (by simp)
      have ⟨eBd, _, _, hGetBd⟩ := v2_ctor_obj_cell64 (rt := rt) hcW (k := 2) (by simp) (by simp)
      refine ⟨pool, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm3; fperm hm3,
        ⟨indName, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm3; fperm hm3,
          ?_⟩⟩
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun dom m5 => dom = domP ∧ m5 = m3) hGet
        (hGetDom (by decide) m3 hLh3 _ _ ⟨rfl, rfl⟩)) fun dom m5 ⟨hdomEq, hm5Eq⟩ => ?_
      cases hdomEq; cases hm5Eq
      refine v2Call1_mono (v2Obs_call1_of_has
        (k := fun _ m6 => (LkTwoZoneExtInv rt H2' LkPersistMap.empty ext1' ⋆
          v2IndTcSliceMem st rt pool envRaw stRaw lhC lnC te1 H2' ext1' ed td1'
            (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par taC F)) m6)
        hHasOcc ⟨H2', ext1', _, indNm, domE, _, hPre3.2.2.2.2.2.2.2.2.1,
          hPre3.2.2.2.2.2.2.2.2.2.2.1, hIndNm2, hIndNmR2, hDomL, TwoZoneReach.step hwR2 eDom,
          hm3, fun _ _ _ hm6 => hm6⟩) fun dho m6 hm6 => ?_
      have hPre6 : v2IndTcPre st rt pool envRaw stRaw lhC lnC te1 H2' ext1' ed td1' lctxNC
          (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par taC F) m6 :=
        ⟨hPre3.1, hPre3.2.1, hPre3.2.2.1, hPre3.2.2.2.1, hPre3.2.2.2.2.1, hPre3.2.2.2.2.2.1,
         hPre3.2.2.2.2.2.2.1, hPre3.2.2.2.2.2.2.2.1, hPre3.2.2.2.2.2.2.2.2.1,
         hPre3.2.2.2.2.2.2.2.2.2.1, hPre3.2.2.2.2.2.2.2.2.2.2.1, hm6⟩
      by_cases hdho2 : dho = 2#32
      · rw [ite_eq_left hdho2]
        exact zs2_posTail_ver (lctxN0 := lctxN) hDec hNgGe (fun h0 _ => absurd h0 (by decide))
          hSav2' hPre6
      rw [ite_eq_right hdho2]
      by_cases hdhoNe : dho ≠ 0#32
      · rw [ite_eq_left hdhoNe]
        exact zs2_posTail_ver (lctxN0 := lctxN) hDec hNgGe (fun h0 _ => absurd h0 (by decide))
          hSav2' hPre6
      rw [ite_eq_right hdhoNe]
      have hPfx2 : LiveNameIn H2' ngPfx pfxNm := liveNameIn_mono_on hLe02' (heapClosed_reach H _)
        (TwoZoneReach.root (by
          have hne := v2_pos_liveName_ne_zero hPfx
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle, ↓reduceIte]
          omega)) hPfx
      have hwL2' : LiveExprIn H2' w (.forallE un domE bdE bi) :=
        ⟨_, domP, bdP, hcW, ‹_›, hDomL, hBdL⟩
      let Rmk : Bag := bagAdd td1'.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr lh) Rrest)))
      let Fmk : Mem 64 → Prop := td1'.mem (H2', ext1') stRaw rt pool envRaw ⋆
        ed.mem (H2', ext1') envRaw ⋆ cell64 (st + 16#64) envRaw ⋆
        cell (t := i32) (st + 164#64) te1 ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
        cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) ic ⋆
        cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
        array64 (st + 2096#64) taC ⋆ F
      refine v2Call1_mono (v2Obs_call1_of_has
        (k := fun loc m7 => ∃ lh7 ln7 ng7 H7 lctxN7,
          LkHeapLeOn (HeapReach H2' (rcSupp (bagAdd (v2BagOfOptPtr lhC)
            (bagAdd (v2BagOfOptPtr ngPfx) Rmk)))) H2' H7 ∧
          (ng7 = ngC ∨ ng7 = ngC + 1#64) ∧ LiveLctxChainMemSafe H7 lctxN7 lh7 ∧
          v2HeapInv H7 (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr lh7)
            (bagAdd (v2BagOfOptPtr ngPfx) Rmk))) ∧
          (loc ≠ 0#64 → ∃ fid, LiveExprIn H7 loc (.fvar fid)) ∧
          (LkTwoZoneExtInv rt H7 LkPersistMap.empty ext1' ⋆ cell64 st rt ⋆
           sfLocalCtxMem (st + 168#64) lh7 ln7 pool ⋆ sfNameGenMem (st + 192#64) ngPfx ng7 ⋆
           Fmk) m7)
        hMkLoc ⟨rt, lhC, lnC, pool, ngPfx, ngC, H2', ext1', Rmk, lctxNC, pfxNm, un, domE, bdE,
          bi, Fmk, hPre6.2.2.1, hst192, by omega, hPre6.2.2.2.2.2.2.2.1, hPfx2, hwL2',
          TwoZoneReach.root (by
            simp only [Rmk, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hw, bagSingle,
              ↓reduceIte]; omega),
          v2HeapInv_weaken (fun q => by simp only [Rmk, bagAdd]; omega) hPre6.2.2.2.2.2.2.2.2.1,
          fun q c hq mx hmx => hPre6.2.2.2.2.2.2.2.2.2.2.1 q c hq mx
            (by dsimp only [Fmk] at hmx
                unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm hmx),
          by dsimp only [Fmk]
             unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm6; fperm hm6,
          fun loc H7 lh7 ln7 ng7 lctxN7 m7 a1 a2 a3 a4 a5 a6 =>
            ⟨lh7, ln7, ng7, H7, lctxN7, a1, a2, a3, a4,
              (fun hne => let ⟨fid, _, hfv, _⟩ := a5.2 hne; ⟨fid, hfv⟩), a6⟩⟩)
        fun loc m7 ⟨lh7, ln7, ng7, H7, lctxN7, hLe27, hNg7, hLc7, hInv7, hlocNe, hm7⟩ => ?_
      have hLe27All : LkHeapLeOn (HeapReach H2' (rcSupp Rw2)) H2' H7 :=
        hLe27.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [Rw2, Rmk, rcSupp, bagAdd] at hq ⊢; omega
      let Fsp7 := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te1 ⋆
        cell64 (st + 168#64 + 16#64) pool ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
        cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) ic ⋆
        cell64 (st + 192#64) ngPfx ⋆ cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
        array64 (st + 2096#64) taC ⋆ F
      have hSp7 : v2ExtFramedSplit ext1' 0#64 stRaw envRaw ed td1'
          (v2IndTcOuterMem st rt pool envRaw stRaw lh7 ln7 te1
            (v2IndPosExtraMem st pool nparams indName ic ngPfx ng7 nindices par taC F)) :=
        v2Obs_extSplit_dom_eq hPre6.2.2.2.2.2.2.2.2.2.1 fun q mx hmx hq =>
          v2Obs_cell64_dom_eq (st + 168#64) lhC lh7
            (F := cell64 (st + 168#64 + 8#64) ln7 ⋆ cell64 (st + 192#64 + 8#64) ng7 ⋆ Fsp7) mx
            (by dsimp only [Fsp7]; unfold v2IndTcOuterMem v2IndPosExtraMem sfLocalCtxMem
                  sfNameGenMem at hmx; fperm hmx) fun mA hmA =>
          v2Obs_cell64_dom_eq (st + 168#64 + 8#64) lnC ln7
            (F := cell64 (st + 168#64) lhC ⋆ cell64 (st + 192#64 + 8#64) ng7 ⋆ Fsp7) mA
            (by fperm hmA) fun mB hmB =>
          v2Obs_cell64_dom_eq (st + 192#64 + 8#64) ngC ng7
            (F := cell64 (st + 168#64) lhC ⋆ cell64 (st + 168#64 + 8#64) lnC ⋆ Fsp7) mB
            (by fperm hmB) fun mC hmC =>
            hq mC (by dsimp only [Fsp7] at hmC; unfold v2IndTcOuterMem v2IndPosExtraMem
                        sfLocalCtxMem sfNameGenMem; fperm hmC)
      by_cases hloc0 : loc = 0#64
      · rw [ite_eq_left hloc0]; subst hloc0
        have hInv7' : v2HeapInv H7 (bagAdd td1'.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh7)
            (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))))) :=
          v2HeapInv_weaken (fun q => by
            simp only [Rmk, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hInv7
        have hPre7 := zs1_tcPre_of_mkLoc hPre6
          (hLe27All.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [Rw2, rcSupp, bagAdd] at hq ⊢; omega) hLc7 hInv7' hSp7
          (by dsimp only [Fmk] at hm7; unfold v2IndTcOuterMem v2IndPosExtraMem; fperm hm7)
        have hLe07 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H H7 :=
          zs2_le_trans_sub hLe02' hLe27All (fun _ h => h)
            (fun q hq => by simp only [Rw2, rcSupp, bagAdd] at hq ⊢; omega)
        have hSav7 : LiveLctxChainMemSafe H7 lctxN lh :=
          zs1_lctx_mono hLe07 (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hSav0
        exact zs2_posTail_ver (lctxN0 := lctxN) hDec (by
          rcases hNg7 with rfl | rfl; exact hNgGe; rw [BitVec.toNat_add]; simp; omega)
          (fun h0 _ => absurd h0 (by decide)) hSav7 hPre7
      rw [ite_eq_right hloc0]
      obtain ⟨fid, hLocL7⟩ := hlocNe hloc0
      let Rmk7 := bagAdd td1'.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh7)
        (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))))
      have hInv7' : v2HeapInv H7 Rmk7 :=
        v2HeapInv_weaken (fun q => by simp only [Rmk7, Rmk, bagAdd]; omega) hInv7
      have hPre7 := zs1_tcPre_of_mkLoc hPre6
        (hLe27All.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [Rw2, rcSupp, bagAdd] at hq ⊢; omega) hLc7 hInv7' hSp7
        (by dsimp only [Fmk] at hm7; unfold v2IndTcOuterMem v2IndPosExtraMem; fperm hm7)
      have hLh7Live : LkLiveHeapInv rt H7 m7 :=
        lkTwoZoneExt_to_liveHeapInv (by fperm hm7) hInv7'.1.2.2.2.2.2.1
      have hcW7 : LkTwoZoneCtor H7 LkPersistMap.empty w 7 [_, domP, bdP] _ :=
        lkTwoZoneCtor_monoOn hLe27All.to_lkHeapMonoOn hwR2 hcW
      have ⟨eBd7, _, _, hGetBd7⟩ :=
        v2_ctor_obj_cell64 (rt := rt) hcW7 (k := 2) (by simp) (by simp)
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun bd m8 => bd = bdP ∧ m8 = m7) hGet
        (hGetBd7 (by decide) m7 hLh7Live _ _ ⟨rfl, rfl⟩)) fun bd m8 ⟨hbdEq, hm8Eq⟩ => ?_
      cases hbdEq; cases hm8Eq
      have hBdL7 : LiveExprIn H7 bdP bdE :=
        liveExprIn_mono_on hLe27All (heapClosed_reach H2' _) (TwoZoneReach.step hwR2 eBd) hBdL
      have hBdR7 : HeapReach H7 (rcSupp Rmk7) bdP :=
        TwoZoneReach.step (TwoZoneReach.root (by
          simp only [Rmk7, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hw, bagSingle, ↓reduceIte]
          omega)) eBd7
      have hLocR7 : HeapReach H7 (rcSupp Rmk7) loc :=
        TwoZoneReach.root (by
          simp only [Rmk7, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hloc0, bagSingle, ↓reduceIte]
          omega)
      refine v2Call1_mono (v2Obs_call1_of_has
        (k := fun nxt m9 => ∃ H9,
          LkHeapLeOn (HeapReach H7 (rcSupp Rmk7)) H7 H9 ∧
          v2HeapInv H9 (if nxt = 0#64 then Rmk7 else rcAdd1 Rmk7 nxt) ∧
          (nxt ≠ 0#64 → LiveExprIn H9 nxt (bdE.instantiatePure 0 [.fvar fid] false)) ∧
          (LkTwoZoneExtInv rt H9 LkPersistMap.empty ext1' ⋆
           v2IndTcSliceMem st rt pool envRaw stRaw lh7 ln7 te1 H7 ext1' ed td1'
             (v2IndPosExtraMem st pool nparams indName ic ngPfx ng7 nindices par taC F)) m9)
        hInst ⟨H7, ext1', _, bdE, .fvar fid, _, hInv7', hPre7.2.2.2.2.2.2.2.2.2.2.1, hBdL7,
          hBdR7, hLocL7, hLocR7, hPre7.2.2.2.2.2.2.2.2.2.2.2,
          fun nxt H9 m9 hle hInv9 hNL hm9 => ⟨H9, hle.anti (fun _ _ => trivial), hInv9, hNL, hm9⟩⟩)
        fun nxt m9 ⟨H9, hLe79, hInv9, hNxtL, hm9⟩ => ?_
      have hInv9' : v2HeapInv H9 (bagAdd td1'.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh7)
          (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr nxt)
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))))))) := by
        by_cases hn0 : nxt = 0#64
        · subst hn0; rw [ite_eq_left rfl] at hInv9
          exact v2HeapInv_weaken (fun q => by
            simp only [Rmk7, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hInv9
        · rw [ite_eq_right hn0] at hInv9
          have hEq : bagAdd td1'.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh7)
              (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr nxt)
                (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))))) =
              rcAdd1 Rmk7 nxt := by
            funext q; simp only [Rmk7, rcAdd1, bagAdd, v2BagOfOptPtr, ite_eq_right hn0, bagSingle]
            by_cases hq : q = nxt <;> simp [hq] <;> omega
          exact hEq ▸ hInv9
      have hPre9 := v2Obs_tcPre_of_heapStep_s1 hPre7
        (hLe79.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [Rmk7, rcSupp, bagAdd] at hq ⊢; omega) hInv9' hm9
      refine ⟨_, v2_pos_dec_extra_step hDec hloc0 hPre9 fun _ H10 m10 hLe910 hPre10 => ?_,
        fun _ _ h => h⟩
      refine ⟨_, v2_pos_dec_extra_step hDec hw hPre10 fun _ H11 m11 hLe1011 hPre11 => ?_,
        fun _ _ h => h⟩
      have hLe710 := zs2_le_trans_sub
        (R3 := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
        hLe79 hLe910
        (fun q hq => by simp only [Rmk7, rcSupp, bagAdd] at hq ⊢; omega)
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      have hLe711 : LkHeapLeOn (HeapReach H7 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H7 H11 :=
        zs2_le_trans_sub hLe710 hLe1011 (fun _ h => h)
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      have hLe07 := zs2_le_trans_sub hLe02' hLe27All (fun _ h => h)
        (fun q hq => by simp only [Rw2, rcSupp, bagAdd] at hq ⊢; omega)
      have hLe011 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H H11 :=
        zs2_le_trans_sub hLe07 hLe711 (fun _ h => h) (fun _ h => h)
      by_cases hnx0 : nxt = 0#64
      · rw [ite_eq_left hnx0]; subst hnx0
        have hSav11 : LiveLctxChainMemSafe H11 lctxN lh :=
          zs1_lctx_mono hLe011 (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hSav0
        exact zs2_posTail_ver (lctxN0 := lctxN) hDec (by
          rcases hNg7 with rfl | rfl; exact hNgGe; rw [BitVec.toNat_add]; simp; omega)
          (fun h0 _ => absurd h0 (by decide)) hSav11 hPre11
      rw [ite_eq_right hnx0]
      have hLe911Nxt : LkHeapLeOn (HeapReach H9 (rcSupp (bagAdd (v2BagOfOptPtr nxt) bagEmpty)))
          H9 H11 :=
        zs2_le_trans_sub hLe910 hLe1011
          (fun q hq => by simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega)
          (fun q hq => by simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega)
      have hNxt11 : LiveExprIn H11 nxt (bdE.instantiatePure 0 [.fvar fid] false) :=
        liveExprIn_mono_on hLe911Nxt (heapClosed_reach H9 _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hnx0, bagSingle, bagEmpty,
            ↓reduceIte]; omega)) (hNxtL hnx0)
      have hNg7B : ng7.toNat + k' ≤ 0xFFFFFFFF := by
        rcases hNg7 with rfl | rfl
        · omega
        · rw [BitVec.toNat_add]; simp; omega
      have hNg7Ge : ngIdx.toNat ≤ ng7.toNat := by
        rcases hNg7 with rfl | rfl; exact hNgGe; rw [BitVec.toNat_add]; simp; omega
      have hStp1 : (steps + 1#64).toNat + k' = 256 := by rw [BitVec.toNat_add]; simp; omega
      exact ih hStp1 htaC hNg7B hNg7Ge hnx0 hNxt11 hLe011 hPre11
    · rw [ite_eq_right htg7]
      have hIc2 : LiveExprIn H2' ic icE := liveExprIn_mono_on hLe02' (heapClosed_reach H _)
        (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hIcR) hIc
      have hIcR2 : HeapReach H2' (rcSupp Rw2) ic :=
        heapReach_mono_roots (fun q hq => by simp only [Rw2, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02'
            (fun _ hq => TwoZoneReach.root hq) ic
            (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hIcR))
      let Rva : Bag := bagAdd td1'.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lhC) (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))))
      let Fva : Mem 64 → Prop := td1'.mem (H2', ext1') stRaw rt pool envRaw ⋆
        ed.mem (H2', ext1') envRaw ⋆ cell64 (st + 16#64) envRaw ⋆
        sfLocalCtxMem (st + 168#64) lhC lnC pool ⋆ cell (t := i32) (st + 164#64) te1 ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        sfNameGenMem (st + 192#64) ngPfx ngC ⋆ F
      refine v2Call1_mono (v2Obs_call1_of_has
        (k := fun _ m5 => ∃ ta5, ta5.length = 32 ∧
          (LkTwoZoneExtInv rt H2' LkPersistMap.empty ext1' ⋆
           v2IndTcSliceMem st rt pool envRaw stRaw lhC lnC te1 H2' ext1' ed td1'
             (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta5 F)) m5)
        hValApp ⟨rt, pool, nparams, indName, ic, nindices, par, taC, [], H2', ext1', Rva,
          wE, icE, indNm, Fva, hnpLe, hniLe, hparL, htaC, (fun h => absurd rfl h),
          hPre3.2.2.2.2.2.2.2.2.1, hwL2, hwR2, hIc2, hIcR2, hIndNm2, hIndNmR2,
          (fun k hk hkl => let ⟨fid, h1, _, h3⟩ := hPar k hk hkl
            ⟨.fvar fid, liveExprIn_mono_on hLe02' (heapClosed_reach H _)
              (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) h3)
              h1,
             heapReach_mono_roots (fun q hq => by simp only [Rva, rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02'
                (fun _ hq => TwoZoneReach.root hq) _
                (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                  h3))⟩),
          fun q c hq mx hmx => hPre3.2.2.2.2.2.2.2.2.2.2.1 q c hq mx
            (by dsimp only [Fva] at hmx; simp only [↓reduceIte] at hmx
                unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm hmx),
          by dsimp only [Fva]; simp only [↓reduceIte]
             unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm3; fperm hm3,
          fun _ ta5 _ m5 _ hta5 _ _ hm5 => ⟨ta5, hta5, by
            dsimp only [Fva] at hm5; simp only [↓reduceIte] at hm5
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm hm5⟩⟩)
        fun vid m5 ⟨ta5, hta5, hm5⟩ => ?_
      have hSp5 : v2ExtFramedSplit ext1' 0#64 stRaw envRaw ed td1'
          (v2IndTcOuterMem st rt pool envRaw stRaw lhC lnC te1
            (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta5 F)) :=
        v2Obs_extSplit_dom_eq hPre3.2.2.2.2.2.2.2.2.2.1 fun q mx hmx hq =>
          zs2_arr_dom_eq (a := st + 2096#64) (G := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
              cell (t := i32) (st + 164#64) te1 ⋆ sfLocalCtxMem (st + 168#64) lhC lnC pool ⋆
              sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
              cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) ic ⋆
              sfNameGenMem (st + 192#64) ngPfx ngC ⋆ cell64 (st + 216#64) nindices ⋆
              array64 (st + 272#64) par ⋆ F) (hta5.trans htaC.symm)
            (by unfold v2IndTcOuterMem v2IndPosExtraMem at hmx; fperm hmx)
            fun mA hmA => hq mA (by unfold v2IndTcOuterMem v2IndPosExtraMem; fperm hmA)
      have hPre5 : v2IndTcPre st rt pool envRaw stRaw lhC lnC te1 H2' ext1' ed td1' lctxNC
          (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta5 F) m5 :=
        ⟨hPre3.1, hPre3.2.1, hPre3.2.2.1, hPre3.2.2.2.1, hPre3.2.2.2.2.1, hPre3.2.2.2.2.2.1,
         hPre3.2.2.2.2.2.2.1, hPre3.2.2.2.2.2.2.2.1, hPre3.2.2.2.2.2.2.2.2.1, hSp5,
         fun q c hq mx hmx => v2ExtFramed_of_split (H := H2') (rt := rt) (pool := pool) hSp5
           q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm5⟩
      exact zs2_posTail_ver (lctxN0 := lctxN) hDec hNgGe (fun _ _ => hTd1Ver) hSav2' hPre5

public section

/-- **Pure-Data `lk_v2_ind_check_positivity` `envVer` Preservation
(`v2All5ZeroHyp_checkPositivity_ver_of_canon`)**:
proves directly on `sfV2IndCanonPreEnv` that whenever `lk_v2_ind_check_positivity(st, t)` returns
`rc = 0#32`, `td'.envVer = lkTcEnvVerTag envRaw ed.ver` (for ANY `LiveExprIn H t tE`, ZERO
semantic positivity hypotheses!). -/
theorem v2All5ZeroHyp_checkPositivity_ver_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx ngIdx nindices t : BitVec 64}
    {te : BitVec 32} {par ta : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {Rrest : Bag} {indNm pfxNm : LkName}
    {icE tE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64}
    (hst192 : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hparL : par.length = 16) (htaL : ta.length = 32) (hngB : ngIdx.toNat + 256 ≤ 0xFFFFFFFF)
    (hIndNm : LiveNameIn H indName indNm)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
      indName)
    (hIc : LiveExprIn H ic icE)
    (hIcR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
      ic)
    (hPfx : LiveNameIn H ngPfx pfxNm)
    (hPar : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length),
      ∃ fid, LiveExprIn H (par[j]'hjl) (.fvar fid) ∧ v2FvarInLctx H lctxN fid ∧
        HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
          (par[j]'hjl))
    (ht : LiveExprIn H t tE)
    (htR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) t)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta F) m) :
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_check_positivity" [i64, i64] i32 (st, t, ())
      (fun rc m' => ∃ ng' te' ta' H' ext' td',
        ta'.length = 32 ∧ ng'.toNat ≤ ngIdx.toNat + 256 ∧ ngIdx.toNat ≤ ng'.toNat ∧
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H H' ∧
        (rc = 0#32 → td'.envVer = lkTcEnvVerTag envRaw ed.ver) ∧
        v2IndTcPre st rt pool envRaw stRaw lh ln te' H' ext' ed td' lctxN
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta' F) m') m := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hConj : v2ObsEnvConj Γc :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  obtain ⟨hRt, hE, _, _⟩ := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  rcases hRt with ⟨_, _, _, hTag, hGet, hInc, hDec, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec :=
    hE.2.2.2.2.2.2.2.2.2.2.2.1
  have hSafe := v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128
  have hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" UnivV2SimpleIndSafeStOps.lkV2IndMkLocalForSpec :=
    hSafe.2.2.2.2.2.2.2.2.2.1
  have hPosSafe : Γc.Has "lk_v2_ind_check_positivity" (lkV2IndCheckPositivitySpec rt pool) :=
    hSafe.2.2.2.2.2.2.2.2.2.2.1
  have hPosSound : Γc.Has "lk_v2_ind_check_positivity" (v2IndCheckPositivitySpec Γc) :=
    (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).2.2.2.2.1
  have hPosHelp := v2Obs_posHelperCallees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hHasOcc : Γc.Has "lk_v2_ind_has_occ" lkV2IndHasOccSpec := hPosHelp.2.2.2.1
  have hValApp : Γc.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec := hPosHelp.2.2.2.2.2.1
  -- Conjoin `hPosSafe` (gives full `v2IndTcPre` post) with a direct `v2IndCheckPositivitySpec`
  -- walk proving `rc = 0#32 → ∃ Rv, (cell64 (stRaw + 208#64) ... ⋆ Rv) m'`!
  have hSafeRun : v2Call1 Γc "lk_v2_ind_check_positivity" [i64, i64] i32 (st, t, ())
      (fun _ m' => ∃ ng' te' ta' H' ext' td',
        ta'.length = 32 ∧ ng'.toNat ≤ ngIdx.toNat + 256 ∧
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H H' ∧
        v2IndTcPre st rt pool envRaw stRaw lh ln te' H' ext' ed td' lctxN
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta' F) m') m :=
    v2Obs_call1_of_has hPosSafe ⟨envRaw, stRaw, lh, ln, te, nparams, indName, ic, ngPfx, ngIdx,
      nindices, par, ta, H, ext, ed, td, lctxN, Rrest, pfxNm, indNm, icE, tE, F,
      ⟨hst192, hngB, hnpLe, hniLe, hparL, htaL, hPfx, hIndNm,
        heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hIndNmR,
        hIc, heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hIcR,
        (fun k hk hkl => let ⟨fid, h1, _, h3⟩ := hPar k hk hkl
          ⟨.fvar fid, h1,
            heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) h3⟩),
        hPre⟩,
      ht, heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) htR,
      fun _ te' ng' ta' H' ext' td' m' ⟨hta', hng', hle', hPre'⟩ =>
        ⟨ng', te', ta', H', ext', td', hta', hng', hle'.2, hPre'⟩⟩
  have hVerRun : v2Call1 Γc "lk_v2_ind_check_positivity" [i64, i64] i32 (st, t, ())
      (fun rc m' =>
        (∃ ngV Rng, (cell64 (st + 192#64 + 8#64) ngV ⋆ Rng) m' ∧ ngIdx.toNat ≤ ngV.toNat) ∧
        (rc = 0#32 → ∃ Rv, (cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed.ver) ⋆ Rv) m')) m := by
    refine v2Obs_call1_of_has hPosSound ?_
    unfold v2IndCheckPositivitySpec; dsimp only
    have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
    have ⟨R0, hmSp⟩ : ∃ R0,
        (cell64 st rt ⋆ cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆ R0) m :=
      ⟨_, by
        unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm
        rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
          show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
          show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm; fperm hm⟩
    refine ⟨rt, _, by fperm hmSp, ⟨lh, _, by fperm hmSp, ⟨ln, _, by fperm hmSp, ?_⟩⟩⟩
    have hLhNe0 : lh ≠ 0#64 := by
      cases hPre.2.2.2.2.2.2.2.1 with | nil => decide | cons _ hc _ _ => exact hc.1
    have hLhLive : UnivTcWhnfDeepWpBase.LkLiveObjAtH H lh := by
      cases hPre.2.2.2.2.2.2.2.1 with
      | nil => exact Or.inr (Or.inl (by decide))
      | cons _ hc _ _ =>
        rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩
        · exact Or.inr (Or.inr ⟨o, ho⟩)
        · cases hp
    have hLhReach : lh = 0#64 ∨ isTaggedScalar lh = true ∨
        HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) lh := by
      cases hPre.2.2.2.2.2.2.2.1 with
      | nil => exact Or.inr (Or.inl (by decide))
      | cons _ hc _ _ =>
        right; right; exact TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1, bagSingle, ↓reduceIte]
          omega)
    refine ⟨_, v2_pos_inc_step hInc hLhNe0 hPre hLhLive hLhReach fun m1 hLe01 hPre1 => ?_,
      fun _ _ h => h⟩
    let H1 := H.incAtN lh 1
    have htNe : t ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 ht).1
    have ht1 : LiveExprIn H1 t tE := liveExprIn_mono_on hLe01 (heapClosed_reach H _)
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) htR) ht
    have htR1 : HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))))) t :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01 (fun _ hq => TwoZoneReach.root hq)
          t (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) htR))
    have htLive1 : UnivTcWhnfDeepWpBase.LkLiveObjAtH H1 t := by
      obtain ⟨_, _, _, _, _, hc⟩ := v2Obs_liveExpr_ctor_s1 ht1
      rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩
      · exact Or.inr (Or.inr ⟨o, ho⟩)
      · cases hp
    refine ⟨_, v2_pos_inc_step hInc htNe hPre1 htLive1
      (Or.inr (Or.inr htR1)) fun m2 hLe12 hPre2 => ?_, fun _ _ h => h⟩
    let H2 := H1.incAtN t 1
    have hLe02 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H H2 :=
      LkHeapLeOn.trans (hLe01.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (hLe12.anti fun p hp => heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H _)
            (hLe01.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (fun _ hq => TwoZoneReach.root hq) p hp))
    have ht2 : LiveExprIn H2 t tE := liveExprIn_mono_on hLe02 (heapClosed_reach H _)
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) htR) ht
    exact ⟨256, zs2_posLoop_ver deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hTag hGet hDec
      hInst hMkLoc hHasOcc hValApp hPre.1 hPre.2.1 hPre.2.2.1 hst192 hnpLe hniLe hparL
      hPre.2.2.2.2.2.2.2.1 hIndNm hIndNmR hIc hIcR hPfx hPar 256 (by decide) htaL hngB
      (Nat.le_refl _) htNe ht2 hLe02 hPre2⟩
  refine v2Call1_mono (v2Obs_call1_conj hConj hSafeRun hVerRun)
    fun rc m' ⟨⟨ng', te', ta', H', ext', td', hta', hng', hle', hPre'⟩, ⟨hNgV', hVer'⟩⟩ =>
    ⟨ng', te', ta', H', ext', td', hta', hng', ?_, hle', fun h0 => ?_, hPre'⟩
  · obtain ⟨ngV, Rng, hRng, hGe⟩ := hNgV'
    have hm' := hPre'.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨Rc1, hC1⟩ : ∃ R, (cell64 (st + 192#64 + 8#64) ng' ⋆ R) m' :=
      ⟨_, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem sfNameGenMem at hm'; fperm hm'⟩
    have hEq := Option.some.inj ((loadVal_cell64 hC1).symm.trans (loadVal_cell64 hRng))
    exact hEq ▸ hGe
  · obtain ⟨Rv, hRv⟩ := hVer' h0
    have hm' := hPre'.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨Rc2, hC2⟩ : ∃ R, (cell64 (stRaw + 208#64) td'.envVer ⋆ R) m' :=
      ⟨_, by unfold v2IndTcSliceMem LkDecodeTcStateData.mem at hm'; fperm hm'⟩
    exact Option.some.inj ((loadVal_cell64 hC2).symm.trans (loadVal_cell64 hRv))

end

#assert_std3 v2All5ZeroHypSt2
#assert_std3 v2All5ZeroHyp_stage2_walk
#assert_std3 v2All5ZeroHyp_checkPositivity_ver_of_canon

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypIndS2
