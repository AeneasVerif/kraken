/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage3Tele
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Master Stage-3 Check-Ctors Extraction
(`SingleFile/UnivV2IndObsStage3Main`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`,
`0` `maxHeartbeats`, `0` new `structure`/`inductive`/`class`/`abbrev .*Hyp`) full compiled
observation walk and `v2IndStagesObs.3` extraction for **Stage 3 (`lk_v2_ind_check_ctors`)**:

1. **Full Compiled `lk_v2_ind_check_ctors` Walk (`v2Obs_checkCtors_walk`) — ZERO `hSpecTriv`,
   ZERO assumed single-constructor wrapper**:
   - Steps temp `axInfo` entry insert (`lk_cval_mk` -> `lk_ax_val_mk` -> `lk_cinfo_mk_ax` ->
     `lk_env_add_const` -> `lk_dec`), outer `v2IndCheckCtorsLoop` (`v2Obs_ctorDupLoop_walk` +
     `v2Obs_env_contains_aligned` on `lkenvTmp` + `lk_name_eq` vs `rnm` +
     `v2Obs_ctorOnFresh_walk`), and `v2IndCheckCtorsEnd` (`lk_env_erase` restoring `lkenv`).
2. **Exact `v2IndStagesObs.3` Extraction (`v2Obs_stage3_check_ctors_castB`,
   `v2Obs_stage3_check_ctors`)**:
   - Conjoins caller `Q2`, `MR 159`'s `lkV2IndCheckCtorsSpec`, and `v2Obs_checkCtors_walk` via
     `v2ObsEnvConj Γc`, discharging `v2Stage3CheckOk` and full Stage-4-ready `V2IndObsSt3`!
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "LeanQbe.T.Arm64" || s.startsWith "Kraken.AArch64" ||
    s.startsWith "LeanQbe.T.X86" || s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "architecture-specific import leaked into UnivV2IndObsStage3Main: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage3Main

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsData Core.ProofsTwoZone Core.ProofsCoreAlgName
open Core.ProofsCoreAlgLevel Core.ProofsCoreAlgLevel2
open Env.Spec Env.ProofsUpstreamBase Env.ProofsEnv Env.ProofsDeclCtors
open Env.QuotProofs Env.AddDeclProofs Env.InductiveCicBridge Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open TypeChecker.EngineProofs
open Kernel SimpleInductV2 Wp
open FullWpCanon FullWpL1Env2 FullWpL2Api FullWpL3Plain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivAddDeclIndWpBase
open UnivTcCicEnvWpBase (liveNameIn_to_upNameAt liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn liveLevelsIn_mono_on liveExprIn_liveObjAtH)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSoundCtors UnivV2SimpleIndSoundTop
open UnivV2SimpleIndExtractTop
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState
open UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeStOps
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeChecks1
open UnivV2SimpleIndSafeCheckCtorsBase
open UnivV2SimpleIndSafeTop
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1
open UnivV2IndObsStage1Loop UnivV2IndObsStage1Walk UnivV2IndObsStage12
open UnivV2IndObsStage3Base UnivV2IndObsStage3Pos UnivV2IndObsStage3Walk
open UnivV2IndObsStage3TeleBase UnivV2IndObsStage3Tele

/-! ## 1. Pure Helpers & Stage-3 Postcondition Assembly -/

private theorem v2Obs_lkenv_setConst_ne {lkenv : LkEnv} {ci : LkConstInfo} {nm : LkName}
    (hne : nm ≠ ci.name) : (lkenv.setConst ci).find? nm = lkenv.find? nm := by
  unfold LkEnv.find? LkEnv.setConst
  simp only [List.find?_cons]
  have hbeq : (ci.name == nm) = false := beq_eq_false_iff_ne.mpr hne.symm
  simp only [hbeq]
  congr 1
  generalize lkenv.constants = xs
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    by_cases hp : p.1 == ci.name
    · have hpeq : p.1 = ci.name := eq_of_beq hp
      have hne' : (p.1 == nm) = false := by rw [beq_eq_false_iff_ne, hpeq]; exact hne.symm
      simp only [List.filter_cons, List.find?_cons, bne, hp, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, hne']
      exact ih
    · have hne' : (p.1 != ci.name) = true := by simp [bne, hp]
      simp only [List.filter_cons, hne', ↓reduceIte, List.find?_cons]
      by_cases hpm : p.1 == nm <;> simp [hpm, ih]

private theorem v2Obs_lkenv_setConst_self {lkenv : LkEnv} {ci : LkConstInfo} :
    (lkenv.setConst ci).find? ci.name = some ci := by
  unfold LkEnv.find? LkEnv.setConst; simp

private theorem v2Obs_cc_post_of_err_rc {Γc : Env} {st rt pool envRaw indName : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {R : Bag}
    {lkIt : LkInductiveType} {F : Mem 64 → Prop} {m : Mem 64} {rc : BitVec 32}
    {P : Post [i32]}
    (hErase : Γc.Has "lk_env_erase" v2EnvEraseSpec)
    (hEnv : sfSafeEnvInv (H, ext) envRaw envData) (hAr : v2EnvRecArityOk (H, ext) envData)
    (hNm : LiveNameIn H indName lkIt.name) (hNmR : HeapReach H (rcSupp R) indName)
    (hInv : v2HeapInv H (bagAdd envData.bag R))
    (hFr : LkExtFramed ext (envData.mem (H, ext) envRaw ⋆ cell64 (st + 8#64) pool ⋆
      cell64 (st + 16#64) envRaw ⋆ cell64 (st + 64#64) indName ⋆ F))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envData.mem (H, ext) envRaw ⋆
      cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆ cell64 (st + 64#64) indName ⋆ F) m)
    (hErrP : ∀ m', P (rc, ()) m') :
    v2IndCheckCtorsEnd Γc st rt P rc m := by
  unfold v2IndCheckCtorsEnd
  refine ⟨pool, _, by fperm hm, ⟨envRaw, _, by fperm hm, ⟨indName, _, by fperm hm, ?_⟩⟩⟩
  dsimp only
  refine ⟨_, hErase (rt, pool, envRaw, indName, ()) m (fun _ m' => P (rc, ()) m') _
    ⟨H, ext, R, lkIt.name, envData,
     cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆ cell64 (st + 64#64) indName ⋆ F,
     hEnv, hAr, hNm, hNmR, hInv,
     fun q c hq mx hmx => hFr q c hq mx (by fperm hmx),
     by fperm hm,
     fun _ _ _ m' _ _ _ _ _ _ _ _ => hErrP m'⟩,
    fun _ _ h => h⟩

private theorem v2Obs_upNameAt_of_twoZone_s3m {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R : Bag} {nm : LkName} {F : Mem 64 → Prop} {m : Mem 64}
    (hInv : v2HeapInv H R) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hNm : LiveNameIn H p nm) (hNmR : HeapReach H (rcSupp R) p) :
    UpNameAt m p nm := by
  have hLh : LkLiveHeapInv rt H m := lkTwoZoneExt_to_liveHeapInv hm hInv.1.2.2.2.2.2.1
  have hSub := v2HeapInv_strictSub hInv
  let Hsub := UnivMpzBoundLeBase.lkHeapReachPart H (rcSupp R)
  have hLeP : LkHeapLeOn (HeapReach H (rcSupp R)) H Hsub := fun q o hq hH =>
    ⟨o, by unfold Hsub UnivMpzBoundLeBase.lkHeapReachPart; rw [ite_eq_left hq]; exact hH,
      rfl, rfl, rfl, rfl⟩
  have hLhS := UnivMpzBoundLeCache.lkLiveHeapInv_of_sub hLh hSub.1
  exact liveNameIn_to_upNameAt hLhS hSub.2.1
    (liveNameIn_mono_on hLeP (heapClosed_reach H _) hNmR hNm)

private theorem v2Obs_bagOfArrPrefix_pos {arr : List (BitVec 64)} {n i : Nat}
    (hi : i < n) (hil : i < arr.length) (hne : arr[i]'hil ≠ 0#64) :
    0 < v2BagOfArrPrefix n arr (arr[i]'hil) := by
  induction n generalizing arr i with
  | zero => omega
  | succ n ih =>
    cases arr with
    | nil => simp at hil
    | cons a tl =>
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hne ⊢
        simp only [v2BagOfArrPrefix, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle, ↓reduceIte]
        omega
      | succ i' =>
        simp only [List.getElem_cons_succ] at hne ⊢
        simp only [v2BagOfArrPrefix, bagAdd]
        have := ih (arr := tl) (i := i') (by omega) (by simp at hil; omega) hne
        omega

public section

/-- Pure-`Prop` Stage-3 semantic postcondition combining `v2Stage3CheckOkCastB` and
`V2IndObsSt3`. -/
@[expose] def v2ObsStage3TargetPost (InBound : Nat → Prop) (budSub : VBudget)
    (env : Spec.VEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (rt pool st : BitVec 64) (lps : List LkName) (lkIt : LkInductiveType)
    (params indices : List VExpr) (resLvl : VLevel) (okInd : List Nat → Prop)
    (isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool) : Post [i32] :=
  fun r m3 =>
    r.1 = 0#32 →
      ∃ vCtors : List VInductCtor,
        v2Stage3CheckOkCastB InBound budSub env oc lkenv lps lkIt params indices resLvl vCtors
          okInd isRecB isImpredB isKB hasProjsB hasLEB ∧
        V2IndObsSt3 env lkenv rt pool st lps lkIt params indices resLvl vCtors okInd
          isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m3

/-- Assemble full `v2Stage3CheckOkCastB` and `V2IndObsSt3Sem` directly from the per-constructor
`V2IndObsCtorChecked` witnesses, freshness checks, `seen_ctors` nodup check, `V2IndObsHookGuard`,
and `V2IndObsCanonHooksOk`! -/
theorem v2Obs_assemble_stage3_ok {InBound : Nat → Prop} {budSub : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {okInd : List Nat → Prop} {isRecB isImpredB isKB hasProjsB hasLEB : Bool}
    (hFresh : EnvFreshAligned lkenv env)
    (hNd : lps.Nodup)
    (hIndAbs : lkenv.find? lkIt.name = none)
    (hRecAbs : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none)
    (hCtorNmsNd : (lkIt.ctors.map LkConstructor.name).Nodup)
    (hCtorsFresh : ∀ c ∈ lkIt.ctors,
      lkenv.find? c.name = none ∧ c.name ≠ lkIt.name ∧
      lkNameToVName c.name ≠ (lkNameToVName lkIt.name).mkRec)
    (hHook : V2IndObsHookGuard env lkenv lps params.length lkIt)
    (hIndTr : TrExprS env lkenv lps .empty lkIt.type
      (VExpr.foralls (params ++ indices) (.sort resLvl)))
    (hLen : vCtors.length = lkIt.ctors.length)
    (hEach : ∀ (ci : Nat) (h1 : ci < lkIt.ctors.length) (h2 : ci < vCtors.length),
      V2IndObsCtorChecked InBound budSub env oc lkenv lps lkIt params indices resLvl okInd
        isRecB isImpredB isKB hasProjsB hasLEB (lkIt.ctors[ci]'h1) (vCtors[ci]'h2))
    (hCanonHooks :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      V2IndObsCanonHooksOk env vd) :
    v2Stage3CheckOkCastB InBound budSub env oc lkenv lps lkIt params indices resLvl vCtors
      okInd isRecB isImpredB isKB hasProjsB hasLEB ∧
    V2IndObsSt3Sem env lkenv lps lkIt params indices resLvl vCtors isKB hasLEB := by
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  have hNamesEq : vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name) := by
    apply List.ext_getElem (by simp [hLen])
    intro ci h1 h2
    simp only [List.getElem_map]
    exact (hEach ci (by simp at h2; exact h2) (by simp at h1; exact h1)).1
  have hVNmsNd : (lkIt.ctors.map (fun c => lkNameToVName c.name)).Nodup := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hij hEq
    simp only [List.getElem_map] at hEq
    have hNe := (List.pairwise_iff_getElem.mp hCtorNmsNd) i j (by simpa using hi)
      (by simpa using hj) hij
    simp only [List.getElem_map] at hNe
    exact hNe (lkNameToVName_inj hEq)
  have hNoQ : ∀ c ∈ vCtors, c.name ≠ vNameQuot ∧ c.name ≠ vNameQuotMk := by
    intro c hc
    obtain ⟨ci, hci, rfl⟩ := List.mem_iff_getElem.mp hc
    have hciL : ci < lkIt.ctors.length := hLen ▸ hci
    rw [(hEach ci hciL hci).1]
    exact hHook.2.2.1 (lkIt.ctors[ci]'hciL) (List.getElem_mem hciL)
  have hIsKFields : isKB = true → ∀ c ∈ vCtors, c.fields = [] := by
    intro hk c hc
    obtain ⟨ci, hci, rfl⟩ := List.mem_iff_getElem.mp hc
    exact (hEach ci (hLen ▸ hci) hci).2.1 hk
  have hIsRecF : isRecB = false → vd.isRec = false := by
    intro hnr
    refine v2Obs_isRec_false_of_fields_noOcc (vd := vd) (vIt := vIt) rfl fun c hc f hf => ?_
    obtain ⟨ci, hci, rfl⟩ := List.mem_iff_getElem.mp hc
    have h0 := (hEach ci (hLen ▸ hci) hci).2.2.1 hnr f hf
    exact (v2Obs_hasIndOcc_ctors_irrel lps.length params indices resLvl hasLEB isKB
      (lkNameToVName lkIt.name) [] vCtors f).symm.trans h0
  have hIdxNo : ∀ c ∈ vCtors, ∀ idx ∈ c.indices, vd.hasIndOcc idx = false := by
    intro c hc idx hidx
    obtain ⟨ci, hci, rfl⟩ := List.mem_iff_getElem.mp hc
    have h0 := (hEach ci (hLen ▸ hci) hci).2.2.2.1 idx hidx
    exact (v2Obs_hasIndOcc_ctors_irrel lps.length params indices resLvl hasLEB isKB
      (lkNameToVName lkIt.name) [] vCtors idx).symm.trans h0
  have hIdxLenV : ∀ c ∈ vCtors, c.indices.length = indices.length := by
    intro c hc
    obtain ⟨ci, hci, rfl⟩ := List.mem_iff_getElem.mp hc
    exact (hEach ci (hLen ▸ hci) hci).2.2.2.2.1
  have hFUniv : ∀ c ∈ vCtors, ∀ i < c.fields.length,
      isImpredB = false →
        (c.fieldSorts.getD i .zero).LE resLvl ∨
        (hasLEB = false ∧ hasProjsB = false ∧ resLvl.IsZero) := by
    intro c hc i hi himp
    obtain ⟨ci, hci, rfl⟩ := List.mem_iff_getElem.mp hc
    exact (hEach ci (hLen ▸ hci) hci).2.2.2.2.2.1 i hi himp
  have hWfbAll : ∀ us, us.length = lps.length → okInd us →
      let v := fun i => us.getD i 0
      let budInd := addIndTypesBudget budSub vd okInd
      ∀ c ∈ vCtors,
        V2IndObsCtorFieldsWFCastB InBound budInd vd (vd.addIndTypes env) oc v 0 params.reverse
          c.fields c.fieldSorts ∧
        ∃ A, HasTypeCastB InBound budInd (vd.addIndTypes env) oc lps.length v
          (c.fields.reverse ++ params.reverse)
          (VExpr.apps (.const vIt.name vd.indLvls)
            (VExpr.bvars params.length c.fields.length ++ c.indices)) A := by
    intro us hlenU hokU; dsimp only; intro c hc
    obtain ⟨ci, hci, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨hfc0, A, hret0⟩ := (hEach ci (hLen ▸ hci) hci).2.2.2.2.2.2.1 us hlenU hokU
    exact ⟨v2Obs_ctorFieldsWFCastB_ctors_irrel (cs2 := vCtors) hfc0, A, hret0⟩
  have hLeAdd : env.LE (vd.addIndTypes env) := by
    refine ⟨fun nm ci h => ?_, fun _ hdf => hdf⟩
    simp only [VInductDecl.addIndTypes, vd, List.foldl_cons, List.foldl_nil, Spec.VEnv.addConstRaw]
    by_cases hEq : nm = vIt.name
    · subst hEq
      have hNone : env.constants (lkNameToVName lkIt.name) = none := hFresh lkIt.name hIndAbs
      rw [hNone] at h; cases h
    · rw [ite_eq_right hEq]; exact h
  refine ⟨⟨hNamesEq, hVNmsNd,
      fun c hc => let ⟨h1, h2, h3⟩ := hCtorsFresh c hc
        ⟨h1, fun h => h2 (lkNameToVName_inj h), h3⟩,
      hNoQ, hIsKFields, hIsRecF, hIdxNo, hIdxLenV, hFUniv, hWfbAll, hCanonHooks⟩,
    ⟨hNd, hIndAbs, hRecAbs, hCtorNmsNd, hCtorsFresh, hNamesEq,
      trExprS_mono_env hLeAdd (fun _ _ h => h) hIndTr,
      fun ci lkC vC hlkC hvC => ?_⟩⟩
  have hciL : ci < lkIt.ctors.length := (List.getElem?_eq_some_iff.mp hlkC).1
  have hciV : ci < vCtors.length := (List.getElem?_eq_some_iff.mp hvC).1
  have hEqL : lkIt.ctors[ci]'hciL = lkC := by
    rw [List.getElem?_eq_getElem hciL] at hlkC; exact Option.some.inj hlkC
  have hEqV : vCtors[ci]'hciV = vC := by
    rw [List.getElem?_eq_getElem hciV] at hvC; exact Option.some.inj hvC
  have he := hEach ci hciL hciV
  rw [hEqL, hEqV] at he
  exact ⟨he.1.symm, he.2.2.2.2.2.2.2.1⟩

/-- Spatial permutation bridging `V2IndObsFullSt2`'s `v2CtExtraMem` + `v2ObsStage36TailMem`
layout to `MR 159`'s `v2CcExtraMem` layout for `lkV2IndCheckCtorsSpec`. -/
theorem v2Obs_st2_to_ccExtra_eq {st lparams origTy lv rl rn ctors nctors indType elimLvl
    nparams : BitVec 64} {isNz isImp isK hasPrj hasEta hasLE isRec : BitVec 32}
    {idx0 min0 added0 seen0 : List (BitVec 64)} {F : Mem 64 → Prop} :
    v2CtExtraMem st lparams origTy lv rl rn isNz nparams
      (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
       cell64 (st + 120#64) elimLvl ⋆ cell (t := i32) (st + 140#64) isImp ⋆
       cell (t := i32) (st + 144#64) isK ⋆ cell (t := i32) (st + 148#64) hasPrj ⋆
       cell (t := i32) (st + 152#64) hasEta ⋆ cell (t := i32) (st + 156#64) hasLE ⋆
       cell (t := i32) (st + 160#64) isRec ⋆
       v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F) =
    v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen0
      (cell64 (st + 96#64) lv ⋆ cell (t := i32) (st + 136#64) isNz ⋆
       cell64 (st + 208#64) nparams ⋆ cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
       cell64 (st + 120#64) elimLvl ⋆ cell (t := i32) (st + 144#64) isK ⋆
       cell (t := i32) (st + 152#64) hasEta ⋆ cell (t := i32) (st + 160#64) isRec ⋆
       cell64 (st + 224#64) 0#64 ⋆ cell64 (st + 232#64) 0#64 ⋆ cell64 (st + 240#64) 0#64 ⋆
       cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 256#64) 0#64 ⋆ cell64 (st + 264#64) 0#64 ⋆
       array64 (st + 400#64) idx0 ⋆ array64 (st + 528#64) min0 ⋆
       array64 (st + 1040#64) added0 ⋆ v2ObsRecScratchMem st F) := by
  funext m; apply propext
  unfold v2CtExtraMem v2CcExtraMem v2ObsStage36TailMem
  constructor <;> intro h <;> fperm h

end

/-! ## 2. Outer Constructor Loop & Full Stage-3 Check-Ctors Walk (ZERO `hSpecTriv`) -/

private theorem v2Obs_checkCtors_end_step {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lparams nparams indName origTy ctors ic ngPfx nindices
      rl rn lh' ln' ngX : BitVec 64}
    {isImp' hasPrj' hasLE' rcX teX : BitVec 32}
    {par' lctxN' taX seenX : List (BitVec 64)}
    {H2 HX : LkHeapMap} {extX : AllocMap} {envData7 : LkDecodeEnvData}
    {tdX : LkDecodeTcStateData} {Rrest : Bag}
    {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {okInd : List Nat → Prop}
    {okV : List LkName → Prop} {isRecB isImpredB isKB hasProjsB hasLEB : Bool}
    {invHInd : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOkInd : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {Fcc : Mem 64 → Prop} {mX : Mem 64} {Γc : Env} {ngBase : BitVec 64}
    (hCal : V2IndObsStage3Callees InBound budSub env oc lkenv rt pool lps lkIt params indices
      resLvl okInd okV isKB hasLEB invHInd lctxOkInd Γc)
    (hIndNm2 : LiveNameIn H2 indName lkIt.name)
    (hIndNmR2 : HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) indName)
    (htaX : taX.length = 32) (hseenX : seenX.length = 64)
    (hLeX : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))) H2 HX)
    (hPreX : v2IndTcPre st rt pool envRaw stRaw lh' ln' teX HX extX envData7 tdX lctxN'
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngX nindices par' taX
        (v2CcExtraMem st lparams origTy ctors rl rn isImp' hasPrj' hasLE' seenX Fcc)) mX)
    (hOkX : rcX = 0#32 → ngBase.toNat ≤ ngX.toNat ∧ ngX.toNat + 2700000 ≤ 0xFFFFFFFF ∧
      V2IndObsEnvTableAligned mX envData7
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) ∧
      ∃ vCtors : List VInductCtor,
        v2Stage3CheckOkCastB InBound budSub env oc lkenv lps lkIt params indices resLvl vCtors
          okInd isRecB isImpredB isKB hasProjsB hasLEB ∧
        V2IndObsSt3Sem env lkenv lps lkIt params indices resLvl vCtors isKB hasLEB ∧
        (∀ c ∈ lkIt.ctors, nparams.toNat ≤ v2ForallArity c.type ∧
          v2ForallArity c.type ≤ nparams.toNat + 64) ∧
        ∀ k (hk : k < lkIt.ctors.length) (hkl : k < seenX.length),
          LiveNameIn HX (seenX[k]'hkl) (lkIt.ctors[k]'hk).name ∧
          HeapReach HX (rcSupp (bagAdd (v2BagOfOptPtr lh')
            (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) (seenX[k]'hkl)) :
    let Rkeep := bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
    v2IndCheckCtorsEnd Γc st rt
      (fun r m3 => r.1 = 0#32 →
        ∃ vCtors : List VInductCtor,
          v2Stage3CheckOkCastB InBound budSub env oc lkenv lps lkIt params indices resLvl vCtors
            okInd isRecB isImpredB isKB hasProjsB hasLEB ∧
          V2IndObsSt3Sem env lkenv lps lkIt params indices resLvl vCtors isKB hasLEB ∧
          ∃ (ng3 : BitVec 64) (te3 : BitVec 32) (ta3 seen3 : List (BitVec 64))
            (H3 : LkHeapMap) (ext3 : AllocMap) (envData3 : LkDecodeEnvData)
            (td3 : LkDecodeTcStateData),
            ta3.length = 32 ∧ seen3.length = 64 ∧
            ngBase.toNat ≤ ng3.toNat ∧ ng3.toNat + 2700000 ≤ 0xFFFFFFFF ∧
            LkHeapLeOn (HeapReach H2 (rcSupp Rkeep)) H2 H3 ∧
            (∀ c ∈ lkIt.ctors, nparams.toNat ≤ v2ForallArity c.type ∧
              v2ForallArity c.type ≤ nparams.toNat + 64) ∧
            (∀ k (hk : k < lkIt.ctors.length) (hkl : k < seen3.length),
              LiveNameIn H3 (seen3[k]'hkl) (lkIt.ctors[k]'hk).name ∧
              HeapReach H3 (rcSupp Rkeep) (seen3[k]'hkl)) ∧
            v2IndTcPre st rt pool envRaw stRaw lh' ln' te3 H3 ext3 envData3 td3 lctxN'
              (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
              (v2IndPosExtraMem st pool nparams indName ic ngPfx ng3 nindices par' ta3
                (v2CcExtraMem st lparams origTy ctors rl rn isImp' hasPrj' hasLE' seen3 Fcc)) m3 ∧
            V2IndObsEnvTableAligned m3 envData3 lkenv) rcX mX := by
  have hCal' := hCal
  rcases hCal' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hErase, _, _, _, _, _, _,
    hEraseAl, _, _, _, _⟩
  let Rkeep := bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
  let RnonEnv := bagAdd tdX.bag Rkeep
  have hInvX : v2HeapInv HX (bagAdd envData7.bag RnonEnv) := by
    have hEq : bagAdd envData7.bag RnonEnv = bagAdd tdX.bag (bagAdd envData7.bag Rkeep) := by
      funext q; simp only [RnonEnv, Rkeep, bagAdd]; omega
    exact hEq ▸ hPreX.2.2.2.2.2.2.2.2.1
  have hIndNmX : LiveNameIn HX indName lkIt.name :=
    liveNameIn_mono_on hLeX (heapClosed_reach H2 _) hIndNmR2 hIndNm2
  have hIndNmRX : HeapReach HX (rcSupp RnonEnv) indName :=
    heapReach_mono_roots (fun q hq => by simp only [RnonEnv, Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLeX
        (fun _ hq => TwoZoneReach.root hq) indName hIndNmR2)
  let Fend := tdX.mem (HX, extX) stRaw rt pool envRaw ⋆
    cell64 st rt ⋆ cell (t := i32) (st + 164#64) teX ⋆ sfLocalCtxMem (st + 168#64) lh' ln' pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    cell64 (st + 48#64) nparams ⋆ cell64 (st + 104#64) ic ⋆
    sfNameGenMem (st + 192#64) ngPfx ngX ⋆ cell64 (st + 216#64) nindices ⋆
    array64 (st + 272#64) par' ⋆ array64 (st + 2096#64) taX ⋆
    cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 112#64) rl ⋆ cell64 (st + 128#64) rn ⋆
    cell (t := i32) (st + 140#64) isImp' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
    cell (t := i32) (st + 156#64) hasLE' ⋆ Fcc
  have hmX : (LkTwoZoneExtInv rt HX LkPersistMap.empty extX ⋆ envData7.mem (HX, extX) envRaw ⋆
      cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆ cell64 (st + 64#64) indName ⋆
      array64 (st + 1584#64) seenX ⋆ Fend) mX := by
    have hm := hPreX.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm
    dsimp only [Fend]; fperm hm
  have hFrX : LkExtFramed extX (envData7.mem (HX, extX) envRaw ⋆ cell64 (st + 8#64) pool ⋆
      cell64 (st + 16#64) envRaw ⋆ cell64 (st + 64#64) indName ⋆
      array64 (st + 1584#64) seenX ⋆ Fend) := fun q c hq mx hmx =>
    hPreX.2.2.2.2.2.2.2.2.2.2.1 q c hq mx (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem
      dsimp only [Fend] at hmx; fperm hmx)
  by_cases hrc0 : rcX = 0#32
  · subst hrc0
    obtain ⟨hngXGe, hngXBd, hAlX, vCtors, hChk, hSem3, hArOk, hSeenLiveX⟩ := hOkX rfl
    unfold v2IndCheckCtorsEnd
    refine ⟨pool, _, by fperm hmX, ⟨envRaw, _, by fperm hmX, ⟨indName, _, by fperm hmX, ?_⟩⟩⟩
    dsimp only
    refine v2Call_mono (hEraseAl
        (F := cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆ cell64 (st + 64#64) indName ⋆
          array64 (st + 1584#64) seenX ⋆ Fend)
        hPreX.2.2.2.1 hPreX.2.2.2.2.2.1 hIndNmX hIndNmRX hInvX
        (fun q c hq mx hmx => hFrX q c hq mx (by fperm hmx)) (by fperm hmX) hAlX rfl)
      fun _ m3 ⟨H3, envData3, hLe3, hesEq, hEnv3, hAr3, hInv3, _, hm3, hAl3⟩ _ => ?_
    have hLeX3_k : LkHeapLeOn (HeapReach HX (rcSupp Rkeep)) HX H3 :=
      hLe3.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [RnonEnv, rcSupp, bagAdd] at hq ⊢; omega) hp
    have hLe23_k : LkHeapLeOn (HeapReach H2 (rcSupp Rkeep)) H2 H3 :=
      LkHeapLeOn.trans hLeX (hLeX3_k.anti fun p hp =>
        heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLeX
          (fun _ hq => TwoZoneReach.root hq) p hp)
    have hPre3 : v2IndTcPre st rt pool envRaw stRaw lh' ln' teX H3 extX envData3 tdX lctxN'
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngX nindices par' taX
          (v2CcExtraMem st lparams origTy ctors rl rn isImp' hasPrj' hasLE' seenX Fcc)) m3 := by
      have hInv3' : v2HeapInv H3 (bagAdd tdX.bag (bagAdd envData3.bag Rkeep)) := by
        have hEq : bagAdd envData3.bag RnonEnv = bagAdd tdX.bag (bagAdd envData3.bag Rkeep) := by
          funext q; simp only [RnonEnv, Rkeep, bagAdd]; omega
        exact hEq ▸ hInv3
      have hTc3 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hPreX.2.2.2.2.1
        (lkDecodePreservesOn_of_heapLeOn
          (hLe3.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [RnonEnv, rcSupp, bagAdd] at hq ⊢; omega) hp)
          fun _ _ _ h => h)
      have hLctx3 := v2_ct_lctx_mono_bag hLe3 (fun q =>
        by simp only [RnonEnv, Rkeep, bagAdd]; omega)
        hPreX.2.2.2.2.2.2.2.1
      have hSp3 : v2ExtFramedSplit extX 0#64 stRaw envRaw envData3 tdX
          (v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' teX
            (v2IndPosExtraMem st pool nparams indName ic ngPfx ngX nindices par' taX
              (v2CcExtraMem st lparams origTy ctors rl rn isImp' hasPrj' hasLE' seenX Fcc))) := by
        intro q c hq
        rcases hPreX.2.2.2.2.2.2.2.2.2.1 q c hq with h | h | h | ⟨hne, rfl⟩ | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · rw [← hesEq] at hne ⊢; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hne, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      have hm3' : (LkTwoZoneExtInv rt H3 LkPersistMap.empty extX ⋆
          v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' teX H3 extX envData3 tdX
            (v2IndPosExtraMem st pool nparams indName ic ngPfx ngX nindices par' taX
              (v2CcExtraMem st lparams origTy ctors rl rn isImp' hasPrj' hasLE' seenX Fcc))) m3 :=
                by
        have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := HX) (HB := H3))
          (by dsimp only [Fend] at hm3; fperm hm3 :
            (tdX.mem (HX, extX) stRaw rt pool envRaw ⋆ _) m3)
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem; fperm h1
      exact ⟨hPreX.1, hPreX.2.1, hPreX.2.2.1, hEnv3, hTc3, hAr3, hPreX.2.2.2.2.2.2.1, hLctx3,
        hInv3', hSp3,
        fun q c hq mx hmx => v2ExtFramed_of_split (H := H3) (rt := rt) (pool := pool)
          hSp3 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm3'⟩
    exact ⟨vCtors, hChk, hSem3, ngX, teX, taX, seenX, H3, extX, envData3, tdX, htaX, hseenX,
      hngXGe, hngXBd, hLe23_k, hArOk,
      fun k hk hkl => ⟨liveNameIn_mono_on hLeX3_k (heapClosed_reach HX _)
          (hSeenLiveX k hk hkl).2 (hSeenLiveX k hk hkl).1,
        heapReach_mono_leOn_sub (heapClosed_reach HX _) hLeX3_k
          (fun _ hq => TwoZoneReach.root hq) _ (hSeenLiveX k hk hkl).2⟩,
      hPre3, hAl3⟩
  · exact v2Obs_cc_post_of_err_rc (R := RnonEnv) (F := array64 (st + 1584#64) seenX ⋆ Fend)
      hErase hPreX.2.2.2.1 hPreX.2.2.2.2.2.1 hIndNmX hIndNmRX hInvX
      (fun q c hq mx hmx => hFrX q c hq mx (by fperm hmx)) (by fperm hmX)
      fun _ h0 => absurd h0 hrc0

private theorem v2Obs_checkCtors_loop {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lparams nparams indName origTy ctors ic ngPfx nindices
      rl rn lh' ln' : BitVec 64}
    {isImp' hasPrj' hasLE' : BitVec 32} {par' lctxN' : List (BitVec 64)}
    {H2 : LkHeapMap} {envData7 : LkDecodeEnvData} {Rrest : Bag}
    {lps : List LkName} {lkIt : LkInductiveType} {pfxNm : LkName} {uRes : LkLevel}
    {params indices : List VExpr} {resLvl : VLevel} {okInd : List Nat → Prop}
    {okV : List LkName → Prop} {isRecB isImpredB isKB hasProjsB hasLEB : Bool}
    {parFids : List LkName}
    {invHInd : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOkInd : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {Fcc : Mem 64 → Prop} {Γc : Env} {ngBase : BitVec 64}
    (hFresh : EnvFreshAligned lkenv env)
    (hCal : V2IndObsStage3Callees InBound budSub env oc lkenv rt pool lps lkIt params indices
      resLvl okInd okV isKB hasLEB invHInd lctxOkInd Γc)
    (hParamAl : V2IndObsCtorParamAlign env lkenv lps lkIt params indices resLvl isKB hasLEB)
    (hLctxEmpty : ∀ {H' lctxN' lh'}, LiveLctxChainMemSafe H' lctxN' lh' →
      lctxOkInd H' lctxN' lh' .empty)
    (hNd : lps.Nodup) (hIndAbs : lkenv.find? lkIt.name = none)
    (hRecAbs : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none)
    (hst192 : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hncLe : lkIt.ctors.length ≤ 64)
    (hParLen : nparams.toNat = params.length) (hIdxLen : nindices.toNat = indices.length)
    (hparL : par'.length = 16) (hFidsL : parFids.length = nparams.toNat) (hParNd : parFids.Nodup)
    (hImpIff : (isImp' ≠ 0#32) ↔ isImpredB = true)
    (hPrjIff : (hasPrj' ≠ 0#32) ↔ hasProjsB = true)
    (hLEIff : (hasLE' ≠ 0#32) ↔ hasLEB = true)
    (hImpZero : isImpredB = true → resLvl.IsZero)
    (hIsKArity : isKB = true → ∀ c ∈ lkIt.ctors, v2ForallArity c.type ≤ nparams.toNat)
    (hNoRecDom : isRecB = false → ∀ c ∈ lkIt.ctors, ∀ d, v2Obs_inForallDom c.type d →
      v2Obs_lkExprHasOcc lkIt.name d = false)
    (hResTr : lkLevelToVLevel lps uRes = some resLvl)
    (hIndTr : TrExprS env lkenv lps .empty lkIt.type
      (VExpr.foralls (params ++ indices) (.sort resLvl)))
    (hHook : V2IndObsHookGuard env lkenv lps nparams.toNat lkIt)
    (hLps2 : LiveLpsIn H2 lparams lps)
    (hLpsR2 : HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) lparams)
    (hIndNm2 : LiveNameIn H2 indName lkIt.name)
    (hIndNmR2 : HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) indName)
    (hIc2 : LiveExprIn H2 ic (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR2 : HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) ic)
    (hRl2 : LiveLevelIn H2 rl uRes)
    (hRlR2 : HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) rl)
    (hRn2 : LiveNameIn H2 rn (LkName.str lkIt.name "rec".toUTF8.toList))
    (hRnR2 : HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) rn)
    (hPfx2 : LiveNameIn H2 ngPfx pfxNm)
    (hPar2 : ∀ j (_hj : j < nparams.toNat) (hjl : j < par'.length) (hjf : j < parFids.length),
      LiveExprIn H2 (par'[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      v2FvarInLctx H2 lctxN' (parFids[j]'hjf) ∧
      HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr lh')
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) (par'[j]'hjl))
    (hParDom2 :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∃ parDomEs : List LkExpr, parDomEs.length = params.length ∧
        ∀ k (hk : k < params.length) (hkf : k < parFids.length) (hkd : k < parDomEs.length),
          v2ObsLctxFvarTy H2 lctxN' (parFids[k]'hkf) (parDomEs[k]'hkd) ∧
          TrExprS (vd0.addIndTypes env)
            (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps
            ⟨((parFids.take k).zip (params.take k)).reverse.map (fun p => (some p.1, .vlam p.2))⟩
            (parDomEs[k]'hkd) (params[k]'hk))
    (hNdL2 : v2ObsLctxNoDup H2 lctxN')
    (hLctx2 : LiveLctxChainMemSafe H2 lctxN' lh') :
    let Rkeep := bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
    let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
    let onEnd := v2IndCheckCtorsEnd Γc st rt
      (fun r m3 => r.1 = 0#32 →
        ∃ vCtors : List VInductCtor,
          v2Stage3CheckOkCastB InBound budSub env oc lkenv lps lkIt params indices resLvl vCtors
            okInd isRecB isImpredB isKB hasProjsB hasLEB ∧
          V2IndObsSt3Sem env lkenv lps lkIt params indices resLvl vCtors isKB hasLEB ∧
          ∃ (ng3 : BitVec 64) (te3 : BitVec 32) (ta3 seen3 : List (BitVec 64))
            (H3 : LkHeapMap) (ext3 : AllocMap) (envData3 : LkDecodeEnvData)
            (td3 : LkDecodeTcStateData),
            ta3.length = 32 ∧ seen3.length = 64 ∧
            ngBase.toNat ≤ ng3.toNat ∧ ng3.toNat + 2700000 ≤ 0xFFFFFFFF ∧
            LkHeapLeOn (HeapReach H2 (rcSupp Rkeep)) H2 H3 ∧
            (∀ c ∈ lkIt.ctors, nparams.toNat ≤ v2ForallArity c.type ∧
              v2ForallArity c.type ≤ nparams.toNat + 64) ∧
            (∀ k (hk : k < lkIt.ctors.length) (hkl : k < seen3.length),
              LiveNameIn H3 (seen3[k]'hkl) (lkIt.ctors[k]'hk).name ∧
              HeapReach H3 (rcSupp Rkeep) (seen3[k]'hkl)) ∧
            v2IndTcPre st rt pool envRaw stRaw lh' ln' te3 H3 ext3 envData3 td3 lctxN'
              (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
              (v2IndPosExtraMem st pool nparams indName ic ngPfx ng3 nindices par' ta3
                (v2CcExtraMem st lparams origTy ctors rl rn isImp' hasPrj' hasLE' seen3 Fcc)) m3 ∧
            V2IndObsEnvTableAligned m3 envData3 lkenv)
    ∀ (csRem : List LkConstructor) (csP seen_n ngCur : BitVec 64)
      (rcCur teCur : BitVec 32) (taCur seenCur : List (BitVec 64))
      (HI : LkHeapMap) (extI : AllocMap) (tdI : LkDecodeTcStateData)
      (vAcc : List VInductCtor) (mI : Mem 64),
      let seenPrefix := lkIt.ctors.take seen_n.toNat
      (hSum : seen_n.toNat + csRem.length = lkIt.ctors.length) →
      lkIt.ctors.drop seen_n.toNat = csRem →
      vAcc.length = seen_n.toNat →
      taCur.length = 32 → seenCur.length = 64 →
      LkHeapLeOn (HeapReach H2 (rcSupp Rkeep)) H2 HI →
      (rcCur = 0#32 →
        ngBase.toNat ≤ ngCur.toNat ∧ ngCur.toNat + csRem.length * 16448 + 2700000 ≤ 0xFFFFFFFF ∧
        V2IndObsEnvTableAligned mI envData7 lkenvTmp ∧
        (seenPrefix.map LkConstructor.name).Nodup ∧
        (∀ c ∈ seenPrefix, lkenv.find? c.name = none ∧ c.name ≠ lkIt.name ∧
          lkNameToVName c.name ≠ (lkNameToVName lkIt.name).mkRec) ∧
        (∀ k (hk : k < seen_n.toNat) (hkl : k < seenCur.length),
          LiveNameIn HI (seenCur[k]'hkl) (lkIt.ctors[k]'(by omega)).name ∧
          HeapReach HI (rcSupp Rkeep) (seenCur[k]'hkl)) ∧
        (∀ ci (h1 : ci < seen_n.toNat) (h2 : ci < vAcc.length),
          V2IndObsCtorChecked InBound budSub env oc lkenv lps lkIt params indices resLvl okInd
            isRecB isImpredB isKB hasProjsB hasLEB (lkIt.ctors[ci]'(by omega)) (vAcc[ci]'h2))) →
      LkListRealizes HI LkPersistMap.empty (LkConstructor.Realizes HI LkPersistMap.empty)
        csRem csP →
      HeapReach HI (rcSupp Rkeep) csP →
      v2IndTcPre st rt pool envRaw stRaw lh' ln' teCur HI extI envData7 tdI lctxN'
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngCur nindices par' taCur
          (v2CcExtraMem st lparams origTy ctors rl rn isImp' hasPrj' hasLE' seenCur Fcc)) mI →
      v2IndCheckCtorsLoop Γc st rt onEnd csRem.length csP seen_n rcCur mI := by
  have hCal' := hCal
  rcases hCal' with ⟨hPosCal, hS1Cal, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hCtorNm, hCtorTy, _, _, _, _, _, _, _, hCanonHooks⟩
  rcases hPosCal with ⟨_, _, _, _, _, _, hIsSc, _, hGet, hNameEq, _, _, _⟩
  have hEnvCont := hS1Cal.2.2.2.2.2.1
  let Rkeep := bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  dsimp only
  intro csRem; induction csRem with
  | nil =>
    intro csP seen_n ngCur rcCur teCur taCur seenCur HI extI tdI vAcc mI
      hSum _ hvAccL htaL' hseenL' hLe2I hAcc hCsL _ hPreI
    have h1 : csP = 1#64 := hCsL; subst h1
    dsimp only [List.length, v2IndCheckCtorsLoop]
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc m' => sc = 1#32 ∧ m' = mI) hIsSc
      (by dsimp only [lkIsScalarSpec, show isTaggedScalar 1#64 = true by decide, ↓reduceIte]
          exact ⟨rfl, rfl⟩)) fun sc m' ⟨hsc, hm'⟩ => ?_
    cases hsc; cases hm'
    refine ⟨Or.inl (by decide), v2Obs_checkCtors_end_step hCal hIndNm2 hIndNmR2 htaL' hseenL'
      hLe2I hPreI fun hrc0 => ?_⟩
    have hSnEq : seen_n.toNat = lkIt.ctors.length := by simp at hSum; omega
    obtain ⟨hNgGe, hNgB, hAlI, hCtorNd, hCtorsFr, hSeenL, hEachC⟩ := hAcc hrc0
    rw [hSnEq, List.take_length] at hCtorNd hCtorsFr
    have hLenV : vAcc.length = lkIt.ctors.length := by omega
    have hNamesEq : vAcc.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name) := by
      apply List.ext_getElem (by simp [hLenV])
      intro ci h1 h2; simp only [List.getElem_map]
      exact (hEachC ci (by simp at h2; omega) (by simp at h1; exact h1)).1
    obtain ⟨hSt3Chk, hSt3Sem⟩ := v2Obs_assemble_stage3_ok hFresh hNd hIndAbs hRecAbs hCtorNd
      hCtorsFr (hParLen ▸ hHook) hIndTr hLenV
      (fun ci h1 h2 => hEachC ci (by omega) h2) (hCanonHooks vAcc hNamesEq)
    refine ⟨hNgGe, by simp at hNgB; omega, hAlI, vAcc, hSt3Chk, hSt3Sem, fun c hc => ?_,
      fun k hk hkl => hSeenL k (by omega) hkl⟩
    obtain ⟨ci, hci, rfl⟩ := List.mem_iff_getElem.mp hc
    have hAr := (hEachC ci (by omega) (by omega)).2.2.2.2.2.2.2
    omega
  | cons c0 csTl ih =>
    intro csP seen_n ngCur rcCur teCur taCur seenCur HI extI tdI vAcc mI
      hSum hDrop hvAccL htaL' hseenL' hLe2I hAcc hCsL hCsR hPreI
    rcases hCsL with ⟨c0P, tlP, hcCons, ⟨cnmP, t0P, hcCtor, hCnmL, hT0L⟩, hTlL⟩
    dsimp only [List.length, v2IndCheckCtorsLoop]
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc m' => sc = 0#32 ∧ m' = mI) hIsSc
      (by dsimp only [lkIsScalarSpec]; rw [hcCons.2.1]; exact ⟨rfl, rfl⟩)) fun sc m' ⟨hsc, hm'⟩ =>
        ?_
    cases hsc; cases hm'
    by_cases hrc0 : rcCur = 0#32
    · subst hrc0
      rw [ite_eq_left ⟨rfl, rfl⟩]
      have hLhI : LkLiveHeapInv rt HI mI :=
        lkTwoZoneExt_to_liveHeapInv (by have hm := hPreI.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
          (LkTwoZoneExtInv rt HI LkPersistMap.empty extI ⋆ _) mI)
          hPreI.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
      have ⟨hedC0, _, _, hGetC0⟩ := v2_ctor_obj_cell64 (rt := rt) hcCons (k :=
        0) (by simp) (by simp)
      have ⟨hedTl, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCons (k := 1) (by simp) (by simp)
      have ⟨hedCnm, _, hGetCnm, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCtor (k :=
        0) (by simp) (by simp)
      have ⟨hedT0, _, hGetT0, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCtor (k :=
        1) (by simp) (by simp)
      have hCnmR : HeapReach HI (rcSupp Rkeep) cnmP :=
        TwoZoneReach.step (TwoZoneReach.step hCsR hedC0) hedCnm
      have hT0R : HeapReach HI (rcSupp Rkeep) t0P :=
        TwoZoneReach.step (TwoZoneReach.step hCsR hedC0) hedT0
      have hTlR : HeapReach HI (rcSupp Rkeep) tlP := TwoZoneReach.step hCsR hedTl
      refine v2Obs_call1_of_has hGet (hGetC0 (by decide) mI hLhI _ _ ?_)
      refine v2Obs_call1_of_has hCtorNm (hGetCnm mI hLhI _ _ ?_)
      refine v2Obs_call1_of_has hCtorTy (hGetT0 mI hLhI _ _ ?_)
      have hSnLt : seen_n.toNat < lkIt.ctors.length := by simp at hSum; omega
      have hc0Eq : lkIt.ctors[seen_n.toNat]'hSnLt = c0 := by
        have h1 := List.drop_eq_getElem_cons hSnLt
        rw [hDrop] at h1; exact (List.cons.inj h1).1.symm
      have hc0Mem : c0 ∈ lkIt.ctors := hc0Eq ▸ List.getElem_mem hSnLt
      obtain ⟨hNgGe, hNgB, hAlI, hPrevNd, hPrevFr, hSeenLiveI, hPrevChk⟩ := hAcc rfl
      -- 1. Dup scan `v2IndCtorDupLoop` (`kd = seen_n.toNat`)
      let RallI := bagAdd tdI.bag (bagAdd envData7.bag Rkeep)
      let Fdup := tdI.mem (HI, extI) stRaw rt pool envRaw ⋆ envData7.mem (HI, extI) envRaw ⋆
        cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) teCur ⋆
        sfLocalCtxMem (st + 168#64) lh' ln' pool ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) ic ⋆
        sfNameGenMem (st + 192#64) ngPfx ngCur ⋆ cell64 (st + 216#64) nindices ⋆
        array64 (st + 272#64) par' ⋆ array64 (st + 2096#64) taCur ⋆
        cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆
        cell64 (st + 112#64) rl ⋆ cell64 (st + 128#64) rn ⋆
        cell (t := i32) (st + 140#64) isImp' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
        cell (t := i32) (st + 156#64) hasLE' ⋆ Fcc
      have hmDup : (LkTwoZoneExtInv rt HI LkPersistMap.empty extI ⋆ cell64 (st + 8#64) pool ⋆
          array64 (st + 1584#64) seenCur ⋆ Fdup) mI := by
        have hm := hPreI.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm
        dsimp only [Fdup]; fperm hm
      let seenNms := (lkIt.ctors.take seen_n.toNat).map LkConstructor.name
      refine ⟨seen_n.toNat, v2Obs_ctorDupLoop_walk (R := RallI) (F := Fdup) (seenNms := seenNms)
        hNameEq hPreI.2.2.2.2.2.2.2.2.1 hseenL' (by simp [seenNms]; omega) (by omega)
        (fun j hj hjl => by
          have hj1 : j < seen_n.toNat := by simp [seenNms] at hj; omega
          have hget : seenNms[j]'hj = (lkIt.ctors[j]'(by omega)).name := by
            simp [seenNms, List.getElem_take]
          rw [hget]
          exact ⟨(hSeenLiveI j hj1 hjl).1,
            heapReach_mono_roots (fun q hq =>
              by simp only [RallI, Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
              (hSeenLiveI j hj1 hjl).2⟩)
        hCnmL (heapReach_mono_roots (fun q hq =>
          by simp only [RallI, Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hCnmR)
        seen_n.toNat 0#64 mI _ (Nat.zero_le _) (by simp) hmDup
        (by unfold v2IndCtorAfterDup; rw [ite_eq_left (by decide)]
            exact v2Obs_checkCtors_end_step (rcX := 13#32) hCal hIndNm2 hIndNmR2 htaL' hseenL'
              hLe2I hPreI fun h => absurd h (by decide))
        fun hNotDup => ?_⟩
      -- 2. `v2IndCtorAfterDup`: `lk_env_contains` on `lkenvTmp`, `lk_name_eq` vs `rn`
      unfold v2IndCtorAfterDup; rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
      refine ⟨pool, _, by
          have hm := hPreI.2.2.2.2.2.2.2.2.2.2.2
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm,
        ⟨envRaw, _, by
          have hm := hPreI.2.2.2.2.2.2.2.2.2.2.2
          unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm, ?_⟩⟩
      dsimp only
      have hUpCnm := v2Obs_upNameAt_of_twoZone_s3m hPreI.2.2.2.2.2.2.2.2.1
        (by have hm := hPreI.2.2.2.2.2.2.2.2.2.2.2; fperm hm) hCnmL
        (heapReach_mono_roots (fun q hq =>
          by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hCnmR)
      refine v2Call1_mono (v2Obs_call1_of_has
        (k := fun ec m' => m' = mI ∧ (ec = 0#32 → lkenvTmp.find? c0.name = none)) hEnvCont
        (v2Obs_env_contains_aligned hPreI.2.2.2.1
          (by have hm := hPreI.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm; fperm hm)
          hUpCnm hAlI)) fun ec mEc ⟨hmEc, hEc0⟩ => ?_
      cases hmEc
      by_cases hec : ec ≠ 0#32
      · rw [ite_eq_left hec]
        exact v2Obs_checkCtors_end_step (rcX := 2#32) hCal hIndNm2 hIndNmR2 htaL' hseenL' hLe2I
          hPreI fun h => absurd h (by decide)
      · rw [ite_eq_right hec]
        have hTmpNone : lkenvTmp.find? c0.name = none := hEc0 (Classical.not_not.mp hec)
        have hc0NeInd : c0.name ≠ lkIt.name := fun heq => by
          rw [heq] at hTmpNone
          have hSome : lkenvTmp.find? lkIt.name = some _ := v2Obs_lkenv_setConst_self
          rw [hSome] at hTmpNone; cases hTmpNone
        have hc0Fresh : lkenv.find? c0.name = none := by
          rwa [v2Obs_lkenv_setConst_ne hc0NeInd] at hTmpNone
        refine ⟨pool, _, by
            have hm := hPreI.2.2.2.2.2.2.2.2.2.2.2
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm,
          ⟨rn, _, by
            have hm := hPreI.2.2.2.2.2.2.2.2.2.2.2
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm; fperm hm,
            ?_⟩⟩
        dsimp only
        have hRnI : LiveNameIn HI rn (LkName.str lkIt.name "rec".toUTF8.toList) :=
          liveNameIn_mono_on hLe2I (heapClosed_reach H2 _) hRnR2 hRn2
        have hUpRn := v2Obs_upNameAt_of_twoZone_s3m hPreI.2.2.2.2.2.2.2.2.1
          (by have hm := hPreI.2.2.2.2.2.2.2.2.2.2.2; fperm hm) hRnI
          (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe2I
              (fun _ hq => TwoZoneReach.root hq) rn hRnR2))
        refine v2Call1_mono (v2Obs_call1_of_has
          (k := fun eqr m' => m' = mI ∧
            eqr = if c0.name = LkName.str lkIt.name "rec".toUTF8.toList then 1#32 else 0#32)
          hNameEq ⟨c0.name, LkName.str lkIt.name "rec".toUTF8.toList, hUpCnm, hUpRn, ⟨rfl, rfl⟩⟩)
          fun eqr m' ⟨hm', heqr⟩ => ?_
        cases hm'
        by_cases hc0Rec : c0.name = LkName.str lkIt.name "rec".toUTF8.toList
        · rw [ite_eq_left hc0Rec] at heqr; subst heqr; rw [ite_eq_left (by decide)]
          exact v2Obs_checkCtors_end_step (rcX := 2#32) hCal hIndNm2 hIndNmR2 htaL' hseenL' hLe2I
            hPreI fun h => absurd h (by decide)
        · rw [ite_eq_right hc0Rec] at heqr; subst heqr; rw [ite_eq_right (by decide)]
          have hc0NeRec : lkNameToVName c0.name ≠ (lkNameToVName lkIt.name).mkRec := by
            intro heq; apply hc0Rec
            have h1 := congrArg vNameToLkName heq
            rw [vNameToLkName_lkNameToVName, ← lkMkRecName_eq_vNameMkRec] at h1
            exact h1
          -- 3. Constructive single-constructor walk `v2Obs_ctorOnFresh_walk`!
          have hParI : ∀ j (_hj : j < nparams.toNat) (hjl : j < par'.length)
              (hjf : j < parFids.length),
              LiveExprIn HI (par'[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
              v2FvarInLctx HI lctxN' (parFids[j]'hjf) ∧
              HeapReach HI (rcSupp Rkeep) (par'[j]'hjl) := fun j hj hjl hjf =>
            ⟨liveExprIn_mono_on hLe2I (heapClosed_reach H2 _) (hPar2 j hj hjl hjf).2.2
              (hPar2 j hj hjl hjf).1,
             v2FvarInLctx_mono hLe2I hLctx2 (fun hne => by
               cases hLctx2 with
               | nil => exact absurd rfl hne
               | cons _ hc _ _ =>
                 exact TwoZoneReach.root (by
                   simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
                   simp only [bagSingle, ↓reduceIte]; omega)) (hPar2 j hj hjl hjf).2.1,
             heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe2I
               (fun _ hq => TwoZoneReach.root hq) _ (hPar2 j hj hjl hjf).2.2⟩
          have hSn1 : (seen_n + 1#64).toNat = seen_n.toNat + 1 := by
            rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : seen_n.toNat + 1 < 2 ^ 64)]
          have hDrop' : lkIt.ctors.drop (seen_n + 1#64).toNat = csTl := by
            rw [hSn1]
            have h1 := List.drop_eq_getElem_cons hSnLt
            rw [hDrop] at h1; exact (List.cons.inj h1).2.symm
          have hTake' : lkIt.ctors.take (seen_n + 1#64).toNat =
              lkIt.ctors.take seen_n.toNat ++ [c0] := by
            rw [hSn1, List.take_succ_eq_append_getElem hSnLt, hc0Eq]
          have hLhRk2 : lh' ≠ 1#64 → HeapReach H2 (rcSupp Rkeep) lh' := fun hne => by
            cases hLctx2 with
            | nil => exact absurd rfl hne
            | cons _ hc _ _ =>
              exact TwoZoneReach.root (by
                simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
                simp only [bagSingle, ↓reduceIte]; omega)
          have hParDomI :
              let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
              let vd0 : VInductDecl :=
                { uvars := lps.length, params := params, types := [vIt0], level := resLvl
                , largeElim := hasLEB, isK := isKB }
              ∃ parDomEs : List LkExpr, parDomEs.length = params.length ∧
                ∀ k (hk : k < params.length) (hkf : k < parFids.length) (hkd : k < parDomEs.length),
                  v2ObsLctxFvarTy HI lctxN' (parFids[k]'hkf) (parDomEs[k]'hkd) ∧
                  TrExprS (vd0.addIndTypes env)
                    (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps
                    ⟨((parFids.take k).zip (params.take k)).reverse.map
                      (fun p => (some p.1, .vlam p.2))⟩
                    (parDomEs[k]'hkd) (params[k]'hk) := by
            obtain ⟨pds, hpdsL, hpd⟩ := hParDom2
            exact ⟨pds, hpdsL, fun k hk hkf hkd =>
              ⟨v2ObsLctxFvarTy_mono hLe2I hLctx2 hLhRk2 (hpd k hk hkf hkd).1, (hpd k hk hkf hkd).2⟩⟩
          have hNdLI : v2ObsLctxNoDup HI lctxN' :=
            v2ObsLctxNoDup_mono hLe2I hPreI.2.2.2.2.2.2.2.2.1.1.1 hLctx2 hLhRk2 hNdL2
          refine v2Obs_ctorOnFresh_walk hCal hParamAl hLctxEmpty hc0Mem hNd hst192 hnpLe hniLe
            hParLen hIdxLen hparL htaL' hseenL' (by omega) hFidsL hParNd
            (by simp only [List.length_cons] at hNgB; omega)
            hImpIff hPrjIff hLEIff hImpZero (fun hk => hIsKArity hk c0 hc0Mem)
            (fun hnr => hNoRecDom hnr c0 hc0Mem) hResTr
            (liveLpsIn_mono_on hLe2I (heapClosed_reach H2 _) hLpsR2 hLps2)
            (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe2I (fun _ hq =>
              TwoZoneReach.root hq)
              lparams hLpsR2)
            (liveNameIn_mono_on hLe2I (heapClosed_reach H2 _) hIndNmR2 hIndNm2)
            (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe2I (fun _ hq =>
              TwoZoneReach.root hq)
              indName hIndNmR2)
            (liveExprIn_mono_on hLe2I (heapClosed_reach H2 _) hIcR2 hIc2)
            (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe2I (fun _ hq =>
              TwoZoneReach.root hq)
              ic hIcR2)
            (liveLevelIn_mono_on hLe2I (heapClosed_reach H2 _) hRlR2 hRl2)
            (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe2I (fun _ hq =>
              TwoZoneReach.root hq)
              rl hRlR2)
            (liveNameIn_mono_on hLe2I (heapClosed_reach H2 _) (TwoZoneReach.root (by
              have hne := v2_pos_liveName_ne_zero hPfx2
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
              simp only [bagSingle, ↓reduceIte]; omega)) hPfx2)
            hT0L hT0R hParI hParDomI hNdLI hcCons hCsR hPreI hAlI
            (fun rcE teE HE extE tdE mE hrcE hLeIE hPreE =>
              v2Obs_checkCtors_end_step (rcX := rcE) hCal hIndNm2 hIndNmR2 htaL'
                (by simp [hseenL'])
                (LkHeapLeOn.trans hLe2I (hLeIE.anti fun p hp =>
                  heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe2I
                    (fun _ hq => TwoZoneReach.root hq) p hp))
                hPreE fun h => absurd h hrcE)
            (fun rc2 ngE teE taE HE extE tdE mE hrc2 htaEL hLeIE hPreE =>
              ih tlP (seen_n + 1#64) ngE rc2 teE taE (seenCur.set seen_n.toNat cnmP)
                HE extE tdE (vAcc ++ [⟨lkNameToVName c0.name, [], [], []⟩]) mE
                (by simp at hSum ⊢; omega) hDrop' (by simp [hvAccL, hSn1])
                htaEL (by simp [hseenL'])
                (LkHeapLeOn.trans hLe2I (hLeIE.anti fun p hp =>
                  heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe2I
                    (fun _ hq => TwoZoneReach.root hq) p hp))
                (fun h => absurd h hrc2)
                (v2Obs_listRealizes_monoOn_s1
                  (P := fun H => LkConstructor.Realizes H LkPersistMap.empty)
                  hLeIE (heapClosed_reach HI _)
                  (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLeIE (heapClosed_reach HI _) hq)
                  hTlR hTlL)
                (heapReach_mono_leOn_sub (heapClosed_reach HI _) hLeIE
                  (fun _ hq => TwoZoneReach.root hq) tlP hTlR) hPreE)
            fun vC ng' te' ta' H' ext' td' m' hta'L ⟨hng'Ge, hng'Le⟩ hLeI' hChk hPre' hAl' => ?_
          have hLe2' : LkHeapLeOn (HeapReach H2 (rcSupp Rkeep)) H2 H' :=
            LkHeapLeOn.trans hLe2I (hLeI'.anti fun p hp =>
              heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe2I
                (fun _ hq => TwoZoneReach.root hq) p hp)
          have hTlL' : LkListRealizes H' LkPersistMap.empty
              (LkConstructor.Realizes H' LkPersistMap.empty) csTl tlP :=
            v2Obs_listRealizes_monoOn_s1 (P := fun H => LkConstructor.Realizes H LkPersistMap.empty)
              hLeI' (heapClosed_reach HI _)
              (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLeI' (heapClosed_reach HI _) hq)
              hTlR hTlL
          have hTlR' : HeapReach H' (rcSupp Rkeep) tlP :=
            heapReach_mono_leOn_sub (heapClosed_reach HI _) hLeI'
              (fun _ hq => TwoZoneReach.root hq) tlP hTlR
          exact ih tlP (seen_n + 1#64) ng' 0#32 te' ta' (seenCur.set seen_n.toNat cnmP)
            H' ext' td' (vAcc ++ [vC]) m' (by simp at hSum ⊢; omega) hDrop' (by simp [hvAccL, hSn1])
            hta'L (by simp [hseenL']) hLe2'
            (fun _ => by
              rw [hTake']
              refine ⟨by omega, by simp only [List.length_cons] at hNgB; omega, hAl',
                ?_, ?_, ?_, ?_⟩
              · rw [List.map_append, List.map_singleton, List.nodup_append]
                refine ⟨hPrevNd, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
                  fun x hx y hy hxy => ?_⟩
                rw [List.mem_singleton.mp hy] at hxy; subst hxy
                obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hx
                exact hNotDup j (Nat.zero_le _) hj hjeq
              · intro c hc; rcases List.mem_append.mp hc with hc1 | hc2
                · exact hPrevFr c hc1
                · rw [List.mem_singleton.mp hc2]; exact ⟨hc0Fresh, hc0NeInd, hc0NeRec⟩
              · intro k hk hkl; rw [hSn1] at hk
                by_cases hks : k = seen_n.toNat
                · subst hks; rw [List.getElem_set_self, hc0Eq]
                  exact ⟨liveNameIn_mono_on hLeI' (heapClosed_reach HI _) hCnmR hCnmL,
                    heapReach_mono_leOn_sub (heapClosed_reach HI _) hLeI'
                      (fun _ hq => TwoZoneReach.root hq) cnmP hCnmR⟩
                · rw [List.getElem_set_ne (Ne.symm hks)]
                  have hSL := hSeenLiveI k (by omega) (by simp at hkl; omega)
                  exact ⟨liveNameIn_mono_on hLeI' (heapClosed_reach HI _) hSL.2 hSL.1,
                    heapReach_mono_leOn_sub (heapClosed_reach HI _) hLeI'
                      (fun _ hq => TwoZoneReach.root hq) _ hSL.2⟩
              · intro ci h1 h2; rw [hSn1] at h1
                by_cases hcis : ci = seen_n.toNat
                · subst hcis
                  rw [List.getElem_append_right (by omega)]; simpa [hvAccL, hc0Eq] using hChk
                · rw [List.getElem_append_left (by omega)]
                  exact hPrevChk ci (by omega) (by omega))
            hTlL' hTlR' hPre'
    · rw [ite_eq_right (fun h => hrc0 h.2)]
      exact v2Obs_checkCtors_end_step hCal hIndNm2 hIndNmR2 htaL' hseenL' hLe2I hPreI
        fun h => absurd h hrc0

private theorem v2Obs_checkCtorsLoop_mono {Γc : Env} {st rt : BitVec 64}
    (n : Nat) (csP' sn' : BitVec 64) (rc' : BitVec 32) (mx : Mem 64)
    (Q1 Q2 : Post [i32]) (imp : ∀ r my, Q1 r my → Q2 r my)
    (h : v2IndCheckCtorsLoop Γc st rt (v2IndCheckCtorsEnd Γc st rt Q1) n csP' sn' rc' mx) :
    v2IndCheckCtorsLoop Γc st rt (v2IndCheckCtorsEnd Γc st rt Q2) n csP' sn' rc' mx := by
  have hEndMono : ∀ (rcE : BitVec 32) (my : Mem 64) (P1 P2 : Post [i32]),
      (∀ r mz, P1 r mz → P2 r mz) →
      v2IndCheckCtorsEnd Γc st rt P1 rcE my → v2IndCheckCtorsEnd Γc st rt P2 rcE my :=
    fun _ _ _ _ hi h => v2Rd64_mono h fun _ _ h => v2Rd64_mono h fun _ _ h =>
      v2Rd64_mono h fun _ _ h => v2Call_mono h fun _ _ h => hi _ _ h
  induction n generalizing csP' sn' rc' mx with
  | zero => exact v2Call1_mono h fun _ _ ⟨h1, h2⟩ => ⟨h1, hEndMono _ _ _ _ imp h2⟩
  | succ n ihn =>
    refine v2Call1_mono h fun _ _ h => v2Obs_if_mono h (fun _ h =>
      v2Call1_mono h fun _ _ h => v2Call1_mono h fun cnm' _ h =>
      v2Call1_mono h fun _ _ ⟨kd, hkd⟩ => ⟨kd, ?_⟩) fun _ h => hEndMono _ _ _ _ imp h
    have hDupM : ∀ (d : Nat) (sj : BitVec 64) (mz : Mem 64)
        (k1 k2 : BitVec 32 → Mem 64 → Prop), (∀ a b, k1 a b → k2 a b) →
        v2IndCtorDupLoop Γc st sn' cnm' k1 d sj mz →
        v2IndCtorDupLoop Γc st sn' cnm' k2 d sj mz := by
      intro d; induction d with
      | zero => intro _ _ _ _ hi ⟨h1, h2⟩; exact ⟨h1, hi _ _ h2⟩
      | succ d ihd =>
        intro _ _ _ _ hi h
        exact v2Obs_if_mono h (fun _ h => v2Rd64_mono h fun _ _ h =>
          v2Rd64_mono h fun _ _ h => v2Call1_mono h fun _ _ h =>
          v2Obs_if_mono h (fun _ h => hi _ _ h) fun _ h => ihd _ _ _ _ hi h)
          fun _ h => hi _ _ h
    have hTeleM : ∀ (kt : Nat) (cu j : BitVec 64) (mz : Mem 64)
        (k1 k2 : BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop),
        (∀ a b c d, k1 a b c d → k2 a b c d) →
        v2IndCtorTeleLoop Γc st rt k1 kt cu j mz →
        v2IndCtorTeleLoop Γc st rt k2 kt cu j mz := by
      intro kt; induction kt with
      | zero => intro _ _ _ _ _ hi h; exact v2Call1_mono h fun _ _ ⟨h1, h2⟩ => ⟨h1, hi _ _ _ _ h2⟩
      | succ kt ihk =>
        intro cu j _ k1 k2 hi h
        refine v2Call1_mono h fun _ _ h => v2Obs_if_mono h (fun _ h =>
          v2Call1_mono h fun dom _ h => v2Rd64_mono h fun _ _ h => v2Obs_if_mono h
            (fun _ h => v2Rd64_mono h fun _ _ h => v2Call1_mono h fun _ _ h =>
              v2Call1_mono h fun _ _ h => v2Call1_mono h fun _ _ h =>
              v2Rd32_mono h fun _ _ h => v2Obs_if_mono h (fun _ h => hi _ _ _ _ h)
                fun _ h => v2Obs_if_mono h (fun _ h => hi _ _ _ _ h)
                  fun _ h => v2Call1_mono h fun _ _ h => v2Rd64_mono h fun _ _ h =>
                    v2Call1_mono h fun _ _ h => v2Call_mono h fun _ _ h =>
                      v2Obs_if_mono h (fun _ h => hi _ _ _ _ h) fun _ h => ihk _ _ _ _ _ hi h)
            fun _ h => v2Rd64_mono h fun _ _ h =>
              v2Obs_if_mono h (fun _ h => hi _ _ _ _ h) fun _ h =>
                v2Call1_mono h fun _ _ h => v2Obs_if_mono h
                  (fun _ h => v2Rd32_mono h fun _ _ h => hi _ _ _ _ h)
                  fun _ h => v2Call1_mono h fun ds _ h => v2Call_mono h fun _ _ h =>
                    v2Obs_if_mono h (fun _ h => v2Rd32_mono h fun _ _ h => hi _ _ _ _ h)
                      fun _ h => ?_) fun _ h => hi _ _ _ _ h
        have hAu : ∀ m8, v2IndCtorAfterUniv Γc st rt cu j dom ds k1
            (fun nxt => v2IndCtorTeleLoop Γc st rt k1 kt nxt (j + 1#64)) m8 →
            v2IndCtorAfterUniv Γc st rt cu j dom ds k2
            (fun nxt => v2IndCtorTeleLoop Γc st rt k2 kt nxt (j + 1#64)) m8 :=
          fun _ h => v2Call_mono h fun _ _ h => v2Call1_mono h fun _ _ h =>
            v2Obs_if_mono h (fun _ h => hi _ _ _ _ h) fun _ h =>
              v2Call1_mono h fun _ _ h => v2Obs_if_mono h (fun _ h => hi _ _ _ _ h) fun _ h =>
                v2Call1_mono h fun _ _ h => v2Call1_mono h fun _ _ h =>
                  v2Call_mono h fun _ _ h => v2Call_mono h fun _ _ h =>
                    v2Obs_if_mono h (fun _ h => hi _ _ _ _ h) fun _ h => ihk _ _ _ _ _ hi h
        have hDecErr : ∀ rcE m8,
            (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ds, ()) fun _ => k1 cu j rcE) m8 →
            (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ds, ()) fun _ => k2 cu j rcE) m8 :=
          fun _ _ h => v2Call_mono h fun _ _ h => hi _ _ _ _ h
        exact v2Rd32_mono h fun _ _ h => v2Obs_if_mono h
          (fun _ h => v2Rd64_mono h fun _ _ h => v2Rd64_mono h fun _ _ h =>
            v2Call1_mono h fun _ _ h => v2Call1_mono h fun _ _ h =>
              v2Obs_if_mono h (fun _ h => hDecErr _ _ h) fun _ h => v2Obs_if_mono h
                (fun _ h => v2Rd32_mono h fun _ _ h => v2Obs_if_mono h
                  (fun _ h => v2Rd32_mono h fun _ _ h => v2Obs_if_mono h
                    (fun _ h => v2Rd64_mono h fun _ _ h => v2Call1_mono h fun _ _ h =>
                      v2Obs_if_mono h (fun _ h => hDecErr _ _ h) fun _ h =>
                        v2Obs_if_mono h (fun _ h => hDecErr _ _ h) fun _ h => hAu _ h)
                    fun _ h => v2Obs_if_mono h (fun _ h => hDecErr _ _ h) fun _ h => hAu _ h)
                  fun _ h => v2Obs_if_mono h (fun _ h => hDecErr _ _ h) fun _ h => hAu _ h)
                fun _ h => hAu _ h)
          fun _ h => hAu _ h
    have hAfterTeleM : ∀ {sh sn cu j : BitVec 64} {rc : BitVec 32} {mz : Mem 64},
        v2IndCtorAfterTele Γc st rt sh sn
          (fun rc2 => v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (csP', 1#32, ()) fun tl =>
            v2IndCheckCtorsLoop Γc st rt (v2IndCheckCtorsEnd Γc st rt Q1) n tl (sn' + 1#64) rc2)
          cu j rc mz →
        v2IndCtorAfterTele Γc st rt sh sn
          (fun rc2 => v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (csP', 1#32, ()) fun tl =>
            v2IndCheckCtorsLoop Γc st rt (v2IndCheckCtorsEnd Γc st rt Q2) n tl (sn' + 1#64) rc2)
          cu j rc mz := by
      intro sh sn cu j rc mz h
      have hRest : ∀ (rc2 : BitVec 32) my,
          (v2Rd64 (st + 168#64) fun oldH => v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
            (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) fun _ =>
              v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (csP', 1#32, ()) fun tl =>
                v2IndCheckCtorsLoop Γc st rt
                  (v2IndCheckCtorsEnd Γc st rt Q1) n tl (sn' + 1#64) rc2))) my →
          (v2Rd64 (st + 168#64) fun oldH => v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
            (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) fun _ =>
              v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (csP', 1#32, ()) fun tl =>
                v2IndCheckCtorsLoop Γc st rt
                  (v2IndCheckCtorsEnd Γc st rt Q2) n tl (sn' + 1#64) rc2))) my :=
        fun _ _ h => v2Rd64_mono h fun _ _ h => v2Wr64_mono h fun _ h => v2Wr64_mono h fun _ h =>
          v2Call_mono h fun _ _ h => v2Call1_mono h fun _ _ h => ihn _ _ _ _ h
      have hVid : ∀ (rc1 : BitVec 32) m1,
          (if rc1 = 0#32 then v2Call1 Γc "lk_v2_ind_is_valid_app" [i64, i64, i64] i32
              (st, cu, 0#64, ()) (fun vid m2 =>
                let rc2 := if vid = 2#32 then 15#32 else if vid = 0#32 then 13#32 else 0#32
                if cu ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cu, ())
                  (fun _ => v2Rd64 (st + 168#64) fun oldH => v2Wr64 (st + 168#64) sh
                    (v2Wr64 (st + 176#64) sn (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ())
                      fun _ => v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (csP', 1#32, ()) fun tl =>
                        v2IndCheckCtorsLoop Γc st rt
                          (v2IndCheckCtorsEnd Γc st rt Q1) n tl (sn' + 1#64) rc2))) m2
                else v2Rd64 (st + 168#64) (fun oldH => v2Wr64 (st + 168#64) sh
                  (v2Wr64 (st + 176#64) sn (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ())
                    fun _ => v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (csP', 1#32, ()) fun tl =>
                      v2IndCheckCtorsLoop Γc st rt
                        (v2IndCheckCtorsEnd Γc st rt Q1) n tl (sn' + 1#64) rc2))) m2) m1
            else if cu ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cu, ())
              (fun _ => v2Rd64 (st + 168#64) fun oldH => v2Wr64 (st + 168#64) sh
                (v2Wr64 (st + 176#64) sn (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ())
                  fun _ => v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (csP', 1#32, ()) fun tl =>
                    v2IndCheckCtorsLoop Γc st rt
                      (v2IndCheckCtorsEnd Γc st rt Q1) n tl (sn' + 1#64) rc1))) m1
            else v2Rd64 (st + 168#64) (fun oldH => v2Wr64 (st + 168#64) sh
              (v2Wr64 (st + 176#64) sn (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ())
                fun _ => v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (csP', 1#32, ()) fun tl =>
                  v2IndCheckCtorsLoop Γc st rt
                    (v2IndCheckCtorsEnd Γc st rt Q1) n tl (sn' + 1#64) rc1))) m1) →
          (if rc1 = 0#32 then v2Call1 Γc "lk_v2_ind_is_valid_app" [i64, i64, i64] i32
              (st, cu, 0#64, ()) (fun vid m2 =>
                let rc2 := if vid = 2#32 then 15#32 else if vid = 0#32 then 13#32 else 0#32
                if cu ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cu, ())
                  (fun _ => v2Rd64 (st + 168#64) fun oldH => v2Wr64 (st + 168#64) sh
                    (v2Wr64 (st + 176#64) sn (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ())
                      fun _ => v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (csP', 1#32, ()) fun tl =>
                        v2IndCheckCtorsLoop Γc st rt
                          (v2IndCheckCtorsEnd Γc st rt Q2) n tl (sn' + 1#64) rc2))) m2
                else v2Rd64 (st + 168#64) (fun oldH => v2Wr64 (st + 168#64) sh
                  (v2Wr64 (st + 176#64) sn (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ())
                    fun _ => v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (csP', 1#32, ()) fun tl =>
                      v2IndCheckCtorsLoop Γc st rt
                        (v2IndCheckCtorsEnd Γc st rt Q2) n tl (sn' + 1#64) rc2))) m2) m1
            else if cu ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cu, ())
              (fun _ => v2Rd64 (st + 168#64) fun oldH => v2Wr64 (st + 168#64) sh
                (v2Wr64 (st + 176#64) sn (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ())
                  fun _ => v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (csP', 1#32, ()) fun tl =>
                    v2IndCheckCtorsLoop Γc st rt
                      (v2IndCheckCtorsEnd Γc st rt Q2) n tl (sn' + 1#64) rc1))) m1
            else v2Rd64 (st + 168#64) (fun oldH => v2Wr64 (st + 168#64) sh
              (v2Wr64 (st + 176#64) sn (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ())
                fun _ => v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (csP', 1#32, ()) fun tl =>
                  v2IndCheckCtorsLoop Γc st rt
                    (v2IndCheckCtorsEnd Γc st rt Q2) n tl (sn' + 1#64) rc1))) m1) :=
        fun _ _ h => v2Obs_if_mono h
          (fun _ h => v2Call1_mono h fun _ _ h =>
            v2Obs_if_mono h (fun _ h => v2Call_mono h fun _ _ h => hRest _ _ h)
              fun _ h => hRest _ _ h)
          fun _ h => v2Obs_if_mono h (fun _ h => v2Call_mono h fun _ _ h => hRest _ _ h)
            fun _ h => hRest _ _ h
      unfold v2IndCtorAfterTele at h ⊢
      exact v2Obs_if_mono h (fun _ h => v2Rd64_mono h fun _ _ h =>
        v2Obs_if_mono h (fun _ h => hVid _ _ h) fun _ h => hVid _ _ h)
        fun _ h => hVid _ _ h
    exact hDupM _ _ _ _ _ (fun _ _ h => v2Obs_if_mono h
      (fun _ h => hEndMono _ _ _ _ imp h) fun _ h => v2Rd64_mono h fun _ _ h =>
        v2Rd64_mono h fun _ _ h => v2Call1_mono h fun _ _ h =>
        v2Obs_if_mono h (fun _ h => hEndMono _ _ _ _ imp h) fun _ h =>
          v2Rd64_mono h fun _ _ h => v2Rd64_mono h fun _ _ h =>
          v2Call1_mono h fun _ _ h => v2Obs_if_mono h (fun _ h => hEndMono _ _ _ _ imp h)
            fun _ h => v2Wr64_mono h fun _ h => v2Call1_mono h fun _ _ h =>
              v2Obs_if_mono h (fun _ h => hEndMono _ _ _ _ imp h) fun _ h =>
                v2Call1_mono h fun _ _ h => v2Obs_if_mono h (fun _ h => hEndMono _ _ _ _ imp h)
                  fun _ h => v2Call1_mono h fun _ _ h => v2Obs_if_mono h
                    (fun _ h => hEndMono _ _ _ _ imp h) fun _ h =>
                    v2Rd64_mono h fun _ _ h => v2Call1_mono h fun _ _ h => v2Obs_if_mono h
                      (fun _ h => v2Rd32_mono h fun _ _ h => hEndMono _ _ _ _ imp h)
                      fun _ h => v2Call_mono h fun _ _ h => v2Rd64_mono h fun _ _ h =>
                        v2Rd64_mono h fun _ _ h => v2Call_mono h fun _ _ h =>
                          v2Call_mono h fun _ _ ⟨kt, hkt⟩ => ⟨kt, hTeleM kt _ _ _ _ _
                            (fun _ _ _ _ h => hAfterTeleM h) hkt⟩) hkd

private theorem v2Obs_checkCtors_mkPre8 {st rt pool envRaw stRaw lh' ln' nparams indName
    ic' ngPfx ngIdx' nindices lparams origTy ctors rl' rn' aci : BitVec 64}
    {tmpErr' isImp' hasPrj' hasLE' : BitVec 32} {par' ta seen0 lctxN' : List (BitVec 64)}
    {H6 H7 H8 : LkHeapMap} {ext1 ext7 : AllocMap} {envData envData7 : LkDecodeEnvData}
    {td1 : LkDecodeTcStateData} {Rrest : Bag} {Fcc : Mem 64 → Prop} {m6 m8 : Mem 64}
    (hPre6 : v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' H6 ext1 envData td1 lctxN'
      (bagAdd (v2BagOfOptPtr aci) (bagAdd (v2BagOfOptPtr ngPfx) Rrest))
      (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
        (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Fcc)) m6)
    (hExtKeep7 : ∀ q c,
      (∀ mx, (td1.mem (H6, ext1) stRaw rt pool envRaw ⋆
        v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr'
          (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
            (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Fcc))) mx →
        q ∈ mx) →
      ext1 q = some c → ext7 q = some c)
    (hExtNew7 : ∀ q c, ext7 q = some c →
      (envData7.es ≠ 0#64 ∧ q = envData7.es) ∨
      ((envData.es ≠ 0#64 → q ≠ envData.es) ∧ ext1 q = some c))
    (hEnv7 : sfSafeEnvInv (H7, ext7) envRaw envData7)
    (hAr7 : v2EnvRecArityOk (H7, ext7) envData7)
    (hLe68 : LkHeapLeOn (HeapReach H6 (rcSupp (bagAdd td1.bag
      (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H6 H8)
    (hle78 : LkHeapLeOn (HeapReach H7 (rcSupp (bagAdd td1.bag (bagAdd envData7.bag
      (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))))) H7 H8)
    (hInv8 : v2HeapInv H8 (bagAdd td1.bag (bagAdd envData7.bag
      (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))))
    (hm8 : (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext7 ⋆ envData7.mem (H7, ext7) envRaw ⋆
      td1.mem (H6, ext1) stRaw rt pool envRaw ⋆
      v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr'
        (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
          (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Fcc))) m8) :
    v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' H8 ext7 envData7 td1 lctxN'
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
      (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
        (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Fcc)) m8 := by
  have hSp8 : v2ExtFramedSplit ext7 0#64 stRaw envRaw envData7 td1
      (v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr'
        (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
          (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Fcc))) := by
    intro q c hq
    rcases hExtNew7 q c hq with ⟨hes7, rfl⟩ | ⟨hne0, hq1⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hes7, rfl⟩)))
    · rcases hPre6.2.2.2.2.2.2.2.2.2.1 q c hq1 with h | h | h | ⟨h0, rfl⟩ | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact absurd rfl (hne0 h0)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hEnv8 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv7
    (lkDecodePreservesOn_of_heapLeOn
      (hle78.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
      fun _ _ _ h => h) hInv8.1.1
  have hAr8 := v2_pos_envRecArityOk_mono (R := bagEmpty) hEnv7 hAr7 hInv8.1.1
    (hle78.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega) hp)
  have hTc8 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hPre6.2.2.2.2.1
    (lkDecodePreservesOn_of_heapLeOn
      (hLe68.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
      fun _ _ _ h => h)
  have hLctx8 : LiveLctxChainMemSafe H8 lctxN' lh' := by
    cases hPre6.2.2.2.2.2.2.2.1 with
    | nil => exact .nil
    | cons hnin hc hEnt hRest =>
      exact liveLctxChainMemSafe_mono_on hLe68 (heapClosed_reach H6 _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
        simp only [bagSingle, ↓reduceIte]; omega)) (.cons hnin hc hEnt hRest)
  have hm8Tc : (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext7 ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' tmpErr' H8 ext7 envData7 td1
        (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
          (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Fcc))) m8 := by
    have h1 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H7) (HB := H8))
      (by fperm hm8 : (envData7.mem (H7, ext7) envRaw ⋆ _) m8)
    have h2 := sep_mono (fun _ => v2_tc_mem_mono_ext (HB := H8) (extB := ext7)
      (fun q c hmem hq => hExtKeep7 q c (fun mx hmx =>
        sep_mem_of_left (by fperm hmx) fun _ => hmem _) hq))
      (by fperm h1 : (td1.mem (H6, ext1) stRaw rt pool envRaw ⋆ _) m8)
    unfold v2IndTcSliceMem; fperm h2
  exact ⟨hPre6.1, hPre6.2.1, hPre6.2.2.1, hEnv8, hTc8, hAr8, hPre6.2.2.2.2.2.2.1, hLctx8, hInv8,
    hSp8, fun q c hq mx hmx => v2ExtFramed_of_split (H := H8) (rt := rt) (pool := pool)
      hSp8 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm8Tc⟩

private theorem v2Obs_checkCtors_parDom {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr}
    {resLvl : VLevel} {isKB hasLEB : Bool} {nparams : BitVec 64}
    {par' lctxN' : List (BitVec 64)} {H2 : LkHeapMap} {parFids : List LkName}
    (hFresh : EnvFreshAligned lkenv env) (hIndAbs : lkenv.find? lkIt.name = none)
    (hWf : LkHeapWf H2) (hParLen : nparams.toNat = params.length)
    (hnpLe : nparams.toNat ≤ 16) (hparL : par'.length = 16)
    (hFidsL : parFids.length = nparams.toNat)
    (hParFv2 : ∀ j (_hj : j < nparams.toNat) (hjl : j < par'.length) (hjf : j < parFids.length),
      LiveExprIn H2 (par'[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      v2FvarInLctx H2 lctxN' (parFids[j]'hjf))
    (hParOk2 : V2IndObsParLctxOk env lkenv lps params H2 lctxN' par') :
    let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
    let vd0 : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt0], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    ∃ parDomEs : List LkExpr, parDomEs.length = params.length ∧
      ∀ k (hk : k < params.length) (hkf : k < parFids.length) (hkd : k < parDomEs.length),
        v2ObsLctxFvarTy H2 lctxN' (parFids[k]'hkf) (parDomEs[k]'hkd) ∧
        TrExprS (vd0.addIndTypes env)
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps
          ⟨((parFids.take k).zip (params.take k)).reverse.map (fun p => (some p.1, .vlam p.2))⟩
          (parDomEs[k]'hkd) (params[k]'hk) := by
  dsimp only
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  obtain ⟨pf2, pds, hpf2L, hpdsL, _, hEach2⟩ := hParOk2
  have hPfEq : pf2 = parFids := by
    apply List.ext_getElem (by omega)
    intro k hk1 hk2
    have h1 := (hEach2 k (by omega) (by omega) hk1 (by omega)).1
    have h2 := (hParFv2 k (by omega) (by omega) hk2).1
    exact LkExpr.fvar.inj (lkExpr_realizes_det (lkHeapWf_twoZoneWf hWf) h1 h2)
  subst hPfEq
  let vd0' : VInductDecl :=
    { uvars := lps.length, params := params,
      types := [⟨lkNameToVName lkIt.name, indices, []⟩], level := resLvl,
      largeElim := hasLEB, isK := isKB }
  have hEnvLe : env.LE (vd0'.addIndTypes env) := by
    refine ⟨fun nm c hc => ?_, fun _ h => h⟩
    have hFrV : env.constants (lkNameToVName lkIt.name) = none := by
      simpa [vNameToLkName_lkNameToVName] using hFresh lkIt.name hIndAbs
    have hNe : nm ≠ lkNameToVName lkIt.name := fun h => by rw [h, hFrV] at hc; cases hc
    simpa [VInductDecl.addIndTypes, VEnv.addConstRaw, vd0', hNe] using hc
  have hLkSub : ∀ nm ci, lkenv.find? nm = some ci → lkenvTmp.find? nm = some ci := by
    intro nm ci hfind
    have hNe : nm ≠ lkIt.name := fun h => by rw [h, hIndAbs] at hfind; cases hfind
    rwa [v2Obs_lkenv_setConst_ne hNe]
  exact ⟨pds, hpdsL, fun k hk hkf hkd =>
    let ⟨_, hTy, hTr⟩ := hEach2 k hk (by omega) hkf hkd
    ⟨hTy, trExprS_mono_env hEnvLe hLkSub hTr⟩⟩

public section

/-- **Compiled Stage-3 (`lk_v2_ind_check_ctors`) Observation Walk (`v2Obs_checkCtors_walk`) — ZERO
`hSpecTriv`, ZERO assumed single-constructor wrapper**: constructively steps temp `axInfo` entry
creation (`lk_cval_mk` -> `lk_ax_val_mk` -> `lk_cinfo_mk_ax` -> `lk_env_add_const` -> `lk_dec`),
walks `v2IndCheckCtorsLoop` across ALL constructors of `lkIt.ctors` (`v2Obs_ctorDupLoop_walk` +
`v2Obs_env_contains_aligned` on `lkenvTmp` + `lk_name_eq` vs `rnm` + `v2Obs_ctorOnFresh_walk`),
and steps `v2IndCheckCtorsEnd` (`lk_env_erase` restoring `V2IndObsEnvTableAligned ... lkenv`),
directly delivering `v2Stage3CheckOkCastB ∧ V2IndObsSt3` on every `r.1 = 0#32` return! -/
theorem v2Obs_checkCtors_walk {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {okInd : List Nat → Prop}
    {okV : List LkName → Prop}
    {isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool}
    {invHInd : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOkInd : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {m2 : Mem 64} {Γc : Env}
    (hFresh : EnvFreshAligned lkenv env)
    (hCal : V2IndObsStage3Callees InBound budSub env oc lkenv rt pool lps lkIt params indices
      resLvl okInd okV isKB hasLEB invHInd lctxOkInd Γc)
    (hParamAl : V2IndObsCtorParamAlign env lkenv lps lkIt params indices resLvl isKB hasLEB)
    (hLctxEmpty : ∀ {H' lctxN' lh'}, LiveLctxChainMemSafe H' lctxN' lh' →
      lctxOkInd H' lctxN' lh' .empty)
    (hSt2 : V2IndObsFullSt2 env lkenv rt pool st lps lkIt params indices resLvl okInd
      isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m2) :
    v2IndCheckCtorsSpec Γc (st, ()) m2
      (v2ObsStage3TargetPost InBound budSub env oc lkenv rt pool st lps lkIt params indices resLvl
        okInd isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB)
      (fun _ _ _ _ => False) := by
  have hCal' := hCal
  rcases hCal' with ⟨_, hS1Cal, _, _, _, _, _, _, _, _, _, _, hCval, hAxVal, hCiAx,
    _, _, _, _, _, _, _, hAddAl, _, _, _, _, _⟩
  have hInc := hS1Cal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hDec := hS1Cal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- Unpack `hSt2` in small chunks (<= 10 vars per rcases)
  rcases hSt2 with ⟨hNd, hIndAbs, hRecAbs, hPiSort, envRaw, stRaw, lparams, nparams, indType,
    indName, origTy, ctors, nctors, h⟩
  rcases h with ⟨ngPfx, ngIdx', lh', ln', ic', nindices, lv', rl', rn', elimLvl', h⟩
  rcases h with ⟨isNz, isImp', isK', hasPrj', hasEta', hasLE', isRec', tmpErr', par', ta, h⟩
  rcases h with ⟨seen0, added0, idx0, min0, H2, ext1, envData, td1, lctxN', pfxNm, uRes, parFids,
    Δpar, rest, F, h⟩
  rcases h with ⟨hst192, hst2352, hst2480, hnpLe, hParLen, hncEq, hncLe, hniEq, hniLe, hparL, h⟩
  rcases h with ⟨htaL, hseen0L, hadded0L, hidx0L, hmin0L, hngLe, hFidsL, _, hParLu2, _, h⟩
  rcases h with ⟨hLps2, hLpsR2, hIndT2, hIndTR2, hIndNm2, hIndNmR2, hOrig2, hOrigR2,
    hCtors2, hCtorsR2, h⟩
  rcases h with ⟨hPfx2, hRnNe, hRn2, hLvNe, hLv2, hRlNe, hRl2, hRlR2, hResTr, hIcNe, hIc2,
    hParFv2, hParOk2, hFrL2, hNdL2, h⟩
  rcases h with ⟨hElNe, hElLive2, hRecIff, hImpIff, hKIff, hPrjIff, hEtaIff, hLEIff, hNzIff, h⟩
  rcases h with ⟨hKeq, hLEeq, _, _, _, hIsKArity, hNoRecDom, hImpZero, _, hIndTr, hPre2, hAl2,
    hHook⟩
  let Rrest := bagAdd (v2BagOfOptPtr elimLvl')
    (bagAdd (v2BagOfArrPrefix nparams.toNat par')
      (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
        (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest)))))
  let Rkeep := bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
  have hRownEq : bagAdd (v2BagOfOptPtr ngPfx) Rrest =
      bagAdd (v2BagOfOptPtr elimLvl')
        (bagAdd (v2CtOwnedBag par' nparams rn' rl' ic' lv' ngPfx) rest) := by
    funext q; simp only [Rrest, v2CtOwnedBag, bagAdd]; omega
  have hRkeepEq : Rkeep = bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr elimLvl')
      (bagAdd (v2CtOwnedBag par' nparams rn' rl' ic' lv' ngPfx) rest)) := by
    simp only [Rkeep, hRownEq]
  let Fcc := cell64 (st + 96#64) lv' ⋆ cell (t := i32) (st + 136#64) isNz ⋆
    cell64 (st + 208#64) nparams ⋆ cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
    cell64 (st + 120#64) elimLvl' ⋆ cell (t := i32) (st + 144#64) isK' ⋆
    cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
    cell64 (st + 224#64) 0#64 ⋆ cell64 (st + 232#64) 0#64 ⋆ cell64 (st + 240#64) 0#64 ⋆
    cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 256#64) 0#64 ⋆ cell64 (st + 264#64) 0#64 ⋆
    array64 (st + 400#64) idx0 ⋆ array64 (st + 528#64) min0 ⋆
    array64 (st + 1040#64) added0 ⋆ v2ObsRecScratchMem st F
  have hPreCc : v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' H2 ext1 envData td1 lctxN'
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
      (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
        (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Fcc)) m2 := by
    rw [hRownEq]
    have hEq := @v2Obs_st2_to_ccExtra_eq st lparams origTy lv' rl' rn' ctors nctors indType
      elimLvl' nparams isNz isImp' isK' hasPrj' hasEta' hasLE' isRec' idx0 min0 added0 seen0 F
    exact hEq ▸ hPre2
  have hIndNmNe : indName ≠ 0#64 := v2_pos_liveName_ne_zero hIndNm2
  have hLpsNe : lparams ≠ 0#64 := (v2_liveLps_liveObj hLps2).1
  have hOrigNe : origTy ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hOrig2).1
  have hLpsRk : HeapReach H2 (rcSupp Rkeep) lparams := hRkeepEq ▸ hLpsR2
  have hIndNmRk : HeapReach H2 (rcSupp Rkeep) indName := hRkeepEq ▸ hIndNmR2
  have hOrigRk : HeapReach H2 (rcSupp Rkeep) origTy := hRkeepEq ▸ hOrigR2
  have hCtorsRk : HeapReach H2 (rcSupp Rkeep) ctors := hRkeepEq ▸ hCtorsR2
  have hRlRk : HeapReach H2 (rcSupp Rkeep) rl' := hRkeepEq ▸ hRlR2
  have hIndTRk : HeapReach H2 (rcSupp Rkeep) indType := hRkeepEq ▸ hIndTR2
  have hIcRk : HeapReach H2 (rcSupp Rkeep) ic' := TwoZoneReach.root (by
    simp only [Rkeep, Rrest, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hIcNe]
    simp only [bagSingle, ↓reduceIte]; omega)
  have hRnRk : HeapReach H2 (rcSupp Rkeep) rn' := TwoZoneReach.root (by
    simp only [Rkeep, Rrest, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hRnNe]
    simp only [bagSingle, ↓reduceIte]; omega)
  have hLvRk : HeapReach H2 (rcSupp Rkeep) lv' := TwoZoneReach.root (by
    simp only [Rkeep, Rrest, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLvNe]
    simp only [bagSingle, ↓reduceIte]; omega)
  have hElRk : HeapReach H2 (rcSupp Rkeep) elimLvl' := TwoZoneReach.root (by
    simp only [Rkeep, Rrest, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hElNe]
    simp only [bagSingle, ↓reduceIte]; omega)
  have hPfxRk : HeapReach H2 (rcSupp Rkeep) ngPfx := TwoZoneReach.root (by
    have hne := v2_pos_liveName_ne_zero hPfx2
    simp only [Rkeep, Rrest, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
    simp only [bagSingle, ↓reduceIte]; omega)
  have hParRk : ∀ j (_hj : j < nparams.toNat) (hjl : j < par'.length),
      HeapReach H2 (rcSupp Rkeep) (par'[j]'hjl) := fun j hj hjl => by
    have hne : par'[j]'hjl ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 (hParFv2 j hj hjl (by omega)).1).1
    exact TwoZoneReach.root (by
      have hpos : 0 < v2BagOfArrPrefix nparams.toNat par' (par'[j]'hjl) :=
        v2Obs_bagOfArrPrefix_pos (i := j) hj hjl hne
      simp only [Rkeep, Rrest, rcSupp, bagAdd]; omega)
  -- Step 0: Temp `axInfo` construction (`inc` × 3, `cval_mk`, `ax_val_mk`, `cinfo_mk_ax`,
  -- `env_add_const`, `dec`)
  unfold v2IndCheckCtorsSpec; dsimp only
  have hm2Rd : (cell64 st rt ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 40#64) lparams ⋆
      cell64 (st + 72#64) origTy ⋆
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1 ⋆
       td1.mem (H2, ext1) stRaw rt pool envRaw ⋆ envData.mem (H2, ext1) envRaw ⋆
       cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) tmpErr' ⋆
       sfLocalCtxMem (st + 168#64) lh' ln' pool ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
       cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 104#64) ic' ⋆
       sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆ cell64 (st + 216#64) nindices ⋆
       array64 (st + 272#64) par' ⋆ array64 (st + 2096#64) ta ⋆
       cell64 (st + 80#64) ctors ⋆ cell64 (st + 112#64) rl' ⋆ cell64 (st + 128#64) rn' ⋆
       cell (t := i32) (st + 140#64) isImp' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
       cell (t := i32) (st + 156#64) hasLE' ⋆ array64 (st + 1584#64) seen0 ⋆ Fcc)) m2 := by
    have hm := hPreCc.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm; fperm hm
  refine ⟨rt, _, by fperm hm2Rd, ⟨indName, _, by fperm hm2Rd, ?_⟩⟩
  dsimp only
  have hIndNmRcc : HeapReach H2 (rcSupp (bagAdd td1.bag (bagAdd envData.bag Rkeep))) indName :=
    heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hIndNmRk
  have hLpsRcc : HeapReach H2 (rcSupp (bagAdd td1.bag (bagAdd envData.bag Rkeep))) lparams :=
    heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hLpsRk
  have hOrigRcc : HeapReach H2 (rcSupp (bagAdd td1.bag (bagAdd envData.bag Rkeep))) origTy :=
    heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hOrigRk
  refine ⟨_, v2_pos_inc_step hInc hIndNmNe hPreCc (v2_liveName_liveObj hIndNm2)
      (Or.inr (Or.inr hIndNmRcc)) fun mA hLe2A hPreA => ?_, fun _ _ h => h⟩
  let HA := H2.incAtN indName 1
  refine ⟨lparams, _, by
      have hm := hPreA.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm; fperm hm, ?_⟩
  dsimp only
  have hLpsA : LiveLpsIn HA lparams lps :=
    liveLpsIn_mono_on hLe2A (heapClosed_reach H2 _)
      (heapReach_mono_roots (fun q hq =>
        by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hLpsRk)
      hLps2
  have hLpsRA : HeapReach HA (rcSupp (bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr indName) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))))) lparams :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe2A (fun _ hq => TwoZoneReach.root hq)
        lparams (heapReach_mono_roots (fun q hq =>
          by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
          hLpsRk))
  refine ⟨_, v2_pos_inc_step hInc hLpsNe hPreA (v2_liveLps_liveObj hLpsA).2
      (Or.inr (Or.inr hLpsRA)) fun mB hLeAB hPreB => ?_, fun _ _ h => h⟩
  let HB := HA.incAtN lparams 1
  have hLe2B : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd envData.bag Rkeep))) H2 HB :=
    LkHeapLeOn.trans hLe2A (hLeAB.anti fun p hp =>
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe2A (fun _ hq =>
          TwoZoneReach.root hq) p hp))
  refine ⟨origTy, _, by
      have hm := hPreB.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm; fperm hm, ?_⟩
  dsimp only
  have hOrigB : LiveExprIn HB origTy lkIt.type :=
    liveExprIn_mono_on hLe2B (heapClosed_reach H2 _)
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hOrigRk)
      hOrig2
  have hOrigRB :
      HeapReach HB (rcSupp (bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr lparams) (bagAdd (v2BagOfOptPtr indName)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))))) origTy :=
    heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe2B (fun _ hq => TwoZoneReach.root hq)
        origTy (heapReach_mono_roots (fun q hq =>
          by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
          hOrigRk))
  refine ⟨_, v2_pos_inc_step hInc hOrigNe hPreB (liveExprIn_liveObjAtH hOrigB)
      (Or.inr (Or.inr hOrigRB)) fun mC hLeBC hPreC => ?_, fun _ _ h => h⟩
  let HC := HB.incAtN origTy 1
  have hLe2C : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd envData.bag Rkeep))) H2 HC :=
    LkHeapLeOn.trans hLe2B (hLeBC.anti fun p hp =>
      heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe2B (fun _ hq =>
          TwoZoneReach.root hq) p hp))
  have hPreC' : v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' HC ext1 envData td1 lctxN'
      (bagAdd (v2BagOfOptPtr indName) (bagAdd (v2BagOfOptPtr lparams)
        (bagAdd (v2BagOfOptPtr origTy) (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))
      (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
        (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Fcc)) mC := by
    have hBagEq : bagAdd (v2BagOfOptPtr origTy) (bagAdd (v2BagOfOptPtr lparams)
        (bagAdd (v2BagOfOptPtr indName) (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) =
        bagAdd (v2BagOfOptPtr indName) (bagAdd (v2BagOfOptPtr lparams)
          (bagAdd (v2BagOfOptPtr origTy) (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) := by
      funext q; simp only [bagAdd]; omega
    exact hBagEq ▸ hPreC
  refine ⟨indName, _, by
      have hm := hPreC'.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm; fperm hm,
    ⟨lparams, _, by
      have hm := hPreC'.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm; fperm hm,
    ⟨origTy, _, by
      have hm := hPreC'.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm; fperm hm, ?_⟩⟩⟩
  dsimp only
  refine ⟨_, v2_cc_cval_mk_step hCval hIndNmNe hLpsNe hOrigNe hPreC'
      (liveNameIn_mono_on hLe2C (heapClosed_reach H2 _)
        (heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
          hIndNmRk) hIndNm2)
      (liveLpsIn_mono_on hLe2C (heapClosed_reach H2 _)
        (heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
          hLpsRk) hLps2)
      (liveExprIn_mono_on hLe2C (heapClosed_reach H2 _)
        (heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
          hOrigRk) hOrig2)
      fun cval H4 m4 hleC4 hcval hPre4 => ?_, fun _ _ h => h⟩
  dsimp only
  by_cases hcval0 : cval = 0#64
  · rw [ite_eq_left hcval0]; intro h0; exact absurd h0 (by decide)
  · rw [ite_eq_right hcval0]
    refine ⟨_, v2_cc_ax_val_mk_step hAxVal hcval0 hPre4 (hcval hcval0)
        fun aval H5 m5 hle45 haval hPre5 => ?_, fun _ _ h => h⟩
    dsimp only
    by_cases haval0 : aval = 0#64
    · rw [ite_eq_left haval0]; intro h0; exact absurd h0 (by decide)
    · rw [ite_eq_right haval0]
      refine ⟨_, v2_cc_cinfo_mk_ax_step hCiAx haval0 hPre5 (haval haval0)
          fun aci H6 m6 hle56 haci hPre6 => ?_, fun _ _ h => h⟩
      dsimp only
      by_cases haci0 : aci = 0#64
      · rw [ite_eq_left haci0]; intro h0; exact absurd h0 (by decide)
      · rw [ite_eq_right haci0]
        have hLe24 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd envData.bag Rkeep))) H2 H4 :=
          LkHeapLeOn.trans hLe2C (hleC4.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe2C
              (fun _ hq => TwoZoneReach.root hq) p hp))
        have hLe25 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd envData.bag Rkeep))) H2 H5 :=
          LkHeapLeOn.trans hLe24 (hle45.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe24
              (fun _ hq => TwoZoneReach.root hq) p hp))
        have hLe26 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd envData.bag Rkeep))) H2 H6 :=
          LkHeapLeOn.trans hLe25 (hle56.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe25
              (fun _ hq => TwoZoneReach.root hq) p hp))
        have hAl6 := v2Obs_al_of_tcPre hPreCc hPre6 (hLe26.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp) hAl2
        let RnonEnv6 := bagAdd td1.bag (bagAdd (v2BagOfOptPtr lh')
          (bagAdd (v2BagOfOptPtr aci) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
        let Fadd6 := td1.mem (H6, ext1) stRaw rt pool envRaw ⋆
          v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr'
            (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
              (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Fcc))
        have hInv6S : v2HeapInv H6 (bagAdd envData.bag RnonEnv6) := by
          have hEq : bagAdd envData.bag RnonEnv6 = bagAdd td1.bag (bagAdd envData.bag
              (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr aci)
                (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))) := by
            funext q; simp only [RnonEnv6, bagAdd]; omega
          exact hEq ▸ hPre6.2.2.2.2.2.2.2.2.1
        have hAciR6 : HeapReach H6 (rcSupp RnonEnv6) aci := TwoZoneReach.root (by
          simp only [RnonEnv6, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right haci0]
          simp only [bagSingle, ↓reduceIte]; omega)
        have hSp6Add : v2EnvExtSplit ext1 envRaw envData Fadd6 :=
          v2EnvExtSplit_mono (v2EnvExtSplit_of_framedSplit (H := H6) hPre6.2.2.2.2.2.2.2.2.2.1)
            fun _ hq mx hmx => hq mx (by dsimp only [Fadd6] at hmx; fperm hmx)
        have hm6Add : (LkTwoZoneExtInv rt H6 LkPersistMap.empty ext1 ⋆
            envData.mem (H6, ext1) envRaw ⋆ Fadd6) m6 := by
          have hm := hPre6.2.2.2.2.2.2.2.2.2.2.2
          unfold v2IndTcSliceMem at hm; dsimp only [Fadd6]; fperm hm
        refine ⟨pool, _, by
            have hm := hPre6.2.2.2.2.2.2.2.2.2.2.2
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm,
          ⟨envRaw, _, by
            have hm := hPre6.2.2.2.2.2.2.2.2.2.2.2
            unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm, ?_⟩⟩
        dsimp only
        refine v2Call1_mono (hAddAl hPre6.1 hPre6.2.2.2.1 hPre6.2.2.2.2.2.1
            (fun _ h => by cases h) (haci haci0) hAciR6 hInv6S hSp6Add hm6Add hAl6)
          fun arc m7 ⟨H7, ext7, envData7, hSub67, hExtKeep7, hExtNew7, hEnv7, hAr7, hInv7,
            hFr7, hm7, hAl7Of⟩ => ?_
        have hInv7D : v2HeapInv H7 (rcAdd1 (bagAdd td1.bag (bagAdd envData7.bag Rkeep)) aci) := by
          have hEq : rcAdd1 (bagAdd td1.bag (bagAdd envData7.bag Rkeep)) aci =
              bagAdd envData7.bag RnonEnv6 := by
            funext q; simp only [RnonEnv6, Rkeep, rcAdd1, bagAdd, v2BagOfOptPtr]
            rw [ite_eq_right haci0]; simp only [bagSingle]; split <;> omega
          exact hEq ▸ hInv7
        refine ⟨_, hDec (rt, aci, ()) m7 _ _ (v2HeapInv_dec hFr7 hInv7D (by fperm hm7)
          fun _ H8 m8 hle78 _ hInv8 hm8 => ?_), fun _ _ h => h⟩
        by_cases harc : arc ≠ 0#32
        · rw [ite_eq_left harc]; intro h0; by_cases h1 : arc = 1#32 <;> simp [h1] at h0
        · rw [ite_eq_right harc]
          have harc0 : arc = 0#32 := Classical.not_not.mp harc
          let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
          have hAl7 : V2IndObsEnvTableAligned m7 envData7 lkenvTmp := hAl7Of harc0
          have hAl8 : V2IndObsEnvTableAligned m8 envData7 lkenvTmp := by
            have hSw : ∀ (a b c : Bag), bagAdd a (bagAdd b c) = bagAdd b (bagAdd a c) :=
              fun a b c => by funext q; simp only [bagAdd]; omega
            have hm8E : (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext7 ⋆
                envData7.mem (H8, ext7) envRaw ⋆ Fadd6) m8 := by
              have h1 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H7) (HB := H8))
                (by fperm hm8 : (envData7.mem (H7, ext7) envRaw ⋆ _) m8)
              fperm h1
            exact v2Obs_envTableAligned_of_leOn hEnv7
              (hle78.anti fun p hp => heapReach_mono_roots
                (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
              hInv7 (hSw _ _ _ ▸ hInv8) hm7 hm8E hAl7
          have hLe68 : LkHeapLeOn (HeapReach H6 (rcSupp (bagAdd td1.bag Rkeep))) H6 H8 :=
            LkHeapLeOn.trans (hSub67.anti fun _ _ => trivial)
              (hle78.anti fun p hp => heapReach_mono_roots
                (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                (heapReach_mono_leOn_sub (heapClosed_reach H6 _) (hSub67.anti fun _ _ => trivial)
                  (fun _ hq => TwoZoneReach.root hq) p hp))
          have hLe28_k : LkHeapLeOn (HeapReach H2 (rcSupp Rkeep)) H2 H8 :=
            LkHeapLeOn.trans (hLe26.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
              (hLe68.anti fun p hp => heapReach_mono_roots
                (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                (heapReach_mono_leOn_sub (heapClosed_reach H2 _)
                  (hLe26.anti fun p' hp' => heapReach_mono_roots
                    (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp')
                  (fun _ hq => TwoZoneReach.root hq) p hp))
          have hPre8 := v2Obs_checkCtors_mkPre8 hPre6 hExtKeep7 hExtNew7
            hEnv7 hAr7 hLe68 hle78 hInv8 (by dsimp only [Fadd6] at hm8; fperm hm8)
          -- Launch `v2Obs_checkCtors_loop`!
          refine ⟨ctors, _, by
              have hm := hPre8.2.2.2.2.2.2.2.2.2.2.2
              unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm; fperm hm,
            ⟨lkIt.ctors.length, ?_⟩⟩
          have hParNd := v2Obs_parFids_nodup hFidsL hParLu2
          have hParDom2 := v2Obs_checkCtors_parDom (indices := indices) (resLvl := resLvl)
            (isKB := isKB) (hasLEB := hasLEB) hFresh hIndAbs hPreCc.2.2.2.2.2.2.2.2.1.1.1
            hParLen hnpLe hparL hFidsL hParFv2 hParOk2
          have hLoopRes := v2Obs_checkCtors_loop (ngBase := ngIdx') hFresh hCal hParamAl
            hLctxEmpty hNd hIndAbs hRecAbs hst192 hnpLe hniLe hncLe hParLen hniEq hparL hFidsL
            hParNd hImpIff hPrjIff
            hLEIff hImpZero hIsKArity hNoRecDom hResTr hIndTr hHook hLps2 hLpsRk hIndNm2 hIndNmRk
            hIc2 hIcRk hRl2 hRlRk hRn2 hRnRk hPfx2
            (fun j hj hjl hjf => ⟨(hParFv2 j hj hjl hjf).1, (hParFv2 j hj hjl hjf).2,
              hParRk j hj hjl⟩)
            hParDom2 hNdL2 hPreCc.2.2.2.2.2.2.2.1
            lkIt.ctors ctors 0#64 ngIdx' 0#32 tmpErr' ta seen0 H8 ext7 td1 [] m8
            (by simp) rfl rfl htaL hseen0L hLe28_k
            (fun _ => ⟨Nat.le_refl _, by omega, hAl8, List.nodup_nil, (fun _ h => nomatch h),
              (fun _ hk _ => by simp at hk),
              (fun _ h1 _ => by simp at h1)⟩)
            (v2Obs_listRealizes_monoOn_s1
              (P := fun H => LkConstructor.Realizes H LkPersistMap.empty) hLe28_k
              (heapClosed_reach H2 _)
              (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLe28_k (heapClosed_reach H2 _) hq)
              hCtorsRk hCtors2)
            (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe28_k
              (fun _ hq => TwoZoneReach.root hq) ctors hCtorsRk) hPre8
          -- Lift `v2IndCheckCtorsLoop` postcondition into `v2ObsStage3TargetPost` (`V2IndObsSt3`)!
          refine v2Obs_checkCtorsLoop_mono lkIt.ctors.length ctors 0#64 0#32 m8 _ _
            (fun r m3 h0 hrc0 => ?_) hLoopRes
          obtain ⟨vCtors, hChk, hSem3, ng3, te3, ta3, seen3, H3, ext3, envData3, td3,
            hta3L, hseen3L, hng3Ge, hng3Bd, hLe23, hArOk, hSeenLive3, hPre3, hAl3⟩ := h0 hrc0
          refine ⟨vCtors, hChk, hSem3, envRaw, stRaw, lparams, nparams, indType, indName, origTy,
            ctors, nctors, ngPfx, ng3, lh', ln', ic', nindices, lv', rl', rn', elimLvl', ?_⟩
          refine ⟨isNz, isImp', isK', hasPrj', hasEta', hasLE', isRec', te3, par', ta3, seen3,
            added0, idx0, min0, H3, ext3, envData3, td3, lctxN', pfxNm, uRes, rest, F, ?_⟩
          have hPre3' : v2IndTcPre st rt pool envRaw stRaw lh' ln' te3 H3 ext3 envData3 td3 lctxN'
              (bagAdd (v2BagOfOptPtr elimLvl')
                (bagAdd (v2CtOwnedBag par' nparams rn' rl' ic' lv' ngPfx) rest))
              (v2IndPosExtraMem st pool nparams indName ic' ngPfx ng3 nindices par' ta3
                (v2CtExtraMem st lparams origTy lv' rl' rn' isNz nparams
                  (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
                   cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) elimLvl' ⋆
                   cell (t := i32) (st + 140#64) isImp' ⋆ cell (t := i32) (st + 144#64) isK' ⋆
                   cell (t := i32) (st + 148#64) hasPrj' ⋆ cell (t := i32) (st + 152#64) hasEta' ⋆
                   cell (t := i32) (st + 156#64) hasLE' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
                   v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen3 F)))
              m3 := by
            rw [← hRownEq]
            have hEq := @v2Obs_st2_to_ccExtra_eq st lparams origTy lv' rl' rn' ctors nctors indType
              elimLvl' nparams isNz isImp' isK' hasPrj' hasEta' hasLE' isRec' idx0 min0 added0
              seen3 F
            exact hEq.symm ▸ hPre3
          refine ⟨hst192, hst2352, hst2480, hnpLe, hParLen, hncEq, hncLe, hniEq, hniLe, hparL,
            hta3L, hseen3L, hadded0L, hidx0L, hmin0L, hng3Bd, hArOk, ?_⟩
          refine ⟨fun k hk hkl => ⟨(hSeenLive3 k hk hkl).1, hRkeepEq ▸ (hSeenLive3 k hk hkl).2⟩,
            liveLpsIn_mono_on hLe23 (heapClosed_reach H2 _) hLpsRk hLps2,
            hRkeepEq ▸ heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe23
              (fun _ hq => TwoZoneReach.root hq) lparams hLpsRk,
            v2Obs_indType_realizes_monoOn_s1 hLe23 (heapClosed_reach H2 _) hIndTRk hIndT2,
            hRkeepEq ▸ heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe23
              (fun _ hq => TwoZoneReach.root hq) indType hIndTRk,
            liveNameIn_mono_on hLe23 (heapClosed_reach H2 _) hIndNmRk hIndNm2,
            hRkeepEq ▸ heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe23
              (fun _ hq => TwoZoneReach.root hq) indName hIndNmRk,
            liveExprIn_mono_on hLe23 (heapClosed_reach H2 _) hOrigRk hOrig2,
            hRkeepEq ▸ heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe23
              (fun _ hq => TwoZoneReach.root hq) origTy hOrigRk,
            v2Obs_listRealizes_monoOn_s1
              (P := fun H => LkConstructor.Realizes H LkPersistMap.empty) hLe23
              (heapClosed_reach H2 _)
              (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLe23 (heapClosed_reach H2 _) hq)
              hCtorsRk hCtors2,
            hRkeepEq ▸ heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe23
              (fun _ hq => TwoZoneReach.root hq) ctors hCtorsRk, ?_⟩
          refine ⟨liveNameIn_mono_on hLe23 (heapClosed_reach H2 _) hPfxRk hPfx2,
            hRnNe, liveNameIn_mono_on hLe23 (heapClosed_reach H2 _) hRnRk hRn2,
            hLvNe, liveLevelsIn_mono_on hLe23 (heapClosed_reach H2 _) hLvRk hLv2,
            hRlNe, liveLevelIn_mono_on hLe23 (heapClosed_reach H2 _) hRlRk hRl2,
            hRkeepEq ▸ heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe23
              (fun _ hq => TwoZoneReach.root hq) rl' hRlRk,
            hResTr, hIcNe, liveExprIn_mono_on hLe23 (heapClosed_reach H2 _) hIcRk hIc2,
            fun k hk hkl => ⟨parFids[k]'(by omega),
              liveExprIn_mono_on hLe23 (heapClosed_reach H2 _) (hParRk k hk hkl)
                (hParFv2 k hk hkl (by omega)).1,
              v2FvarInLctx_mono hLe23 hPreCc.2.2.2.2.2.2.2.1 (fun hne => by
                cases hPreCc.2.2.2.2.2.2.2.1 with
                | nil => exact absurd rfl hne
                | cons _ hc _ _ =>
                  exact TwoZoneReach.root (by
                    simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
                    simp only [bagSingle, ↓reduceIte]; omega))
                (hParFv2 k hk hkl (by omega)).2⟩,
            v2Obs_parLctxOk_mono hLe23 hPreCc.2.2.2.2.2.2.2.1 (fun hne => by
              cases hPreCc.2.2.2.2.2.2.2.1 with
              | nil => exact absurd rfl hne
              | cons _ hc _ _ =>
                exact TwoZoneReach.root (by
                  simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
                  simp only [bagSingle, ↓reduceIte]; omega))
              (fun k hk hkl => hParRk k (hParLen ▸ hk) hkl) hParOk2,
            v2ObsLctxFreshAt_mono hLe23 hPre3'.2.2.2.2.2.2.2.2.1.1.1 hPreCc.2.2.2.2.2.2.2.1
              (fun hne => by
                cases hPreCc.2.2.2.2.2.2.2.1 with
                | nil => exact absurd rfl hne
                | cons _ hc _ _ =>
                  exact TwoZoneReach.root (by
                    simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
                    simp only [bagSingle, ↓reduceIte]; omega))
              hng3Ge hFrL2,
            v2ObsLctxNoDup_mono hLe23 hPre3'.2.2.2.2.2.2.2.2.1.1.1 hPreCc.2.2.2.2.2.2.2.1
              (fun hne => by
                cases hPreCc.2.2.2.2.2.2.2.1 with
                | nil => exact absurd rfl hne
                | cons _ hc _ _ =>
                  exact TwoZoneReach.root (by
                    simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
                    simp only [bagSingle, ↓reduceIte]; omega)) hNdL2,
            hPiSort,
            hElNe,
            hElLive2.imp (fun ⟨h1, h2, h3⟩ => ⟨h1, h2, liveLevelIn_mono_on hLe23
                (heapClosed_reach H2 _) hElRk h3⟩)
              (fun ⟨h1, uNm, h2, h3⟩ => ⟨h1, uNm, h2, liveLevelIn_mono_on hLe23
                (heapClosed_reach H2 _) hElRk h3⟩), ?_⟩
          exact ⟨hRecIff, hImpIff, hKIff, hPrjIff, hEtaIff, hLEIff, hNzIff, hKeq, hLEeq,
            hPre3', hAl3, hHook⟩

/-- **Exact Stage-3 (`lk_v2_ind_check_ctors`) Extraction (`CastB`)**: conjoins caller `Q2` with
`v2Obs_checkCtors_walk` via `v2ObsEnvConj Γc` (ZERO `hSpecTriv`, ZERO assumed wrappers!). -/
theorem v2Obs_stage3_check_ctors_castB {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {okInd : List Nat → Prop}
    {okV : List LkName → Prop}
    {isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool}
    {invHInd : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOkInd : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {m2 : Mem 64} {Q2 : Post [i32]} {Γc : Env}
    (hFresh : EnvFreshAligned lkenv env)
    (hCal : V2IndObsStage3Callees InBound budSub env oc lkenv rt pool lps lkIt params indices
      resLvl okInd okV isKB hasLEB invHInd lctxOkInd Γc)
    (hParamAl : V2IndObsCtorParamAlign env lkenv lps lkIt params indices resLvl isKB hasLEB)
    (hLctxEmpty : ∀ {H' lctxN' lh'}, LiveLctxChainMemSafe H' lctxN' lh' →
      lctxOkInd H' lctxN' lh' .empty)
    (hSt2 : V2IndObsFullSt2 env lkenv rt pool st lps lkIt params indices resLvl okInd
      isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m2)
    (hQ2 : Γc "lk_v2_ind_check_ctors" [i64] [i32] (st, ()) m2 Q2 (fun _ _ _ _ => False)) :
    Γc "lk_v2_ind_check_ctors" [i64] [i32] (st, ()) m2
      (fun r m3 => Q2 r m3 ∧
        v2ObsStage3TargetPost InBound budSub env oc lkenv rt pool st lps lkIt params indices resLvl
          okInd isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB r m3)
      (fun _ _ _ _ => False) := by
  have hConj : v2ObsEnvConj Γc := v2ObsEnvAll_to_conj hCal.2.1.1 hCal.2.1.2.1
  have hSpec := hCal.2.2.1
  exact hConj hQ2 (hSpec (st,
    ()) m2 _ _ (v2Obs_checkCtors_walk hFresh hCal hParamAl hLctxEmpty hSt2))

/-- **Exact `v2IndStagesObs.3` Extraction (`v2Obs_stage3_check_ctors`)**: lifts
`v2Obs_stage3_check_ctors_castB` via `v2Stage3CheckOkCastB_to_checkOk`, directly matching
`UnivV2SimpleIndExtractTop.v2IndStagesObs.3`! -/
theorem v2Obs_stage3_check_ctors {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {okInd : List Nat → Prop}
    {okV : List LkName → Prop}
    {isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool}
    {invHInd : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOkInd : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {m2 : Mem 64} {Q2 : Post [i32]} {Γc : Env}
    (hFresh : EnvFreshAligned lkenv env)
    (hCal : V2IndObsStage3Callees InBound budSub env oc lkenv rt pool lps lkIt params indices
      resLvl okInd okV isKB hasLEB invHInd lctxOkInd Γc)
    (hParamAl : V2IndObsCtorParamAlign env lkenv lps lkIt params indices resLvl isKB hasLEB)
    (hLctxEmpty : ∀ {H' lctxN' lh'}, LiveLctxChainMemSafe H' lctxN' lh' →
      lctxOkInd H' lctxN' lh' .empty)
    (hCastInd : ∀ (vCtors : List VInductCtor),
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ us, us.length = lps.length → okInd us →
        let v := fun i => us.getD i 0
        let budInd := addIndTypesBudget budSub vd okInd
        ∀ {Γ A u}, InBound (u.eval v) →
          HasTypeCastB InBound budInd (vd.addIndTypes env) oc lps.length v Γ A (.sort u) →
          HasTypeB InBound budInd (vd.addIndTypes env) lps.length v Γ A (.sort u))
    (hIdxArgs : ∀ (vCtors : List VInductCtor),
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ us, us.length = lps.length → okInd us →
        let v := fun i => us.getD i 0
        let budInd := addIndTypesBudget budSub vd okInd
        ∀ c ∈ vCtors, ∀ A,
          HasTypeCastB InBound budInd (vd.addIndTypes env) oc lps.length v
            (c.fields.reverse ++ params.reverse)
            (VExpr.apps (.const vIt.name vd.indLvls)
              (VExpr.bvars params.length c.fields.length ++ c.indices)) A →
          VIndexArgsWFB InBound budInd (vd.addIndTypes env) lps.length params.length
            c.fields.length v (c.fields.reverse ++ params.reverse) [] c.indices indices)
    (hNonRecStr : ∀ (vCtors : List VInductCtor),
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      isRecB = false → vd.isRec = false →
      ∀ us, us.length = lps.length → okInd us →
        let v := fun i => us.getD i 0
        let budInd := addIndTypesBudget budSub vd okInd
        ∀ c ∈ vCtors,
          VCtorFieldsWFB InBound budInd vd (vd.addIndTypes env) v 0 params.reverse
            c.fields c.fieldSorts →
          VIndexArgsWFB InBound budInd (vd.addIndTypes env) lps.length params.length
            c.fields.length v (c.fields.reverse ++ params.reverse) [] c.indices indices →
          VCtorFieldsWFB InBound budSub vd env v 0 params.reverse c.fields c.fieldSorts ∧
          VIndexArgsWFB InBound budSub env lps.length params.length c.fields.length
            v (c.fields.reverse ++ params.reverse) [] c.indices indices)
    (hSt2 : V2IndObsFullSt2 env lkenv rt pool st lps lkIt params indices resLvl okInd
      isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m2)
    (hQ2 : Γc "lk_v2_ind_check_ctors" [i64] [i32] (st, ()) m2 Q2 (fun _ _ _ _ => False)) :
    Γc "lk_v2_ind_check_ctors" [i64] [i32] (st, ()) m2
      (fun r m3 => Q2 r m3 ∧ (r.1 = 0#32 →
        ∃ vCtors,
          v2Stage3CheckOk InBound budSub env lkenv lps lkIt params indices resLvl vCtors okInd
            isRecB isImpredB isKB hasProjsB hasLEB ∧
          V2IndObsSt3 env lkenv rt pool st lps lkIt params indices resLvl vCtors okInd
            isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m3))
      (fun _ _ _ _ => False) :=
  hCal.2.1.1 _ _ _ _ _ _ _ _
    (fun _ _ ⟨hq, hobs⟩ => ⟨hq, fun h0 =>
      let ⟨vCtors, hcb, hst3⟩ := hobs h0
      ⟨vCtors, v2Stage3CheckOkCastB_to_checkOk (hCastInd vCtors) (hIdxArgs vCtors)
        (hNonRecStr vCtors) hcb, hst3⟩⟩)
    (v2Obs_stage3_check_ctors_castB hFresh hCal hParamAl hLctxEmpty hSt2 hQ2)

end

#assert_std3 v2ObsStage3TargetPost
#assert_std3 v2Obs_assemble_stage3_ok
#assert_std3 v2Obs_st2_to_ccExtra_eq
#assert_std3 v2Obs_checkCtors_walk
#assert_std3 v2Obs_stage3_check_ctors_castB
#assert_std3 v2Obs_stage3_check_ctors

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage3Main
