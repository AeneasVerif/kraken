/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreStage4Qi
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage5Base
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalClosePass5Rule
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseBuildMinor
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs LiveCore — Compiled Stage-5 Pass-5d `V2LiveCoreSt5` Closure
  (`SingleFile/UnivV2IndObsLiveCorePass5d`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`V2LiveCoreEnvAt` / `V2LiveCoreSt5`:** pure-`Prop` Stage-5 post-state invariant pairing
   `v2Stage6DeclOk env lkenv lkenv5 ...` with live table alignment (`V2IndObsEnvTableAligned`),
   slot soundness (`v2ObsEnvSlotsMatch`), and `quot_init`/`trust_level` metadata match
   (`v2ObsEnvMetaMatch`) on the exact post-Stage-5 memory `m5`.
2. **`v2LiveCore_declRecOnLps_of_canon`:** walks compiled `v2IndDeclRecOnLps` directly on
   `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro`, using `v2LiveCore_addConst_qi_step` to
   thread `V2LiveCoreEnvAt rt st lkenv5 m5` all the way out of `v2IndDeclRecFinish`!
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsLiveCorePass5d leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCorePass5d

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.QuotProofs Env.InductiveCicBridge Env.DeclCicBridge
open Spec
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn liveLevelsIn_mono_on)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSoundBuild UnivV2SimpleIndSoundRec
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeStOps UnivV2SimpleIndSafePos
open UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeChecks1
open UnivV2SimpleIndSafeCheckCtorsBase UnivV2SimpleIndSafeDeclInd
open UnivV2SimpleIndSafeRecBase UnivV2SimpleIndSafeBuildRuleBase
open UnivV2SimpleIndExtractTop
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage1Loop
open UnivV2IndObsStage1Walk UnivV2IndObsStage3Base UnivV2IndObsStage3Walk UnivV2IndObsStage3TeleBase
open UnivV2IndObsStage4 UnivV2IndObsStage5Base
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseStages
open UnivV2IndObsFinalClosePass5Rule UnivV2IndObsFinalCloseBuildMinor
open UnivV2IndObsFieldBridgeBase (v2ObsEnvSlotsMatch v2Obs_envSlotsMatch_mono)
open UnivV2IndObsWireBase (v2ObsEnvMetaMatch v2ObsWire_mem_envData_eq
  v2ObsWire_mem_envSlotsMatch_transfer)
open UnivV2IndObsLiveCoreStage4Qi
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Pure-`Prop` Stage-5 LiveCore Post-State (`V2LiveCoreEnvAt` / `V2LiveCoreSt5`) -/

public section

/-- Same-memory environment alignment, slot soundness, and metadata match at `st + 16` (`envRaw`)
for a declared `lkenv5`. -/
@[expose] def V2LiveCoreEnvAt (rt st : BitVec 64) (lkenv5 : LkEnv) (m5 : Mem 64) : Prop :=
  ∀ (envRaw : BitVec 64) (H5 : LkHeapMap) (ext5 : AllocMap) (ed5 : LkDecodeEnvData)
    (R_c R_e : Mem 64 → Prop),
    (cell64 (st + 16#64) envRaw ⋆ R_c) m5 →
    LkLiveHeapInv rt H5 m5 →
    sfSafeEnvInv (H5, ext5) envRaw ed5 →
    (ed5.mem (H5, ext5) envRaw ⋆ R_e) m5 →
    V2IndObsEnvTableAligned m5 ed5 lkenv5 ∧
    v2ObsEnvSlotsMatch H5 ed5 lkenv5 ∧
    v2ObsEnvMetaMatch ed5 lkenv5

/-- Pure-`Prop` Stage-5 post-state invariant `V2LiveCoreSt5`: extends `V2IndObsSt5` with
`V2LiveCoreEnvAt rt st lkenv5 m5` on the exact post-Stage-5 memory `m5`! -/
@[expose] def V2LiveCoreSt5 (env : Spec.VEnv) (lkenv : LkEnv) (rt _pool st : BitVec 64)
    (lps : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
    (resLvl : VLevel) (vCtors : List VInductCtor) (_okInd : List Nat → Prop)
    (_isRecB _isImpredB isKB _hasProjsB _hasEtaB hasLEB _isNotZeroB : Bool)
    (m5 : Mem 64) : Prop :=
  ∃ lkenv5 : LkEnv,
    v2Stage6DeclOk env lkenv lkenv5 lps lkIt params indices resLvl vCtors hasLEB isKB ∧
    V2LiveCoreEnvAt rt st lkenv5 m5

end

private theorem lc5d_pack_envAt {st rt pool envRaw stRaw lh ln : BitVec 64} {te : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {Rown : Bag} {F : Mem 64 → Prop} {lkenv5 : LkEnv} {m : Mem 64}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN Rown F m)
    (hAl : V2IndObsEnvTableAligned m ed lkenv5)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenv5)
    (hMeta : v2ObsEnvMetaMatch ed lkenv5) :
    V2LiveCoreEnvAt rt st lkenv5 m := by
  intro envRaw' H5 ext5 ed5 R_c R_e hCell hLh5 hEnv5 hEd5
  have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
  have hEnvEq : envRaw' = envRaw := Option.some.inj ((loadVal_cell64 hCell).symm.trans
    (loadVal_cell64 (by unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm)))
  subst hEnvEq
  have hLh : LkLiveHeapInv rt H m :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  have ⟨hEs, hCap, _, hSlots⟩ := v2ObsWire_mem_envData_eq hPre.2.2.2.1 hEnv5
    (by unfold v2IndTcSliceMem at hm; fperm hm) hEd5
  have hAl5 : V2IndObsEnvTableAligned m ed5 lkenv5 := by
    unfold V2IndObsEnvTableAligned at hAl ⊢; rw [← hEs, ← hCap, ← hSlots]; exact hAl
  have hEdCells : ∃ RF, (cell (t := i32) (envRaw' + 32#64) ed.qi ⋆
      cell (t := i32) (envRaw' + 36#64) ed.tl ⋆ RF) m := by
    obtain ⟨mE, mR, hu, hd, hEm, hRm⟩ := sep_iff.mp
      (by unfold v2IndTcSliceMem at hm; fperm hm : (ed.mem (H, ext) envRaw' ⋆ _) m)
    unfold LkDecodeEnvData.mem at hEm
    by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hEm
      have t := sep_iff.mpr ⟨mE, mR, hu, hd, hEm.2.2, hRm⟩
      unfold lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
    · rw [ite_eq_right hes, (hPre.2.2.2.1.2.2 hes).2.2.2.2.2.1] at hEm
      have t := sep_iff.mpr ⟨mE, mR, hu, hd, hEm.2.2, hRm⟩
      unfold lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
  obtain ⟨RF, hCells⟩ := hEdCells
  exact ⟨hAl5, v2ObsWire_mem_envSlotsMatch_transfer hLh hLh5 hPre.2.2.2.1 hEnv5
    (by unfold v2IndTcSliceMem at hm; fperm hm) hEd5 hSlot,
    v2LiveCore_envMeta_of_cells hEnv5 hEd5 hCells hMeta.1 hMeta.2⟩


private theorem lc5d_recRule_monoOn {H H' : LkHeapMap} {S : BitVec 64 → Prop}
    {r : LkRecursorRule} {p : BitVec 64}
    (hle : LkHeapLeOn (HeapReach H S) H H') (hp : HeapReach H S p)
    (hL : LkRecursorRule.Realizes H LkPersistMap.empty r p) :
    LkRecursorRule.Realizes H' LkPersistMap.empty r p := by
  rcases hL with ⟨cnmP, nfP, rhsP, hc, hcnm, hnf, hrhs⟩
  have ⟨h1, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 0) (by simp) (by simp)
  have ⟨h2, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 1) (by simp) (by simp)
  have ⟨h3, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 2) (by simp) (by simp)
  exact ⟨cnmP, nfP, rhsP, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hp hc,
    liveNameIn_mono_on hle (heapClosed_reach H _) (TwoZoneReach.step hp h1) hcnm,
    liveNatIn_mono_on hle (TwoZoneReach.step hp h2) hnf,
    liveExprIn_mono_on hle (heapClosed_reach H _) (TwoZoneReach.step hp h3) hrhs⟩

private theorem lc5d_bagOfArrPrefix_set_append {arr : List (BitVec 64)} {n : Nat} {x : BitVec 64}
    (hlt : n < arr.length) :
    v2BagOfArrPrefix (n + 1) (arr.set n x) =
      bagAdd (v2BagOfOptPtr x) (v2BagOfArrPrefix n arr) := by
  funext q
  exact v2_bagOfArrPrefix_set_append hlt q

private theorem lc5d_bagOfArrPrefix_split_last {arr : List (BitVec 64)} {n : Nat}
    (hlt : n < arr.length) :
    v2BagOfArrPrefix (n + 1) arr =
      bagAdd (v2BagOfOptPtr (arr[n]'hlt)) (v2BagOfArrPrefix n arr) := by
  have h1 := lc5d_bagOfArrPrefix_set_append (arr := arr) (n := n) (x := arr[n]'hlt) hlt
  rw [List.set_getElem_self] at h1; exact h1

private theorem lc5d_bagOfArrPrefix_set_ge {arr : List (BitVec 64)} {k i : Nat} {v : BitVec 64}
    (hle : k ≤ i) : v2BagOfArrPrefix k (arr.set i v) = v2BagOfArrPrefix k arr := by
  induction k generalizing arr i with
  | zero => rfl
  | succ k ih =>
    cases arr with
    | nil => rfl
    | cons a tl =>
      cases i with
      | zero => omega
      | succ i' => simp only [List.set_cons_succ, v2BagOfArrPrefix]; rw [ih (by omega)]

private theorem lc5d_bagOfArrPrefix_pos {arr : List (BitVec 64)} {n j : Nat}
    (hj : j < n) (hjl : j < arr.length) (hne : arr[j]'hjl ≠ 0#64) :
    0 < v2BagOfArrPrefix n arr (arr[j]'hjl) := by
  induction n generalizing arr j with
  | zero => omega
  | succ n ih =>
    cases arr with
    | nil => simp at hjl
    | cons a tl =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero] at hne ⊢
        simp only [v2BagOfArrPrefix, bagAdd, v2BagOfOptPtr, ite_eq_right hne,
          bagSingle, ↓reduceIte]; omega
      | succ j' =>
        simp only [List.getElem_cons_succ] at hne ⊢
        simp only [v2BagOfArrPrefix, bagAdd]
        have := ih (by omega) (by simp at hjl; omega) hne; omega

/-- Constructively walks `v2IndDeclRecFinish`, inserting `.recInfo rv'` into `lkenv4` and
proving all 6 conjuncts of `v2Stage6DeclOk` (including `hasLEB = false → rv'.rules = [] ∧
rv'.k = false` via `V2IndObsHookGuard.2.2.2`)! -/
private theorem lc5d_stage6DeclOk_of_rec
    {env : Spec.VEnv} {lkenv lkenv4 : LkEnv} {lps recLpsV : List LkName}
    {lkIt : LkInductiveType} {params indices : List VExpr} {resLvl : VLevel}
    {vCtors : List VInductCtor} {isKB hasLEB : Bool} {recTyE : LkExpr}
    {rulesV : List LkRecursorRule} {isK' : BitVec 32} {rv' : LkRecursorVal}
    (hSem4 : V2IndObsSt4Sem env lkenv lkenv4 lps lkIt params indices resLvl vCtors isKB hasLEB)
    (hRecLpsNd : recLpsV.Nodup)
    (hRecUvars :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      vd.recUvars = recLpsV.length)
    (hRecTyTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd.addIndTypes env) lkenv4 recLpsV .empty recTyE (vd.recTypeExpr 0 vIt))
    (hNoLE : hasLEB = false → rulesV = [] ∧ isK' = 0#32)
    (hRv'Cv : rv'.toConstantVal = ⟨LkName.str lkIt.name "rec".toUTF8.toList, recLpsV, recTyE⟩)
    (hRv'Rules : rv'.rules = rulesV)
    (hRv'K : (rv'.k = true) = ((isK' &&& 1#32 &&& 1#32) ≠ 0#32)) :
    v2Stage6DeclOk env lkenv (lkenv4.setConst (.recInfo rv')) lps lkIt params indices resLvl
      vCtors hasLEB isKB := by
  let lkenv5 := lkenv4.setConst (.recInfo rv')
  have hRvNm : (LkConstInfo.recInfo rv').name =
      vNameToLkName (lkNameToVName lkIt.name).mkRec := by
    simp [LkConstInfo.name, LkConstInfo.toConstantVal, hRv'Cv, v2Obs_mkRec_name_eq]
  have hPres45 : ∀ nm ci, lkenv4.find? nm = some ci → lkenv5.find? nm = some ci := by
    intro nm ci hf
    have hne : nm ≠ (LkConstInfo.recInfo rv').name := by
      rw [hRvNm]; intro heq; subst heq; rw [hSem4.2.2.2.2.1] at hf; cases hf
    dsimp only [lkenv5]; rw [v2Obs_lkenv_setConst_ne_s4 hne]; exact hf
  refine ⟨by rw [v2Obs_lkenv_setConst_quotInit]; exact hSem4.2.1,
    fun nm ci hf => hPres45 nm ci (hSem4.2.2.1 nm ci hf), ?_, ?_, ?_, ?_⟩
  · intro nm ci hf
    by_cases hEq : nm = (LkConstInfo.recInfo rv').name
    · rw [hEq, v2Obs_lkenv_setConst_self_s4] at hf; injection hf with hci; subst hci
      exact Or.inr ⟨0, lkIt, rfl, Or.inr (Or.inr ⟨hEq ▸ hRvNm, rv', rfl⟩)⟩
    · rw [v2Obs_lkenv_setConst_ne_s4 hEq] at hf
      rcases hSem4.2.2.2.1 nm ci hf with h0 | ⟨h1, hiv⟩ | ⟨ciIdx, lkC, hget, hnm, hcv⟩
      · exact Or.inl h0
      · exact Or.inr ⟨0, lkIt, rfl, Or.inl ⟨h1, hiv⟩⟩
      · exact Or.inr ⟨0, lkIt, rfl, Or.inr (Or.inl ⟨ciIdx, lkC, hget, hnm, hcv⟩)⟩
  · obtain ⟨iv, hiv1, hiv2, hiv3, hiv4⟩ := hSem4.2.2.2.2.2.1
    exact ⟨iv, hPres45 _ _ hiv1, hiv2, hiv3,
      trExprS_mono_env ⟨fun _ _ h => h, fun _ h => h⟩ hPres45 hiv4⟩
  · intro ciIdx lkC vC hlk hv
    obtain ⟨hnm, cv, hcv1, hcv2, hcv3, hcv4⟩ := hSem4.2.2.2.2.2.2 ciIdx lkC vC hlk hv
    exact ⟨hnm, cv, hPres45 _ _ hcv1, hcv2, hcv3,
      trExprS_mono_env ⟨fun _ _ h => h, fun _ h => h⟩ hPres45 hcv4⟩
  · refine ⟨rv', hRvNm ▸ v2Obs_lkenv_setConst_self_s4, fun hF => ?_,
      hRv'Cv ▸ hRecLpsNd, hRv'Cv ▸ hRecUvars,
      hRv'Cv ▸ trExprS_mono_env ⟨fun _ _ h => h, fun _ h => h⟩ hPres45 hRecTyTr⟩
    obtain ⟨hRnil, hK0⟩ := hNoLE hF
    refine ⟨by rw [hRv'Rules, hRnil], ?_⟩
    cases hk : rv'.k
    · rfl
    · rw [hk, hK0] at hRv'K; exact absurd rfl (Eq.mp hRv'K rfl)

private theorem lc5d_declRecFinish_walk
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {env : Spec.VEnv} {lkenv lkenv4 : LkEnv}
    {st rt pool envRaw stRaw lh ln nparams indName nindices rn nMin nAdd recTy recLps rules :
      BitVec 64} {te isK' : BitVec 32} {added : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {Rown : Bag}
    {lps recLpsV : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {recTyE : LkExpr} {rulesV : List LkRecursorRule}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hCal4 : V2IndObsStage4Callees rt pool (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro))
    (hAddSpec : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_add_const"
      (v2IndAddConstSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)))
    (hRecMk : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_rec_val_mk"
      v2RecValMkSpec)
    (hRecFin : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_rec_val_finish"
      v2ObsRecValFinishSpec)
    (hCiRec : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_cinfo_mk_rec"
      (v2CinfoMkSpec (fun H v p => LkRecursorVal.Realizes H LkPersistMap.empty v p)
        LkConstInfo.recInfo))
    (hSem4 : V2IndObsSt4Sem env lkenv lkenv4 lps lkIt params indices resLvl vCtors isKB hasLEB)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16) (hnMinLe : nMin.toNat ≤ 64)
    (hAddL : added.length = 68) (hAddLt : nAdd.toNat < 68)
    (hRecLpsNd : recLpsV.Nodup)
    (hRecUvars :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      vd.recUvars = recLpsV.length)
    (hRecTyTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd.addIndTypes env) lkenv4 recLpsV .empty recTyE (vd.recTypeExpr 0 vIt))
    (hNoLE : hasLEB = false → rulesV = [] ∧ isK' = 0#32)
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) indName)
    (hRn : LiveNameIn H rn (LkName.str lkIt.name "rec".toUTF8.toList))
    (hRnR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) rn)
    (hRecTyNe : recTy ≠ 0#64) (hRecTy : LiveExprIn H recTy recTyE) (hRecLpsNe : recLps ≠ 0#64)
    (hRecLps : LiveLpsIn H recLps recLpsV) (hRulesNe : rules ≠ 0#64)
    (hRules : LkListRealizes H LkPersistMap.empty (LkRecursorRule.Realizes H LkPersistMap.empty)
      rulesV rules)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
      (bagAdd (v2BagOfOptPtr rules) (bagAdd (v2BagOfOptPtr recLps)
        (bagAdd (v2BagOfOptPtr recTy) Rown)))
      (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆
        cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 128#64) rn ⋆
        cell64 (st + 216#64) nindices ⋆ cell64 (st + 248#64) nMin ⋆
        cell (t := i32) (st + 144#64) isK' ⋆ F) m)
    (hAl : V2IndObsEnvTableAligned m envData lkenv4) (hSlot : v2ObsEnvSlotsMatch H envData lkenv4)
    (hMeta : v2ObsEnvMetaMatch envData lkenv4) (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m')
    (hOkQ : ∀ (lkenv5 : LkEnv) (m' : Mem 64),
      v2Stage6DeclOk env lkenv lkenv5 lps lkIt params indices resLvl vCtors hasLEB isKB →
      V2LiveCoreEnvAt rt st lkenv5 m' →
      Q (0#32, ()) m') :
    v2IndDeclRecFinish (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      st rt recTy recLps Q rules m := by
  have hCal4' := hCal4
  rcases hCal4' with ⟨_, _, _, _, hInc, hDec, _, _, _, _, _, hNil, hCons, hBox, hCval, _, _, _,
    _, _, _, _⟩
  let Rkeep := bagAdd (v2BagOfOptPtr lh) Rown
  let Rall0 := bagAdd td.bag (bagAdd envData.bag Rkeep)
  let Ffull (na : BitVec 64) (addV : List (BitVec 64)) :=
    cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) na ⋆ array64 (st + 1040#64) addV ⋆
    cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 128#64) rn ⋆ cell64 (st + 216#64) nindices ⋆ cell64 (st + 248#64) nMin ⋆
    cell (t := i32) (st + 144#64) isK' ⋆ F
  have hIndNmNe : indName ≠ 0#64 := v2_pos_liveName_ne_zero hIndNm
  have hRnNe : rn ≠ 0#64 := v2_pos_liveName_ne_zero hRn
  unfold v2IndDeclRecFinish
  refine ⟨indName, _, by
      have hm := hPre.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm,
    ?_⟩
  dsimp only
  have hIndNmRa : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr rules) (bagAdd (v2BagOfOptPtr recLps)
        (bagAdd (v2BagOfOptPtr recTy) Rown))))))) indName :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hIndNmR
  refine ⟨_, v2_pos_inc_step hInc hIndNmNe hPre (v2_liveName_liveObj hIndNm)
      (Or.inr (Or.inr hIndNmRa)) fun m1 hLe01 hPre1 => ?_, fun _ _ h => h⟩
  let H1 := H.incAtN indName 1
  refine ⟨indName, _, by
      have hm := hPre1.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm
      fperm hm, ?_⟩
  dsimp only
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun nil0 mx => nil0 = 1#64 ∧ mx = m1) hNil
    ⟨rfl, rfl⟩) fun nil0 mx ⟨hnil, hmx⟩ => ?_
  cases hnil; cases hmx
  let Rall1 := bagAdd (v2BagOfOptPtr rules) (bagAdd (v2BagOfOptPtr recLps)
    (bagAdd (v2BagOfOptPtr recTy) Rall0))
  have hInvAll : v2HeapInv H1 (rcAdd1 (rcAdd1 Rall1 indName) 1#64) :=
    (show rcAdd1 (rcAdd1 Rall1 indName) 1#64 =
      rcAdd1 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr indName) (bagAdd (v2BagOfOptPtr rules)
          (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy) Rown))))))) 1#64 from by
      funext q; simp only [Rall1, Rall0, Rkeep, rcAdd1, bagAdd, v2BagOfOptPtr]
      rw [ite_eq_right hIndNmNe]; simp only [bagSingle]; split <;> split <;> omega) ▸
    v2HeapInv_add_scalar hPre1.2.2.2.2.2.2.2.2.1 (Or.inr (by decide : isTaggedScalar 1#64 = true))
  refine v2Obs_call1_of_has hCons ⟨H1, ext, Rall1, lkIt.name, [],
    v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H1 ext envData td (Ffull nAdd added),
    hInvAll, hPre1.2.2.2.2.2.2.2.2.2.2.1,
    liveNameIn_mono_on hLe01 (heapClosed_reach H _)
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        hIndNmR) hIndNm,
    rfl, hPre1.2.2.2.2.2.2.2.2.2.2.2, fun allP H2 m2 hLe12 hInv2 hAllL hm2 => ?_⟩
  dsimp only
  have hLe02 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr rules) (bagAdd (v2BagOfOptPtr recLps)
        (bagAdd (v2BagOfOptPtr recTy) Rown))))))) H H2 :=
    LkHeapLeOn.trans hLe01 (hLe12.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rall1, Rall0, Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01 (fun _ hq =>
        TwoZoneReach.root hq) p hp))
  by_cases hall0 : allP = 0#64
  · rw [ite_eq_left hall0]; rw [ite_eq_left hall0] at hInv2
    have hInv2' : v2HeapInv H2 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr rules) (bagAdd (v2BagOfOptPtr recTy)
          (bagAdd (v2BagOfOptPtr recLps) Rown)))))) :=
      (show Rall1 = bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr rules) (bagAdd (v2BagOfOptPtr recTy)
          (bagAdd (v2BagOfOptPtr recLps) Rown))))) from by
        funext q; simp only [Rall1, Rall0, Rkeep, bagAdd]; omega) ▸ hInv2
    have hPre2 := v2_cc_tcPre_of_baseStep (restBase := bagAdd (v2BagOfOptPtr rules)
        (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy) Rown))) hPre1
      (hLe12.anti fun p hp => heapReach_mono_roots (fun q hq => by
        simp only [Rall1, Rall0, Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp) hInv2' hm2
    refine ⟨_, v2_pos_dec_extra_step hDec hRulesNe hPre2 fun _ _ m3 _ hPre3 => ?_, fun _ _ h => h⟩
    refine ⟨_, v2_pos_dec_extra_step hDec hRecTyNe hPre3 fun _ _ m4 _ hPre4 => ?_, fun _ _ h => h⟩
    exact ⟨_, v2_pos_dec_extra_step hDec hRecLpsNe hPre4 fun _ _ m5 _ _ =>
      hErrQ 15#32 m5 (by decide), fun _ _ h => h⟩
  · rw [ite_eq_right hall0]; rw [ite_eq_right hall0] at hInv2
    have hInv2' : v2HeapInv H2 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr rules)
          (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy) Rown))))))) :=
      (show rcAdd1 Rall1 allP = bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr rules)
          (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy) Rown)))))) from by
        funext q; simp only [Rall1, Rall0, Rkeep, rcAdd1, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hall0]; simp only [bagSingle]; split <;> omega) ▸ hInv2
    have hPre2 := v2_cc_tcPre_of_baseStep (restBase := bagAdd (v2BagOfOptPtr rules)
        (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy) Rown))) hPre1
      (hLe12.anti fun p hp => heapReach_mono_roots (fun q hq => by
        simp only [Rall1, Rall0, Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp) hInv2' hm2
    refine ⟨rn, _, by
        have hm := hPre2.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm
        fperm hm, ?_⟩
    have hRn2 := liveNameIn_mono_on hLe02 (heapClosed_reach H _)
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hRnR) hRn
    have hRnR2 : HeapReach H2 (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr rules)
          (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy) Rown)))))))) rn :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02 (fun _ hq => TwoZoneReach.root hq)
          rn (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
            hRnR))
    refine ⟨_, v2_pos_inc_step hInc hRnNe hPre2 (v2_liveName_liveObj hRn2)
        (Or.inr (Or.inr hRnR2)) fun m3 hLe23 hPre3 => ?_, fun _ _ h => h⟩
    let H3 := H2.incAtN rn 1
    have hLe03 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr rules) (bagAdd (v2BagOfOptPtr recLps)
          (bagAdd (v2BagOfOptPtr recTy) Rown))))))) H H3 :=
      LkHeapLeOn.trans hLe02 (hLe23.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02 (fun _ hq =>
          TwoZoneReach.root hq) p hp))
    have hPre3' : v2IndTcPre st rt pool envRaw stRaw lh ln te H3 ext envData td lctxN
        (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy)
          (bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr rules) Rown)))))
        (Ffull nAdd added) m3 :=
      (show bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr rules)
          (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy) Rown)))) =
        bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy)
          (bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr rules) Rown)))) from by
        funext q; simp only [bagAdd]; omega) ▸ hPre3
    refine ⟨rn, _, by
        have hm := hPre3'.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm
        dsimp only [Ffull] at hm; fperm hm, ?_⟩
    refine ⟨_, v2_cc_cval_mk_step hCval hRnNe hRecLpsNe hRecTyNe hPre3'
        (liveNameIn_mono_on hLe03 (heapClosed_reach H _)
          (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
            hRnR) hRn)
        (liveLpsIn_mono_on hLe03 (heapClosed_reach H _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hRecLpsNe]
          simp only [bagSingle, ↓reduceIte]; omega)) hRecLps)
        (liveExprIn_mono_on hLe03 (heapClosed_reach H _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hRecTyNe]
          simp only [bagSingle, ↓reduceIte]; omega)) hRecTy)
        fun rcval H4 m4 hLe34 hrcval hPre4 => ?_, fun _ _ h => h⟩
    dsimp only
    by_cases hcv0 : rcval = 0#64
    · rw [ite_eq_left hcv0]
      have hPre4' : v2IndTcPre st rt pool envRaw stRaw lh ln te H4 ext envData td lctxN
          (bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr rules) Rown))
            (Ffull nAdd added) m4 := by
        have hBag : bagAdd (v2BagOfOptPtr rcval) (bagAdd (v2BagOfOptPtr allP)
            (bagAdd (v2BagOfOptPtr rules) Rown)) =
            bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr rules) Rown) := by
          funext q; simp only [hcv0, v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega
        exact hBag ▸ hPre4
      refine ⟨_, v2_pos_dec_extra_step hDec hall0 hPre4' fun _ _ m5 _ hPre5 => ?_, fun _ _ h => h⟩
      exact ⟨_, v2_pos_dec_extra_step hDec hRulesNe hPre5 fun _ _ m6 _ _ =>
        hErrQ 15#32 m6 (by decide),
        fun _ _ h => h⟩
    · rw [ite_eq_right hcv0]
      have hLe04 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr rules) Rown))))) H H4 :=
        LkHeapLeOn.trans (hLe03.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
          (hLe34.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H _) (hLe03.anti fun p' hp' =>
              heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp')
              (fun _ hq => TwoZoneReach.root hq) p hp))
      have hAll4 := liveLpsIn_mono_on hLe34 (heapClosed_reach H3 _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hall0]
        simp only [bagSingle, ↓reduceIte]; omega))
        (liveLpsIn_mono_on hLe23 (heapClosed_reach H2 _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hall0]
          simp only [bagSingle, ↓reduceIte]; omega)) (hAllL hall0))
      have hRules4 := v2Obs_listRealizes_monoOn_s1
        (P := fun H => LkRecursorRule.Realizes H LkPersistMap.empty) hLe04 (heapClosed_reach H _)
        (fun _ _ hq => lc5d_recRule_monoOn hLe04 hq)
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hRulesNe]
          simp only [bagSingle, ↓reduceIte]; omega)) hRules
      have hm4 := hPre4.2.2.2.2.2.2.2.2.2.2.2
      refine ⟨nparams, _, by
          unfold v2IndTcSliceMem v2IndTcOuterMem at hm4; dsimp only [Ffull] at hm4; fperm hm4,
        ?_⟩
      dsimp only
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun bnp mx => bnp = lkBox nparams ∧ mx = m4)
          hBox ⟨rfl, rfl⟩) fun bnp mx ⟨hbnp, hmx⟩ => ?_
      cases hbnp; cases hmx
      refine ⟨nindices, _, by
          unfold v2IndTcSliceMem v2IndTcOuterMem at hm4; dsimp only [Ffull] at hm4; fperm hm4,
        ?_⟩
      dsimp only
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun bni mx => bni = lkBox nindices ∧ mx = m4)
          hBox ⟨rfl, rfl⟩) fun bni mx ⟨hbni, hmx⟩ => ?_
      cases hbni; cases hmx
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun b1 mx => b1 = lkBox 1#64 ∧ mx = m4)
          hBox ⟨rfl, rfl⟩) fun b1 mx ⟨hb1, hmx⟩ => ?_
      cases hb1; cases hmx
      let Rrv := bagAdd (v2BagOfOptPtr rules) Rall0
      have hInvRv : v2HeapInv H4 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 Rrv rcval) allP)
          (lkBox nparams)) (lkBox nindices)) (lkBox 1#64)) := by
        have h1 := v2_di_add_box_scalar 1#64
          (v2_di_add_box_scalar nindices (v2_di_add_box_scalar nparams hPre4.2.2.2.2.2.2.2.2.1))
        have hEq : rcAdd1 (rcAdd1 (rcAdd1 (bagAdd td.bag (bagAdd envData.bag
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr rcval)
              (bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr rules) Rown))))))
            (lkBox nparams)) (lkBox nindices)) (lkBox 1#64) =
            rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 Rrv rcval) allP)
              (lkBox nparams)) (lkBox nindices)) (lkBox 1#64) := by
          funext q; simp only [Rrv, Rall0, Rkeep, rcAdd1, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hcv0, ite_eq_right hall0]; simp only [bagSingle]
          split <;> split <;> split <;> split <;> split <;> omega
        exact hEq ▸ h1
      refine v2Obs_call1_of_has hRecMk ⟨H4, ext, Rrv,
        ⟨LkName.str lkIt.name "rec".toUTF8.toList, recLpsV, recTyE⟩,
        [lkIt.name], nparams.toNat, nindices.toNat, 1,
        v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H4 ext envData td (Ffull nAdd added),
        hInvRv, hPre4.2.2.2.2.2.2.2.2.2.2.1, hrcval hcv0, hAll4,
        v2_di_liveNat_lkBox nparams (by omega), v2_di_liveNat_lkBox nindices (by omega),
        v2_di_liveNat_lkBox 1#64 (by decide), hm4, fun rv0 H5 m5 hLe45 hInv5 hRv0L hm5 => ?_⟩
      dsimp only
      refine ⟨nMin, _, by
          unfold v2IndTcSliceMem v2IndTcOuterMem at hm5; dsimp only [Ffull] at hm5; fperm hm5,
        ?_⟩
      dsimp only
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun bnm mx => bnm = lkBox nMin ∧ mx = m5)
          hBox ⟨rfl, rfl⟩) fun bnm mx ⟨hbnm, hmx⟩ => ?_
      cases hbnm; cases hmx
      refine ⟨isK', _, by
          unfold v2IndTcSliceMem v2IndTcOuterMem at hm5; dsimp only [Ffull] at hm5; fperm hm5,
        ?_⟩
      dsimp only
      have hInvFin : v2HeapInv H5 (bagAdd (v2BagOfOptPtr rv0) (rcAdd1 (rcAdd1 Rall0 (lkBox nMin))
          rules)) := by
        have h1 := v2_di_add_box_scalar nMin hInv5
        by_cases h0 : rv0 = 0#64
        · rw [ite_eq_left h0] at h1
          have hEq : rcAdd1 Rrv (lkBox nMin) = bagAdd (v2BagOfOptPtr rv0)
              (rcAdd1 (rcAdd1 Rall0 (lkBox nMin)) rules) := by
            funext q; simp only [h0, Rrv, Rall0, Rkeep, rcAdd1, bagAdd, v2BagOfOptPtr, ↓reduceIte,
              bagEmpty]; rw [ite_eq_right hRulesNe]; simp only [bagSingle]; split <;> split <;>
                omega
          exact hEq ▸ h1
        · rw [ite_eq_right h0] at h1
          have hEq : rcAdd1 (rcAdd1 Rrv rv0) (lkBox nMin) = bagAdd (v2BagOfOptPtr rv0)
              (rcAdd1 (rcAdd1 Rall0 (lkBox nMin)) rules) := by
            funext q; simp only [Rrv, Rall0, Rkeep, rcAdd1, bagAdd, v2BagOfOptPtr]
            rw [ite_eq_right h0, ite_eq_right hRulesNe]; simp only [bagSingle]
            split <;> split <;> split <;> omega
          exact hEq ▸ h1
      have hFr5 : LkExtFramed ext
          (v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H5 ext envData td (Ffull nAdd added)) :=
        fun q c hq mx hmx => hPre4.2.2.2.2.2.2.2.2.2.2.1 q c hq mx (by
          have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H5) (HB := H4))
            (by unfold v2IndTcSliceMem at hmx; fperm hmx)
          have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H5) (HB := H4)) (by fperm h1)
          unfold v2IndTcSliceMem; fperm h2)
      have hm5' : (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext ⋆
          v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H5 ext envData td
            (Ffull nAdd added)) m5 := by
        have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H4) (HB := H5))
          (by unfold v2IndTcSliceMem at hm5; fperm hm5)
        have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H4) (HB := H5)) (by fperm h1)
        unfold v2IndTcSliceMem; fperm h2
      have hRules5 := v2Obs_listRealizes_monoOn_s1
        (P := fun H => LkRecursorRule.Realizes H LkPersistMap.empty) hLe45 (heapClosed_reach H4 _)
        (fun _ _ hq => lc5d_recRule_monoOn hLe45 hq)
        (TwoZoneReach.root (by
          simp only [Rrv, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hRulesNe]
          simp only [bagSingle, ↓reduceIte]; omega)) hRules4
      refine v2Obs_call1_of_has hRecFin ⟨H5, ext, Rall0, nMin.toNat,
        ⟨⟨LkName.str lkIt.name "rec".toUTF8.toList, recLpsV, recTyE⟩,
          [lkIt.name], nparams.toNat, nindices.toNat, 1, 0, [], false, false⟩,
        rulesV,
        v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H5 ext envData td (Ffull nAdd added),
        by by_cases h0 : rv0 = 0#64
           · exact Or.inl h0
           · exact Or.inr ⟨(hRv0L h0).1, by dsimp only; omega, (hRv0L h0).2⟩,
        hInvFin, hFr5, v2_di_liveNat_lkBox nMin (by omega), hRules5, hm5',
        fun rval H6 m6 hLe56 hInv6 hRv1L hm6 => ?_⟩
      dsimp only
      by_cases hrv1 : rval = 0#64
      · rw [ite_eq_left hrv1]; exact hErrQ 15#32 m6 (by decide)
      · rw [ite_eq_right hrv1]; rw [ite_eq_right hrv1] at hInv6
        obtain ⟨rv', hRv'Cv, hRv'Rules, hRv'K, hRv'L, hRv'Ar⟩ := hRv1L hrv1
        have hFr6 : LkExtFramed ext
            (v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H6 ext envData td
              (Ffull nAdd added)) :=
          fun q c hq mx hmx => hFr5 q c hq mx (by
            have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H6) (HB := H5))
              (by unfold v2IndTcSliceMem at hmx; fperm hmx)
            have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H6) (HB := H5)) (by fperm h1)
            unfold v2IndTcSliceMem; fperm h2)
        have hm6' : (LkTwoZoneExtInv rt H6 LkPersistMap.empty ext ⋆
            v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H6 ext envData td
              (Ffull nAdd added)) m6 := by
          have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H5) (HB := H6))
            (by unfold v2IndTcSliceMem at hm6; fperm hm6)
          have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H5) (HB := H6)) (by fperm h1)
          unfold v2IndTcSliceMem; fperm h2
        refine v2Obs_call1_of_has hCiRec ⟨H6, ext, Rall0, rv',
          v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H6 ext envData td (Ffull nAdd added),
          hInv6, hFr6, hRv'L, hm6', fun rci H7 m7 hLe67 hInv7 hRciL hm7 => ?_⟩
        dsimp only
        by_cases hrci0 : rci = 0#64
        · rw [ite_eq_left hrci0]; exact hErrQ 15#32 m7 (by decide)
        · rw [ite_eq_right hrci0]; rw [ite_eq_right hrci0] at hInv7
          have hLe47 : LkHeapLeOn (HeapReach H4 (rcSupp Rall0)) H4 H7 :=
            LkHeapLeOn.trans (hLe45.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [Rrv, rcSupp, bagAdd] at hq ⊢; omega) hp)
              (LkHeapLeOn.trans (hLe56.anti fun p hp =>
                heapReach_mono_leOn_sub (heapClosed_reach H4 _)
                (hLe45.anti fun p' hp' => heapReach_mono_roots
                  (fun q hq => by simp only [Rrv, rcSupp, bagAdd] at hq ⊢; omega) hp')
                (fun _ hq => TwoZoneReach.root hq) p hp)
                (hLe67.anti fun p hp => heapReach_mono_leOn_sub (heapClosed_reach H4 _)
                  (LkHeapLeOn.trans (hLe45.anti fun p' hp' => heapReach_mono_roots
                    (fun q hq => by simp only [Rrv, rcSupp, bagAdd] at hq ⊢; omega) hp')
                    (hLe56.anti fun p' hp' => heapReach_mono_leOn_sub (heapClosed_reach H4 _)
                      (hLe45.anti fun p'' hp'' => heapReach_mono_roots
                        (fun q hq => by simp only [Rrv, rcSupp, bagAdd] at hq ⊢; omega) hp'')
                      (fun _ hq => TwoZoneReach.root hq) p' hp'))
                  (fun _ hq => TwoZoneReach.root hq) p hp))
          have hInv7' : v2HeapInv H7 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr rci) Rown)))) := by
            have hEq : rcAdd1 Rall0 rci =
              bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
                (bagAdd (v2BagOfOptPtr rci) Rown))) := by
              funext q; simp only [Rall0, Rkeep, rcAdd1, bagAdd, v2BagOfOptPtr]
              rw [ite_eq_right hrci0]; simp only [bagSingle]; split <;> omega
            exact hEq ▸ hInv7
          have hm7' : (LkTwoZoneExtInv rt H7 LkPersistMap.empty ext ⋆
              v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H4 ext envData td
                (Ffull nAdd added)) m7 := by
            have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H6) (HB := H4))
              (by unfold v2IndTcSliceMem at hm7; fperm hm7)
            have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H6) (HB := H4)) (by fperm h1)
            unfold v2IndTcSliceMem; fperm h2
          have hPre7_raw := v2_cc_tcPre_of_baseStep (restBase := Rown) hPre4 hLe47 hInv7' hm7'
          have hF7Eq : Ffull nAdd added =
              (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆
                (cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
                  cell64 (st + 128#64) rn ⋆ cell64 (st + 216#64) nindices ⋆
                    cell64 (st + 248#64) nMin ⋆
                  cell (t := i32) (st + 144#64) isK' ⋆ F)) := by
            funext mx; apply propext; dsimp only [Ffull]; constructor <;> intro h <;> fperm h
          have hPre7 := hF7Eq ▸ hPre7_raw
          have hLe07_e : LkHeapLeOn (HeapReach H (rcSupp envData.bag)) H H7 :=
            LkHeapLeOn.trans (hLe04.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
              (hLe47.anti fun p hp => heapReach_mono_roots
                (fun q hq => by simp only [Rall0, rcSupp, bagAdd] at hq ⊢; omega)
                (heapReach_mono_leOn_sub (heapClosed_reach H _) (hLe04.anti fun p' hp' =>
                  heapReach_mono_roots (fun q hq =>
                    by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp')
                  (fun _ hq => TwoZoneReach.root hq) p hp))
          have hAl7 := v2Obs_al_of_tcPre hPre hPre7 hLe07_e hAl
          have hSlot7 : v2ObsEnvSlotsMatch H7 envData lkenv4 :=
            v2Obs_envSlotsMatch_mono (R := bagEmpty) hPre.2.2.2.1
              hPre7.2.2.2.2.2.2.2.2.1.1.1
              (hLe07_e.anti fun _ => heapReach_mono_roots fun q hq => by
                simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega) hSlot
          refine ⟨rn, _, by
              have hm := hPre7.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm
              fperm hm, ?_⟩
          dsimp only
          refine v2LiveCore_addConst_qi_step deps api hL2Sub ro hL1Le hB128 hAddSpec hAddL hAddLt
            (fun rv h => by injection h with hEq; subst hEq; exact hRv'Ar)
            (hRciL hrci0) hrci0 hPre7 hAl7 hSlot7
            (fun rc _ _ _ _ hrc hPre8 =>
              ⟨_, v2_pos_dec_extra_step hDec hrci0 hPre8 fun _ _ m9 _ _ => hErrQ rc m9 hrc,
                fun _ _ h => h⟩)
            fun H8 ext8 ed8 m8 _ hQi8 hTl8 hPre8 hAl8 hSlot8 => ?_
          refine ⟨_, v2_pos_dec_extra_step hDec hrci0 hPre8 fun _ H9 m9 hLe89 hPre9 => ?_,
            fun _ _ h => h⟩
          -- Prove all 6 conjuncts of `v2Stage6DeclOk` + `V2LiveCoreEnvAt` on `lkenv5`!
          let lkenv5 := lkenv4.setConst (.recInfo rv')
          have hAl9 := v2Obs_al_of_tcPre hPre8 hPre9
            (hLe89.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [rcSupp, bagAdd] at hq ⊢; omega) hAl8
          have hSlot9 : v2ObsEnvSlotsMatch H9 ed8 lkenv5 :=
            v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lh) Rown) hPre8.2.2.2.1
              hPre9.2.2.2.2.2.2.2.2.1.1.1
              (hLe89.anti fun _ => heapReach_mono_roots fun q hq => by
                simp only [rcSupp, bagAdd] at hq ⊢; omega) hSlot8
          have hMeta9 : v2ObsEnvMetaMatch ed8 lkenv5 :=
            ⟨by rw [hQi8, v2Obs_lkenv_setConst_quotInit]; exact hMeta.1,
             by rw [hTl8]; exact hMeta.2⟩
          have hAt9 : V2LiveCoreEnvAt rt st lkenv5 m9 :=
            lc5d_pack_envAt hPre9 hAl9 hSlot9 hMeta9
          exact hOkQ lkenv5 m9
            (lc5d_stage6DeclOk_of_rec hSem4 hRecLpsNd hRecUvars hRecTyTr hNoLE hRv'Cv hRv'Rules
              hRv'K) hAt9

/-- Constructively walks `v2IndDeclRecRulesConsLoop` (`rules_arr[0..rj) → rules` list). -/

private theorem lc5d_rulesConsLoop_walk {Γc : Env}
    {st rt pool envRaw stRaw lh ln recTy recLps : BitVec 64} {te : BitVec 32}
    {H0 : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {Rown : Bag} {F : Mem 64 → Prop} {Q : Post [i32]}
    {onDone : BitVec 64 → Mem 64 → Prop}
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γc.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hConsRule : Γc.Has "lk_list_cons"
      (v2ListConsSpec (fun H p r => LkRecursorRule.Realizes H LkPersistMap.empty r p)))
    (hRecTyNe : recTy ≠ 0#64) (hRecLpsNe : recLps ≠ 0#64)
    (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m') :
    let RkeepE := bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy) Rown)))
    ∀ (k : Nat) (rj rules : BitVec 64) (rulesArr : List (BitVec 64))
      (accRules : List LkRecursorRule) (H : LkHeapMap) (m : Mem 64),
      rj.toNat ≤ k → rj.toNat ≤ 64 → rulesArr.length = 64 →
      LkHeapLeOn (HeapReach H0 (rcSupp RkeepE)) H0 H →
      rules ≠ 0#64 →
      LkListRealizes H LkPersistMap.empty (LkRecursorRule.Realizes H LkPersistMap.empty)
        accRules rules →
      (∀ j (_hj : j < rj.toNat) (hjl : j < rulesArr.length),
        ∃ r0 : LkRecursorRule, LkRecursorRule.Realizes H LkPersistMap.empty r0 (rulesArr[j]'hjl)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
        (bagAdd (v2BagOfArrPrefix rj.toNat rulesArr) (bagAdd (v2BagOfOptPtr rules)
          (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy) Rown))))
        (array64 (st + 4400#64) rulesArr ⋆ F) m →
      (∀ (rulesF : BitVec 64) (rulesVF : List LkRecursorRule) (rulesArrF : List (BitVec 64))
        (HF : LkHeapMap) (mF : Mem 64),
        rulesArrF.length = 64 → rulesF ≠ 0#64 →
        LkHeapLeOn (HeapReach H0 (rcSupp RkeepE)) H0 HF →
        LkListRealizes HF LkPersistMap.empty (LkRecursorRule.Realizes HF LkPersistMap.empty)
          rulesVF rulesF →
        v2IndTcPre st rt pool envRaw stRaw lh ln te HF ext envData td lctxN
          (bagAdd (v2BagOfOptPtr rulesF) (bagAdd (v2BagOfOptPtr recLps)
            (bagAdd (v2BagOfOptPtr recTy) Rown)))
          (array64 (st + 4400#64) rulesArrF ⋆ F) mF →
        onDone rulesF mF) →
      v2IndDeclRecRulesConsLoop Γc st rt recTy recLps onDone Q k rj rules m := by
  let RkeepE := bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
    (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy) Rown)))
  dsimp only
  intro k; induction k with
  | zero =>
    intro rj rules rulesArr accRules H m hle _ hArrL hLe0 hRNe hRL _ hPre hDone
    have h0 : rj.toNat = 0 := Nat.eq_zero_of_le_zero hle
    have hBag0 : bagAdd (v2BagOfArrPrefix rj.toNat rulesArr) (bagAdd (v2BagOfOptPtr rules)
        (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy) Rown))) =
        bagAdd (v2BagOfOptPtr rules) (bagAdd (v2BagOfOptPtr recLps)
          (bagAdd (v2BagOfOptPtr recTy) Rown)) := by
      funext q; simp only [h0, v2BagOfArrPrefix, bagAdd, bagEmpty]; omega
    exact ⟨by simp [BitVec.ult, h0],
      hDone rules accRules rulesArr H m hArrL hRNe hLe0 hRL (hBag0 ▸ hPre)⟩
  | succ k ih =>
    intro rj rules rulesArr accRules H m hle hrjLe hArrL hLe0 hRNe hRL hArrOk hPre hDone
    unfold v2IndDeclRecRulesConsLoop
    by_cases hgt : (0#64 : BitVec 64).ult rj = true
    · rw [ite_eq_left hgt]
      have hPos : 0 < rj.toNat := by simpa [BitVec.ult] using hgt
      have hjNat : (rj - 1#64).toNat = rj.toNat - 1 :=
        BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)
      have hjL : (rj - 1#64).toNat < rulesArr.length := by omega
      have hAddr : st + 4400#64 + (rj - 1#64) * 8#64 =
          st + 4400#64 + BitVec.ofNat 64 ((rj - 1#64).toNat * 8) :=
        congrArg (st + 4400#64 + ·) (by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_mul])
      obtain ⟨Rs, hS1, hS2⟩ :=
        v2Obs_array64_split_idx rulesArr (st + 4400#64) (rj - 1#64).toNat hjL 0#64
      refine ⟨rulesArr[(rj - 1#64).toNat]'hjL, _, by
          rw [hAddr]; have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
          unfold v2IndTcSliceMem v2IndTcOuterMem at hm; rw [hS1] at hm; fperm hm, ?_⟩
      dsimp only
      obtain ⟨r0, hR0L⟩ := hArrOk (rj - 1#64).toNat (by omega) hjL
      have hR0Ne : rulesArr[(rj - 1#64).toNat]'hjL ≠ 0#64 := by
        rcases hR0L with ⟨_, _, _, hc, _⟩; exact hc.1
      let Rrest := bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfArrPrefix (rj - 1#64).toNat rulesArr)
          (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy) Rown)))))
      have hSplit : v2BagOfArrPrefix rj.toNat rulesArr =
          bagAdd (v2BagOfOptPtr (rulesArr[(rj - 1#64).toNat]'hjL))
            (v2BagOfArrPrefix (rj - 1#64).toNat rulesArr) := by
        have h1 := lc5d_bagOfArrPrefix_split_last (arr := rulesArr) (n := (rj - 1#64).toNat) hjL
        rwa [show (rj - 1#64).toNat + 1 = rj.toNat by omega] at h1
      have hInvC : v2HeapInv H (rcAdd1 (rcAdd1 Rrest (rulesArr[(rj - 1#64).toNat]'hjL)) rules) := by
        have hEq : rcAdd1 (rcAdd1 Rrest (rulesArr[(rj - 1#64).toNat]'hjL)) rules =
            bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfArrPrefix rj.toNat rulesArr) (bagAdd (v2BagOfOptPtr rules)
                (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy) Rown)))))) := by
          funext q; simp only [hSplit, Rrest, rcAdd1, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hR0Ne, ite_eq_right hRNe]; simp only [bagSingle]
          split <;> split <;> omega
        exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
      refine v2Obs_call1_of_has hConsRule ⟨H, ext, Rrest, r0, accRules,
        v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext envData td
          (array64 (st + 4400#64) rulesArr ⋆ F),
        hInvC, hPre.2.2.2.2.2.2.2.2.2.2.1, hR0L, hRL, hPre.2.2.2.2.2.2.2.2.2.2.2,
        fun node H1 m1 hLe1 hInv1 hNodeL hm1 => ?_⟩
      dsimp only
      have hLe01 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE)) H0 H1 :=
        LkHeapLeOn.trans hLe0 (hLe1.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rrest, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0
            (fun _ hq => TwoZoneReach.root hq) p hp))
      have hm1Cell : (cell64 (st + 4400#64 + (rj - 1#64) * 8#64) (rulesArr[(rj - 1#64).toNat]'hjL) ⋆
          (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
           envData.mem (H, ext) envRaw ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
           cell (t := i32) (st + 164#64) te ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
           sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ Rs ⋆ F)) m1 := by
        rw [hAddr]; unfold v2IndTcSliceMem v2IndTcOuterMem at hm1; rw [hS1] at hm1; fperm hm1
      refine ⟨rulesArr[(rj - 1#64).toNat]'hjL, _, hm1Cell, fun m2 hm2 => ?_⟩
      dsimp only
      have hm2' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
          v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext envData td
            (array64 (st + 4400#64) (rulesArr.set (rj - 1#64).toNat 0#64) ⋆ F)) m2 := by
        rw [hAddr] at hm2; unfold v2IndTcSliceMem v2IndTcOuterMem; rw [hS2]; fperm hm2
      have hBagGe : v2BagOfArrPrefix (rj - 1#64).toNat (rulesArr.set (rj - 1#64).toNat 0#64) =
          v2BagOfArrPrefix (rj - 1#64).toNat rulesArr :=
        lc5d_bagOfArrPrefix_set_ge (Nat.le_refl _)
      have hArrOk1 : ∀ j (_hj : j < (rj - 1#64).toNat)
          (hjl : j < (rulesArr.set (rj - 1#64).toNat 0#64).length),
          ∃ r', LkRecursorRule.Realizes H1 LkPersistMap.empty r'
            ((rulesArr.set (rj - 1#64).toNat 0#64)[j]'hjl) := fun j hj hjl => by
        rw [List.getElem_set_ne (by omega)]
        obtain ⟨r', hR'⟩ := hArrOk j (by omega) (by simp at hjl; exact hjl)
        have hNe' : rulesArr[j]'(by simp at hjl; exact hjl) ≠ 0#64 := by
          rcases hR' with ⟨_, _, _, hc, _⟩; exact hc.1
        have hPos : 0 < v2BagOfArrPrefix (rj - 1#64).toNat rulesArr
            (rulesArr[j]'(by simp at hjl; exact hjl)) :=
          lc5d_bagOfArrPrefix_pos (by omega) (by simp at hjl; exact hjl) hNe'
        exact ⟨r', lc5d_recRule_monoOn hLe1 (TwoZoneReach.root (by
          simp only [Rrest, rcSupp, bagAdd]; omega)) hR'⟩
      by_cases hn0 : node = 0#64
      · rw [ite_eq_left hn0]; rw [ite_eq_left hn0] at hInv1
        let Rdec := bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy) Rown))))
        have hInvD : v2HeapInv H1 (bagAdd (v2BagOfArrPrefix (rj - 1#64).toNat
            (rulesArr.set (rj - 1#64).toNat 0#64)) Rdec) := by
          have hEq : Rrest = bagAdd (v2BagOfArrPrefix (rj - 1#64).toNat
              (rulesArr.set (rj - 1#64).toNat 0#64)) Rdec := by
            funext q; simp only [Rrest, Rdec, hBagGe, bagAdd]; omega
          exact hEq ▸ hInv1
        have hFr2 : LkExtFramed ext (array64 (st + 4400#64)
            (rulesArr.set (rj - 1#64).toNat 0#64) ⋆
            (td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆
             v2IndTcOuterMem st rt pool envRaw stRaw lh ln te F)) :=
          v2_extFramed_array64_len (xs := rulesArr) (by simp)
            (fun q c hq mx hmx => hPre.2.2.2.2.2.2.2.2.2.2.1 q c hq mx (by
              unfold v2IndTcOuterMem at hmx; unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hmx))
        refine v2Obs_call0_of_has hDecArr ⟨H1, ext, Rdec, rulesArr.set (rj - 1#64).toNat 0#64,
          td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆
            v2IndTcOuterMem st rt pool envRaw stRaw lh ln te F,
          by simp [hArrL]; omega, by simp [hArrL], hInvD, hFr2,
          by unfold v2IndTcSliceMem v2IndTcOuterMem at hm2'; unfold v2IndTcOuterMem; fperm hm2',
          fun H2 m3 _ _ hInv2' hm3 => ?_⟩
        have hInv2D : v2HeapInv H2 (rcAdd1 (bagAdd td.bag (bagAdd envData.bag
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr recLps) Rown)))) recTy) := by
          have hEq : Rdec = rcAdd1 (bagAdd td.bag (bagAdd envData.bag
              (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr recLps) Rown)))) recTy := by
            funext q; simp only [Rdec, rcAdd1, bagAdd, v2BagOfOptPtr]
            rw [ite_eq_right hRecTyNe]; simp only [bagSingle]; split <;> omega
          exact hEq ▸ hInv2'
        have hFr3 : LkExtFramed ext (array64 (st + 4400#64)
            (List.replicate (rj - 1#64).toNat 0#64 ++
              (rulesArr.set (rj - 1#64).toNat 0#64).drop (rj - 1#64).toNat) ⋆
            (td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆
             v2IndTcOuterMem st rt pool envRaw stRaw lh ln te F)) :=
          v2_extFramed_array64_len (by simp [hArrL]; omega) hFr2
        refine ⟨_, hDec (rt, recTy, ()) m3 _ _ (v2HeapInv_dec hFr3 hInv2D (by fperm hm3)
            fun _ H3 m4 _ _ hInv3' hm4 => ?_), fun _ _ h => h⟩
        have hInv3D : v2HeapInv H3 (rcAdd1 (bagAdd td.bag (bagAdd envData.bag
            (bagAdd (v2BagOfOptPtr lh) Rown))) recLps) := by
          have hEq : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr recLps) Rown))) =
              rcAdd1 (bagAdd td.bag (bagAdd envData.bag
                (bagAdd (v2BagOfOptPtr lh) Rown))) recLps := by
            funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]
            rw [ite_eq_right hRecLpsNe]; simp only [bagSingle]; split <;> omega
          exact hEq ▸ hInv3'
        exact ⟨_, hDec (rt, recLps, ()) m4 _ _ (v2HeapInv_dec hFr3 hInv3D hm4
            fun _ _ m5 _ _ _ _ => hErrQ 15#32 m5 (by decide)), fun _ _ h => h⟩
      · rw [ite_eq_right hn0]; rw [ite_eq_right hn0] at hInv1
        have hInv1' : v2HeapInv H1 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfArrPrefix (rj - 1#64).toNat (rulesArr.set (rj - 1#64).toNat 0#64))
              (bagAdd (v2BagOfOptPtr node) (bagAdd (v2BagOfOptPtr recLps)
                (bagAdd (v2BagOfOptPtr recTy) Rown))))))) := by
          have hEq : rcAdd1 Rrest node =
            bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfArrPrefix (rj - 1#64).toNat (rulesArr.set (rj - 1#64).toNat 0#64))
                (bagAdd (v2BagOfOptPtr node) (bagAdd (v2BagOfOptPtr recLps)
                  (bagAdd (v2BagOfOptPtr recTy) Rown)))))) := by
            funext q; simp only [Rrest, hBagGe, rcAdd1, bagAdd, v2BagOfOptPtr]
            rw [ite_eq_right hn0]; simp only [bagSingle]; split <;> omega
          exact hEq ▸ hInv1
        have hPre1' : v2IndTcPre st rt pool envRaw stRaw lh ln te H1 ext envData td lctxN
            (bagAdd (v2BagOfArrPrefix (rj - 1#64).toNat (rulesArr.set (rj - 1#64).toNat 0#64))
              (bagAdd (v2BagOfOptPtr node) (bagAdd (v2BagOfOptPtr recLps)
                (bagAdd (v2BagOfOptPtr recTy) Rown))))
            (array64 (st + 4400#64) (rulesArr.set (rj - 1#64).toNat 0#64) ⋆ F) m2 := by
          have hEnv1 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hPre.2.2.2.1
            (lkDecodePreservesOn_of_heapLeOn (hLe1.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [Rrest, rcSupp, bagAdd] at hq ⊢; omega) hp)
              fun _ _ _ h => h) hInv1'.1.1
          have hTc1 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hPre.2.2.2.2.1
            (lkDecodePreservesOn_of_heapLeOn (hLe1.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [Rrest, rcSupp, bagAdd] at hq ⊢; omega) hp)
              fun _ _ _ h => h)
          have hAr1 := v2_pos_envRecArityOk_mono (R := bagEmpty) hPre.2.2.2.1 hPre.2.2.2.2.2.1
            hInv1'.1.1 (hLe1.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [Rrest, rcSupp, bagAdd, bagEmpty] at hq ⊢; omega) hp)
          have hLctx1 := v2_ct_lctx_mono_bag hLe1 (fun q => by simp only [Rrest, bagAdd]; omega)
            hPre.2.2.2.2.2.2.2.1
          have hSp1 : v2ExtFramedSplit ext 0#64 stRaw envRaw envData td
              (v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
                (array64 (st + 4400#64) (rulesArr.set (rj - 1#64).toNat 0#64) ⋆ F)) := by
            intro q c hq; rcases hPre.2.2.2.2.2.2.2.2.2.1 q c hq with h | h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
            · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mx hmx => ?_))))
              have hE := v2_extFramed_array64_len (ext := AllocMap.insert AllocMap.empty q 1)
                (arr := st + 4400#64)
                (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
                  sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                  sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)
                (xs := rulesArr) (ys := rulesArr.set (rj - 1#64).toNat 0#64) (by simp)
                (fun q' c' hq' m' hm' => by
                  simp only [AllocMap.insert, AllocMap.empty] at hq'; split at hq'
                  · subst_vars; exact h m' (by unfold v2IndTcOuterMem; fperm hm')
                  · cases hq')
              exact hE q 1 (by simp [AllocMap.insert]) mx
                (by unfold v2IndTcOuterMem at hmx; fperm hmx)
          have hm2'' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
              v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H1 ext envData td
                (array64 (st + 4400#64) (rulesArr.set (rj - 1#64).toNat 0#64) ⋆ F)) m2 := by
            have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H) (HB := H1))
              (by unfold v2IndTcSliceMem at hm2'; fperm hm2')
            have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H) (HB := H1)) (by fperm h1)
            unfold v2IndTcSliceMem; fperm h2
          exact ⟨hPre.1, hPre.2.1, hPre.2.2.1, hEnv1, hTc1, hAr1, hPre.2.2.2.2.2.2.1, hLctx1,
            hInv1', hSp1,
            fun q c hq mx hmx => v2ExtFramed_of_split (H := H1) (rt := rt) (pool := pool)
              hSp1 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm2''⟩
        exact ih (rj - 1#64) node (rulesArr.set (rj - 1#64).toNat 0#64) (r0 :: accRules) H1 m2
          (by omega) (by omega) (by simp [hArrL]) hLe01 hn0 (hNodeL hn0) hArrOk1 hPre1' hDone
    · rw [ite_eq_right hgt]
      have h0 : rj.toNat = 0 := by simp [BitVec.ult] at hgt; omega
      have hBag0 : bagAdd (v2BagOfArrPrefix rj.toNat rulesArr) (bagAdd (v2BagOfOptPtr rules)
          (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy) Rown))) =
          bagAdd (v2BagOfOptPtr rules) (bagAdd (v2BagOfOptPtr recLps)
            (bagAdd (v2BagOfOptPtr recTy) Rown)) := by
        funext q; simp only [h0, v2BagOfArrPrefix, bagAdd, bagEmpty]; omega
      exact hDone rules accRules rulesArr H m hArrL hRNe hLe0 hRL (hBag0 ▸ hPre)

/-- Constructively walks `v2IndDeclRecRulesBuildLoop` (`lk_v2_ind_build_rule` over `lkIt.ctors`).
-/

private theorem lc5d_rulesBuildLoop_walk {Γc : Env}
    {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx nindices lv rn mC nMin
      lparams origTy ctors elimLvl nIdxInit mMaj nAdd recTy recLps recLvls : BitVec 64}
    {isK' hasLE' : BitVec 32} {par minors ti idxArr added lctxN : List (BitVec 64)}
    {H0 : LkHeapMap} {envData : LkDecodeEnvData} {Rbase : Bag}
    {lps : List LkName} {lkIt : LkInductiveType} {pfxNm mCFid : LkName}
    {recLvlUs : List LkLevel} {F : Mem 64 → Prop} {Q : Post [i32]}
    {onDone : BitVec 64 → Mem 64 → Prop}
    (hIsSc : Γc.Has "lk_is_scalar" lkIsScalarSpec)
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γc.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hBuildRule : Γc.Has "lk_v2_ind_build_rule" (v2ObsBuildRuleSpec rt pool))
    (hst192 : st + 192#64 ≠ 0#64) (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hnMinEq : nMin.toNat = lkIt.ctors.length) (hnMinLe : nMin.toNat ≤ 64)
    (hparL : par.length = 16) (hminL : minors.length = 64) (htiL : ti.length = 16)
    (hArOk : ∀ c ∈ lkIt.ctors, nparams.toNat ≤ v2ForallArity c.type ∧
      v2ForallArity c.type ≤ nparams.toNat + 64)
    (hRecTyNe : recTy ≠ 0#64) (hRecLpsNe : recLps ≠ 0#64) (hRecLvlsNe : recLvls ≠ 0#64)
    (hIndNm0 : LiveNameIn H0 indName lkIt.name)
    (hIndNmR0 : HeapReach H0 (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) indName)
    (hIc0 : LiveExprIn H0 ic (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR0 : HeapReach H0 (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) ic)
    (hRn0 : LiveNameIn H0 rn (LkName.str lkIt.name "rec".toUTF8.toList))
    (hRnR0 : HeapReach H0 (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) rn)
    (hRecLvls0 : LiveLevelsIn H0 recLvls recLvlUs)
    (hRecLvlsDb : ∀ u ∈ recLvlUs, u.DepthBounded)
    (hMc0 : LiveExprIn H0 mC (.fvar mCFid))
    (hMcR0 : HeapReach H0 (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) mC)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < par.length),
      ∃ fid, LiveExprIn H0 (par[k]'hkl) (.fvar fid) ∧
        HeapReach H0 (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) (par[k]'hkl))
    (hMin0 : ∀ k (_hk : k < nMin.toNat) (hkl : k < minors.length),
      ∃ fid, LiveExprIn H0 (minors[k]'hkl) (.fvar fid) ∧
        HeapReach H0 (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) (minors[k]'hkl))
    (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m') :
    let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)
    let RkeepE := bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr recLps)
        (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))
    ∀ (csRem : List LkConstructor) (csP cidx ngI tmpFvI : BitVec 64) (teI : BitVec 32)
      (taI uiI buI uvI vvI xsI rulesArrI : List (BitVec 64))
      (HI : LkHeapMap) (extI : AllocMap) (tdI : LkDecodeTcStateData) (mI : Mem 64),
      cidx.toNat + csRem.length = lkIt.ctors.length →
      lkIt.ctors.drop cidx.toNat = csRem →
      taI.length = 32 → uiI.length = 16 → buI.length = 64 → uvI.length = 64 →
      vvI.length = 64 → xsI.length = 32 → rulesArrI.length = 64 →
      ngI.toNat + csRem.length * 20000 ≤ 0xFFFFFFFF →
      LkHeapLeOn (HeapReach H0 (rcSupp RkeepE)) H0 HI →
      LkListRealizes HI LkPersistMap.empty
        (LkConstructor.Realizes HI LkPersistMap.empty) csRem csP →
      HeapReach HI (rcSupp Rkeep) csP →
      (∀ j (_hj : j < cidx.toNat) (hjl : j < rulesArrI.length),
        ∃ r0 : LkRecursorRule,
          LkRecursorRule.Realizes HI LkPersistMap.empty r0 (rulesArrI[j]'hjl)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln teI HI extI envData tdI lctxN
        (bagAdd (v2BagOfArrPrefix cidx.toNat rulesArrI) (bagAdd (v2BagOfOptPtr recLvls)
          (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy)
            (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngI nindices par taI
          (v2RecBuildExtraMem st lv rn mC nMin tmpFvI minors ti uiI buI uvI vvI xsI
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nIdxInit mMaj nAdd
              idxArr added rulesArrI F))) mI →
      (∀ (cidxF ngF tmpFvF : BitVec 64) (teF : BitVec 32)
        (taF uiF buF uvF vvF xsF rulesArrF : List (BitVec 64))
        (HF : LkHeapMap) (extF : AllocMap) (tdF : LkDecodeTcStateData) (mF : Mem 64),
        cidxF.toNat = lkIt.ctors.length → rulesArrF.length = 64 →
        LkHeapLeOn (HeapReach H0 (rcSupp RkeepE)) H0 HF →
        (∀ j (_hj : j < cidxF.toNat) (hjl : j < rulesArrF.length),
          ∃ r0 : LkRecursorRule,
            LkRecursorRule.Realizes HF LkPersistMap.empty r0 (rulesArrF[j]'hjl)) →
        v2IndTcPre st rt pool envRaw stRaw lh ln teF HF extF envData tdF lctxN
          (bagAdd (v2BagOfArrPrefix cidxF.toNat rulesArrF) (bagAdd (v2BagOfOptPtr recLvls)
            (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy)
              (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ngF nindices par taF
            (v2RecBuildExtraMem st lv rn mC nMin tmpFvF minors ti uiF buF uvF vvF xsF
              (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nIdxInit mMaj nAdd
                idxArr added rulesArrF F))) mF →
        onDone cidxF mF) →
      v2IndDeclRecRulesBuildLoop Γc st rt recTy recLps recLvls onDone Q csRem.length csP cidx mI :=
        by
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)
  let RkeepE := bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
    (bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr recLps)
      (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))
  dsimp only
  intro csRem; induction csRem with
  | nil =>
    intro csP cidx ngI tmpFvI teI taI uiI buI uvI vvI xsI rulesArrI HI extI tdI mI
      hSum _ _ _ _ _ _ _ hrL _ hLe0 hCsL _ hArrOk hPreI hDone
    have h1 : csP = 1#64 := hCsL; subst h1
    dsimp only [List.length, v2IndDeclRecRulesBuildLoop]
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc m' => sc = 1#32 ∧ m' = mI) hIsSc
      (by dsimp only [lkIsScalarSpec, show isTaggedScalar 1#64 = true by decide, ↓reduceIte]
          exact ⟨rfl, rfl⟩)) fun sc m' ⟨hsc, hm'⟩ => ?_
    cases hsc; cases hm'
    exact ⟨by decide, hDone cidx ngI tmpFvI teI taI uiI buI uvI vvI xsI rulesArrI HI extI tdI mI
      (by simp at hSum; omega) hrL hLe0 hArrOk hPreI⟩
  | cons c0 csTl ih =>
    intro csP cidx ngI tmpFvI teI taI uiI buI uvI vvI xsI rulesArrI HI extI tdI mI
      hSum hDrop htaL huiL hbuL huvL hvvL hxsL hrL hngB hLe0 hCsL hCsR hArrOk hPreI hDone
    rcases hCsL with ⟨c0P, tlP, hcCons, hc0L, hTlL⟩
    have hLhI : LkLiveHeapInv rt HI mI :=
      lkTwoZoneExt_to_liveHeapInv (by have hm := hPreI.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
        (LkTwoZoneExtInv rt HI LkPersistMap.empty extI ⋆ _) mI)
        hPreI.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    have ⟨he0, _, _, hGetC0⟩ := v2_ctor_obj_cell64 (rt := rt) hcCons (k := 0) (by simp) (by simp)
    have ⟨he1, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCons (k := 1) (by simp) (by simp)
    have hC0R : HeapReach HI (rcSupp Rkeep) c0P := TwoZoneReach.step hCsR he0
    have hTlR : HeapReach HI (rcSupp Rkeep) tlP := TwoZoneReach.step hCsR he1
    have hcLt : cidx.toNat < lkIt.ctors.length := by simp at hSum; omega
    have hc0Eq : lkIt.ctors[cidx.toNat]'hcLt = c0 := by
      have h1 := List.drop_eq_getElem_cons hcLt; rw [hDrop] at h1; exact (List.cons.inj h1).1.symm
    have hAr0 := hArOk c0 (hc0Eq ▸ List.getElem_mem hcLt)
    dsimp only [List.length, v2IndDeclRecRulesBuildLoop]
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc m' => sc = 0#32 ∧ m' = mI) hIsSc
      (by dsimp only [lkIsScalarSpec]; rw [hcCons.2.1]; exact ⟨rfl, rfl⟩)) fun sc m' ⟨hsc, hm'⟩ =>
        ?_
    cases hsc; cases hm'; rw [ite_eq_right (by decide)]
    refine v2Obs_call1_of_has hGet (hGetC0 (by decide) mI hLhI _ _ ?_)
    let Rbr := bagAdd (v2BagOfArrPrefix cidx.toNat rulesArrI) (bagAdd (v2BagOfOptPtr recLvls)
      (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy) Rbase)))
    have hLe0_k : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 HI :=
      hLe0.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
    have hRbrSup : ∀ q, Rkeep q ≤ bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rbr) q :=
      fun q => by simp only [Rbr, Rkeep, bagAdd]; omega
    have hPreBr : v2IndTcPre st rt pool envRaw stRaw lh ln teI HI extI envData tdI lctxN
        (bagAdd (v2BagOfOptPtr ngPfx) Rbr)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngI nindices par taI
          (v2RecBuildExtraMem st lv rn mC nMin tmpFvI minors ti uiI buI uvI vvI xsI
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nIdxInit mMaj nAdd
              idxArr added rulesArrI F))) mI := by
      have hBag : bagAdd (v2BagOfArrPrefix cidx.toNat rulesArrI) (bagAdd (v2BagOfOptPtr recLvls)
          (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy)
            (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))) = bagAdd (v2BagOfOptPtr ngPfx) Rbr := by
        funext q; simp only [Rbr, bagAdd]; omega
      exact hBag ▸ hPreI
    refine v2Obs_call1_of_has hBuildRule ⟨envRaw, stRaw, lh, ln, nparams, indName,
      ic, ngPfx, ngI, nindices, lv, rn, mC, nMin, tmpFvI, teI, par, taI, minors, ti, uiI, buI, uvI,
        vvI,
      xsI, lctxN, HI, extI, envData, tdI, Rbr, lkIt.name, LkName.str lkIt.name "rec".toUTF8.toList,
      pfxNm, mCFid, (.const lkIt.name (lps.map LkLevel.param)), recLvlUs, c0,
      v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nIdxInit mMaj nAdd
        idxArr added rulesArrI F,
      hst192, hst2480, hnpLe, hniLe, hnMinLe, by omega, hparL, htaL, hminL, htiL, huiL, hbuL,
      huvL, hvvL, hxsL, by simp at hngB; omega, hAr0.1, hAr0.2, hc0L,
      heapReach_mono_roots (fun q hq => by
        simp only [rcSupp] at hq ⊢; have := hRbrSup q; omega) hC0R,
      liveNameIn_mono_on hLe0_k (heapClosed_reach H0 _) hIndNmR0 hIndNm0,
      heapReach_mono_roots (fun q hq => by simp only [rcSupp] at hq ⊢; have := hRbrSup q; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0_k (fun _ hq => TwoZoneReach.root hq)
          indName hIndNmR0),
      liveExprIn_mono_on hLe0_k (heapClosed_reach H0 _) hIcR0 hIc0,
      heapReach_mono_roots (fun q hq => by simp only [rcSupp] at hq ⊢; have := hRbrSup q; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0_k (fun _ hq => TwoZoneReach.root hq)
          ic hIcR0),
      liveNameIn_mono_on hLe0_k (heapClosed_reach H0 _) hRnR0 hRn0,
      heapReach_mono_roots (fun q hq => by simp only [rcSupp] at hq ⊢; have := hRbrSup q; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0_k (fun _ hq => TwoZoneReach.root hq)
          rn hRnR0),
      liveLevelsIn_mono_on hLe0 (heapClosed_reach H0 _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hRecLvlsNe]
        simp only [bagSingle, ↓reduceIte]; omega)) hRecLvls0,
      hRecLvlsDb,
      TwoZoneReach.root (by
        simp only [Rbr, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hRecLvlsNe]
        simp only [bagSingle, ↓reduceIte]; omega),
      liveExprIn_mono_on hLe0_k (heapClosed_reach H0 _) hMcR0 hMc0,
      heapReach_mono_roots (fun q hq => by simp only [rcSupp] at hq ⊢; have := hRbrSup q; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0_k (fun _ hq => TwoZoneReach.root hq)
          mC hMcR0),
      liveNameIn_mono_on hLe0_k (heapClosed_reach H0 _) (TwoZoneReach.root (by
        have hne := v2_pos_liveName_ne_zero hPfx0
        simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
        simp only [bagSingle, ↓reduceIte]; omega)) hPfx0,
      (fun j hj hjl => let ⟨fid, h1, h2⟩ := hPar0 j hj hjl
        ⟨fid, liveExprIn_mono_on hLe0_k (heapClosed_reach H0 _) h2 h1,
          heapReach_mono_roots (fun q hq => by simp only [rcSupp] at hq ⊢; have := hRbrSup q; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0_k (fun _ hq =>
              TwoZoneReach.root hq)
              _ h2)⟩),
      (fun j hj hjl => let ⟨fid, h1, h2⟩ := hMin0 j hj hjl
        ⟨fid, liveExprIn_mono_on hLe0_k (heapClosed_reach H0 _) h2 h1,
          heapReach_mono_roots (fun q hq => by simp only [rcSupp] at hq ⊢; have := hRbrSup q; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0_k (fun _ hq =>
              TwoZoneReach.root hq)
              _ h2)⟩),
      hPreBr, fun rule ng1 tmpFv1 te1 ta1 ui1 bu1 uv1 vv1 xs1 H1 ext1 td1 m1
        hta1 hui1 hbu1 huv1 hvv1 hxs1 hng1 hLeI1 hRule0 hRuleNe hPre1 => ?_⟩
    dsimp only
    by_cases hr0 : rule = 0#64
    · rw [ite_eq_left hr0]
      let Rdec := bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr recLps)
          (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))))
      have hInvD : v2HeapInv H1 (bagAdd (v2BagOfArrPrefix cidx.toNat rulesArrI) Rdec) := by
        have hEq : bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr rule) (bagAdd (v2BagOfOptPtr ngPfx) Rbr)))) =
            bagAdd (v2BagOfArrPrefix cidx.toNat rulesArrI) Rdec := by
          funext q; simp only [hr0, Rbr, Rdec, v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega
        exact hEq ▸ hPre1.2.2.2.2.2.2.2.2.1
      let Fdec := td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ envData.mem (H1, ext1) envRaw ⋆
        cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te1 ⋆
        sfLocalCtxMem (st + 168#64) lh ln pool ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) ic ⋆ sfNameGenMem (st + 192#64) ngPfx ng1 ⋆
        cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta1 ⋆
        cell64 (st + 96#64) lv ⋆ cell64 (st + 128#64) rn ⋆ cell64 (st + 240#64) mC ⋆
        cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv1 ⋆ array64 (st + 528#64) minors ⋆
        array64 (st + 2352#64) ti ⋆ array64 (st + 2480#64) ui1 ⋆ array64 (st + 2608#64) bu1 ⋆
        array64 (st + 3120#64) uv1 ⋆ array64 (st + 3632#64) vv1 ⋆ array64 (st + 4144#64) xs1 ⋆
        cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆
        cell64 (st + 120#64) elimLvl ⋆ cell (t := i32) (st + 144#64) isK' ⋆
        cell (t := i32) (st + 156#64) hasLE' ⋆ cell64 (st + 224#64) nIdxInit ⋆
        cell64 (st + 232#64) mMaj ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 400#64) idxArr ⋆
        array64 (st + 1040#64) added ⋆ F
      have hFrD : LkExtFramed ext1 (array64 (st + 4400#64) rulesArrI ⋆ Fdec) := fun q c hq mx hmx =>
        hPre1.2.2.2.2.2.2.2.2.2.2.1 q c hq mx (by
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
            v2RecFullExtraMem
          dsimp only [Fdec] at hmx; fperm hmx)
      refine v2Obs_call0_of_has hDecArr ⟨H1, ext1, Rdec, rulesArrI, Fdec, by omega, by omega, hInvD,
        hFrD, by
          have hm := hPre1.2.2.2.2.2.2.2.2.2.2.2
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
            v2RecFullExtraMem at hm; dsimp only [Fdec]; fperm hm,
        fun H2 m2 _ _ hInv2 hm2 => ?_⟩
      have hFr2 : LkExtFramed ext1 (array64 (st + 4400#64)
          (List.replicate cidx.toNat 0#64 ++ rulesArrI.drop cidx.toNat) ⋆ Fdec) :=
        v2_extFramed_array64_len (by simp [hrL]; omega) hFrD
      have hInv2a :
          v2HeapInv H2 (rcAdd1 (bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr recLps)
            (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))) recTy) := by
        have hEq : Rdec = rcAdd1 (bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr recLps)
              (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))) recTy := by
          funext q; simp only [Rdec, rcAdd1, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hRecTyNe]; simp only [bagSingle]; split <;> omega
        exact hEq ▸ hInv2
      refine ⟨_, hDec (rt, recTy, ()) m2 _ _ (v2HeapInv_dec hFr2 hInv2a (by fperm hm2)
          fun _ H3 m3 _ _ hInv3 hm3 => ?_), fun _ _ h => h⟩
      have hInv3a :
          v2HeapInv H3 (rcAdd1 (bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))) recLps) := by
        have hEq : bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr recLps)
              (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))) =
            rcAdd1 (bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))) recLps := by
          funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hRecLpsNe]; simp only [bagSingle]; split <;> omega
        exact hEq ▸ hInv3
      refine ⟨_, hDec (rt, recLps, ()) m3 _ _ (v2HeapInv_dec hFr2 hInv3a hm3
          fun _ H4 m4 _ _ hInv4 hm4 => ?_), fun _ _ h => h⟩
      have hInv4a :
          v2HeapInv H4 (rcAdd1 (bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))) recLvls) := by
        have hEq : bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))) =
            rcAdd1 (bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))) recLvls := by
          funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hRecLvlsNe]; simp only [bagSingle]; split <;> omega
        exact hEq ▸ hInv4
      refine ⟨_, hDec (rt, recLvls, ()) m4 _ _ (v2HeapInv_dec hFr2 hInv4a hm4
          fun _ _ m5 _ _ _ hm5 => ⟨te1, _, by dsimp only [Fdec] at hm5; fperm hm5,
            hErrQ te1 m5 (hRule0 hr0)⟩), fun _ _ h => h⟩
    · rw [ite_eq_right hr0]
      have hLe01 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE)) H0 H1 :=
        LkHeapLeOn.trans hLe0 (hLeI1.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rbr, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0
            (fun _ hq => TwoZoneReach.root hq) p hp))
      have hAddr : st + 4400#64 + cidx * 8#64 = st + 4400#64 + BitVec.ofNat 64 (cidx.toNat * 8) :=
        congrArg (st + 4400#64 + ·) (by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega : cidx.toNat * 8 < 2 ^ 64)])
      have hcL : cidx.toNat < rulesArrI.length := by omega
      obtain ⟨Rs, hS1, hS2⟩ := v2Obs_array64_split_idx rulesArrI (st + 4400#64) cidx.toNat hcL rule
      have hm1Cell : (cell64 (st + 4400#64 + cidx * 8#64) (rulesArrI[cidx.toNat]'hcL) ⋆
          (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆ td1.mem (H1, ext1) stRaw rt pool envRaw ⋆
           envData.mem (H1, ext1) envRaw ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
           cell (t := i32) (st + 164#64) te1 ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
           sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
           cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
           cell64 (st + 104#64) ic ⋆ sfNameGenMem (st + 192#64) ngPfx ng1 ⋆
           cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta1 ⋆
           cell64 (st + 96#64) lv ⋆ cell64 (st + 128#64) rn ⋆ cell64 (st + 240#64) mC ⋆
           cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv1 ⋆ array64 (st + 528#64) minors ⋆
           array64 (st + 2352#64) ti ⋆ array64 (st + 2480#64) ui1 ⋆ array64 (st + 2608#64) bu1 ⋆
           array64 (st + 3120#64) uv1 ⋆ array64 (st + 3632#64) vv1 ⋆ array64 (st + 4144#64) xs1 ⋆
           cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆
           cell64 (st + 120#64) elimLvl ⋆ cell (t := i32) (st + 144#64) isK' ⋆
           cell (t := i32) (st + 156#64) hasLE' ⋆ cell64 (st + 224#64) nIdxInit ⋆
           cell64 (st + 232#64) mMaj ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 400#64) idxArr ⋆
           array64 (st + 1040#64) added ⋆ Rs ⋆ F)) m1 := by
        rw [hAddr]; have hm := hPre1.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm; rw [hS1] at hm; fperm hm
      refine ⟨rulesArrI[cidx.toNat]'hcL, _, hm1Cell, fun m2 hm2 => ?_⟩
      have hc1 : (cidx + 1#64).toNat = cidx.toNat + 1 := by
        rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : cidx.toNat + 1 < 2 ^ 64)]
      have hPre2 : v2IndTcPre st rt pool envRaw stRaw lh ln te1 H1 ext1 envData td1 lctxN
          (bagAdd (v2BagOfArrPrefix (cidx + 1#64).toNat (rulesArrI.set cidx.toNat rule))
            (bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr recLps)
              (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ng1 nindices par ta1
            (v2RecBuildExtraMem st lv rn mC nMin tmpFv1 minors ti ui1 bu1 uv1 vv1 xs1
              (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nIdxInit mMaj nAdd
                idxArr added (rulesArrI.set cidx.toNat rule) F))) m2 := by
        have hInv2 : v2HeapInv H1 (bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfArrPrefix (cidx + 1#64).toNat (rulesArrI.set cidx.toNat rule))
              (bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr recLps)
                (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))))) := by
          have hApp := lc5d_bagOfArrPrefix_set_append (arr := rulesArrI) (n := cidx.toNat)
            (x := rule) hcL
          have hEq : bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr rule) (bagAdd (v2BagOfOptPtr ngPfx) Rbr)))) =
              bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
                (bagAdd (v2BagOfArrPrefix (cidx + 1#64).toNat (rulesArrI.set cidx.toNat rule))
                  (bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr recLps)
                    (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))))) := by
            funext q; simp only [hc1, hApp, Rbr, bagAdd]; omega
          exact hEq ▸ hPre1.2.2.2.2.2.2.2.2.1
        have hSp2 : v2ExtFramedSplit ext1 0#64 stRaw envRaw envData td1
            (v2IndTcOuterMem st rt pool envRaw stRaw lh ln te1
              (v2IndPosExtraMem st pool nparams indName ic ngPfx ng1 nindices par ta1
                (v2RecBuildExtraMem st lv rn mC nMin tmpFv1 minors ti ui1 bu1 uv1 vv1 xs1
                  (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nIdxInit mMaj nAdd
                    idxArr added (rulesArrI.set cidx.toNat rule) F)))) := by
          intro q c hq; rcases hPre1.2.2.2.2.2.2.2.2.2.1 q c hq with h | h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mx hmx => ?_))))
            have hE := v2_extFramed_array64_len (ext := AllocMap.insert AllocMap.empty q 1)
              (arr := st + 4400#64)
              (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te1 ⋆
                sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
                  cell64 (st + 64#64) indName ⋆
                cell64 (st + 104#64) ic ⋆ sfNameGenMem (st + 192#64) ngPfx ng1 ⋆
                cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
                  array64 (st + 2096#64) ta1 ⋆
                cell64 (st + 96#64) lv ⋆ cell64 (st + 128#64) rn ⋆ cell64 (st + 240#64) mC ⋆
                cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv1 ⋆
                  array64 (st + 528#64) minors ⋆
                array64 (st + 2352#64) ti ⋆ array64 (st + 2480#64) ui1 ⋆
                  array64 (st + 2608#64) bu1 ⋆
                array64 (st + 3120#64) uv1 ⋆ array64 (st + 3632#64) vv1 ⋆
                  array64 (st + 4144#64) xs1 ⋆
                cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆
                  cell64 (st + 80#64) ctors ⋆
                cell64 (st + 120#64) elimLvl ⋆ cell (t := i32) (st + 144#64) isK' ⋆
                cell (t := i32) (st + 156#64) hasLE' ⋆ cell64 (st + 224#64) nIdxInit ⋆
                cell64 (st + 232#64) mMaj ⋆ cell64 (st + 256#64) nAdd ⋆
                  array64 (st + 400#64) idxArr ⋆
                array64 (st + 1040#64) added ⋆ F)
              (xs := rulesArrI) (ys := rulesArrI.set cidx.toNat rule) (by simp)
              (fun q' c' hq' m' hm' => by
                simp only [AllocMap.insert, AllocMap.empty] at hq'; split at hq'
                · subst_vars; exact h m' (by
                    unfold v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                      v2RecFullExtraMem; fperm hm')
                · cases hq')
            exact hE q 1 (by simp [AllocMap.insert]) mx (by
              unfold v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                v2RecFullExtraMem at hmx; fperm hmx)
        have hm2' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
            v2IndTcSliceMem st rt pool envRaw stRaw lh ln te1 H1 ext1 envData td1
              (v2IndPosExtraMem st pool nparams indName ic ngPfx ng1 nindices par ta1
                (v2RecBuildExtraMem st lv rn mC nMin tmpFv1 minors ti ui1 bu1 uv1 vv1 xs1
                  (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nIdxInit mMaj nAdd
                    idxArr added (rulesArrI.set cidx.toNat rule) F)))) m2 := by
          rw [hAddr] at hm2
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
            v2RecFullExtraMem; rw [hS2]; fperm hm2
        exact ⟨hPre1.1, hPre1.2.1, hPre1.2.2.1, hPre1.2.2.2.1, hPre1.2.2.2.2.1, hPre1.2.2.2.2.2.1,
          hPre1.2.2.2.2.2.2.1, hPre1.2.2.2.2.2.2.2.1, hInv2, hSp2,
          fun q c hq mx hmx => v2ExtFramed_of_split (H := H1) (rt := rt) (pool := pool)
            hSp2 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm2'⟩
      have hLh2 : LkLiveHeapInv rt H1 m2 :=
        lkTwoZoneExt_to_liveHeapInv (by have hm := hPre2.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
          (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆ _) m2)
          hPre2.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
      have hLeI1_k : LkHeapLeOn (HeapReach HI (rcSupp Rkeep)) HI H1 :=
        hLeI1.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rbr, Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
      have hcCons1 := lkTwoZoneCtor_monoOn hLeI1_k.to_lkHeapMonoOn hCsR hcCons
      have ⟨_, _, _, hGetTl1⟩ := v2_ctor_obj_cell64 (rt := rt) hcCons1 (k := 1) (by simp) (by simp)
      refine v2Obs_call1_of_has hGet (hGetTl1 (by decide) m2 hLh2 _ _ ?_)
      have hDrop' : lkIt.ctors.drop (cidx + 1#64).toNat = csTl := by
        rw [hc1]; have h1 := List.drop_eq_getElem_cons hcLt; rw [hDrop] at h1
        exact (List.cons.inj h1).2.symm
      have hArrOk2 : ∀ j (_hj : j < (cidx + 1#64).toNat)
          (hjl : j < (rulesArrI.set cidx.toNat rule).length),
          ∃ r', LkRecursorRule.Realizes H1 LkPersistMap.empty r'
            ((rulesArrI.set cidx.toNat rule)[j]'hjl) := fun j hj hjl => by
        rw [hc1] at hj
        by_cases hjc : j = cidx.toNat
        · subst hjc; simp only [List.getElem_set_self]; exact hRuleNe hr0
        · rw [List.getElem_set_ne (Ne.symm hjc)]
          obtain ⟨r', hR'⟩ := hArrOk j (by omega) (by simp at hjl; exact hjl)
          have hNe' : rulesArrI[j]'(by simp at hjl; exact hjl) ≠ 0#64 := by
            rcases hR' with ⟨_, _, _, hc, _⟩; exact hc.1
          have hPos : 0 < v2BagOfArrPrefix cidx.toNat rulesArrI
              (rulesArrI[j]'(by simp at hjl; exact hjl)) :=
            lc5d_bagOfArrPrefix_pos (by omega) (by simp at hjl; exact hjl) hNe'
          exact ⟨r', lc5d_recRule_monoOn hLeI1 (TwoZoneReach.root (by
            simp only [Rbr, rcSupp, bagAdd]; omega)) hR'⟩
      exact ih tlP (cidx + 1#64) ng1 tmpFv1 te1 ta1 ui1 bu1 uv1 vv1 xs1
        (rulesArrI.set cidx.toNat rule) H1 ext1 td1 m2 (by simp at hSum ⊢; omega) hDrop'
        hta1 hui1 hbu1 huv1 hvv1 hxs1 (by simp [hrL]) (by simp at hngB; omega) hLe01
        (v2Obs_listRealizes_monoOn_s1 (P := fun H => LkConstructor.Realizes H LkPersistMap.empty)
          hLeI1_k (heapClosed_reach HI _)
          (fun _ _ hq =>
            v2Obs_ctor_realizes_monoOn_s1 hLeI1_k (heapClosed_reach HI _) hq) hTlR hTlL)
        (heapReach_mono_leOn_sub (heapClosed_reach HI _) hLeI1_k
          (fun _ hq => TwoZoneReach.root hq) tlP hTlR) hArrOk2 hPre2 hDone


public section

/-- Constructively walks `v2IndDeclRecOnLps` (`hasLE = 0` empty-rules fast path AND
`hasLE ≠ 0` `RulesBuildLoop` + `RulesConsLoop` path) into `lc5d_declRecFinish_walk`! -/
theorem v2LiveCore_declRecOnLps_of_canon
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
    {env : Spec.VEnv} {lkenv lkenv4 : LkEnv}
    {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx ngC nindices lv rn mC nMin tmpFv
      lparams origTy ctors elimLvl nIdxInit mMaj nAdd recTy recLps recLvls : BitVec 64}
    {teC isK' hasLE' : BitVec 32}
    {par ta minors ti ui bu uv vv xs idxArr added rulesArr lctxN : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {Rbase : Bag} {lps recLpsV : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {pfxNm mCFid : LkName} {recTyE : LkExpr} {recLvlUs : List LkLevel}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hSem4 : V2IndObsSt4Sem env lkenv lkenv4 lps lkIt params indices resLvl vCtors isKB hasLEB)
    (hst192 : st + 192#64 ≠ 0#64) (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hnMinEq : nMin.toNat = lkIt.ctors.length) (hnMinLe : nMin.toNat ≤ 64)
    (hAddLt : nAdd.toNat < 68)
    (hparL : par.length = 16) (htaL : ta.length = 32) (hminL : minors.length = 64)
    (htiL : ti.length = 16) (huiL : ui.length = 16) (hbuL : bu.length = 64)
    (huvL : uv.length = 64) (hvvL : vv.length = 64) (hxsL : xs.length = 32)
    (haddL : added.length = 68) (hrulL : rulesArr.length = 64)
    (hngB : ngC.toNat + lkIt.ctors.length * 20000 ≤ 0xFFFFFFFF)
    (hArOk : ∀ c ∈ lkIt.ctors, nparams.toNat ≤ v2ForallArity c.type ∧
      v2ForallArity c.type ≤ nparams.toNat + 64)
    (hRecLpsNd : recLpsV.Nodup)
    (hRecUvars :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      vd.recUvars = recLpsV.length)
    (hRecTyTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd.addIndTypes env) lkenv4 recLpsV .empty recTyE (vd.recTypeExpr 0 vIt))
    (hKIff : (isK' ≠ 0#32) ↔ isKB = true) (hLEIff : (hasLE' ≠ 0#32) ↔ hasLEB = true)
    (hKeq : isKB = lkIt.isK) (hLEeq : hasLEB = lkIt.hasLargeElim)
    (hHook : V2IndObsHookGuard env lkenv lps nparams.toNat lkIt)
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) indName)
    (hIc : LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) ic)
    (hCtors : LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
      lkIt.ctors ctors)
    (hCtorsR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) ctors)
    (hPfx : LiveNameIn H ngPfx pfxNm)
    (hRn : LiveNameIn H rn (LkName.str lkIt.name "rec".toUTF8.toList))
    (hRnR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) rn)
    (hMc : LiveExprIn H mC (.fvar mCFid))
    (hMcR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) mC)
    (hPar : ∀ k (_hk : k < nparams.toNat) (hkl : k < par.length),
      ∃ fid, LiveExprIn H (par[k]'hkl) (.fvar fid) ∧
        HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) (par[k]'hkl))
    (hMin : ∀ k (_hk : k < nMin.toNat) (hkl : k < minors.length),
      ∃ fid, LiveExprIn H (minors[k]'hkl) (.fvar fid) ∧
        HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) (minors[k]'hkl))
    (hRecTyNe : recTy ≠ 0#64) (hRecTy : LiveExprIn H recTy recTyE)
    (hRecLpsNe : recLps = 0#64 ∨ LiveLpsIn H recLps recLpsV)
    (hRecLvlsNe : recLvls = 0#64 ∨ (LiveLevelsIn H recLvls recLvlUs ∧
      ∀ u ∈ recLvlUs, u.DepthBounded))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln teC H ext envData td lctxN
      (bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr recLps)
        (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
        (v2RecBuildExtraMem st lv rn mC nMin tmpFv minors ti ui bu uv vv xs
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nIdxInit mMaj nAdd
            idxArr added rulesArr F))) m)
    (hAl : V2IndObsEnvTableAligned m envData lkenv4) (hSlot : v2ObsEnvSlotsMatch H envData lkenv4)
    (hMeta : v2ObsEnvMetaMatch envData lkenv4) (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m')
    (hOkQ : ∀ (lkenv5 : LkEnv) (m' : Mem 64),
      v2Stage6DeclOk env lkenv lkenv5 lps lkIt params indices resLvl vCtors hasLEB isKB →
      V2LiveCoreEnvAt rt st lkenv5 m' →
      Q (0#32, ()) m') :
    v2IndDeclRecOnLps (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      st rt recTy Q recLps recLvls m := by
  have hBase := v2Obs_pass5Callees_noFields_of_canon (env := env) (lkenv := lkenv) (rt := rt)
    (pool := pool) (lps := lps) (lkIt := lkIt) (params := params) (indices := indices)
    (resLvl := resLvl) (vCtors := []) (isKB := isKB) (hasLEB := hasLEB)
    deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA (fun _ h => nomatch h)
  rcases hBase with ⟨hCal4, _, _, hConsRule, hDecArr, hBuildRule, hRecMk, hRecFin, hCiRec,
    _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hCal4' := hCal4
  rcases hCal4' with ⟨_, _, _, hAddSpec, _, hDec, hIsSc, _, hGet, _, _, hNil, _, _, _, _, _, _, _,
    _,
    _, _⟩
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)
  let RkeepE := bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
    (bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr recLps)
      (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))
  unfold v2IndDeclRecOnLps
  by_cases hZero : recLps = 0#64 ∨ recLvls = 0#64
  · rw [ite_eq_left hZero]
    have hPreR : v2IndTcPre st rt pool envRaw stRaw lh ln teC H ext envData td lctxN
        (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr recLps)
          (bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
          (v2RecBuildExtraMem st lv rn mC nMin tmpFv minors ti ui bu uv vv xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nIdxInit mMaj nAdd
              idxArr added rulesArr F))) m := by
      have hBag : bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr recLps)
          (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))) =
          bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr recLps)
            (bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))) := by
        funext q; simp only [bagAdd]; omega
      exact hBag ▸ hPre
    refine ⟨_, v2_pos_dec_extra_step hDec hRecTyNe hPreR fun _ H1 m1 _ hPre1 => ?_, fun _ _ h => h⟩
    unfold v2IndDecOpt
    by_cases hrl0 : recLps = 0#64
    · rw [ite_eq_right (by simp [hrl0])]
      have hPre1' : v2IndTcPre st rt pool envRaw stRaw lh ln teC H1 ext envData td lctxN
          (bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
            (v2RecBuildExtraMem st lv rn mC nMin tmpFv minors ti ui bu uv vv xs
              (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nIdxInit mMaj nAdd
                idxArr added rulesArr F))) m1 := by
        have hBag : bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recLvls)
            (bagAdd (v2BagOfOptPtr ngPfx) Rbase)) =
            bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr ngPfx) Rbase) := by
          funext q; simp only [hrl0, v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega
        exact hBag ▸ hPre1
      by_cases hrv0 : recLvls = 0#64
      · rw [ite_eq_right (by simp [hrv0])]; exact hErrQ 15#32 m1 (by decide)
      · rw [ite_eq_left hrv0]
        exact ⟨_, v2_pos_dec_extra_step hDec hrv0 hPre1' fun _ _ m2 _ _ =>
          hErrQ 15#32 m2 (by decide),
          fun _ _ h => h⟩
    · rw [ite_eq_left hrl0]
      refine ⟨_, v2_pos_dec_extra_step hDec hrl0 hPre1 fun _ _ m2 _ hPre2 => ?_, fun _ _ h => h⟩
      by_cases hrv0 : recLvls = 0#64
      · rw [ite_eq_right (by simp [hrv0])]; exact hErrQ 15#32 m2 (by decide)
      · rw [ite_eq_left hrv0]
        exact ⟨_, v2_pos_dec_extra_step hDec hrv0 hPre2 fun _ _ m3 _ _ =>
          hErrQ 15#32 m3 (by decide),
          fun _ _ h => h⟩
  · rw [ite_eq_right hZero]
    have hLpsNe : recLps ≠ 0#64 := fun h => hZero (Or.inl h)
    have hLvlsNe : recLvls ≠ 0#64 := fun h => hZero (Or.inr h)
    have hRecLpsL : LiveLpsIn H recLps recLpsV := hRecLpsNe.resolve_left hLpsNe
    obtain ⟨hRecLvlsL, hRecLvlsDb⟩ := hRecLvlsNe.resolve_left hLvlsNe
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun r0 m1 => r0 = 1#64 ∧ m1 = m) hNil ⟨rfl, rfl⟩)
      fun r0 m1 ⟨hr0, hm1⟩ => ?_
    cases hr0; cases hm1
    refine ⟨hasLE', _, by
        have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm; fperm hm, ?_⟩
    dsimp only
    by_cases hle : hasLE' ≠ 0#32
    · rw [ite_eq_left hle]
      have hLEtrue : hasLEB = true := hLEIff.mp hle
      refine ⟨ctors, _, by
          have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
            v2RecFullExtraMem at hm; fperm hm, ⟨lkIt.ctors.length, ?_⟩⟩
      have hPreB0 : v2IndTcPre st rt pool envRaw stRaw lh ln teC H ext envData td lctxN
          (bagAdd (v2BagOfArrPrefix (0#64).toNat rulesArr) (bagAdd (v2BagOfOptPtr recLvls)
            (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy)
              (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
            (v2RecBuildExtraMem st lv rn mC nMin tmpFv minors ti ui bu uv vv xs
              (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nIdxInit mMaj nAdd
                idxArr added rulesArr F))) m := by
        have hBag : bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr recLps)
            (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))) =
            bagAdd (v2BagOfArrPrefix (0#64).toNat rulesArr) (bagAdd (v2BagOfOptPtr recLvls)
              (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy)
                (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))) := by
          funext q; simp only [BitVec.toNat_ofNat, Nat.zero_mod, v2BagOfArrPrefix, bagAdd,
            bagEmpty]; omega
        exact hBag ▸ hPre
      refine lc5d_rulesBuildLoop_walk hIsSc hGet hDec hDecArr hBuildRule hst192 hst2480 hnpLe
        hniLe hnMinEq hnMinLe hparL hminL htiL hArOk hRecTyNe hLpsNe hLvlsNe hIndNm hIndNmR hIc
        hIcR hRn hRnR hRecLvlsL hRecLvlsDb hMc hMcR hPfx hPar hMin hErrQ lkIt.ctors ctors 0#64 ngC
        tmpFv teC ta ui bu uv vv xs rulesArr H ext td m (by simp) (by simp) htaL huiL hbuL huvL
        hvvL hxsL hrulL hngB (fun _ o _ h => ⟨o, h, rfl, rfl, rfl, rfl⟩) hCtors hCtorsR
        (fun _ hj => by simp at hj) hPreB0
        fun cidxF ngF tmpFvF teF taF uiF buF uvF vvF xsF rulesArrF HF extF tdF mF
          hcidxF hrulF hLe0F hArrOkF hPreF => ?_
      have hPreF' : v2IndTcPre st rt pool envRaw stRaw lh ln teF HF extF envData tdF lctxN
          (bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfArrPrefix cidxF.toNat rulesArrF)
            (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy)
              (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ngF nindices par taF
            (v2RecBuildExtraMem st lv rn mC nMin tmpFvF minors ti uiF buF uvF vvF xsF
              (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nIdxInit mMaj nAdd
                idxArr added rulesArrF F))) mF := by
        have hBag : bagAdd (v2BagOfArrPrefix cidxF.toNat rulesArrF) (bagAdd (v2BagOfOptPtr recLvls)
            (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy)
              (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))) =
            bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfArrPrefix cidxF.toNat rulesArrF)
              (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy)
                (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))) := by
          funext q; simp only [bagAdd]; omega
        exact hBag ▸ hPreF
      refine ⟨_, v2_pos_dec_extra_step hDec hLvlsNe hPreF' fun _ H1 m1 hLeF1 hPre1 => ?_,
        fun _ _ h => h⟩
      let Rown1 := bagAdd (v2BagOfOptPtr ngPfx) Rbase
      let Rkeep1E := bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy) Rown1)))
      have hLe01 : LkHeapLeOn (HeapReach H (rcSupp Rkeep1E)) H H1 :=
        LkHeapLeOn.trans (hLe0F.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rkeep1E, Rown1, rcSupp, bagAdd] at hq ⊢; omega) hp)
          (hLeF1.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [Rkeep1E, Rown1, rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H _) (hLe0F.anti fun p' hp' =>
              heapReach_mono_roots (fun q hq => by
                simp only [Rkeep1E, Rown1, rcSupp, bagAdd] at hq ⊢; omega) hp')
              (fun _ hq => TwoZoneReach.root hq) p hp))
      let Fcons := cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆
        array64 (st + 1040#64) added ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 128#64) rn ⋆ cell64 (st + 216#64) nindices ⋆ cell64 (st + 248#64) nMin ⋆
        cell (t := i32) (st + 144#64) isK' ⋆
        (cell64 (st + 104#64) ic ⋆ sfNameGenMem (st + 192#64) ngPfx ngF ⋆
          array64 (st + 272#64) par ⋆
         array64 (st + 2096#64) taF ⋆ cell64 (st + 96#64) lv ⋆ cell64 (st + 240#64) mC ⋆
         cell64 (st + 264#64) tmpFvF ⋆ array64 (st + 528#64) minors ⋆ array64 (st + 2352#64) ti ⋆
         array64 (st + 2480#64) uiF ⋆ array64 (st + 2608#64) buF ⋆ array64 (st + 3120#64) uvF ⋆
         array64 (st + 3632#64) vvF ⋆ array64 (st + 4144#64) xsF ⋆ cell64 (st + 40#64) lparams ⋆
         cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 120#64) elimLvl ⋆
         cell (t := i32) (st + 156#64) hasLE' ⋆ cell64 (st + 224#64) nIdxInit ⋆
         cell64 (st + 232#64) mMaj ⋆ array64 (st + 400#64) idxArr ⋆ F)
      have hFconsEq : v2IndPosExtraMem st pool nparams indName ic ngPfx ngF nindices par taF
          (v2RecBuildExtraMem st lv rn mC nMin tmpFvF minors ti uiF buF uvF vvF xsF
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nIdxInit mMaj nAdd
              idxArr added rulesArrF F)) =
          (array64 (st + 4400#64) rulesArrF ⋆ Fcons) := by
        funext mx; apply propext
        unfold v2IndPosExtraMem v2RecBuildExtraMem v2RecFullExtraMem; dsimp only [Fcons]
        constructor <;> intro h <;> fperm h
      have hPre1S : v2IndTcPre st rt pool envRaw stRaw lh ln teF H1 extF envData tdF lctxN
          (bagAdd (v2BagOfArrPrefix cidxF.toNat rulesArrF) (bagAdd (v2BagOfOptPtr 1#64)
            (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy) Rown1))))
          (array64 (st + 4400#64) rulesArrF ⋆ Fcons) m1 := by
        have hPre1F := hFconsEq ▸ hPre1
        have hInv1S : v2HeapInv H1 (bagAdd tdF.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfArrPrefix cidxF.toNat rulesArrF) (bagAdd (v2BagOfOptPtr 1#64)
              (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy) Rown1))))))) := by
          have h1 := v2HeapInv_add_scalar hPre1F.2.2.2.2.2.2.2.2.1
            (Or.inr (by decide : isTaggedScalar 1#64 = true))
          have hEq : rcAdd1 (bagAdd tdF.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfArrPrefix cidxF.toNat rulesArrF) (bagAdd (v2BagOfOptPtr recLps)
                (bagAdd (v2BagOfOptPtr recTy) Rown1)))))) 1#64 =
              bagAdd tdF.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
                (bagAdd (v2BagOfArrPrefix cidxF.toNat rulesArrF) (bagAdd (v2BagOfOptPtr 1#64)
                  (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy) Rown1)))))) := by
            funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]
            rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]; simp only [bagSingle]
            split <;> omega
          exact hEq ▸ h1
        exact ⟨hPre1F.1, hPre1F.2.1, hPre1F.2.2.1, hPre1F.2.2.2.1, hPre1F.2.2.2.2.1,
          hPre1F.2.2.2.2.2.1, hPre1F.2.2.2.2.2.2.1, hPre1F.2.2.2.2.2.2.2.1, hInv1S,
          hPre1F.2.2.2.2.2.2.2.2.2.1, hPre1F.2.2.2.2.2.2.2.2.2.2.1, hPre1F.2.2.2.2.2.2.2.2.2.2.2⟩
      have hArrOk1 : ∀ j (_hj : j < cidxF.toNat) (hjl : j < rulesArrF.length),
          ∃ r0, LkRecursorRule.Realizes H1 LkPersistMap.empty r0 (rulesArrF[j]'hjl) :=
            fun j hj hjl => by
        obtain ⟨r0, hR0⟩ := hArrOkF j hj hjl
        have hNe0 : rulesArrF[j]'hjl ≠ 0#64 := by rcases hR0 with ⟨_, _, _, hc, _⟩; exact hc.1
        have hPos : 0 < v2BagOfArrPrefix cidxF.toNat rulesArrF (rulesArrF[j]'hjl) :=
          lc5d_bagOfArrPrefix_pos hj hjl hNe0
        exact ⟨r0, lc5d_recRule_monoOn hLeF1 (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd]; omega)) hR0⟩
      refine ⟨cidxF.toNat, lc5d_rulesConsLoop_walk hDec hDecArr hConsRule hRecTyNe hLpsNe hErrQ
        cidxF.toNat cidxF 1#64 rulesArrF [] H1 m1 (Nat.le_refl _) (by omega) hrulF hLe01
        (by decide) rfl hArrOk1 hPre1S
        fun rulesF rulesVF rulesArrFinal H2 m2 _ hRulesFNe hLe02 hRulesFL hPre2 => ?_⟩
      have hPre2' : v2IndTcPre st rt pool envRaw stRaw lh ln teF H2 extF envData tdF lctxN
          (bagAdd (v2BagOfOptPtr rulesF) (bagAdd (v2BagOfOptPtr recLps)
            (bagAdd (v2BagOfOptPtr recTy) Rown1)))
          (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆
            cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 128#64) rn ⋆
            cell64 (st + 216#64) nindices ⋆ cell64 (st + 248#64) nMin ⋆
            cell (t := i32) (st + 144#64) isK' ⋆
            (array64 (st + 4400#64) rulesArrFinal ⋆
              (cell64 (st + 104#64) ic ⋆ sfNameGenMem (st + 192#64) ngPfx ngF ⋆
               array64 (st + 272#64) par ⋆ array64 (st + 2096#64) taF ⋆ cell64 (st + 96#64) lv ⋆
               cell64 (st + 240#64) mC ⋆ cell64 (st + 264#64) tmpFvF ⋆
               array64 (st + 528#64) minors ⋆ array64 (st + 2352#64) ti ⋆
               array64 (st + 2480#64) uiF ⋆ array64 (st + 2608#64) buF ⋆
               array64 (st + 3120#64) uvF ⋆ array64 (st + 3632#64) vvF ⋆
               array64 (st + 4144#64) xsF ⋆ cell64 (st + 40#64) lparams ⋆
               cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆
               cell64 (st + 120#64) elimLvl ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
               cell64 (st + 224#64) nIdxInit ⋆ cell64 (st + 232#64) mMaj ⋆
               array64 (st + 400#64) idxArr ⋆ F))) m2 := by
        have hEq : (array64 (st + 4400#64) rulesArrFinal ⋆ Fcons) =
            (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆
              cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 128#64) rn ⋆
              cell64 (st + 216#64) nindices ⋆ cell64 (st + 248#64) nMin ⋆
              cell (t := i32) (st + 144#64) isK' ⋆
              (array64 (st + 4400#64) rulesArrFinal ⋆
                (cell64 (st + 104#64) ic ⋆ sfNameGenMem (st + 192#64) ngPfx ngF ⋆
                 array64 (st + 272#64) par ⋆ array64 (st + 2096#64) taF ⋆ cell64 (st + 96#64) lv ⋆
                 cell64 (st + 240#64) mC ⋆ cell64 (st + 264#64) tmpFvF ⋆
                 array64 (st + 528#64) minors ⋆ array64 (st + 2352#64) ti ⋆
                 array64 (st + 2480#64) uiF ⋆ array64 (st + 2608#64) buF ⋆
                 array64 (st + 3120#64) uvF ⋆ array64 (st + 3632#64) vvF ⋆
                 array64 (st + 4144#64) xsF ⋆ cell64 (st + 40#64) lparams ⋆
                 cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆
                 cell64 (st + 120#64) elimLvl ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
                 cell64 (st + 224#64) nIdxInit ⋆ cell64 (st + 232#64) mMaj ⋆
                 array64 (st + 400#64) idxArr ⋆ F))) := by
          funext mx; apply propext; dsimp only [Fcons]; constructor <;> intro h <;> fperm h
        exact hEq ▸ hPre2
      have hAl2 := v2Obs_al_of_tcPre hPre hPre2'
        (hLe02.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rown1, rcSupp, bagAdd] at hq ⊢; omega) hp) hAl
      have hLe02_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H2 :=
        hLe02.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rkeep, Rown1, rcSupp, bagAdd] at hq ⊢; omega) hp
      have hSlot2 : v2ObsEnvSlotsMatch H2 envData lkenv4 :=
        v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr recLps)
          (bagAdd (v2BagOfOptPtr recTy) Rown1))) hPre.2.2.2.1 hPre2'.2.2.2.2.2.2.2.2.1.1.1
          hLe02 hSlot
      exact lc5d_declRecFinish_walk deps api hL2Sub ro hL1Le hB128 hCal4 hAddSpec hRecMk hRecFin
        hCiRec hSem4 hnpLe hniLe hnMinLe
        haddL hAddLt hRecLpsNd hRecUvars hRecTyTr (fun hF => by rw [hLEtrue] at hF; cases hF)
        (liveNameIn_mono_on hLe02_k (heapClosed_reach H _) hIndNmR hIndNm)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02_k (fun _ hq => TwoZoneReach.root hq)
          indName hIndNmR)
        (liveNameIn_mono_on hLe02_k (heapClosed_reach H _) hRnR hRn)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02_k (fun _ hq => TwoZoneReach.root hq)
          rn hRnR)
        hRecTyNe (liveExprIn_mono_on hLe02 (heapClosed_reach H _) (TwoZoneReach.root (by
          simp only [Rown1, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hRecTyNe]
          simp only [bagSingle, ↓reduceIte]; omega)) hRecTy)
        hLpsNe (liveLpsIn_mono_on hLe02 (heapClosed_reach H _) (TwoZoneReach.root (by
          simp only [Rown1, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLpsNe]
          simp only [bagSingle, ↓reduceIte]; omega)) hRecLpsL)
        hRulesFNe hRulesFL hPre2' hAl2 hSlot2 hMeta hErrQ hOkQ
    · rw [ite_eq_right hle]
      have hLEfalse : hasLEB = false := by
        cases hB : hasLEB
        · rfl
        · exact absurd (hLEIff.mpr hB) hle
      have hIsK0 : isK' = 0#32 := Classical.byContradiction fun hne => by
        have hKt : isKB = true := hKIff.mp hne
        have hKf : lkIt.isK = false := hHook.2.2.2.2 (by rw [← hLEeq, hLEfalse])
        rw [hKeq, hKf] at hKt; cases hKt
      refine ⟨_, v2_pos_dec_extra_step hDec hLvlsNe hPre fun _ H1 m1 hLe01 hPre1 => ?_,
        fun _ _ h => h⟩
      let Rown1 := bagAdd (v2BagOfOptPtr ngPfx) Rbase
      have hPre1' : v2IndTcPre st rt pool envRaw stRaw lh ln teC H1 ext envData td lctxN
          (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr recLps)
            (bagAdd (v2BagOfOptPtr recTy) Rown1)))
          (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆
            cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 128#64) rn ⋆
            cell64 (st + 216#64) nindices ⋆ cell64 (st + 248#64) nMin ⋆
            cell (t := i32) (st + 144#64) isK' ⋆
            (cell64 (st + 104#64) ic ⋆ sfNameGenMem (st + 192#64) ngPfx ngC ⋆
             array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆ cell64 (st + 96#64) lv ⋆
             cell64 (st + 240#64) mC ⋆ cell64 (st + 264#64) tmpFv ⋆
             array64 (st + 528#64) minors ⋆ array64 (st + 2352#64) ti ⋆
             array64 (st + 2480#64) ui ⋆ array64 (st + 2608#64) bu ⋆
             array64 (st + 3120#64) uv ⋆ array64 (st + 3632#64) vv ⋆
             array64 (st + 4144#64) xs ⋆ cell64 (st + 40#64) lparams ⋆
             cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆
             cell64 (st + 120#64) elimLvl ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
             cell64 (st + 224#64) nIdxInit ⋆ cell64 (st + 232#64) mMaj ⋆
             array64 (st + 400#64) idxArr ⋆ array64 (st + 4400#64) rulesArr ⋆ F)) m1 := by
        have hEq : v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
            (v2RecBuildExtraMem st lv rn mC nMin tmpFv minors ti ui bu uv vv xs
              (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nIdxInit mMaj nAdd
                idxArr added rulesArr F)) =
            (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆
              cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 128#64) rn ⋆
              cell64 (st + 216#64) nindices ⋆ cell64 (st + 248#64) nMin ⋆
              cell (t := i32) (st + 144#64) isK' ⋆
              (cell64 (st + 104#64) ic ⋆ sfNameGenMem (st + 192#64) ngPfx ngC ⋆
               array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆ cell64 (st + 96#64) lv ⋆
               cell64 (st + 240#64) mC ⋆ cell64 (st + 264#64) tmpFv ⋆
               array64 (st + 528#64) minors ⋆ array64 (st + 2352#64) ti ⋆
               array64 (st + 2480#64) ui ⋆ array64 (st + 2608#64) bu ⋆
               array64 (st + 3120#64) uv ⋆ array64 (st + 3632#64) vv ⋆
               array64 (st + 4144#64) xs ⋆ cell64 (st + 40#64) lparams ⋆
               cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆
               cell64 (st + 120#64) elimLvl ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
               cell64 (st + 224#64) nIdxInit ⋆ cell64 (st + 232#64) mMaj ⋆
               array64 (st + 400#64) idxArr ⋆ array64 (st + 4400#64) rulesArr ⋆ F)) := by
          funext mx; apply propext
          unfold v2IndPosExtraMem v2RecBuildExtraMem v2RecFullExtraMem
          constructor <;> intro h <;> fperm h
        have hPre1F := hEq ▸ hPre1
        have hInv1S : v2HeapInv H1 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr recLps)
              (bagAdd (v2BagOfOptPtr recTy) Rown1)))))) := by
          have h1 := v2HeapInv_add_scalar hPre1F.2.2.2.2.2.2.2.2.1
            (Or.inr (by decide : isTaggedScalar 1#64 = true))
          have hEqB : rcAdd1 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy) Rown1))))) 1#64 =
              bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
                (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr recLps)
                  (bagAdd (v2BagOfOptPtr recTy) Rown1))))) := by
            funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]
            rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]; simp only [bagSingle]
            split <;> omega
          exact hEqB ▸ h1
        exact ⟨hPre1F.1, hPre1F.2.1, hPre1F.2.2.1, hPre1F.2.2.2.1, hPre1F.2.2.2.2.1,
          hPre1F.2.2.2.2.2.1, hPre1F.2.2.2.2.2.2.1, hPre1F.2.2.2.2.2.2.2.1, hInv1S,
          hPre1F.2.2.2.2.2.2.2.2.2.1, hPre1F.2.2.2.2.2.2.2.2.2.2.1, hPre1F.2.2.2.2.2.2.2.2.2.2.2⟩
      have hAl1 := v2Obs_al_of_tcPre hPre hPre1'
        (hLe01.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hAl
      have hLe01_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H1 :=
        hLe01.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
      have hSlot1 : v2ObsEnvSlotsMatch H1 envData lkenv4 :=
        v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr recLps)
          (bagAdd (v2BagOfOptPtr recTy) Rown1))) hPre.2.2.2.1 hPre1'.2.2.2.2.2.2.2.2.1.1.1
          (hLe01.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [Rown1, rcSupp, bagAdd] at hq ⊢; omega) hSlot
      exact lc5d_declRecFinish_walk deps api hL2Sub ro hL1Le hB128 hCal4 hAddSpec hRecMk hRecFin
        hCiRec hSem4 hnpLe hniLe hnMinLe
        haddL hAddLt hRecLpsNd hRecUvars hRecTyTr (fun _ => ⟨rfl, hIsK0⟩)
        (liveNameIn_mono_on hLe01_k (heapClosed_reach H _) hIndNmR hIndNm)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01_k (fun _ hq => TwoZoneReach.root hq)
          indName hIndNmR)
        (liveNameIn_mono_on hLe01_k (heapClosed_reach H _) hRnR hRn)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01_k (fun _ hq => TwoZoneReach.root hq)
          rn hRnR)
        hRecTyNe (liveExprIn_mono_on hLe01 (heapClosed_reach H _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hRecTyNe]
          simp only [bagSingle, ↓reduceIte]; omega)) hRecTy)
        hLpsNe (liveLpsIn_mono_on hLe01 (heapClosed_reach H _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLpsNe]
          simp only [bagSingle, ↓reduceIte]; omega)) hRecLpsL)
        (by decide) rfl hPre1' hAl1 hSlot1 hMeta hErrQ hOkQ

end

#assert_std3 V2LiveCoreEnvAt
#assert_std3 V2LiveCoreSt5
#assert_std3 v2LiveCore_declRecOnLps_of_canon

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCorePass5d
