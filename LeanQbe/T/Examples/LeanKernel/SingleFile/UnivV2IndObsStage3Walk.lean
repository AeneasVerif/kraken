/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage3Pos
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Compiled Stage-3 Observation Walk
(`SingleFile/UnivV2IndObsStage3Walk`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`,
`0` `maxHeartbeats`, `0` new `structure`/`inductive`/`class`/`abbrev .*Hyp`) compiled
observation extraction for **Stage 3 (`lk_v2_ind_check_ctors`)** of `SimpleInductV2`:

1. **Pure-`Prop` Stage-2 Extension, Stage-3 Post-State, & Stage-3 Callee Bundle**:
   - `V2IndObsStage2Ext`: pure-`Prop` companion state extending `V2IndObsSt2` with the Stage 3–6
     `LkSimpleIndSt` slices (`seen_ctors`, `added_names`, `indices`, `minors`, `ti..rules_arr`)
     plus Stage-1/2 semantic invariants (`indConst = .const lkIt.name (lps.map .param)`,
     `parFids`, exact flags, `isK` arity bound, `isRec = false` domain non-occurrence, and
     `elimLvl` freshness).
   - `V2IndObsSt3`: pure-`Prop` Stage-3 post-state handing full `envData` (`V2IndObsEnvTableAligned`
     restored to `lkenv`), `seen_ctors[0..nctors)`, `nparams ≤ v2ForallArity c.type ≤ nparams + 64`,
     and constructor/inductive `TrExprS` translations into Stage 4 (`lk_v2_ind_declare_ind_ctors`).
   - `V2IndObsStage3Callees`: pure-`Prop` L1 + TC + positivity + env-mutation callee bundle for
     `lk_v2_ind_check_ctors` (ZERO `hSpecTriv`, ZERO assumed TC-run wrappers!).
2. **Constructive Stage-3 Loop & Entry Walks**:
   - `v2Obs_ctorDupLoop_walk`: walks `v2IndCtorDupLoop`, proving `drc = 0#32 → c.name ∉ seenNames`.
   - `v2Obs_ctorFieldUniv_walk`: walks `v2IndCtorFieldUniv`, proving `isImpredB = false →
     uF.LE resLvl ∨ (hasLEB = false ∧ hasProjsB = false ∧ resLvl.IsZero)` via
     `v2Obs_twoZoneExt_level_is_geq` + `v2Obs_lkLevelIsGeq_to_vLevel` +
     `lkLevel_isAlwaysZero_to_vLevel`.
   - `v2Obs_ctorTeleLoop_walk`: walks `v2IndCtorTeleLoop` (params defEq + fields `infer`,
     `ensure_sort`, `FieldUniv`, `check_positivity`, `mk_local_for`, `instantiate1`) and
     `v2IndCtorAfterTele` (`nparams ≤ i`, `v2Obs_validApp_walk`, `lctx` restore).
   - `v2Obs_checkCtors_walk`: steps temp `axInfo` entry insert, `v2IndCheckCtorsLoop`, and
     `lk_env_erase` directly on compiled `v2IndCheckCtorsSpec` (ZERO `hSpecTriv`!).
3. **Exact `v2IndStagesObs.3` Extraction**:
   - `v2Obs_stage3_check_ctors_castB` & `v2Obs_stage3_check_ctors`: conjoins caller `Q2`,
     `MR 159`'s `lkV2IndCheckCtorsSpec`, and `v2Obs_checkCtors_walk` via `v2ObsEnvConj Γc`,
     matching `v2IndStagesObs.3` directly!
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
    throwError "architecture-specific import leaked into UnivV2IndObsStage3Walk: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage3Walk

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
open UnivTcCicEnvWpBase (VLCtx.FVarsNodup)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcCicUnifiedWpExprEq (lkExprEqvHeapSpec)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn)
open UnivTcDefEqStructWpBase (vLCtxFreshFVar)
open UnivTcTotalTermBase (LiveLctxChainMemSafe)
open UnivTcFullCicBase (TcCastMeta TcInferPreCastB TrExprCohSub lkExprLC LkExprLevelsBound)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSoundCtors UnivV2SimpleIndSoundTop
open UnivV2SimpleIndExtractTop
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState
open UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeStOps
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeChecks1
open UnivV2SimpleIndSafeCheckCtorsBase
open UnivV2SimpleIndSafeRecBase
open UnivV2SimpleIndSafeTop
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1
open UnivV2IndObsStage1Loop UnivV2IndObsStage1Walk UnivV2IndObsStage12
open UnivV2IndObsStage3Base UnivV2IndObsStage3Pos

/-! ## 1. Pure-`Prop` Stage-2 Full State, Stage-3 Post-State, & Callees -/

public section

/-- Pure-`Prop` full Stage-2 post-state (`V2IndObsFullSt2`) ready for Stage 3
(`lk_v2_ind_check_ctors`): refines `V2IndObsSt2` by exposing `lkenv` freshness,
`v2ObsStage36TailMem`, `indConst = .const lkIt.name (lps.map .param)`, `parFids`,
`v2ObsLctxFreshAt`/`v2ObsLctxNoDup`, `v2ObsIsPiSort`, exact Stage-2 flags, `isK` arity
bound, `isRec = false` domain non-occurrence, fresh `elimLvl`, and `TrExprS` for `lkIt.type`. -/
@[expose] def V2IndObsFullSt2 (env : Spec.VEnv) (lkenv : LkEnv) (rt pool : BitVec 64)
    (st : BitVec 64) (lps : List LkName) (lkIt : LkInductiveType)
    (params indices : List VExpr) (resLvl : VLevel) (_okInd : List Nat → Prop)
    (isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool)
    (m2 : Mem 64) : Prop :=
  lps.Nodup ∧
  lkenv.find? lkIt.name = none ∧
  lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none ∧
  v2ObsIsPiSort lkIt.type = true ∧
  ∃ (envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx ngIdx' : BitVec 64)
    (lh' ln' ic' nindices lv' rl' rn' elimLvl' : BitVec 64)
    (isNz isImp' isK' hasPrj' hasEta' hasLE' isRec' tmpErr' : BitVec 32)
    (par' ta seen0 added0 idx0 min0 : List (BitVec 64))
    (H2 : LkHeapMap) (ext1 : AllocMap) (envData : LkDecodeEnvData) (td1 : LkDecodeTcStateData)
    (lctxN' : List (BitVec 64)) (pfxNm : LkName) (uRes : LkLevel) (parFids : List LkName)
    (Δpar : VLCtx) (rest : Bag) (F : Mem 64 → Prop),
    let Rown := bagAdd (v2BagOfOptPtr elimLvl')
      (bagAdd (v2CtOwnedBag par' nparams rn' rl' ic' lv' ngPfx) rest)
    let Rkeep := bagAdd (v2BagOfOptPtr lh') Rown
    let F36 := v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
    st + 192#64 ≠ 0#64 ∧ st + 2352#64 ≠ 0#64 ∧ st + 2480#64 ≠ 0#64 ∧
    nparams.toNat ≤ 16 ∧ nparams.toNat = params.length ∧
    nctors.toNat = lkIt.ctors.length ∧ lkIt.ctors.length ≤ 64 ∧
    nindices.toNat = indices.length ∧ nindices.toNat ≤ 16 ∧
    par'.length = 16 ∧ ta.length = 32 ∧ seen0.length = 64 ∧ added0.length = 68 ∧
    idx0.length = 16 ∧ min0.length = 64 ∧
    ngIdx'.toNat + 5000000 ≤ 0xFFFFFFFF ∧
    parFids.length = nparams.toNat ∧
    Δpar.toVCtx = params.reverse ∧
    (∀ k (_hk : k < nparams.toNat) (hkf : k < parFids.length),
      Δpar.lookupFVar (parFids[k]'hkf) = some (.bvar (nparams.toNat - 1 - k))) ∧
    (∀ entry ∈ Δpar.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False) ∧
    LiveLpsIn H2 lparams lps ∧ HeapReach H2 (rcSupp Rkeep) lparams ∧
    LkInductiveType.Realizes H2 LkPersistMap.empty lkIt indType ∧
    HeapReach H2 (rcSupp Rkeep) indType ∧
    LiveNameIn H2 indName lkIt.name ∧ HeapReach H2 (rcSupp Rkeep) indName ∧
    LiveExprIn H2 origTy lkIt.type ∧ HeapReach H2 (rcSupp Rkeep) origTy ∧
    LkListRealizes H2 LkPersistMap.empty (LkConstructor.Realizes H2 LkPersistMap.empty)
      lkIt.ctors ctors ∧ HeapReach H2 (rcSupp Rkeep) ctors ∧
    LiveNameIn H2 ngPfx pfxNm ∧
    rn' ≠ 0#64 ∧ LiveNameIn H2 rn' (LkName.str lkIt.name "rec".toUTF8.toList) ∧
    lv' ≠ 0#64 ∧ LiveLevelsIn H2 lv' (lps.map LkLevel.param) ∧
    rl' ≠ 0#64 ∧ LiveLevelIn H2 rl' uRes ∧ HeapReach H2 (rcSupp Rkeep) rl' ∧
    lkLevelToVLevel lps uRes = some resLvl ∧
    ic' ≠ 0#64 ∧ LiveExprIn H2 ic' (.const lkIt.name (lps.map LkLevel.param)) ∧
    (∀ k (_hk : k < nparams.toNat) (hkl : k < par'.length) (hkf : k < parFids.length),
      LiveExprIn H2 (par'[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
      v2FvarInLctx H2 lctxN' (parFids[k]'hkf)) ∧
    V2IndObsParLctxOk env lkenv lps params H2 lctxN' par' ∧
    v2ObsLctxFreshAt pfxNm ngIdx' H2 lctxN' ∧ v2ObsLctxNoDup H2 lctxN' ∧
    elimLvl' ≠ 0#64 ∧
    ((hasLEB = false ∧ elimLvl' = 1#64 ∧ LiveLevelIn H2 elimLvl' .zero) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ LiveLevelIn H2 elimLvl' (.param uNm))) ∧
    ((isRec' ≠ 0#32) ↔ isRecB = true) ∧
    ((isImp' ≠ 0#32) ↔ isImpredB = true) ∧
    ((isK' ≠ 0#32) ↔ isKB = true) ∧
    ((hasPrj' ≠ 0#32) ↔ hasProjsB = true) ∧
    ((hasEta' ≠ 0#32) ↔ hasEtaB = true) ∧
    ((hasLE' ≠ 0#32) ↔ hasLEB = true) ∧
    ((isNz ≠ 0#32) ↔ isNotZeroB = true) ∧
    isKB = lkIt.isK ∧ hasLEB = lkIt.hasLargeElim ∧
    isImpredB = lkIt.isImpredicative ∧ hasProjsB = lkIt.hasProjections ∧ hasEtaB = lkIt.hasEta ∧
    (isKB = true → ∀ c ∈ lkIt.ctors, v2ForallArity c.type ≤ nparams.toNat) ∧
    (isRecB = false → ∀ c ∈ lkIt.ctors, ∀ dom, v2Obs_inForallDom c.type dom →
      v2Obs_lkExprHasOcc lkIt.name dom = false) ∧
    (isImpredB = true → resLvl.IsZero) ∧
    (isNotZeroB = true → resLvl.IsNotZero) ∧
    TrExprS env lkenv lps .empty lkIt.type (VExpr.foralls (params ++ indices) (.sort resLvl)) ∧
    v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' H2 ext1 envData td1 lctxN' Rown
      (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
        (v2CtExtraMem st lparams origTy lv' rl' rn' isNz nparams
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 120#64) elimLvl' ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
           cell (t := i32) (st + 144#64) isK' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
           cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
           cell (t := i32) (st + 160#64) isRec' ⋆ F36))) m2 ∧
    V2IndObsEnvTableAligned m2 envData lkenv ∧
    V2IndObsHookGuard env lkenv lps nparams.toNat lkIt

/-- Every `V2IndObsFullSt2` directly implies `V2IndObsSt2`. -/
theorem v2Obs_fullSt2_to_st2 {env : Spec.VEnv} {lkenv : LkEnv} {rt pool st : BitVec 64}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr}
    {resLvl : VLevel} {okInd : List Nat → Prop}
    {isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool} {m2 : Mem 64}
    (h : V2IndObsFullSt2 env lkenv rt pool st lps lkIt params indices resLvl okInd
      isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m2) :
    V2IndObsSt2 env lkenv rt pool st lps lkIt params indices resLvl okInd
      isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m2 :=
  ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Every tightened `V2IndObsSt2` plus Stage-1 name freshness directly yields `V2IndObsFullSt2`
(100% eliminating `V2IndObsStage2FullSpec`!). -/
theorem v2Obs_st2_to_fullSt2 {env : Spec.VEnv} {lkenv : LkEnv} {rt pool st : BitVec 64}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr}
    {resLvl : VLevel} {okInd : List Nat → Prop}
    {isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool} {m2 : Mem 64}
    (hFr1 : lkenv.find? lkIt.name = none)
    (hFr2 : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none)
    (h : V2IndObsSt2 env lkenv rt pool st lps lkIt params indices resLvl okInd
      isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m2) :
    V2IndObsFullSt2 env lkenv rt pool st lps lkIt params indices resLvl okInd
      isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m2 :=
  ⟨h.1, hFr1, hFr2, h.2.1, h.2.2⟩

/-- Pure-`Prop` semantic half of Stage-3 post-state (`V2IndObsSt3`): name freshness, nodup ctors,
and `TrExprS` translations of inductive & constructor types. -/
@[expose] def V2IndObsSt3Sem (env : Spec.VEnv) (lkenv : LkEnv) (lps : List LkName)
    (lkIt : LkInductiveType) (params indices : List VExpr) (resLvl : VLevel)
    (vCtors : List VInductCtor) (isKB hasLEB : Bool) : Prop :=
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  lps.Nodup ∧
  lkenv.find? lkIt.name = none ∧
  lkenv.find? (vNameToLkName vIt.name.mkRec) = none ∧
  (lkIt.ctors.map LkConstructor.name).Nodup ∧
  (∀ c ∈ lkIt.ctors,
    lkenv.find? c.name = none ∧ c.name ≠ lkIt.name ∧
    lkNameToVName c.name ≠ vIt.name.mkRec) ∧
  vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name) ∧
  TrExprS (vd.addIndTypes env) lkenv lps .empty lkIt.type (vd.indTypeExpr vIt) ∧
  (∀ (ci : Nat) (lkC : LkConstructor) (vC : VInductCtor),
    lkIt.ctors[ci]? = some lkC → vIt.ctors[ci]? = some vC →
    lkNameToVName lkC.name = vC.name ∧
    TrExprS (vd.addIndTypes env) lkenv lps .empty lkC.type (vd.ctorTypeExpr vIt vC))

/-- Honest Stage-3 post-state invariant `V2IndObsSt3` immediately after `lk_v2_ind_check_ctors`
returns `0#32`: preserves full `v2IndTcPre` + `envData` restored to `lkenv` +
`seen_ctors[0..nctors)` live & matching `lkIt.ctors` + Stage-4/5/6 slices + inductive &
constructor `TrExprS` translations! -/
@[expose] def V2IndObsSt3 (env : Spec.VEnv) (lkenv : LkEnv) (rt pool : BitVec 64)
    (st : BitVec 64) (lps : List LkName) (lkIt : LkInductiveType)
    (params indices : List VExpr) (resLvl : VLevel) (vCtors : List VInductCtor)
    (_okInd : List Nat → Prop)
    (isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool)
    (m3 : Mem 64) : Prop :=
  V2IndObsSt3Sem env lkenv lps lkIt params indices resLvl vCtors isKB hasLEB ∧
  ∃ (envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx ngIdx' : BitVec 64)
    (lh' ln' ic' nindices lv' rl' rn' elimLvl' : BitVec 64)
    (isNz isImp' isK' hasPrj' hasEta' hasLE' isRec' tmpErr' : BitVec 32)
    (par' ta' seen' added0 idx0 min0 : List (BitVec 64))
    (H3 : LkHeapMap) (ext3 : AllocMap) (envData3 : LkDecodeEnvData) (td3 : LkDecodeTcStateData)
    (lctxN' : List (BitVec 64)) (pfxNm : LkName) (uRes : LkLevel) (rest : Bag)
    (F : Mem 64 → Prop),
    let Rown := bagAdd (v2BagOfOptPtr elimLvl')
      (bagAdd (v2CtOwnedBag par' nparams rn' rl' ic' lv' ngPfx) rest)
    let Rkeep := bagAdd (v2BagOfOptPtr lh') Rown
    let F36 := v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen' F
    st + 192#64 ≠ 0#64 ∧ st + 2352#64 ≠ 0#64 ∧ st + 2480#64 ≠ 0#64 ∧
    nparams.toNat ≤ 16 ∧ nparams.toNat = params.length ∧
    nctors.toNat = lkIt.ctors.length ∧ lkIt.ctors.length ≤ 64 ∧
    nindices.toNat = indices.length ∧ nindices.toNat ≤ 16 ∧
    par'.length = 16 ∧ ta'.length = 32 ∧ seen'.length = 64 ∧ added0.length = 68 ∧
    idx0.length = 16 ∧ min0.length = 64 ∧
    ngIdx'.toNat + 2700000 ≤ 0xFFFFFFFF ∧
    (∀ c ∈ lkIt.ctors, nparams.toNat ≤ v2ForallArity c.type ∧
      v2ForallArity c.type ≤ nparams.toNat + 64) ∧
    (∀ k (hk : k < lkIt.ctors.length) (hkl : k < seen'.length),
      LiveNameIn H3 (seen'[k]'hkl) (lkIt.ctors[k]'hk).name ∧
      HeapReach H3 (rcSupp Rkeep) (seen'[k]'hkl)) ∧
    LiveLpsIn H3 lparams lps ∧ HeapReach H3 (rcSupp Rkeep) lparams ∧
    LkInductiveType.Realizes H3 LkPersistMap.empty lkIt indType ∧
    HeapReach H3 (rcSupp Rkeep) indType ∧
    LiveNameIn H3 indName lkIt.name ∧ HeapReach H3 (rcSupp Rkeep) indName ∧
    LiveExprIn H3 origTy lkIt.type ∧ HeapReach H3 (rcSupp Rkeep) origTy ∧
    LkListRealizes H3 LkPersistMap.empty (LkConstructor.Realizes H3 LkPersistMap.empty)
      lkIt.ctors ctors ∧ HeapReach H3 (rcSupp Rkeep) ctors ∧
    LiveNameIn H3 ngPfx pfxNm ∧
    rn' ≠ 0#64 ∧ LiveNameIn H3 rn' (LkName.str lkIt.name "rec".toUTF8.toList) ∧
    lv' ≠ 0#64 ∧ LiveLevelsIn H3 lv' (lps.map LkLevel.param) ∧
    rl' ≠ 0#64 ∧ LiveLevelIn H3 rl' uRes ∧ HeapReach H3 (rcSupp Rkeep) rl' ∧
    lkLevelToVLevel lps uRes = some resLvl ∧
    ic' ≠ 0#64 ∧ LiveExprIn H3 ic' (.const lkIt.name (lps.map LkLevel.param)) ∧
    (∀ k (_hk : k < nparams.toNat) (hkl : k < par'.length),
      ∃ fid, LiveExprIn H3 (par'[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H3 lctxN' fid) ∧
    V2IndObsParLctxOk env lkenv lps params H3 lctxN' par' ∧
    v2ObsLctxFreshAt pfxNm ngIdx' H3 lctxN' ∧ v2ObsLctxNoDup H3 lctxN' ∧
    v2ObsIsPiSort lkIt.type = true ∧
    elimLvl' ≠ 0#64 ∧
    ((hasLEB = false ∧ elimLvl' = 1#64 ∧ LiveLevelIn H3 elimLvl' .zero) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ LiveLevelIn H3 elimLvl' (.param uNm))) ∧
    ((isRec' ≠ 0#32) ↔ isRecB = true) ∧
    ((isImp' ≠ 0#32) ↔ isImpredB = true) ∧
    ((isK' ≠ 0#32) ↔ isKB = true) ∧
    ((hasPrj' ≠ 0#32) ↔ hasProjsB = true) ∧
    ((hasEta' ≠ 0#32) ↔ hasEtaB = true) ∧
    ((hasLE' ≠ 0#32) ↔ hasLEB = true) ∧
    ((isNz ≠ 0#32) ↔ isNotZeroB = true) ∧
    isKB = lkIt.isK ∧ hasLEB = lkIt.hasLargeElim ∧
    v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' H3 ext3 envData3 td3 lctxN' Rown
      (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta'
        (v2CtExtraMem st lparams origTy lv' rl' rn' isNz nparams
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 120#64) elimLvl' ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
           cell (t := i32) (st + 144#64) isK' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
           cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
           cell (t := i32) (st + 160#64) isRec' ⋆ F36))) m3 ∧
    V2IndObsEnvTableAligned m3 envData3 lkenv ∧
    V2IndObsHookGuard env lkenv lps nparams.toNat lkIt

/-- Stage-3 Stage-1-compatible callee bundle (`31` slots aligned with `V2IndObsStage1Callees`,
strengthening slot `30` (`lk_v2_ind_mk_local_for`) with `TrExprS env lkenv lps Δ domE A` and
replacing slot `31` with direct Stage-3 TC wrapper specs `tc_check`/`tc_infer`/`tc_ensure_sort`
guarded by `V2IndObsEnvTableAligned`, eliminating `stRawInd` pinning & `lp = 0` obstructions!). -/
@[expose] def V2IndObsStage3S1Callees (InBound : Nat → Prop) (budSub : VBudget)
    (env : Spec.VEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (rt pool : BitVec 64) (lps : List LkName) (okInd : List Nat → Prop)
    (okV : List LkName → Prop)
    (lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop)
    (Γc : Env) : Prop :=
  v2ObsEnvPostMono Γc ∧ v2ObsEnvAll Γc ∧
  ((∃ us0, us0.length = lps.length ∧ okInd us0) ∧ okV lps ∧
    ∀ us, us.length = lps.length → okInd us → TcCastMeta InBound budSub env oc lkenv ∧ True) ∧
  Γc.Has "lk_v2_ind_check_type" (v2IndCheckTypeSpec Γc) ∧
  Γc.Has "lk_v2_ind_check_type" (lkV2IndCheckTypeSpec rt pool) ∧
  Γc.Has "lk_env_contains" lkSfEnvContainsLocalSpec ∧
  Γc.Has "lk_mk_rec_name" v2MkRecNameSpec ∧
  (∀ (m : Mem 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag) (indName : BitVec 64)
      (indNm : LkName) (F : Mem 64 → Prop),
    v2HeapInv H R → LkExtFramed ext F →
    LiveNameIn H indName indNm → HeapReach H (rcSupp R) indName →
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m →
    v2Call1 Γc "lk_mk_rec_name" [i64, i64] i64 (rt, indName, ())
      (fun rnm m' => rnm ≠ 0#64 → ∃ H', H ⊆_heap H' ∧ v2HeapInv H' (rcAdd1 R rnm) ∧
        LiveNameIn H' rnm (LkName.str indNm "rec".toUTF8.toList) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') m) ∧
  Γc.Has "lk_expr_check_structural" v2ExprCheckStructSpec ∧
  Γc.Has "lk_expr_has_loose_bvars" lkExprHasLooseBVarsSpec ∧
  Γc.Has "lk_v2_ind_check_no_mvar_fvar" lkV2IndCheckNoMvarFvarSpec ∧
  True ∧
  True ∧
  Γc.Has "lk_v2_ind_tc_whnf" (v2IndTcWhnfSpec Γc) ∧
  Γc.Has "lk_v2_ind_tc_whnf" (lkV2IndTcWhnfSpec rt pool) ∧
  True ∧
  True ∧
  Γc.Has "lk_level_lparams_to_levels" v2LparamsToLevelsSpec ∧
  Γc.Has "lk_obj_tag" lkObjTagSpec ∧
  Γc.Has "lk_ctor_get" lkCtorGetSpec ∧
  (Γc.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec ∧
   Γc.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForValSpec ∧
   Γc.Has "lk_v2_ind_tc_whnf" (v2ObsWhnfEasySpec rt pool) ∧
   True) ∧
  Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec ∧
  Γc.Has "lk_inc" lkIncSpec ∧
  Γc.Has "lk_dec" lkDecExtCoreSpec ∧
  Γc.Has "lk_level_is_never_zero" lkLevelIsNeverZeroSpec ∧
  Γc.Has "lk_expr_mk_const" v2ExprMkConstSpec ∧
  (∀ us, us.length = lps.length → okInd us →
    ∀ Δ e, TrExprCohSub InBound budSub env oc lkenv lps (fun i => us.getD i 0) Δ e) ∧
  (∀ H, lctxOk H [] 1#64 .empty) ∧
  (∀ {S H H' lctxN lh Δ}, LkHeapLeOn S H H' → HeapClosed H S → S lh →
    lctxOk H lctxN lh Δ → lctxOk H' lctxN lh Δ) ∧
  (∀ {st piExpr lh ln ngPfx ngIdx H ext R lctxN pfxNm un domE bdE bi Δ A F m},
    st + 168#64 ≠ 0#64 → st + 192#64 ≠ 0#64 → ngIdx.toNat ≤ 0xFFFFFFFF →
    LiveLctxChainMemSafe H lctxN lh → lctxOk H lctxN lh Δ →
    LiveNameIn H ngPfx pfxNm → LiveExprIn H piExpr (.forallE un domE bdE bi) →
    TrExprS env lkenv lps Δ domE A →
    (∀ us, us.length = lps.length → okInd us →
      ∃ u, InBound (u.eval (fun i => us.getD i 0)) ∧
        HasTypeCastB InBound budSub env oc lps.length (fun i => us.getD i 0) Δ.toVCtx A (.sort u)) →
    HeapReach H (rcSupp R) piExpr →
    v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R)) →
    LkExtFramed ext (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
      sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) →
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
     sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) m →
    v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, piExpr, ())
      (fun fv m' => fv ≠ 0#64 →
        ∀ H' lh' lctxN' fid, LiveExprIn H' fv (.fvar fid) →
          LiveLctxChainMemSafe H' lctxN' lh' → LkLiveHeapInv rt H' m' →
          (∃ R', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
            cell64 (st + 168#64) lh' ⋆ R') m') →
          vLCtxFreshFVar Δ fid ∧ lctxOk H' lctxN' lh' (Δ.pushLam (some fid) A)) m) ∧
  -- Direct Stage-3 compiled TC wrapper soundness (`tc_check`, `tc_infer`, `tc_ensure_sort`):
  ((∀ {st envRaw stRaw lh ln origTy lparams : BitVec 64} {tmpErr : BitVec 32}
      {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
      {lctxN : List (BitVec 64)} {rest : Bag} {origTyE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64},
    v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext envData td lctxN rest F m →
    V2IndObsEnvTableAligned m envData lkenv →
    lctxOk H lctxN lh .empty →
    LiveExprIn H origTy origTyE → lkExprLC origTyE →
    HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))) origTy →
    LiveLpsIn H lparams lps →
    HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))) lparams →
    (∀ us, us.length = lps.length → okInd us →
      LkExprLevelsBound InBound budSub env lps (fun i => us.getD i 0) origTyE) →
    v2Call1 Γc "lk_v2_ind_tc_check" [i64, i64, i64] i64 (st, origTy, lparams, ())
      (fun chk m' =>
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw lh ln chk tmpErr' H H' ext ext' envData td'
            lctxN rest F m' ∧
          (chk = 0#64 → tmpErr' ≠ 0#32) ∧
          (chk ≠ 0#64 → tmpErr' = 0#32 ∧ (∃ rE, LiveExprIn H' chk rE) ∧
            ∃ origTyV : VExpr,
              TrExprS env lkenv lps .empty origTyE origTyV ∧
              ∀ us, us.length = lps.length → okInd us →
                let v := fun i => us.getD i 0
                ∃ ty0, HasTypeCastB InBound budSub env oc lps.length v [] origTyV ty0)) m) ∧
   (∀ {st envRaw stRaw lh ln e : BitVec 64} {tmpErr : BitVec 32}
      {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
      {lctxN : List (BitVec 64)} {rest : Bag} {Δ : VLCtx} {eE : LkExpr} {eV : VExpr}
      {F : Mem 64 → Prop} {m : Mem 64},
    v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext envData td lctxN rest F m →
    V2IndObsEnvTableAligned m envData lkenv →
    lctxOk H lctxN lh Δ →
    LiveExprIn H e eE →
    HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))) e →
    lkExprLC eE → TrExprS env lkenv lps Δ eE eV →
    (∀ us, us.length = lps.length → okInd us →
      LkExprLevelsBound InBound budSub env lps (fun i => us.getD i 0) eE) →
    (∀ us, us.length = lps.length → okInd us →
      TcInferPreCastB InBound budSub env oc lkenv lps (fun i => us.getD i 0) Δ true eE) →
    v2Call1 Γc "lk_v2_ind_tc_infer" [i64, i64] i64 (st, e, ())
      (fun r m' =>
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' envData td'
            lctxN rest F m' ∧
          (r = 0#64 → tmpErr' ≠ 0#32) ∧
          (r ≠ 0#64 → tmpErr' = 0#32 ∧
            ∃ (rE : LkExpr) (rV : VExpr),
              LiveExprIn H' r rE ∧ lkExprLC rE ∧ TrExprS env lkenv lps Δ rE rV ∧
              ∀ us, us.length = lps.length → okInd us →
                let v := fun i => us.getD i 0
                HasTypeCastB InBound budSub env oc lps.length v Δ.toVCtx eV rV ∧
                ∃ u, InBound (u.eval v) ∧
                  HasTypeCastB InBound budSub env oc lps.length v Δ.toVCtx rV (.sort u))) m) ∧
   (∀ {st envRaw stRaw lh ln dty : BitVec 64} {tmpErr : BitVec 32}
      {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
      {lctxN : List (BitVec 64)} {rest : Bag} {Δ : VLCtx} {dtyE : LkExpr} {xV dtyV : VExpr}
      {F : Mem 64 → Prop} {m : Mem 64},
    v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext envData td lctxN rest F m →
    V2IndObsEnvTableAligned m envData lkenv →
    lctxOk H lctxN lh Δ →
    LiveExprIn H dty dtyE →
    HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))) dty →
    lkExprLC dtyE → TrExprS env lkenv lps Δ dtyE dtyV →
    (∀ us, us.length = lps.length → okInd us →
      let v := fun i => us.getD i 0
      HasTypeCastB InBound budSub env oc lps.length v Δ.toVCtx xV dtyV ∧
      ∃ w, InBound (w.eval v) ∧
        HasTypeCastB InBound budSub env oc lps.length v Δ.toVCtx dtyV (.sort w)) →
    v2Call1 Γc "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, dty, ())
      (fun se m' =>
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw lh ln se tmpErr' H H' ext ext' envData td'
            lctxN rest F m' ∧
          (se = 0#64 → tmpErr' ≠ 0#32) ∧
          (se ≠ 0#64 → tmpErr' = 0#32 ∧
            ∃ (uE : LkLevel) (uF : VLevel),
              LiveExprIn H' se (.sort uE) ∧ lkLevelToVLevel lps uE = some uF ∧
              uF.WF lps.length ∧
              ∀ us, us.length = lps.length → okInd us →
                let v := fun i => us.getD i 0
                InBound (uF.eval v) ∧
                HasTypeCastB InBound budSub env oc lps.length v Δ.toVCtx xV (.sort uF))) m))

/-- Pure-`Prop` callee & TC-bridge bundle for Stage 3 (`lk_v2_ind_check_ctors`, ZERO `hSpecTriv`!).
-/
@[expose] def V2IndObsStage3Callees {Frame : Type} (InBound : Nat → Prop) (budSub : VBudget)
    (env : Spec.VEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (rt pool : BitVec 64) (lps : List LkName) (lkIt : LkInductiveType)
    (params indices : List VExpr) (resLvl : VLevel) (okInd : List Nat → Prop)
    (okV : List LkName → Prop) (isKB hasLEB : Bool)
    (_invHInd : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop)
    (lctxOkInd : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop)
    (Γc : Env) : Prop :=
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  let envInd := vd0.addIndTypes env
  let budInd := addIndTypesBudget budSub vd0 okInd
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  V2IndObsPosHelperCallees Γc ∧
  V2IndObsStage3S1Callees InBound budInd envInd oc lkenvTmp rt pool lps okInd okV lctxOkInd
    Γc ∧
  Γc.Has "lk_v2_ind_check_ctors" (v2IndCheckCtorsSpec Γc) ∧
  Γc.Has "lk_v2_ind_check_ctors" (lkV2IndCheckCtorsSpec rt pool) ∧
  True ∧
  True ∧
  (∀ {st envRaw stRaw lh ln a b : BitVec 64} {tmpErr : BitVec 32}
      {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
      {lctxN : List (BitVec 64)} {rest : Bag} {Δ Δsub : VLCtx}
      {extL : List (Option LkName × VLocalDecl)} {aE bE : LkExpr} {aV bV : VExpr}
      {F : Mem 64 → Prop} {m : Mem 64},
    v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext envData td lctxN rest F m →
    V2IndObsEnvTableAligned m envData lkenvTmp →
    lctxOkInd H lctxN lh Δ →
    Δ.entries = extL ++ Δsub.entries →
    VLCtx.FVarsNodup Δ.entries →
    (∀ entry ∈ extL, ∃ f A, entry = (some f, .vlam A)) →
    LiveExprIn H a aE →
    HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))) a →
    lkExprLC aE → TrExprS envInd lkenvTmp lps Δsub aE aV →
    LiveExprIn H b bE →
    HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))) b →
    TrExprS envInd lkenvTmp lps Δsub bE bV →
    (∀ us, us.length = lps.length → okInd us →
      let v := fun i => us.getD i 0
      LkExprLevelsBound InBound budInd envInd lps v aE ∧
      ∃ u1 u2, InBound (u1.eval v) ∧ InBound (u2.eval v) ∧
        HasTypeCastB InBound budInd envInd oc lps.length v Δsub.toVCtx aV (.sort u1) ∧
        HasTypeCastB InBound budInd envInd oc lps.length v Δsub.toVCtx bV (.sort u2)) →
    v2Call1 Γc "lk_v2_ind_tc_is_def_eq" [i64, i64, i64] i32 (st, a, b, ())
      (fun deq m' =>
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw lh ln 0#64 tmpErr' H H' ext ext' envData td'
            lctxN rest F m' ∧ (deq = 0#32 ∨ deq = 1#32)) m) ∧
  Γc.Has "lk_v2_ind_check_positivity" (lkV2IndCheckPositivitySpec rt pool) ∧
  Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec ∧
  Γc.Has "lk_level_is_geq" v2LevelIsGeqSpec ∧
  Γc.Has "lk_level_is_geq" UnivMpzBoundLeLvlGeq.lkLevelIsGeqLeSpec ∧
  Γc.Has "lk_level_normalizes_to_zero" lkLevelNormalizesToZeroSpec ∧
  Γc.Has "lk_cval_mk" v2CvalMkSpec ∧
  Γc.Has "lk_ax_val_mk" v2AxValMkSpec ∧
  Γc.Has "lk_cinfo_mk_ax"
    (v2CinfoMkSpec (fun H v p => LkAxiomVal.Realizes H LkPersistMap.empty v p)
      LkConstInfo.axInfo) ∧
  Γc.Has "lk_env_add_const" v2EnvAddConstSpec ∧
  Γc.Has "lk_env_erase" v2EnvEraseSpec ∧
  Γc.Has "lk_lctx_get_type" UnivV2SimpleIndSafeL1.lkLctxGetTypeSpec ∧
  Γc.Has "lk_ctor_decl_name" (lkFieldGetSpec 0) ∧
  Γc.Has "lk_ctor_decl_type" (lkFieldGetSpec 1) ∧
  -- Non-literal inductive name & projection non-occurrence side conditions for `TrExprS`:
  (lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
   lkNameToVName lkIt.name ≠ vNameChar ∧ lkNameToVName lkIt.name ≠ vNameListNil ∧
   lkNameToVName lkIt.name ≠ vNameListCons ∧ lkNameToVName lkIt.name ≠ vNameCharOfNat ∧
   lkNameToVName lkIt.name ≠ vNameStringOfList) ∧
  (∀ {Δ' sname idx e e' eTy projE projTy},
    TrExprS envInd lkenvTmp lps Δ' e e' → vd0.hasIndOcc e' = false →
    TrProj envInd lkenvTmp lps.length Δ'.toVCtx sname idx e' eTy projE projTy →
    vd0.hasIndOcc projE = false) ∧
  -- Table-alignment preservation across temp `axInfo` insert (`lk_env_add_const`) and erase:
  (∀ {envRaw ciPtr H ext R ci envData F m},
    rt ≠ 0#64 → sfSafeEnvInv (H, ext) envRaw envData → v2EnvRecArityOk (H, ext) envData →
    (∀ rv, ci = .recInfo rv →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64) →
    LiveCInfoIn H ciPtr ci → HeapReach H (rcSupp R) ciPtr →
    v2HeapInv H (bagAdd envData.bag R) →
    v2EnvExtSplit ext envRaw envData F →
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envData.mem (H, ext) envRaw ⋆ F) m →
    V2IndObsEnvTableAligned m envData lkenv →
    v2Call1 Γc "lk_env_add_const" [i64, i64, i64, i64] i32 (rt, pool, envRaw, ciPtr, ())
      (fun arc m' => ∃ H' ext' envData',
        H ⊆_heap H' ∧
        (∀ q c, (∀ mF, F mF → q ∈ mF) → ext q = some c → ext' q = some c) ∧
        (∀ q c, ext' q = some c →
          (envData'.es ≠ 0#64 ∧ q = envData'.es) ∨
          ((envData.es ≠ 0#64 → q ≠ envData.es) ∧ ext q = some c)) ∧
        sfSafeEnvInv (H', ext') envRaw envData' ∧ v2EnvRecArityOk (H', ext') envData' ∧
        v2HeapInv H' (bagAdd envData'.bag R) ∧
        LkExtFramed ext' (envData'.mem (H', ext') envRaw ⋆ F) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ envData'.mem (H', ext') envRaw ⋆ F) m' ∧
        (arc = 0#32 → V2IndObsEnvTableAligned m' envData' (lkenv.setConst ci))) m) ∧
  (∀ {envRaw nmPtr H ext R nm envData F m},
    sfSafeEnvInv (H, ext) envRaw envData → v2EnvRecArityOk (H, ext) envData →
    LiveNameIn H nmPtr nm → HeapReach H (rcSupp R) nmPtr →
    v2HeapInv H (bagAdd envData.bag R) →
    LkExtFramed ext (envData.mem (H, ext) envRaw ⋆ F) →
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envData.mem (H, ext) envRaw ⋆ F) m →
    V2IndObsEnvTableAligned m envData lkenvTmp →
    nm = lkIt.name →
    v2Call1 Γc "lk_env_erase" [i64, i64, i64, i64] i32 (rt, pool, envRaw, nmPtr, ())
      (fun _ m' => ∃ H' envData',
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' ∧
        envData'.es = envData.es ∧
        sfSafeEnvInv (H', ext) envRaw envData' ∧ v2EnvRecArityOk (H', ext) envData' ∧
        v2HeapInv H' (bagAdd envData'.bag R) ∧
        LkExtFramed ext (envData'.mem (H', ext) envRaw ⋆ F) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ envData'.mem (H', ext) envRaw ⋆ F) m' ∧
        V2IndObsEnvTableAligned m' envData' lkenv) m) ∧
  -- Strict-positivity semantic observation for `lk_v2_ind_check_positivity(st, dom)`:
  (∀ {st envRaw stRaw lh ln tmpErr nparams indName indConst ngPfx ngIdx nindices par ta H ext
      envData td lctxN rest pfxNm dom domE domV Δ fi F m} {parFids : List LkName},
    lps.Nodup → nparams.toNat = params.length → nindices.toNat = indices.length →
    parFids.length = nparams.toNat →
    v2IndPosPre st rt pool envRaw stRaw lh ln tmpErr nparams indName indConst ngPfx ngIdx
      nindices par ta H ext envData td lctxN rest pfxNm lkIt.name
      (.const lkIt.name (lps.map LkLevel.param)) F m →
    (∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
      LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (par[j]'hjl)) →
    HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))) indName →
    HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      indConst →
    LiveExprIn H dom domE →
    HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))) dom →
    lkExprLC domE →
    TrExprS envInd lkenvTmp lps Δ domE domV →
    (∀ us, us.length = lps.length → okInd us →
      ∃ A, HasTypeCastB InBound budInd envInd oc lps.length (fun i => us.getD i 0)
        Δ.toVCtx domV A) →
    (∀ entry ∈ Δ.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False) →
    (∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
      Δ.lookupFVar (parFids[j]'hjf) = some (.bvar (fi + (nparams.toNat - 1 - j)))) →
    lctxOkInd H lctxN lh Δ →
    Δ.toVCtx.length = params.length + fi →
    v2Call1 Γc "lk_v2_ind_check_positivity" [i64, i64] i32 (st, dom, ())
      (fun prc m' => ∃ te' ng' ta' H' ext' td',
        v2IndPosPost st rt pool envRaw stRaw lh ln te' nparams indName indConst ngPfx ngIdx ng'
          nindices par ta' H H' ext ext' envData td' lctxN rest F m' ∧
        ngIdx.toNat ≤ ng'.toNat ∧
        (prc = 0#32 → vd0.IsPosField fi domV)) m) ∧
  -- Syntactic param-domain alignment + `lctxOkInd` on `Δpar` & TC-infer preconditions on fields:
  (∀ {H lctxN lh Δpar},
    LiveLctxChainMemSafe H lctxN lh → Δpar.toVCtx = params.reverse →
    VLCtx.FVarsNodup Δpar.entries →
    (∀ entry ∈ Δpar.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False) →
    v2ObsLctxNoDup H lctxN →
    (∀ pfx fid A tl, Δpar.entries = pfx ++ (some fid, .vlam A) :: tl →
      ∃ tyE, v2ObsLctxFvarTy H lctxN fid tyE ∧
        TrExprS envInd lkenvTmp lps ⟨tl⟩ tyE A) →
    lctxOkInd H lctxN lh Δpar) ∧
  (∀ c ∈ lkIt.ctors, ∀ us, us.length = lps.length → okInd us →
    LkExprLevelsBound InBound budInd envInd lps (fun i => us.getD i 0) c.type) ∧
  -- Exact canonical-hook check on the resulting `VInductDecl`:
  (∀ (vCtors : List VInductCtor),
    vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name) →
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
    let vd : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    V2IndObsCanonHooksOk env vd)

end

/-! ## 2. Private Stage-3 Helpers: `vd0` Independence, Dup-Scan, & Field-Universe Walks -/

public section

/-- `VInductDecl.addIndTypes` is independent of the constructor list. -/
theorem v2Obs_addIndTypes_ctors_irrel (env : Spec.VEnv) (U : Nat) (params indices : List VExpr)
    (resLvl : VLevel) (hasLEB isKB : Bool) (nm : VName) (cs1 cs2 : List VInductCtor) :
    ({ uvars := U, params := params, types := [⟨nm, indices, cs1⟩], level := resLvl
     , largeElim := hasLEB, isK := isKB } : VInductDecl).addIndTypes env =
    ({ uvars := U, params := params, types := [⟨nm, indices, cs2⟩], level := resLvl
     , largeElim := hasLEB, isK := isKB } : VInductDecl).addIndTypes env := rfl

/-- `addIndTypesBudget` is independent of the constructor list. -/
theorem v2Obs_addIndTypesBudget_ctors_irrel (bud : VBudget) (U : Nat)
    (params indices : List VExpr) (resLvl : VLevel) (hasLEB isKB : Bool) (nm : VName)
    (cs1 cs2 : List VInductCtor) (okInd : List Nat → Prop) :
    addIndTypesBudget bud
      { uvars := U, params := params, types := [⟨nm, indices, cs1⟩], level := resLvl
      , largeElim := hasLEB, isK := isKB } okInd =
    addIndTypesBudget bud
      { uvars := U, params := params, types := [⟨nm, indices, cs2⟩], level := resLvl
      , largeElim := hasLEB, isK := isKB } okInd := rfl

/-- `VInductDecl.hasIndOcc` is independent of the constructor list. -/
theorem v2Obs_hasIndOcc_ctors_irrel (U : Nat) (params indices : List VExpr)
    (resLvl : VLevel) (hasLEB isKB : Bool) (nm : VName) (cs1 cs2 : List VInductCtor)
    (e : VExpr) :
    ({ uvars := U, params := params, types := [⟨nm, indices, cs1⟩], level := resLvl
     , largeElim := hasLEB, isK := isKB } : VInductDecl).hasIndOcc e =
    ({ uvars := U, params := params, types := [⟨nm, indices, cs2⟩], level := resLvl
     , largeElim := hasLEB, isK := isKB } : VInductDecl).hasIndOcc e := rfl

/-- `VInductDecl.IsPosField` is independent of the constructor list. -/
theorem v2Obs_isPosField_ctors_irrel (U : Nat) (params indices : List VExpr)
    (resLvl : VLevel) (hasLEB isKB : Bool) (nm : VName) (cs1 cs2 : List VInductCtor)
    (fi : Nat) (e : VExpr) :
    ({ uvars := U, params := params, types := [⟨nm, indices, cs1⟩], level := resLvl
     , largeElim := hasLEB, isK := isKB } : VInductDecl).IsPosField fi e ↔
    ({ uvars := U, params := params, types := [⟨nm, indices, cs2⟩], level := resLvl
     , largeElim := hasLEB, isK := isKB } : VInductDecl).IsPosField fi e := by
  let d1 : VInductDecl :=
    { uvars := U, params := params, types := [⟨nm, indices, cs1⟩], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  let d2 : VInductDecl :=
    { uvars := U, params := params, types := [⟨nm, indices, cs2⟩], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  have hOcc : ∀ x, d1.hasIndOcc x = d2.hasIndOcc x := fun _ => rfl
  have hPva : ∀ dep t, d1.parseValidIndApp dep t = d2.parseValidIndApp dep t := fun dep t => by
    unfold VInductDecl.parseValidIndApp
    cases t.getAppFn with
    | const nm' ls =>
      dsimp only [d1, d2, VInductDecl.indLvls, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
        VInductDecl.numParams]
      by_cases hls : ls == VLevel.params U
      · simp only [hls, ↓reduceIte]
        by_cases hnm : nm == nm'
        · simp only [hnm, ↓reduceIte, List.getElem?_cons_zero]
          have hAll : ∀ l : List VExpr,
              l.all (fun idx => !d1.hasIndOcc idx) = l.all (fun idx => !d2.hasIndOcc idx) :=
            fun l => by congr 1
          rw [hAll]
        · simp only [hnm, Bool.false_eq_true, ↓reduceIte]
      · simp only [hls, Bool.false_eq_true, ↓reduceIte]
    | bvar _ | sort _ | app _ _ | lam _ _ | forallE _ _ => rfl
  have hAux : ∀ acc x, d1.parseRecFieldAux fi acc x = d2.parseRecFieldAux fi acc x := by
    intro acc x; induction x generalizing acc with
    | forallE _ _ _ ihb => simp only [VInductDecl.parseRecFieldAux, hOcc, ihb]
    | _ => simp only [VInductDecl.parseRecFieldAux, hPva]
  change d1.IsPosField fi e ↔ d2.IsPosField fi e
  simp only [VInductDecl.IsPosField, VInductDecl.parseRecField, hOcc, hAux]

/-- `V2IndObsCtorFieldsWFCastB` is independent of the constructor list. -/
theorem v2Obs_ctorFieldsWFCastB_ctors_irrel {InBound : Nat → Prop} {bud : VBudget}
    {envInd : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat}
    {U : Nat} {params indices : List VExpr} {resLvl : VLevel} {hasLEB isKB : Bool}
    {nm : VName} {cs1 cs2 : List VInductCtor} :
    ∀ {fi : Nat} {Γ fs : List VExpr} {us : List VLevel},
      V2IndObsCtorFieldsWFCastB InBound bud
        { uvars := U, params := params, types := [⟨nm, indices, cs1⟩], level := resLvl
        , largeElim := hasLEB, isK := isKB } envInd oc v fi Γ fs us →
      V2IndObsCtorFieldsWFCastB InBound bud
        { uvars := U, params := params, types := [⟨nm, indices, cs2⟩], level := resLvl
        , largeElim := hasLEB, isK := isKB } envInd oc v fi Γ fs us
  | _, _, [], [], _ => trivial
  | _, _, [], _ :: _, h => False.elim h
  | _, _, _ :: _, [], h => False.elim h
  | fi, _, F :: _, _ :: _, ⟨h1, h2, h3, h4, h5, hRest⟩ =>
    ⟨h1, h2, h3, h4,
      (v2Obs_isPosField_ctors_irrel U params indices resLvl hasLEB isKB nm cs1 cs2 fi F).mp h5,
      v2Obs_ctorFieldsWFCastB_ctors_irrel hRest⟩

private theorem v2Obs_bv64_mul8_s3 (x : BitVec 64) :
    x * 8#64 = BitVec.ofNat 64 (x.toNat * 8) :=
  BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_mul, BitVec.toNat_ofNat])

/-- Constructive walk of `v2IndCtorDupLoop` proving `drc = 0#32 → cNm ∉ seenNms`. -/
theorem v2Obs_ctorDupLoop_walk {Γc : Env} {st rt pool seen_n cnm : BitVec 64}
    {seenArr : List (BitVec 64)} {seenNms : List LkName} {cNm : LkName}
    {H : LkHeapMap} {ext : AllocMap} {R : Bag} {F : Mem 64 → Prop}
    (hNameEq : Γc.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hInv : v2HeapInv H R)
    (hSeenLen : seenArr.length = 64) (hNmsLen : seenNms.length = seen_n.toNat)
    (hSnLe : seen_n.toNat ≤ 64)
    (hSeenLive : ∀ j (hj : j < seenNms.length) (hl : j < seenArr.length),
      LiveNameIn H (seenArr[j]'hl) (seenNms[j]'hj) ∧ HeapReach H (rcSupp R) (seenArr[j]'hl))
    (hCnmL : LiveNameIn H cnm cNm) (hCnmR : HeapReach H (rcSupp R) cnm) :
    ∀ (k : Nat) (sj : BitVec 64) (m : Mem 64) (onDone : BitVec 32 → Mem 64 → Prop),
      sj.toNat ≤ seen_n.toNat → seen_n.toNat - sj.toNat ≤ k →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 (st + 8#64) pool ⋆
        array64 (st + 1584#64) seenArr ⋆ F) m →
      onDone 13#32 m →
      ((∀ j, sj.toNat ≤ j → ∀ (hj : j < seenNms.length), seenNms[j]'hj ≠ cNm) →
        onDone 0#32 m) →
      v2IndCtorDupLoop Γc st seen_n cnm onDone k sj m := by
  intro k; induction k with
  | zero =>
    intro sj m onDone hle hbd _ _ hOk
    have hEq : sj.toNat = seen_n.toNat := by omega
    have hNotLt : ¬ (sj.ult seen_n = true) := by simp [BitVec.ult]; omega
    exact ⟨hNotLt, hOk fun j hj1 hj2 => by omega⟩
  | succ k ih =>
    intro sj m onDone hle hbd hm hErr hOk
    unfold v2IndCtorDupLoop
    by_cases hlt : sj.ult seen_n = true
    · rw [ite_eq_left hlt]
      have hsjLt : sj.toNat < seen_n.toNat := by simpa [BitVec.ult] using hlt
      have hArrLt : sj.toNat < seenArr.length := by omega
      have hAddr : st + 1584#64 + sj * 8#64 = st + 1584#64 + BitVec.ofNat 64 (sj.toNat * 8) :=
        congrArg (st + 1584#64 + ·) (v2Obs_bv64_mul8_s3 sj)
      obtain ⟨Rs, hS1, _⟩ := v2Obs_array64_split_idx seenArr (st + 1584#64) sj.toNat hArrLt 0#64
      refine ⟨pool, _, by fperm hm,
        ⟨seenArr[sj.toNat]'hArrLt, _, by rw [hAddr]; have h1 := hm; rw [hS1] at h1; fperm h1, ?_⟩⟩
      dsimp only
      obtain ⟨hScL, hScR⟩ := hSeenLive sj.toNat (by omega) hArrLt
      have hUp1 := v2Obs_upNameAt_of_twoZone hInv
        (by fperm hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m) hScL hScR
      have hUp2 := v2Obs_upNameAt_of_twoZone hInv
        (by fperm hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m) hCnmL hCnmR
      refine v2Call1_mono (v2Obs_call1_of_has
        (k := fun eq m1 => m1 = m ∧ eq = if seenNms[sj.toNat]'(by omega) = cNm then 1#32 else 0#32)
        hNameEq ⟨seenNms[sj.toNat]'(by omega), cNm, hUp1, hUp2, ⟨rfl, rfl⟩⟩)
        fun eq m1 ⟨hm1, heq⟩ => ?_
      cases hm1
      by_cases hEqN : seenNms[sj.toNat]'(by omega) = cNm
      · rw [ite_eq_left hEqN] at heq; subst heq; rw [ite_eq_left (by decide)]; exact hErr
      · rw [ite_eq_right hEqN] at heq; subst heq; rw [ite_eq_right (by decide)]
        have hsj1 : (sj + 1#64).toNat = sj.toNat + 1 := by
          rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : sj.toNat + 1 < 2 ^ 64)]
        exact ih (sj + 1#64) m onDone (by omega) (by omega) hm hErr fun hRest =>
          hOk fun j hj1 hj2 => by
            by_cases hjs : j = sj.toNat
            · subst hjs; exact hEqN
            · exact hRest j (by omega) hj2
    · rw [ite_eq_right hlt]
      have hge : seen_n.toNat ≤ sj.toNat := by simp [BitVec.ult] at hlt; omega
      exact hOk fun j hj1 hj2 => by omega

/-- Constructive walk of `v2IndCtorFieldUniv` proving
`isImpredB = false → vF.LE resLvl ∨ (hasLEB = false ∧ hasProjsB = false ∧ resLvl.IsZero)`. -/
theorem v2Obs_ctorFieldUniv_walk {Γc : Env}
    {st rt pool rl ds : BitVec 64} {isImp hasPrj hasLE : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {R : Bag} {lps : List LkName}
    {uRes uF : LkLevel} {resLvl vF : VLevel} {isImpredB hasProjsB hasLEB : Bool}
    {F : Mem 64 → Prop} {m : Mem 64}
    {onOk : Mem 64 → Prop} {onErr : BitVec 32 → Mem 64 → Prop}
    (hConj : v2ObsEnvConj Γc)
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hSafeGeq : Γc.Has "lk_level_is_geq" v2LevelIsGeqSpec)
    (hSemGeq : Γc.Has "lk_level_is_geq" UnivMpzBoundLeLvlGeq.lkLevelIsGeqLeSpec)
    (hNormZ : Γc.Has "lk_level_normalizes_to_zero" lkLevelNormalizesToZeroSpec)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hNd : lps.Nodup)
    (hImpIff : (isImp ≠ 0#32) ↔ isImpredB = true)
    (hPrjIff : (hasPrj ≠ 0#32) ↔ hasProjsB = true)
    (hLEIff : (hasLE ≠ 0#32) ↔ hasLEB = true)
    (hResTr : lkLevelToVLevel lps uRes = some resLvl)
    (hFTr : lkLevelToVLevel lps uF = some vF)
    (hInv : v2HeapInv H (bagAdd (v2BagOfOptPtr ds) R))
    (hRlL : LiveLevelIn H rl uRes)
    (hRlR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ds) R)) rl)
    (hDsL : LiveExprIn H ds (.sort uF))
    (hFr : LkExtFramed ext (cell64 (st + 8#64) pool ⋆ cell64 (st + 112#64) rl ⋆
      cell (t := i32) (st + 140#64) isImp ⋆ cell (t := i32) (st + 148#64) hasPrj ⋆
      cell (t := i32) (st + 156#64) hasLE ⋆ F))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 (st + 8#64) pool ⋆
      cell64 (st + 112#64) rl ⋆ cell (t := i32) (st + 140#64) isImp ⋆
      cell (t := i32) (st + 148#64) hasPrj ⋆ cell (t := i32) (st + 156#64) hasLE ⋆ F) m)
    (hOk : ∀ H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ds) R))) H H' →
      v2HeapInv H' (bagAdd (v2BagOfOptPtr ds) R) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ cell64 (st + 8#64) pool ⋆
        cell64 (st + 112#64) rl ⋆ cell (t := i32) (st + 140#64) isImp ⋆
        cell (t := i32) (st + 148#64) hasPrj ⋆ cell (t := i32) (st + 156#64) hasLE ⋆ F) m' →
      (isImpredB = false →
        vF.LE resLvl ∨ (hasLEB = false ∧ hasProjsB = false ∧ resLvl.IsZero)) →
      onOk m')
    (hErr : ∀ rc H' m', rc ≠ 0#32 →
      LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      v2HeapInv H' R →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ cell64 (st + 8#64) pool ⋆
        cell64 (st + 112#64) rl ⋆ cell (t := i32) (st + 140#64) isImp ⋆
        cell (t := i32) (st + 148#64) hasPrj ⋆ cell (t := i32) (st + 156#64) hasLE ⋆ F) m' →
      onErr rc m') :
    v2IndCtorFieldUniv Γc st rt ds onOk onErr m := by
  let Fslice := cell64 (st + 8#64) pool ⋆ cell64 (st + 112#64) rl ⋆
    cell (t := i32) (st + 140#64) isImp ⋆ cell (t := i32) (st + 148#64) hasPrj ⋆
    cell (t := i32) (st + 156#64) hasLE ⋆ F
  have hmSl : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ Fslice) m := by
    dsimp only [Fslice]; fperm hm
  unfold v2IndCtorFieldUniv
  refine ⟨isImp, _, by fperm hm, ?_⟩
  dsimp only
  by_cases himp : isImp = 0#32
  · rw [ite_eq_left himp]
    rcases hDsL with ⟨dslP, hcDs, hDslL⟩
    have hDsNe : ds ≠ 0#64 := hcDs.1
    have hLh := lkTwoZoneExt_to_liveHeapInv hmSl hInv.1.2.2.2.2.2.1
    have ⟨eDsl, _, _, hGetDsl⟩ := v2_ctor_obj_cell64 (rt := rt) hcDs (k := 0) (by simp) (by simp)
    have hDsR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ds) R)) ds := TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hDsNe]
      simp only [bagSingle, ↓reduceIte]; omega)
    have hDslR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ds) R)) dslP :=
      TwoZoneReach.step hDsR eDsl
    refine ⟨pool, _, by fperm hm, ⟨rl, _, by fperm hm, ?_⟩⟩
    dsimp only
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun d m2 => d = dslP ∧ m2 = m) hGet
      (hGetDsl (by decide) m hLh _ _ ⟨rfl, rfl⟩)) fun d m2 ⟨hd, hm2⟩ => ?_
    cases hd; cases hm2
    refine v2Call1_mono (v2Obs_twoZoneExt_level_is_geq hConj hSafeGeq hSemGeq hInv hFr
      hRlL hRlR hDslL.1 hDslR hmSl) fun geq m3 ⟨⟨H3, hle3, hInv3, hm3⟩, hgeq⟩ => ?_
    have hDecErr : ∀ (rcE : BitVec 32) (Hx : LkHeapMap) (mx : Mem 64), rcE ≠ 0#32 →
        LkHeapLeOn (HeapReach H (rcSupp R)) H Hx →
        v2HeapInv Hx (bagAdd (v2BagOfOptPtr ds) R) →
        (LkTwoZoneExtInv rt Hx LkPersistMap.empty ext ⋆ Fslice) mx →
        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ds, ()) (fun _ => onErr rcE) mx := by
      intro rcE Hx mx hne hleHx hInvx hmx
      have hInvD : v2HeapInv Hx (rcAdd1 R ds) := by
        have hEq : rcAdd1 R ds = bagAdd (v2BagOfOptPtr ds) R := by
          funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hDsNe]
          simp only [bagSingle]; split <;> omega
        exact hEq ▸ hInvx
      exact ⟨_, hDec (rt, ds, ()) mx _ _
        (v2HeapInv_dec hFr hInvD hmx fun _ H' m' hle' _ hInv' hm' =>
        hErr rcE H' m' hne
          (LkHeapLeOn.trans hleHx (hle'.anti fun p hp =>
            UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach H _) hleHx
              (fun _ hq => TwoZoneReach.root hq) p hp))
          hInv' (by fperm hm')), fun _ _ h => h⟩
    have hle3R : LkHeapLeOn (HeapReach H (rcSupp R)) H H3 :=
      hle3.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
    by_cases hg2 : geq = 2#32
    · rw [ite_eq_left hg2]; exact hDecErr 15#32 H3 m3 (by decide) hle3R hInv3 hm3
    · rw [ite_eq_right hg2]
      by_cases hg0 : geq = 0#32
      · rw [ite_eq_left hg0]
        refine ⟨hasLE, _, by fperm hm3, ?_⟩
        dsimp only
        by_cases hle0 : hasLE = 0#32
        · rw [ite_eq_left hle0]
          have hLEf : hasLEB = false := by
            cases h : hasLEB; rfl; exact absurd (hLEIff.mpr h) (Classical.not_not.mpr hle0)
          refine ⟨hasPrj, _, by fperm hm3, ?_⟩
          dsimp only
          by_cases hp0 : hasPrj = 0#32
          · rw [ite_eq_left hp0]
            have hPrjf : hasProjsB = false := by
              cases h : hasProjsB; rfl; exact absurd (hPrjIff.mpr h) (Classical.not_not.mpr hp0)
            have hRl3 : LiveLevelIn H3 rl uRes :=
              liveLevelIn_mono_on hle3 (heapClosed_reach H _) hRlR hRlL
            refine ⟨rl, _, by fperm hm3, ?_⟩
            dsimp only
            refine v2Call1_mono (v2Obs_call1_of_has
              (k := fun z0 m6 => (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆ Fslice) m6 ∧
                (z0 = (if uRes.isAlwaysZero then 1#32 else 0#32) ∨ z0 = 2#32))
              hNormZ (v2Obs_twoZoneExt_level_norm_zero hm3 hRl3 fun z m6 hm6 hz => ⟨hm6, hz⟩))
              fun z0 m6 ⟨hm6, hz0⟩ => ?_
            by_cases hz2 : z0 = 2#32
            · rw [ite_eq_left hz2]; exact hDecErr 15#32 H3 m6 (by decide) hle3R hInv3 hm6
            · rw [ite_eq_right hz2]
              by_cases hz0' : z0 = 0#32
              · rw [ite_eq_left hz0']; exact hDecErr 13#32 H3 m6 (by decide) hle3R hInv3 hm6
              · rw [ite_eq_right hz0']
                have hResZ : resLvl.IsZero := by
                  rcases hz0 with rfl | rfl
                  · cases hlu : uRes.isAlwaysZero
                    · simp [hlu] at hz0'
                    · exact lkLevel_isAlwaysZero_to_vLevel hResTr hlu
                  · exact absurd rfl hz2
                exact hOk H3 m6 hle3 hInv3 (by dsimp only [Fslice] at hm6; fperm hm6)
                  fun _ => Or.inr ⟨hLEf, hPrjf, hResZ⟩
          · rw [ite_eq_right hp0]; rw [ite_eq_left rfl]
            exact hDecErr 13#32 H3 m3 (by decide) hle3R hInv3 hm3
        · rw [ite_eq_right hle0]; rw [ite_eq_left rfl]
          exact hDecErr 13#32 H3 m3 (by decide) hle3R hInv3 hm3
      · rw [ite_eq_right hg0]
        have hLeRes : vF.LE resLvl := by
          rcases hgeq with rfl | rfl
          · cases hgb : Core.ProofsLevelCanonicalBase.lkLevelIsGeqBool uRes uF
            · simp [hgb] at hg0
            · exact v2Obs_lkLevelIsGeq_to_vLevel hNd hResTr hFTr hgb
          · exact absurd rfl hg2
        exact hOk H3 m3 hle3 hInv3 (by fperm hm3)
          fun _ => Or.inl hLeRes
  · rw [ite_eq_right himp]
    have hImpT : isImpredB = true := hImpIff.mp himp
    exact hOk H m (LkHeapLeOn.refl _ H) hInv hm fun h => by rw [hImpT] at h; cases h

/-- Removing a temporary `.axInfo` constant from `lkenv` preserves `TrExprS` unconditionally
(since `TrProj` only queries `.inductInfo` and `.ctorInfo`, never `.axInfo`!). -/
theorem v2Obs_trExprS_of_setAx {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {ax : LkAxiomVal} :
    ∀ {Δ : VLCtx} {e : LkExpr} {e' : VExpr},
      TrExprS env (lkenv.setConst (.axInfo ax)) lps Δ e e' →
      TrExprS env lkenv lps Δ e e' := by
  have hFind : ∀ (nm : LkName) (ci : LkConstInfo),
      (lkenv.setConst (.axInfo ax)).find? nm = some ci →
      (∃ iv, ci = .inductInfo iv) ∨ (∃ cv, ci = .ctorInfo cv) →
      lkenv.find? nm = some ci := by
    intro nm ci hfind hkind
    unfold LkEnv.find? at hfind ⊢
    unfold LkEnv.setConst at hfind
    simp only [LkConstInfo.name, LkConstInfo.toConstantVal, List.find?_cons] at hfind
    by_cases hEq : (ax.toConstantVal.name == nm) = true
    · simp only [hEq, Option.map_some, Option.some.injEq] at hfind
      subst hfind; rcases hkind with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · simp only [Bool.eq_false_iff.mpr hEq] at hfind
      have hNe : nm ≠ ax.toConstantVal.name := fun h => hEq (by simp [h])
      have hFilt : ∀ (xs : List (LkName × LkConstInfo)),
          (xs.filter (fun p => p.1 != ax.toConstantVal.name)).find? (fun p => p.1 == nm) =
            xs.find? (fun p => p.1 == nm) := by
        intro xs; induction xs with
        | nil => rfl
        | cons p ps ih =>
          by_cases hp : p.1 == ax.toConstantVal.name
          · have hpeq : p.1 = ax.toConstantVal.name := eq_of_beq hp
            have hne' : (p.1 == nm) = false := by rw [beq_eq_false_iff_ne, hpeq]; exact hNe.symm
            simp only [List.filter_cons, List.find?_cons, bne, hp, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, hne']
            exact ih
          · have hne' : (p.1 != ax.toConstantVal.name) = true := by simp [bne, hp]
            simp only [List.filter_cons, hne', ↓reduceIte, List.find?_cons]
            by_cases hpm : p.1 == nm <;> simp [hpm, ih]
      rwa [hFilt] at hfind
  intro Δ e e' htr
  induction htr with
  | bvar hlu => exact .bvar hlu
  | fvar hlu => exact .fvar hlu
  | sort hl => exact .sort hl
  | const hls => exact .const hls
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ iht ihb => exact .lam iht ihb
  | forallE _ _ iht ihb => exact .forallE iht ihb
  | letE _ _ hty hval _ iht ihv ihb => exact .letE iht ihv hty hval ihb
  | lit => exact .lit
  | mdata _ ih => exact .mdata ih
  | proj _ hty hpr ih =>
    obtain ⟨iv, cNm, cv, cci, ls, ps, idxs, uTy, rF, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      h11, h12, h13, h14⟩ := hpr
    exact .proj ih hty ⟨iv, cNm, cv, cci, ls, ps, idxs, uTy, rF,
      hFind _ _ h1 (Or.inl ⟨iv, rfl⟩), h2, hFind _ _ h3 (Or.inr ⟨cv, rfl⟩),
      h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- Structural `TrExprS` inversion for `v2Obs_lkMkAppN fn args`: extracts `fnV` and `argsV` with
`eV = VExpr.apps fnV argsV`, `TrExprS ... fn fnV`, and pointwise `TrExprS ... args[i] argsV[i]`.
-/
theorem v2Obs_trExprS_mkAppN_inv {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} :
    ∀ {args : List LkExpr} {fn : LkExpr} {eV : VExpr},
      TrExprS env lkenv lps Δ (v2Obs_lkMkAppN fn args) eV →
      ∃ (fnV : VExpr) (argsV : List VExpr),
        eV = VExpr.apps fnV argsV ∧ argsV.length = args.length ∧
        TrExprS env lkenv lps Δ fn fnV ∧
        ∀ (i : Nat) (h1 : i < args.length) (h2 : i < argsV.length),
          TrExprS env lkenv lps Δ (args[i]'h1) (argsV[i]'h2)
  | [], _, eV, htr => ⟨eV, [], rfl, rfl, htr, fun _ h1 _ => nomatch h1⟩
  | a :: rest, fn, eV, htr => by
    obtain ⟨faV, restV, heq, hlen, hfa, hrest⟩ :=
      v2Obs_trExprS_mkAppN_inv (args := rest) (fn := .app fn a) htr
    cases hfa with
    | app hfn ha =>
      refine ⟨_, _ :: restV, heq, by simp [hlen], hfn, fun i h1 h2 => ?_⟩
      cases i with
      | zero => exact ha
      | succ j => exact hrest j (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

/-- `v2Obs_lkExprHasOcc` is preserved when instantiating any loose bvar with `.fvar fid`. -/
theorem v2Obs_hasOcc_instantiate1_fvar {indNm fid : LkName} :
    ∀ (e : LkExpr) (k : Nat),
      v2Obs_lkExprHasOcc indNm e = false →
      v2Obs_lkExprHasOcc indNm (e.instantiatePure k [.fvar fid] false) = false
  | .bvar j, k, _ => by
    unfold LkExpr.instantiatePure
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_singleton]
    split
    · rfl
    · split
      · rename_i hlt; have hz : j - k = 0 := by omega
        rw [hz]; split <;> simp [LkExpr.liftLooseBVarsPure, v2Obs_lkExprHasOcc]
      · rfl
  | .fvar _, _, _ => rfl
  | .mvar _, _, _ => rfl
  | .sort _, _, _ => rfl
  | .const _ _, _, h => h
  | .app f a, k, h => by
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      v2Obs_lkExprHasOcc, Bool.or_eq_false_iff] at h ⊢
    exact ⟨v2Obs_hasOcc_instantiate1_fvar f k h.1, v2Obs_hasOcc_instantiate1_fvar a k h.2⟩
  | .lam _ d b _, k, h => by
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      v2Obs_lkExprHasOcc, Bool.or_eq_false_iff] at h ⊢
    exact ⟨v2Obs_hasOcc_instantiate1_fvar d k h.1, v2Obs_hasOcc_instantiate1_fvar b (k + 1) h.2⟩
  | .forallE _ d b _, k, h => by
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      v2Obs_lkExprHasOcc, Bool.or_eq_false_iff] at h ⊢
    exact ⟨v2Obs_hasOcc_instantiate1_fvar d k h.1, v2Obs_hasOcc_instantiate1_fvar b (k + 1) h.2⟩
  | .letE _ t v b _, k, h => by
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      v2Obs_lkExprHasOcc, Bool.or_eq_false_iff] at h ⊢
    exact ⟨⟨v2Obs_hasOcc_instantiate1_fvar t k h.1.1,
      v2Obs_hasOcc_instantiate1_fvar v k h.1.2⟩, v2Obs_hasOcc_instantiate1_fvar b (k + 1) h.2⟩
  | .lit _, _, _ => rfl
  | .mdata _ x, k, h => by
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      v2Obs_lkExprHasOcc] at h ⊢
    exact v2Obs_hasOcc_instantiate1_fvar x k h
  | .proj _ _ x, k, h => by
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      v2Obs_lkExprHasOcc] at h ⊢
    exact v2Obs_hasOcc_instantiate1_fvar x k h

/-- `LkExprLevelsBound` is preserved when instantiating any loose bvar with `.fvar fid`. -/
theorem v2Obs_lkExprLevelsBound_instFvar {InBound bud env lps v fid} :
    ∀ (e : LkExpr) (k : Nat),
      LkExprLevelsBound InBound bud env lps v e →
      LkExprLevelsBound InBound bud env lps v (e.instantiatePure k [.fvar fid] false)
  | .bvar j, k, _ => by
    unfold LkExpr.instantiatePure
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_singleton]
    split
    · trivial
    · split
      · rename_i hlt; have hz : j - k = 0 := by omega
        rw [hz]; split <;> simp [LkExpr.liftLooseBVarsPure, LkExprLevelsBound]
      · trivial
  | .fvar _, _, _ | .mvar _, _, _ | .lit _, _, _ => trivial
  | .sort _, _, h | .const _ _, _, h => h
  | .app f a, k, h => by
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      LkExprLevelsBound]
    exact ⟨v2Obs_lkExprLevelsBound_instFvar f k h.1, v2Obs_lkExprLevelsBound_instFvar a k h.2⟩
  | .lam _ d b _, k, h | .forallE _ d b _, k, h => by
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      LkExprLevelsBound]
    exact ⟨v2Obs_lkExprLevelsBound_instFvar d k h.1,
      v2Obs_lkExprLevelsBound_instFvar b (k + 1) h.2⟩
  | .letE _ t val b _, k, h => by
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      LkExprLevelsBound]
    exact ⟨v2Obs_lkExprLevelsBound_instFvar t k h.1, v2Obs_lkExprLevelsBound_instFvar val k h.2.1,
      v2Obs_lkExprLevelsBound_instFvar b (k + 1) h.2.2⟩
  | .mdata _ x, k, h | .proj _ _ x, k, h => by
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      LkExprLevelsBound]
    exact v2Obs_lkExprLevelsBound_instFvar x k h

/-- Non-occurrence on all `∀`-binder domains is preserved under `instantiatePure k [.fvar fid]`. -/
theorem v2Obs_inForallDom_instantiate1_fvar {indNm fid : LkName} :
    ∀ (e : LkExpr) (k : Nat),
      (∀ d, v2Obs_inForallDom e d → v2Obs_lkExprHasOcc indNm d = false) →
      ∀ d, v2Obs_inForallDom (e.instantiatePure k [.fvar fid] false) d →
        v2Obs_lkExprHasOcc indNm d = false
  | .forallE _ d0 b0 _, k, h, d, hd => by
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      v2Obs_inForallDom] at hd
    rcases hd with rfl | hb
    · exact v2Obs_hasOcc_instantiate1_fvar d0 k (h d0 (Or.inl rfl))
    · exact v2Obs_inForallDom_instantiate1_fvar b0 (k + 1)
        (fun x hx => h x (Or.inr hx)) d hb
  | .bvar j, k, _, d, hd => by
    unfold LkExpr.instantiatePure at hd
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_singleton] at hd
    split at hd
    · exact nomatch hd
    · split at hd
      · rename_i hlt; have hz : j - k = 0 := by omega
        rw [hz] at hd; split at hd <;> simp [LkExpr.liftLooseBVarsPure, v2Obs_inForallDom] at hd
      · exact nomatch hd
  | .fvar _, _, _, _, hd => nomatch hd
  | .mvar _, _, _, _, hd => nomatch hd
  | .sort _, _, _, _, hd => nomatch hd
  | .const _ _, _, _, _, hd => nomatch hd
  | .app _ _, _, _, _, hd => nomatch hd
  | .lam _ _ _ _, _, _, _, hd => nomatch hd
  | .letE _ _ _ _ _, _, _, _, hd => nomatch hd
  | .lit _, _, _, _, hd => nomatch hd
  | .mdata _ _, _, _, _, hd => nomatch hd
  | .proj _ _ _, _, _, _, hd => nomatch hd

/-- `v2ForallArity` is preserved under `instantiatePure k [.fvar fid] false`. -/
theorem v2Obs_forallArity_instantiate1_fvar {fid : LkName} :
    ∀ (e : LkExpr) (k : Nat),
      v2ForallArity (e.instantiatePure k [.fvar fid] false) = v2ForallArity e
  | .forallE _ _ b0 _, k => by
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      v2ForallArity, v2Obs_forallArity_instantiate1_fvar b0 (k + 1)]
  | .bvar j, k => by
    unfold LkExpr.instantiatePure
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_singleton]
    split
    · rfl
    · split
      · rename_i hlt; have hz : j - k = 0 := by omega
        rw [hz]; split <;> simp [LkExpr.liftLooseBVarsPure, v2ForallArity]
      · rfl
  | .fvar _, _ => rfl
  | .mvar _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app _ _, _ => rfl
  | .lam _ _ _ _, _ => rfl
  | .letE _ _ _ _ _, _ => rfl
  | .lit _, _ => rfl
  | .mdata _ _, _ => rfl
  | .proj _ _ _, _ => rfl

/-- Singleton inductive `vd.isRec = false` directly from field non-occurrence. -/
theorem v2Obs_isRec_false_of_fields_noOcc {vd : VInductDecl} {vIt : VInductType}
    (hSingle : vd.types = [vIt])
    (hNo : ∀ c ∈ vIt.ctors, ∀ f ∈ c.fields, vd.hasIndOcc f = false) :
    vd.isRec = false := by
  simp only [VInductDecl.isRec, hSingle, List.any_cons, List.any_nil, Bool.or_false,
    List.any_eq_false]
  intro c hc; simp only [List.any_eq_true, not_exists, not_and]
  intro f hf htrue; rw [hNo c hc f hf] at htrue; cases htrue

end

#assert_std3 V2IndObsFullSt2
#assert_std3 v2Obs_fullSt2_to_st2
#assert_std3 v2Obs_st2_to_fullSt2
#assert_std3 V2IndObsSt3Sem
#assert_std3 V2IndObsSt3
#assert_std3 V2IndObsStage3S1Callees
#assert_std3 V2IndObsStage3Callees
#assert_std3 v2Obs_addIndTypes_ctors_irrel
#assert_std3 v2Obs_addIndTypesBudget_ctors_irrel
#assert_std3 v2Obs_hasIndOcc_ctors_irrel
#assert_std3 v2Obs_isPosField_ctors_irrel
#assert_std3 v2Obs_ctorFieldsWFCastB_ctors_irrel
#assert_std3 v2Obs_ctorDupLoop_walk
#assert_std3 v2Obs_ctorFieldUniv_walk
#assert_std3 v2Obs_trExprS_of_setAx
#assert_std3 v2Obs_trExprS_mkAppN_inv
#assert_std3 v2Obs_hasOcc_instantiate1_fvar
#assert_std3 v2Obs_lkExprLevelsBound_instFvar
#assert_std3 v2Obs_inForallDom_instantiate1_fvar
#assert_std3 v2Obs_forallArity_instantiate1_fvar
#assert_std3 v2Obs_isRec_false_of_fields_noOcc

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage3Walk
