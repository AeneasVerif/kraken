/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage5Base
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Compiled `SimpleInductV2` Stages 5–6 Observation Extraction (`SingleFile/UnivV2IndObsStage56`)

Constructively walks compiled `lk_v2_ind_declare_rec` (`v2IndDeclRecAfterRecTy` ->
`v2Obs_declRecOnLps_walk`) and `lk_v2_ind_check_rec` from `V2IndObsSt4` directly into
`V2IndObsSt5` and `v2Stage6DeclOk` (`v2IndStagesObs.5` and `.6`) — ZERO `hSpecTriv`,
`0` ISA imports (`#eval` guard), `<= std3` (`100%` `#assert_std3`).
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
    throwError "architecture-specific import leaked into UnivV2IndObsStage56: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage56

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.FC LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.QuotProofs Env.AddDeclProofs Env.InductiveCicBridge
  Env.DeclCicBridge
open TypeChecker.LocalCtxProofs TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.Spec
open SingleFile.Kernel SingleFile.SimpleInductV2
open FullWpL1Env FullWpL1Env2 FullWpL2Plain FullWpL3Plain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn liveLevelsIn_mono_on liveExprIn_liveObjAtH)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundChecks UnivV2SimpleIndSoundCtors
open UnivV2SimpleIndSoundBuild UnivV2SimpleIndSoundRec
open UnivV2SimpleIndExtractTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeStOps UnivV2SimpleIndSafePos
open UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeChecks1
open UnivV2SimpleIndSafeCheckCtorsBase UnivV2SimpleIndSafeDeclInd
open UnivV2SimpleIndSafeRecBase UnivV2SimpleIndSafeBuildRuleBase
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage1Loop
  UnivV2IndObsStage1Walk
open UnivV2IndObsStage3Base UnivV2IndObsStage3Walk UnivV2IndObsStage3TeleBase
open UnivV2IndObsStage4
open scoped LeanQbe.T.FC

open UnivV2IndObsStage5Base

private theorem v2Obs_declRecAfterRecTy_go {Γc : Env}
    {env : Spec.VEnv} {lkenv lkenv4 : LkEnv}
    {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx ngC nindices lv rn mC nMin tmpFv
      lparams origTy ctors elimLvl nIdxInit mMaj nAdd recTy rlps rlvls : BitVec 64}
    {teC isK' hasLE' : BitVec 32}
    {par ta minors ti ui bu uv vv xs idxArr added rulesArr lctxN : List (BitVec 64)}
    {H H' : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {Rbase : Bag} {lps lpsR : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {pfxNm mCFid : LkName} {recTyE : LkExpr}
    {F : Mem 64 → Prop} {m m' : Mem 64} {Q : Post [i32]}
    (hCal : V2IndObsStage5Callees env lkenv rt pool lps lkIt params indices resLvl vCtors
      isKB hasLEB Γc)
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
    (hKIff : (isK' ≠ 0#32) ↔ isKB = true) (hLEIff : (hasLE' ≠ 0#32) ↔ hasLEB = true)
    (hKeq : isKB = lkIt.isK) (hLEeq : hasLEB = lkIt.hasLargeElim)
    (hHook : V2IndObsHookGuard env lkenv lps nparams.toNat lkIt)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln teC H ext envData td lctxN
      (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
        (v2RecBuildExtraMem st lv rn mC nMin tmpFv minors ti ui bu uv vv xs
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nIdxInit mMaj nAdd
            idxArr added rulesArr F))) m)
    (hAl : V2IndObsEnvTableAligned m envData lkenv4)
    (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m')
    (hOkQ : ∀ (lkenv5 : LkEnv) (m' : Mem 64),
      v2Stage6DeclOk env lkenv lkenv5 lps lkIt params indices resLvl vCtors hasLEB isKB →
      Q (0#32, ()) m')
    (hNdR : lpsR.Nodup)
    (hUvarsR :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      vd.recUvars = lpsR.length)
    (hTrR :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd.addIndTypes env) lkenv4 lpsR .empty recTyE (vd.recTypeExpr 0 vIt))
    (hLe0' : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))) H H')
    (hRLps : rlps = 0#64 ∨ LiveLpsIn H' rlps lpsR)
    (hRLvls : rlvls = 0#64 ∨ (LiveLevelsIn H' rlvls (lpsR.map LkLevel.param) ∧
      ∀ u ∈ lpsR.map LkLevel.param, u.DepthBounded))
    (hPre' : v2IndTcPre st rt pool envRaw stRaw lh ln teC H' ext envData td lctxN
      (bagAdd (v2BagOfOptPtr rlvls) (bagAdd (v2BagOfOptPtr rlps)
        (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
        (v2RecBuildExtraMem st lv rn mC nMin tmpFv minors ti ui bu uv vv xs
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nIdxInit mMaj nAdd
            idxArr added rulesArr F))) m') :
    v2IndDeclRecOnLps Γc st rt recTy Q rlps rlvls m' := by
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)
  have hLeK : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H' :=
    hLe0'.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
  have hAl' := v2Obs_al_of_tcPre hPre hPre'
    (hLe0'.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hAl
  exact v2Obs_declRecOnLps_walk hCal hSem4 hst192 hst2480 hnpLe hniLe hnMinEq hnMinLe hAddLt
    hparL htaL hminL htiL huiL hbuL huvL hvvL hxsL haddL hrulL hngB hArOk hNdR hUvarsR hTrR
    hKIff hLEIff hKeq hLEeq hHook
    (liveNameIn_mono_on hLeK (heapClosed_reach H _) hIndNmR hIndNm)
    (heapReach_mono_leOn_sub (heapClosed_reach H _) hLeK (fun _ hq => TwoZoneReach.root hq)
      indName hIndNmR)
    (liveExprIn_mono_on hLeK (heapClosed_reach H _) hIcR hIc)
    (heapReach_mono_leOn_sub (heapClosed_reach H _) hLeK (fun _ hq => TwoZoneReach.root hq)
      ic hIcR)
    (v2Obs_listRealizes_monoOn_s1 (P := fun H => LkConstructor.Realizes H LkPersistMap.empty)
      hLeK (heapClosed_reach H _)
      (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLeK (heapClosed_reach H _) hq)
      hCtorsR hCtors)
    (heapReach_mono_leOn_sub (heapClosed_reach H _) hLeK (fun _ hq => TwoZoneReach.root hq)
      ctors hCtorsR)
    (liveNameIn_mono_on hLeK (heapClosed_reach H _) (TwoZoneReach.root (by
      have hne := v2_pos_liveName_ne_zero hPfx
      simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
      simp only [bagSingle, ↓reduceIte]; omega)) hPfx)
    (liveNameIn_mono_on hLeK (heapClosed_reach H _) hRnR hRn)
    (heapReach_mono_leOn_sub (heapClosed_reach H _) hLeK (fun _ hq => TwoZoneReach.root hq)
      rn hRnR)
    (liveExprIn_mono_on hLeK (heapClosed_reach H _) hMcR hMc)
    (heapReach_mono_leOn_sub (heapClosed_reach H _) hLeK (fun _ hq => TwoZoneReach.root hq)
      mC hMcR)
    (fun j hj hjl => let ⟨fid, h1, h2⟩ := hPar j hj hjl
      ⟨fid, liveExprIn_mono_on hLeK (heapClosed_reach H _) h2 h1,
        heapReach_mono_leOn_sub (heapClosed_reach H _) hLeK (fun _ hq => TwoZoneReach.root hq)
          _ h2⟩)
    (fun j hj hjl => let ⟨fid, h1, h2⟩ := hMin j hj hjl
      ⟨fid, liveExprIn_mono_on hLeK (heapClosed_reach H _) h2 h1,
        heapReach_mono_leOn_sub (heapClosed_reach H _) hLeK (fun _ hq => TwoZoneReach.root hq)
          _ h2⟩)
    hRecTyNe (liveExprIn_mono_on hLe0' (heapClosed_reach H _) (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hRecTyNe]
      simp only [bagSingle, ↓reduceIte]; omega)) hRecTy)
    hRLps hRLvls hPre' hAl' hErrQ hOkQ

/-- Constructively walks `v2IndDeclRecAfterRecTy` (dispatching `elimLvl = 1#64` scalar vs
`elimLvl = .param uNm` tag 4) into `v2Obs_declRecOnLps_walk`! -/
private theorem v2Obs_declRecAfterRecTy_walk {Γc : Env}
    {env : Spec.VEnv} {lkenv lkenv4 : LkEnv}
    {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx ngC nindices lv rn mC nMin tmpFv
      lparams origTy ctors elimLvl nIdxInit mMaj nAdd recTy : BitVec 64}
    {teC isK' hasLE' : BitVec 32}
    {par ta minors ti ui bu uv vv xs idxArr added rulesArr lctxN : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {Rbase : Bag} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {pfxNm mCFid : LkName} {recTyE : LkExpr}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hCal : V2IndObsStage5Callees env lkenv rt pool lps lkIt params indices resLvl vCtors
      isKB hasLEB Γc)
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
    (hLps : LiveLpsIn H lparams lps)
    (hLpsR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) lparams)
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
    (hLvNe : lv ≠ 0#64) (hLv : LiveLevelsIn H lv (lps.map LkLevel.param))
    (hLvR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) lv)
    (hMc : LiveExprIn H mC (.fvar mCFid))
    (hMcR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) mC)
    (hPar : ∀ k (_hk : k < nparams.toNat) (hkl : k < par.length),
      ∃ fid, LiveExprIn H (par[k]'hkl) (.fvar fid) ∧
        HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) (par[k]'hkl))
    (hMin : ∀ k (_hk : k < nMin.toNat) (hkl : k < minors.length),
      ∃ fid, LiveExprIn H (minors[k]'hkl) (.fvar fid) ∧
        HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) (minors[k]'hkl))
    (hRecTyNe : recTy ≠ 0#64) (hRecTy : LiveExprIn H recTy recTyE)
    (hElim :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      (hasLEB = false ∧ elimLvl = 1#64 ∧ LiveLevelIn H elimLvl .zero ∧
        TrExprS (vd.addIndTypes env) lkenv4 lps .empty recTyE (vd.recTypeExpr 0 vIt)) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ LiveLevelIn H elimLvl (.param uNm) ∧
        HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) elimLvl ∧
        TrExprS (vd.addIndTypes env) lkenv4 (uNm :: lps) .empty recTyE (vd.recTypeExpr 0 vIt)))
    (hKIff : (isK' ≠ 0#32) ↔ isKB = true) (hLEIff : (hasLE' ≠ 0#32) ↔ hasLEB = true)
    (hKeq : isKB = lkIt.isK) (hLEeq : hasLEB = lkIt.hasLargeElim)
    (hHook : V2IndObsHookGuard env lkenv lps nparams.toNat lkIt)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln teC H ext envData td lctxN
      (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
        (v2RecBuildExtraMem st lv rn mC nMin tmpFv minors ti ui bu uv vv xs
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nIdxInit mMaj nAdd
            idxArr added rulesArr F))) m)
    (hAl : V2IndObsEnvTableAligned m envData lkenv4)
    (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m')
    (hOkQ : ∀ (lkenv5 : LkEnv) (m' : Mem 64),
      v2Stage6DeclOk env lkenv lkenv5 lps lkIt params indices resLvl vCtors hasLEB isKB →
      Q (0#32, ()) m') :
    v2IndDeclRecAfterRecTy Γc st rt Q recTy m := by
  have hCal' := hCal
  rcases hCal' with ⟨hCal4, _, hConsLvl, _, _, _, _, _, _, _⟩
  have hCal4' := hCal4
  rcases hCal4' with ⟨_, _, _, _, hInc, _, hIsSc, hTag, hGet, _, _, _, hConsNm, _, _, _, _, _, _,
    _, _, _⟩
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)
  let Rall0 := bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
    (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))
  have hLpsNe : lparams ≠ 0#64 := (v2_liveLps_liveObj hLps).1
  have hLvDb : ∀ u ∈ lps.map LkLevel.param, u.DepthBounded := by
    intro u hu; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
    exact Nat.zero_le _
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
  unfold v2IndDeclRecAfterRecTy
  refine ⟨elimLvl, _, by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
        v2RecFullExtraMem at hm0; fperm hm0, ?_⟩
  dsimp only
  rcases hElim with ⟨hLEf, rfl, _, hTr0⟩ | ⟨hLEt, uNm, huNin, hElP, hElR, hTr1⟩
  · -- `hasLEB = false`: `elimLvl = 1#64` (scalar) → `onNonParam`!
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc m1 => sc = 1#32 ∧ m1 = m) hIsSc
      (by dsimp only [lkIsScalarSpec, show isTaggedScalar 1#64 = true by decide, ↓reduceIte]
          exact ⟨rfl, rfl⟩)) fun sc m1 ⟨hsc, hm1⟩ => ?_
    cases hsc; cases hm1; rw [ite_eq_left (by decide)]
    refine ⟨lparams, _, by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm0; fperm hm0, ?_⟩
    dsimp only
    have hLpsRa : HeapReach H (rcSupp Rall0) lparams :=
      heapReach_mono_roots (fun q hq => by simp only [Rall0, rcSupp, bagAdd] at hq ⊢; omega)
        hLpsR
    refine ⟨_, v2_pos_inc_step hInc hLpsNe hPre (v2_liveLps_liveObj hLps).2
        (Or.inr (Or.inr hLpsRa)) fun m1 hLe01 hPre1 => ?_, fun _ _ h => h⟩
    let H1 := H.incAtN lparams 1
    refine ⟨lparams, _, by
        have hm := hPre1.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm; fperm hm,
      ⟨lv, _, by
        have hm := hPre1.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm; fperm hm, ?_⟩⟩
    dsimp only
    have hLv1 := liveLevelsIn_mono_on hLe01 (heapClosed_reach H _)
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hLvR)
      hLv
    have hLvR1 : HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr lparams) (bagAdd (v2BagOfOptPtr recTy)
          (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))))) lv :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01 (fun _ hq => TwoZoneReach.root hq)
          lv (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
            hLvR))
    refine ⟨_, v2_pos_inc_step hInc hLvNe hPre1 (v2_liveLevels_liveObj hLv1).2
        (Or.inr (Or.inr hLvR1)) fun m2 hLe12 hPre2 => ?_, fun _ _ h => h⟩
    let H2 := H1.incAtN lv 1
    have hLe02 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))) H H2 :=
      LkHeapLeOn.trans hLe01 (hLe12.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01 (fun _ hq =>
          TwoZoneReach.root hq) p hp))
    have hLe02_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H2 :=
      hLe02.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
    refine ⟨lv, _, by
        have hm := hPre2.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm; fperm hm, ?_⟩
    dsimp only
    exact v2Obs_declRecAfterRecTy_go hCal hSem4 hst192 hst2480 hnpLe hniLe hnMinEq hnMinLe hAddLt
      hparL htaL hminL htiL huiL hbuL huvL hvvL hxsL haddL hrulL hngB hArOk hIndNm hIndNmR
      hIc hIcR hCtors hCtorsR hPfx hRn hRnR hMc hMcR hPar hMin hRecTyNe hRecTy hKIff hLEIff
      hKeq hLEeq hHook hPre hAl hErrQ hOkQ hSem4.1.1 (by simp [VInductDecl.recUvars, hLEf])
      hTr0 hLe02 (Or.inr (liveLpsIn_mono_on hLe02_k (heapClosed_reach H _) hLpsR hLps))
      (Or.inr ⟨liveLevelsIn_mono_on hLe02_k (heapClosed_reach H _) hLvR hLv, hLvDb⟩) hPre2
  · -- `hasLEB = true`: `elimLvl` realizes `.param uNm` (`tag = 4#32`) → `uNm :: lps`!
    rcases hElP with ⟨pid, hcEl, hPidL⟩
    have hLh0 : LkLiveHeapInv rt H m :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hm0 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        _) m)
        hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc m1 => sc = 0#32 ∧ m1 = m) hIsSc
      (by dsimp only [lkIsScalarSpec]; rw [hcEl.2.1]; exact ⟨rfl, rfl⟩)) fun sc m1 ⟨hsc, hm1⟩ => ?_
    cases hsc; cases hm1; rw [ite_eq_right (by decide)]
    refine ⟨elimLvl, _, by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm0; fperm hm0, ?_⟩
    dsimp only
    obtain ⟨hdr, RF, htag, _, _, hmHdr⟩ := liveCtor_sep hLh0 hcEl
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun t m2 => t = 4#32 ∧ m2 = m) hTag
      (by dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcEl.2.1]; decide)]
          exact ⟨hdr, _, by fperm hmHdr, by
            apply BitVec.eq_of_toNat_eq; simp [htag], rfl⟩)) fun t m2 ⟨ht, hm2⟩ => ?_
    cases ht; cases hm2; rw [ite_eq_right (by decide)]
    refine ⟨elimLvl, _, by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm0; fperm hm0, ?_⟩
    dsimp only
    have ⟨hePid, _, _, hGetPid⟩ := v2_ctor_obj_cell64 (rt := rt) hcEl (k := 0) (by simp) (by simp)
    refine v2Obs_call1_of_has hGet (hGetPid (by decide) m hLh0 _ _ ?_)
    have hPidNe : pid ≠ 0#64 := v2_pos_liveName_ne_zero hPidL
    have hPidR : HeapReach H (rcSupp Rkeep) pid := TwoZoneReach.step hElR hePid
    have hPidRa : HeapReach H (rcSupp Rall0) pid :=
      heapReach_mono_roots (fun q hq => by simp only [Rall0, Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
        hPidR
    refine ⟨_, v2_pos_inc_step hInc hPidNe hPre (v2_liveName_liveObj hPidL)
        (Or.inr (Or.inr hPidRa)) fun m1 hLe01 hPre1 => ?_, fun _ _ h => h⟩
    let H1 := H.incAtN pid 1
    refine ⟨lparams, _, by
        have hm := hPre1.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm; fperm hm, ?_⟩
    dsimp only
    have hLps1 := liveLpsIn_mono_on hLe01 (heapClosed_reach H _)
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hLpsR)
      hLps
    have hLpsR1 : HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr pid) (bagAdd (v2BagOfOptPtr recTy)
          (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))))) lparams :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01 (fun _ hq => TwoZoneReach.root hq)
          lparams (heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) hLpsR))
    refine ⟨_, v2_pos_inc_step hInc hLpsNe hPre1 (v2_liveLps_liveObj hLps1).2
        (Or.inr (Or.inr hLpsR1)) fun m2 hLe12 hPre2 => ?_, fun _ _ h => h⟩
    let H2 := H1.incAtN lparams 1
    have hLe02 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))) H H2 :=
      LkHeapLeOn.trans hLe01 (hLe12.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01 (fun _ hq =>
          TwoZoneReach.root hq) p hp))
    refine ⟨lparams, _, by
        have hm := hPre2.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm; fperm hm, ?_⟩
    dsimp only
    have hInvC1 : v2HeapInv H2 (rcAdd1 (rcAdd1 Rall0 pid) lparams) := by
      have hEq : rcAdd1 (rcAdd1 Rall0 pid) lparams =
          bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr lparams) (bagAdd (v2BagOfOptPtr pid)
              (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))) := by
        funext q; simp only [Rall0, rcAdd1, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hPidNe, ite_eq_right hLpsNe]; simp only [bagSingle]
        split <;> split <;> omega
      exact hEq ▸ hPre2.2.2.2.2.2.2.2.2.1
    refine v2Obs_call1_of_has hConsNm ⟨H2, ext, Rall0, uNm, lps,
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln teC H2 ext envData td
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
          (v2RecBuildExtraMem st lv rn mC nMin tmpFv minors ti ui bu uv vv xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nIdxInit mMaj nAdd
              idxArr added rulesArr F))),
      hInvC1, hPre2.2.2.2.2.2.2.2.2.2.2.1,
      liveNameIn_mono_on hLe02 (heapClosed_reach H _)
        (heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
          hPidR) hPidL,
      liveLpsIn_mono_on hLe02 (heapClosed_reach H _)
        (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          hLpsR) hLps,
      hPre2.2.2.2.2.2.2.2.2.2.2.2, fun rlps H3 m3 hLe23 hInv3 hRlpsL hm3 => ?_⟩
    dsimp only
    have hLe03 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))) H H3 :=
      LkHeapLeOn.trans hLe02 (hLe23.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rall0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02 (fun _ hq =>
          TwoZoneReach.root hq) p hp))
    have hInv3' : v2HeapInv H3 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr rlps) (bagAdd (v2BagOfOptPtr recTy)
          (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))) := by
      by_cases hr0 : rlps = 0#64
      · rw [ite_eq_left hr0] at hInv3
        have hEq : Rall0 = bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr rlps) (bagAdd (v2BagOfOptPtr recTy)
              (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))) := by
          funext q; simp only [hr0, Rall0, v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega
        exact hEq ▸ hInv3
      · rw [ite_eq_right hr0] at hInv3
        have hEq : rcAdd1 Rall0 rlps = bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr rlps) (bagAdd (v2BagOfOptPtr recTy)
              (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))) := by
          funext q; simp only [Rall0, rcAdd1, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hr0]; simp only [bagSingle]; split <;> omega
        exact hEq ▸ hInv3
    have hPre3 := v2_cc_tcPre_of_baseStep (restBase := bagAdd (v2BagOfOptPtr recTy)
        (bagAdd (v2BagOfOptPtr ngPfx) Rbase)) hPre2 hLe23 hInv3' hm3
    refine ⟨elimLvl, _, by
        have hm := hPre3.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm; fperm hm, ?_⟩
    dsimp only
    have hEl3 : LiveLevelIn H3 elimLvl (.param uNm) :=
      liveLevelIn_mono_on hLe03 (heapClosed_reach H _)
        (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          hElR) ⟨pid, hcEl, hPidL⟩
    have hElR3 : HeapReach H3 (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr rlps) (bagAdd (v2BagOfOptPtr recTy)
          (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))))) elimLvl :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe03 (fun _ hq => TwoZoneReach.root hq)
          elimLvl (heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) hElR))
    refine ⟨_, v2_pos_inc_step hInc hcEl.1 hPre3 (v2_liveLevel_liveObj hEl3).2
        (Or.inr (Or.inr hElR3)) fun m4 hLe34 hPre4 => ?_, fun _ _ h => h⟩
    let H4 := H3.incAtN elimLvl 1
    refine ⟨lv, _, by
        have hm := hPre4.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm; fperm hm, ?_⟩
    dsimp only
    have hLe04 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))) H H4 :=
      LkHeapLeOn.trans hLe03 (hLe34.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe03 (fun _ hq =>
          TwoZoneReach.root hq) p hp))
    have hLv4 := liveLevelsIn_mono_on hLe04 (heapClosed_reach H _)
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hLvR)
      hLv
    have hLvR4 : HeapReach H4 (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfOptPtr rlps) (bagAdd (v2BagOfOptPtr recTy)
          (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))))) lv :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe04 (fun _ hq => TwoZoneReach.root hq)
          lv (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
            hLvR))
    refine ⟨_, v2_pos_inc_step hInc hLvNe hPre4 (v2_liveLevels_liveObj hLv4).2
        (Or.inr (Or.inr hLvR4)) fun m5 hLe45 hPre5 => ?_, fun _ _ h => h⟩
    let H5 := H4.incAtN lv 1
    have hLe05 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))) H H5 :=
      LkHeapLeOn.trans hLe04 (hLe45.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe04 (fun _ hq =>
          TwoZoneReach.root hq) p hp))
    refine ⟨elimLvl, _, by
        have hm := hPre5.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm; fperm hm,
      ⟨lv, _, by
        have hm := hPre5.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm; fperm hm, ?_⟩⟩
    dsimp only
    let Rcons2 := bagAdd (v2BagOfOptPtr rlps) Rall0
    have hInvC2 : v2HeapInv H5 (rcAdd1 (rcAdd1 Rcons2 elimLvl) lv) := by
      have hEq : rcAdd1 (rcAdd1 Rcons2 elimLvl) lv =
          bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr lv) (bagAdd (v2BagOfOptPtr elimLvl)
              (bagAdd (v2BagOfOptPtr rlps) (bagAdd (v2BagOfOptPtr recTy)
                (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))))) := by
        funext q; simp only [Rcons2, Rall0, rcAdd1, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hcEl.1, ite_eq_right hLvNe]; simp only [bagSingle]
        split <;> split <;> omega
      exact hEq ▸ hPre5.2.2.2.2.2.2.2.2.1
    refine v2Obs_call1_of_has hConsLvl ⟨H5, ext, Rcons2, .param uNm, lps.map LkLevel.param,
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln teC H5 ext envData td
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
          (v2RecBuildExtraMem st lv rn mC nMin tmpFv minors ti ui bu uv vv xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nIdxInit mMaj nAdd
              idxArr added rulesArr F))),
      hInvC2, hPre5.2.2.2.2.2.2.2.2.2.2.1,
      liveLevelIn_mono_on hLe05 (heapClosed_reach H _)
        (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          hElR) ⟨pid, hcEl, hPidL⟩,
      liveLevelsIn_mono_on hLe05 (heapClosed_reach H _)
        (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          hLvR) hLv,
      hPre5.2.2.2.2.2.2.2.2.2.2.2, fun rlvls H6 m6 hLe56 hInv6 hRlvlsL hm6 => ?_⟩
    dsimp only
    have hLe36 : LkHeapLeOn (HeapReach H3 (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr rlps) (bagAdd (v2BagOfOptPtr recTy)
          (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))))) H3 H6 :=
      LkHeapLeOn.trans hLe34 (LkHeapLeOn.trans
        (hLe45.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H3 _) hLe34
            (fun _ hq => TwoZoneReach.root hq) p hp))
        (hLe56.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rcons2, Rall0, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H3 _) (LkHeapLeOn.trans hLe34
            (hLe45.anti fun p' hp' => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H3 _) hLe34
                (fun _ hq => TwoZoneReach.root hq) p' hp')))
            (fun _ hq => TwoZoneReach.root hq) p hp)))
    have hLe06 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))) H H6 :=
      LkHeapLeOn.trans hLe05 (hLe56.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rcons2, Rall0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe05 (fun _ hq =>
          TwoZoneReach.root hq) p hp))
    have hLe06_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H6 :=
      hLe06.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
    have hInv6' : v2HeapInv H6 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr rlvls) (bagAdd (v2BagOfOptPtr rlps) (bagAdd (v2BagOfOptPtr recTy)
          (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))))) := by
      by_cases hr0 : rlvls = 0#64
      · rw [ite_eq_left hr0] at hInv6
        have hEq : Rcons2 = bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr rlvls) (bagAdd (v2BagOfOptPtr rlps) (bagAdd (v2BagOfOptPtr recTy)
              (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))) := by
          funext q; simp only [hr0, Rcons2, Rall0, v2BagOfOptPtr, ↓reduceIte, bagAdd,
            bagEmpty]; omega
        exact hEq ▸ hInv6
      · rw [ite_eq_right hr0] at hInv6
        have hEq : rcAdd1 Rcons2 rlvls =
          bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr rlvls) (bagAdd (v2BagOfOptPtr rlps) (bagAdd (v2BagOfOptPtr recTy)
              (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))) := by
          funext q; simp only [Rcons2, Rall0, rcAdd1, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hr0]; simp only [bagSingle]; split <;> omega
        exact hEq ▸ hInv6
    have hPre6 := v2_cc_tcPre_of_baseStep (restBase := bagAdd (v2BagOfOptPtr rlps)
        (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))) hPre5
      (hLe56.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rcons2, Rall0, rcSupp, bagAdd] at hq ⊢; omega) hp) hInv6' hm6
    exact v2Obs_declRecAfterRecTy_go hCal hSem4 hst192 hst2480 hnpLe hniLe hnMinEq hnMinLe hAddLt
      hparL htaL hminL htiL huiL hbuL huvL hvvL hxsL haddL hrulL hngB hArOk hIndNm hIndNmR
      hIc hIcR hCtors hCtorsR hPfx hRn hRnR hMc hMcR hPar hMin hRecTyNe hRecTy hKIff hLEIff
      hKeq hLEeq hHook hPre hAl hErrQ hOkQ (List.nodup_cons.mpr ⟨huNin, hSem4.1.1⟩)
      (by simp [VInductDecl.recUvars, hLEt]) hTr1 hLe06
      (by by_cases hr0 : rlps = 0#64
          · exact Or.inl hr0
          · exact Or.inr (liveLpsIn_mono_on hLe36 (heapClosed_reach H3 _) (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hr0]
              simp only [bagSingle, ↓reduceIte]; omega)) (hRlpsL hr0)))
      (by by_cases hr0 : rlvls = 0#64
          · exact Or.inl hr0
          · refine Or.inr ⟨hRlvlsL hr0, fun u hu => ?_⟩
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact Nat.zero_le _
            · exact hLvDb u hu') hPre6

public section

/-! ## 3. Master Stage-5 & Stage-6 Extraction Theorems -/

/-- **Compiled Stage-5 (`lk_v2_ind_declare_rec`) Extraction (`v2Obs_stage5_declare_rec`) —
ZERO `hSpecTriv`**: constructively steps `v2IndDeclRecAfterRecTy` → `v2IndDeclRecOnLps`
(`RulesBuildLoop` + `RulesConsLoop` when `hasLEB = true`, empty rules when `hasLEB = false`) →
`v2IndDeclRecFinish`, proving ALL 6 conjuncts of `v2Stage6DeclOk` (including `hasLEB = false →
rv.rules = [] ∧ rv.k = false`) and conjoining with `Q4` via `v2ObsEnvConj Γc`, directly matching
`UnivV2SimpleIndExtractTop.v2IndStagesObs.5`! -/
theorem v2Obs_stage5_declare_rec {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {okInd : List Nat → Prop}
    {isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool}
    {m4 : Mem 64} {Q4 : Post [i32]} {Γc : Env}
    (hCal : V2IndObsStage5Callees env lkenv rt pool lps lkIt params indices resLvl vCtors
      isKB hasLEB Γc)
    (hSt4 : V2IndObsSt4 env lkenv rt pool st lps lkIt params indices resLvl vCtors okInd
      isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m4)
    (hQ4 : Γc "lk_v2_ind_declare_rec" [i64] [i32] (st, ()) m4 Q4 (fun _ _ _ _ => False)) :
    Γc "lk_v2_ind_declare_rec" [i64] [i32] (st, ()) m4
      (fun r m5 => Q4 r m5 ∧ (r.1 = 0#32 →
        V2IndObsSt5 env lkenv rt pool st lps lkIt params indices resLvl vCtors okInd
          isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m5))
      (fun _ _ _ _ => False) := by
  have hCal' := hCal
  rcases hCal' with ⟨hCal4, hSpec, _, _, _, _, _, _, _, hPass5ac⟩
  have hConj : v2ObsEnvConj Γc := v2ObsEnvAll_to_conj hCal4.1 hCal4.2.1
  refine hConj hQ4 (hSpec (st, ()) m4 _ _ (hPass5ac hSt4 (fun rc _ hrc h0 => absurd h0 hrc)
    fun lkenv4 envRaw stRaw lh ln ngPfx ngC nparams indName ic nindices lv rn mC nMin tmpFv
      lparams origTy ctors elimLvl nIdxInit mMaj nAdd recTy teC isK' hasLE'
      par ta minors ti ui bu uv vv xs idxArr added rulesArr lctxN
      HC extC envDataC tdC Rbase pfxNm recTyE mCFid F mC_mem
      hSem4 hst192 hst2480 hnpLe _ hniLe _ hnMinEq hnMinLe hAddLt
      hparL htaL hminL htiL huiL hbuL huvL hvvL hxsL _ haddL hrulL hngB hArOk
      hLps hLpsR hIndNm hIndNmR hIc hIcR hCtors hCtorsR hPfx _ hRn hRnR hLvNe hLv hLvR
      hMc hMcR hPar hMin hRecTyNe hRecTy hElim hKIff hLEIff hKeq hLEeq hHook hPreC hAlC =>
    v2Obs_declRecAfterRecTy_walk hCal hSem4 hst192 hst2480 hnpLe hniLe hnMinEq hnMinLe hAddLt
      hparL htaL hminL htiL huiL hbuL huvL hvvL hxsL haddL hrulL hngB hArOk
      hLps hLpsR hIndNm hIndNmR hIc hIcR hCtors hCtorsR hPfx hRn hRnR hLvNe hLv hLvR
      hMc hMcR hPar hMin hRecTyNe hRecTy hElim hKIff hLEIff hKeq hLEeq hHook hPreC hAlC
      (fun rc _ hrc h0 => absurd h0 hrc) (fun lkenv5 _ hOk _ => ⟨lkenv5, hOk⟩)))

/-- **Compiled Stage-6 (`lk_v2_ind_check_rec`) Extraction (`v2Obs_stage6_check_rec`)**:
`lk_v2_ind_check_rec` is read-only on `env`, so `V2IndObsSt5` carries `∃ lkenv', v2Stage6DeclOk`
directly into `UnivV2SimpleIndExtractTop.v2IndStagesObs.6` via `v2ObsEnvPostMono`! -/
theorem v2Obs_stage6_check_rec {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {okInd : List Nat → Prop}
    {isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool}
    {m5 : Mem 64} {Q5 : Post [i32]} {Γc : Env}
    (hMono : v2ObsEnvPostMono Γc)
    (hSt5 : V2IndObsSt5 env lkenv rt pool st lps lkIt params indices resLvl vCtors okInd
      isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m5)
    (hQ5 : Γc "lk_v2_ind_check_rec" [i64] [i32] (st, ()) m5 Q5 (fun _ _ _ _ => False)) :
    Γc "lk_v2_ind_check_rec" [i64] [i32] (st, ()) m5
      (fun r m6 => Q5 r m6 ∧ (r.1 = 0#32 →
        ∃ lkenv' : LkEnv,
          v2Stage6DeclOk env lkenv lkenv' lps lkIt params indices resLvl vCtors hasLEB isKB))
      (fun _ _ _ _ => False) :=
  hMono "lk_v2_ind_check_rec" [i64] [i32] (st, ()) m5 Q5 _ (fun _ _ _ _ => False)
    (fun _ _ hq => ⟨hq, fun _ => hSt5⟩) hQ5

end

#assert_std3 v2Obs_stage5_declare_rec
#assert_std3 v2Obs_stage6_check_rec

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage56
