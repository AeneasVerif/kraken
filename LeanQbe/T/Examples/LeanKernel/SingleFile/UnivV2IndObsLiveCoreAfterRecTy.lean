/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCorePass5d
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalClosePass5Rule
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseBuildMinor
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs LiveCore — Compiled Stage-5 `v2IndDeclRecAfterRecTy` Closure
  (`SingleFile/UnivV2IndObsLiveCoreAfterRecTy`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

- `v2LiveCore_declRecAfterRecTy_of_canon`: walks `v2IndDeclRecAfterRecTy` directly on
  `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` into `v2LiveCore_declRecOnLps_of_canon`,
  threading `V2LiveCoreEnvAt rt st lkenv5 m5` all the way out of Pass 5d!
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
    throwError "SingleFile.UnivV2IndObsLiveCoreAfterRecTy leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreAfterRecTy

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open Spec
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn liveLevelsIn_mono_on)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSoundRec
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase
open UnivV2SimpleIndSafeChecks1 UnivV2SimpleIndSafeCheckCtorsBase UnivV2SimpleIndSafeRecBase
open UnivV2SimpleIndExtractTop
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1
open UnivV2IndObsStage3Base UnivV2IndObsStage3Walk UnivV2IndObsStage3TeleBase
open UnivV2IndObsStage4 UnivV2IndObsStage5Base
open UnivV2IndObsFinalClosePass5Rule UnivV2IndObsFinalCloseBuildMinor
open UnivV2IndObsFieldBridgeBase (v2ObsEnvSlotsMatch v2Obs_envSlotsMatch_mono)
open UnivV2IndObsWireBase (v2ObsEnvMetaMatch)
open UnivV2IndObsLiveCorePass5d
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

private theorem lc5ar_inv_opt_add {H : LkHeapMap} {R R' : Bag} {p : BitVec 64}
    (hInv : v2HeapInv H (if p = 0#64 then R else rcAdd1 R p))
    (hEq : ∀ q, R' q = bagAdd (v2BagOfOptPtr p) R q) : v2HeapInv H R' := by
  have hB : (if p = 0#64 then R else rcAdd1 R p) = R' := by
    funext q; rw [hEq q]; by_cases hp : p = 0#64
    · rw [ite_eq_left hp, hp]; simp only [v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega
    · rw [ite_eq_right hp]; simp only [rcAdd1, v2BagOfOptPtr, ite_eq_right hp, bagAdd, bagSingle]
      split <;> omega
  exact hB ▸ hInv

/-! ## 2. Public Zero-`hFieldBr` Pass-5c & Pass-5d Lifts on Real `sfV2IndCanonPreEnv` -/

public section

/-- Compiled Pass-5d (`v2IndDeclRecAfterRecTy`) discharge directly on real
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` threading `V2LiveCoreEnvAt rt st lkenv5 m5`! -/
theorem v2LiveCore_declRecAfterRecTy_of_canon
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
      lparams origTy ctors elimLvl nIdxInit mMaj nAdd recTy : BitVec 64}
    {teC isK' hasLE' : BitVec 32}
    {par ta minors ti ui bu uv vv xs idxArr added rulesArr lctxN : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {Rbase : Bag} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {pfxNm mCFid : LkName} {recTyE : LkExpr}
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
    (hSlot : v2ObsEnvSlotsMatch H envData lkenv4)
    (hMeta : v2ObsEnvMetaMatch envData lkenv4)
    (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m')
    (hOkQ : ∀ (lkenv5 : LkEnv) (m' : Mem 64),
      v2Stage6DeclOk env lkenv lkenv5 lps lkIt params indices resLvl vCtors hasLEB isKB →
      V2LiveCoreEnvAt rt st lkenv5 m' →
      Q (0#32, ()) m') :
    v2IndDeclRecAfterRecTy (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      st rt Q recTy m := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hBase := v2Obs_pass5Callees_noFields_of_canon (env := env) (lkenv := lkenv) (rt := rt)
    (pool := pool) (lps := lps) (lkIt := lkIt) (params := params) (indices := indices)
    (resLvl := resLvl) (vCtors := []) (isKB := isKB) (hasLEB := hasLEB)
    deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA (fun _ h => nomatch h)
  rcases hBase with ⟨hCal4, _, hConsLvl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases hCal4 with ⟨_, _, _, _, hInc, _, hIsSc, hTag, hGet, _, _, _, hConsNm, _, _, _, _, _, _,
    _, _, _⟩
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)
  let Rall0 := bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
    (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))
  have hLpsNe : lparams ≠ 0#64 := (v2_liveLps_liveObj hLps).1
  have hLvDb : ∀ u ∈ lps.map LkLevel.param, u.DepthBounded := fun u hu => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu; exact Nat.zero_le _
  have goLps : ∀ {lpsR : List LkName} {H' : LkHeapMap} {rlps rlvls : BitVec 64} {m' : Mem 64},
      lpsR.Nodup →
      (let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
       let vd : VInductDecl :=
         { uvars := lps.length, params := params, types := [vIt], level := resLvl
         , largeElim := hasLEB, isK := isKB }
       vd.recUvars = lpsR.length) →
      (let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
       let vd : VInductDecl :=
         { uvars := lps.length, params := params, types := [vIt], level := resLvl
         , largeElim := hasLEB, isK := isKB }
       TrExprS (vd.addIndTypes env) lkenv4 lpsR .empty recTyE (vd.recTypeExpr 0 vIt)) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))) H H' →
      (rlps = 0#64 ∨ LiveLpsIn H' rlps lpsR) →
      (rlvls = 0#64 ∨ (LiveLevelsIn H' rlvls (lpsR.map LkLevel.param) ∧
        ∀ u ∈ lpsR.map LkLevel.param, u.DepthBounded)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln teC H' ext envData td lctxN
        (bagAdd (v2BagOfOptPtr rlvls) (bagAdd (v2BagOfOptPtr rlps)
          (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
          (v2RecBuildExtraMem st lv rn mC nMin tmpFv minors ti ui bu uv vv xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nIdxInit mMaj nAdd
              idxArr added rulesArr F))) m' →
      v2IndDeclRecOnLps (Γc) st rt recTy Q rlps rlvls m' := by
    intro lpsR H' rlps rlvls m' hNdR hUvarsR hTrR hLe0' hRLps hRLvls hPre'
    have hLeK : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H' :=
      hLe0'.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
    have hAl' := v2Obs_al_of_tcPre hPre hPre'
      (hLe0'.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hAl
    have hSlot' : v2ObsEnvSlotsMatch H' envData lkenv4 :=
      v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr recTy)
        (bagAdd (v2BagOfOptPtr ngPfx) Rbase))) hPre.2.2.2.1 hPre'.2.2.2.2.2.2.2.2.1.1.1
        hLe0' hSlot
    exact v2LiveCore_declRecOnLps_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
      hSem4 hst192 hst2480 hnpLe hniLe hnMinEq hnMinLe hAddLt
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
      hRLps hRLvls hPre' hAl' hSlot' hMeta hErrQ hOkQ
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
  unfold v2IndDeclRecAfterRecTy
  refine ⟨elimLvl, _, by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
        v2RecFullExtraMem at hm0; fperm hm0, ?_⟩
  dsimp only
  rcases hElim with ⟨hLEf, rfl, _, hTr0⟩ | ⟨hLEt, uNm, huNin, hElP, hElR, hTr1⟩
  · refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc m1 => sc = 1#32 ∧ m1 = m) hIsSc
      (by dsimp only [lkIsScalarSpec, show isTaggedScalar 1#64 = true by decide, ↓reduceIte]
          exact ⟨rfl, rfl⟩)) fun sc m1 ⟨hsc, hm1⟩ => ?_
    cases hsc; cases hm1; rw [ite_eq_left (by decide)]
    refine ⟨lparams, _, by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm0; fperm hm0, ?_⟩
    dsimp only
    have hLpsRa : HeapReach H (rcSupp Rall0) lparams :=
      heapReach_mono_roots (fun q hq => by simp only [Rall0, rcSupp, bagAdd] at hq ⊢; omega) hLpsR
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
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hLvR) hLv
    have hLvR1 : HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr lparams) (bagAdd (v2BagOfOptPtr recTy)
          (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))))) lv :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01 (fun _ hq => TwoZoneReach.root hq)
          lv (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hLvR))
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
    exact goLps hSem4.1.1 (by simp [VInductDecl.recUvars, hLEf]) hTr0 hLe02
      (Or.inr (liveLpsIn_mono_on hLe02_k (heapClosed_reach H _) hLpsR hLps))
      (Or.inr ⟨liveLevelsIn_mono_on hLe02_k (heapClosed_reach H _) hLvR hLv, hLvDb⟩) hPre2
  · rcases hElP with ⟨pid, hcEl, hPidL⟩
    have hLh0 : LkLiveHeapInv rt H m :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hm0 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        _) m) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc m1 => sc = 0#32 ∧ m1 = m) hIsSc
      (by dsimp only [lkIsScalarSpec]; rw [hcEl.2.1]; exact ⟨rfl, rfl⟩)) fun sc m1 ⟨hsc, hm1⟩ => ?_
    cases hsc; cases hm1; rw [ite_eq_right (by decide)]
    refine ⟨elimLvl, _, by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm0; fperm hm0, ?_⟩
    dsimp only
    obtain ⟨hdr, _, htag, _, _, hmHdr⟩ := liveCtor_sep hLh0 hcEl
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
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hLpsR) hLps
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
          (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))) :=
      lc5ar_inv_opt_add hInv3 fun q => by simp only [Rall0, bagAdd]; omega
    have hPre3 := v2_cc_tcPre_of_baseStep (restBase := bagAdd (v2BagOfOptPtr recTy)
        (bagAdd (v2BagOfOptPtr ngPfx) Rbase)) hPre2 hLe23 hInv3' hm3
    refine ⟨elimLvl, _, by
        have hm := hPre3.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm; fperm hm, ?_⟩
    dsimp only
    have hEl3 : LiveLevelIn H3 elimLvl (.param uNm) :=
      liveLevelIn_mono_on hLe03 (heapClosed_reach H _)
        (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hElR)
        ⟨pid, hcEl, hPidL⟩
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
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hLvR) hLv
    have hLvR4 : HeapReach H4 (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfOptPtr rlps) (bagAdd (v2BagOfOptPtr recTy)
          (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))))) lv :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe04 (fun _ hq => TwoZoneReach.root hq)
          lv (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hLvR))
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
        (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hElR)
        ⟨pid, hcEl, hPidL⟩,
      liveLevelsIn_mono_on hLe05 (heapClosed_reach H _)
        (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hLvR)
        hLv,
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
    have hInv6' : v2HeapInv H6 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr rlvls) (bagAdd (v2BagOfOptPtr rlps) (bagAdd (v2BagOfOptPtr recTy)
          (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))))) :=
      lc5ar_inv_opt_add hInv6 fun q => by simp only [Rcons2, Rall0, bagAdd]; omega
    have hPre6 := v2_cc_tcPre_of_baseStep (restBase := bagAdd (v2BagOfOptPtr rlps)
        (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))) hPre5
      (hLe56.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rcons2, Rall0, rcSupp, bagAdd] at hq ⊢; omega) hp) hInv6' hm6
    exact goLps (List.nodup_cons.mpr ⟨huNin, hSem4.1.1⟩) (by simp [VInductDecl.recUvars, hLEt])
      hTr1 hLe06
      (if hr0 : rlps = 0#64 then Or.inl hr0 else
        Or.inr (liveLpsIn_mono_on hLe36 (heapClosed_reach H3 _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hr0]
          simp only [bagSingle, ↓reduceIte]; omega)) (hRlpsL hr0)))
      (if hr0 : rlvls = 0#64 then Or.inl hr0 else
        Or.inr ⟨hRlvlsL hr0, fun u hu =>
          (List.mem_cons.mp hu).elim (fun h => h ▸ Nat.zero_le _) (hLvDb u)⟩) hPre6

end

#assert_std3 v2LiveCore_declRecAfterRecTy_of_canon

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreAfterRecTy
