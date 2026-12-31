/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcStage3c
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreStage3Qi
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage4
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseSafe
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseInd
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Full `0`-TC-Hyp Closure — Shard 3Loop: `0`-TC-Hyp Stage-3 Constructor Loop
  (`SingleFile/UnivV2IndObsFull0TcStage3Loop`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `set_option framecalc.check true`, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`f0_leOn_s3`, `f0_leOn_incAtN`, & `f0_checkCtors_end`:**
   heap-monotonicity / refcount helpers and the Stage-3 constructor-loop epilogue restoring the
   environment and delivering `v2Stage3CheckOkCastB`, `V2IndObsWireSt3`, and `v2ObsEnvMetaMatch`.
2. **`f0_ctorOnFresh_walk` & `f0_checkCtors_loop` (`0` TC hyps!):**
   walks each fresh constructor and the full outer constructor loop directly on real compiled
   `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` with **ZERO** TC wrapper hypotheses,
   **ZERO** `v2IndSemS3Stage3Only`, and **ZERO** `v2ObsTcWhnfReady`.
   (The master Stage-3 entry point `v2IndFull0Tc_stage3_check_ctors_castB` lives in
   `UnivV2IndObsFull0TcStage3`.)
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
    throwError "SingleFile.UnivV2IndObsFull0TcStage3Loop leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcStage3Loop

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open TypeChecker.EngineWpState
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpBase (SfFVarStore)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn liveLevelsIn_mono_on)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcFullCicBase (LkExprLevelsBound lkExprLC lkExprLC_of_live_data_zero)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundCtors
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeTcAdapters
open UnivV2SimpleIndSafeChecks1 UnivV2SimpleIndSafeCheckCtorsBase
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage3Base
open UnivV2IndObsStage3Walk UnivV2IndObsStage3TeleBase UnivV2IndObsStage3Main
open UnivV2IndObsCalleesCloseSafe UnivV2IndObsCalleesCloseEnv UnivV2SoundStepLeafCloseInd
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnfCore
open UnivV2IndObsFieldBridgeClean (v2ObsCtorFieldsClean)
open UnivV2IndObsStage13SemProps (v2Obs_okInd1)
open UnivV2IndObsWireBase UnivV2IndObsWireTcVer
open UnivV2IndObsWireStage3a (v2ObsWire_array64_dom_eq v2ObsWire_isPosField_of_wfCastB)
open UnivV2IndObsLiveCoreStage3Qi (v2LiveCore_envErase_qiBit_of_canon)
open UnivV2TcTriadCloseInv (tcBound8Expr)
open UnivV2Tc4DischargeMeta (tc_bound8Expr_noLitProjMData)
open UnivV2Tc4DischargeInv (v2TcFVarStoreWf)
open UnivV2Tc4Part2Meta (v2FvStSort7 v2Sort6Bound_of_tcBound8)
open UnivV2IndObsTcEngCore
open UnivV2IndObsTcEngStage3TdOk (v2IndTcEngS3LctxOk)
open UnivV2IndObsFull0TcPlan
open UnivV2IndObsFull0TcWrappers
open UnivV2IndObsFull0TcPosBase
open UnivV2IndObsFull0TcStage3a
open UnivV2IndObsFull0TcStage3b (f0_s3PlanFieldLoop_le)
open UnivV2IndObsFull0TcStage3c
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Pure Helpers & Epilogue `f0_checkCtors_end` -/

public theorem f0_leOn_s3 {H1 H2 H3 : LkHeapMap} {R1 R2 R3 : Bag}
    (h12 : LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2)
    (h23 : LkHeapLeOn (HeapReach H2 (rcSupp R2)) H2 H3)
    (hSub1 : ∀ q, R3 q ≤ R1 q) (hSub2 : ∀ q, R3 q ≤ R2 q) :
    LkHeapLeOn (HeapReach H1 (rcSupp R3)) H1 H3 :=
  LkHeapLeOn.trans
    (h12.anti fun _ => heapReach_mono_roots fun q hq => by
      have := hSub1 q; simp only [rcSupp] at hq ⊢; omega)
    (h23.anti fun p hp => heapReach_mono_roots
      (fun q hq => by have := hSub2 q; simp only [rcSupp] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H1 _)
        (h12.anti fun _ => heapReach_mono_roots fun q hq => by
          have := hSub1 q; simp only [rcSupp] at hq ⊢; omega)
        (fun _ hq => TwoZoneReach.root hq) p hp))

public theorem f0_leOn_incAtN {S : BitVec 64 → Prop} {H : LkHeapMap} {px : BitVec 64} :
    LkHeapLeOn S H (H.incAtN px 1) := fun q o _ hq => by
  unfold LkHeapMap.incAtN
  cases hpx : H px with
  | none => exact ⟨o, hq, rfl, rfl, rfl, rfl⟩
  | some op =>
    by_cases hqp : q = px
    · subst hqp; rw [hq] at hpx; cases hpx
      have hf : (lkIncRcN o.hdr 1).tag = o.hdr.tag ∧
          (lkIncRcN o.hdr 1).other = o.hdr.other ∧ (lkIncRcN o.hdr 1).csSz = o.hdr.csSz := by
        unfold lkIncRcN; split
        · exact ⟨rfl, rfl, rfl⟩
        · split
          · split <;> exact ⟨rfl, rfl, rfl⟩
          · split
            · exact ⟨rfl, rfl, rfl⟩
            · split <;> exact ⟨rfl, rfl, rfl⟩
      exact ⟨{ hdr := lkIncRcN o.hdr 1, cap := o.cap, pay := o.pay },
        by simp [LkHeapMap.insert], rfl, hf.1, hf.2.1, hf.2.2⟩
    · exact ⟨o, by unfold LkHeapMap.insert; simp [hqp, hq], rfl, rfl, rfl, rfl⟩

/-- Epilogue `v2IndCheckCtorsEnd`: erases temporary `axInfo` via
`v2LiveCore_envErase_qiBit_of_canon` and assembles
`v2Stage3CheckOkCastB ∧ V2IndObsWireSt3 ∧ metaMatch` on `rc = 0#32`! -/
private theorem f0_checkCtors_end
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
    {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx ngIdx
      lh ln ic nindices lv rl rn elimLvl : BitVec 64}
    {isNz isImp isK hasPrj hasEta hasLE isRec te rc : BitVec 32}
    {par ta seen added idx0 min0 lctxN : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel}
    {isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hIndAbs : lkenv.find? lkIt.name = none)
    (hMetaBase : v2ObsEnvMetaMatch ed lkenv)
    (hCleanIt : v2ObsCtorFieldsClean lkenv lkIt = true)
    (hNonLit :
      lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
      lkNameToVName lkIt.name ≠ vNameChar ∧ lkNameToVName lkIt.name ≠ vNameListNil ∧
      lkNameToVName lkIt.name ≠ vNameListCons ∧ lkNameToVName lkIt.name ≠ vNameCharOfNat ∧
      lkNameToVName lkIt.name ≠ vNameStringOfList)
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
        (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
          (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))) indName)
    (hAl : V2IndObsEnvTableAligned m ed
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hSlot : v2ObsEnvSlotsMatch H ed
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hCd : v2ObsLctxAllCdecl H lctxN)
    (hVer : rc = 0#32 → ∃ (v_td : BitVec 64) (d : Nat), d ≤ 2 ∧
      ed.ver = v_td + BitVec.ofNat 64 d ∧ td.envVer = lkTcEnvVerTag envRaw v_td)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr elimLvl)
        (bagAdd (v2BagOfArrPrefix nparams.toNat par)
          (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
            (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest)))))))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 96#64) lv ⋆ cell64 (st + 120#64) elimLvl ⋆
           cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 144#64) isK ⋆
           cell (t := i32) (st + 152#64) hasEta ⋆ cell (t := i32) (st + 160#64) isRec ⋆
           cell64 (st + 208#64) nparams ⋆
           cell64 (st + 224#64) 0#64 ⋆ cell64 (st + 232#64) 0#64 ⋆
           cell64 (st + 240#64) 0#64 ⋆ cell64 (st + 248#64) 0#64 ⋆
           cell64 (st + 256#64) 0#64 ⋆ cell64 (st + 264#64) 0#64 ⋆
           array64 (st + 400#64) idx0 ⋆ array64 (st + 528#64) min0 ⋆
           array64 (st + 1040#64) added ⋆ v2ObsRecScratchMem st F))) m)
    (hOnOk : rc = 0#32 →
      ∀ (H3 : LkHeapMap) (ed3 : LkDecodeEnvData) (m3 : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr elimLvl)
            (bagAdd (v2BagOfArrPrefix nparams.toNat par)
              (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
                (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))))) H H3 →
        v2IndTcPre st rt pool envRaw stRaw lh ln te H3 ext ed3 td lctxN
          (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr elimLvl)
            (bagAdd (v2BagOfArrPrefix nparams.toNat par)
              (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
                (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest)))))))
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
            (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen
              (cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
               cell64 (st + 96#64) lv ⋆ cell64 (st + 120#64) elimLvl ⋆
               cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 144#64) isK ⋆
               cell (t := i32) (st + 152#64) hasEta ⋆ cell (t := i32) (st + 160#64) isRec ⋆
               cell64 (st + 208#64) nparams ⋆
               cell64 (st + 224#64) 0#64 ⋆ cell64 (st + 232#64) 0#64 ⋆
               cell64 (st + 240#64) 0#64 ⋆ cell64 (st + 248#64) 0#64 ⋆
               cell64 (st + 256#64) 0#64 ⋆ cell64 (st + 264#64) 0#64 ⋆
               array64 (st + 400#64) idx0 ⋆ array64 (st + 528#64) min0 ⋆
               array64 (st + 1040#64) added ⋆ v2ObsRecScratchMem st F))) m3 →
        V2IndObsEnvTableAligned m3 ed3 lkenv →
        ∃ vCtors : List VInductCtor,
          v2Stage3CheckOkCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps
            lkIt params indices resLvl vCtors (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB
            hasLEB ∧
          V2IndObsSt3 env lkenv rt pool st lps lkIt params indices resLvl vCtors
            (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m3) :
    v2IndCheckCtorsEnd (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt
      (fun r m3 => r.1 = 0#32 →
        (∃ vCtors : List VInductCtor,
          v2Stage3CheckOkCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps
            lkIt params indices resLvl vCtors (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB
            hasLEB ∧
          V2IndObsWireSt3 env lkenv rt pool st lps lkIt params indices resLvl vCtors
            (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m3) ∧
        (∀ envRaw' H3' ext3' ed3' R_c R_e,
          (cell64 (st + 16#64) envRaw' ⋆ R_c) m3 → sfSafeEnvInv (H3', ext3') envRaw' ed3' →
          (ed3'.mem (H3', ext3') envRaw' ⋆ R_e) m3 → v2ObsEnvMetaMatch ed3' lkenv))
      rc m := by
  let Rrest := bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
    (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
      (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest)))))
  let Rown := bagAdd (v2BagOfOptPtr ngPfx) Rrest
  let RnonE := bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) Rown)
  let Ftail := cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
    cell64 (st + 96#64) lv ⋆ cell64 (st + 120#64) elimLvl ⋆
    cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 144#64) isK ⋆
    cell (t := i32) (st + 152#64) hasEta ⋆ cell (t := i32) (st + 160#64) isRec ⋆
    cell64 (st + 208#64) nparams ⋆ cell64 (st + 224#64) 0#64 ⋆ cell64 (st + 232#64) 0#64 ⋆
    cell64 (st + 240#64) 0#64 ⋆ cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 256#64) 0#64 ⋆
    cell64 (st + 264#64) 0#64 ⋆ array64 (st + 400#64) idx0 ⋆ array64 (st + 528#64) min0 ⋆
    array64 (st + 1040#64) added ⋆ v2ObsRecScratchMem st F
  let Fext := v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
    (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen Ftail)
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
  unfold v2IndCheckCtorsEnd
  refine ⟨pool, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0,
    ⟨envRaw, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0,
      ⟨indName, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0,
        ?_⟩⟩⟩
  dsimp only
  have hInvS : v2HeapInv H (bagAdd ed.bag RnonE) := by
    have hB : bagAdd ed.bag RnonE = bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        Rown)) := by funext q; simp only [RnonE, Rown, Rrest, bagAdd]; omega
    exact hB ▸ hPre.2.2.2.2.2.2.2.2.1
  let Fer := td.mem (H, ext) stRaw rt pool envRaw ⋆ v2IndTcOuterMem st rt pool envRaw stRaw lh ln
    te Fext
  have hFrE : LkExtFramed ext (ed.mem (H, ext) envRaw ⋆ Fer) := fun q c hq mx hmx =>
    hPre.2.2.2.2.2.2.2.2.2.2.1 q c hq mx (by unfold v2IndTcSliceMem; dsimp only [Fer] at hmx
                                             fperm hmx)
  have hmE : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed.mem (H, ext) envRaw ⋆ Fer) m := by
    unfold v2IndTcSliceMem at hm0; dsimp only [Fer]; fperm hm0
  have hIndR' : HeapReach H (rcSupp RnonE) indName :=
    heapReach_mono_roots (fun q hq => by
      simp only [RnonE, Rown, Rrest, rcSupp, bagAdd] at hq ⊢; omega) hIndNmR
  obtain ⟨Qer, hQer, hker⟩ := v2LiveCore_envErase_qiBit_of_canon deps api hL2Sub ro hL1Le hB128
    hL1Wf hSemM hSemA (ci := .axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩) rfl hIndAbs hPre.2.2.2.1
    hPre.2.2.2.2.2.1 hIndNm hIndR' hInvS hFrE hmE hAl hSlot
  refine ⟨Qer, hQer, fun r m3 hq hrc0 => ?_⟩
  obtain ⟨H3, ed3, hLe3, hEs3, hVer3, hEnv3, hAr3, hInv3, hFr3, hm3, hAl3, hSlot3, hQi3, hTl3⟩ :=
    hker r m3 hq
  have hWf3 := hInv3.1.1
  have hLhR : lh ≠ 1#64 → HeapReach H (rcSupp RnonE) lh :=
    pl_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 fun q hq => by simp only [RnonE, bagAdd]; omega
  have hLc3 : LiveLctxChainMemSafe H3 lctxN lh := by
    cases hPre.2.2.2.2.2.2.2.1 with
    | nil => exact .nil
    | cons hnin hc hent htl =>
      exact liveLctxChainMemSafe_mono_on hLe3 (heapClosed_reach H _)
        (hLhR fun h1 => by rw [h1] at hc; exact absurd hc.2.1 (by decide)) (.cons hnin hc hent htl)
  have hSp3 : v2ExtFramedSplit ext 0#64 stRaw envRaw ed3 td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh ln te Fext) := fun q c hq => by
    rcases hPre.2.2.2.2.2.2.2.2.2.1 q c hq with h | h | h | ⟨h0, rfl⟩ | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hEs3.symm ▸ h0, hEs3.symm⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hm3' : (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H3 ext ed3 td Fext) m3 := by
    have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H) (HB := H3))
      (by dsimp only [Fer] at hm3; fperm hm3 : (td.mem (H, ext) stRaw rt pool envRaw ⋆ _) m3)
    unfold v2IndTcSliceMem; fperm h1
  have hInv3' : v2HeapInv H3 (bagAdd td.bag (bagAdd ed3.bag (bagAdd (v2BagOfOptPtr lh) Rown))) := by
    have hB : bagAdd td.bag (bagAdd ed3.bag (bagAdd (v2BagOfOptPtr lh) Rown)) =
        bagAdd ed3.bag RnonE := by funext q; simp only [RnonE, Rown, Rrest, bagAdd]; omega
    exact hB ▸ hInv3
  have hPre3 : v2IndTcPre st rt pool envRaw stRaw lh ln te H3 ext ed3 td lctxN Rown Fext m3 :=
    ⟨hPre.1, hPre.2.1, hPre.2.2.1, hEnv3,
     sfSafeTcInv_preserve (KeepRaw := fun _ => True) hPre.2.2.2.2.1
       (lkDecodePreservesOn_of_heapLeOn
         (hLe3.anti fun _ => heapReach_mono_roots fun q hq => by
           simp only [RnonE, rcSupp, bagAdd] at hq ⊢; omega) (fun _ _ _ h => h)),
     hAr3, hPre.2.2.2.2.2.2.1, hLc3, hInv3', hSp3,
     fun q c hq mx hmx => v2ExtFramed_of_split (H := H3) (rt := rt) (pool := pool) hSp3 q c hq mx
       (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm3'⟩
  obtain ⟨vCtors, h3Cast, hSt3⟩ := hOnOk hrc0 H3 ed3 m3 hLe3 hPre3 hAl3
  have hLh3 : LkLiveHeapInv rt H3 m3 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm3') hInv3'.1.2.2.2.2.2.1
  have hCd3 := v2Obs_lctxAllCdecl_mono hLe3 hPre.2.2.2.2.2.2.2.1 hLhR hCd
  have hmEd3 : (ed3.mem (H3, ext) envRaw ⋆
      (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆ td.mem (H3, ext) stRaw rt pool envRaw ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh ln te Fext)) m3 := by
    unfold v2IndTcSliceMem at hm3'; fperm hm3'
  have hmTd3 : (td.mem (H3, ext) stRaw rt pool envRaw ⋆
      (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆ ed3.mem (H3, ext) envRaw ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh ln te Fext)) m3 := by
    unfold v2IndTcSliceMem at hm3'; fperm hm3'
  obtain ⟨v_td, d, hdLe, hEdVer, hTdVer⟩ := hVer hrc0
  have hCells3 : (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 168#64) lh ⋆
      cell64 (st + 4912#64) stRaw ⋆
      (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆ td.mem (H3, ext) stRaw rt pool envRaw ⋆
       ed3.mem (H3, ext) envRaw ⋆ cell64 st rt ⋆ cell (t := i32) (st + 164#64) te ⋆
       cell64 (st + 168#64 + 8#64) ln ⋆ cell64 (st + 168#64 + 16#64) pool ⋆
       cell64 (st + 4912#64 + 8#64) 0#64 ⋆ cell64 (st + 4912#64 + 16#64) 64#64 ⋆
       cell64 (st + 4912#64 + 24#64) 128#64 ⋆ cell (t := i32) (st + 4912#64 + 32#64) 0#32 ⋆
       cell (t := i32) (st + 4912#64 + 36#64) 0#32 ⋆ Fext)) m3 := by
    unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem sfCtxMem at hm3'; fperm hm3'
  refine ⟨⟨vCtors, h3Cast, hSt3, hCleanIt, hNonLit.1, hNonLit.2.1, hNonLit.2.2.2.2.2.2,
    fun vC hvC k hk => by
      have hWfb := (h3Cast.2.2.2.2.2.2.2.2.2.1 (List.replicate lps.length 1)
        List.length_replicate rfl vC hvC).1
      simpa only [UnivV2IndObsDischargeL1.v2Obs_singleVd, Nat.zero_add] using
        v2ObsWire_isPosField_of_wfCastB hWfb k hk,
    fun envRaw' stRaw' lh' H' ext' ed' td' lctxN' R_c R_e R_t hCells hLh' hEnv' hLc' hEd' hTd' => by
      have hEqEnv : envRaw' = envRaw := Option.some.inj
        ((loadVal_cell64 (by fperm hCells)).symm.trans (loadVal_cell64 (by fperm hCells3)))
      have hEqLh : lh' = lh := Option.some.inj
        ((loadVal_cell64 (by fperm hCells)).symm.trans (loadVal_cell64 (by fperm hCells3)))
      have hEqSt : stRaw' = stRaw := Option.some.inj
        ((loadVal_cell64 (by fperm hCells)).symm.trans (loadVal_cell64 (by fperm hCells3)))
      subst envRaw'; subst lh'; subst stRaw'
      have hEdEq := v2ObsWire_mem_envData_eq hEnv3 hEnv' hmEd3 hEd'
      have hTdEq := v2ObsWire_mem_tdEnvVer_eq hmTd3 hTd'
      refine ⟨v2ObsWire_mem_envSlotsMatch_transfer hLh3 hLh' hEnv3 hEnv' hmEd3 hEd' hSlot3,
        (v2ObsWire_mem_lctxAllCdecl_transfer hLh3 hLh' hLc3 hLc' hCd3).2,
        v_td, d + 1, by omega, by omega, ?_, by rw [← hTdEq]; exact hTdVer⟩
      rw [← hEdEq.2.2.1, hVer3, hEdVer, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]⟩,
    fun envRaw' H' ext' ed' R_c R_e hCell hEnv' hEd' => by
      have hEqEnv : envRaw' = envRaw := Option.some.inj ((loadVal_cell64 hCell).symm.trans
        (loadVal_cell64 (by fperm hCells3)))
      subst envRaw'
      have ⟨hQiEq, hTlEq⟩ := v2ObsWire_mem_envMeta_eq hEnv3 hEnv' hmEd3 hEd'
      exact ⟨by rw [← hQiEq, hQi3]; exact hMetaBase.1, by rw [← hTlEq, hTl3]; exact hMetaBase.2⟩⟩

/-! ## 2. Single Fresh-Constructor Walk (`f0_ctorOnFresh_walk`) -/

private theorem f0_ctorOnFresh_seen_update
    {st rt pool envRaw stRaw sh sn lparams nparams indName origTy ctors ic ngPfx ngIdx nindices
      rl rn seen_n cnm : BitVec 64} {te isImp hasPrj hasLE : BitVec 32}
    {par ta seen lctxN : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {rest : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {P : Mem 64 → Prop}
    (hseenL : seen.length = 64) (hsnLt : seen_n.toNat < 64)
    (hPre : v2IndTcPre st rt pool envRaw stRaw sh sn te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) rest)
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m)
    (hCont : ∀ m1, v2IndTcPre st rt pool envRaw stRaw sh sn te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) rest)
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE
          (seen.set seen_n.toNat cnm) F)) m1 → P m1) :
    v2Wr64 (st + 1584#64 + seen_n * 8#64) cnm P m := by
  have hAddr : st + 1584#64 + seen_n * 8#64 =
      st + 1584#64 + BitVec.ofNat 64 (seen_n.toNat * 8) :=
    congrArg (st + 1584#64 + ·) (BitVec.eq_of_toNat_eq (by
      simp [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega : seen_n.toNat * 8 < 2 ^ 64)]))
  obtain ⟨Rseen, hS1, hS2⟩ := v2Obs_array64_split_idx seen (st + 1584#64) seen_n.toNat
    (by omega) cnm
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
  rw [hAddr]
  have hm0Seen : (cell64 (st + 1584#64 + BitVec.ofNat 64 (seen_n.toNat * 8))
      (seen[seen_n.toNat]'(by omega)) ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
       ed.mem (H, ext) envRaw ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
       cell (t := i32) (st + 164#64) te ⋆ sfLocalCtxMem (st + 168#64) sh sn pool ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
       cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) ic ⋆
       sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) nindices ⋆
       array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆ cell64 (st + 40#64) lparams ⋆
       cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 112#64) rl ⋆
       cell64 (st + 128#64) rn ⋆ cell (t := i32) (st + 140#64) isImp ⋆
       cell (t := i32) (st + 148#64) hasPrj ⋆ cell (t := i32) (st + 156#64) hasLE ⋆
       Rseen ⋆ F)) m := by
    have h := hm0; unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at h
    rw [hS1] at h; fperm h
  refine ⟨_, _, hm0Seen, fun m1 hm1 => hCont m1 ?_⟩
  let seen1 := seen.set seen_n.toNat cnm
  have hSp1 := v2Obs_extSplit_dom_eq (F2 := v2IndTcOuterMem st rt pool envRaw stRaw sh sn te
    (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
      (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen1 F)))
    hPre.2.2.2.2.2.2.2.2.2.1 fun q mx hmx hq => by
      unfold v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hmx
      exact v2ObsWire_array64_dom_eq (arr := st + 1584#64) (xs := seen) (ys := seen1)
        (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
          sfLocalCtxMem (st + 168#64) sh sn pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
          cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) ic ⋆
          sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) nindices ⋆
          array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆ cell64 (st + 40#64) lparams ⋆
          cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 112#64) rl ⋆
          cell64 (st + 128#64) rn ⋆ cell (t := i32) (st + 140#64) isImp ⋆
          cell (t := i32) (st + 148#64) hasPrj ⋆ cell (t := i32) (st + 156#64) hasLE ⋆ F)
        (by simp [seen1]) mx (by fperm hmx) fun my hmy =>
        hq my (by unfold v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem; fperm hmy)
  exact ⟨hPre.1, hPre.2.1, hPre.2.2.1, hPre.2.2.2.1, hPre.2.2.2.2.1, hPre.2.2.2.2.2.1,
    hPre.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.2.1, hSp1,
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool) hSp1 q c hq mx
      (by unfold v2IndTcSliceMem at hmx; fperm hmx),
    by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem
       rw [hS2]; fperm hm1⟩

private theorem f0_ctorOnFresh_ge0 {plan : SfFVarStore} {budInd : VBudget}
    {envInd : Spec.VEnv} {lkenvTmp : LkEnv} {lps parFids : List LkName}
    {lkIt : LkInductiveType} {lkC : LkConstructor} {params : List VExpr}
    {vd0 : VInductDecl} {resLvl : VLevel} {isRecB isImpredB hasProjsB hasLEB : Bool}
    {nparams ngIdx : BitVec 64} {Δpar : VLCtx} {t0V tyV0 : VExpr} {ngTarget : Nat}
    (hParLen : nparams.toNat = params.length) (hFidsL : parFids.length = nparams.toNat)
    (hΔparEntries : Δpar.entries =
      ((parFids.zip params).reverse).map (fun p => (some p.1, .vlam p.2)))
    (hΔparToV : Δpar.toVCtx = params.reverse)
    (hPlanTgt : (s3PlanFieldLoop lkKernelFreshName lkIt.name ngIdx.toNat 64
      (s3PlanPeelParams parFids lkC.type)).2 = ngTarget)
    (hPlanSub : ∀ p ∈ (s3PlanFieldLoop lkKernelFreshName lkIt.name ngIdx.toNat 64
      (s3PlanPeelParams parFids lkC.type)).1, plan p.1 = some (.cdecl p.2))
    (hT0Tr : TrExprS envInd lkenvTmp lps .empty lkC.type t0V)
    (hT0Ty1 : HasTypeCastB (fun j => j ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length
      (fun j => (List.replicate lps.length 1).getD j 0) [] t0V tyV0)
    (hge0 : nparams.toNat ≤ (0#64 : BitVec 64).toNat) :
    ([] : List VExpr).length = (0#64 : BitVec 64).toNat - nparams.toNat ∧
    ([] : List VLevel).length = ([] : List VExpr).length ∧
    ([] : List LkName).length = ([] : List VExpr).length ∧
    lkC.type = List.foldl (fun (acc : LkExpr) (fid : LkName) =>
      match acc with
      | .forallE _ _ b _ => b.instantiatePure 0 [.fvar fid] false
      | x => x) (s3PlanPeelParams parFids lkC.type) [] ∧
    (s3PlanFieldLoop lkKernelFreshName lkIt.name ngIdx.toNat
      (64 - ([] : List VExpr).length) lkC.type).2 = ngTarget ∧
    (∀ p ∈ (s3PlanFieldLoop lkKernelFreshName lkIt.name ngIdx.toNat
      (64 - ([] : List VExpr).length) lkC.type).1, plan p.1 = some (.cdecl p.2)) ∧
    Δpar.toVCtx = ([] : List VExpr).reverse ++ params.reverse ∧
    (∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
      Δpar.lookupFVar (parFids[j]'hjf) =
        some (.bvar (([] : List VExpr).length + (nparams.toNat - 1 - j)))) ∧
    TrExprS envInd lkenvTmp lps Δpar lkC.type t0V ∧
    TrExprS envInd lkenvTmp lps .empty lkC.type
      (VExpr.foralls params (VExpr.foralls [] t0V)) ∧
    (isRecB = false → ∀ f ∈ ([] : List VExpr), vd0.hasIndOcc f = false) ∧
    (∀ j < ([] : List VExpr).length, isImpredB = false →
      (([] : List VLevel).getD j .zero).LE resLvl ∨
        (hasLEB = false ∧ hasProjsB = false ∧ resLvl.IsZero)) ∧
    (∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      let v := fun j => us.getD j 0
      V2IndObsCtorFieldsWFCastB (fun j => j ≤ 8) budInd vd0 envInd (fun _ _ _ _ _ _ => False)
        v 0 params.reverse [] [] ∧
      ∃ A, HasTypeCastB (fun j => j ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length
        v Δpar.toVCtx t0V A) := by
  have hNp0 : nparams.toNat = 0 := by simp at hge0; omega
  have hParNil : params = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hFidsNil : parFids = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hΔEmpty : Δpar = .empty := by
    cases Δpar; simp [VLCtx.empty]; simp [hParNil, hFidsNil] at hΔparEntries
    exact hΔparEntries
  refine ⟨by simp [hNp0], rfl, rfl, by simp [hFidsNil, s3PlanPeelParams],
    by simpa [hFidsNil, s3PlanPeelParams] using hPlanTgt,
    by simpa [hFidsNil, s3PlanPeelParams] using hPlanSub,
    by simp [hΔparToV, hParNil], fun j hj => by omega,
    hΔEmpty.symm ▸ hT0Tr, by simpa [VExpr.foralls, hParNil] using hT0Tr,
    fun _ _ h => False.elim (List.not_mem_nil h), fun _ h => by simp at h,
    fun us _ hOkUs => by
      have hEq : us = List.replicate lps.length 1 := hOkUs; subst hEq
      have hCtxEmpty : Δpar.toVCtx = [] := by rw [hΔparToV, hParNil]; rfl
      exact ⟨trivial, tyV0, by rw [hCtxEmpty]; exact hT0Ty1⟩⟩

private theorem f0_ctorOnFresh_walk
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hMonoSemAt : ∀ {k'}, k' ≤ maxB → ∀ g a b xs m P Q E,
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m Q E)
    {plan : SfFVarStore} {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps parFids : List LkName} {lkIt : LkInductiveType} {lkC : LkConstructor}
    {params indices : List VExpr} {resLvl : VLevel}
    {isRecB isImpredB isKB hasProjsB hasLEB : Bool}
    {st envRaw stRaw sh sn lparams nparams indName origTy ctors ic ngPfx ngIdx nindices rl rn
      cs c0P tlP seen_n cnm t0 : BitVec 64} {te isImp hasPrj hasLE : BitVec 32}
    {par ta seen lctxN : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {rest : Bag}
    {uRes : LkLevel} {Δpar : VLCtx} {ngTarget : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    {onDone : BitVec 32 → Mem 64 → Prop} {onNext : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (hEnv :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndTcEngEnvOk (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)) (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hPlanWf : ∀ tdPfxNm tdNgIdx, v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdNgIdx →
      v2TcFVarStoreWf lkKernelFreshName tdPfxNm 0 tdNgIdx plan)
    (hPlanS7 : v2FvStSort7 lps (fun j => (List.replicate lps.length 1).getD j 0) plan)
    (hPlanSent : plan (.num lkKernelFreshName (2 ^ 32)) = some (.cdecl (.sort .zero)))
    (hNd : lps.Nodup) (hst192 : st + 192#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParLen : nparams.toNat = params.length) (hIdxLen : nindices.toNat = indices.length)
    (hparL : par.length = 16) (htaL : ta.length = 32) (hseenL : seen.length = 64)
    (hsnLt : seen_n.toNat < 64) (hFidsL : parFids.length = nparams.toNat)
    (hParFidsNd : parFids.Nodup)
    (hΔparEntries : Δpar.entries =
      ((parFids.zip params).reverse).map (fun p => (some p.1, .vlam p.2)))
    (hΔparToV : Δpar.toVCtx = params.reverse)
    (hngB : ngIdx.toNat + 64 * 257 ≤ 0xFFFFFFFF)
    (hImpIff : (isImp ≠ 0#32) ↔ isImpredB = true)
    (hPrjIff : (hasPrj ≠ 0#32) ↔ hasProjsB = true)
    (hLEIff : (hasLE ≠ 0#32) ↔ hasLEB = true)
    (hResTr : lkLevelToVLevel lps uRes = some resLvl)
    (hImpZero : isImpredB = true → resLvl.IsZero)
    (hIsKArity : isKB = true → v2ForallArity lkC.type ≤ nparams.toNat)
    (hNoRecDom : isRecB = false → ∀ d, v2Obs_inForallDom lkC.type d →
      v2Obs_lkExprHasOcc lkIt.name d = false)
    (hNonLit :
      lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
      lkNameToVName lkIt.name ≠ vNameChar ∧ lkNameToVName lkIt.name ≠ vNameListNil ∧
      lkNameToVName lkIt.name ≠ vNameListCons ∧ lkNameToVName lkIt.name ≠ vNameCharOfNat ∧
      lkNameToVName lkIt.name ≠ vNameStringOfList)
    (hProjNoOcc :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ {Δ' sname idx e e' eTy projE projTy},
        TrExprS (vd0.addIndTypes env)
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps Δ' e e' →
        vd0.hasIndOcc e' = false →
        TrProj (vd0.addIndTypes env)
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps.length Δ'.toVCtx
          sname idx e' eTy projE projTy →
        vd0.hasIndOcc projE = false)
    (hMeta : v2ObsEnvMetaMatch ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hCtorMem : lkC ∈ lkIt.ctors)
    (hB8Ctor : tcBound8Expr lkC.type = true ∧ v2ObsExprNoLet lkC.type = true)
    (hCtorLvl :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
        LkExprLevelsBound (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps))
          (vd0.addIndTypes env) lps (fun j => us.getD j 0) lkC.type)
    (hParamAl : V2IndObsCtorParamAlign env lkenv lps lkIt params indices resLvl isKB hasLEB)
    (hPosWhnfAll :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      f0PosWhnfAllFields (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)) (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps parFids vd0 lkIt)
    (hParDomTr : ∀ (k : Nat) (hk : k < nparams.toNat) (hkf : k < parFids.length) (ptyE : LkExpr),
      plan (parFids[k]'hkf) = some (.cdecl ptyE) →
      lkExprLC ptyE ∧
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps
        ⟨((parFids.take k).zip (params.take k)).reverse.map (fun p => (some p.1, .vlam p.2))⟩
        ptyE (params[k]'(by omega)))
    (hPlanTgt : (s3PlanFieldLoop lkKernelFreshName lkIt.name ngIdx.toNat 64
      (s3PlanPeelParams parFids lkC.type)).2 = ngTarget)
    (hPlanSub : ∀ p ∈ (s3PlanFieldLoop lkKernelFreshName lkIt.name ngIdx.toNat 64
      (s3PlanPeelParams parFids lkC.type)).1, plan p.1 = some (.cdecl p.2))
    (hLpsL : LiveLpsIn H lparams lps)
    (hLpsR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      lparams)
    (hPfx : LiveNameIn H ngPfx lkKernelFreshName)
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      indName)
    (hIc : LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      ic)
    (hRl : LiveLevelIn H rl uRes)
    (hRlR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest))) rl)
    (hCs : LkTwoZoneCtor H LkPersistMap.empty cs 1 [c0P, tlP] [])
    (hCsR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest))) cs)
    (hT0L : LiveExprIn H t0 lkC.type)
    (hT0R : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest))) t0)
    (hParF : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
      LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      v2FvarInLctx H lctxN (parFids[j]'hjf) ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (par[j]'hjl))
    (hAl : V2IndObsEnvTableAligned m ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩,
      false⟩)))
    (hSlot : v2ObsEnvSlotsMatch H ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩,
      false⟩)))
    (hCd : v2ObsLctxAllCdecl H lctxN)
    (hFr : v2ObsLctxFreshAt lkKernelFreshName ngIdx H lctxN) (hNdL : v2ObsLctxNoDup H lctxN)
    (hLctxOk :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndTcEngS3LctxOk (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)) (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
        H lctxN sh Δpar)
    (hMatchP : v2ObsLctxMatchesPlan plan H lctxN)
    (hRdy :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndFull0TcS3CacheReady plan (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps))
        (vd0.addIndTypes env) (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩))
        lps lkKernelFreshName H envRaw ed lctxN td)
    (hPre : v2IndTcPre st rt pool envRaw stRaw sh sn te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) rest)
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m)
    (hOnErrDone : ∀ (rcE : BitVec 32) (te' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
      (td' : LkDecodeTcStateData) (m' : Mem 64), rcE ≠ 0#32 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H H' →
      v2IndTcPre st rt pool envRaw stRaw sh sn te' H' ext' ed td' lctxN
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE
            (seen.set seen_n.toNat cnm) F)) m' →
      onDone rcE m')
    (hOnErrNext : ∀ (rc2 : BitVec 32) (ng' : BitVec 64) (te' : BitVec 32) (ta' : List (BitVec 64))
      (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
      rc2 ≠ 0#32 → ta'.length = 32 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H H' →
      v2IndTcPre st rt pool envRaw stRaw sh sn te' H' ext' ed td' lctxN
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE
            (seen.set seen_n.toNat cnm) F)) m' →
      onNext tlP rc2 m')
    (hOnOk : ∀ (vC : VInductCtor) (ng' : BitVec 64) (te' : BitVec 32) (ta' : List (BitVec 64))
      (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
      ta'.length = 32 → ng'.toNat = ngTarget →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H H' →
      V2IndObsCtorChecked (fun j => j ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps lkIt
        params indices resLvl (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB hasLEB lkC vC →
      V2IndObsEnvTableAligned m' ed
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
      v2ObsEnvSlotsMatch H' ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
      v2ObsLctxAllCdecl H' lctxN → v2ObsLctxFreshAt lkKernelFreshName ng' H' lctxN →
      v2ObsLctxNoDup H' lctxN →
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndTcEngS3LctxOk (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)) (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
        H' lctxN sh Δpar →
      v2ObsLctxMatchesPlan plan H' lctxN →
      v2IndFull0TcS3CacheReady plan (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps))
        (vd0.addIndTypes env) (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩))
        lps lkKernelFreshName H' envRaw ed lctxN td' →
      td'.envVer = lkTcEnvVerTag envRaw ed.ver →
      v2IndTcPre st rt pool envRaw stRaw sh sn te' H' ext' ed td' lctxN
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE
            (seen.set seen_n.toNat cnm) F)) m' →
      onNext tlP 0#32 m') :
    v2IndCtorOnFresh (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt cs seen_n cnm t0
      onDone onNext m := by
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  let envInd := vd0.addIndTypes env
  let budInd := addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let us1 := List.replicate lps.length 1
  let v1 : Nat → Nat := fun j => us1.getD j 0
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  have hConj : v2ObsEnvConj Γc :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  have hL12 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hSafeAll := v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128
  have hInc := hL12.1.2.2.2.2.2.1; have hDec := hL12.1.2.2.2.2.2.2.1
  have hLoose := hL12.2.1.2.2.2.2.2.2.2.2.1
  have hChkStr := hL12.2.1.2.2.2.2.2.2.2.2.2.2.1
  have hNoMf := hSafeAll.2.2.2.1
  unfold v2IndCtorOnFresh
  refine f0_ctorOnFresh_seen_update hseenL hsnLt hPre fun m1 hPre1 => ?_
  let seen1 := seen.set seen_n.toNat cnm
  have hAl1 := v2Obs_al_of_tcPre hPre hPre1 (LkHeapLeOn.refl _ H) hAl
  have hPre1_ := hPre1
  obtain ⟨_, _, _, _, _, _, _, _, hInv1, _, hFr1, hm1'⟩ := hPre1_
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun _ m2 => (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw sh sn te H ext ed td
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen1 F))) m2)
    hChkStr ⟨H, ext, _, lkC.type, _, hInv1, hT0L,
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hT0R,
      hFr1, hm1', fun _ _ hm2 => hm2⟩) fun sr m2 hm2 => ?_
  have hPre2 : v2IndTcPre st rt pool envRaw stRaw sh sn te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) rest)
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen1 F)) m2 :=
    ⟨hPre1.1, hPre1.2.1, hPre1.2.2.1, hPre1.2.2.2.1, hPre1.2.2.2.2.1, hPre1.2.2.2.2.2.1,
     hPre1.2.2.2.2.2.2.1, hPre1.2.2.2.2.2.2.2.1, hPre1.2.2.2.2.2.2.2.2.1,
     hPre1.2.2.2.2.2.2.2.2.2.1, hPre1.2.2.2.2.2.2.2.2.2.2.1, hm2⟩
  by_cases hsr : sr ≠ 0#32
  · rw [ite_eq_left hsr]
    exact hOnErrDone _ te H ext td m2 (by by_cases h15 : sr = 15#32 <;> simp [h15])
      (LkHeapLeOn.refl _ H) hPre2
  · rw [ite_eq_right hsr]
    have hLh2 := lkTwoZoneExt_to_liveHeapInv (by fperm hm2) hInv1.1.2.2.2.2.2.1
    obtain ⟨hdr0, RO, hmO⟩ := v2_liveExpr_objDataAt hLh2 hT0L
    refine v2Call1_mono (v2Obs_call1_of_has
      (k := fun lb m3 => m3 = m2 ∧ (lb = 0#32 → lkDataLooseBVarRange lkC.type.data = 0)) hLoose
      ⟨hdr0, lkC.type.data, RO, hmO, rfl, fun h0 => by
        by_cases hz : lkDataLooseBVarRange lkC.type.data = 0
        · exact hz
        · rw [ite_eq_left hz] at h0; exact absurd h0 (by decide)⟩)
      fun lb m3 ⟨hm3Eq, hLb0⟩ => ?_
    cases hm3Eq
    by_cases hlb : lb ≠ 0#32
    · rw [ite_eq_left hlb]; exact hOnErrDone 13#32 te H ext td m2 (by decide) (LkHeapLeOn.refl _ H)
        hPre2
    · rw [ite_eq_right hlb]
      have hT0Lc : lkExprLC lkC.type :=
        lkExprLC_of_live_data_zero hT0L (hLb0 (Classical.not_not.mp hlb))
      refine v2Call1_mono (v2Obs_call1_of_has
        (k := fun nf m4 => m4 = m2) hNoMf ⟨rt, H, lkC.type, hLh2, hT0L, fun _ _ => rfl⟩)
        fun nf m4 hm4Eq => ?_
      cases hm4Eq
      by_cases hnf : nf ≠ 0#32
      · rw [ite_eq_left hnf]; exact hOnErrDone nf te H ext td m2 hnf (LkHeapLeOn.refl _ H) hPre2
      · rw [ite_eq_right hnf]
        refine ⟨lparams, _, by
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm2; fperm hm2,
          ?_⟩
        dsimp only
        have hAl2 := v2Obs_al_of_tcPre hPre1 hPre2 (LkHeapLeOn.refl _ H) hAl1
        -- Step: Wrapper 1 (`v2IndFull0Tc_s3_tcCheck_of_engine`) ⊓ `v2ObsWire_tcCheck_ver_of_canon`!
        have hChk1 := v2IndFull0Tc_s3_tcCheck_of_engine deps api hL2Sub ro rt pool hL1Le hB128
          hMonoSemAt hEnv hPlanWf hPlanS7 hPlanSent hPre2 hAl2 hSlot hMeta hLctxOk hMatchP hRdy
          hT0L hB8Ctor.1
          (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hT0R)
          hLpsL
          (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hLpsR)
          hT0Lc hCtorLvl
        have hChk2 := v2ObsWire_tcCheck_ver_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM
          hSemA hPre2 hT0L
          (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hT0R)
          hLpsL
          (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hLpsR)
        refine v2Call1_mono (v2Obs_call1_conj hConj hChk1 hChk2)
          fun chk m5 ⟨⟨te3, H3, ext3, td3, hPost3, hchk0, hchkNe⟩,
            ⟨_, _, _, td3b, hPost3b, _, hchkNeb⟩⟩ => ?_
        have hPre3 := v2Obs_tcPost_to_tcPre hPre2.1 hPre2.2.1 hPre2.2.2.1 hPost3
        have hLe03 := hPost3.1.2
        by_cases hchkZ : chk = 0#64
        · rw [ite_eq_left hchkZ]
          have hteNe := hchk0 hchkZ
          have hPre3' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ngPfx) rest)
            (fun q => by subst hchkZ; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]
                         omega) hPre3
          have hm5 := hPre3'.2.2.2.2.2.2.2.2.2.2.2
          exact ⟨te3, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm5; fperm hm5,
            hOnErrDone te3 te3 H3 ext3 td3 m5 hteNe hLe03 hPre3'⟩
        · rw [ite_eq_right hchkZ]
          obtain ⟨hte3z, hRdy3, _, t0V, hT0Tr, hT0TyAll⟩ := hchkNe hchkZ
          obtain ⟨_, hVer3b, _⟩ := hchkNeb hchkZ
          have hVer3 : td3.envVer = lkTcEnvVerTag envRaw ed.ver :=
            (v2ObsWire_mem_tdEnvVer_eq
              (by have h := hPost3.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at h; fperm h)
              (by have h := hPost3b.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at h; fperm h)).trans
              hVer3b
          refine ⟨_, v2_pos_dec_extra_step hDec hchkZ hPre3 fun _ H4 m6 hLe34 hPre4 => ?_,
            fun _ _ h => h⟩
          have hLe04 := f0_leOn_s3 hLe03 hLe34 (R3 := bagAdd ed.bag Rkeep)
            (fun _ => Nat.le_refl _) (fun q => by simp only [Rkeep, bagAdd]; omega)
          have hm6 := hPre4.2.2.2.2.2.2.2.2.2.2.2
          have hm6Sp : (cell64 (st + 168#64) sh ⋆ cell64 (st + 176#64) sn ⋆
              (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext3 ⋆
               td3.mem (H4, ext3) stRaw rt pool envRaw ⋆ ed.mem (H4, ext3) envRaw ⋆
               cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te3 ⋆
               cell64 (st + 184#64) pool ⋆
               sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
               v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
                 (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen1 F))) m6 := by
            unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm6
            rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
              show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
              show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm6; fperm hm6
          refine ⟨sh, _, by fperm hm6Sp, ⟨sn, _, by fperm hm6Sp, ?_⟩⟩
          dsimp only
          have hShInfo := v2_pos_lctx_live_info hPre4.2.2.2.2.2.2.2.1
          refine ⟨_, v2_pos_inc_step hInc hShInfo.1 hPre4 hShInfo.2.1
            (Or.inr (Or.inr (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hShInfo.1, bagSingle,
                ↓reduceIte]; omega))))
            fun m7 hLe45 hPre5 => ?_, fun _ _ h => h⟩
          let H5 := H4.incAtN sh 1
          have hT0Ne : t0 ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hT0L).1
          have hLe05 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag Rkeep))) H H5 :=
            f0_leOn_s3 hLe04 f0_leOn_incAtN (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)
          have hT0L5 := liveExprIn_mono_on hLe05 (heapClosed_reach H _)
            (heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
              hT0R) hT0L
          have hT0R5 : HeapReach H5 (rcSupp (bagAdd td3.bag (bagAdd ed.bag
              (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr sh)
                (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) t0 :=
            heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H _)
                (hLe05.anti fun _ => heapReach_mono_roots fun q hq => by
                  simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
                (fun _ hq => TwoZoneReach.root hq) t0 hT0R)
          refine ⟨_, v2_pos_inc_step hInc hT0Ne hPre5 (UnivTcDefEqDeltaWpBase.liveExprIn_liveObjAtH
            hT0L5) (Or.inr (Or.inr hT0R5)) fun m8 hLe56 hPre6 => ?_, fun _ _ h => h⟩
          let H6 := H5.incAtN t0 1
          have hLe36 : LkHeapLeOn (HeapReach H3 (rcSupp (bagAdd td3.bag (bagAdd ed.bag Rkeep))))
              H3 H6 :=
            f0_leOn_s3 (f0_leOn_s3 hLe34 f0_leOn_incAtN
              (R3 := bagAdd td3.bag (bagAdd ed.bag Rkeep))
              (fun q => by simp only [Rkeep, bagAdd]; omega) (fun _ => Nat.le_refl _))
              f0_leOn_incAtN (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)
          have hLe06 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag Rkeep))) H H6 :=
            f0_leOn_s3 hLe05 f0_leOn_incAtN (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)
          have hLk06 : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H6 :=
            hLe06.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega
          have hWf6 := hPre6.2.2.2.2.2.2.2.2.1.1.1
          have hShR0 : sh ≠ 1#64 → HeapReach H (rcSupp (bagAdd ed.bag Rkeep)) sh :=
            pl_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 fun q hq => by simp only [Rkeep, bagAdd]; omega
          have hShRk : sh ≠ 1#64 → HeapReach H (rcSupp Rkeep) sh :=
            pl_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 fun q hq => by simp only [Rkeep, bagAdd]; omega
          have hAl6 := v2Obs_al_of_tcPre hPre2 hPre6 (hLe06.anti fun _ => heapReach_mono_roots
            fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hAl2
          have hSlot6 := v2Obs_envSlotsMatch_mono (R := Rkeep) hPre.2.2.2.1 hWf6 hLe06 hSlot
          have hCd6 := v2Obs_lctxAllCdecl_mono hLe06 hPre.2.2.2.2.2.2.2.1 hShR0 hCd
          have hFr6 := v2ObsLctxFreshAt_mono hLe06 hWf6 hPre.2.2.2.2.2.2.2.1 hShR0 (Nat.le_refl _)
            hFr
          have hNd6 := v2ObsLctxNoDup_mono hLe06 hWf6 hPre.2.2.2.2.2.2.2.1 hShR0 hNdL
          have hLctx6 := pl_s3LctxOk_mono (R := bagAdd ed.bag (bagAdd (v2BagOfOptPtr ngPfx) rest))
            hWf6 (hLe06.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hLctxOk
          have hMatchP6 : v2ObsLctxMatchesPlan plan H6 lctxN := fun id tyE hTy =>
            hMatchP id tyE (pl_lctxFvarTy_back hPre.2.2.2.2.2.2.2.1 hWf6 hShR0 hLe06 hTy)
          have hRdy6 := v2IndFull0Tc_s3CacheReady_mono (rt := rt) (pool := pool)
            (R1 := bagAdd (v2BagOfOptPtr ngPfx) rest) hPlanWf hPlanS7 hPre3.2.2.2.2.1
            hPre3.2.2.2.2.2.2.2.1 hWf6 hLe36 hRdy3
          have hT0L6 := liveExprIn_mono_on hLk06 (heapClosed_reach H _) hT0R hT0L
          obtain ⟨restV0, hT0EqPar⟩ := hParamAl lkC hCtorMem t0V hT0Tr
          obtain ⟨tyV0, hT0Ty1⟩ := hT0TyAll us1 List.length_replicate rfl
          have hHv3 : ∀ j, v1 j ≤ 3 := fun j => by
            dsimp only [v1, us1, List.getD]; by_cases hj : j < lps.length <;> simp [hj]
          refine ⟨v2ForallArity lkC.type, f0_ctorTele_walk deps api hL2Sub ro rt pool hL1Le hB128
            hL1Wf hSemM hSemA hMonoSemAt hEnv hPlanWf hPlanS7 hPlanSent hNd hst192 hnpLe hniLe
            hParLen hIdxLen hparL hFidsL hParFidsNd hΔparEntries hΔparToV hImpIff hPrjIff hLEIff
            hResTr hImpZero hIsKArity hNonLit hProjNoOcc hMeta hCtorMem hPosWhnfAll hParDomTr
            (v2ForallArity lkC.type) (cur := t0) (i := 0#64) (lh := sh) (ln := sn) (ngIdx := ngIdx)
            (te := te3) (ta := ta) (lctxN := lctxN) (H := H6) (ext := ext3) (td := td3) (Δ := Δpar)
            (curE := lkC.type) (curV := t0V) (fields := []) (sorts := []) (fldFids := [])
            (ngTarget := ngTarget) (m := m8)
            rfl (by simp) (by simp) htaL (by simp; omega) hT0Ne hT0L6 hT0Lc
            (tc_bound8Expr_noLitProjMData hB8Ctor.1) hB8Ctor.2
            (v2Sort6Bound_of_tcBound8 hHv3 hB8Ctor.1) hNoRecDom
            (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, hPlanTgt, hPlanSub,
              by simpa [VLCtx.empty] using hT0Tr, ⟨restV0, by simpa using hT0EqPar⟩,
              by simpa [VExpr.foralls] using hT0Tr, ⟨tyV0, by simpa using hT0Ty1⟩⟩)
            (f0_ctorOnFresh_ge0 hParLen hFidsL hΔparEntries hΔparToV hPlanTgt hPlanSub hT0Tr hT0Ty1)
            (liveNameIn_mono_on hLk06 (heapClosed_reach H _) (TwoZoneReach.root (by
              have hne := v2_pos_liveName_ne_zero hPfx
              simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr, hne, ↓reduceIte, bagSingle]; omega))
              hPfx)
            (liveNameIn_mono_on hLk06 (heapClosed_reach H _) hIndNmR hIndNm)
            (heapReach_mono_leOn_sub (heapClosed_reach H _) hLk06 (fun _ hq => TwoZoneReach.root hq)
              indName hIndNmR)
            (liveExprIn_mono_on hLk06 (heapClosed_reach H _) hIcR hIc)
            (heapReach_mono_leOn_sub (heapClosed_reach H _) hLk06 (fun _ hq => TwoZoneReach.root hq)
              ic hIcR)
            (liveLevelIn_mono_on hLk06 (heapClosed_reach H _) hRlR hRl)
            (heapReach_mono_leOn_sub (heapClosed_reach H _) hLk06 (fun _ hq => TwoZoneReach.root hq)
              rl hRlR)
            (lkTwoZoneCtor_monoOn hLk06.to_lkHeapMonoOn hCsR hCs)
            (heapReach_mono_leOn_sub (heapClosed_reach H _) hLk06 (fun _ hq => TwoZoneReach.root hq)
              cs hCsR)
            (fun j hj hjl hjf =>
              ⟨liveExprIn_mono_on hLk06 (heapClosed_reach H _) (hParF j hj hjl hjf).2.2
                 (hParF j hj hjl hjf).1,
               v2FvarInLctx_mono hLk06 hPre.2.2.2.2.2.2.2.1 hShRk (hParF j hj hjl hjf).2.1,
               heapReach_mono_leOn_sub (heapClosed_reach H _) hLk06
                 (fun _ hq => TwoZoneReach.root hq) _ (hParF j hj hjl hjf).2.2⟩)
            hLctx6.1.1 (fun _ h => h) hLctx6 hAl6 hSlot6 hCd6 hFr6 hNd6 hLctx6 hMatchP6 hRdy6
            hVer3 hPre6
            (fun rc2 ng' te' ta' H' ext' td' m' hrc2 hta' hLe6' hPre' =>
              hOnErrNext rc2 ng' te' ta' H' ext' td' m' hrc2 hta'
                (f0_leOn_s3 hLe06 hLe6' (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)) hPre')
            (fun vC ng' te' ta' H' ext' td' m' hta' hngT hLe6' hChk hAl' hSl' hCd' hFr' hNd'
              hLctx' hMp' hRdy' hVer' hPre' =>
              hOnOk vC ng' te' ta' H' ext' td' m' hta' hngT
                (f0_leOn_s3 hLe06 hLe6' (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _))
                hChk hAl' hSl' hCd' hFr' hNd' hLctx' hMp' hRdy' hVer' hPre')⟩

/-! ## 3. Outer Constructor Loop (`f0_checkCtors_loop`) -/

private theorem f0_canon_has_env_contains
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_env_contains"
      lkSfEnvContainsLocalSpec := by
  intro xs mx Qx Xx hs
  have hX := (sfCanonΓL1_has_env_contains_local ro
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup) xs mx Qx Xx hs
  have hX0 : sfCanonΓL1 lkSfRtLiveMod ro "lk_env_contains" [i64, i64, i64] [i32] xs mx Qx
      (fun _ _ _ _ => False) := by
    have hXF : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
      unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
    exact hXF _ _ _ _ _ _ _ _ hX
  have hDom : EnvDomSub (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfRtLiveMod.fns.map Fn.name) := by
    unfold sfCanonΓL1; simpa only [List.append_nil] using
      envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfRtLiveMod.fns) envDomSub_bot
  exact sfV2IndPreEnv_l1l2_le_canon deps api hL2Sub ro hL1Le hB128 _ _ _ _ _ _ _
    (UnivV2SimpleIndSoundTop.sfV2IndL1L2Base_le_preEnv ro sfBotCodeSpec _ _ _ _ _ _ _
      (Or.inl ⟨hDom _ _ _ _ _ _ _ hX0, hX0⟩))

private theorem f0_checkCtors_liftAll {env : Spec.VEnv} {lkenv : LkEnv}
    {lps parFids : List LkName} {lkIt : LkInductiveType} {c0 : LkConstructor}
    {csTl : List LkConstructor} {params : List VExpr} {uRes : LkLevel} {hasLEB : Bool}
    {sh ngPfx nparams lparams indType indName origTy ctors lv rl rn ic elimLvl tlP cnmP
      seen_n : BitVec 64} {par seen lctxN : List (BitVec 64)}
    {H H' : LkHeapMap} {ed : LkDecodeEnvData} {rest : Bag}
    (hParLen : nparams.toNat = params.length) (hFidsL : parFids.length = nparams.toNat)
    (hSnLt : seen_n.toNat < lkIt.ctors.length) (hSn1 : (seen_n + 1#64).toNat = seen_n.toNat + 1)
    (hc0Eq : lkIt.ctors[seen_n.toNat]'hSnLt = c0) (_hseenL : seen.length = 64)
    (hLc : LiveLctxChainMemSafe H lctxN sh)
    (hTlR : LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
      csTl tlP)
    (hTlR' : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
        (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
          (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))) tlP)
    (hLpsL : LiveLpsIn H lparams lps)
    (hLpsR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
        (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
          (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))) lparams)
    (hIndT : LkInductiveType.Realizes H LkPersistMap.empty lkIt indType)
    (hIndTR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
        (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
          (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))) indType)
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
        (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
          (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))) indName)
    (hOrigL : LiveExprIn H origTy lkIt.type)
    (hOrigR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
        (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
          (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))) origTy)
    (hCtorsL : LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
      lkIt.ctors ctors)
    (hCtorsR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
        (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
          (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))) ctors)
    (hPfx : LiveNameIn H ngPfx lkKernelFreshName)
    (hRnL : LiveNameIn H rn (LkName.str lkIt.name "rec".toUTF8.toList))
    (hRnR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
        (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
          (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))) rn)
    (hLvL : LiveLevelsIn H lv (lps.map LkLevel.param))
    (hLvR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
        (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
          (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))) lv)
    (hRlL : LiveLevelIn H rl uRes)
    (hRlR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
        (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
          (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))) rl)
    (hIcL : LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
        (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
          (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))) ic)
    (hElL : (hasLEB = false ∧ elimLvl = 1#64 ∧ LiveLevelIn H elimLvl .zero) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ LiveLevelIn H elimLvl (.param uNm)))
    (hElR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
        (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
          (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))) elimLvl)
    (hParF : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
      LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      v2FvarInLctx H lctxN (parFids[j]'hjf) ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx)
        (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
          (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
            (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))) (par[j]'hjl))
    (hParOk : V2IndObsParLctxOk env lkenv lps params H lctxN par)
    (hCnmL : LiveNameIn H cnmP c0.name)
    (hCnmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
        (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
          (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))) cnmP)
    (hSeenL : ∀ j (hj : j < seen_n.toNat) (hjl : j < seen.length),
      LiveNameIn H (seen[j]'hjl) (lkIt.ctors[j]'(by omega)).name ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx)
        (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
          (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
            (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))) (seen[j]'hjl))
    (hLe : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr elimLvl)
        (bagAdd (v2BagOfArrPrefix nparams.toNat par)
          (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
            (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))))) H H') :
    let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
        (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
          (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest)))))))
    LkListRealizes H' LkPersistMap.empty (LkConstructor.Realizes H' LkPersistMap.empty)
      csTl tlP ∧ HeapReach H' (rcSupp Rkeep) tlP ∧
    LiveLpsIn H' lparams lps ∧ HeapReach H' (rcSupp Rkeep) lparams ∧
    LkInductiveType.Realizes H' LkPersistMap.empty lkIt indType ∧
    HeapReach H' (rcSupp Rkeep) indType ∧
    LiveNameIn H' indName lkIt.name ∧ HeapReach H' (rcSupp Rkeep) indName ∧
    LiveExprIn H' origTy lkIt.type ∧ HeapReach H' (rcSupp Rkeep) origTy ∧
    LkListRealizes H' LkPersistMap.empty (LkConstructor.Realizes H' LkPersistMap.empty)
      lkIt.ctors ctors ∧ HeapReach H' (rcSupp Rkeep) ctors ∧
    LiveNameIn H' ngPfx lkKernelFreshName ∧
    LiveNameIn H' rn (LkName.str lkIt.name "rec".toUTF8.toList) ∧
    HeapReach H' (rcSupp Rkeep) rn ∧
    LiveLevelsIn H' lv (lps.map LkLevel.param) ∧ HeapReach H' (rcSupp Rkeep) lv ∧
    LiveLevelIn H' rl uRes ∧ HeapReach H' (rcSupp Rkeep) rl ∧
    LiveExprIn H' ic (.const lkIt.name (lps.map LkLevel.param)) ∧
    HeapReach H' (rcSupp Rkeep) ic ∧
    ((hasLEB = false ∧ elimLvl = 1#64 ∧ LiveLevelIn H' elimLvl .zero) ∨
     (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ LiveLevelIn H' elimLvl (.param uNm))) ∧
    HeapReach H' (rcSupp Rkeep) elimLvl ∧
    (∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
      LiveExprIn H' (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      v2FvarInLctx H' lctxN (parFids[j]'hjf) ∧ HeapReach H' (rcSupp Rkeep) (par[j]'hjl)) ∧
    V2IndObsParLctxOk env lkenv lps params H' lctxN par ∧
    (∀ j (hj : j < (seen_n + 1#64).toNat) (hjl : j < (seen.set seen_n.toNat cnmP).length),
      LiveNameIn H' ((seen.set seen_n.toNat cnmP)[j]'hjl) (lkIt.ctors[j]'(by omega)).name ∧
      HeapReach H' (rcSupp Rkeep) ((seen.set seen_n.toNat cnmP)[j]'hjl)) := by
  let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx)
    (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
      (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
        (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest)))))))
  have hLk : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H' :=
    hLe.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega
  have hShRk : sh ≠ 1#64 → HeapReach H (rcSupp Rkeep) sh :=
    pl_lctx_lh_reach hLc fun q hq => by simp only [Rkeep, bagAdd]; omega
  refine ⟨v2Obs_listRealizes_monoOn_s1
      (P := fun Hx => LkConstructor.Realizes Hx LkPersistMap.empty)
      hLk (heapClosed_reach H _)
      (fun _ _ hS => v2Obs_ctor_realizes_monoOn_s1 hLk (heapClosed_reach H _) hS)
      hTlR' hTlR,
    heapReach_mono_leOn_sub (heapClosed_reach H _) hLk (fun _ hq => TwoZoneReach.root hq)
      tlP hTlR',
    liveLpsIn_mono_on hLk (heapClosed_reach H _) hLpsR hLpsL,
    heapReach_mono_leOn_sub (heapClosed_reach H _) hLk (fun _ hq => TwoZoneReach.root hq)
      lparams hLpsR,
    v2Obs_indType_realizes_monoOn_s1 hLk (heapClosed_reach H _) hIndTR hIndT,
    heapReach_mono_leOn_sub (heapClosed_reach H _) hLk (fun _ hq => TwoZoneReach.root hq)
      indType hIndTR,
    liveNameIn_mono_on hLk (heapClosed_reach H _) hIndNmR hIndNm,
    heapReach_mono_leOn_sub (heapClosed_reach H _) hLk (fun _ hq => TwoZoneReach.root hq)
      indName hIndNmR,
    liveExprIn_mono_on hLk (heapClosed_reach H _) hOrigR hOrigL,
    heapReach_mono_leOn_sub (heapClosed_reach H _) hLk (fun _ hq => TwoZoneReach.root hq)
      origTy hOrigR,
    v2Obs_listRealizes_monoOn_s1
      (P := fun Hx => LkConstructor.Realizes Hx LkPersistMap.empty)
      hLk (heapClosed_reach H _)
      (fun _ _ hS => v2Obs_ctor_realizes_monoOn_s1 hLk (heapClosed_reach H _) hS)
      hCtorsR hCtorsL,
    heapReach_mono_leOn_sub (heapClosed_reach H _) hLk (fun _ hq => TwoZoneReach.root hq)
      ctors hCtorsR,
    liveNameIn_mono_on hLk (heapClosed_reach H _) (TwoZoneReach.root (by
      have hne := v2_pos_liveName_ne_zero hPfx
      simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr, hne, ↓reduceIte, bagSingle]
      omega)) hPfx,
    liveNameIn_mono_on hLk (heapClosed_reach H _) hRnR hRnL,
    heapReach_mono_leOn_sub (heapClosed_reach H _) hLk (fun _ hq => TwoZoneReach.root hq)
      rn hRnR,
    liveLevelsIn_mono_on hLk (heapClosed_reach H _) hLvR hLvL,
    heapReach_mono_leOn_sub (heapClosed_reach H _) hLk (fun _ hq => TwoZoneReach.root hq)
      lv hLvR,
    liveLevelIn_mono_on hLk (heapClosed_reach H _) hRlR hRlL,
    heapReach_mono_leOn_sub (heapClosed_reach H _) hLk (fun _ hq => TwoZoneReach.root hq)
      rl hRlR,
    liveExprIn_mono_on hLk (heapClosed_reach H _) hIcR hIcL,
    heapReach_mono_leOn_sub (heapClosed_reach H _) hLk (fun _ hq => TwoZoneReach.root hq)
      ic hIcR,
    hElL.imp (fun ⟨h1, h2, h3⟩ => ⟨h1, h2, liveLevelIn_mono_on hLk
        (heapClosed_reach H _) hElR h3⟩)
      (fun ⟨h1, uNm, h2, h3⟩ => ⟨h1, uNm, h2, liveLevelIn_mono_on hLk
        (heapClosed_reach H _) hElR h3⟩),
    heapReach_mono_leOn_sub (heapClosed_reach H _) hLk (fun _ hq => TwoZoneReach.root hq)
      elimLvl hElR,
    fun j hj hjl hjf =>
      ⟨liveExprIn_mono_on hLk (heapClosed_reach H _) (hParF j hj hjl hjf).2.2
         (hParF j hj hjl hjf).1,
       v2FvarInLctx_mono hLk hLc hShRk (hParF j hj hjl hjf).2.1,
       heapReach_mono_leOn_sub (heapClosed_reach H _) hLk
         (fun _ hq => TwoZoneReach.root hq) _ (hParF j hj hjl hjf).2.2⟩,
    v2Obs_parLctxOk_mono hLk hLc hShRk
      (fun j hj hjl => (hParF j (by omega) hjl (by omega)).2.2) hParOk,
    fun j hj hjl => by
      by_cases hjEq : j = seen_n.toNat
      · subst hjEq; rw [List.getElem_set_self, hc0Eq]
        exact ⟨liveNameIn_mono_on hLk (heapClosed_reach H _) hCnmR hCnmL,
          heapReach_mono_leOn_sub (heapClosed_reach H _) hLk
            (fun _ hq => TwoZoneReach.root hq) cnmP hCnmR⟩
      · have hjLt : j < seen_n.toNat := by omega
        have hjS : j < seen.length := by simp at hjl; omega
        rw [List.getElem_set_ne (by omega)]
        exact ⟨liveNameIn_mono_on hLk (heapClosed_reach H _)
            (hSeenL j hjLt hjS).2 (hSeenL j hjLt hjS).1,
          heapReach_mono_leOn_sub (heapClosed_reach H _) hLk
            (fun _ hq => TwoZoneReach.root hq) _ (hSeenL j hjLt hjS).2⟩⟩

private theorem f0_checkCtors_zero_assemble
    {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps parFids : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {uRes : LkLevel}
    {isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool}
    {st rt pool envRaw stRaw sh sn lparams nparams indType indName origTy ctors nctors ic ngPfx
      ngIdx nindices lv rl rn elimLvl seen_n : BitVec 64}
    {isNz isImp isK hasPrj hasEta hasLE isRec te : BitVec 32}
    {par ta seen added idx0 min0 lctxN : List (BitVec 64)}
    {H H3 : LkHeapMap} {ext : AllocMap} {ed3 : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {vDone : List VInductCtor} {F : Mem 64 → Prop} {m3 : Mem 64}
    (hFresh : EnvFreshAligned lkenv env) (hNd : lps.Nodup)
    (hIndAbs : lkenv.find? lkIt.name = none)
    (hRecAbs : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none)
    (hPiSort : v2ObsIsPiSort lkIt.type = true)
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64) (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParLen : nparams.toNat = params.length) (hIdxLen : nindices.toNat = indices.length)
    (hncEq : nctors.toNat = lkIt.ctors.length) (hncLe : lkIt.ctors.length ≤ 64)
    (hparL : par.length = 16) (htaL : ta.length = 32) (hseenL : seen.length = 64)
    (haddL : added.length = 68) (hidxL : idx0.length = 16) (hminL : min0.length = 64)
    (hFidsL : parFids.length = nparams.toNat)
    (hSum : seen_n.toNat = lkIt.ctors.length)
    (hRecIff : (isRec ≠ 0#32) ↔ isRecB = true) (hImpIff : (isImp ≠ 0#32) ↔ isImpredB = true)
    (hKIff : (isK ≠ 0#32) ↔ isKB = true) (hPrjIff : (hasPrj ≠ 0#32) ↔ hasProjsB = true)
    (hEtaIff : (hasEta ≠ 0#32) ↔ hasEtaB = true) (hLEIff : (hasLE ≠ 0#32) ↔ hasLEB = true)
    (hNzIff : (isNz ≠ 0#32) ↔ isNotZeroB = true)
    (hKeq : isKB = lkIt.isK) (hLEeq : hasLEB = lkIt.hasLargeElim)
    (hResTr : lkLevelToVLevel lps uRes = some resLvl)
    (hIndTr : TrExprS env lkenv lps .empty lkIt.type
      (VExpr.foralls (params ++ indices) (.sort resLvl)))
    (hHook : V2IndObsHookGuard env lkenv lps nparams.toNat lkIt)
    (hCanonHooks : ∀ (vCtors : List VInductCtor),
      vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name) →
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      V2IndObsCanonHooksOk env vd)
    (hRnNe : rn ≠ 0#64) (hLvNe : lv ≠ 0#64) (hRlNe : rl ≠ 0#64) (hIcNe : ic ≠ 0#64)
    (hElNe : elimLvl ≠ 0#64)
    (hngB : ngIdx.toNat + 2700000 ≤ 0xFFFFFFFF)
    (hvL : vDone.length = seen_n.toNat)
    (hNmsNd : ((lkIt.ctors.take seen_n.toNat).map LkConstructor.name).Nodup)
    (hCtFr : ∀ c ∈ lkIt.ctors.take seen_n.toNat,
      lkenv.find? c.name = none ∧ c.name ≠ lkIt.name ∧
      lkNameToVName c.name ≠ (lkNameToVName lkIt.name).mkRec)
    (hEach : ∀ ci (h1 : ci < seen_n.toNat) (h2 : ci < vDone.length),
      V2IndObsCtorChecked (fun j => j ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps lkIt
        params indices resLvl (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB hasLEB
        (lkIt.ctors[ci]'(by omega)) (vDone[ci]'h2))
    (hLc : LiveLctxChainMemSafe H lctxN sh)
    (hFr : v2ObsLctxFreshAt lkKernelFreshName ngIdx H lctxN) (hNdL : v2ObsLctxNoDup H lctxN)
    (hLpsL : LiveLpsIn H lparams lps)
    (hLpsR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
        (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
          (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))) lparams)
    (hIndT : LkInductiveType.Realizes H LkPersistMap.empty lkIt indType)
    (hIndTR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
        (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
          (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))) indType)
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
        (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
          (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))) indName)
    (hOrigL : LiveExprIn H origTy lkIt.type)
    (hOrigR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
        (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
          (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))) origTy)
    (hCtorsL : LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
      lkIt.ctors ctors)
    (hCtorsR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
        (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
          (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))) ctors)
    (hPfx : LiveNameIn H ngPfx lkKernelFreshName)
    (hRnL : LiveNameIn H rn (LkName.str lkIt.name "rec".toUTF8.toList))
    (hRnR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
        (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
          (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))) rn)
    (hLvL : LiveLevelsIn H lv (lps.map LkLevel.param))
    (hLvR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
        (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
          (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))) lv)
    (hRlL : LiveLevelIn H rl uRes)
    (hRlR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
        (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
          (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))) rl)
    (hIcL : LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
        (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
          (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))) ic)
    (hElL : (hasLEB = false ∧ elimLvl = 1#64 ∧ LiveLevelIn H elimLvl .zero) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ LiveLevelIn H elimLvl (.param uNm)))
    (hElR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
        (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
          (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))) elimLvl)
    (hParF : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
      LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      v2FvarInLctx H lctxN (parFids[j]'hjf) ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx)
        (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
          (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
            (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))) (par[j]'hjl))
    (hParOk : V2IndObsParLctxOk env lkenv lps params H lctxN par)
    (hSeenL : ∀ j (hj : j < seen_n.toNat) (hjl : j < seen.length),
      LiveNameIn H (seen[j]'hjl) (lkIt.ctors[j]'(by omega)).name ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx)
        (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
          (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
            (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))) (seen[j]'hjl))
    (hLe3 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr elimLvl)
        (bagAdd (v2BagOfArrPrefix nparams.toNat par)
          (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
            (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))))) H H3)
    (hPre3 : v2IndTcPre st rt pool envRaw stRaw sh sn te H3 ext ed3 td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr elimLvl)
        (bagAdd (v2BagOfArrPrefix nparams.toNat par)
          (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
            (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest)))))))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 96#64) lv ⋆ cell64 (st + 120#64) elimLvl ⋆
           cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 144#64) isK ⋆
           cell (t := i32) (st + 152#64) hasEta ⋆ cell (t := i32) (st + 160#64) isRec ⋆
           cell64 (st + 208#64) nparams ⋆ cell64 (st + 224#64) 0#64 ⋆
           cell64 (st + 232#64) 0#64 ⋆ cell64 (st + 240#64) 0#64 ⋆
           cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 256#64) 0#64 ⋆
           cell64 (st + 264#64) 0#64 ⋆ array64 (st + 400#64) idx0 ⋆
           array64 (st + 528#64) min0 ⋆ array64 (st + 1040#64) added ⋆
           v2ObsRecScratchMem st F))) m3)
    (hAl3 : V2IndObsEnvTableAligned m3 ed3 lkenv) :
    ∃ vCtors : List VInductCtor,
      v2Stage3CheckOkCastB (fun j => j ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps
        lkIt params indices resLvl vCtors (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB
        hasLEB ∧
      V2IndObsSt3 env lkenv rt pool st lps lkIt params indices resLvl vCtors
        (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m3 := by
  let Rrest := bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
    (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
      (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest)))))
  let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
  let Ftail := cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
    cell64 (st + 96#64) lv ⋆ cell64 (st + 120#64) elimLvl ⋆
    cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 144#64) isK ⋆
    cell (t := i32) (st + 152#64) hasEta ⋆ cell (t := i32) (st + 160#64) isRec ⋆
    cell64 (st + 208#64) nparams ⋆ cell64 (st + 224#64) 0#64 ⋆ cell64 (st + 232#64) 0#64 ⋆
    cell64 (st + 240#64) 0#64 ⋆ cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 256#64) 0#64 ⋆
    cell64 (st + 264#64) 0#64 ⋆ array64 (st + 400#64) idx0 ⋆ array64 (st + 528#64) min0 ⋆
    array64 (st + 1040#64) added ⋆ v2ObsRecScratchMem st F
  have hTakeAll : lkIt.ctors.take seen_n.toNat = lkIt.ctors :=
    List.take_of_length_le (by omega)
  rw [hTakeAll] at hNmsNd hCtFr
  obtain ⟨h3Cast, h3Sem⟩ := v2Obs_assemble_stage3_ok hFresh hNd hIndAbs hRecAbs hNmsNd hCtFr
    (hParLen ▸ hHook) hIndTr (by omega)
    (fun ci h1 h2 => hEach ci (by omega) h2)
    (hCanonHooks vDone (by
      apply List.ext_getElem (by simp; omega)
      intro ci h1 h2; simp only [List.getElem_map]
      exact (hEach ci (by simp at h1; omega) (by simp at h1; exact h1)).1))
  have hLk3 : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H3 :=
    hLe3.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [Rkeep, Rrest, rcSupp, bagAdd] at hq ⊢; omega
  have hShR : sh ≠ 1#64 → HeapReach H (rcSupp Rkeep) sh :=
    pl_lctx_lh_reach hLc fun q hq => by simp only [Rkeep, bagAdd]; omega
  have hWf3 := hPre3.2.2.2.2.2.2.2.2.1.1.1
  have hRownEq : bagAdd (v2BagOfOptPtr ngPfx) Rrest =
      bagAdd (v2BagOfOptPtr elimLvl)
        (bagAdd (v2CtOwnedBag par nparams rn rl ic lv ngPfx) rest) := by
    funext q; simp only [Rrest, v2CtOwnedBag, bagAdd]; omega
  have hPre3St : v2IndTcPre st rt pool envRaw stRaw sh sn te H3 ext ed3 td lctxN
      (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2CtOwnedBag par nparams rn rl ic lv ngPfx) rest))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CtExtraMem st lparams origTy lv rl rn isNz nparams
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
           cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) elimLvl ⋆
           cell (t := i32) (st + 140#64) isImp ⋆ cell (t := i32) (st + 144#64) isK ⋆
           cell (t := i32) (st + 148#64) hasPrj ⋆ cell (t := i32) (st + 152#64) hasEta ⋆
           cell (t := i32) (st + 156#64) hasLE ⋆ cell (t := i32) (st + 160#64) isRec ⋆
           v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added seen F))) m3 := by
    have hPerm : ∀ mx, v2IndTcOuterMem st rt pool envRaw stRaw sh sn te
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
          (v2CtExtraMem st lparams origTy lv rl rn isNz nparams
            (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
             cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) elimLvl ⋆
             cell (t := i32) (st + 140#64) isImp ⋆ cell (t := i32) (st + 144#64) isK ⋆
             cell (t := i32) (st + 148#64) hasPrj ⋆ cell (t := i32) (st + 152#64) hasEta ⋆
             cell (t := i32) (st + 156#64) hasLE ⋆ cell (t := i32) (st + 160#64) isRec ⋆
             v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added seen F))) mx ↔
        v2IndTcOuterMem st rt pool envRaw stRaw sh sn te
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
            (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen Ftail)) mx := by
      intro mx; unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem v2CcExtraMem
        v2ObsStage36TailMem; dsimp only [Ftail]
      constructor <;> intro h <;> fperm h
    have hPre3_ := hPre3
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, hSp3, _, hm3⟩ := hPre3_
    have hSp3' := v2Obs_extSplit_dom_eq hSp3
      (fun q mx hmx h0 => h0 mx ((hPerm mx).mp hmx))
    exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, hRownEq ▸ p9, hSp3',
      fun q c hq mx hmx => v2ExtFramed_of_split (H := H3) (rt := rt) (pool := pool) hSp3' q c hq
        mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
      sep_mono_r (fun mx hmx => by
        unfold v2IndTcSliceMem at hmx ⊢
        exact sep_mono (fun my hmy => sep_mono (fun mz hmz => (hPerm mz).mpr hmz) hmy) hmx) hm3⟩
  refine ⟨vDone, h3Cast, h3Sem, envRaw, stRaw, lparams, nparams, indType,
    indName, origTy, ctors, nctors, ngPfx, ngIdx, sh, sn, ic, nindices, lv, rl, rn, elimLvl,
    isNz, isImp, isK, hasPrj, hasEta, hasLE, isRec, te, par, ta, seen, added, idx0, min0, H3,
    ext, ed3, td, lctxN, lkKernelFreshName, uRes, rest, F,
    hst192, hst2352, hst2480, hnpLe, hParLen, hncEq, hncLe, hIdxLen, hniLe, hparL, htaL, hseenL,
    haddL, hidxL, hminL, by omega,
    (fun c hc => by
      obtain ⟨ci, hci, rfl⟩ := List.mem_iff_getElem.mp hc
      have hciS : ci < seen_n.toNat := by omega
      have hciV : ci < vDone.length := by omega
      have hAr := (hEach ci hciS hciV).2.2.2.2.2.2.2.2
      omega),
    (fun j hj hjl =>
      have hjS : j < seen_n.toNat := by omega
      ⟨liveNameIn_mono_on hLk3 (heapClosed_reach H _) (hSeenL j hjS hjl).2 (hSeenL j hjS hjl).1,
       by rw [← hRownEq]; exact heapReach_mono_leOn_sub (heapClosed_reach H _) hLk3
            (fun _ hq => TwoZoneReach.root hq) _ (hSeenL j hjS hjl).2⟩),
    liveLpsIn_mono_on hLk3 (heapClosed_reach H _) hLpsR hLpsL,
    (by rw [← hRownEq]; exact heapReach_mono_leOn_sub (heapClosed_reach H _) hLk3
          (fun _ hq => TwoZoneReach.root hq) lparams hLpsR),
    v2Obs_indType_realizes_monoOn_s1 hLk3 (heapClosed_reach H _) hIndTR hIndT,
    (by rw [← hRownEq]; exact heapReach_mono_leOn_sub (heapClosed_reach H _) hLk3
          (fun _ hq => TwoZoneReach.root hq) indType hIndTR),
    liveNameIn_mono_on hLk3 (heapClosed_reach H _) hIndNmR hIndNm,
    (by rw [← hRownEq]; exact heapReach_mono_leOn_sub (heapClosed_reach H _) hLk3
          (fun _ hq => TwoZoneReach.root hq) indName hIndNmR),
    liveExprIn_mono_on hLk3 (heapClosed_reach H _) hOrigR hOrigL,
    (by rw [← hRownEq]; exact heapReach_mono_leOn_sub (heapClosed_reach H _) hLk3
          (fun _ hq => TwoZoneReach.root hq) origTy hOrigR),
    v2Obs_listRealizes_monoOn_s1 (P := fun Hx => LkConstructor.Realizes Hx LkPersistMap.empty)
      hLk3 (heapClosed_reach H _)
      (fun _ _ hSub => v2Obs_ctor_realizes_monoOn_s1 hLk3 (heapClosed_reach H _) hSub)
      hCtorsR hCtorsL,
    (by rw [← hRownEq]; exact heapReach_mono_leOn_sub (heapClosed_reach H _) hLk3
          (fun _ hq => TwoZoneReach.root hq) ctors hCtorsR),
    liveNameIn_mono_on hLk3 (heapClosed_reach H _) (TwoZoneReach.root (by
      have hne := v2_pos_liveName_ne_zero hPfx
      simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr, hne, ↓reduceIte, bagSingle]; omega)) hPfx,
    hRnNe, liveNameIn_mono_on hLk3 (heapClosed_reach H _) hRnR hRnL,
    hLvNe, liveLevelsIn_mono_on hLk3 (heapClosed_reach H _) hLvR hLvL,
    hRlNe, liveLevelIn_mono_on hLk3 (heapClosed_reach H _) hRlR hRlL,
    (by rw [← hRownEq]; exact heapReach_mono_leOn_sub (heapClosed_reach H _) hLk3
          (fun _ hq => TwoZoneReach.root hq) rl hRlR),
    hResTr, hIcNe, liveExprIn_mono_on hLk3 (heapClosed_reach H _) hIcR hIcL,
    (fun j hj hjl =>
      ⟨parFids[j]'(by omega),
       liveExprIn_mono_on hLk3 (heapClosed_reach H _) (hParF j hj hjl (by omega)).2.2
         (hParF j hj hjl (by omega)).1,
       v2FvarInLctx_mono hLk3 hLc hShR (hParF j hj hjl (by omega)).2.1⟩),
    v2Obs_parLctxOk_mono hLk3 hLc hShR
      (fun j hj hjl => (hParF j (by omega) hjl (by omega)).2.2) hParOk,
    v2ObsLctxFreshAt_mono hLk3 hWf3 hLc hShR (Nat.le_refl _) hFr,
    v2ObsLctxNoDup_mono hLk3 hWf3 hLc hShR hNdL,
    hPiSort, hElNe,
    hElL.imp (fun ⟨h1, h2, h3⟩ => ⟨h1, h2, liveLevelIn_mono_on hLk3 (heapClosed_reach H _)
        hElR h3⟩)
      (fun ⟨h1, uNm, h2, h3⟩ => ⟨h1, uNm, h2, liveLevelIn_mono_on hLk3 (heapClosed_reach H _)
        hElR h3⟩),
    hRecIff, hImpIff, hKIff, hPrjIff, hEtaIff, hLEIff, hNzIff, hKeq, hLEeq, hPre3St, hAl3, hHook⟩

private theorem f0_checkCtors_dup_and_fresh
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {lkenv : LkEnv} {lps : List LkName} {lkIt : LkInductiveType} {c0 : LkConstructor}
    {st envRaw stRaw sh sn lparams nparams indType indName origTy ctors nctors ngPfx ngIdx
      nindices lv rl rn ic elimLvl cs cnmP t0 seen_n : BitVec 64}
    {isNz isImp isK hasPrj hasEta hasLE isRec te : BitVec 32}
    {par ta seen added idx0 min0 lctxN : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    {onDone : BitVec 32 → Mem 64 → Prop} {onNext : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (hseenL : seen.length = 64) (hSnLt : seen_n.toNat < lkIt.ctors.length)
    (hncLe : lkIt.ctors.length ≤ 64)
    (hCnmL : LiveNameIn H cnmP c0.name)
    (hCnmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
        (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
          (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))) cnmP)
    (hRnL : LiveNameIn H rn (LkName.str lkIt.name "rec".toUTF8.toList))
    (hRnR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
        (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
          (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))) rn)
    (hSeenL : ∀ j (hj : j < seen_n.toNat) (hjl : j < seen.length),
      LiveNameIn H (seen[j]'hjl) (lkIt.ctors[j]'(by omega)).name ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx)
        (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
          (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
            (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest))))))))) (seen[j]'hjl))
    (hAl : V2IndObsEnvTableAligned m ed
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hPre : v2IndTcPre st rt pool envRaw stRaw sh sn te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr elimLvl)
        (bagAdd (v2BagOfArrPrefix nparams.toNat par)
          (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
            (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest)))))))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 96#64) lv ⋆ cell64 (st + 120#64) elimLvl ⋆
           cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 144#64) isK ⋆
           cell (t := i32) (st + 152#64) hasEta ⋆ cell (t := i32) (st + 160#64) isRec ⋆
           cell64 (st + 208#64) nparams ⋆ cell64 (st + 224#64) 0#64 ⋆
           cell64 (st + 232#64) 0#64 ⋆ cell64 (st + 240#64) 0#64 ⋆
           cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 256#64) 0#64 ⋆
           cell64 (st + 264#64) 0#64 ⋆ array64 (st + 400#64) idx0 ⋆
           array64 (st + 528#64) min0 ⋆ array64 (st + 1040#64) added ⋆
           v2ObsRecScratchMem st F))) m)
    (hEndErr : ∀ rcE, rcE ≠ 0#32 → onDone rcE m)
    (hOnFresh :
      (∀ j, 0 ≤ j → (hj : j < ((lkIt.ctors.take seen_n.toNat).map LkConstructor.name).length) →
        ((lkIt.ctors.take seen_n.toNat).map LkConstructor.name)[j]'hj ≠ c0.name) →
      lkenv.find? c0.name = none → c0.name ≠ lkIt.name →
      lkNameToVName c0.name ≠ (lkNameToVName lkIt.name).mkRec →
      v2IndCtorOnFresh (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt cs seen_n cnmP t0
        onDone onNext m) :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    ∃ kDup, v2IndCtorDupLoop Γc st seen_n cnmP
      (v2IndCtorAfterDup Γc st rt cs seen_n cnmP t0 onDone onNext) kDup 0#64 m := by
  dsimp only
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let Rrest := bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
    (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
      (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest)))))
  let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
  let Ftail := cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
    cell64 (st + 96#64) lv ⋆ cell64 (st + 120#64) elimLvl ⋆
    cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 144#64) isK ⋆
    cell (t := i32) (st + 152#64) hasEta ⋆ cell (t := i32) (st + 160#64) isRec ⋆
    cell64 (st + 208#64) nparams ⋆ cell64 (st + 224#64) 0#64 ⋆ cell64 (st + 232#64) 0#64 ⋆
    cell64 (st + 240#64) 0#64 ⋆ cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 256#64) 0#64 ⋆
    cell64 (st + 264#64) 0#64 ⋆ array64 (st + 400#64) idx0 ⋆ array64 (st + 528#64) min0 ⋆
    array64 (st + 1040#64) added ⋆ v2ObsRecScratchMem st F
  have hPosHelp := v2Obs_posHelperCallees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hNameEq := hPosHelp.2.2.2.2.2.2.2.2.2.1
  have hEnvCont := f0_canon_has_env_contains deps api hL2Sub ro hL1Le hB128
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
  have hmDup : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 (st + 8#64) pool ⋆
      array64 (st + 1584#64) seen ⋆
      (td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
       cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
       sfLocalCtxMem (st + 168#64) sh sn pool ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
       cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
       cell64 (st + 104#64) ic ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆
       cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
       array64 (st + 2096#64) ta ⋆ cell64 (st + 40#64) lparams ⋆
       cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 112#64) rl ⋆
       cell64 (st + 128#64) rn ⋆ cell (t := i32) (st + 140#64) isImp ⋆
       cell (t := i32) (st + 148#64) hasPrj ⋆ cell (t := i32) (st + 156#64) hasLE ⋆
       Ftail)) m := by
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm0; fperm hm0
  refine ⟨seen_n.toNat, v2Obs_ctorDupLoop_walk
    (seenNms := (lkIt.ctors.take seen_n.toNat).map LkConstructor.name)
    hNameEq hPre.2.2.2.2.2.2.2.2.1 hseenL (by simp; omega) (by omega)
    (fun j hj1 hjl => by
      have hjS : j < seen_n.toNat := by simp at hj1; omega
      simp only [List.getElem_map, List.getElem_take]
      exact ⟨(hSeenL j hjS hjl).1, heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) (hSeenL j hjS hjl).2⟩)
    hCnmL (heapReach_mono_roots (fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega) hCnmR)
    seen_n.toNat 0#64 m _ (Nat.zero_le _) (by simp) hmDup
    (by unfold v2IndCtorAfterDup; rw [ite_eq_left (by decide)]; exact hEndErr 13#32 (by decide))
    fun hNotDup => ?_⟩
  unfold v2IndCtorAfterDup; rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
  refine ⟨pool, _, by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0,
    ⟨envRaw, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0, ?_⟩⟩
  dsimp only
  have hUpCnm := v2Obs_upNameAt_of_twoZone hPre.2.2.2.2.2.2.2.2.1 (by fperm hm0) hCnmL
    (heapReach_mono_roots (fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega) hCnmR)
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun ec mx => mx = m ∧ (ec = 0#32 → lkenvTmp.find? c0.name = none)) hEnvCont
    (v2Obs_env_contains_aligned hPre.2.2.2.1
      (by unfold v2IndTcSliceMem at hm0; fperm hm0) hUpCnm hAl))
    fun ec mx ⟨hmx, hEc0⟩ => ?_
  cases hmx
  by_cases hec : ec ≠ 0#32
  · rw [ite_eq_left hec]; exact hEndErr 2#32 (by decide)
  · rw [ite_eq_right hec]
    have hTmpNone : lkenvTmp.find? c0.name = none := hEc0 (Classical.not_not.mp hec)
    have hc0NeInd : c0.name ≠ lkIt.name := fun hEq => by
      rw [hEq] at hTmpNone
      have hS := @UnivV2IndObsStage4.v2Obs_lkenv_setConst_self_s4 lkenv
        (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
      dsimp only [LkConstInfo.name, LkConstInfo.toConstantVal] at hS
      dsimp only [lkenvTmp] at hTmpNone; rw [hS] at hTmpNone; cases hTmpNone
    have hc0Fresh : lkenv.find? c0.name = none := by
      have hN := @UnivV2IndObsStage4.v2Obs_lkenv_setConst_ne_s4 lkenv
        (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩) c0.name hc0NeInd
      dsimp only [lkenvTmp] at hTmpNone; rwa [hN] at hTmpNone
    refine ⟨pool, _, by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0,
      ⟨rn, _, by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm0
        fperm hm0, ?_⟩⟩
    dsimp only
    have hUpRn := v2Obs_upNameAt_of_twoZone hPre.2.2.2.2.2.2.2.2.1 (by fperm hm0) hRnL
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hRnR)
    refine v2Call1_mono (v2Obs_call1_of_has
      (k := fun eqr mx => mx = m ∧
        eqr = if c0.name = LkName.str lkIt.name "rec".toUTF8.toList then 1#32 else 0#32)
      hNameEq ⟨c0.name, LkName.str lkIt.name "rec".toUTF8.toList, hUpCnm, hUpRn,
        ⟨rfl, rfl⟩⟩) fun eqr mx ⟨hmx, heqr⟩ => ?_
    cases hmx
    by_cases hc0Rec : c0.name = LkName.str lkIt.name "rec".toUTF8.toList
    · rw [ite_eq_left hc0Rec] at heqr; subst heqr; rw [ite_eq_left (by decide)]
      exact hEndErr 2#32 (by decide)
    · rw [ite_eq_right hc0Rec] at heqr; subst heqr; rw [ite_eq_right (by decide)]
      have hc0NeRec : lkNameToVName c0.name ≠ (lkNameToVName lkIt.name).mkRec := by
        intro hEq; apply hc0Rec
        have h1 := congrArg vNameToLkName hEq
        rw [vNameToLkName_lkNameToVName, ← lkMkRecName_eq_vNameMkRec] at h1; exact h1
      exact hOnFresh hNotDup hc0Fresh hc0NeInd hc0NeRec

public theorem f0_checkCtors_loop
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hMonoSemAt : ∀ {k'}, k' ≤ maxB → ∀ g a b xs m P Q E,
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m Q E)
    {plan : SfFVarStore} {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps parFids : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {uRes : LkLevel}
    {isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool}
    {st envRaw stRaw sh sn lparams nparams indType indName origTy ctors nctors ic ngPfx
      nindices lv rl rn elimLvl : BitVec 64}
    {isNz isImp isK hasPrj hasEta hasLE isRec : BitVec 32}
    {par added idx0 min0 lctxN : List (BitVec 64)} {ed : LkDecodeEnvData} {rest : Bag}
    {Δpar : VLCtx} {F : Mem 64 → Prop}
    (hEnv :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndTcEngEnvOk (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)) (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hPlanWf : ∀ tdPfxNm tdNgIdx, v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdNgIdx →
      v2TcFVarStoreWf lkKernelFreshName tdPfxNm 0 tdNgIdx plan)
    (hPlanS7 : v2FvStSort7 lps (fun j => (List.replicate lps.length 1).getD j 0) plan)
    (hPlanSent : plan (.num lkKernelFreshName (2 ^ 32)) = some (.cdecl (.sort .zero)))
    (hFresh : EnvFreshAligned lkenv env) (hNd : lps.Nodup)
    (hIndAbs : lkenv.find? lkIt.name = none)
    (hRecAbs : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none)
    (hPiSort : v2ObsIsPiSort lkIt.type = true) (hCleanIt : v2ObsCtorFieldsClean lkenv lkIt = true)
    (hMetaBase : v2ObsEnvMetaMatch ed lkenv)
    (hMetaTmp : v2ObsEnvMetaMatch ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩,
      false⟩)))
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64) (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParLen : nparams.toNat = params.length) (hIdxLen : nindices.toNat = indices.length)
    (hncEq : nctors.toNat = lkIt.ctors.length) (hncLe : lkIt.ctors.length ≤ 64)
    (hparL : par.length = 16) (haddL : added.length = 68) (hidxL : idx0.length = 16)
    (hminL : min0.length = 64) (hFidsL : parFids.length = nparams.toNat)
    (hParFidsNd : parFids.Nodup)
    (hΔparEntries : Δpar.entries =
      ((parFids.zip params).reverse).map (fun p => (some p.1, .vlam p.2)))
    (hΔparToV : Δpar.toVCtx = params.reverse)
    (hRecIff : (isRec ≠ 0#32) ↔ isRecB = true) (hImpIff : (isImp ≠ 0#32) ↔ isImpredB = true)
    (hKIff : (isK ≠ 0#32) ↔ isKB = true) (hPrjIff : (hasPrj ≠ 0#32) ↔ hasProjsB = true)
    (hEtaIff : (hasEta ≠ 0#32) ↔ hasEtaB = true) (hLEIff : (hasLE ≠ 0#32) ↔ hasLEB = true)
    (hNzIff : (isNz ≠ 0#32) ↔ isNotZeroB = true)
    (hKeq : isKB = lkIt.isK) (hLEeq : hasLEB = lkIt.hasLargeElim)
    (hResTr : lkLevelToVLevel lps uRes = some resLvl)
    (hImpZero : isImpredB = true → resLvl.IsZero)
    (hIsKArity : isKB = true → ∀ c ∈ lkIt.ctors, v2ForallArity c.type ≤ nparams.toNat)
    (hNoRecDom : isRecB = false → ∀ c ∈ lkIt.ctors, ∀ d, v2Obs_inForallDom c.type d →
      v2Obs_lkExprHasOcc lkIt.name d = false)
    (hIndTr : TrExprS env lkenv lps .empty lkIt.type
      (VExpr.foralls (params ++ indices) (.sort resLvl)))
    (hHook : V2IndObsHookGuard env lkenv lps nparams.toNat lkIt)
    (hNonLit :
      lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
      lkNameToVName lkIt.name ≠ vNameChar ∧ lkNameToVName lkIt.name ≠ vNameListNil ∧
      lkNameToVName lkIt.name ≠ vNameListCons ∧ lkNameToVName lkIt.name ≠ vNameCharOfNat ∧
      lkNameToVName lkIt.name ≠ vNameStringOfList)
    (hProjNoOcc :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ {Δ' sname idx e e' eTy projE projTy},
        TrExprS (vd0.addIndTypes env)
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps Δ' e e' →
        vd0.hasIndOcc e' = false →
        TrProj (vd0.addIndTypes env)
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps.length Δ'.toVCtx
          sname idx e' eTy projE projTy →
        vd0.hasIndOcc projE = false)
    (hB8Ctors : ∀ c ∈ lkIt.ctors, tcBound8Expr c.type = true ∧ v2ObsExprNoLet c.type = true)
    (hCtorLvls :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ c ∈ lkIt.ctors, ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
        LkExprLevelsBound (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps))
          (vd0.addIndTypes env) lps (fun j => us.getD j 0) c.type)
    (hParamAl : V2IndObsCtorParamAlign env lkenv lps lkIt params indices resLvl isKB hasLEB)
    (hPosWhnfAll :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      f0PosWhnfAllFields (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)) (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps parFids vd0 lkIt)
    (hCanonHooks : ∀ (vCtors : List VInductCtor),
      vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name) →
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      V2IndObsCanonHooksOk env vd)
    (hParDomTr : ∀ (k : Nat) (hk : k < nparams.toNat) (hkf : k < parFids.length) (ptyE : LkExpr),
      plan (parFids[k]'hkf) = some (.cdecl ptyE) →
      lkExprLC ptyE ∧
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps
        ⟨((parFids.take k).zip (params.take k)).reverse.map (fun p => (some p.1, .vlam p.2))⟩
        ptyE (params[k]'(by omega)))
    (hRnNe : rn ≠ 0#64) (hLvNe : lv ≠ 0#64) (hRlNe : rl ≠ 0#64) (hIcNe : ic ≠ 0#64)
    (hElNe : elimLvl ≠ 0#64) :
    ∀ (k : Nat) {cs seen_n ngIdx : BitVec 64} {rc te : BitVec 32}
      {ta seen : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap} {td : LkDecodeTcStateData}
      {csRem : List LkConstructor} {vDone : List VInductCtor} {m : Mem 64},
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      let envInd := vd0.addIndTypes env
      let budInd := addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)
      let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
      let Rrest := bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
        (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
          (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest)))))
      let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
      let Ftail := cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
        cell64 (st + 96#64) lv ⋆ cell64 (st + 120#64) elimLvl ⋆
        cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 144#64) isK ⋆
        cell (t := i32) (st + 152#64) hasEta ⋆ cell (t := i32) (st + 160#64) isRec ⋆
        cell64 (st + 208#64) nparams ⋆ cell64 (st + 224#64) 0#64 ⋆ cell64 (st + 232#64) 0#64 ⋆
        cell64 (st + 240#64) 0#64 ⋆ cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 256#64) 0#64 ⋆
        cell64 (st + 264#64) 0#64 ⋆ array64 (st + 400#64) idx0 ⋆ array64 (st + 528#64) min0 ⋆
        array64 (st + 1040#64) added ⋆ v2ObsRecScratchMem st F
      k = csRem.length →
      ∀ (_hSum : seen_n.toNat + csRem.length = lkIt.ctors.length),
      lkIt.ctors.drop seen_n.toNat = csRem →
      ta.length = 32 → seen.length = 64 →
      LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty) csRem cs →
      HeapReach H (rcSupp Rkeep) cs →
      LiveLpsIn H lparams lps → HeapReach H (rcSupp Rkeep) lparams →
      LkInductiveType.Realizes H LkPersistMap.empty lkIt indType →
      HeapReach H (rcSupp Rkeep) indType →
      LiveNameIn H indName lkIt.name → HeapReach H (rcSupp Rkeep) indName →
      LiveExprIn H origTy lkIt.type → HeapReach H (rcSupp Rkeep) origTy →
      LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
        lkIt.ctors ctors → HeapReach H (rcSupp Rkeep) ctors →
      LiveNameIn H ngPfx lkKernelFreshName →
      LiveNameIn H rn (LkName.str lkIt.name "rec".toUTF8.toList) → HeapReach H (rcSupp Rkeep) rn →
      LiveLevelsIn H lv (lps.map LkLevel.param) → HeapReach H (rcSupp Rkeep) lv →
      LiveLevelIn H rl uRes → HeapReach H (rcSupp Rkeep) rl →
      LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)) → HeapReach H (rcSupp Rkeep) ic →
      ((hasLEB = false ∧ elimLvl = 1#64 ∧ LiveLevelIn H elimLvl .zero) ∨
       (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ LiveLevelIn H elimLvl (.param uNm))) →
      HeapReach H (rcSupp Rkeep) elimLvl →
      (∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
        LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
        v2FvarInLctx H lctxN (parFids[j]'hjf) ∧ HeapReach H (rcSupp Rkeep) (par[j]'hjl)) →
      V2IndObsParLctxOk env lkenv lps params H lctxN par →
      (∀ j (hj : j < seen_n.toNat) (hjl : j < seen.length),
        LiveNameIn H (seen[j]'hjl) (lkIt.ctors[j]'(by omega)).name ∧
        HeapReach H (rcSupp Rkeep) (seen[j]'hjl)) →
      (rc = 0#32 →
        ngIdx.toNat + 2700000 + csRem.length * (64 * 257) ≤ 0xFFFFFFFF ∧
        (∀ p ∈ (s3PlanCtors lkKernelFreshName lkIt.name parFids ngIdx.toNat csRem).1,
          plan p.1 = some (.cdecl p.2)) ∧
        vDone.length = seen_n.toNat ∧
        ((lkIt.ctors.take seen_n.toNat).map LkConstructor.name).Nodup ∧
        (∀ c ∈ lkIt.ctors.take seen_n.toNat,
          lkenv.find? c.name = none ∧ c.name ≠ lkIt.name ∧
          lkNameToVName c.name ≠ (lkNameToVName lkIt.name).mkRec) ∧
        (∀ ci (h1 : ci < seen_n.toNat) (h2 : ci < vDone.length),
          V2IndObsCtorChecked (fun j => j ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps lkIt
            params indices resLvl (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB hasLEB
            (lkIt.ctors[ci]'(by omega)) (vDone[ci]'h2)) ∧
        V2IndObsEnvTableAligned m ed lkenvTmp ∧
        v2ObsEnvSlotsMatch H ed lkenvTmp ∧ v2ObsLctxAllCdecl H lctxN ∧
        v2ObsLctxFreshAt lkKernelFreshName ngIdx H lctxN ∧ v2ObsLctxNoDup H lctxN ∧
        v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps lkKernelFreshName H lctxN sh Δpar ∧
        v2ObsLctxMatchesPlan plan H lctxN ∧
        v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H envRaw
          ed lctxN td ∧
        (∃ (v_td : BitVec 64) (d : Nat), d ≤ 2 ∧ ed.ver = v_td + BitVec.ofNat 64 d ∧
          td.envVer = lkTcEnvVerTag envRaw v_td)) →
      V2IndObsEnvTableAligned m ed lkenvTmp → v2ObsEnvSlotsMatch H ed lkenvTmp →
      v2ObsLctxAllCdecl H lctxN →
      v2IndTcPre st rt pool envRaw stRaw sh sn te H ext ed td lctxN (bagAdd (v2BagOfOptPtr ngPfx)
        Rrest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen Ftail)) m →
      v2IndCheckCtorsLoop (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt
        (v2IndCheckCtorsEnd (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt
          (fun r m3 => r.1 = 0#32 →
            (∃ vCtors : List VInductCtor,
              v2Stage3CheckOkCastB (fun j => j ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps
                lkIt params indices resLvl vCtors (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB
                hasLEB ∧
              V2IndObsWireSt3 env lkenv rt pool st lps lkIt params indices resLvl vCtors
                (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m3) ∧
            (∀ envRaw' H3' ext3' ed3' R_c R_e,
              (cell64 (st + 16#64) envRaw' ⋆ R_c) m3 → sfSafeEnvInv (H3', ext3') envRaw' ed3' →
              (ed3'.mem (H3', ext3') envRaw' ⋆ R_e) m3 → v2ObsEnvMetaMatch ed3' lkenv)))
        k cs seen_n rc m := by
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  let envInd := vd0.addIndTypes env
  let budInd := addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  let Rrest := bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
    (bagAdd (v2BagOfOptPtr rn) (bagAdd (v2BagOfOptPtr rl)
      (bagAdd (v2BagOfOptPtr ic) (bagAdd (v2BagOfOptPtr lv) rest)))))
  let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
  let Ftail := cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
    cell64 (st + 96#64) lv ⋆ cell64 (st + 120#64) elimLvl ⋆
    cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 144#64) isK ⋆
    cell (t := i32) (st + 152#64) hasEta ⋆ cell (t := i32) (st + 160#64) isRec ⋆
    cell64 (st + 208#64) nparams ⋆ cell64 (st + 224#64) 0#64 ⋆ cell64 (st + 232#64) 0#64 ⋆
    cell64 (st + 240#64) 0#64 ⋆ cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 256#64) 0#64 ⋆
    cell64 (st + 264#64) 0#64 ⋆ array64 (st + 400#64) idx0 ⋆ array64 (st + 528#64) min0 ⋆
    array64 (st + 1040#64) added ⋆ v2ObsRecScratchMem st F
  have hL12 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hIsSc := hL12.1.2.2.1; have hGet := hL12.1.2.2.2.2.1
  have hCtorNm := hL12.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCtorTy := hL12.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro k; induction k with
  | zero =>
    intro cs seen_n ngIdx rc te ta seen H ext td csRem vDone m
    dsimp only
    intro hk hSum hDrop htaL hseenL hCsL _ hLpsL hLpsR hIndT hIndTR hIndNm hIndNmR hOrigL
      hOrigR hCtorsL hCtorsR hPfx hRnL hRnR hLvL hLvR hRlL hRlR hIcL hIcR hElL hElR hParF hParOk
      hSeenL hOk0 hAl hSlot hCd hPre
    have hNil : csRem = [] := List.eq_nil_of_length_eq_zero hk.symm
    subst hNil; cases hCsL
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc mx => sc = 1#32 ∧ mx = m) hIsSc
      (by dsimp only [lkIsScalarSpec]; simp [isTaggedScalar])) fun sc mx ⟨hsc, hmx⟩ => ?_
    cases hsc; cases hmx
    refine ⟨Or.inl (by decide), f0_checkCtors_end deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
      hIndAbs hMetaBase hCleanIt hNonLit hIndNm hIndNmR hAl hSlot hCd
      (fun h0 => (hOk0 h0).2.2.2.2.2.2.2.2.2.2.2.2.2.2) hPre
      fun hrc0 H3 ed3 m3 hLe3 hPre3 hAl3 => ?_⟩
    obtain ⟨hngB, _, hvL, hNmsNd, hCtFr, hEach, _, _, _, hFr, hNdL, _, _, _, _⟩ := hOk0 hrc0
    exact f0_checkCtors_zero_assemble hFresh hNd hIndAbs hRecAbs hPiSort hst192 hst2352 hst2480
      hnpLe hniLe hParLen hIdxLen hncEq hncLe hparL htaL hseenL haddL hidxL hminL hFidsL
      (by simp at hSum; exact hSum) hRecIff hImpIff hKIff hPrjIff hEtaIff hLEIff hNzIff hKeq hLEeq
      hResTr hIndTr hHook hCanonHooks hRnNe hLvNe hRlNe hIcNe hElNe (by omega)
      hvL hNmsNd hCtFr hEach hPre.2.2.2.2.2.2.2.1 hFr hNdL hLpsL hLpsR hIndT hIndTR hIndNm hIndNmR
      hOrigL hOrigR hCtorsL hCtorsR hPfx hRnL hRnR hLvL hLvR hRlL hRlR hIcL hIcR hElL hElR hParF
      hParOk hSeenL hLe3 hPre3 hAl3
  | succ k ih =>
    intro cs seen_n ngIdx rc te ta seen H ext td csRem vDone m
    dsimp only
    intro hk hSum hDrop htaL hseenL hCsL hCsR hLpsL hLpsR hIndT hIndTR hIndNm hIndNmR
      hOrigL hOrigR hCtorsL hCtorsR hPfx hRnL hRnR hLvL hLvR hRlL hRlR hIcL hIcR hElL hElR hParF
      hParOk hSeenL hOk0 hAl hSlot hCd hPre
    cases csRem with
    | nil => simp at hk
    | cons c0 csTl =>
      · obtain ⟨c0P, tlP, hCsCtor, hC0R, hTlR⟩ := hCsL
        unfold v2IndCheckCtorsLoop
        refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc mx => sc = 0#32 ∧ mx = m) hIsSc
          (by dsimp only [lkIsScalarSpec]; rw [hCsCtor.2.1]; exact ⟨rfl, rfl⟩))
          fun sc mx ⟨hsc, hmx⟩ => ?_
        cases hsc; cases hmx
        by_cases hrc0 : rc = 0#32
        · subst hrc0; rw [ite_eq_left ⟨rfl, rfl⟩]
          obtain ⟨hngB, hPlanSub, hvL, hNmsNd, hCtFr, hEach, _, _, _, hFr, hNdL, hLctxOk, hMatchP,
            hRdy, _⟩ := hOk0 rfl
          have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
          have hLh0 := lkTwoZoneExt_to_liveHeapInv (by fperm hm0)
            hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
          have ⟨eC0, _, _, hGetC0⟩ :=
            v2_ctor_obj_cell64 (rt := rt) hCsCtor (k := 0) (by simp) (by simp)
          have ⟨eTl, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hCsCtor (k := 1) (by simp) (by simp)
          refine v2Call1_mono (v2Obs_call1_of_has (k := fun r mx => r = c0P ∧ mx = m) hGet
            (hGetC0 (by decide) m hLh0 _ _ ⟨rfl, rfl⟩)) fun cn mx ⟨hcn, hmx⟩ => ?_
          cases hcn; cases hmx
          obtain ⟨cnmP, t0P, hcC0, hCnmL, hT0L⟩ := hC0R
          have ⟨eNm, _, hGetNm, _⟩ :=
            v2_ctor_obj_cell64 (rt := rt) hcC0 (k := 0) (by simp) (by simp)
          have ⟨eTy, _, hGetTy, _⟩ :=
            v2_ctor_obj_cell64 (rt := rt) hcC0 (k := 1) (by simp) (by simp)
          refine v2Call1_mono (v2Obs_call1_of_has (k := fun r mx => r = cnmP ∧ mx = m) hCtorNm
            (hGetNm m hLh0 _ _ ⟨rfl, rfl⟩)) fun cnm mx ⟨hnm, hmx⟩ => ?_
          cases hnm; cases hmx
          refine v2Call1_mono (v2Obs_call1_of_has (k := fun r mx => r = t0P ∧ mx = m) hCtorTy
            (hGetTy m hLh0 _ _ ⟨rfl, rfl⟩)) fun t0 mx ⟨ht0, hmx⟩ => ?_
          cases ht0; cases hmx
          have hCnmR : HeapReach H (rcSupp Rkeep) cnmP :=
            TwoZoneReach.step (TwoZoneReach.step hCsR eC0) eNm
          have hT0R : HeapReach H (rcSupp Rkeep) t0P :=
            TwoZoneReach.step (TwoZoneReach.step hCsR eC0) eTy
          have hTlR' : HeapReach H (rcSupp Rkeep) tlP := TwoZoneReach.step hCsR eTl
          have hSnLt : seen_n.toNat < lkIt.ctors.length := by simp at hSum; omega
          have hc0Eq : lkIt.ctors[seen_n.toNat]'hSnLt = c0 := by
            have h1 := List.drop_eq_getElem_cons hSnLt
            rw [hDrop] at h1; exact (List.cons.inj h1).1.symm
          have hc0Mem : c0 ∈ lkIt.ctors := hc0Eq ▸ List.getElem_mem hSnLt
          refine f0_checkCtors_dup_and_fresh deps api hL2Sub ro rt pool hL1Le hB128 hL1Wf hSemM
            hSemA hseenL hSnLt hncLe hCnmL hCnmR hRnL hRnR hSeenL hAl hPre
            (fun rcE hrcE => f0_checkCtors_end deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
              hIndAbs hMetaBase hCleanIt hNonLit hIndNm hIndNmR hAl hSlot hCd
              (fun h => absurd h hrcE) hPre (fun h => absurd h hrcE))
            fun hNotDup hc0Fresh hc0NeInd hc0NeRec => ?_
          -- Step 3: `f0_ctorOnFresh_walk` (`0` TC hyps!)
          let ng1Nat := (s3PlanFieldLoop lkKernelFreshName lkIt.name ngIdx.toNat 64
            (s3PlanPeelParams parFids c0.type)).2
          have hPlanC0 : ∀ p ∈ (s3PlanFieldLoop lkKernelFreshName lkIt.name ngIdx.toNat 64
              (s3PlanPeelParams parFids c0.type)).1, plan p.1 = some (.cdecl p.2) :=
            fun p hp => hPlanSub p (List.mem_append_left _ hp)
          have hPlanTl : ∀ p ∈ (s3PlanCtors lkKernelFreshName lkIt.name parFids ng1Nat csTl).1,
              plan p.1 = some (.cdecl p.2) :=
            fun p hp => hPlanSub p (List.mem_append_right _ hp)
          have hSn1 : (seen_n + 1#64).toNat = seen_n.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hLiftAll := fun {H' : LkHeapMap} hLe =>
            f0_checkCtors_liftAll (ed := ed) hParLen hFidsL hSnLt hSn1 hc0Eq hseenL
              hPre.2.2.2.2.2.2.2.1 hTlR hTlR' hLpsL hLpsR hIndT hIndTR hIndNm hIndNmR hOrigL
              hOrigR hCtorsL hCtorsR hPfx hRnL hRnR hLvL hLvR hRlL hRlR hIcL hIcR hElL hElR
              hParF hParOk hCnmL hCnmR hSeenL (H' := H') hLe
          refine f0_ctorOnFresh_walk deps api hL2Sub ro rt pool hL1Le hB128 hL1Wf hSemM hSemA
            hMonoSemAt hEnv hPlanWf hPlanS7 hPlanSent hNd hst192 hnpLe hniLe hParLen hIdxLen
            hparL htaL hseenL (by omega) hFidsL hParFidsNd hΔparEntries hΔparToV
            (by simp at hngB; omega) hImpIff hPrjIff hLEIff hResTr hImpZero
            (fun hkB => hIsKArity hkB c0 hc0Mem) (fun hnr => hNoRecDom hnr c0 hc0Mem)
            hNonLit hProjNoOcc hMetaTmp hc0Mem (hB8Ctors c0 hc0Mem) (hCtorLvls c0 hc0Mem)
            hParamAl hPosWhnfAll hParDomTr rfl hPlanC0 hLpsL hLpsR hPfx hIndNm hIndNmR hIcL
            hIcR hRlL hRlR hCsCtor hCsR hT0L hT0R hParF hAl hSlot hCd hFr hNdL hLctxOk hMatchP
            hRdy hPre
            (fun rcE te' H' ext' td' m' hrcE hLe' hPre' =>
              have ⟨_, _, _, _, _, _, hIndNm', hIndNmR', _, _, _, _, _, _, _, _, _, _, _, _, _,
                _, _, _, _, _⟩ := hLiftAll hLe'
              have hWf' := hPre'.2.2.2.2.2.2.2.2.1.1.1
              have hShR' : sh ≠ 1#64 → HeapReach H (rcSupp (bagAdd ed.bag Rkeep)) sh :=
                pl_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 fun q hq => by
                  simp only [Rkeep, bagAdd]; omega
              f0_checkCtors_end deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hIndAbs
                hMetaBase hCleanIt hNonLit hIndNm' hIndNmR'
                (v2Obs_al_of_tcPre hPre hPre' (hLe'.anti fun _ => heapReach_mono_roots
                  fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hAl)
                (v2Obs_envSlotsMatch_mono (R := Rkeep) hPre.2.2.2.1 hWf' hLe' hSlot)
                (v2Obs_lctxAllCdecl_mono hLe' hPre.2.2.2.2.2.2.2.1 hShR' hCd)
                (fun h => absurd h hrcE) hPre' (fun h => absurd h hrcE))
            (fun rc2 ng' te' ta' H' ext' td' m' hrc2 hta' hLe' hPre' =>
              have ⟨hTlR1, hTlRk1, hLps1, hLpsR1, hIndT1, hIndTR1, hIndNm1, hIndNmR1, hOrig1,
                hOrigR1, hCtors1, hCtorsR1, hPfx1, hRn1, hRnR1, hLv1, hLvR1, hRl1, hRlR1, hIc1,
                hIcR1, hEl1, hElR1, hParF1, hParOk1, hSeen1⟩ := hLiftAll hLe'
              have hWf' := hPre'.2.2.2.2.2.2.2.2.1.1.1
              have hShR' : sh ≠ 1#64 → HeapReach H (rcSupp (bagAdd ed.bag Rkeep)) sh :=
                pl_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 fun q hq => by
                  simp only [Rkeep, bagAdd]; omega
              ih (cs := tlP) (seen_n := seen_n + 1#64) (ngIdx := ng') (rc := rc2) (te := te')
                (ta := ta') (seen := seen.set seen_n.toNat cnmP) (H := H') (ext := ext')
                (td := td') (csRem := csTl) (vDone := vDone) (m := m')
                (by simpa using hk) (by simp at hSum; omega)
                (by rw [hSn1]; have h1 := List.drop_eq_getElem_cons hSnLt; rw [hDrop] at h1
                    exact (List.cons.inj h1).2.symm)
                hta' (by simp [hseenL])
                hTlR1 hTlRk1 hLps1 hLpsR1 hIndT1 hIndTR1 hIndNm1 hIndNmR1 hOrig1 hOrigR1
                hCtors1 hCtorsR1 hPfx1 hRn1 hRnR1 hLv1 hLvR1 hRl1 hRlR1 hIc1 hIcR1 hEl1 hElR1
                hParF1 hParOk1 hSeen1 (fun h => absurd h hrc2)
                (v2Obs_al_of_tcPre hPre hPre' (hLe'.anti fun _ => heapReach_mono_roots
                  fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hAl)
                (v2Obs_envSlotsMatch_mono (R := Rkeep) hPre.2.2.2.1 hWf' hLe' hSlot)
                (v2Obs_lctxAllCdecl_mono hLe' hPre.2.2.2.2.2.2.2.1 hShR' hCd) hPre')
            (fun vC ng' te' ta' H' ext' td' m' hta' hng'Nat hLe' hChk hAl' hSl' hCd' hFr' hNd'
              hLctx' hMp' hRdy' hVer' hPre' => ?_)
          have ⟨hTlR1, hTlRk1, hLps1, hLpsR1, hIndT1, hIndTR1, hIndNm1, hIndNmR1, hOrig1,
            hOrigR1, hCtors1, hCtorsR1, hPfx1, hRn1, hRnR1, hLv1, hLvR1, hRl1, hRlR1, hIc1,
            hIcR1, hEl1, hElR1, hParF1, hParOk1, hSeen1⟩ := hLiftAll hLe'
          have hDrop' : lkIt.ctors.drop (seen_n + 1#64).toNat = csTl := by
            rw [hSn1]; have h1 := List.drop_eq_getElem_cons hSnLt; rw [hDrop] at h1
            exact (List.cons.inj h1).2.symm
          have hTake' : lkIt.ctors.take (seen_n + 1#64).toNat =
              lkIt.ctors.take seen_n.toNat ++ [c0] := by
            rw [hSn1, List.take_succ_eq_append_getElem hSnLt, hc0Eq]
          have hng'B : ng'.toNat + 2700000 + csTl.length * (64 * 257) ≤ 0xFFFFFFFF := by
            have hFldB := f0_s3PlanFieldLoop_le lkKernelFreshName lkIt.name 64 ngIdx.toNat
              (s3PlanPeelParams parFids c0.type)
            simp only [List.length_cons] at hngB; omega
          refine ih (cs := tlP) (seen_n := seen_n + 1#64) (ngIdx := ng') (rc := 0#32)
            (te := te') (ta := ta') (seen := seen.set seen_n.toNat cnmP) (H := H') (ext := ext')
            (td := td') (csRem := csTl) (vDone := vDone ++ [vC]) (m := m')
            (by simpa using hk) (by simp at hSum; omega) hDrop' hta' (by simp [hseenL])
            hTlR1 hTlRk1 hLps1 hLpsR1 hIndT1 hIndTR1 hIndNm1
            hIndNmR1 hOrig1 hOrigR1 hCtors1 hCtorsR1 hPfx1 hRn1 hRnR1 hLv1 hLvR1 hRl1 hRlR1
            hIc1 hIcR1 hEl1 hElR1 hParF1 hParOk1 hSeen1
            (fun _ => ⟨hng'B, hng'Nat.symm ▸ hPlanTl, by simp [hvL, hSn1], by
                rw [hTake', List.map_append, List.map_singleton, List.nodup_append]
                refine ⟨hNmsNd, List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩,
                  fun a ha b hb hEq => ?_⟩
                rcases List.mem_singleton.mp hb with rfl
                obtain ⟨c', hc', hEq'⟩ := List.mem_map.mp ha
                obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc'
                have hjLt : j < seen_n.toNat := by simp at hj; omega
                rw [List.getElem_take] at hEq'
                exact hNotDup j (Nat.zero_le _) (by simp; omega) (by
                  simp only [List.getElem_map, List.getElem_take]; exact hEq'.trans hEq),
              fun c hc => by
                rw [hTake'] at hc; rcases List.mem_append.mp hc with h1 | h2
                · exact hCtFr c h1
                · rcases List.mem_singleton.mp h2 with rfl
                  exact ⟨hc0Fresh, hc0NeInd, hc0NeRec⟩,
              fun ci h1 h2 => by
                by_cases hciOld : ci < seen_n.toNat
                · rw [List.getElem_append_left (by omega)]
                  exact hEach ci hciOld (by omega)
                · have hciEq : ci = seen_n.toNat := by omega
                  subst hciEq
                  have hIdxEq : seen_n.toNat - vDone.length = 0 := by omega
                  rw [List.getElem_append_right (by omega)]
                  simp only [hIdxEq, List.getElem_cons_zero, hc0Eq]; exact hChk,
              hAl', hSl', hCd', hFr', hNd', hLctx', hMp', hRdy',
              ⟨ed.ver, 0, by omega, by simp, hVer'⟩⟩)
            hAl' hSl' hCd' hPre'
        · rw [ite_eq_right (fun h => hrc0 h.2)]
          exact f0_checkCtors_end deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hIndAbs
            hMetaBase hCleanIt hNonLit hIndNm hIndNmR hAl hSlot hCd (fun h => absurd h hrc0)
            hPre (fun h => absurd h hrc0)

#assert_std3 f0_leOn_s3
#assert_std3 f0_leOn_incAtN
#assert_std3 f0_checkCtors_loop

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcStage3Loop
