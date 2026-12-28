/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireStage3b
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseStages
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseSafe
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseInd
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs End-to-End Wire — Compiled Stage-3 (`V2IndObsWireSt2 → V2IndObsWireSt3`, `0` `hNonEasy`)
  (`SingleFile/UnivV2IndObsWireStage3`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`v2ObsWire_stage3_check_ctors_castB` & `v2ObsWire_stage3_check_ctors` (`0` `hNonEasy`,
   `0` `hSync`, `0` `hFieldBr`!):**
   constructively lifts `V2IndObsWireSt2` → `v2Stage3CheckOkCastB` / `v2Stage3CheckOk` ∧
   `V2IndObsWireSt3` directly on real compiled `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro`
   by:
   - running `v2Obs_checkCtors_walk` inside `ws3_posEnv` (discharged by
     `v2ObsWire_posEnv_stage3Callees` + `v2ObsWire_checkPositivity_of_canon` with **ZERO
     `hNonEasy`**!),
   - lifting `v2IndCheckCtorsSpec (ws3_posEnv Γc ...)` back to `v2IndCheckCtorsSpec Γc` via
     `ws3_lift_checkCtorsLoop` + `ws3_lift_teleLoop` + `ws3_lift_checkCtorsEnd`, threading
     `v2ObsCtorTypeClean`, `v2ObsEnvSlotsMatch`, `v2ObsEnvMetaMatch`, `v2ObsLctxAllCdecl`,
     `v2ObsLctxFreshAt`, `v2ObsLctxNoDup`, `v2ObsWireS3CacheReady` (`c2`/`c3` WHNF + all-5-cache
     `c0`..`c4` `.letE`-freedom + `tdCicOk`), and exact `ed.ver` / `td.envVer` tracking
     (`1 ≤ d ≤ 3`),
   - extracting `∀ vC ∈ vCtors, ∀ k hk, vd.IsPosField k (vC.fields[k]'hk)` directly from
     `v2Stage3CheckOkCastB` via `v2ObsWire_isPosField_of_wfCastB`!
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsWireStage3 leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireStage3

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open Env.QuotProofs (trExprS_mono_env)
open TypeChecker.EngineWpState
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivTcDefEqDeltaWpBase (liveExprIn_liveObjAtH)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcFullCicBase (TcCastMeta TcInferPreCastB TrExprCohSub lkExprLC lkExprLC_of_live_data_zero
  LkExprLevelsBound)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSoundCtors UnivV2SimpleIndSoundTop UnivV2SimpleIndExtractTop
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeTcAdapters
open UnivV2SimpleIndSafeChecks1 UnivV2SimpleIndSafeCheckCtorsBase
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage1Loop
open UnivV2IndObsStage1Walk UnivV2IndObsStage12 UnivV2IndObsStage3Base UnivV2IndObsStage3Pos
open UnivV2IndObsStage3Walk UnivV2IndObsStage3TeleBase UnivV2IndObsStage3Main
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe UnivV2IndObsCalleesCloseStages
open UnivV2SoundStepLeafCloseInd
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnfCore
open UnivV2IndObsFieldBridgeC1 UnivV2IndObsFieldBridgeClean
open UnivV2IndObsWireBase UnivV2IndObsWireEnv UnivV2IndObsWireTcVer UnivV2IndObsWirePos
open UnivV2IndObsWireStage3a UnivV2IndObsWireStage3b
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Pure-Data Stage-3 Postcondition, Dup-Scan, & Epilogue Lifters -/

public section

/-- Pure-data postcondition for compiled Stage 3 (`lk_v2_ind_check_ctors`). -/
@[expose] def ws3DataPost (rt pool st : BitVec 64) (lkenv : LkEnv) : Post [i32] :=
  fun r m3 => r.1 = 0#32 →
    ∀ envRaw stRaw lh H3 ext3 ed3 (td3 : LkDecodeTcStateData) lctxN3 R_c R_e R_t,
      (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 168#64) lh ⋆
       cell64 (st + 4912#64) stRaw ⋆ R_c) m3 →
      LkLiveHeapInv rt H3 m3 → sfSafeEnvInv (H3, ext3) envRaw ed3 →
      LiveLctxChainMemSafe H3 lctxN3 lh →
      (ed3.mem (H3, ext3) envRaw ⋆ R_e) m3 →
      (td3.mem (H3, ext3) stRaw rt pool envRaw ⋆ R_t) m3 →
      v2ObsEnvSlotsMatch H3 ed3 lkenv ∧ v2ObsLctxAllCdecl H3 lctxN3 ∧
      ∃ (v_td : BitVec 64) (d : Nat), 1 ≤ d ∧ d ≤ 3 ∧
        ed3.ver = v_td + BitVec.ofNat 64 d ∧ td3.envVer = lkTcEnvVerTag envRaw v_td

private theorem ws3_leOn_incAtN {S : BitVec 64 → Prop} {H : LkHeapMap} {px : BitVec 64} :
    LkHeapLeOn S H (H.incAtN px 1) := fun q o _ hq => by
  unfold LkHeapMap.incAtN
  cases hpx : H px with
  | none => exact ⟨o, hq, rfl, rfl, rfl, rfl⟩
  | some op =>
    by_cases hqp : q = px
    · subst hqp; rw [hq] at hpx; cases hpx
      have hf : (lkIncRcN o.hdr 1).tag = o.hdr.tag ∧
          (lkIncRcN o.hdr 1).other = o.hdr.other ∧
          (lkIncRcN o.hdr 1).csSz = o.hdr.csSz := by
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

/-- Lifts `v2IndCtorDupLoop` from `ws3_posEnv` to `Γc`. -/
theorem ws3_lift_dupLoop {Γc : Env}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop} {lkenvTmp : LkEnv}
    {rt pool st seen_n cnm : BitVec 64} {seen : List (BitVec 64)}
    {cNm : LkName} {H : LkHeapMap} {ext : AllocMap} {R : Bag} {F : Mem 64 → Prop}
    (hConj : v2ObsEnvConj Γc)
    (hNameEq : Γc.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hInv : v2HeapInv H R) (hSeenL : seen.length = 64)
    (hSeenLive : ∀ j (_hj : j < seen_n.toNat) (hl : j < seen.length),
      ∃ nm, LiveNameIn H (seen[j]'hl) nm ∧ HeapReach H (rcSupp R) (seen[j]'hl))
    (hSnLe : seen_n.toNat ≤ 64)
    (hCnmL : LiveNameIn H cnm cNm) (hCnmR : HeapReach H (rcSupp R) cnm) :
    ∀ (kd : Nat) (sj : BitVec 64) (m : Mem 64) (k1 k2 : BitVec 32 → Mem 64 → Prop),
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 (st + 8#64) pool ⋆
        array64 (st + 1584#64) seen ⋆ F) m →
      (∀ drc, k1 drc m → k2 drc m) →
      v2IndCtorDupLoop (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) st seen_n cnm k1 kd sj m →
      v2IndCtorDupLoop Γc st seen_n cnm k2 kd sj m := by
  intro kd; induction kd with
  | zero => intro sj m k1 k2 _ hK ⟨h1, h2⟩; exact ⟨h1, hK 0#32 h2⟩
  | succ kd ih =>
    intro sj m k1 k2 hm hK hW
    unfold v2IndCtorDupLoop at hW ⊢
    by_cases hlt : sj.ult seen_n = true
    · rw [ite_eq_left hlt] at hW ⊢
      have hsjLt : sj.toNat < seen_n.toNat := by simpa [BitVec.ult] using hlt
      have hArrLt : sj.toNat < seen.length := by omega
      have hAddr : st + 1584#64 + sj * 8#64 = st + 1584#64 + BitVec.ofNat 64 (sj.toNat * 8) :=
        congrArg (st + 1584#64 + ·) (BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_mul]))
      obtain ⟨Rs, hS1, _⟩ := v2Obs_array64_split_idx seen (st + 1584#64) sj.toNat hArrLt 0#64
      refine ws3_rd64_eq (by fperm hm) hW fun hW1 => ?_
      refine ws3_rd64_eq (by rw [hAddr]; have h1 := hm; rw [hS1] at h1; fperm h1) hW1 fun hW2 => ?_
      obtain ⟨nmj, hNmjL, hNmjR⟩ := hSeenLive sj.toNat hsjLt hArrLt
      have hUp1 := v2Obs_upNameAt_of_twoZone hInv (by fperm hm) hNmjL hNmjR
      have hUp2 := v2Obs_upNameAt_of_twoZone hInv (by fperm hm) hCnmL hCnmR
      have hRo : v2Call1 Γc "lk_name_eq" [i64, i64, i64] i32 (pool, seen[sj.toNat]'hArrLt, cnm, ())
          (fun _ m' => m' = m) m :=
        v2Obs_call1_of_has hNameEq ⟨nmj, cNm, hUp1, hUp2, rfl⟩
      refine ws3_ro1 hConj (by decide) (by decide) (by decide) hW2 hRo fun eq hW3 => ?_
      by_cases heq : eq ≠ 0#32
      · rw [ite_eq_left heq] at hW3 ⊢; exact hK 13#32 hW3
      · rw [ite_eq_right heq] at hW3 ⊢; exact ih (sj + 1#64) m k1 k2 hm hK hW3
    · rw [ite_eq_right hlt] at hW ⊢; exact hK 0#32 hW

/-- Lifts `v2IndCheckCtorsEnd` (`lk_env_erase`) from `ws3_posEnv` to `Γc` with `ws3DataPost`. -/
theorem ws3_lift_checkCtorsEnd
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hConj : v2ObsEnvConj (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro))
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    {lkenv : LkEnv} {lps : List LkName} {lkIt : LkInductiveType}
    {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx ngIdx nindices lparams origTy ctors
      rl rn : BitVec 64} {te isImp hasPrj hasLE rc : BitVec 32}
    {par ta seen lctxN : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {Rown : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {P : Post [i32]}
    (hIndAbs : lkenv.find? lkIt.name = none)
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) indName)
    (hAl : V2IndObsEnvTableAligned m ed
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hSlot : v2ObsEnvSlotsMatch H ed
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hCd : v2ObsLctxAllCdecl H lctxN)
    (hVer : rc = 0#32 → ∃ (v_td : BitVec 64) (d : Nat), d ≤ 2 ∧
      ed.ver = v_td + BitVec.ofNat 64 d ∧ td.envVer = lkTcEnvVerTag envRaw v_td)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN Rown
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m)
    (hW : v2IndCheckCtorsEnd (ws3_posEnv (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) tdCicOk
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) rt pool st)
      st rt P rc m) :
    v2IndCheckCtorsEnd (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt
      (fun r m3 => P r m3 ∧ ws3DataPost rt pool st lkenv r m3) rc m := by
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
  unfold v2IndCheckCtorsEnd at hW ⊢
  refine ws3_rd64_eq (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0) hW fun hW1 => ?_
  refine ws3_rd64_eq (by
      unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0) hW1 fun hW2 => ?_
  refine ws3_rd64_eq (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0) hW2 fun hW3 => ?_
  let RnonE := bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) Rown)
  have hInvS : v2HeapInv H (bagAdd ed.bag RnonE) := by
    have hEq : bagAdd ed.bag RnonE = bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        Rown)) := by funext q; simp only [RnonE, bagAdd]; omega
    exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
  let Fer := td.mem (H, ext) stRaw rt pool envRaw ⋆
    v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F))
  have hFrE : LkExtFramed ext (ed.mem (H, ext) envRaw ⋆ Fer) := fun q c hq mx hmx =>
    hPre.2.2.2.2.2.2.2.2.2.2.1 q c hq mx (by unfold v2IndTcSliceMem; dsimp only [Fer] at hmx
                                             fperm hmx)
  have hmE : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed.mem (H, ext) envRaw ⋆ Fer) m := by
    unfold v2IndTcSliceMem at hm0; dsimp only [Fer]; fperm hm0
  have hIndR' : HeapReach H (rcSupp RnonE) indName :=
    heapReach_mono_roots (fun q hq => by simp only [RnonE, rcSupp, bagAdd] at hq ⊢; omega) hIndNmR
  obtain ⟨Qer, hQer, hker⟩ := v2ObsWire_envErase_of_canon deps api hL2Sub ro hL1Le hB128
    (ci := .axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩) rfl hIndAbs hPre.2.2.2.1
    hPre.2.2.2.2.2.1 hIndNm hIndR' hInvS hFrE hmE hAl hSlot
  refine ws3_c_conj hConj (by decide) (by decide) (by decide) hW3
    ⟨Qer, hQer, fun r m3 hq => hker r m3 hq⟩ fun _ m3 hP
      ⟨H3, ed3, hLe, _, hVer3, hEnv3, _, hInv3, _, hm3, _, hSlot3⟩ => ⟨hP, fun hrc0 => ?_⟩
  intro envRaw' stRaw' lh' H' ext' ed' td' lctxN' R_c R_e R_t hCells hLh' hEnv' hLc' hEd' hTd'
  have hEqEnv : envRaw' = envRaw :=
    Option.some.inj ((loadVal_cell64 (by fperm hCells)).symm.trans
      (loadVal_cell64 (by dsimp only [Fer] at hm3; unfold v2IndTcOuterMem at hm3; fperm hm3)))
  have hEqLh : lh' = lh :=
    Option.some.inj ((loadVal_cell64 (by fperm hCells)).symm.trans
      (loadVal_cell64 (by dsimp only [Fer] at hm3; unfold v2IndTcOuterMem sfLocalCtxMem at hm3
                          fperm hm3)))
  have hEqSt : stRaw' = stRaw :=
    Option.some.inj ((loadVal_cell64 (by fperm hCells)).symm.trans
      (loadVal_cell64 (by dsimp only [Fer] at hm3; unfold v2IndTcOuterMem sfCtxMem at hm3
                          fperm hm3)))
  subst envRaw'; subst lh'; subst stRaw'
  have hLh3 : LkLiveHeapInv rt H3 m3 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm3) hInv3.1.2.2.2.2.2.1
  have hLhR : lh ≠ 1#64 → HeapReach H (rcSupp RnonE) lh := fun hne =>
    heapReach_mono_roots (fun q hq => by simp only [RnonE, rcSupp, bagAdd] at hq ⊢; omega)
      (ws3_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 hne)
  have hLc3 : LiveLctxChainMemSafe H3 lctxN lh := by
    cases hPre.2.2.2.2.2.2.2.1 with
    | nil => exact .nil
    | cons hnin hc hent htl =>
      exact liveLctxChainMemSafe_mono_on hLe (heapClosed_reach H _)
        (hLhR (fun h1 => by rw [h1] at hc; exact absurd hc.2.1 (by decide)))
        (.cons hnin hc hent htl)
  have hCd3 := v2Obs_lctxAllCdecl_mono hLe hPre.2.2.2.2.2.2.2.1 hLhR hCd
  have hmEd3 : (ed3.mem (H3, ext) envRaw ⋆
      (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆ Fer)) m3 := by fperm hm3
  have hmTd3 : (td.mem (H3, ext) stRaw rt pool envRaw ⋆
      (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆ ed3.mem (H3, ext) envRaw ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
         (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
           (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)))) m3 :=
    sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H) (HB := H3))
      (by dsimp only [Fer] at hm3; fperm hm3 :
        (td.mem (H, ext) stRaw rt pool envRaw ⋆
          (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆ ed3.mem (H3, ext) envRaw ⋆
           v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
             (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
               (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)))) m3)
  have hEdEq := v2ObsWire_mem_envData_eq hEnv3 hEnv' hmEd3 hEd'
  have hTdEq := v2ObsWire_mem_tdEnvVer_eq hmTd3 hTd'
  obtain ⟨v_td, d, hdLe, hEdVer, hTdVer⟩ := hVer hrc0
  refine ⟨v2ObsWire_mem_envSlotsMatch_transfer hLh3 hLh' hEnv3 hEnv' hmEd3 hEd' hSlot3,
    (v2ObsWire_mem_lctxAllCdecl_transfer hLh3 hLh' hLc3 hLc' hCd3).2,
    v_td, d + 1, by omega, by omega, ?_, by rw [← hTdEq]; exact hTdVer⟩
  rw [← hEdEq.2.2.1, hVer3, hEdVer, BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]

end

/-! ## 2. Pure-Data Outer Constructor Loop Lift (`ws3_lift_checkCtorsLoop`) -/

private theorem ws3_lift_ctorOnFresh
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
    {lkenv : LkEnv} {lps : List LkName} {lkIt : LkInductiveType}
    {InBound : Nat → Prop} {budInd : VBudget} {envInd : Spec.VEnv} {okInd : List Nat → Prop}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    {st rt pool envRaw stRaw lh ln ngIdx nparams indName ic ngPfx nindices lparams origTy ctors
      rl rn cs c0P tlP seen_n cnm t0 : BitVec 64} {te isImp hasPrj hasLE : BitVec 32}
    {par ta seen lctxN : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {Rrest : Bag}
    {pfxNm : LkName} {t0E : LkExpr} {uRes : LkLevel} {parFids : List LkName}
    {F : Mem 64 → Prop} {m : Mem 64} {P : Post [i32]}
    {onNext1 onNext2 : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (hS3Tc : v2ObsWireS3TcSound L1Mod L2PlainMod semL2Plain ro rt pool InBound budInd envInd
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps okInd tdCicOk)
    (hMeta : v2ObsEnvMetaMatch ed
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hEnvNl : v2ObsEnvNoLet (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hIndAbs : lkenv.find? lkIt.name = none)
    (hst192 : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hparL : par.length = 16) (htaL : ta.length = 32) (hseenL : seen.length = 64)
    (hsnLt : seen_n.toNat < 64) (hFidsL : parFids.length = nparams.toNat)
    (hngB : ngIdx.toNat + 16640 ≤ 0xFFFFFFFF)
    (hLpsL : LiveLpsIn H lparams lps)
    (hLpsR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
      lparams)
    (hPfx : LiveNameIn H ngPfx pfxNm) (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
      indName)
    (hIc : LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
      ic)
    (hRl : LiveLevelIn H rl uRes)
    (hRlR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
      rl)
    (hCs : LkTwoZoneCtor H LkPersistMap.empty cs 1 [c0P, tlP] [])
    (hCsR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
      cs)
    (hT0L : LiveExprIn H t0 t0E)
    (hT0R : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
      t0)
    (hT0Clean : v2ObsCtorTypeClean (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩))
      t0E = true)
    (hParF : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
      LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      v2FvarInLctx H lctxN (parFids[j]'hjf) ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
        (par[j]'hjl))
    (hAl : V2IndObsEnvTableAligned m ed
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hSlot : v2ObsEnvSlotsMatch H ed
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hCd : v2ObsLctxAllCdeclNoLet H lctxN) (hFr : v2ObsLctxFreshAt pfxNm ngIdx H lctxN)
    (hNd : v2ObsLctxNoDup H lctxN)
    (hParOkSav : ∃ Δpar, v2ObsWireLctxOk envInd
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps H lctxN lh Δpar)
    (hRdy : v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H envRaw ed lctxN td)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m)
    (hW : v2IndCtorOnFresh (ws3_posEnv (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) tdCicOk
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) rt pool st)
      st rt cs seen_n cnm t0
      (v2IndCheckCtorsEnd (ws3_posEnv (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) tdCicOk
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) rt pool st) st rt P)
      onNext1 m)
    (hNext : ∀ rc2 ng' te' ta' H' ext' td' m', ta'.length = 32 → ngIdx.toNat ≤ ng'.toNat →
      ng'.toNat ≤ ngIdx.toNat + 16640 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H H' →
      V2IndObsEnvTableAligned m' ed
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
      v2ObsEnvSlotsMatch H' ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
      v2ObsLctxAllCdeclNoLet H' lctxN → v2ObsLctxFreshAt pfxNm ng' H' lctxN →
      v2ObsLctxNoDup H' lctxN →
      (rc2 = 0#32 → td'.envVer = lkTcEnvVerTag envRaw ed.ver ∧
        v2ObsWireS3CacheReady tdCicOk pfxNm ng' H' envRaw ed lctxN td') →
      v2IndTcPre st rt pool envRaw stRaw lh ln te' H' ext' ed td' lctxN
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE
            (seen.set seen_n.toNat cnm) F)) m' →
      onNext1 tlP rc2 m' → onNext2 tlP rc2 m') :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    v2IndCtorOnFresh Γc st rt cs seen_n cnm t0
      (v2IndCheckCtorsEnd Γc st rt (fun r m3 => P r m3 ∧ ws3DataPost rt pool st lkenv r m3))
      onNext2 m := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let Rown := bagAdd (v2BagOfOptPtr ngPfx) Rrest
  have hConj : v2ObsEnvConj Γc :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  obtain ⟨hRt, hEL, _, _⟩ := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hSafeAll := v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128
  rcases hRt with ⟨_, _, _, _, _, hInc, hDec, _, _, _, _, _⟩
  rcases hEL with ⟨_, _, _, _, _, _, _, _, hLoose, _, hChkStr, _, _, _, _, _, _, _, _, _, _, _⟩
  have hNoMv := hSafeAll.2.2.2.1
  have hAddr : st + 1584#64 + seen_n * 8#64 = st + 1584#64 + BitVec.ofNat 64 (seen_n.toNat * 8) :=
    congrArg (st + 1584#64 + ·) (BitVec.eq_of_toNat_eq (by
      simp [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega : seen_n.toNat * 8 < 2 ^ 64)]))
  have hsnLen : seen_n.toNat < seen.length := by omega
  obtain ⟨Rseen, hS1, hS2⟩ := v2Obs_array64_split_idx seen (st + 1584#64) seen_n.toNat hsnLen cnm
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
  dsimp only; unfold v2IndCtorOnFresh at hW ⊢
  rw [hAddr] at hW ⊢
  refine ws3_wr64_exact (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm0
      rw [hS1] at hm0; fperm hm0) hW fun m1 hm1 hW1 => ?_
  let seen1 := seen.set seen_n.toNat cnm
  have hPre1 : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN Rown
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen1 F)) m1 := by
    have hSp1 := v2Obs_extSplit_dom_eq
      (F2 := v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen1 F)))
      hPre.2.2.2.2.2.2.2.2.2.1 fun q mx hmx hq => by
        unfold v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hmx
        exact v2ObsWire_array64_dom_eq (arr := st + 1584#64) (xs := seen) (ys := seen1)
          (by simp [seen1]) mx (by fperm hmx) fun my hmy =>
          hq my (by unfold v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem; fperm hmy)
    exact ⟨hPre.1, hPre.2.1, hPre.2.2.1, hPre.2.2.2.1, hPre.2.2.2.2.1, hPre.2.2.2.2.2.1,
      hPre.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.2.1, hSp1,
      fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool) hSp1 q c hq mx
        (by unfold v2IndTcSliceMem at hmx; fperm hmx),
      by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem
         rw [hS2]; fperm hm1⟩
  have hSwBag : ∀ (tdB edB R : Bag),
      bagAdd edB (bagAdd tdB R) = bagAdd tdB (bagAdd edB R) :=
    fun _ _ _ => by funext q; simp only [bagAdd]; omega
  have hAl1 : V2IndObsEnvTableAligned m1 ed lkenvTmp :=
    v2Obs_envTableAligned_of_leOn hPre.2.2.2.1 (LkHeapLeOn.refl _ H)
      (hSwBag td.bag ed.bag _ ▸ hPre.2.2.2.2.2.2.2.2.1)
      (hSwBag td.bag ed.bag _ ▸ hPre1.2.2.2.2.2.2.2.2.1)
      (by unfold v2IndTcSliceMem at hm0; fperm hm0)
      (by have hm1' := hPre1.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm1'; fperm hm1') hAl
  have hEndErr : ∀ (rcE : BitVec 32) (teX : BitVec 32) (HX : LkHeapMap) (extX : AllocMap)
      (tdX : LkDecodeTcStateData) (mX : Mem 64), rcE ≠ 0#32 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) Rown)))) H HX →
      v2IndTcPre st rt pool envRaw stRaw lh ln teX HX extX ed tdX lctxN Rown
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen1 F)) mX →
      v2IndCheckCtorsEnd (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) st rt P rcE mX →
      v2IndCheckCtorsEnd Γc st rt (fun r m3 => P r m3 ∧ ws3DataPost rt pool st lkenv r m3) rcE
        mX := by
    intro rcE teX HX extX tdX mX hrcE hLeX hPreX hWE
    have hSub0 : ∀ p, HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) p →
        HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) Rown))) p := fun _ =>
      heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega
    have hLhR0 : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        Rown))) lh := fun hne => heapReach_mono_roots (fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega) (ws3_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 hne)
    exact ws3_lift_checkCtorsEnd deps api hL2Sub ro hL1Le hB128 hConj hIndAbs
      (liveNameIn_mono_on hLeX (heapClosed_reach H _) (hSub0 _ hIndNmR) hIndNm)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) (hLeX.anti fun _ => hSub0 _)
        (fun _ hq => TwoZoneReach.root hq) indName hIndNmR)
      (v2Obs_envTableAligned_of_leOn hPre.2.2.2.1
        (hLeX.anti fun _ => heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢
                                                                omega)
        (hSwBag td.bag ed.bag _ ▸ hPre1.2.2.2.2.2.2.2.2.1)
        (hSwBag tdX.bag ed.bag _ ▸ hPreX.2.2.2.2.2.2.2.2.1)
        (by have hm1' := hPre1.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm1'; fperm hm1')
        (by have hmX' := hPreX.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hmX'; fperm hmX')
        hAl1)
      (v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lh) Rown) hPre.2.2.2.1
        hPreX.2.2.2.2.2.2.2.2.1.1.1 hLeX hSlot)
      (v2Obs_lctxAllCdeclNoLet_to_allCdecl (v2Obs_lctxAllCdeclNoLet_mono hLeX
        hPre.2.2.2.2.2.2.2.1 hLhR0 hCd))
      (fun h => absurd h hrcE) hPreX hWE
  have hT0R1 : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      Rown)))) t0 := heapReach_mono_roots (fun q hq => by simp only [Rown, rcSupp, bagAdd] at hq ⊢
                                                          omega) hT0R
  have hChkStrCall : v2Call1 Γc "lk_expr_check_structural" [i64, i64] i32 (rt, t0, ())
      (fun _ m1' => (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
            (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen1 F))) m1') m1 :=
    v2Obs_call1_of_has hChkStr ⟨H, ext, bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      Rown)), t0E, _, hPre1.2.2.2.2.2.2.2.2.1, hT0L, hT0R1, hPre1.2.2.2.2.2.2.2.2.2.2.1,
      hPre1.2.2.2.2.2.2.2.2.2.2.2, fun _ _ hm1' => hm1'⟩
  refine ws3_c1_conj hConj (by decide) (by decide) (by decide) hW1 hChkStrCall
    fun sr m1a hW2 hm1a => ?_
  have hPre1a : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN Rown
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen1 F)) m1a :=
    ⟨hPre1.1, hPre1.2.1, hPre1.2.2.1, hPre1.2.2.2.1, hPre1.2.2.2.2.1, hPre1.2.2.2.2.2.1,
     hPre1.2.2.2.2.2.2.1, hPre1.2.2.2.2.2.2.2.1, hPre1.2.2.2.2.2.2.2.2.1,
     hPre1.2.2.2.2.2.2.2.2.2.1, hPre1.2.2.2.2.2.2.2.2.2.2.1, hm1a⟩
  by_cases hsr : sr ≠ 0#32
  · rw [ite_eq_left hsr] at hW2 ⊢
    exact hEndErr _ te H ext td m1a (by split <;> decide) (LkHeapLeOn.refl _ H) hPre1a hW2
  · rw [ite_eq_right hsr] at hW2 ⊢
    have hLh1a : LkLiveHeapInv rt H m1a :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hm1a) hPre1a.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    obtain ⟨hdrO, RO, hmO⟩ := v2_liveExpr_objDataAt hLh1a hT0L
    have hLooseRo : v2Call1 Γc "lk_expr_has_loose_bvars" [i64] i32 (t0, ())
        (fun lb m' => m' = m1a ∧ (lb = 0#32 → lkDataLooseBVarRange t0E.data = 0)) m1a :=
      v2Obs_call1_of_has hLoose ⟨hdrO, t0E.data, RO, hmO, rfl, fun h0 => by
        by_cases hz : lkDataLooseBVarRange t0E.data = 0
        · exact hz
        · rw [ite_eq_left hz] at h0; exact absurd h0 (by decide)⟩
    refine ws3_c1_conj hConj (by decide) (by decide) (by decide) hW2 hLooseRo
      fun lb mx hW3 ⟨hmEq, hLb0⟩ => ?_
    cases hmEq
    by_cases hlb : lb ≠ 0#32
    · rw [ite_eq_left hlb] at hW3 ⊢
      exact hEndErr 13#32 te H ext td m1a (by decide) (LkHeapLeOn.refl _ H) hPre1a hW3
    · rw [ite_eq_right hlb] at hW3 ⊢
      have hT0Lc : t0E.structLooseBVarRange = 0 :=
        lkExprLC_of_live_data_zero hT0L (hLb0 (Classical.not_not.mp hlb))
      have hNoMvRo : v2Call1 Γc "lk_v2_ind_check_no_mvar_fvar" [i64] i32 (t0, ())
          (fun nf m' => m' = m1a ∧ (nf = 0#32 → t0E.structHasFVar = false ∧
            t0E.structHasExprMVar = false ∧ t0E.structHasLevelMVar = false)) m1a :=
        v2Obs_call1_of_has (v2ObsWire_checkNoMvarFvar_of_canon deps api hL2Sub ro hL1Le hB128)
          ⟨rt, H, t0E, hLh1a, hT0L, fun _ h0 _ => ⟨rfl, h0⟩⟩
      refine ws3_c1_conj hConj (by decide) (by decide) (by decide) hW3 hNoMvRo
        fun nf mx hW4 ⟨hmEq2, hNoMvFv⟩ => ?_
      cases hmEq2
      by_cases hnf : nf ≠ 0#32
      · rw [ite_eq_left hnf] at hW4 ⊢
        exact hEndErr nf te H ext td m1a hnf (LkHeapLeOn.refl _ H) hPre1a hW4
      · rw [ite_eq_right hnf] at hW4 ⊢
        have hT0NoMvFv := hNoMvFv (Classical.not_not.mp hnf)
        refine ws3_rd64_eq (by
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm1a
            fperm hm1a) hW4 fun hW5 => ?_
        have hT0Re : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) Rown))) t0 :=
          heapReach_mono_roots (fun q hq => by simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega) hT0R
        have hLpsRe : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) Rown)))
            lparams :=
          heapReach_mono_roots (fun q hq => by simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega)
            hLpsR
        have hChk1 := v2ObsWire_tcCheck_ver_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM
          hSemA hPre1a hT0L hT0Re hLpsL hLpsRe
        have hChkW := ws3_tcCheck_unguard
          (ws3_mk_tcPreGuard hPre1a hT0L
            (v2ObsWire_exprClean_to_noLet (v2ObsWire_ctorTypeClean_to_exprClean hT0Clean))
            hSlot hMeta hCd hFr hNd
            (fun _ => ⟨hT0Lc, hT0NoMvFv.1, hT0NoMvFv.2.1, hT0NoMvFv.2.2⟩) hRdy) hW5
        refine v2Call1_mono (v2Obs_call1_conj hConj hChkW hChk1)
          fun chk m2 ⟨⟨hW6, hPg2⟩, ⟨te2, H2, ext2, td2, hPost2, hchk0, hchkNe⟩⟩ => ?_
        have hPre2 := v2Obs_tcPost_to_tcPre hPre1.1 hPre1.2.1 hPre1.2.2.1 hPost2
        have hLe02 := hPost2.1.2
        by_cases hckz : chk = 0#64
        · rw [ite_eq_left hckz] at hW6 ⊢
          have hm2 := hPre2.2.2.2.2.2.2.2.2.2.2.2
          refine ws3_rd32_eq (by unfold v2IndTcSliceMem v2IndTcOuterMem at hm2; fperm hm2) hW6
            fun hW7 => ?_
          have hPre2' := v2_pos_tcPre_rebag (R2 := Rown)
            (fun q => by rw [hckz]; simp only [v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega)
            hPre2
          exact hEndErr te2 te2 H2 ext2 td2 m2 (hchk0 hckz) hLe02 hPre2' hW7
        · rw [ite_eq_right hckz] at hW6 ⊢
          have hVer2 : td2.envVer = lkTcEnvVerTag envRaw ed.ver := (hchkNe hckz).2.1
          have hRdy2 := ws3_tcPostGuard_extract hckz hPost2 hPg2
          refine ws3_c_conj hConj (by decide) (by decide) (by decide) hW6
            (ws3_dec_step_call hDec hckz hPre2) fun _ m3 hW7 ⟨H3, hLe23, hPre3⟩ => ?_
          have hLe03 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
              Rown)))) H H3 :=
            LkHeapLeOn.trans hLe02 (hLe23.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02
                (fun _ hq => TwoZoneReach.root hq) p hp))
          have hm3 := hPre3.2.2.2.2.2.2.2.2.2.2.2
          refine ws3_rd64_eq (by
              unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm3; fperm hm3) hW7
            fun hW8 => ?_
          have hm3Ln : (cell64 (st + 176#64) ln ⋆
              (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext2 ⋆
               td2.mem (H3, ext2) stRaw rt pool envRaw ⋆ ed.mem (H3, ext2) envRaw ⋆ cell64 st rt ⋆
               cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
               cell64 (st + 168#64) lh ⋆ cell64 (st + 168#64 + 16#64) pool ⋆
               sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
               v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
                 (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen1 F))) m3 := by
            unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm3
            rw [BitVec.add_assoc st 168#64 8#64,
              show (168#64 : BitVec 64) + 8#64 = 176#64 by decide] at hm3
            fperm hm3
          refine ws3_rd64_eq hm3Ln hW8 fun hW9 => ?_
          have hLhInfo := v2_pos_lctx_live_info hPre3.2.2.2.2.2.2.2.1
          refine ws3_c0_conj hConj (by decide) (by decide) (by decide) hW9
            (ws3_inc_step_call hInc hLhInfo.1 hPre3 hLhInfo.2.1
              (Or.inr (Or.inr (TwoZoneReach.root (by
                simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLhInfo.1]
                simp only [bagSingle, ↓reduceIte]; omega)))))
            fun m4 hW10 ⟨hLe34, hPre4⟩ => ?_
          let H4 := H3.incAtN lh 1
          have hLe04 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
              Rown)))) H H4 :=
            LkHeapLeOn.trans hLe03 (hLe34.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe03
                (fun _ hq => TwoZoneReach.root hq) p hp))
          have hT0L4 : LiveExprIn H4 t0 t0E := liveExprIn_mono_on hLe04 (heapClosed_reach H _)
            hT0Re hT0L
          have hT0Ne : t0 ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hT0L).1
          have hT0R4 : HeapReach H4 (rcSupp (bagAdd td2.bag (bagAdd ed.bag
              (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr lh) Rown))))) t0 :=
            heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe04
                (fun _ hq => TwoZoneReach.root hq) t0 hT0Re)
          refine ws3_c0_conj hConj (by decide) (by decide) (by decide) hW10
            (ws3_inc_step_call hInc hT0Ne hPre4 (liveExprIn_liveObjAtH hT0L4) (Or.inr (Or.inr
              hT0R4))) fun m5 hW11 ⟨hLe45, hPre5⟩ => ?_
          let H5 := H4.incAtN t0 1
          have hLe05 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
              Rown)))) H H5 :=
            LkHeapLeOn.trans hLe04 (hLe45.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe04
                (fun _ hq => TwoZoneReach.root hq) p hp))
          have hSub0 : ∀ p, HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) p →
              HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) Rown))) p := fun _ =>
            heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega
          have hLift5 : ∀ p, HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) p →
              HeapReach H5 (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) p := fun p hp =>
            heapReach_mono_leOn_sub (heapClosed_reach H _) (hLe05.anti fun _ => hSub0 _)
              (fun _ hq => TwoZoneReach.root hq) p hp
          have hLhR0 : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
              Rown))) lh := fun hne => heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) (ws3_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 hne)
          have hWf5 := hPre5.2.2.2.2.2.2.2.2.1.1.1
          have hSl5 := v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lh) Rown) hPre.2.2.2.1
            hWf5 hLe05 hSlot
          have hCd5 := v2Obs_lctxAllCdeclNoLet_mono hLe05 hPre.2.2.2.2.2.2.2.1 hLhR0 hCd
          have hFr5 := v2ObsLctxFreshAt_mono hLe05 hWf5 hPre.2.2.2.2.2.2.2.1 hLhR0 (Nat.le_refl _)
            hFr
          have hNd5 := v2ObsLctxNoDup_mono hLe05 hWf5 hPre.2.2.2.2.2.2.2.1 hLhR0 hNd
          have hIncLe : ∀ (Hx : LkHeapMap) (px : BitVec 64), Hx ⊆_heap Hx.incAtN px 1 := by
            intro Hx px q o _ hq; unfold LkHeapMap.incAtN
            cases hpx : Hx px with
            | none => exact ⟨o, hq, rfl, rfl, rfl, rfl⟩
            | some op =>
              by_cases hqp : q = px
              · subst hqp; rw [hq] at hpx; cases hpx
                have hf : (lkIncRcN o.hdr 1).tag = o.hdr.tag ∧
                    (lkIncRcN o.hdr 1).other = o.hdr.other ∧
                    (lkIncRcN o.hdr 1).csSz = o.hdr.csSz := by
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
          have hRdy3 := v2ObsWire_s3CacheReady_mono (R1 := bagEmpty) hS3Tc.1 hPre2.2.2.2.2.1
            hPre2.2.2.2.2.2.2.2.1 hPre3.2.2.2.2.2.2.2.2.1.1.1 (Nat.le_refl _)
            (hLe23.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [bagEmpty, rcSupp, bagAdd] at hq ⊢; omega) hRdy2
          have hRdy5 := v2ObsWire_s3CacheReady_mono (R1 := bagEmpty) hS3Tc.1 hPre3.2.2.2.2.1
            hPre3.2.2.2.2.2.2.2.1 hWf5 (Nat.le_refl _)
            ((LkHeapLe.trans (hIncLe H3 lh) (hIncLe H4 t0)).to_on.anti fun _ _ => trivial) hRdy3
          obtain ⟨Δpar, hΔpar0⟩ := hParOkSav
          have hParOk5 : ∃ Δp, v2ObsWireLctxOk envInd lkenvTmp lps H5 lctxN lh Δp :=
            ⟨Δpar, v2ObsWire_lctxOk_mono hLe05 (heapClosed_reach H _) (TwoZoneReach.root (by
              have hne : lh ≠ 0#64 := by
                cases hPre.2.2.2.2.2.2.2.1 with | nil => decide | cons _ hc _ _ => exact hc.1
              simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle, ↓reduceIte]
              omega)) hΔpar0⟩
          obtain ⟨kt, hTeleW⟩ := hW11
          refine ⟨kt, ws3_lift_teleLoop deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hS3Tc
            hMeta hEnvNl hst192 hnpLe hniLe hparL hFidsL kt t0 0#64 lh ln ngIdx te2 ta lctxN H5
            ext2 td2 t0E m5
            onNext1 onNext2 htaL (by simp) (by
              have hMax : max (0#64 : BitVec 64).toNat nparams.toNat = nparams.toNat := by simp
              rw [hMax]; omega)
            hT0Ne (liveExprIn_mono_on hLe05 (heapClosed_reach H _) hT0Re hT0L) hT0Lc hT0Clean
            (liveNameIn_mono_on hLe05 (heapClosed_reach H _) (hSub0 _ (TwoZoneReach.root (by
              have hne := v2_pos_liveName_ne_zero hPfx
              simp only [Rown, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
              simp only [bagSingle, ↓reduceIte]; omega))) hPfx)
            (liveNameIn_mono_on hLe05 (heapClosed_reach H _) (hSub0 _ hIndNmR) hIndNm)
            (hLift5 indName hIndNmR)
            (liveExprIn_mono_on hLe05 (heapClosed_reach H _) (hSub0 _ hIcR) hIc) (hLift5 ic hIcR)
            (liveLevelIn_mono_on hLe05 (heapClosed_reach H _) (hSub0 _ hRlR) hRl) (hLift5 rl hRlR)
            (lkTwoZoneCtor_monoOn hLe05.to_lkHeapMonoOn (hSub0 _ hCsR) hCs) (hLift5 cs hCsR)
            (fun j hj hjl hjf =>
              let ⟨hL, hIn, hR⟩ := hParF j hj hjl hjf
              ⟨liveExprIn_mono_on hLe05 (heapClosed_reach H _) (hSub0 _ hR) hL,
               v2FvarInLctx_mono hLe05 hPre.2.2.2.2.2.2.2.1 hLhR0 hIn, hLift5 _ hR⟩)
            hSl5 hCd5 hFr5 hNd5 hRdy5 hPre5.2.2.2.2.2.2.2.1 hCd5 hFr5 hNd5 hParOk5
            (fun _ => ⟨rfl, rfl⟩) ⟨[], rfl⟩ hVer2 hPre5 hTeleW
            fun rc2 ng' te' ta' H' ext' td' m' hta' hng' hngLe' hLe5' hSl' hCd' hFr' hNd' hV'
              hPre' ho1 =>
              have hLe0' : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr
                  lh) Rown)))) H H' :=
                LkHeapLeOn.trans hLe05 (hLe5'.anti fun p hp =>
                  heapReach_mono_leOn_sub (heapClosed_reach H _) hLe05
                    (fun _ hq => TwoZoneReach.root hq) p hp)
              have hm1' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed.mem (H, ext) envRaw ⋆
                  (td.mem (H, ext) stRaw rt pool envRaw ⋆
                   v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
                     (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
                       (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen1 F))))
                  m1 := by
                have h := hPre1.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at h; fperm h
              have hm' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
                  ed.mem (H', ext') envRaw ⋆
                  (td'.mem (H', ext') stRaw rt pool envRaw ⋆
                   v2IndTcOuterMem st rt pool envRaw stRaw lh ln te'
                     (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
                       (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen1 F))))
                  m' := by
                have h := hPre'.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at h; fperm h
              have hAl' : V2IndObsEnvTableAligned m' ed lkenvTmp :=
                v2Obs_envTableAligned_of_leOn hPre.2.2.2.1
                  (hLe0'.anti fun _ => heapReach_mono_roots fun q hq => by
                    simp only [rcSupp, bagAdd] at hq ⊢; omega)
                  (hSwBag td.bag ed.bag _ ▸ hPre1.2.2.2.2.2.2.2.2.1)
                  (hSwBag td'.bag ed.bag _ ▸ hPre'.2.2.2.2.2.2.2.2.1) hm1' hm' hAl1
              hNext rc2 ng' te' ta' H' ext' td' m' hta' hng' (by
                have hMax : max (0#64 : BitVec 64).toNat nparams.toNat = nparams.toNat := by simp
                rw [hMax] at hngLe'; omega) hLe0' hAl' hSl' hCd' hFr' hNd' hV' hPre' ho1⟩

private theorem ws3_lift_checkCtorsLoop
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
    {lkenv : LkEnv} {lps : List LkName} {lkIt : LkInductiveType}
    {InBound : Nat → Prop} {budInd : VBudget} {envInd : Spec.VEnv} {okInd : List Nat → Prop}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx nindices lparams origTy ctors
      rl rn : BitVec 64} {isImp hasPrj hasLE : BitVec 32}
    {par lctxN : List (BitVec 64)} {ed : LkDecodeEnvData} {Rrest : Bag}
    {pfxNm : LkName} {uRes : LkLevel} {parFids : List LkName} {F : Mem 64 → Prop} {P : Post [i32]}
    (hS3Tc : v2ObsWireS3TcSound L1Mod L2PlainMod semL2Plain ro rt pool InBound budInd envInd
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps okInd tdCicOk)
    (hMeta : v2ObsEnvMetaMatch ed
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hEnvNl : v2ObsEnvNoLet (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hIndAbs : lkenv.find? lkIt.name = none)
    (hst192 : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hparL : par.length = 16) (hFidsL : parFids.length = nparams.toNat) :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
    let Γp := ws3_posEnv Γc tdCicOk lkenvTmp rt pool st
    let Rown := bagAdd (v2BagOfOptPtr ngPfx) Rrest
    ∀ (k : Nat) (rem : List LkConstructor) (cs seen_n ngIdx : BitVec 64) (rc te : BitVec 32)
      (ta seen : List (BitVec 64)) (H : LkHeapMap) (ext : AllocMap)
      (td : LkDecodeTcStateData) (m : Mem 64),
      seen_n.toNat + rem.length ≤ 64 →
      ta.length = 32 → seen.length = 64 →
      ngIdx.toNat + rem.length * 16640 ≤ 0xFFFFFFFF →
      LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty) rem cs →
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) cs →
      (∀ c ∈ rem, v2ObsCtorTypeClean lkenvTmp c.type = true) →
      (∀ j (_hj : j < seen_n.toNat) (hl : j < seen.length),
        ∃ nm, LiveNameIn H (seen[j]'hl) nm ∧
          HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) (seen[j]'hl)) →
      LiveLpsIn H lparams lps → HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) lparams →
      LiveNameIn H ngPfx pfxNm → LiveNameIn H indName lkIt.name →
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) indName →
      LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)) →
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) ic →
      LiveLevelIn H rl uRes → HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) rl →
      LiveNameIn H rn (LkName.str lkIt.name "rec".toUTF8.toList) →
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) rn →
      (∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
        LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
        v2FvarInLctx H lctxN (parFids[j]'hjf) ∧
        HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) (par[j]'hjl)) →
      V2IndObsEnvTableAligned m ed lkenvTmp → v2ObsEnvSlotsMatch H ed lkenvTmp →
      v2ObsLctxAllCdeclNoLet H lctxN → v2ObsLctxFreshAt pfxNm ngIdx H lctxN →
      v2ObsLctxNoDup H lctxN →
      (∃ Δpar, v2ObsWireLctxOk envInd lkenvTmp lps H lctxN lh Δpar) →
      (rc = 0#32 → v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H envRaw ed lctxN td) →
      (rc = 0#32 → ∃ (v_td : BitVec 64) (d : Nat), d ≤ 2 ∧
        ed.ver = v_td + BitVec.ofNat 64 d ∧ td.envVer = lkTcEnvVerTag envRaw v_td) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN Rown
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m →
      v2IndCheckCtorsLoop Γp st rt (v2IndCheckCtorsEnd Γp st rt P) k cs seen_n rc m →
      v2IndCheckCtorsLoop Γc st rt
        (v2IndCheckCtorsEnd Γc st rt (fun r m3 => P r m3 ∧ ws3DataPost rt pool st lkenv r m3))
        k cs seen_n rc m := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let Rown := bagAdd (v2BagOfOptPtr ngPfx) Rrest
  have hConj : v2ObsEnvConj Γc :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  obtain ⟨hRt, _, hDC, hET⟩ := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  rcases hRt with ⟨_, _, hIsSc, _, hGet, _, _, _, _, _, _, _⟩
  have hPosHelp := v2Obs_posHelperCallees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hNameEq := hPosHelp.2.2.2.2.2.2.2.2.2.1
  have hEnvCont := hET.1
  have hCtorNm := hDC.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCtorTy := hDC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  dsimp only
  intro k; induction k with
  | zero =>
    intro rem cs seen_n ngIdx rc te ta seen H ext td m _ _ _ _ _ _ _ _ _ _ _ hIndNm hIndNmR _ _ _ _
      _ _ _ hAl hSlot hCd _ _ _ _ hVer hPre hW
    have hIsScRo : v2Call1 Γc "lk_is_scalar" [i64] i32 (cs, ()) (fun _ mx => mx = m) m :=
      v2Obs_call1_of_has hIsSc (by dsimp only [lkIsScalarSpec])
    refine ws3_ro1 hConj (by decide) (by decide) (by decide) hW hIsScRo fun sc ⟨hDone, hEnd⟩ =>
      ⟨hDone, ws3_lift_checkCtorsEnd deps api hL2Sub ro hL1Le hB128 hConj hIndAbs hIndNm hIndNmR
        hAl hSlot (v2Obs_lctxAllCdeclNoLet_to_allCdecl hCd) hVer hPre hEnd⟩
  | succ k ih =>
    intro rem cs seen_n ngIdx rc te ta seen H ext td m hSum htaL hseenL hngB hCsL hCsR hRemCl
      hSeenLive hLpsL hLpsR hPfx hIndNm hIndNmR hIc hIcR hRl hRlR hRn hRnR hParF hAl hSlot hCd hFr
      hNd hParOkSav hRdy hVer hPre hW
    unfold v2IndCheckCtorsLoop at hW ⊢
    cases rem with
    | nil =>
      have h1 : cs = 1#64 := hCsL; subst h1
      refine ws3_c1_conj hConj (by decide) (by decide) (by decide) hW
        (v2Obs_call1_of_has (k := fun sc mx => sc = 1#32 ∧ mx = m) hIsSc (by
          dsimp only [lkIsScalarSpec, show isTaggedScalar 1#64 = true by decide, ↓reduceIte]
          exact ⟨rfl, rfl⟩)) fun sc mx hW1 ⟨hsc, hmx⟩ => ?_
      cases hsc; cases hmx
      rw [ite_eq_right (fun h => absurd h.1 (by decide))] at hW1 ⊢
      exact ws3_lift_checkCtorsEnd deps api hL2Sub ro hL1Le hB128 hConj hIndAbs hIndNm hIndNmR hAl
        hSlot (v2Obs_lctxAllCdeclNoLet_to_allCdecl hCd) hVer hPre hW1
    | cons c0 remTl =>
      rcases hCsL with ⟨c0P, tlP, hcCons, ⟨cnmP, t0P, hcCtor, hCnmL, hT0L⟩, hTlL⟩
      refine ws3_c1_conj hConj (by decide) (by decide) (by decide) hW
        (v2Obs_call1_of_has (k := fun sc mx => sc = 0#32 ∧ mx = m) hIsSc (by
          dsimp only [lkIsScalarSpec]; rw [hcCons.2.1]; exact ⟨rfl, rfl⟩))
        fun sc mx hW1 ⟨hsc, hmx⟩ => ?_
      cases hsc; cases hmx
      by_cases hrc0 : rc = 0#32
      · subst hrc0
        rw [ite_eq_left ⟨rfl, rfl⟩] at hW1 ⊢
        have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
        have hLh0 : LkLiveHeapInv rt H m :=
          lkTwoZoneExt_to_liveHeapInv (by fperm hm0) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
        have ⟨eC0, _, _, hGetC0⟩ :=
          v2_ctor_obj_cell64 (rt := rt) hcCons (k := 0) (by simp) (by simp)
        have ⟨eTl, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCons (k := 1) (by simp) (by simp)
        have ⟨eCnm, _, hGetCnm, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCtor (k := 0) (by simp)
          (by simp)
        have ⟨eT0, _, hGetT0, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCtor (k := 1) (by simp)
          (by simp)
        refine ws3_c1_conj hConj (by decide) (by decide) (by decide) hW1
          (v2Obs_call1_of_has (k := fun r mx => r = c0P ∧ mx = m) hGet
            (hGetC0 (by decide) m hLh0 _ _ ⟨rfl, rfl⟩)) fun cnstr mx hW2 ⟨hc0Eq, hmx⟩ => ?_
        cases hc0Eq; cases hmx
        refine ws3_c1_conj hConj (by decide) (by decide) (by decide) hW2
          (v2Obs_call1_of_has (k := fun r mx => r = cnmP ∧ mx = m) hCtorNm
            (hGetCnm m hLh0 _ _ ⟨rfl, rfl⟩)) fun cnm mx hW3 ⟨hcnmEq, hmx⟩ => ?_
        cases hcnmEq; cases hmx
        refine ws3_c1_conj hConj (by decide) (by decide) (by decide) hW3
          (v2Obs_call1_of_has (k := fun r mx => r = t0P ∧ mx = m) hCtorTy
            (hGetT0 m hLh0 _ _ ⟨rfl, rfl⟩)) fun t0 mx hW4 ⟨ht0Eq, hmx⟩ => ?_
        cases ht0Eq; cases hmx
        have hCnmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) cnmP :=
          TwoZoneReach.step (TwoZoneReach.step hCsR eC0) eCnm
        have hT0R : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) t0P :=
          TwoZoneReach.step (TwoZoneReach.step hCsR eC0) eT0
        have hTlR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) tlP :=
          TwoZoneReach.step hCsR eTl
        obtain ⟨kd, hDupW⟩ := hW4
        let Rall := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) Rown))
        let Fdup := td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
          cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
          sfLocalCtxMem (st + 168#64) lh ln pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
          cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) ic ⋆
          sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) nindices ⋆
          array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆ cell64 (st + 40#64) lparams ⋆
          cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 112#64) rl ⋆
          cell64 (st + 128#64) rn ⋆ cell (t := i32) (st + 140#64) isImp ⋆
          cell (t := i32) (st + 148#64) hasPrj ⋆ cell (t := i32) (st + 156#64) hasLE ⋆ F
        have hmDup : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 (st + 8#64) pool ⋆
            array64 (st + 1584#64) seen ⋆ Fdup) m := by
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm0
          dsimp only [Fdup]; fperm hm0
        refine ⟨kd, ws3_lift_dupLoop (R := Rall) hConj hNameEq hPre.2.2.2.2.2.2.2.2.1 hseenL
          (fun j hj hl => let ⟨nm, hL, hR⟩ := hSeenLive j hj hl
            ⟨nm, hL, heapReach_mono_roots (fun q hq => by
              simp only [Rall, Rown, rcSupp, bagAdd] at hq ⊢; omega) hR⟩)
          (by simp at hSum; omega) hCnmL
          (heapReach_mono_roots (fun q hq => by
            simp only [Rall, Rown, rcSupp, bagAdd] at hq ⊢; omega) hCnmR)
          kd 0#64 m _ _ hmDup (fun drc hAD => ?_) hDupW⟩
        unfold v2IndCtorAfterDup at hAD ⊢
        by_cases hdrc : drc ≠ 0#32
        · rw [ite_eq_left hdrc] at hAD ⊢
          exact ws3_lift_checkCtorsEnd deps api hL2Sub ro hL1Le hB128 hConj hIndAbs hIndNm hIndNmR
            hAl hSlot (v2Obs_lctxAllCdeclNoLet_to_allCdecl hCd) (fun h => absurd h hdrc) hPre hAD
        · rw [ite_eq_right hdrc] at hAD ⊢
          refine ws3_rd64_eq (by
              unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0) hAD
            fun hAD1 => ?_
          refine ws3_rd64_eq (by
              unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0) hAD1 fun hAD2 => ?_
          have hUpCnm := v2Obs_upNameAt_of_twoZone hPre.2.2.2.2.2.2.2.2.1 (by fperm hm0) hCnmL
            (heapReach_mono_roots (fun q hq => by simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega)
              hCnmR)
          have hEcRo : v2Call1 Γc "lk_env_contains" [i64, i64, i64] i32 (pool, envRaw, cnmP, ())
              (fun _ mx => mx = m) m :=
            v2Obs_call1_of_has hEnvCont ⟨rt, H, ext, bagAdd td.bag (bagAdd (v2BagOfOptPtr lh)
              Rown), c0.name, ed,
              td.mem (H, ext) stRaw rt pool envRaw ⋆
                v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
                  (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
                    (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)),
              hPre.2.2.2.1, hCnmL,
              heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hCnmR,
              (by have hEq : bagAdd ed.bag (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) Rown)) =
                    bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
                      (bagAdd (v2BagOfOptPtr ngPfx) Rrest))) := by
                    funext q; simp only [Rown, bagAdd]; omega
                  exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1),
              (by unfold v2IndTcSliceMem at hm0; fperm hm0), fun _ => rfl⟩
          refine ws3_ro1 hConj (by decide) (by decide) (by decide) hAD2 hEcRo fun ec hAD3 => ?_
          by_cases hec : ec ≠ 0#32
          · rw [ite_eq_left hec] at hAD3 ⊢
            exact ws3_lift_checkCtorsEnd deps api hL2Sub ro hL1Le hB128 hConj hIndAbs hIndNm hIndNmR
              hAl hSlot (v2Obs_lctxAllCdeclNoLet_to_allCdecl hCd) (fun h => absurd h (by decide))
              hPre hAD3
          · rw [ite_eq_right hec] at hAD3 ⊢
            refine ws3_rd64_eq (by
                unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0) hAD3
              fun hAD4 => ?_
            refine ws3_rd64_eq (by
                unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm0
                fperm hm0) hAD4 fun hAD5 => ?_
            have hUpRn := v2Obs_upNameAt_of_twoZone hPre.2.2.2.2.2.2.2.2.1 (by fperm hm0) hRn
              (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                hRnR)
            have hEqrRo : v2Call1 Γc "lk_name_eq" [i64, i64, i64] i32 (pool, cnmP, rn, ())
                (fun _ mx => mx = m) m :=
              v2Obs_call1_of_has hNameEq ⟨c0.name, LkName.str lkIt.name "rec".toUTF8.toList,
                hUpCnm, hUpRn, rfl⟩
            refine ws3_ro1 hConj (by decide) (by decide) (by decide) hAD5 hEqrRo fun eqr hAD6 => ?_
            by_cases heqr : eqr ≠ 0#32
            · rw [ite_eq_left heqr] at hAD6 ⊢
              exact ws3_lift_checkCtorsEnd deps api hL2Sub ro hL1Le hB128 hConj hIndAbs hIndNm
                hIndNmR hAl hSlot (v2Obs_lctxAllCdeclNoLet_to_allCdecl hCd)
                (fun h => absurd h (by decide)) hPre hAD6
            · rw [ite_eq_right heqr] at hAD6 ⊢
              have hsnLt : seen_n.toNat < 64 := by simp at hSum; omega
              exact ws3_lift_ctorOnFresh deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hS3Tc
                hMeta hEnvNl hIndAbs hst192 hnpLe hniLe hparL htaL hseenL hsnLt hFidsL
                (by simp at hngB; omega)
                hLpsL hLpsR hPfx hIndNm hIndNmR hIc hIcR hRl hRlR hcCons hCsR hT0L hT0R
                (hRemCl c0 List.mem_cons_self) hParF hAl hSlot hCd hFr hNd hParOkSav (hRdy rfl)
                hPre hAD6
                fun rc2 ng' te' ta' H' ext' td' m' hta' hng' hngLe' hLe' hAl' hSl' hCd' hFr' hNd'
                  hV' hPre' hLoopW =>
                  have hSub0 : ∀ p, HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) p →
                      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) Rown))) p :=
                    fun _ => heapReach_mono_roots fun q hq => by
                      simp only [rcSupp, bagAdd] at hq ⊢; omega
                  have hLift' : ∀ p, HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) p →
                      HeapReach H' (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) p := fun p hp =>
                    heapReach_mono_leOn_sub (heapClosed_reach H _) (hLe'.anti fun _ => hSub0 _)
                      (fun _ hq => TwoZoneReach.root hq) p hp
                  have hLhR0 : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd ed.bag
                      (bagAdd (v2BagOfOptPtr lh) Rown))) lh := fun hne =>
                    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                      (ws3_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 hne)
                  have hSn1 : (seen_n + 1#64).toNat = seen_n.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  ih remTl tlP (seen_n + 1#64) ng' rc2 te' ta' (seen.set seen_n.toNat cnmP)
                    H' ext' td' m' (by simp at hSum; omega) hta' (by simp [hseenL])
                    (by simp at hngB; omega)
                    (v2Obs_listRealizes_monoOn_s1
                      (P := fun Hx => LkConstructor.Realizes Hx LkPersistMap.empty)
                      hLe' (heapClosed_reach H _)
                      (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLe' (heapClosed_reach H _) hq)
                      (hSub0 _ hTlR) hTlL)
                    (hLift' tlP hTlR) (fun c hc => hRemCl c (List.mem_cons_of_mem _ hc))
                    (fun j hj hl => by
                      by_cases hje : j = seen_n.toNat
                      · subst hje
                        simp only [List.getElem_set_self]
                        exact ⟨c0.name, liveNameIn_mono_on hLe' (heapClosed_reach H _)
                          (hSub0 _ hCnmR) hCnmL, hLift' cnmP hCnmR⟩
                      · rw [List.getElem_set_ne (Ne.symm hje)]
                        obtain ⟨nm, hL, hR⟩ := hSeenLive j (by omega) (by simp at hl; omega)
                        exact ⟨nm, liveNameIn_mono_on hLe' (heapClosed_reach H _) (hSub0 _ hR) hL,
                          hLift' _ hR⟩)
                    (liveLpsIn_mono_on hLe' (heapClosed_reach H _) (hSub0 _ hLpsR) hLpsL)
                    (hLift' lparams hLpsR)
                    (liveNameIn_mono_on hLe' (heapClosed_reach H _) (hSub0 _ (TwoZoneReach.root (by
                      have hne := v2_pos_liveName_ne_zero hPfx
                      simp only [Rown, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
                      simp only [bagSingle, ↓reduceIte]; omega))) hPfx)
                    (liveNameIn_mono_on hLe' (heapClosed_reach H _) (hSub0 _ hIndNmR) hIndNm)
                    (hLift' indName hIndNmR)
                    (liveExprIn_mono_on hLe' (heapClosed_reach H _) (hSub0 _ hIcR) hIc)
                    (hLift' ic hIcR)
                    (liveLevelIn_mono_on hLe' (heapClosed_reach H _) (hSub0 _ hRlR) hRl)
                    (hLift' rl hRlR)
                    (liveNameIn_mono_on hLe' (heapClosed_reach H _) (hSub0 _ hRnR) hRn)
                    (hLift' rn hRnR)
                    (fun j hj hjl hjf =>
                      let ⟨hL, hIn, hR⟩ := hParF j hj hjl hjf
                      ⟨liveExprIn_mono_on hLe' (heapClosed_reach H _) (hSub0 _ hR) hL,
                       v2FvarInLctx_mono hLe' hPre.2.2.2.2.2.2.2.1 hLhR0 hIn, hLift' _ hR⟩)
                    hAl' hSl' hCd' hFr' hNd'
                    (let ⟨Δpar, hΔpar⟩ := hParOkSav
                     ⟨Δpar, v2ObsWire_lctxOk_mono hLe' (heapClosed_reach H _) (TwoZoneReach.root
                       (by have hne : lh ≠ 0#64 := by
                             cases hPre.2.2.2.2.2.2.2.1 with
                             | nil => decide | cons _ hc _ _ => exact hc.1
                           simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle,
                             ↓reduceIte]; omega)) hΔpar⟩)
                    (fun hrc2 => (hV' hrc2).2)
                    (fun hrc2 => ⟨ed.ver, 0, by omega, by simp, (hV' hrc2).1⟩) hPre' hLoopW
      · rw [ite_eq_right (fun h => hrc0 h.2)] at hW1 ⊢
        exact ws3_lift_checkCtorsEnd deps api hL2Sub ro hL1Le hB128 hConj hIndAbs hIndNm hIndNmR hAl
          hSlot (v2Obs_lctxAllCdeclNoLet_to_allCdecl hCd) (fun h => absurd h hrc0) hPre hW1

/-! ## 2. Full Stage-3 `v2IndCheckCtorsSpec` Lift & Public Extraction Theorems (`0` `hNonEasy`) -/

private theorem ws3_mkPre8 {st rt pool envRaw stRaw lh' ln' nparams indName ic' ngPfx ngIdx'
    nindices lparams origTy ctors rl' rn' aci : BitVec 64}
    {tmpErr' isImp' hasPrj' hasLE' : BitVec 32}
    {par' ta seen0 lctxN' : List (BitVec 64)}
    {H6 H7 H8 : LkHeapMap} {ext1 ext7 : AllocMap} {envData envData7 : LkDecodeEnvData}
    {td1 : LkDecodeTcStateData} {Rrest : Bag} {Fcc : Mem 64 → Prop} {m6 m8 : Mem 64}
    (hPre6 : v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' H6 ext1 envData td1 lctxN'
      (bagAdd (v2BagOfOptPtr aci) (bagAdd (v2BagOfOptPtr ngPfx) Rrest))
      (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
        (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Fcc)) m6)
    (hExtKeep7 : ∀ q c, (∀ mF, (td1.mem (H6, ext1) stRaw rt pool envRaw ⋆
      v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr'
        (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
          (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Fcc))) mF →
      q ∈ mF) → ext1 q = some c → ext7 q = some c)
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
    (lkDecodePreservesOn_of_heapLeOn (hle78.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega) fun _ _ _ h => h) hInv8.1.1
  have hAr8 := v2_pos_envRecArityOk_mono (R := bagEmpty) hEnv7 hAr7 hInv8.1.1
    (hle78.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega)
  have hTc8 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hPre6.2.2.2.2.1
    (lkDecodePreservesOn_of_heapLeOn (hLe68.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega) fun _ _ _ h => h)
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
    hSp8, fun q c hq mx hmx => v2ExtFramed_of_split (H := H8) (rt := rt) (pool := pool) hSp8 q c hq
      mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm8Tc⟩

private theorem ws3_parOk_of_st2 {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr}
    {resLvl : VLevel} {isKB hasLEB : Bool} {lh : BitVec 64}
    {par : List (BitVec 64)} {H : LkHeapMap} {lctxN : List (BitVec 64)}
    (hFresh : EnvFreshAligned lkenv env) (hIndAbs : lkenv.find? lkIt.name = none)
    (hParLe : params.length ≤ par.length)
    (hLc : LiveLctxChainMemSafe H lctxN lh)
    (hParOk : V2IndObsParLctxOk env lkenv lps params H lctxN par) :
    let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
    let vd0 : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt0], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    ∃ Δpar, v2ObsWireLctxOk (vd0.addIndTypes env)
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps H lctxN lh Δpar := by
  dsimp only
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params,
      types := [⟨lkNameToVName lkIt.name, indices, []⟩], level := resLvl,
      largeElim := hasLEB, isK := isKB }
  obtain ⟨pf, pds, hpfL, hpdsL, _, hEach⟩ := hParOk
  have hEnvLe : env.LE (vd0.addIndTypes env) := by
    refine ⟨fun nm c hc => ?_, fun _ h => h⟩
    have hFrV : env.constants (lkNameToVName lkIt.name) = none := by
      simpa [vNameToLkName_lkNameToVName] using hFresh lkIt.name hIndAbs
    have hNe : nm ≠ lkNameToVName lkIt.name := fun h => by rw [h, hFrV] at hc; cases hc
    simpa [VInductDecl.addIndTypes, VEnv.addConstRaw, vd0, hNe] using hc
  have hLkSub : ∀ nm ci, lkenv.find? nm = some ci → lkenvTmp.find? nm = some ci := by
    intro nm ci hfind
    have hNe : nm ≠ lkIt.name := fun h => by rw [h, hIndAbs] at hfind; cases hfind
    have hEq : lkenvTmp.find? nm = lkenv.find? nm := by
      have hGo : ∀ (c : LkConstInfo), nm ≠ c.name → (lkenv.setConst c).find? nm = lkenv.find? nm :=
        fun c hne => by
          unfold LkEnv.find? LkEnv.setConst
          simp only [List.find?_cons]
          have hbeq : (c.name == nm) = false := beq_eq_false_iff_ne.mpr hne.symm
          simp only [hbeq]
          congr 1
          generalize lkenv.constants = xs
          induction xs with
          | nil => rfl
          | cons p ps ih =>
            by_cases hp : p.1 == c.name
            · have hpeq : p.1 = c.name := eq_of_beq hp
              have hne' : (p.1 == nm) = false := by rw [beq_eq_false_iff_ne, hpeq]; exact hne.symm
              simp only [List.filter_cons, List.find?_cons, bne, hp, Bool.not_true,
                Bool.false_eq_true, ↓reduceIte, hne']
              exact ih
            · have hne' : (p.1 != c.name) = true := by simp [bne, hp]
              simp only [List.filter_cons, hne', ↓reduceIte, List.find?_cons]
              by_cases hpm : p.1 == nm <;> simp [hpm, ih]
      exact hGo _ hNe
    rwa [hEq]
  refine ⟨⟨(pf.zip params).reverse.map (fun p => (some p.1, .vlam p.2))⟩,
    v2ObsWire_lctxOk_par hLc (fun entry hm => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hm; trivial) fun pfx fid A tl hSpl => ?_⟩
  have hLen : pfx.length + 1 + tl.length = params.length := by
    have h1 := congrArg List.length hSpl
    simp [List.length_map, List.length_reverse, List.length_zip, hpfL] at h1; omega
  let k := tl.length
  have hk : k < params.length := by omega
  have hZipLen : (pf.zip params).length = params.length := by simp [List.length_zip, hpfL]
  have hAt := congrArg (fun l => l[pfx.length]?) hSpl
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hAt
  simp only [List.getElem?_cons_zero, List.getElem?_eq_getElem (by
    simp [List.length_map, List.length_reverse, hZipLen]; omega :
      pfx.length < ((pf.zip params).reverse.map (fun p => (some p.1, VLocalDecl.vlam p.2))).length),
    List.getElem_map, List.getElem_reverse, List.getElem_zip, Option.some.injEq,
    Prod.mk.injEq, Option.some.injEq, VLocalDecl.vlam.injEq] at hAt
  have hIdx : (pf.zip params).length - 1 - pfx.length = k := by rw [hZipLen]; omega
  simp only [hIdx] at hAt
  have hTakeZip : List.take k (pf.zip params) = (pf.take k).zip (params.take k) := by
    apply List.ext_getElem (by simp [hpfL])
    intro i hi _; simp
  have hDrop := congrArg (fun l => l.drop (pfx.length + 1)) hSpl
  rw [show pfx ++ (some fid, VLocalDecl.vlam A) :: tl =
      (pfx ++ [(some fid, VLocalDecl.vlam A)]) ++ tl by simp,
    List.drop_left' (by simp), ← List.map_drop, List.drop_reverse,
    show (pf.zip params).length - (pfx.length + 1) = k by rw [hZipLen]; omega,
    hTakeZip] at hDrop
  obtain ⟨_, hTy, hTr⟩ := hEach k hk (by omega) (by omega) (by omega)
  exact ⟨pds[k]'(by omega), hAt.1 ▸ hTy, hAt.2 ▸ hDrop ▸ trExprS_mono_env hEnvLe hLkSub hTr⟩

private theorem ws3_lift_checkCtorsSpec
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
    {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool st : BitVec 64}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr}
    {resLvl : VLevel} {okInd : List Nat → Prop}
    {isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    {m2 : Mem 64} {P : Post [i32]}
    (hFresh : EnvFreshAligned lkenv env)
    (hS3Tc :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2ObsWireS3TcSound L1Mod L2PlainMod semL2Plain ro rt pool InBound
        (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps okInd tdCicOk)
    (hSt2 : V2IndObsWireSt2 env lkenv rt pool st lps lkIt params indices resLvl okInd
      isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m2)
    (hW : v2IndCheckCtorsSpec (ws3_posEnv (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
        tdCicOk (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) rt pool st)
      (st, ()) m2 P (fun _ _ _ _ => False)) :
    v2IndCheckCtorsSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) (st, ()) m2
      (fun r m3 => P r m3 ∧ ws3DataPost rt pool st lkenv r m3) (fun _ _ _ _ => False) := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  have hConj : v2ObsEnvConj Γc :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  obtain ⟨hRt, _, hDC, _⟩ := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hInc := hRt.2.2.2.2.2.1; have hDec := hRt.2.2.2.2.2.2.1
  have hCval := hDC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAxVal := hDC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCiAx := hDC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hFull2, ⟨hClean2, hEnvNl2, hItTyNl2⟩, hData2, hNgData2⟩ := hSt2
  rcases hFull2 with ⟨_, hIndAbs, _, _, envRaw, stRaw, lparams, nparams, indType, indName, origTy,
    ctors, nctors, h⟩
  rcases h with ⟨ngPfx, ngIdx', lh', ln', ic', nindices, lv', rl', rn', elimLvl', h⟩
  rcases h with ⟨isNz, isImp', isK', hasPrj', hasEta', hasLE', isRec', tmpErr', par', ta, h⟩
  rcases h with ⟨seen0, added0, idx0, min0, H2, ext1, envData, td1, lctxN', pfxNm, uRes, parFids,
    _, rest, F, h⟩
  rcases h with ⟨hst192, _, _, hnpLe, hParLen, hncEq, hncLe, _, hniLe, hparL, h⟩
  rcases h with ⟨htaL, hseen0L, _, _, _, hngLe, hFidsL, _, _, _, h⟩
  rcases h with ⟨hLps2, hLpsR2, _, _, hIndNm2, hIndNmR2, hOrig2, hOrigR2, hCtors2, hCtorsR2, h⟩
  rcases h with ⟨hPfx2, hRnNe, hRn2, _, _, _, hRl2, hRlR2, _, hIcNe, hIc2, hParFv2, hParOk2,
    hFrL2, hNdL2, h⟩
  rcases h with ⟨_, _, _, _, _, _, _, _, _, h⟩
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, hPre2, hAl2, _⟩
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
  have hm2 := hPreCc.2.2.2.2.2.2.2.2.2.2.2
  have ⟨hSlot2, hCd2, hVer2, hMeta2⟩ := hData2 envRaw stRaw lh' H2 ext1 envData td1 lctxN' _ _ _
    (by unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem sfCtxMem at hm2; fperm hm2)
    (lkTwoZoneExt_to_liveHeapInv (by fperm hm2) hPreCc.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1)
    hPreCc.2.2.2.1 hPreCc.2.2.2.2.2.2.2.1
    (by unfold v2IndTcSliceMem at hm2; fperm hm2) (by unfold v2IndTcSliceMem at hm2; fperm hm2)
  have ⟨hPfxKf2, hTdNg2⟩ := hNgData2 envRaw stRaw lh' ngPfx H2 ext1 td1 lctxN' _ _
    (by unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem sfCtxMem v2IndPosExtraMem
          sfNameGenMem at hm2; fperm hm2)
    (lkTwoZoneExt_to_liveHeapInv (by fperm hm2) hPreCc.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1)
    hPreCc.2.2.2.2.1 hPreCc.2.2.2.2.2.2.2.1
    (by unfold v2IndTcSliceMem at hm2; fperm hm2)
  have hPfxEqKf : pfxNm = lkKernelFreshName := hPfxKf2 pfxNm hPfx2
  have hTdNg2P : v2ObsTdNgenFresh pfxNm H2 lctxN' td1 := hPfxEqKf ▸ hTdNg2
  have hIndNmNe : indName ≠ 0#64 := v2_pos_liveName_ne_zero hIndNm2
  have hLpsNe : lparams ≠ 0#64 := (v2_liveLps_liveObj hLps2).1
  have hOrigNe : origTy ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hOrig2).1
  have hLpsRk : HeapReach H2 (rcSupp Rkeep) lparams := hRkeepEq ▸ hLpsR2
  have hIndNmRk : HeapReach H2 (rcSupp Rkeep) indName := hRkeepEq ▸ hIndNmR2
  have hOrigRk : HeapReach H2 (rcSupp Rkeep) origTy := hRkeepEq ▸ hOrigR2
  have hCtorsRk : HeapReach H2 (rcSupp Rkeep) ctors := hRkeepEq ▸ hCtorsR2
  have hRlRk : HeapReach H2 (rcSupp Rkeep) rl' := hRkeepEq ▸ hRlR2
  have hIcRk : HeapReach H2 (rcSupp Rkeep) ic' := TwoZoneReach.root (by
    simp only [Rkeep, Rrest, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hIcNe]
    simp only [bagSingle, ↓reduceIte]; omega)
  have hRnRk : HeapReach H2 (rcSupp Rkeep) rn' := TwoZoneReach.root (by
    simp only [Rkeep, Rrest, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hRnNe]
    simp only [bagSingle, ↓reduceIte]; omega)
  have hParRk : ∀ j (_hj : j < nparams.toNat) (hjl : j < par'.length),
      HeapReach H2 (rcSupp Rkeep) (par'[j]'hjl) := fun j hj hjl => TwoZoneReach.root (by
    have hne : par'[j]'hjl ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 (hParFv2 j hj hjl (by omega)).1).1
    have hpos := v2Obs_bagOfArrPrefix_pos hj hjl hne
    simp only [Rkeep, Rrest, rcSupp, bagAdd]; omega)
  dsimp only [v2IndCheckCtorsSpec] at hW ⊢
  refine ws3_rd64_eq (by unfold v2IndTcSliceMem v2IndTcOuterMem at hm2; fperm hm2) hW fun hW1 => ?_
  refine ws3_rd64_eq (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm2; fperm hm2) hW1 fun hW2 => ?_
  refine ws3_c0_conj hConj (by decide) (by decide) (by decide) hW2
    (ws3_inc_step_call hInc hIndNmNe hPreCc (v2_liveName_liveObj hIndNm2)
      (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
        simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hIndNmRk))))
    fun mA hW3 ⟨hLeA, hPreA⟩ => ?_
  let HA := H2.incAtN indName 1
  have hLpsA := liveLpsIn_mono_on hLeA (heapClosed_reach H2 _)
    (heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hLpsRk)
    hLps2
  have hLpsRA : HeapReach HA (rcSupp (bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr
      lh') (bagAdd (v2BagOfOptPtr indName) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))))) lparams :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLeA (fun _ hq => TwoZoneReach.root hq)
        lparams (heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢
                                                      omega) hLpsRk))
  refine ws3_rd64_eq (by
      have hmA := hPreA.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hmA; fperm hmA) hW3
    fun hW4 => ?_
  refine ws3_c0_conj hConj (by decide) (by decide) (by decide) hW4
    (ws3_inc_step_call hInc hLpsNe hPreA (v2_liveLps_liveObj hLpsA).2 (Or.inr (Or.inr hLpsRA)))
    fun mB hW5 ⟨hLeB, hPreB⟩ => ?_
  let HB := HA.incAtN lparams 1
  have hLe2B : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd envData.bag Rkeep))) H2 HB :=
    LkHeapLeOn.trans (hLeA.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
      (hLeB.anti fun p hp => heapReach_mono_roots (fun q hq => by
        simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H2 _)
          (hLeA.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
          (fun _ hq => TwoZoneReach.root hq) p hp))
  have hOrigB := liveExprIn_mono_on hLe2B (heapClosed_reach H2 _)
    (heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hOrigRk)
    hOrig2
  have hOrigRB : HeapReach HB (rcSupp (bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr
      lh') (bagAdd (v2BagOfOptPtr lparams) (bagAdd (v2BagOfOptPtr indName)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))))) origTy :=
    heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe2B (fun _ hq => TwoZoneReach.root hq)
        origTy (heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢
                                                     omega) hOrigRk))
  refine ws3_rd64_eq (by
      have hmB := hPreB.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hmB; fperm hmB) hW5
    fun hW6 => ?_
  refine ws3_c0_conj hConj (by decide) (by decide) (by decide) hW6
    (ws3_inc_step_call hInc hOrigNe hPreB (liveExprIn_liveObjAtH hOrigB) (Or.inr (Or.inr hOrigRB)))
    fun mC hW7 ⟨hLeC, hPreC⟩ => ?_
  let HC := HB.incAtN origTy 1
  have hLe2C : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd envData.bag Rkeep))) H2 HC :=
    LkHeapLeOn.trans hLe2B (hLeC.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe2B (fun _ hq => TwoZoneReach.root hq) p
        hp))
  have hPreC' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr indName)
    (bagAdd (v2BagOfOptPtr lparams) (bagAdd (v2BagOfOptPtr origTy)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))) (fun q => by simp only [bagAdd]; omega) hPreC
  have hmC := hPreC'.2.2.2.2.2.2.2.2.2.2.2
  refine ws3_rd64_eq (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hmC; fperm hmC) hW7 fun hW8 => ?_
  refine ws3_rd64_eq (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hmC; fperm hmC) hW8
    fun hW9 => ?_
  refine ws3_rd64_eq (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hmC; fperm hmC) hW9
    fun hW10 => ?_
  refine ws3_c1_conj hConj (by decide) (by decide) (by decide) hW10
    (k2 := fun cval m4 => ∃ H4,
      LkHeapLeOn (HeapReach HC (rcSupp (bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr
        lh') (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))))) HC H4 ∧
      (cval ≠ 0#64 →
        LkConstantVal.Realizes H4 LkPersistMap.empty ⟨lkIt.name, lps, lkIt.type⟩ cval) ∧
      v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' H4 ext1 envData td1 lctxN'
        (bagAdd (v2BagOfOptPtr cval) (bagAdd (v2BagOfOptPtr ngPfx) Rrest))
        (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
          (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Fcc)) m4)
    ⟨_, v2_cc_cval_mk_step hCval hIndNmNe hLpsNe hOrigNe hPreC'
      (liveNameIn_mono_on hLe2C (heapClosed_reach H2 _)
        (heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
          hIndNmRk) hIndNm2)
      (liveLpsIn_mono_on hLe2C (heapClosed_reach H2 _)
        (heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
          hLpsRk) hLps2)
      (liveExprIn_mono_on hLe2C (heapClosed_reach H2 _)
        (heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
          hOrigRk) hOrig2)
      fun cval H4 m4 hleC4 hcval hPre4 => ⟨H4, hleC4, hcval, hPre4⟩, fun _ _ h => h⟩
    fun cval m4 hW11 ⟨H4, hleC4, hcval, hPre4⟩ => ?_
  by_cases hcval0 : cval = 0#64
  · rw [ite_eq_left hcval0] at hW11 ⊢; exact ⟨hW11, fun h0 => absurd h0 (by decide)⟩
  · rw [ite_eq_right hcval0] at hW11 ⊢
    refine ws3_c1_conj hConj (by decide) (by decide) (by decide) hW11
      (k2 := fun aval m5 => ∃ H5,
        LkHeapLeOn (HeapReach H4 (rcSupp (bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr
          lh') (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))))) H4 H5 ∧
        (aval ≠ 0#64 → LkAxiomVal.Realizes H5 LkPersistMap.empty
          ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩ aval) ∧
        v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' H5 ext1 envData td1 lctxN'
          (bagAdd (v2BagOfOptPtr aval) (bagAdd (v2BagOfOptPtr ngPfx) Rrest))
          (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
            (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Fcc)) m5)
      ⟨_, v2_cc_ax_val_mk_step hAxVal hcval0 hPre4 (hcval hcval0)
        fun aval H5 m5 hle45 haval hPre5 => ⟨H5, hle45, haval, hPre5⟩, fun _ _ h => h⟩
      fun aval m5 hW12 ⟨H5, hle45, haval, hPre5⟩ => ?_
    by_cases haval0 : aval = 0#64
    · rw [ite_eq_left haval0] at hW12 ⊢; exact ⟨hW12, fun h0 => absurd h0 (by decide)⟩
    · rw [ite_eq_right haval0] at hW12 ⊢
      refine ws3_c1_conj hConj (by decide) (by decide) (by decide) hW12
        (k2 := fun aci m6 => ∃ H6,
          LkHeapLeOn (HeapReach H5 (rcSupp (bagAdd td1.bag (bagAdd envData.bag
            (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))))) H5 H6 ∧
          (aci ≠ 0#64 → LiveCInfoIn H6 aci (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) ∧
          v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' H6 ext1 envData td1 lctxN'
            (bagAdd (v2BagOfOptPtr aci) (bagAdd (v2BagOfOptPtr ngPfx) Rrest))
            (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
              (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Fcc)) m6)
        ⟨_, v2_cc_cinfo_mk_ax_step hCiAx haval0 hPre5 (haval haval0)
          fun aci H6 m6 hle56 haci hPre6 => ⟨H6, hle56, haci, hPre6⟩, fun _ _ h => h⟩
        fun aci m6 hW13 ⟨H6, hle56, haci, hPre6⟩ => ?_
      by_cases haci0 : aci = 0#64
      · rw [ite_eq_left haci0] at hW13 ⊢; exact ⟨hW13, fun h0 => absurd h0 (by decide)⟩
      · rw [ite_eq_right haci0] at hW13 ⊢
        have hSubT : ∀ {Ha Hb : LkHeapMap} {Ra Rb : Bag},
            LkHeapLeOn (HeapReach Ha (rcSupp Ra)) Ha Hb → (∀ q, Rb q ≤ Ra q) →
            LkHeapLeOn (HeapReach Ha (rcSupp Rb)) Ha Hb := fun h hsub =>
          h.anti fun _ => heapReach_mono_roots fun q hq => by
            have := hsub q; simp only [rcSupp] at hq ⊢; omega
        have hLe26 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd envData.bag Rkeep))) H2 H6 :=
          lkHeapLeOn_reach_trans
            (lkHeapLeOn_reach_trans
              (lkHeapLeOn_reach_trans hLe2C
                (hSubT hleC4 fun q => by simp only [Rkeep, bagAdd]; omega))
              (hSubT hle45 fun q => by simp only [Rkeep, bagAdd]; omega))
            (hSubT hle56 fun q => by simp only [Rkeep, bagAdd]; omega)
        have hSwBag : ∀ (tdB edB R : Bag), bagAdd edB (bagAdd tdB R) = bagAdd tdB (bagAdd edB R) :=
          fun _ _ _ => by funext q; simp only [bagAdd]; omega
        have hAl6 : V2IndObsEnvTableAligned m6 envData lkenv :=
          v2Obs_envTableAligned_of_leOn hPreCc.2.2.2.1
            (hLe26.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
            (hSwBag td1.bag envData.bag _ ▸ hPreCc.2.2.2.2.2.2.2.2.1)
            (hSwBag td1.bag envData.bag _ ▸ hPre6.2.2.2.2.2.2.2.2.1)
            (by unfold v2IndTcSliceMem at hm2; fperm hm2)
            (by have hm6' := hPre6.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm6'
                fperm hm6') hAl2
        have hSlot6 := v2Obs_envSlotsMatch_mono (R := Rkeep) hPreCc.2.2.2.1
          hPre6.2.2.2.2.2.2.2.2.1.1.1 hLe26 hSlot2
        let RnonEnv6 := bagAdd td1.bag (bagAdd (v2BagOfOptPtr lh')
          (bagAdd (v2BagOfOptPtr aci) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
        let Fadd6 := td1.mem (H6, ext1) stRaw rt pool envRaw ⋆
          v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr'
            (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
              (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Fcc))
        have hm6 := hPre6.2.2.2.2.2.2.2.2.2.2.2
        refine ws3_rd64_eq (by
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm6; fperm hm6) hW13
          fun hW14 => ?_
        refine ws3_rd64_eq (by
            unfold v2IndTcSliceMem v2IndTcOuterMem at hm6; fperm hm6) hW14 fun hW15 => ?_
        have hInv6S : v2HeapInv H6 (bagAdd envData.bag RnonEnv6) := by
          have hEq : bagAdd envData.bag RnonEnv6 = bagAdd td1.bag (bagAdd envData.bag
              (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr aci)
                (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))) := by
            funext q; simp only [RnonEnv6, bagAdd]; omega
          exact hEq ▸ hPre6.2.2.2.2.2.2.2.2.1
        have hSp6Add : v2EnvExtSplit ext1 envRaw envData Fadd6 :=
          v2EnvExtSplit_mono (v2EnvExtSplit_of_framedSplit (H := H6) hPre6.2.2.2.2.2.2.2.2.2.1)
            fun _ hq mx hmx => hq mx (by dsimp only [Fadd6] at hmx; fperm hmx)
        refine ws3_c1_conj hConj (by decide) (by decide) (by decide) hW15
          (v2ObsWire_envAddConst_of_canon deps api hL2Sub ro hL1Le hB128 hPre6.1 hPre6.2.2.2.1
            hPre6.2.2.2.2.2.1 (fun _ h => by cases h) (haci haci0)
            (TwoZoneReach.root (by
              simp only [RnonEnv6, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right haci0]
              simp only [bagSingle, ↓reduceIte]; omega)) hInv6S hSp6Add
            (by unfold v2IndTcSliceMem at hm6; dsimp only [Fadd6]; fperm hm6) hAl6 hSlot6)
          fun arc m7 hW16 ⟨H7, ext7, ed7, hSub67, hExtKeep7, hExtNew7, hEnv7, hAr7, hInv7, hFr7,
            hm7, hAddOk⟩ => ?_
        have hInv7D : v2HeapInv H7 (rcAdd1 (bagAdd td1.bag (bagAdd ed7.bag Rkeep)) aci) := by
          have hEq : rcAdd1 (bagAdd td1.bag (bagAdd ed7.bag Rkeep)) aci =
              bagAdd ed7.bag RnonEnv6 := by
            funext q; simp only [RnonEnv6, Rkeep, rcAdd1, bagAdd, v2BagOfOptPtr]
            rw [ite_eq_right haci0]; simp only [bagSingle]; split <;> omega
          exact hEq ▸ hInv7
        refine ws3_c_conj hConj (by decide) (by decide) (by decide) hW16
          (k2 := fun _ m8 => ∃ H8,
            LkHeapLeOn (HeapReach H7 (rcSupp (bagAdd td1.bag (bagAdd ed7.bag Rkeep)))) H7 H8 ∧
            v2HeapInv H8 (bagAdd td1.bag (bagAdd ed7.bag Rkeep)) ∧
            (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext7 ⋆ ed7.mem (H7, ext7) envRaw ⋆ Fadd6) m8)
          ⟨_, hDec (rt, aci, ()) m7 _ _ (v2HeapInv_dec hFr7 hInv7D (by fperm hm7)
            fun _ H8 m8 hle78 _ hInv8 hm8 => ⟨H8, hle78, hInv8, by fperm hm8⟩), fun _ _ h => h⟩
          fun _ m8 hW17 ⟨H8, hle78, hInv8, hm8⟩ => ?_
        by_cases harc : arc ≠ 0#32
        · rw [ite_eq_left harc] at hW17 ⊢
          exact ⟨hW17, fun h0 => by by_cases h1 : arc = 1#32 <;> simp [h1] at h0⟩
        · rw [ite_eq_right harc] at hW17 ⊢
          obtain ⟨hVer7, hAl7, hSlot7, hQi7, hTl7⟩ := hAddOk (Classical.not_not.mp harc)
          have hMeta7 : v2ObsEnvMetaMatch ed7 lkenvTmp :=
            ⟨by rw [hQi7]; exact hMeta2.1, by rw [hTl7]; exact hMeta2.2⟩
          have hLe68 : LkHeapLeOn (HeapReach H6 (rcSupp (bagAdd td1.bag Rkeep))) H6 H8 :=
            lkHeapLeOn_reach_trans (hSub67.anti fun _ _ => trivial)
              (hSubT hle78 fun q => by simp only [bagAdd]; omega)
          have hLe28 : LkHeapLeOn (HeapReach H2 (rcSupp Rkeep)) H2 H8 :=
            lkHeapLeOn_reach_trans
              (hSubT hLe26 fun q => by simp only [bagAdd]; omega)
              (hSubT hLe68 fun q => by simp only [bagAdd]; omega)
          have hPre8 := ws3_mkPre8 hPre6 hExtKeep7 hExtNew7 hEnv7 hAr7 hLe68 hle78 hInv8
            (by dsimp only [Fadd6] at hm8; fperm hm8)
          have hAl8 : V2IndObsEnvTableAligned m8 ed7 lkenvTmp :=
            v2Obs_envTableAligned_of_leOn hEnv7
              (hle78.anti fun _ => heapReach_mono_roots fun q hq => by
                simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
              hInv7 (by have hEq : bagAdd ed7.bag (bagAdd td1.bag Rkeep) =
                          bagAdd td1.bag (bagAdd ed7.bag Rkeep) := by funext q; simp only [bagAdd]
                                                                      omega
                        exact hEq ▸ hInv8)
              hm7 (by have hm8' := hPre8.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm8'
                      fperm hm8') hAl7
          have hSlot8 := v2Obs_envSlotsMatch_mono (R := bagAdd td1.bag Rkeep) hEnv7 hInv8.1.1
            (hle78.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hSlot7
          have hLhR2 : lh' ≠ 1#64 → HeapReach H2 (rcSupp Rkeep) lh' := fun hne =>
            heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
              (ws3_lctx_lh_reach hPreCc.2.2.2.2.2.2.2.1 hne)
          have hLift8 : ∀ p, HeapReach H2 (rcSupp Rkeep) p → HeapReach H8 (rcSupp Rkeep) p :=
            fun p hp => heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe28
              (fun _ hq => TwoZoneReach.root hq) p hp
          have hVer8 : ∃ (v_td : BitVec 64) (d : Nat), d ≤ 2 ∧
              ed7.ver = v_td + BitVec.ofNat 64 d ∧ td1.envVer = lkTcEnvVerTag envRaw v_td := by
            rcases hVer7 with h1 | h2
            · exact ⟨envData.ver, 1, by omega, h1, hVer2⟩
            · exact ⟨envData.ver, 2, by omega, h2, hVer2⟩
          have hLe28Td : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd td1.bag
              (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H2 H8 := by
            have h2A : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd td1.bag (bagAdd (v2BagOfOptPtr lh')
                (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H2 HA := ws3_leOn_incAtN
            have h2B := lkHeapLeOn_reach_trans h2A (ws3_leOn_incAtN (px := lparams))
            have h2C := lkHeapLeOn_reach_trans h2B (ws3_leOn_incAtN (px := origTy))
            have h24 := lkHeapLeOn_reach_trans h2C
              (hSubT hleC4 (fun q => by simp only [bagAdd]; omega))
            have h25 := lkHeapLeOn_reach_trans h24
              (hSubT hle45 (fun q => by simp only [bagAdd]; omega))
            have h26 := lkHeapLeOn_reach_trans h25
              (hSubT hle56 (fun q => by simp only [bagAdd]; omega))
            have h27 := lkHeapLeOn_reach_trans h26 (hSub67.anti fun _ _ => trivial)
            exact lkHeapLeOn_reach_trans h27
              (hSubT hle78 (fun q => by simp only [Rkeep, bagAdd]; omega))
          have hTdNg8 : v2ObsTdNgenFresh pfxNm H8 lctxN' td1 :=
            v2ObsWire_tdNgenFresh_mono hPreCc.2.2.2.2.2.2.2.1 hLe28Td hTdNg2P
          have hRdy8 : v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx' H8 envRaw ed7 lctxN' td1 := by
            refine ⟨hTdNg8, Or.inl ?_⟩
            rw [hVer2]
            rcases hVer7 with h1 | h2
            · rw [h1]
              exact Ne.symm (v2ObsWire_envVer_add_ne hPre8.2.2.2.1.1 (by omega) (by decide))
            · rw [h2]
              exact Ne.symm (v2ObsWire_envVer_add_ne hPre8.2.2.2.1.1 (by omega) (by decide))
          obtain ⟨Δpar, hΔpar⟩ := ws3_parOk_of_st2 (indices := indices) (resLvl := resLvl)
            (isKB := isKB) (hasLEB := hasLEB) hFresh hIndAbs (by omega) hPreCc.2.2.2.2.2.2.2.1
            hParOk2
          have hParOk8 :
              let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
              let vd0 : VInductDecl :=
                { uvars := lps.length, params := params, types := [vIt0], level := resLvl
                , largeElim := hasLEB, isK := isKB }
              ∃ Δp, v2ObsWireLctxOk (vd0.addIndTypes env) lkenvTmp lps H8 lctxN' lh' Δp :=
            ⟨Δpar, v2ObsWire_lctxOk_mono hLe28 (heapClosed_reach H2 _) (TwoZoneReach.root (by
              have hne : lh' ≠ 0#64 := by
                cases hPreCc.2.2.2.2.2.2.2.1 with | nil => decide | cons _ hc _ _ => exact hc.1
              simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle,
                ↓reduceIte]; omega)) hΔpar⟩
          have hm8Ctors : (cell64 (st + 80#64) ctors ⋆
              (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext7 ⋆
               td1.mem (H8, ext7) stRaw rt pool envRaw ⋆ ed7.mem (H8, ext7) envRaw ⋆ cell64 st rt ⋆
               cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) tmpErr' ⋆
               sfLocalCtxMem (st + 168#64) lh' ln' pool ⋆
               sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
               cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
               cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) ic' ⋆
               sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆ cell64 (st + 216#64) nindices ⋆
               array64 (st + 272#64) par' ⋆ array64 (st + 2096#64) ta ⋆
               cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆
               cell64 (st + 112#64) rl' ⋆ cell64 (st + 128#64) rn' ⋆
               cell (t := i32) (st + 140#64) isImp' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
               cell (t := i32) (st + 156#64) hasLE' ⋆ array64 (st + 1584#64) seen0 ⋆ Fcc)) m8 := by
            have hm8' := hPre8.2.2.2.2.2.2.2.2.2.2.2
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm8'
            fperm hm8'
          refine ws3_rd64_eq hm8Ctors hW17 fun hLoopEx => ?_
          obtain ⟨k, hLoopW⟩ := hLoopEx
          have hCleanTmp := v2ObsWire_ctorFieldsClean_setConst_ax
            (av := ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩) hClean2
          have hEnvNlTmp := v2ObsWire_envNoLet_setConst_ax
            (av := ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩) hEnvNl2 hItTyNl2
          refine ⟨k, ws3_lift_checkCtorsLoop deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
            hS3Tc hMeta7 hEnvNlTmp hIndAbs hst192 hnpLe hniLe hparL hFidsL k lkIt.ctors ctors 0#64
            ngIdx' 0#32
            tmpErr' ta seen0 H8 ext7 td1 m8 (by simp; omega) htaL hseen0L (by omega)
            (v2Obs_listRealizes_monoOn_s1
              (P := fun Hx => LkConstructor.Realizes Hx LkPersistMap.empty)
              hLe28 (heapClosed_reach H2 _)
              (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLe28 (heapClosed_reach H2 _) hq)
              hCtorsRk hCtors2)
            (hLift8 ctors hCtorsRk) (List.all_eq_true.mp hCleanTmp) (fun _ h _ => by simp at h)
            (liveLpsIn_mono_on hLe28 (heapClosed_reach H2 _) hLpsRk hLps2) (hLift8 lparams hLpsRk)
            (liveNameIn_mono_on hLe28 (heapClosed_reach H2 _) (TwoZoneReach.root (by
              have hne := v2_pos_liveName_ne_zero hPfx2
              simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
              simp only [bagSingle, ↓reduceIte]; omega)) hPfx2)
            (liveNameIn_mono_on hLe28 (heapClosed_reach H2 _) hIndNmRk hIndNm2)
            (hLift8 indName hIndNmRk)
            (liveExprIn_mono_on hLe28 (heapClosed_reach H2 _) hIcRk hIc2) (hLift8 ic' hIcRk)
            (liveLevelIn_mono_on hLe28 (heapClosed_reach H2 _) hRlRk hRl2) (hLift8 rl' hRlRk)
            (liveNameIn_mono_on hLe28 (heapClosed_reach H2 _) hRnRk hRn2) (hLift8 rn' hRnRk)
            (fun j hj hjl hjf =>
              ⟨liveExprIn_mono_on hLe28 (heapClosed_reach H2 _) (hParRk j hj hjl)
                (hParFv2 j hj hjl hjf).1,
               v2FvarInLctx_mono hLe28 hPreCc.2.2.2.2.2.2.2.1 hLhR2 (hParFv2 j hj hjl hjf).2,
               hLift8 _ (hParRk j hj hjl)⟩)
            hAl8 hSlot8 (v2Obs_lctxAllCdeclNoLet_mono hLe28 hPreCc.2.2.2.2.2.2.2.1 hLhR2 hCd2)
            (v2ObsLctxFreshAt_mono hLe28 hInv8.1.1 hPreCc.2.2.2.2.2.2.2.1 hLhR2 (Nat.le_refl _)
              hFrL2)
            (v2ObsLctxNoDup_mono hLe28 hInv8.1.1 hPreCc.2.2.2.2.2.2.2.1 hLhR2 hNdL2)
            hParOk8 (fun _ => hRdy8) (fun _ => hVer8) hPre8 hLoopW⟩

public section

/-- **Wired Compiled Stage-3 Extraction (`CastB`, `0` `hNonEasy`, `0` `hSync`, `0` `hFieldBr`!):**
constructively lifts `V2IndObsWireSt2` → `v2Stage3CheckOkCastB ∧ V2IndObsWireSt3` on real
compiled `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro`! -/
theorem v2ObsWire_stage3_check_ctors_castB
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
    {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool st : BitVec 64}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr}
    {resLvl : VLevel} {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    {m2 : Mem 64} {Q2 : Post [i32]}
    (hFresh : EnvFreshAligned lkenv env)
    (hNE : ∃ us0, us0.length = lps.length ∧ okInd us0) (hOkV : okV lps)
    (hMeta3 :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TcCastMeta InBound (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env)
        (fun _ _ _ _ _ _ => False) (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hS3Tc :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2ObsWireS3TcSound L1Mod L2PlainMod semL2Plain ro rt pool InBound
        (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps okInd tdCicOk)
    (hCoh :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ us, us.length = lps.length → okInd us →
        ∀ Δ e, TrExprCohSub InBound (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env)
          (fun _ _ _ _ _ _ => False)
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps
          (fun i => us.getD i 0) Δ e)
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
    (hCtorLvls :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      let envInd := vd0.addIndTypes env
      let budInd := addIndTypesBudget budSub vd0 okInd
      let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
      ∀ c ∈ lkIt.ctors,
        (∀ us, us.length = lps.length → okInd us →
          LkExprLevelsBound InBound budInd envInd lps (fun i => us.getD i 0) c.type) ∧
        (∀ Δ e, lkExprLC e →
          (∀ us, us.length = lps.length → okInd us →
            ∃ e' T, TrExprS envInd lkenvTmp lps Δ e e' ∧
              HasTypeCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lps.length
                (fun i => us.getD i 0) Δ.toVCtx e' T) →
          ∀ us, us.length = lps.length → okInd us →
            TcInferPreCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp lps
              (fun i => us.getD i 0) Δ true e))
    (hCanonHooks : ∀ (vCtors : List VInductCtor),
      vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name) →
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      V2IndObsCanonHooksOk env vd)
    (hParamAl : V2IndObsCtorParamAlign env lkenv lps lkIt params indices resLvl isKB hasLEB)
    (hSt2 : V2IndObsWireSt2 env lkenv rt pool st lps lkIt params indices resLvl okInd
      isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m2)
    (hQ2 : sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_check_ctors" [i64] [i32]
      (st, ()) m2 Q2 (fun _ _ _ _ => False)) :
    sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_check_ctors" [i64] [i32]
      (st, ()) m2
      (fun r m3 => Q2 r m3 ∧ (r.1 = 0#32 →
        ∃ vCtors : List VInductCtor,
          v2Stage3CheckOkCastB InBound budSub env (fun _ _ _ _ _ _ => False) lkenv lps lkIt
            params indices resLvl vCtors okInd isRecB isImpredB isKB hasProjsB hasLEB ∧
          V2IndObsWireSt3 env lkenv rt pool st lps lkIt params indices resLvl vCtors okInd
            isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m3))
      (fun _ _ _ _ => False) := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hConj : v2ObsEnvConj Γc :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  have hMono : v2ObsEnvPostMono Γc :=
    sfV2IndCanonPreEnv_postMono L1Mod L2PlainMod semL2Plain ro hSemM
  have hSoundAll := v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro
  have hCcSpec := hSoundAll.2.2.2.2.2.2.1
  have hIndAbs : lkenv.find? lkIt.name = none := hSt2.1.2.1
  have hEnvNlTmp := v2ObsWire_envNoLet_setConst_ax
    (av := ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩) hSt2.2.1.2.1 hSt2.2.1.2.2
  have hCalP := v2ObsWire_posEnv_stage3Callees (st0 := st) deps api hL2Sub ro hL1Le hB128 hL1Wf
    hSemM hSemA hIndAbs hEnvNlTmp hNE hOkV hMeta3 hS3Tc hCoh hNonLit hProjNoOcc hCtorLvls
    hCanonHooks
  have hWalkP := v2Obs_checkCtors_walk hFresh hCalP hParamAl v2ObsWire_lctxOk_empty hSt2.1
  have hWalkC := ws3_lift_checkCtorsSpec deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
    hFresh hS3Tc hSt2 hWalkP
  have hCallC := hCcSpec (st, ()) m2 _ _ hWalkC
  have ⟨us0, hus0L, hus0Ok⟩ := hNE
  refine hMono _ _ _ _ _ _ _ _ (fun r m3 ⟨hq, hTgt, hDat⟩ => ⟨hq, fun hrc0 => ?_⟩)
    (hConj hQ2 hCallC)
  obtain ⟨vCtors, hChk, hSt3⟩ := hTgt hrc0
  refine ⟨vCtors, hChk, hSt3, hSt2.2.1.1, hNonLit.1, hNonLit.2.1, hNonLit.2.2.2.2.2.2,
    fun vC hvC k hk => ?_, hDat hrc0⟩
  have hWfb := (hChk.2.2.2.2.2.2.2.2.2.1 us0 hus0L hus0Ok vC hvC).1
  simpa only [UnivV2IndObsDischargeL1.v2Obs_singleVd, Nat.zero_add] using
    v2ObsWire_isPosField_of_wfCastB hWfb k hk

/-- **Wired Compiled Stage-3 Extraction (`v2IndStagesObs.3` Drop-In, `0` `hNonEasy`, `0` `hSync`):**
lifts `v2ObsWire_stage3_check_ctors_castB` via `v2Stage3CheckOkCastB_to_checkOk`, directly
delivering `v2Stage3CheckOk ∧ V2IndObsWireSt3`! -/
theorem v2ObsWire_stage3_check_ctors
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
    {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool st : BitVec 64}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr}
    {resLvl : VLevel} {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    {m2 : Mem 64} {Q2 : Post [i32]}
    (hFresh : EnvFreshAligned lkenv env)
    (hNE : ∃ us0, us0.length = lps.length ∧ okInd us0) (hOkV : okV lps)
    (hMeta3 :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TcCastMeta InBound (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env)
        (fun _ _ _ _ _ _ => False) (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hS3Tc :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2ObsWireS3TcSound L1Mod L2PlainMod semL2Plain ro rt pool InBound
        (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps okInd tdCicOk)
    (hCoh :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ us, us.length = lps.length → okInd us →
        ∀ Δ e, TrExprCohSub InBound (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env)
          (fun _ _ _ _ _ _ => False)
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps
          (fun i => us.getD i 0) Δ e)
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
    (hCtorLvls :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      let envInd := vd0.addIndTypes env
      let budInd := addIndTypesBudget budSub vd0 okInd
      let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
      ∀ c ∈ lkIt.ctors,
        (∀ us, us.length = lps.length → okInd us →
          LkExprLevelsBound InBound budInd envInd lps (fun i => us.getD i 0) c.type) ∧
        (∀ Δ e, lkExprLC e →
          (∀ us, us.length = lps.length → okInd us →
            ∃ e' T, TrExprS envInd lkenvTmp lps Δ e e' ∧
              HasTypeCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lps.length
                (fun i => us.getD i 0) Δ.toVCtx e' T) →
          ∀ us, us.length = lps.length → okInd us →
            TcInferPreCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp lps
              (fun i => us.getD i 0) Δ true e))
    (hCanonHooks : ∀ (vCtors : List VInductCtor),
      vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name) →
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      V2IndObsCanonHooksOk env vd)
    (hParamAl : V2IndObsCtorParamAlign env lkenv lps lkIt params indices resLvl isKB hasLEB)
    (hCastInd : ∀ (vCtors : List VInductCtor),
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ us, us.length = lps.length → okInd us →
        let v := fun i => us.getD i 0
        let budInd := addIndTypesBudget budSub vd okInd
        ∀ {Γ A u}, InBound (u.eval v) →
          HasTypeCastB InBound budInd (vd.addIndTypes env) (fun _ _ _ _ _ _ => False) lps.length v
            Γ A (.sort u) →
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
          HasTypeCastB InBound budInd (vd.addIndTypes env) (fun _ _ _ _ _ _ => False) lps.length v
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
    (hSt2 : V2IndObsWireSt2 env lkenv rt pool st lps lkIt params indices resLvl okInd
      isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m2)
    (hQ2 : sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_check_ctors" [i64] [i32]
      (st, ()) m2 Q2 (fun _ _ _ _ => False)) :
    sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_check_ctors" [i64] [i32]
      (st, ()) m2
      (fun r m3 => Q2 r m3 ∧ (r.1 = 0#32 →
        ∃ vCtors : List VInductCtor,
          v2Stage3CheckOk InBound budSub env lkenv lps lkIt params indices resLvl vCtors okInd
            isRecB isImpredB isKB hasProjsB hasLEB ∧
          V2IndObsWireSt3 env lkenv rt pool st lps lkIt params indices resLvl vCtors okInd
            isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m3))
      (fun _ _ _ _ => False) :=
  sfV2IndCanonPreEnv_postMono L1Mod L2PlainMod semL2Plain ro hSemM _ _ _ _ _ _ _ _
    (fun _ _ ⟨hq, hobs⟩ => ⟨hq, fun h0 =>
      let ⟨vCtors, hcb, hst3⟩ := hobs h0
      ⟨vCtors, v2Stage3CheckOkCastB_to_checkOk (hCastInd vCtors) (hIdxArgs vCtors)
        (hNonRecStr vCtors) hcb, hst3⟩⟩)
    (v2ObsWire_stage3_check_ctors_castB deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
      hFresh hNE hOkV hMeta3 hS3Tc hCoh hNonLit hProjNoOcc hCtorLvls hCanonHooks hParamAl hSt2 hQ2)

end

#assert_std3 ws3DataPost
#assert_std3 ws3_lift_dupLoop
#assert_std3 ws3_lift_checkCtorsEnd
#assert_std3 v2ObsWire_stage3_check_ctors_castB
#assert_std3 v2ObsWire_stage3_check_ctors

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireStage3
