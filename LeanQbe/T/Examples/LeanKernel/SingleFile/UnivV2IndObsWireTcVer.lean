/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeC1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeWhnfCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeWhnf
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeWhnf2a
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlue
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs End-to-End Wire — Compiled TC-Adapter `envVer` Preservation
  (`SingleFile/UnivV2IndObsWireTcVer`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Compiled TC-Adapter `envVer` Preservation (`v2ObsWire_tcEnsureSort_ver_of_canon`,
   `v2ObsWire_tcWhnf_ver_of_canon`, `v2ObsWire_tcCheck_ver_of_canon`,
   `v2ObsWire_tcInfer_ver_of_canon`, `v2ObsWire_tcIsDefEq_ver_of_canon`):**
   lifts `v2PlainTc5_budgetApi_5entries_uncond` + `v2Mr128CacheExitBridge_holds` directly onto
   `sfV2IndCanonPreEnv`, proving `td'.envVer = lkTcEnvVerTag envRaw envData.ver` after every
   `lk_v2_ind_tc_*` call!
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
    throwError "SingleFile.UnivV2IndObsWireTcVer leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireTcVer

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone Core.ProofsData
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq TypeChecker.EngineWpState
  TypeChecker.EngineWpCore TypeChecker.EngineWpCore2 TypeChecker.LocalCtxProofs
open Spec
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase UnivDeclStepTotalSafeTcBase
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf
  lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_unpack_mh)
open UnivTcDefEqDeltaWpBase (liveExprIn_liveObjAtH lkExprTag liveExprIn_lkObjTagSpec)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp rcFull)
open UnivTcTotalTermBase (LiveLctxChainMemSafe SfTcMemSafeCfg RcReachMs)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub lkHeapReachPart)
open UnivMpzBoundLeEnv (sfMpzBoundLe_lift_asm)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv)
open UnivArenaDriverWpBase (sfCanonΓL1_has_ngen_init_kernel_fresh_ext lkNameMkStrExtDecSpec)
open UnivMpzBoundLeReach (SfTcMemSafeInvAtMemReachCleanEx lkHeapMaskTwoZone
  liveExprIn_mask_iff liveLpsIn_mask_iff rcReachMs_mask_iff)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivV2Layer1bGlue (sfMpzBoundLe_budgetApi_7entries_Γ1b_rawExt)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase
open UnivV2SimpleIndSafeChecks1 UnivV2SimpleIndSafeTop
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage1Loop
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe UnivV2IndObsCalleesCloseStages
open UnivV2IndObsFinalCloseTcBridge (v2Obs_canon_has_alloc_free_err_dec)
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnfCore
open UnivV2IndObsFieldBridgeWhnf (v2Obs_fb_lift_ext)
open UnivV2IndObsFieldBridgeWhnf2a (v2Obs_fb2_mem_core_fns v2Obs_fb2_envRecArityOk_mono
  v2Obs_fb2_cell32_dom_eq v2Obs_fb2_lift_l2_to_canon v2Obs_fb2_exprTail_step)
open UnivV2IndObsWireBase UnivV2IndObsWireEnv
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Shared TC-Adapter `envVer` Preservation on `sfV2IndCanonPreEnv` -/

private theorem ws02_cell64_eq {a v1 v2 : BitVec 64} {F1 F2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell64 a v1 ⋆ F1) m) (h2 : (cell64 a v2 ⋆ F2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))

private theorem ws02_cell64_mem_base {a v : BitVec 64} {m : Mem 64} (h : cell64 a v m) :
    a ∈ m := by
  have h1 : region a 8 m := cell_to_region h
  obtain ⟨bs, hlen, hm⟩ := h1
  rw [hm, ExtHashMap.mem_iff_isSome_getElem?, get?_At _ _ _ (by rw [hlen]; decide)]
  rw [Option.isSome_iff_exists]
  exact ⟨bs[0]'(by omega), by simp [hlen]⟩

private theorem ws02_env_mem_ext_eq {H : LkHeapMap} {ext1 ext2 : AllocMap}
    {envRaw : BitVec 64} {ed : LkDecodeEnvData}
    (hEq : ed.es ≠ 0#64 → ext1 ed.es = ext2 ed.es) :
    ed.mem (H, ext1) envRaw = ed.mem (H, ext2) envRaw := by
  funext mx; unfold LkDecodeEnvData.mem
  by_cases hes : ed.es = 0#64
  · rw [ite_eq_left hes, ite_eq_left hes]
  · rw [ite_eq_right hes, ite_eq_right hes]
    cases ed.tokEs with
    | none => rfl
    | some allocSz =>
      simp only [UnivDecodeBridgeWpBase.lkDecodeModel, UnivDecodeBridgeWpBase.lkDecodeRawLive,
        hEq hes]

private theorem ws02_exprMap_mem_ext_eq {H : LkHeapMap} {ext1 ext2 : AllocMap}
    {p : BitVec 64} {d : LkDecodeExprMapData}
    (hEq : d.es ≠ 0#64 → ext1 d.es = ext2 d.es) :
    d.mem (H, ext1) p = d.mem (H, ext2) p := by
  funext mx; unfold LkDecodeExprMapData.mem
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes, ite_eq_left hes]
  · rw [ite_eq_right hes, ite_eq_right hes]
    cases d.tokEs with
    | none => rfl
    | some allocSz =>
      simp only [UnivDecodeBridgeWpBase.lkDecodeModel, UnivDecodeBridgeWpBase.lkDecodeRawLive,
        hEq hes]

private theorem ws02_exprPset_mem_ext_eq {H : LkHeapMap} {ext1 ext2 : AllocMap}
    {p : BitVec 64} {d : LkDecodeExprPsetData}
    (hEq : d.es ≠ 0#64 → ext1 d.es = ext2 d.es) :
    d.mem (H, ext1) p = d.mem (H, ext2) p := by
  funext mx; unfold LkDecodeExprPsetData.mem
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes, ite_eq_left hes]
  · rw [ite_eq_right hes, ite_eq_right hes]
    cases d.tokEs with
    | none => rfl
    | some allocSz =>
      simp only [UnivDecodeBridgeWpBase.lkDecodeModel, UnivDecodeBridgeWpBase.lkDecodeRawLive,
        hEq hes]

private theorem ws02_tc_mem_ext_eq {H : LkHeapMap} {ext1 ext2 : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData}
    (hc0 : td.c0.es ≠ 0#64 → ext1 td.c0.es = ext2 td.c0.es)
    (hc1 : td.c1.es ≠ 0#64 → ext1 td.c1.es = ext2 td.c1.es)
    (hc2 : td.c2.es ≠ 0#64 → ext1 td.c2.es = ext2 td.c2.es)
    (hc3 : td.c3.es ≠ 0#64 → ext1 td.c3.es = ext2 td.c3.es)
    (hc4 : td.c4.es ≠ 0#64 → ext1 td.c4.es = ext2 td.c4.es)
    (hs0 : td.s0.es ≠ 0#64 → ext1 td.s0.es = ext2 td.s0.es)
    (hs1 : td.s1.es ≠ 0#64 → ext1 td.s1.es = ext2 td.s1.es) :
    td.mem (H, ext1) stRaw rt pool envRaw = td.mem (H, ext2) stRaw rt pool envRaw := by
  unfold LkDecodeTcStateData.mem
  rw [ws02_exprMap_mem_ext_eq hc0, ws02_exprMap_mem_ext_eq hc1, ws02_exprMap_mem_ext_eq hc2,
    ws02_exprMap_mem_ext_eq hc3, ws02_exprMap_mem_ext_eq hc4, ws02_exprPset_mem_ext_eq hs0,
    ws02_exprPset_mem_ext_eq hs1]

private theorem ws02_rawLive_ext_of_envMem {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (ed.mem (H, ext) envRaw ⋆ R) m) (hne : ed.es ≠ 0#64) : ∃ c, ext ed.es = some c := by
  obtain ⟨_, _, _, _, h1, _⟩ := sep_iff.mp h
  unfold LkDecodeEnvData.mem at h1; rw [ite_eq_right hne] at h1
  cases ht : ed.tokEs with
  | none => rw [ht] at h1; exact False.elim h1
  | some allocSz => rw [ht] at h1; exact ⟨allocSz, h1.2.1.1⟩

private theorem ws02_rawLive_ext_of_exprMapMem {H : LkHeapMap} {ext : AllocMap} {p : BitVec 64}
    {d : LkDecodeExprMapData} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (d.mem (H, ext) p ⋆ R) m) (hne : d.es ≠ 0#64) : ∃ c, ext d.es = some c := by
  obtain ⟨_, _, _, _, h1, _⟩ := sep_iff.mp h
  unfold LkDecodeExprMapData.mem at h1; rw [ite_eq_right hne] at h1
  cases ht : d.tokEs with
  | none => rw [ht] at h1; exact False.elim h1
  | some allocSz => rw [ht] at h1; exact ⟨allocSz, h1.2.2.1.1⟩

private theorem ws02_rawLive_ext_of_exprPsetMem {H : LkHeapMap} {ext : AllocMap} {p : BitVec 64}
    {d : LkDecodeExprPsetData} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (d.mem (H, ext) p ⋆ R) m) (hne : d.es ≠ 0#64) : ∃ c, ext d.es = some c := by
  obtain ⟨_, _, _, _, h1, _⟩ := sep_iff.mp h
  unfold LkDecodeExprPsetData.mem at h1; rw [ite_eq_right hne] at h1
  cases ht : d.tokEs with
  | none => rw [ht] at h1; exact False.elim h1
  | some allocSz => rw [ht] at h1; exact ⟨allocSz, h1.2.2.1.1⟩

private theorem ws02_envVer_of_invC'
    {H : LkHeapMap} {ext : AllocMap} {envRaw stRaw fuel : BitVec 64}
    {envData : LkDecodeEnvData} {td' : LkDecodeTcStateData}
    {lctxNodes : List (BitVec 64)} {rt pool r : BitVec 64}
    {cfg : SfTcMemSafeCfg} {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H_clean' : LkHeapMap} {m' : Mem 64} {R_t : Mem 64 → Prop}
    (hst : cfg.st = stRaw) (henv : cfg.envP = envRaw) (hvr : cfg.envVer = envData.ver)
    (hInvC' : SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H_clean'
      (if r = 0#64 then (fun _ => 0) else rcAdd1 (fun _ => 0) r)
      AllocMap.empty emp lctxNodes.length fuel.toNat m')
    (hTd' : (td'.mem (H, ext) stRaw rt pool envRaw ⋆ R_t) m') :
    td'.envVer = lkTcEnvVerTag envRaw envData.ver := by
  rcases hInvC' with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem'⟩, _⟩
  unfold UnivMpzBoundLeBase.msTcFixedMem at hmem'
  rw [hst, henv, hvr] at hmem'
  have hC1 : ∃ R1, (cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw envData.ver) ⋆ R1) m' :=
    ⟨_, by fperm hmem'⟩
  have hC2 : ∃ R2, (cell64 (stRaw + 208#64) td'.envVer ⋆ R2) m' :=
    ⟨_, by unfold LkDecodeTcStateData.mem at hTd'; fperm hTd'⟩
  obtain ⟨_, hC1⟩ := hC1; obtain ⟨_, hC2⟩ := hC2
  exact ws02_cell64_eq hC2 hC1

private theorem ws02_envVer_of_invC'_zero
    {H : LkHeapMap} {ext : AllocMap} {envRaw stRaw fuel : BitVec 64}
    {envData : LkDecodeEnvData} {td' : LkDecodeTcStateData}
    {lctxNodes : List (BitVec 64)} {rt pool : BitVec 64}
    {cfg : SfTcMemSafeCfg} {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H_clean' : LkHeapMap} {m' : Mem 64} {R_t : Mem 64 → Prop}
    (hst : cfg.st = stRaw) (henv : cfg.envP = envRaw) (hvr : cfg.envVer = envData.ver)
    (hInvC' : SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H_clean'
      (fun _ => 0) AllocMap.empty emp lctxNodes.length fuel.toNat m')
    (hTd' : (td'.mem (H, ext) stRaw rt pool envRaw ⋆ R_t) m') :
    td'.envVer = lkTcEnvVerTag envRaw envData.ver :=
  ws02_envVer_of_invC' (r := 0#64) hst henv hvr (by simpa using hInvC') hTd'

private theorem ws02_tc5_l2_le_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {nm : Sym} (hMem : nm ∈ lkSfTcEngineSccMod.fns.map Fn.name)
    (hNotPre : nm ∉ sfV2IndPreFns.map Fn.name) :
    ∀ as bs xs m Q,
      let Γ1b := foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
      semL2Plain Γ1b nm as bs xs m Q (fun _ _ _ _ => False) →
      sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro nm as bs xs m Q
        (fun _ _ _ _ => False) := by
  intro as bs xs m Q Γ1b h
  have hLe := v2Obs_preEnv_wired86_le_canon deps hL2Sub ro hL1Le
  apply hLe
  unfold sfV2IndPreEnv
  rw [foldFnEnv_eq_of_not_mem hNotPre]
  unfold extendSemEnv
  rw [ite_eq_left (by simp [hMem])]
  exact h

private theorem ws02_plainTc5_5entries_Γ1b
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB)
    {rt pool envRaw stRaw tcRaw lh ln mrd fuel : BitVec 64} {safety : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxNodes : List (BitVec 64)} {rest : Bag} {F_slack F : Mem 64 → Prop} {m : Mem 64}
    (hrtNe : rt ≠ 0#64) (htc8Ne : tcRaw + 8#64 ≠ 0#64) (hflLe : fuel.toNat ≤ 128)
    (hEnv : sfSafeEnvInv (H, ext) envRaw envData)
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hVer : td.envVer = lkTcEnvVerTag envRaw envData.ver)
    (hAr : v2EnvRecArityOk (H, ext) envData) (hNg : td.ngIdx.toNat ≤ 0xFFFFFFFF)
    (hLctx : LiveLctxChainMemSafe H lctxNodes lh)
    (hInv : v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd td.bag (bagAdd envData.bag rest))))
    (hSplit : v2ExtFramedSplit ext tcRaw stRaw envRaw envData td F)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      sfTcMem tcRaw stRaw lh ln pool safety 0#32 0#64 0#64 mrd fuel
        0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
      td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆ F_slack ⋆ F) m) :
    let Γ1b := foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    let R_all := bagAdd (v2BagOfOptPtr lh) (bagAdd td.bag (bagAdd envData.bag rest))
    let H_clean := lkHeapMaskTwoZone (lkHeapReachPart H (rcSupp R_all))
    ∃ (lkenv : LkEnv) (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
      (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop),
      let invMs := SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv
      cfg.tc = tcRaw ∧ cfg.st = stRaw ∧ cfg.rt = rt ∧ cfg.pool = pool ∧
      cfg.envP = envRaw ∧ cfg.envVer = envData.ver ∧ cfg.hooks = 0#64 ∧
      cfg.M = 0 ∧ cfg.R_env = bagAdd envData.bag rest ∧ cfg.lkenv = lkenv ∧
      v2Mr128BridgePin H ext tcRaw stRaw envRaw envData td rest F_slack F cfg rawBase extInv ∧
      invMs H_clean (fun _ => 0) AllocMap.empty emp lctxNodes.length fuel.toNat m ∧
      (∀ {e : BitVec 64} {eE : LkExpr} {Q : Post [i64]},
        LiveExprIn H e eE → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) e →
        (∀ r H' m', UnivTcTotalTermBase.MsStep cfg.R_env (fun _ => 0) H_clean H' →
          invMs H' (if r = 0#64 then (fun _ => 0) else rcAdd1 (fun _ => 0) r)
            AllocMap.empty emp lctxNodes.length fuel.toNat m' →
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
        semL2 Γ1b "lk_tc_whnf" [i64, i64] [i64] (tcRaw, e, ()) m Q (fun _ _ _ _ => False)) ∧
      (∀ {e : BitVec 64} {eE : LkExpr} {Q : Post [i64]},
        LiveExprIn H e eE → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) e →
        (∀ r H' m', UnivTcTotalTermBase.MsStep cfg.R_env (fun _ => 0) H_clean H' →
          invMs H' (if r = 0#64 then (fun _ => 0) else rcAdd1 (fun _ => 0) r)
            AllocMap.empty emp lctxNodes.length fuel.toNat m' →
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
        semL2 Γ1b "lk_tc_infer" [i64, i64] [i64] (tcRaw, e, ()) m Q (fun _ _ _ _ => False)) ∧
      (∀ {e lp : BitVec 64} {eE : LkExpr} {lps : List LkName} {Q : Post [i64]},
        LiveExprIn H e eE → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) e →
        LiveLpsIn H lp lps → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) lp →
        (∀ r H' m', UnivTcTotalTermBase.MsStep cfg.R_env (fun _ => 0) H_clean H' →
          invMs H' (if r = 0#64 then (fun _ => 0) else rcAdd1 (fun _ => 0) r)
            AllocMap.empty emp lctxNodes.length fuel.toNat m' →
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
        semL2 Γ1b "lk_tc_check" [i64, i64, i64] [i64] (tcRaw, e, lp, ()) m Q
          (fun _ _ _ _ => False)) ∧
      (∀ {e s : BitVec 64} {eE : LkExpr} {Q : Post [i64]},
        LiveExprIn H e eE → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) e →
        LkLiveObjAtH H s → (s = 0#64 ∨ HeapReach H (fun q => 0 < bagAdd envData.bag rest q) s) →
        (∀ r H' m', UnivTcTotalTermBase.MsStep cfg.R_env (fun _ => 0) H_clean H' →
          invMs H' (if r = 0#64 then (fun _ => 0) else rcAdd1 (fun _ => 0) r)
            AllocMap.empty emp lctxNodes.length fuel.toNat m' →
          (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
        semL2 Γ1b "lk_tc_ensure_sort" [i64, i64, i64] [i64] (tcRaw, e, s, ()) m Q
          (fun _ _ _ _ => False)) ∧
      (∀ {t s : BitVec 64} {tE sE : LkExpr} {Q : Post [i32]},
        LiveExprIn H t tE → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) t →
        LiveExprIn H s sE → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) s →
        (∀ res H' m', UnivTcTotalTermBase.MsStep cfg.R_env (fun _ => 0) H_clean H' →
          invMs H' (fun _ => 0) AllocMap.empty emp lctxNodes.length fuel.toNat m' →
          Q (res, ()) m') →
        semL2 Γ1b "lk_tc_is_def_eq" [i64, i64, i64] [i32] (tcRaw, t, s, ()) m Q
          (fun _ _ _ _ => False)) := by
  obtain ⟨lkenv, cfg, rawBase, extInv, htc, hst, hrt, hpl, henv, hvr, hhk, _, _, hM, hRenv, hlk,
    hPin, hExtMono, hExtFr, hInvC⟩ :=
    v2PlainTc5_enter_rawExt hrtNe htc8Ne hEnv hTc hVer hAr hNg hLctx hInv hSplit hm
  have h7 := sfMpzBoundLe_budgetApi_7entries_Γ1b_rawExt api ro cfg rawBase extInv
    (fun hle h => hExtMono hle h) (fun h => hExtFr h)
    (Ψ := sfBotCodeSpec) (Ψ1b := sfBotCodeSpec)
    (fun _ _ _ _ _ _ _ _ _ h => False.elim h) (fun _ _ _ _ _ _ _ h => False.elim h)
    (fun h => absurd hhk h) (fl := 128) (hM ▸ hB)
  let R_all := bagAdd (v2BagOfOptPtr lh) (bagAdd td.bag (bagAdd envData.bag rest))
  let H_sub := lkHeapReachPart H (rcSupp R_all)
  have hLePart : LkHeapLeOn (HeapReach H (rcSupp R_all)) H H_sub := fun p o hp hH =>
    ⟨o, (by unfold H_sub lkHeapReachPart; rw [ite_eq_left hp]; exact hH), rfl, rfl, rfl, rfl⟩
  have hLiftR : ∀ {x : BitVec 64},
      HeapReach H (fun q => 0 < bagAdd envData.bag rest q) x →
      HeapReach H (rcSupp R_all) x := fun hr =>
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, R_all, bagAdd] at hq ⊢; omega) hr
  have hReachMask : ∀ {x : BitVec 64},
      HeapReach H (fun q => 0 < bagAdd envData.bag rest q) x →
      RcReachMs cfg.R_env (fun _ => 0) (lkHeapMaskTwoZone H_sub) x := fun {x} hr => by
    rw [rcReachMs_mask_iff]
    have hr' : HeapReach H (rcSupp (rcFull cfg.R_env (fun _ => 0))) x :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, rcFull, hRenv]; omega) hr
    exact UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _)
      (hLePart.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, rcFull, hRenv, R_all, bagAdd] at hq ⊢; omega) hp)
      (fun _ hq => TwoZoneReach.root hq) _ hr'
  have hReachEnvMask : ∀ {x : BitVec 64},
      HeapReach H (fun q => 0 < bagAdd envData.bag rest q) x →
      HeapReach (lkHeapMaskTwoZone H_sub) (rcSupp cfg.R_env) x := fun hr =>
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, rcFull] at hq ⊢; omega)
      (hReachMask hr)
  refine ⟨lkenv, cfg, rawBase, extInv, htc, hst, hrt, hpl, henv, hvr, hhk, hM, hRenv, hlk, hPin,
    hInvC, ?_, ?_, ?_, ?_, ?_⟩
  · intro e eE Q he hre hQ
    exact htc ▸ h7.2.2.2.2.1 hflLe hInvC
      (liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLePart (heapClosed_reach _ _) (hLiftR hre) he))
      (hReachMask hre) hQ
  · intro e eE Q he hre hQ
    exact htc ▸ h7.2.2.2.2.2.1 hflLe hInvC
      (liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLePart (heapClosed_reach _ _) (hLiftR hre) he))
      (hReachMask hre)
      fun r H' m' hms hInv' hr => hQ r H' m' hms hInv' fun hne =>
        let ⟨_, _, _, rE, hrE⟩ := hr hne; ⟨rE, hrE⟩
  · intro e lp eE lps Q he hre hlp hrlp hQ
    exact htc ▸ h7.1 hflLe hInvC
      (liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLePart (heapClosed_reach _ _) (hLiftR hre) he))
      (hReachMask hre)
      (liveLpsIn_mask_iff.mpr (liveLpsIn_mono_on hLePart (heapClosed_reach _ _) (hLiftR hrlp) hlp))
      (hReachEnvMask hrlp) hQ
  · intro e s eE Q he hre hs hrs hQ
    have hsMask : LkLiveObjAtH (lkHeapMaskTwoZone H_sub) s := by
      rcases hrs with rfl | hrs'
      · exact Or.inl rfl
      · rcases hs with rfl | hsc | ⟨o, ho⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hsc)
        · exact Or.inr (Or.inr ⟨_, by
            unfold lkHeapMaskTwoZone H_sub lkHeapReachPart
            rw [ite_eq_left (hLiftR hrs'), ho]; rfl⟩)
    exact htc ▸ h7.2.1 hflLe hInvC
      (liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLePart (heapClosed_reach _ _) (hLiftR hre) he))
      (hReachMask hre) hsMask (hrs.imp id fun h => hReachMask h) hQ
  · intro t s tE sE Q ht hrt' hs hrs hQ
    exact htc ▸ h7.2.2.2.1 hflLe hInvC
      (liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLePart (heapClosed_reach _ _) (hLiftR hrt') ht))
      (hReachMask hrt')
      (liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLePart (heapClosed_reach _ _) (hLiftR hrs) hs))
      (hReachMask hrs) hQ

private theorem ws02_allocTc_ver_step {Γ : Env} {st rt pool envRaw stRaw lh ln : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hAlloc : Γ.Has "lk_sf_v2_alloc_tc"
      (UnivV2SimpleIndSafeBase.lkSfV2AllocTcSpec
        (Wp.lkSfSyncCtxEnvSpec v2ObsClearCachesCleanSpec) c0MheapMallocSpec
        sfTcInitSpec lkIncSpec))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H ext ed td lctxN rest F m)
    (hOom : ∀ m', (cell (t := i32) (st + 164#64) 0#32 ⋆ (fun _ => True)) m' → Q (0#64, ()) m')
    (hOk : ∀ (tcRaw : BitVec 64) (tcCap : Nat) (H' : LkHeapMap) (td' : LkDecodeTcStateData)
        (m' : Mem 64),
      let ext1 := AllocMap.insert ext tcRaw tcCap
      tcRaw ≠ 0#64 → tcRaw + 8#64 ≠ 0#64 → 120 ≤ tcCap → tcRaw.toNat + tcCap < 2 ^ 64 →
      ext tcRaw = none →
      sfSafeEnvInv (H', ext1) envRaw ed → sfSafeTcInv (H', ext1) stRaw envRaw td' →
      td'.envVer = lkTcEnvVerTag envRaw ed.ver → v2EnvRecArityOk (H', ext1) ed →
      td'.ngIdx.toNat ≤ 0xFFFFFFFF → LiveLctxChainMemSafe H' lctxN lh →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) H H' →
      v2HeapInv H' (bagAdd (v2BagOfOptPtr lh) (bagAdd td'.bag
        (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) →
      v2ExtFramedSplit ext1 tcRaw stRaw envRaw ed td'
        (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) →
      LkExtFramed ext1
        (sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
           0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
         td'.mem (H', ext1) stRaw rt pool envRaw ⋆ ed.mem (H', ext1) envRaw ⋆
         region (tcRaw + 120#64) (tcCap - 120) ⋆
         v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext1 ⋆
       sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
         0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
       td'.mem (H', ext1) stRaw rt pool envRaw ⋆ ed.mem (H', ext1) envRaw ⋆
       region (tcRaw + 120#64) (tcCap - 120) ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m' →
      Q (tcRaw, ()) m') :
    Γ "lk_sf_v2_alloc_tc" [i64, i64, i64, i32] [i64]
      (st + 4912#64, envRaw, st + 168#64, 1#32, ()) m Q (fun _ _ _ _ => False) := by
  have ⟨_, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, hLctx, hInv, hSplit, hFr, hm⟩ := hPre
  refine hAlloc (st + 4912#64, envRaw, st + 168#64, 1#32, ()) m Q (fun _ _ _ _ => False) ?_
  dsimp only [UnivV2SimpleIndSafeBase.lkSfV2AllocTcSpec]; rw [ite_eq_right hCtxNe]
  refine ⟨stRaw, _, by unfold v2IndTcSliceMem v2IndTcOuterMem sfCtxMem at hm; fperm hm, ?_⟩
  rw [ite_eq_right hTc.1]
  have hEnvSep : ∃ Re, (cell64 (stRaw + 16#64) envRaw ⋆ cell64 (stRaw + 208#64) td.envVer ⋆
      cell64 (envRaw + 40#64) ed.ver ⋆ Re) m := by
    obtain ⟨mT, mER, hu1, hd1, hTm, hER⟩ := sep_iff.mp (by
      unfold v2IndTcSliceMem at hm
      fperm hm : (td.mem (H, ext) stRaw rt pool envRaw ⋆ (ed.mem (H, ext) envRaw ⋆ _)) m)
    obtain ⟨mE, mR, hu2, hd2, hEm, _⟩ := sep_iff.mp hER
    unfold LkDecodeEnvData.mem at hEm
    by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hEm
      have t := sep_iff.mpr ⟨mT, mER, hu1, hd1, hTm,
        sep_iff.mpr ⟨mE, mR, hu2, hd2, hEm.2.2, rfl⟩⟩
      unfold LkDecodeTcStateData.mem lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
    · rw [ite_eq_right hes, (hEnv.2.2 hes).2.2.2.2.2.1] at hEm
      have t := sep_iff.mpr ⟨mT, mER, hu1, hd1, hTm,
        sep_iff.mpr ⟨mE, mR, hu2, hd2, hEm.2.2, rfl⟩⟩
      unfold LkDecodeTcStateData.mem lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
  obtain ⟨Re, hRe⟩ := hEnvSep
  have hLctxMono : ∀ {H1 H2 : LkHeapMap} {S : BitVec 64 → Prop},
      LkHeapLeOn (HeapReach H1 S) H1 H2 → LiveLctxChainMemSafe H1 lctxN lh →
      (lh = 1#64 ∨ HeapReach H1 S lh) → LiveLctxChainMemSafe H2 lctxN lh := by
    intro H1 H2 S hle hL hR
    cases hL with
    | nil => exact .nil
    | cons h1 hc hent htl =>
      rcases hR with h1' | hr
      · exact absurd (h1' ▸ hc.2.1) (by decide)
      · exact UnivTcTotalTermBase.liveLctxChainMemSafe_mono_on hle (heapClosed_reach H1 _) hr
          (.cons h1 hc hent htl)
  have hSyncCont : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData) (m1 : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) H H1 →
      v2TcCacheBufs td1 = v2TcCacheBufs td → td1.ngIdx.toNat ≤ 0xFFFFFFFF →
      td1.envVer = lkTcEnvVerTag envRaw ed.ver →
      sfSafeEnvInv (H1, ext) envRaw ed → sfSafeTcInv (H1, ext) stRaw envRaw td1 →
      v2EnvRecArityOk (H1, ext) ed →
      v2HeapInv H1 (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) →
      LkExtFramed ext (td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H1, ext) envRaw ⋆
        v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
       td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H1, ext) envRaw ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m1 →
      ∃ (rt0 : BitVec 64) (Rrt : Mem 64 → Prop), (cell64 stRaw rt0 ⋆ Rrt) m1 ∧
      c0MheapMallocSpec (rt0, 120#64, ()) m1 (fun r_tc m2 =>
        if r_tc.1 = 0#64 then Q (0#64, ()) m2
        else
          ∃ (h0 mrd0 fuel0 : BitVec 64) (Rc : Mem 64 → Prop),
            (cell64 (st + 4912#64 + 8#64) h0 ⋆ cell64 (st + 4912#64 + 16#64) mrd0 ⋆
             cell64 (st + 4912#64 + 24#64) fuel0 ⋆ Rc) m2 ∧
            sfTcInitSpec (r_tc.1, stRaw, 1#32, v2ClampMaxRd mrd0, v2ClampFuel fuel0, h0, ()) m2
              (fun _ m3 =>
                if st + 168#64 = 0#64 then Q (r_tc.1, ()) m3
                else
                  ∃ (lh0 ln0 lp0 dlh dln dlp : BitVec 64) (Rl : Mem 64 → Prop),
                    (sfLocalCtxMem (st + 168#64) lh0 ln0 lp0 ⋆
                     sfLocalCtxMem (r_tc.1 + 8#64) dlh dln dlp ⋆ Rl) m3 ∧
                    lkIncSpec (lh0, ()) m3 (fun _ m4 =>
                      ∃ (lh1 ln1 lp1 dlh1 dln1 dlp1 : BitVec 64) (Rl1 : Mem 64 → Prop),
                        (sfLocalCtxMem (st + 168#64) lh1 ln1 lp1 ⋆
                         sfLocalCtxMem (r_tc.1 + 8#64) dlh1 dln1 dlp1 ⋆ Rl1) m4 ∧
                        ∀ m5, (sfLocalCtxMem (st + 168#64) lh1 ln1 lp1 ⋆
                               sfLocalCtxMem (r_tc.1 + 8#64) lh1 ln1 lp1 ⋆ Rl1) m5 →
                          Q (r_tc.1, ()) m5) (fun _ _ _ _ => False)) (fun _ _ _ _ => False))
        (fun _ _ _ _ => False) := by
    intro H1 td1 m1 hle1 hBuf1 hNg1 hVer1 hEnv1 hTc1 hAr1 hInv1 hFr1 hm1
    have hLctx1 : LiveLctxChainMemSafe H1 lctxN lh :=
      hLctxMono hle1 hLctx (by
        by_cases h1 : lh = 1#64
        · exact Or.inl h1
        · right; refine TwoZoneReach.root ?_
          have h0 : lh ≠ 0#64 := by cases hLctx with | nil => decide | cons _ hc _ _ => exact hc.1
          unfold rcSupp bagAdd v2BagOfOptPtr bagSingle; rw [ite_eq_right h0]; simp; omega)
    have hSplit1 : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td1
        (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) := fun q c hq => by
      rw [hBuf1]; exact hSplit q c hq
    refine ⟨rt, _, by unfold LkDecodeTcStateData.mem at hm1; fperm hm1, ?_⟩
    refine lkTwoZoneExt_malloc_buf (by fperm hm1) fun tcRaw m2 hres => ?_
    rcases hres with ⟨rfl, hm2⟩ |
      ⟨tcCap, htcNe, _, hcapGe, _, _, _, htcFit, hextNone, _, hm2⟩
    · dsimp only; rw [ite_eq_left rfl]
      exact hOom m2 (sep_mono_r (fun _ _ => trivial) (by
        unfold v2IndTcOuterMem at hm2; fperm hm2))
    · dsimp only; rw [ite_eq_right htcNe]
      have hcap120 : 120 ≤ tcCap := by simpa using hcapGe
      have htc8Ne : tcRaw + 8#64 ≠ 0#64 := fun h => by
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega)] at this
        simp at this
      refine ⟨0#64, 64#64, 128#64, _, by unfold v2IndTcOuterMem sfCtxMem at hm2; fperm hm2, ?_⟩
      have hClampM : v2ClampMaxRd 64#64 = 64#64 := by decide
      have hClampF : v2ClampFuel 128#64 = 128#64 := by decide
      rw [hClampM, hClampF]
      rw [region_split_at (p := tcRaw) (a := 120) (b := tcCap) hcap120 (by omega)] at hm2
      obtain ⟨st0, lh0, ln0, lp0, ds0, er0, lps0, rd0, mrd0, fuel0, err0, pad0,
        de10, de20, dnm0, hooks0, nms0, hmTc0⟩ :=
        sf_region120_to_tc (by fperm hm2 : (region tcRaw 120 ⋆ _) m2)
      refine ⟨st0, lh0, ln0, lp0, ds0, er0, lps0, rd0, mrd0, fuel0, err0, pad0,
        de10, de20, dnm0, hooks0, nms0, pool, _,
        by unfold LkDecodeTcStateData.mem at hmTc0; fperm hmTc0, fun m3 hm3 => ?_⟩
      dsimp only; rw [ite_eq_right hLctxNe]
      refine ⟨lh, ln, pool, 1#64, 0#64, pool, _,
        by unfold v2IndTcOuterMem sfTcMem at hm3; fperm hm3, ?_⟩
      have hLhLive : UnivTcWhnfDeepWpBase.LkLiveObjAtH H1 lh := by
        cases hLctx1 with
        | nil => exact Or.inr (Or.inl (by decide))
        | cons _ hc _ _ =>
          rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩
          · exact Or.inr (Or.inr ⟨o, ho⟩)
          · cases hp
      have hLhReach : lh = 0#64 ∨ isTaggedScalar lh = true ∨
          HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))))
            lh := by
        cases hLctx1 with
        | nil => exact Or.inr (Or.inl (by decide))
        | cons _ hc _ _ =>
          right; right; refine TwoZoneReach.root ?_
          unfold rcSupp bagAdd v2BagOfOptPtr bagSingle; rw [ite_eq_right hc.1]; simp; omega
      let ext1 := AllocMap.insert ext tcRaw tcCap
      have hExtMono : ∀ p c, ext p = some c → ext1 p = some c := fun p c hp => by
        dsimp only [ext1]; unfold AllocMap.insert
        have hne : p ≠ tcRaw := fun heq => by rw [heq, hextNone] at hp; cases hp
        simp [hne, hp]
      have hEnv1' : sfSafeEnvInv (H1, ext1) envRaw ed :=
        sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv1
          (lkDecodePreservesOn_of_heapLeOn (LkHeapLeOn.refl _ H1) (fun q c _ h => hExtMono q c h))
          hInv1.1.1
      have hTc1' : sfSafeTcInv (H1, ext1) stRaw envRaw td1 :=
        sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc1
          (lkDecodePreservesOn_of_heapLeOn (LkHeapLeOn.refl _ H1) (fun q c _ h => hExtMono q c h))
      have hAr1' : v2EnvRecArityOk (H1, ext1) ed := fun p o hp => hAr1 p o hp
      have hNeTc_ext : ∀ p, (∃ c, ext p = some c) → ext1 p = ext p := fun p ⟨c, hc⟩ => by
        have hne : p ≠ tcRaw := fun heq => by rw [heq, hextNone] at hc; cases hc
        dsimp only [ext1]; unfold AllocMap.insert; simp [hne]
      have hEnvMemEq : ed.mem (H1, ext1) envRaw = ed.mem (H1, ext) envRaw :=
        ws02_env_mem_ext_eq fun hes => by
          have ⟨_, hEm⟩ : ∃ R, (ed.mem (H1, ext) envRaw ⋆ R) m3 := ⟨_, by fperm hm3⟩
          exact hNeTc_ext _ (ws02_rawLive_ext_of_envMem hEm hes)
      have hTcMemEq : td1.mem (H1, ext1) stRaw rt pool envRaw =
          td1.mem (H1, ext) stRaw rt pool envRaw :=
        ws02_tc_mem_ext_eq
          (fun h => by
            have ⟨_, hM⟩ : ∃ R, (td1.c0.mem (H1, ext) (stRaw + 40#64) ⋆ R) m3 := ⟨_, by fperm hm3⟩
            exact hNeTc_ext _ (ws02_rawLive_ext_of_exprMapMem hM h))
          (fun h => by
            have ⟨_, hM⟩ : ∃ R, (td1.c1.mem (H1, ext) (stRaw + 64#64) ⋆ R) m3 := ⟨_, by fperm hm3⟩
            exact hNeTc_ext _ (ws02_rawLive_ext_of_exprMapMem hM h))
          (fun h => by
            have ⟨_, hM⟩ : ∃ R, (td1.c2.mem (H1, ext) (stRaw + 88#64) ⋆ R) m3 := ⟨_, by fperm hm3⟩
            exact hNeTc_ext _ (ws02_rawLive_ext_of_exprMapMem hM h))
          (fun h => by
            have ⟨_, hM⟩ : ∃ R, (td1.c3.mem (H1, ext) (stRaw + 112#64) ⋆ R) m3 := ⟨_, by fperm hm3⟩
            exact hNeTc_ext _ (ws02_rawLive_ext_of_exprMapMem hM h))
          (fun h => by
            have ⟨_, hM⟩ : ∃ R, (td1.c4.mem (H1, ext) (stRaw + 136#64) ⋆ R) m3 := ⟨_, by fperm hm3⟩
            exact hNeTc_ext _ (ws02_rawLive_ext_of_exprMapMem hM h))
          (fun h => by
            have ⟨_, hM⟩ : ∃ R, (td1.s0.mem (H1, ext) (stRaw + 160#64) ⋆ R) m3 := ⟨_, by fperm hm3⟩
            exact hNeTc_ext _ (ws02_rawLive_ext_of_exprPsetMem hM h))
          (fun h => by
            have ⟨_, hM⟩ : ∃ R, (td1.s1.mem (H1, ext) (stRaw + 184#64) ⋆ R) m3 := ⟨_, by fperm hm3⟩
            exact hNeTc_ext _ (ws02_rawLive_ext_of_exprPsetMem hM h))
      have hFr1' : LkExtFramed ext1
          (sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
             0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
           td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ ed.mem (H1, ext1) envRaw ⋆
           region (tcRaw + 120#64) (tcCap - 120) ⋆
           v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) := by
        intro q c hq mx hmx
        dsimp only [ext1] at hq; unfold AllocMap.insert at hq
        by_cases hqt : q = tcRaw
        · subst hqt
          exact sep_mem_of_left (by unfold sfTcMem at hmx; fperm hmx : (cell64 q stRaw ⋆ _) mx)
            (fun _ => ws02_cell64_mem_base)
        · simp only [hqt, ↓reduceIte] at hq
          rw [hTcMemEq, hEnvMemEq] at hmx
          exact sep_mem_of_left (by fperm hmx :
            ((td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H1, ext) envRaw ⋆
              v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) ⋆ _) mx)
            (hFr1 q c hq)
      have hSplit1' : v2ExtFramedSplit ext1 tcRaw stRaw envRaw ed td1
          (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) := by
        intro q c hq; dsimp only [ext1] at hq; unfold AllocMap.insert at hq
        by_cases hqt : q = tcRaw
        · subst hqt; exact Or.inl ⟨htcNe, rfl⟩
        · simp only [hqt, ↓reduceIte] at hq
          rcases hSplit1 q c hq with ⟨h0, _⟩ | h | h | h | h | h
          · exact absurd rfl h0
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      have hm3' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
          (sfTcMem tcRaw stRaw 1#64 0#64 pool 1#32 0#32 0#64 0#64 64#64 128#64
             0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
           td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ ed.mem (H1, ext1) envRaw ⋆
           region (tcRaw + 120#64) (tcCap - 120) ⋆
           v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) m3 := by
        rw [hTcMemEq, hEnvMemEq]; unfold LkDecodeTcStateData.mem; fperm hm3
      refine v2HeapInv_inc hInv1 hLhLive hLhReach hm3' fun m4 hle14 hInv4 hm4 => ?_
      refine ⟨lh, ln, pool, 1#64, 0#64, pool, _,
        by unfold v2IndTcOuterMem sfTcMem at hm4; fperm hm4, fun m5 hm5 => ?_⟩
      have hle15 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
          (bagAdd (v2BagOfOptPtr lh) rest))))) H1 (H1.incAtN lh 1) :=
        hle14.to_on.anti fun _ _ => trivial
      have hle05 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag
          (bagAdd (v2BagOfOptPtr lh) rest)))) H (H1.incAtN lh 1) :=
        LkHeapLeOn.trans hle1 (hle15.anti fun p hp =>
          heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H _) hle1
              (fun _ hq => TwoZoneReach.root hq) p hp))
      have hle15E : LkHeapLeOn (HeapReach H1 (rcSupp ed.bag)) H1 (H1.incAtN lh 1) :=
        hle15.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega
      have hle15T : LkHeapLeOn (HeapReach H1 (rcSupp td1.bag)) H1 (H1.incAtN lh 1) :=
        hle15.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega
      have hEnv5 : sfSafeEnvInv (H1.incAtN lh 1, ext1) envRaw ed :=
        sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv1'
          (lkDecodePreservesOn_of_heapLeOn hle15E (fun _ _ _ h => h)) hInv4.1.1
      have hTc5 : sfSafeTcInv (H1.incAtN lh 1, ext1) stRaw envRaw td1 :=
        sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc1'
          (lkDecodePreservesOn_of_heapLeOn hle15T (fun _ _ _ h => h))
      have hLctx5 : LiveLctxChainMemSafe (H1.incAtN lh 1) lctxN lh :=
        hLctxMono hle15 hLctx1 (by
          by_cases h1 : lh = 1#64
          · exact Or.inl h1
          · right; refine TwoZoneReach.root ?_
            have h0 : lh ≠ 0#64 := by
              cases hLctx1 with | nil => decide | cons _ hc _ _ => exact hc.1
            unfold rcSupp bagAdd v2BagOfOptPtr bagSingle; rw [ite_eq_right h0]; simp; omega)
      have hInv5' : v2HeapInv (H1.incAtN lh 1)
          (bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag
            (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) := by
        have hLhNe0 : lh ≠ 0#64 := by
          cases hLctx1 with | nil => decide | cons _ hc _ _ => exact hc.1
        have hEq : rcAdd1 (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) lh =
            bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag
              (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) := by
          funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLhNe0]
          simp only [bagSingle]; split <;> omega
        exact hEq ▸ hInv4
      have hm5' : (LkTwoZoneExtInv rt (H1.incAtN lh 1) LkPersistMap.empty ext1 ⋆
          sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
            0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
          td1.mem (H1.incAtN lh 1, ext1) stRaw rt pool envRaw ⋆
          ed.mem (H1.incAtN lh 1, ext1) envRaw ⋆
          region (tcRaw + 120#64) (tcCap - 120) ⋆
          v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m5 := by
        have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H1) (HB := H1.incAtN lh 1))
          (by fperm hm5 : (td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ _) m5)
        have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H1) (HB := H1.incAtN lh 1))
          (by fperm h1 : (ed.mem (H1, ext1) envRaw ⋆ _) m5)
        unfold v2IndTcOuterMem at h2 ⊢; unfold sfTcMem; fperm h2
      have hFr5 : LkExtFramed ext1
          (sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
             0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
           td1.mem (H1.incAtN lh 1, ext1) stRaw rt pool envRaw ⋆
           ed.mem (H1.incAtN lh 1, ext1) envRaw ⋆
           region (tcRaw + 120#64) (tcCap - 120) ⋆
           v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) := fun q c hq mx hmx => by
        have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H1.incAtN lh 1) (HB := H1))
          (by fperm hmx : (td1.mem (H1.incAtN lh 1, ext1) stRaw rt pool envRaw ⋆ _) mx)
        have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H1.incAtN lh 1) (HB := H1))
          (by fperm h1 : (ed.mem (H1.incAtN lh 1, ext1) envRaw ⋆ _) mx)
        exact hFr1' q c hq mx (by fperm h2)
      exact hOk tcRaw tcCap (H1.incAtN lh 1) td1 m5 htcNe htc8Ne hcap120 htcFit hextNone
        hEnv5 hTc5 hVer1
        (v2Obs_fb2_envRecArityOk_mono (R := bagAdd td1.bag (bagAdd (v2BagOfOptPtr lh) rest))
          hEnv1' hAr1' hInv4.1.1
          (hle15.anti fun _ h => heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) h))
        hNg1 hLctx5 hle05 hInv5' hSplit1' hFr5 hm5'
  refine ⟨envRaw, td.envVer, ed.ver, Re, by rw [ite_eq_right hEnv.1]; exact hRe, ?_⟩
  dsimp only; rw [show lkSfMixEnvVer envRaw ed.ver = lkTcEnvVerTag envRaw ed.ver from rfl,
    ite_eq_right (fun h : envRaw ≠ envRaw => h rfl)]
  by_cases hv : td.envVer ≠ lkTcEnvVerTag envRaw ed.ver
  · rw [ite_eq_left hv]
    refine ⟨rt, pool, envRaw, H, ext, bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest), td,
      ed.mem (H, ext) envRaw ⋆ v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F,
      hTc, hInv, fun q c hq mx hmx => hFr q c hq mx (by unfold v2IndTcSliceMem; fperm hmx),
      by unfold v2IndTcSliceMem at hm; fperm hm,
      fun H1 td1 m1 hle1 hBuf1 hNg1 _ _ _ _ ⟨hTc1, hInv1, hFr1⟩ hm1 => ?_⟩
    refine ⟨td1.envVer, _, by unfold LkDecodeTcStateData.mem at hm1; fperm hm1, fun m2 hm2 => ?_⟩
    let td2 : LkDecodeTcStateData := { td1 with envVer := lkTcEnvVerTag envRaw ed.ver }
    have hFr2 : LkExtFramed ext (td2.mem (H1, ext) stRaw rt pool envRaw ⋆
        ed.mem (H1, ext) envRaw ⋆ v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) := by
      intro q c hq mx hmx
      have h1 : LkExtFramed ext (cell64 (stRaw + 208#64) td1.envVer ⋆
          (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
           TypeChecker.LocalCtxProofs.lkNameGenMem (stRaw + 24#64) td1.ngPfx td1.ngIdx ⋆
           td1.c0.mem (H1, ext) (stRaw + 40#64) ⋆ td1.c1.mem (H1, ext) (stRaw + 64#64) ⋆
           td1.c2.mem (H1, ext) (stRaw + 88#64) ⋆ td1.c3.mem (H1, ext) (stRaw + 112#64) ⋆
           td1.c4.mem (H1, ext) (stRaw + 136#64) ⋆ td1.s0.mem (H1, ext) (stRaw + 160#64) ⋆
           td1.s1.mem (H1, ext) (stRaw + 184#64) ⋆
           ed.mem (H1, ext) envRaw ⋆ v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) :=
        fun p cp hp my hmy => by
          have hmy' := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H1) (HB := H))
            (by fperm hmy : (ed.mem (H1, ext) envRaw ⋆ _) my)
          exact hFr1 p cp hp my (by unfold LkDecodeTcStateData.mem; fperm hmy')
      exact v2_extFramed_cell64_upd (v2 := lkTcEnvVerTag envRaw ed.ver) h1 q c hq mx
        (by unfold LkDecodeTcStateData.mem at hmx; dsimp only [td2] at hmx; fperm hmx)
    have hle1E : LkHeapLeOn (HeapReach H (rcSupp ed.bag)) H H1 :=
      hle1.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega
    have hm2' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        td2.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H1, ext) envRaw ⋆
        v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m2 := by
      have h1 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H) (HB := H1))
        (by fperm hm2 : (ed.mem (H, ext) envRaw ⋆ _) m2)
      unfold LkDecodeTcStateData.mem; dsimp only [td2]; fperm h1
    exact hSyncCont H1 td2 m2 hle1 hBuf1 (hNg1 ▸ hNg) rfl
      (sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
        (lkDecodePreservesOn_of_heapLeOn hle1E (fun _ _ _ h => h)) hInv1.1.1) hTc1
      (v2Obs_fb2_envRecArityOk_mono (R := bagAdd (v2BagOfOptPtr lh) rest) hEnv hAr hInv1.1.1 hle1)
      hInv1 hFr2 hm2'
  · rw [ite_eq_right hv]
    have hVerEq : td.envVer = lkTcEnvVerTag envRaw ed.ver := Classical.not_not.mp hv
    exact hSyncCont H td m (LkHeapLeOn.refl _ H) rfl hNg hVerEq hEnv hTc hAr hInv
      (fun q c hq mx hmx => hFr q c hq mx (by unfold v2IndTcSliceMem; fperm hmx))
      (by unfold v2IndTcSliceMem at hm; fperm hm)

private theorem ws02_freeTc_cell64_step {Γ : Env}
    {rt stRaw tcRaw lh' ln' lp' lps' rd' mrd' fuel' de1' de2' dnm' hooks' nms' r : BitVec 64}
    {ds' er' err' pad' : BitVec 32} {tcCap : Nat}
    {H2 : LkHeapMap} {ext2 : AllocMap} {td2 : LkDecodeTcStateData} {R : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hFree : Γ.Has "lk_sf_v2_free_tc" (lkSfFreeTcSpec v2TcDestroySpec c0MheapFreeSpec))
    (htcNe : tcRaw ≠ 0#64) (hcap120 : 120 ≤ tcCap) (htcFit : tcRaw.toNat + tcCap < 2 ^ 64)
    (hExtTc : ext2 tcRaw = some tcCap)
    (hInv2 : v2HeapInv H2 (bagAdd (v2BagOfOptPtr r) (bagAdd (v2BagOfTcTmp lh' de1' de2' dnm') R)))
    (hFr2 : LkExtFramed ext2
      (sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
         de1' de2' dnm' hooks' nms' ⋆ cell64 stRaw rt ⋆
       cell64 (stRaw + 208#64) td2.envVer ⋆ region (tcRaw + 120#64) (tcCap - 120) ⋆ F))
    (hFrRem : LkExtFramed (AllocMap.erase ext2 tcRaw)
      (cell64 stRaw rt ⋆ cell64 (stRaw + 208#64) td2.envVer ⋆ F))
    (hm : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆
      sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
        de1' de2' dnm' hooks' nms' ⋆ cell64 stRaw rt ⋆
      cell64 (stRaw + 208#64) td2.envVer ⋆ region (tcRaw + 120#64) (tcCap - 120) ⋆ F) m)
    (hQ : ∀ (H3 : LkHeapMap) (m' : Mem 64),
      v2HeapInv H3 (bagAdd (v2BagOfOptPtr r) R) →
      (cell64 (stRaw + 208#64) td2.envVer ⋆
        (LkTwoZoneExtInv rt H3 LkPersistMap.empty (AllocMap.erase ext2 tcRaw) ⋆
         cell64 stRaw rt ⋆ F)) m' → Q () m') :
    Γ "lk_sf_v2_free_tc" [i64] [] (tcRaw, ()) m Q (fun _ _ _ _ => False) := by
  refine hFree (tcRaw, ()) m Q _ ?_
  dsimp only [lkSfFreeTcSpec]; rw [ite_eq_right htcNe]
  refine ⟨stRaw, rt, _, by unfold sfTcMem at hm; fperm hm, ?_⟩
  let R2 := bagAdd (v2BagOfOptPtr r) R
  have hBagSw : bagAdd (v2BagOfOptPtr r) (bagAdd (v2BagOfTcTmp lh' de1' de2' dnm') R) =
      bagAdd (v2BagOfTcTmp lh' de1' de2' dnm') R2 := by
    funext q; unfold R2 bagAdd; omega
  refine ⟨rt, stRaw, lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
    de1', de2', dnm', hooks', nms', H2, ext2, R2,
    cell64 (stRaw + 208#64) td2.envVer ⋆ region (tcRaw + 120#64) (tcCap - 120) ⋆ F,
    hBagSw ▸ hInv2, fun q c hq mx hmx => hFr2 q c hq mx (by fperm hmx),
    by fperm hm, fun H3 m3 _ _ hInv3 hm3 => ?_⟩
  have hreg120 : (region tcRaw 120 ⋆
      (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext2 ⋆ cell64 stRaw rt ⋆
       cell64 (stRaw + 208#64) td2.envVer ⋆ region (tcRaw + 120#64) (tcCap - 120) ⋆ F)) m3 :=
    sf_tc_to_region120 (by fperm hm3)
  have hregFull : (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext2 ⋆ region tcRaw tcCap ⋆
      (cell64 stRaw rt ⋆ cell64 (stRaw + 208#64) td2.envVer ⋆ F)) m3 := by
    rw [region_split_at (p := tcRaw) (a := 120) (b := tcCap) hcap120 (by omega)]; fperm hreg120
  exact lkTwoZoneExt_free_buf htcNe (by omega) hExtTc hFrRem hregFull
    fun m4 hm4 => hQ H3 m4 hInv3 (by fperm hm4)

private theorem ws02_extFr_erase_of_split {ext2 : AllocMap} {tcRaw stRaw rt pool envRaw : BitVec 64}
    {H2 : LkHeapMap} {ed : LkDecodeEnvData} {td2 : LkDecodeTcStateData} {F : Mem 64 → Prop}
    (hSplit2 : v2ExtFramedSplit ext2 tcRaw stRaw envRaw ed td2 F)
    (hDisj : ∀ q c, ext2 q = some c → q = tcRaw →
      (ed.es ≠ 0#64 → q ≠ ed.es) ∧
      (td2.c0.es ≠ 0#64 → q ≠ td2.c0.es) ∧ (td2.c1.es ≠ 0#64 → q ≠ td2.c1.es) ∧
      (td2.c2.es ≠ 0#64 → q ≠ td2.c2.es) ∧ (td2.c3.es ≠ 0#64 → q ≠ td2.c3.es) ∧
      (td2.c4.es ≠ 0#64 → q ≠ td2.c4.es) ∧ (td2.s0.es ≠ 0#64 → q ≠ td2.s0.es) ∧
      (td2.s1.es ≠ 0#64 → q ≠ td2.s1.es))
    (hExtTc : ∃ c, ext2 tcRaw = some c) :
    LkExtFramed (AllocMap.erase ext2 tcRaw)
      (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed.mem (H2, ext2) envRaw ⋆ F) := by
  obtain ⟨cTc, hcTc⟩ := hExtTc
  obtain ⟨hedNe, hc0Ne, hc1Ne, hc2Ne, hc3Ne, hc4Ne, hs0Ne, hs1Ne⟩ := hDisj tcRaw cTc hcTc rfl
  have hEraseSplit : v2ExtFramedSplit (AllocMap.erase ext2 tcRaw) 0#64 stRaw envRaw ed td2 F := by
    intro q c hq
    unfold AllocMap.erase at hq
    by_cases hqt : q = tcRaw
    · simp [hqt] at hq
    · simp only [hqt, ↓reduceIte] at hq
      rcases hSplit2 q c hq with ⟨_, rfl⟩ | h | h | h | h | h
      · exact absurd rfl hqt
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hErEq : ∀ p, p ≠ tcRaw → AllocMap.erase ext2 tcRaw p = ext2 p := fun p hp => by
    unfold AllocMap.erase; simp [hp]
  have hEnvEq := ws02_env_mem_ext_eq (H := H2) (ed := ed) (envRaw := envRaw)
    fun h => hErEq _ (Ne.symm (hedNe h))
  have hTcEq := ws02_tc_mem_ext_eq (H := H2) (stRaw := stRaw) (rt := rt) (pool := pool)
    (envRaw := envRaw) (td := td2)
    (fun h => hErEq _ (Ne.symm (hc0Ne h))) (fun h => hErEq _ (Ne.symm (hc1Ne h)))
    (fun h => hErEq _ (Ne.symm (hc2Ne h))) (fun h => hErEq _ (Ne.symm (hc3Ne h)))
    (fun h => hErEq _ (Ne.symm (hc4Ne h))) (fun h => hErEq _ (Ne.symm (hs0Ne h)))
    (fun h => hErEq _ (Ne.symm (hs1Ne h)))
  intro q c hq mx hmx
  rw [← hTcEq, ← hEnvEq] at hmx
  exact v2ExtFramed_of_split hEraseSplit q c hq mx hmx

private theorem ws02_disj_of_sep_tcMem {rt tcRaw stRaw lh' ln' lp' lps' rd' mrd' fuel'
    de1' de2' dnm' hooks' nms' pool envRaw : BitVec 64} {ds' er' err' pad' : BitVec 32}
    {H2 : LkHeapMap} {ext2 : AllocMap} {ed : LkDecodeEnvData} {td2 : LkDecodeTcStateData}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hEnv2 : sfSafeEnvInv (H2, ext2) envRaw ed) (hTc2 : sfSafeTcInv (H2, ext2) stRaw envRaw td2)
    (hm : (sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
        de1' de2' dnm' hooks' nms' ⋆
      td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed.mem (H2, ext2) envRaw ⋆ F) m) :
    (ed.es ≠ 0#64 → tcRaw ≠ ed.es) ∧
    (td2.c0.es ≠ 0#64 → tcRaw ≠ td2.c0.es) ∧ (td2.c1.es ≠ 0#64 → tcRaw ≠ td2.c1.es) ∧
    (td2.c2.es ≠ 0#64 → tcRaw ≠ td2.c2.es) ∧ (td2.c3.es ≠ 0#64 → tcRaw ≠ td2.c3.es) ∧
    (td2.c4.es ≠ 0#64 → tcRaw ≠ td2.c4.es) ∧ (td2.s0.es ≠ 0#64 → tcRaw ≠ td2.s0.es) ∧
    (td2.s1.es ≠ 0#64 → tcRaw ≠ td2.s1.es) := by
  have hNeOf : ∀ {P : Mem 64 → Prop} {p : BitVec 64},
      (∃ R, ((cell64 tcRaw stRaw ⋆ P) ⋆ R) m) → (∀ mx, P mx → p ∈ mx) → tcRaw ≠ p := by
    intro P p ⟨_, hsp⟩ hP heq; subst heq
    obtain ⟨m12, _, _, _, hm12, _⟩ := sep_iff.mp hsp
    obtain ⟨m1, m2, _, hd, hm1, hm2⟩ := sep_iff.mp hm12
    have h1 : tcRaw ∈ m1 := ws02_cell64_mem_base hm1
    have h2 : tcRaw ∈ m2 := hP m2 hm2
    have hmemI : tcRaw ∈ m1.inter m2 := ExtHashMap.mem_inter_iff.mpr ⟨h1, h2⟩
    rw [hd] at hmemI
    exact absurd hmemI (by simp)
  have hEM : ∀ {d : LkDecodeExprMapData} {a : BitVec 64},
      sfSafeExprMapInv (H2, ext2) d → d.es ≠ 0#64 → ∀ mx, d.mem (H2, ext2) a mx → d.es ∈ mx := by
    intro d a hd hne mx hmx
    unfold LkDecodeExprMapData.mem at hmx
    rw [ite_eq_right hne, (hd.2 hne).2.2.2.2.2.1] at hmx
    cases hS : d.slots with
    | nil =>
      have hL := (hd.2 hne).2.2.2.2.2.2.1; rw [hS] at hL; simp at hL
      have hpos := (hd.2 hne).1; omega
    | cons s0 _ =>
      rw [hS] at hmx; simp only [lkExprMapSlotsMem, LkExprMapSlot.atPtr] at hmx
      exact sep_mem_of_left (by fperm hmx.2.2.2 : (cell64 d.es s0.key ⋆ _) mx)
        (fun _ => ws02_cell64_mem_base)
  have hES : ∀ {d : LkDecodeExprPsetData} {a : BitVec 64},
      sfSafeExprPsetInv (H2, ext2) d → d.es ≠ 0#64 → ∀ mx, d.mem (H2, ext2) a mx → d.es ∈ mx := by
    intro d a hd hne mx hmx
    unfold LkDecodeExprPsetData.mem at hmx
    rw [ite_eq_right hne, (hd.2 hne).2.2.2.2.2.1] at hmx
    cases hS : d.slots with
    | nil =>
      have hL := (hd.2 hne).2.2.2.2.2.2.1; rw [hS] at hL; simp at hL
      have hpos := (hd.2 hne).1; omega
    | cons s0 _ =>
      rw [hS] at hmx; simp only [lkExprPsetSlotsMem, LkExprPsetSlot.atPtr] at hmx
      exact sep_mem_of_left (by fperm hmx.2.2.2 : (cell64 d.es s0.a ⋆ _) mx)
        (fun _ => ws02_cell64_mem_base)
  have hEnvM : ed.es ≠ 0#64 → ∀ mx, ed.mem (H2, ext2) envRaw mx → ed.es ∈ mx := by
    intro hne mx hmx
    unfold LkDecodeEnvData.mem at hmx
    rw [ite_eq_right hne, (hEnv2.2.2 hne).2.2.2.2.2.1] at hmx
    cases hS : ed.slots with
    | nil =>
      have hL := (hEnv2.2.2 hne).2.2.2.2.2.2.1; rw [hS] at hL; simp at hL
      have hpos := (hEnv2.2.2 hne).1; omega
    | cons s0 _ =>
      rw [hS] at hmx; simp only [lkEnvSlots, LkEnvSlot.atPtr] at hmx
      exact sep_mem_of_left (by fperm hmx.2.2 : (cell64 ed.es s0.name ⋆ _) mx)
        (fun _ => ws02_cell64_mem_base)
  unfold sfTcMem LkDecodeTcStateData.mem at hm
  have hSe : ∃ R, ((cell64 tcRaw stRaw ⋆ ed.mem (H2, ext2) envRaw) ⋆ R) m := ⟨_, by fperm hm⟩
  have hS0 : ∃ R, ((cell64 tcRaw stRaw ⋆ td2.c0.mem (H2, ext2) (stRaw + 40#64)) ⋆ R) m :=
    ⟨_, by fperm hm⟩
  have hS1 : ∃ R, ((cell64 tcRaw stRaw ⋆ td2.c1.mem (H2, ext2) (stRaw + 64#64)) ⋆ R) m :=
    ⟨_, by fperm hm⟩
  have hS2 : ∃ R, ((cell64 tcRaw stRaw ⋆ td2.c2.mem (H2, ext2) (stRaw + 88#64)) ⋆ R) m :=
    ⟨_, by fperm hm⟩
  have hS3 : ∃ R, ((cell64 tcRaw stRaw ⋆ td2.c3.mem (H2, ext2) (stRaw + 112#64)) ⋆ R) m :=
    ⟨_, by fperm hm⟩
  have hS4 : ∃ R, ((cell64 tcRaw stRaw ⋆ td2.c4.mem (H2, ext2) (stRaw + 136#64)) ⋆ R) m :=
    ⟨_, by fperm hm⟩
  have hS5 : ∃ R, ((cell64 tcRaw stRaw ⋆ td2.s0.mem (H2, ext2) (stRaw + 160#64)) ⋆ R) m :=
    ⟨_, by fperm hm⟩
  have hS6 : ∃ R, ((cell64 tcRaw stRaw ⋆ td2.s1.mem (H2, ext2) (stRaw + 184#64)) ⋆ R) m :=
    ⟨_, by fperm hm⟩
  exact ⟨fun h => hNeOf hSe (hEnvM h),
    fun h => hNeOf hS0 (hEM (a := stRaw + 40#64) hTc2.2.2.2.1 h),
    fun h => hNeOf hS1 (hEM (a := stRaw + 64#64) hTc2.2.2.2.2.1 h),
    fun h => hNeOf hS2 (hEM (a := stRaw + 88#64) hTc2.2.2.2.2.2.1 h),
    fun h => hNeOf hS3 (hEM (a := stRaw + 112#64) hTc2.2.2.2.2.2.2.1 h),
    fun h => hNeOf hS4 (hEM (a := stRaw + 136#64) hTc2.2.2.2.2.2.2.2.1 h),
    fun h => hNeOf hS5 (hES (a := stRaw + 160#64) hTc2.2.2.2.2.2.2.2.2.1 h),
    fun h => hNeOf hS6 (hES (a := stRaw + 184#64) hTc2.2.2.2.2.2.2.2.2.2 h)⟩

private theorem ws02_tcPre_set0 {st rt pool envRaw stRaw lh ln : BitVec 64} {tmpErr : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m m0 : Mem 64}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m)
    (hm0 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln 0#32 H ext ed td F) m0) :
    v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H ext ed td lctxN rest F m0 := by
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hSp, hFr, _⟩ := hPre
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, v2Obs_extSplit_tmpErr_upd hSp, ?_, hm0⟩
  intro q c hq mx hmx
  have hFr1 : LkExtFramed ext (cell (t := i32) (st + 164#64) tmpErr ⋆
      (cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
       td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F)) :=
    fun p cp hp my hmy => hFr p cp hp my (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hmy)
  exact v2_extFramed_cell32_upd (v2 := 0#32) hFr1 q c hq mx
    (by unfold v2IndTcSliceMem v2IndTcOuterMem at hmx; fperm hmx)

private theorem ws02_tcExprWrap_ver_core
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {as : List Ty} {fn : Sym} {mkArgs : BitVec 64 → Tup Val as}
    {errFb : BitVec 32} {st rt pool envRaw stRaw lh ln : BitVec 64} {tmpErr : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m)
    (hRun : ∀ (tcRaw : BitVec 64) (tcCap : Nat) (H1 : LkHeapMap) (td1 : LkDecodeTcStateData)
        (m1 : Mem 64),
      let ext1 := AllocMap.insert ext tcRaw tcCap
      tcRaw ≠ 0#64 → tcRaw + 8#64 ≠ 0#64 → 120 ≤ tcCap → tcRaw.toNat + tcCap < 2 ^ 64 →
      ext tcRaw = none →
      sfSafeEnvInv (H1, ext1) envRaw ed → sfSafeTcInv (H1, ext1) stRaw envRaw td1 →
      td1.envVer = lkTcEnvVerTag envRaw ed.ver → v2EnvRecArityOk (H1, ext1) ed →
      td1.ngIdx.toNat ≤ 0xFFFFFFFF → LiveLctxChainMemSafe H1 lctxN lh →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) H H1 →
      v2HeapInv H1 (bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag
        (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) →
      v2ExtFramedSplit ext1 tcRaw stRaw envRaw ed td1
        (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) →
      LkExtFramed ext1
        (sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
           0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
         td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ ed.mem (H1, ext1) envRaw ⋆
         region (tcRaw + 120#64) (tcCap - 120) ⋆
         v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
       sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
         0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
       td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ ed.mem (H1, ext1) envRaw ⋆
       region (tcRaw + 120#64) (tcCap - 120) ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m1 →
      v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) fn as i64 (mkArgs tcRaw)
        (fun r m2 => ∃ (lh' ln' lp' lps' rd' mrd' fuel' de1' de2' dnm' hooks' nms' : BitVec 64)
          (ds' er' err' pad' : BitVec 32) (H2 : LkHeapMap) (ext2 : AllocMap)
          (td2 : LkDecodeTcStateData),
          ext2 tcRaw = some tcCap ∧ td2.envVer = lkTcEnvVerTag envRaw ed.ver ∧
          sfSafeEnvInv (H2, ext2) envRaw ed ∧ sfSafeTcInv (H2, ext2) stRaw envRaw td2 ∧
          v2HeapInv H2 (bagAdd (v2BagOfOptPtr r) (bagAdd (v2BagOfTcTmp lh' de1' de2' dnm')
            (bagAdd td2.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))))) ∧
          v2ExtFramedSplit ext2 tcRaw stRaw envRaw ed td2
            (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) ∧
          LkExtFramed ext2
            (sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
               de1' de2' dnm' hooks' nms' ⋆
             td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed.mem (H2, ext2) envRaw ⋆
             region (tcRaw + 120#64) (tcCap - 120) ⋆
             v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) ∧
          (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆
           sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
             de1' de2' dnm' hooks' nms' ⋆
           td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed.mem (H2, ext2) envRaw ⋆
           region (tcRaw + 120#64) (tcCap - 120) ⋆
           v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m2) m1) :
    v2IndTcExprWrapSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) fn mkArgs errFb st
      (fun r m' => r.1 ≠ 0#64 → ∃ Rv,
        (cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed.ver) ⋆ Rv) m') m := by
  have hAlloc := v2Obs_canon_has_allocTc_clean deps api hL2Sub ro hL1Le hB128
  have hAf := v2Obs_canon_has_alloc_free_err_dec deps api hL2Sub ro hL1Le hB128
  have hFree := hAf.2.1; have hErrMap := hAf.2.2.1; have hDec := hAf.2.2.2
  dsimp only [v2IndTcExprWrapSpec]
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨tmpErr, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0, fun m0 hm0' => ?_⟩
  refine ⟨envRaw, _, by fperm hm0', ?_⟩
  have hPre0 : v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H ext ed td lctxN rest F m0 :=
    ws02_tcPre_set0 hPre (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm0')
  refine ⟨_, ws02_allocTc_ver_step hAlloc hPre0
    (fun mO hmO => by
      dsimp only; rw [ite_eq_left rfl]
      exact ⟨0#32, _, hmO, fun _ _ h => absurd rfl h⟩)
    (fun tcRaw tcCap H1 td1 m1 htcNe htc8Ne hcap120 htcFit hextNone hEnv1 hTc1 hVer1 hAr1
      hNg1 hLctx1 hle01 hInv1 hSp1 hFr1 hm1 => ?_), fun _ _ h => h⟩
  dsimp only; rw [ite_eq_right htcNe]
  refine v2Call1_mono (hRun tcRaw tcCap H1 td1 m1 htcNe htc8Ne hcap120 htcFit hextNone hEnv1
    hTc1 hVer1 hAr1 hNg1 hLctx1 hle01 hInv1 hSp1 hFr1 hm1) fun r m2 h2 => ?_
  obtain ⟨lh', ln', lp', lps', rd', mrd', fuel', de1', de2', dnm', hooks', nms', ds', er', err',
    pad', H2, ext2, td2, hExtTc, hVer2, hEnv2, hTc2, hInv2, hSp2, hFr2, hm2⟩ := h2
  refine ⟨err', _, by unfold sfTcMem sfKernelDiagMem at hm2; fperm hm2, ?_⟩
  have hFr2' : LkExtFramed ext2
      (sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
         de1' de2' dnm' hooks' nms' ⋆ cell64 stRaw rt ⋆
       cell64 (stRaw + 208#64) td2.envVer ⋆ region (tcRaw + 120#64) (tcCap - 120) ⋆
       (cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        TypeChecker.LocalCtxProofs.lkNameGenMem (stRaw + 24#64) td2.ngPfx td2.ngIdx ⋆
        td2.c0.mem (H2, ext2) (stRaw + 40#64) ⋆ td2.c1.mem (H2, ext2) (stRaw + 64#64) ⋆
        td2.c2.mem (H2, ext2) (stRaw + 88#64) ⋆ td2.c3.mem (H2, ext2) (stRaw + 112#64) ⋆
        td2.c4.mem (H2, ext2) (stRaw + 136#64) ⋆ td2.s0.mem (H2, ext2) (stRaw + 160#64) ⋆
        td2.s1.mem (H2, ext2) (stRaw + 184#64) ⋆ ed.mem (H2, ext2) envRaw ⋆
        v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) := fun q c hq mx hmx =>
    hFr2 q c hq mx (by unfold LkDecodeTcStateData.mem; fperm hmx)
  have hFrRem2 : LkExtFramed (AllocMap.erase ext2 tcRaw)
      (cell64 stRaw rt ⋆ cell64 (stRaw + 208#64) td2.envVer ⋆
       (cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        TypeChecker.LocalCtxProofs.lkNameGenMem (stRaw + 24#64) td2.ngPfx td2.ngIdx ⋆
        td2.c0.mem (H2, ext2) (stRaw + 40#64) ⋆ td2.c1.mem (H2, ext2) (stRaw + 64#64) ⋆
        td2.c2.mem (H2, ext2) (stRaw + 88#64) ⋆ td2.c3.mem (H2, ext2) (stRaw + 112#64) ⋆
        td2.c4.mem (H2, ext2) (stRaw + 136#64) ⋆ td2.s0.mem (H2, ext2) (stRaw + 160#64) ⋆
        td2.s1.mem (H2, ext2) (stRaw + 184#64) ⋆ ed.mem (H2, ext2) envRaw ⋆
        v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) := by
    have hD := ws02_disj_of_sep_tcMem hEnv2 hTc2 (by fperm hm2)
    have hBase := ws02_extFr_erase_of_split (H2 := H2) (rt := rt) (pool := pool) hSp2
      (fun _ _ _ hq => by subst hq; exact hD) ⟨tcCap, hExtTc⟩
    exact fun q c hq mx hmx => hBase q c hq mx (by unfold LkDecodeTcStateData.mem; fperm hmx)
  refine ⟨_, ws02_freeTc_cell64_step hFree htcNe hcap120 htcFit hExtTc hInv2 hFr2' hFrRem2
    (by unfold LkDecodeTcStateData.mem at hm2; fperm hm2) fun H3 m3 hInv3 hm3 => ?_,
    fun _ _ h => h⟩
  dsimp only [v2IndTcExprTail]
  by_cases hfail : r = 0#64 ∨ err' ≠ 0#32
  · rw [ite_eq_left hfail]
    have hAfterDec : ∀ m4, (cell (t := i32) (st + 164#64) 0#32 ⋆ (fun _ => True)) m4 →
        (if err' ≠ 0#32 then
          v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
            "lk_sf_v2_tc_err_to_ad_err" [i32] i32 (err', ())
            (fun ae => v2Wr32 (st + 164#64) ae
              (fun m5 => 0#64 ≠ 0#64 → ∃ Rv,
                (cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed.ver) ⋆ Rv) m5)) m4
        else v2Wr32 (st + 164#64) errFb
          (fun m5 => 0#64 ≠ 0#64 → ∃ Rv,
            (cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed.ver) ⋆ Rv) m5) m4) := fun m4 hm4 => by
      by_cases he : err' ≠ 0#32
      · rw [ite_eq_left he]
        exact v2Obs_call1_of_has hErrMap ⟨0#32, _, hm4, fun _ _ h => absurd rfl h⟩
      · rw [ite_eq_right he]; exact ⟨0#32, _, hm4, fun _ _ h => absurd rfl h⟩
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]
      exact hAfterDec m3 (sep_mono_r (fun _ _ => trivial) (by
        unfold v2IndTcOuterMem at hm3; fperm hm3))
    · rw [ite_eq_right hr0]
      refine ⟨rt, _, by unfold v2IndTcOuterMem at hm3; fperm hm3, ?_⟩
      have hInv3' : v2HeapInv H3 (rcAdd1 (bagAdd td2.bag (bagAdd ed.bag
          (bagAdd (v2BagOfOptPtr lh) rest))) r) := by
        have hEq : rcAdd1 (bagAdd td2.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) r =
            bagAdd (v2BagOfOptPtr r) (bagAdd td2.bag (bagAdd ed.bag
              (bagAdd (v2BagOfOptPtr lh) rest))) := by
          funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hr0]
          simp only [bagSingle]; split <;> omega
        exact hEq ▸ hInv3
      refine ⟨_, hDec (rt, r, ()) m3 _ (fun _ _ _ _ => False)
        (v2HeapInv_dec hFrRem2 hInv3' (by fperm hm3) fun _ _ m4 _ _ _ hm4 =>
          hAfterDec m4 (sep_mono_r (fun _ _ => trivial) (by
            unfold v2IndTcOuterMem at hm4; fperm hm4))), fun _ _ h => h⟩
  · rw [ite_eq_right hfail]
    intro _; exact ⟨_, by rw [← hVer2]; fperm hm3⟩

public section

/-- Compiled `lk_v2_ind_tc_ensure_sort` on `sfV2IndCanonPreEnv` upgraded with
`r ≠ 0#64 → td'.envVer = lkTcEnvVerTag envRaw envData.ver`! -/
theorem v2ObsWire_tcEnsureSort_ver_of_canon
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
    {st rt pool envRaw stRaw lh ln e : BitVec 64} {tmpErr : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {eE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m)
    (he : LiveExprIn H e eE)
    (heR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e) :
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, e, ())
      (fun r m' => ∃ tmpErr' H' ext' td',
        v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td' lctxN rest F m' ∧
        (r = 0#64 → tmpErr' ≠ 0#32) ∧
        (r ≠ 0#64 → tmpErr' = 0#32 ∧ td'.envVer = lkTcEnvVerTag envRaw ed.ver ∧
          ∃ uE, LiveExprIn H' r (.sort uE))) m := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hMono : v2ObsEnvPostMono Γc := sfV2IndCanonPreEnv_postMono L1Mod L2PlainMod semL2Plain ro
    hSemM
  have hAll : v2ObsEnvAll Γc := sfV2IndCanonPreEnv_all L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM
    hSemA
  have hConj : v2ObsEnvConj Γc := v2ObsEnvAll_to_conj hMono hAll
  have hSafeAll := v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128
  have hSafe := hSafeAll.2.2.2.2.2.2.2.1
  have hSound := (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).2.2.2.1
  have h1 : v2Call1 Γc "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, e, ())
      (fun r m' => ∃ tmpErr' H' ext' td',
        v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td' lctxN rest F m' ∧
        (r = 0#64 → tmpErr' ≠ 0#32) ∧
        (r ≠ 0#64 → tmpErr' = 0#32 ∧ ∃ uE, LiveExprIn H' r (.sort uE)))
      m :=
    v2Obs_call1_of_has hSafe ⟨envRaw, stRaw, lh, ln, tmpErr, H, ext, ed, td, lctxN, rest, eE, F,
      hPre, he, heR, fun r te' H' ext' td' m' hP h0 hNe => ⟨te', H', ext', td', hP, h0, hNe⟩⟩
  have hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB := hB128
  have hExit : v2Mr128CacheExitBridge rt pool := v2Mr128CacheExitBridge_holds rt pool
  have hMemES : "lk_tc_ensure_sort" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
    List.mem_map.mpr ⟨lk_tc_ensure_sort, v2Obs_fb2_mem_core_fns (by
      dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
        List.mem_cons_of_mem)), rfl⟩
  have h2 : v2Call1 Γc "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, e, ())
      (fun r m' => r ≠ 0#64 → ∃ Rv,
        (cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed.ver) ⋆ Rv) m') m :=
    ⟨_, hSound (st, e, ()) m _ _ (ws02_tcExprWrap_ver_core deps api hL2Sub ro hL1Le hB128 hPre
      fun tcRaw tcCap H1 td1 m1 htcNe htc8Ne hcap120 htcFit hextNone hEnv1 hTc1 hVer1 hAr1 hNg1
        hLctx1 hle01 hInv1 hSp1 hFr1 hm1 => by
      obtain ⟨lkenv, cfg, rawBase, extInv, htc, hst, hrt, hpl, henv, hvr, hhk, hM, hRenv, hlk, hPin,
        hInvC, _, _, _, hSort, _⟩ :=
        ws02_plainTc5_5entries_Γ1b api ro hB hPre.1 htc8Ne (by decide)
          hEnv1 hTc1 hVer1 hAr1 hNg1 hLctx1 hInv1 hSp1 hm1
      have he1 : LiveExprIn H1 e eE := liveExprIn_mono_on hle01 (heapClosed_reach H _) heR he
      have heR1 : HeapReach H1 (fun q => 0 < bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest) q) e :=
        heapReach_mono_leOn_sub (heapClosed_reach H _) hle01
          (fun _ hq => TwoZoneReach.root hq) e heR
      refine ⟨_, ws02_tc5_l2_le_canon deps hL2Sub ro hL1Le hMemES (by decide) _ _ _ _ _
        (hSort he1 heR1 (liveExprIn_liveObjAtH he1) (Or.inr heR1) fun r Hc' m2 hStep hInvC' _ => by
          obtain ⟨H2, ext2, lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
            de1', de2', dnm', hooks', nms', td2, _, hPres12, _, hEnv2, hTc2, _, _, hInv2, hSp2,
            hFr2, hm2⟩ :=
            hExit hPre.1 htcNe htc8Ne (by decide) hEnv1 hTc1 hVer1 hAr1 hNg1 hLctx1 hInv1 hSp1
              htc hst hrt hpl henv hvr hhk hM hRenv hlk hPin hInvC hStep hInvC'
          have hExtTc : ext2 tcRaw = some tcCap :=
            (hPres12.1.2 tcRaw tcCap tcCap (Or.inl rfl)
              ⟨AllocMap.insert_self ext tcRaw tcCap, htcNe, Nat.le_refl _, by omega, htcFit⟩).1
          have hVer2 : td2.envVer = lkTcEnvVerTag envRaw ed.ver :=
            ws02_envVer_of_invC' hst henv hvr hInvC' (by fperm hm2)
          exact ⟨lh', ln', lp', lps', rd', mrd', fuel', de1', de2', dnm', hooks', nms',
            ds', er', err', pad', H2, ext2, td2, hExtTc, hVer2, hEnv2, hTc2, hInv2, hSp2, hFr2,
            hm2⟩),
        fun _ _ h => h⟩), fun _ _ h => h⟩
  refine v2Call1_mono (v2Obs_call1_conj hConj h1 h2) fun r m' ⟨⟨te', H', ext', td', hP, h0, hNe⟩,
      hV⟩ =>
    ⟨te', H', ext', td', hP, h0, fun hr => by
      obtain ⟨hte0, uE, huE⟩ := hNe hr
      obtain ⟨Rv, hRv⟩ := hV hr
      have hTdM : ∃ Rt, (cell64 (stRaw + 208#64) td'.envVer ⋆ Rt) m' :=
        ⟨_, by have hm' := hP.2.2.2.2.2.2.2.2.2
               unfold v2IndTcSliceMem LkDecodeTcStateData.mem at hm'; fperm hm'⟩
      obtain ⟨_, hTdM⟩ := hTdM
      exact ⟨hte0, ws02_cell64_eq hTdM hRv, uE, huE⟩⟩

/-- Compiled `lk_v2_ind_tc_whnf` on `sfV2IndCanonPreEnv` upgraded with
`r ≠ 0#64 → td'.envVer = lkTcEnvVerTag envRaw envData.ver`! -/
theorem v2ObsWire_tcWhnf_ver_of_canon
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
    {st rt pool envRaw stRaw lh ln e : BitVec 64} {tmpErr : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {eE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m)
    (he : LiveExprIn H e eE)
    (heR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e) :
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, e, ())
      (fun r m' => ∃ tmpErr' H' ext' td',
        v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td' lctxN rest F m' ∧
        (r = 0#64 → tmpErr' ≠ 0#32) ∧
        (r ≠ 0#64 → tmpErr' = 0#32 ∧ td'.envVer = lkTcEnvVerTag envRaw ed.ver ∧
          ∃ rE, LiveExprIn H' r rE)) m := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hConj : v2ObsEnvConj Γc :=
    v2ObsEnvAll_to_conj (sfV2IndCanonPreEnv_postMono L1Mod L2PlainMod semL2Plain ro hSemM)
      (sfV2IndCanonPreEnv_all L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA)
  have hSafe := (v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128).2.2.2.2.1
  have hSound := (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).1
  have h1 : v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, e, ())
      (fun r m' => ∃ tmpErr' H' ext' td',
        v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td' lctxN rest F m' ∧
        (r = 0#64 → tmpErr' ≠ 0#32) ∧ (r ≠ 0#64 → tmpErr' = 0#32 ∧ ∃ rE, LiveExprIn H' r rE)) m :=
    v2Obs_call1_of_has hSafe ⟨envRaw, stRaw, lh, ln, tmpErr, H, ext, ed, td, lctxN, rest, eE, F,
      hPre, he, heR, fun r te' H' ext' td' m' hP h0 hNe => ⟨te', H', ext', td', hP, h0, hNe⟩⟩
  have hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB := hB128
  have hExit : v2Mr128CacheExitBridge rt pool := v2Mr128CacheExitBridge_holds rt pool
  have hMemW : "lk_tc_whnf" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
    List.mem_map.mpr ⟨lk_tc_whnf, v2Obs_fb2_mem_core_fns (by
      dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
        List.mem_cons_of_mem)), rfl⟩
  have h2 : v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, e, ())
      (fun r m' => r ≠ 0#64 → ∃ Rv,
        (cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed.ver) ⋆ Rv) m') m :=
    ⟨_, hSound (st, e, ()) m _ _ (ws02_tcExprWrap_ver_core deps api hL2Sub ro hL1Le hB128 hPre
      fun tcRaw tcCap H1 td1 m1 htcNe htc8Ne hcap120 htcFit hextNone hEnv1 hTc1 hVer1 hAr1 hNg1
        hLctx1 hle01 hInv1 hSp1 hFr1 hm1 => by
      obtain ⟨lkenv, cfg, rawBase, extInv, htc, hst, hrt, hpl, henv, hvr, hhk, hM, hRenv, hlk, hPin,
        hInvC, hWhnf, _, _, _, _⟩ :=
        ws02_plainTc5_5entries_Γ1b api ro hB hPre.1 htc8Ne (by decide)
          hEnv1 hTc1 hVer1 hAr1 hNg1 hLctx1 hInv1 hSp1 hm1
      have he1 : LiveExprIn H1 e eE := liveExprIn_mono_on hle01 (heapClosed_reach H _) heR he
      have heR1 : HeapReach H1 (fun q => 0 < bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest) q) e :=
        heapReach_mono_leOn_sub (heapClosed_reach H _) hle01
          (fun _ hq => TwoZoneReach.root hq) e heR
      refine ⟨_, ws02_tc5_l2_le_canon deps hL2Sub ro hL1Le hMemW (by decide) _ _ _ _ _
        (hWhnf he1 heR1 fun r Hc' m2 hStep hInvC' _ => by
          obtain ⟨H2, ext2, lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
            de1', de2', dnm', hooks', nms', td2, _, hPres12, _, hEnv2, hTc2, _, _, hInv2, hSp2,
            hFr2, hm2⟩ :=
            hExit hPre.1 htcNe htc8Ne (by decide) hEnv1 hTc1 hVer1 hAr1 hNg1 hLctx1 hInv1 hSp1
              htc hst hrt hpl henv hvr hhk hM hRenv hlk hPin hInvC hStep hInvC'
          have hExtTc : ext2 tcRaw = some tcCap :=
            (hPres12.1.2 tcRaw tcCap tcCap (Or.inl rfl)
              ⟨AllocMap.insert_self ext tcRaw tcCap, htcNe, Nat.le_refl _, by omega, htcFit⟩).1
          have hVer2 : td2.envVer = lkTcEnvVerTag envRaw ed.ver :=
            ws02_envVer_of_invC' hst henv hvr hInvC' (by fperm hm2)
          exact ⟨lh', ln', lp', lps', rd', mrd', fuel', de1', de2', dnm', hooks', nms',
            ds', er', err', pad', H2, ext2, td2, hExtTc, hVer2, hEnv2, hTc2, hInv2, hSp2, hFr2,
            hm2⟩),
        fun _ _ h => h⟩), fun _ _ h => h⟩
  refine v2Call1_mono (v2Obs_call1_conj hConj h1 h2) fun r m' ⟨⟨te', H', ext', td', hP, h0, hNe⟩,
      hV⟩ =>
    ⟨te', H', ext', td', hP, h0, fun hr => by
      obtain ⟨hte0, rE, hrE⟩ := hNe hr
      obtain ⟨Rv, hRv⟩ := hV hr
      have hTdM : ∃ Rt, (cell64 (stRaw + 208#64) td'.envVer ⋆ Rt) m' :=
        ⟨_, by have hm' := hP.2.2.2.2.2.2.2.2.2
               unfold v2IndTcSliceMem LkDecodeTcStateData.mem at hm'; fperm hm'⟩
      obtain ⟨_, hTdM⟩ := hTdM
      exact ⟨hte0, ws02_cell64_eq hTdM hRv, rE, hrE⟩⟩

/-- Compiled `lk_v2_ind_tc_infer` on `sfV2IndCanonPreEnv` upgraded with
`r ≠ 0#64 → td'.envVer = lkTcEnvVerTag envRaw envData.ver`! -/
theorem v2ObsWire_tcInfer_ver_of_canon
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
    {st rt pool envRaw stRaw lh ln e : BitVec 64} {tmpErr : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {eE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m)
    (he : LiveExprIn H e eE)
    (heR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e) :
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_tc_infer" [i64, i64] i64 (st, e, ())
      (fun r m' => ∃ tmpErr' H' ext' td',
        v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td' lctxN rest F m' ∧
        (r = 0#64 → tmpErr' ≠ 0#32) ∧
        (r ≠ 0#64 → tmpErr' = 0#32 ∧ td'.envVer = lkTcEnvVerTag envRaw ed.ver ∧
          ∃ rE, LiveExprIn H' r rE)) m := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hConj : v2ObsEnvConj Γc :=
    v2ObsEnvAll_to_conj (sfV2IndCanonPreEnv_postMono L1Mod L2PlainMod semL2Plain ro hSemM)
      (sfV2IndCanonPreEnv_all L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA)
  have hSafe := (v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128).2.2.2.2.2.1
  have hSound := (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).2.1
  have h1 : v2Call1 Γc "lk_v2_ind_tc_infer" [i64, i64] i64 (st, e, ())
      (fun r m' => ∃ tmpErr' H' ext' td',
        v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td' lctxN rest F m' ∧
        (r = 0#64 → tmpErr' ≠ 0#32) ∧ (r ≠ 0#64 → tmpErr' = 0#32 ∧ ∃ rE, LiveExprIn H' r rE)) m :=
    v2Obs_call1_of_has hSafe ⟨envRaw, stRaw, lh, ln, tmpErr, H, ext, ed, td, lctxN, rest, eE, F,
      hPre, he, heR, fun r te' H' ext' td' m' hP h0 hNe => ⟨te', H', ext', td', hP, h0, hNe⟩⟩
  have hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB := hB128
  have hExit : v2Mr128CacheExitBridge rt pool := v2Mr128CacheExitBridge_holds rt pool
  have hMemI : "lk_tc_infer" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
    List.mem_map.mpr ⟨lk_tc_infer, v2Obs_fb2_mem_core_fns (by
      dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
        List.mem_cons_of_mem)), rfl⟩
  have h2 : v2Call1 Γc "lk_v2_ind_tc_infer" [i64, i64] i64 (st, e, ())
      (fun r m' => r ≠ 0#64 → ∃ Rv,
        (cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed.ver) ⋆ Rv) m') m :=
    ⟨_, hSound (st, e, ()) m _ _ (ws02_tcExprWrap_ver_core deps api hL2Sub ro hL1Le hB128 hPre
      fun tcRaw tcCap H1 td1 m1 htcNe htc8Ne hcap120 htcFit hextNone hEnv1 hTc1 hVer1 hAr1 hNg1
        hLctx1 hle01 hInv1 hSp1 hFr1 hm1 => by
      obtain ⟨lkenv, cfg, rawBase, extInv, htc, hst, hrt, hpl, henv, hvr, hhk, hM, hRenv, hlk, hPin,
        hInvC, _, hInfer, _, _, _⟩ :=
        ws02_plainTc5_5entries_Γ1b api ro hB hPre.1 htc8Ne (by decide)
          hEnv1 hTc1 hVer1 hAr1 hNg1 hLctx1 hInv1 hSp1 hm1
      have he1 : LiveExprIn H1 e eE := liveExprIn_mono_on hle01 (heapClosed_reach H _) heR he
      have heR1 : HeapReach H1 (fun q => 0 < bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest) q) e :=
        heapReach_mono_leOn_sub (heapClosed_reach H _) hle01
          (fun _ hq => TwoZoneReach.root hq) e heR
      refine ⟨_, ws02_tc5_l2_le_canon deps hL2Sub ro hL1Le hMemI (by decide) _ _ _ _ _
        (hInfer he1 heR1 fun r Hc' m2 hStep hInvC' _ => by
          obtain ⟨H2, ext2, lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
            de1', de2', dnm', hooks', nms', td2, _, hPres12, _, hEnv2, hTc2, _, _, hInv2, hSp2,
            hFr2, hm2⟩ :=
            hExit hPre.1 htcNe htc8Ne (by decide) hEnv1 hTc1 hVer1 hAr1 hNg1 hLctx1 hInv1 hSp1
              htc hst hrt hpl henv hvr hhk hM hRenv hlk hPin hInvC hStep hInvC'
          have hExtTc : ext2 tcRaw = some tcCap :=
            (hPres12.1.2 tcRaw tcCap tcCap (Or.inl rfl)
              ⟨AllocMap.insert_self ext tcRaw tcCap, htcNe, Nat.le_refl _, by omega, htcFit⟩).1
          have hVer2 : td2.envVer = lkTcEnvVerTag envRaw ed.ver :=
            ws02_envVer_of_invC' hst henv hvr hInvC' (by fperm hm2)
          exact ⟨lh', ln', lp', lps', rd', mrd', fuel', de1', de2', dnm', hooks', nms',
            ds', er', err', pad', H2, ext2, td2, hExtTc, hVer2, hEnv2, hTc2, hInv2, hSp2, hFr2,
            hm2⟩),
        fun _ _ h => h⟩), fun _ _ h => h⟩
  refine v2Call1_mono (v2Obs_call1_conj hConj h1 h2) fun r m' ⟨⟨te', H', ext', td', hP, h0, hNe⟩,
      hV⟩ =>
    ⟨te', H', ext', td', hP, h0, fun hr => by
      obtain ⟨hte0, rE, hrE⟩ := hNe hr
      obtain ⟨Rv, hRv⟩ := hV hr
      have hTdM : ∃ Rt, (cell64 (stRaw + 208#64) td'.envVer ⋆ Rt) m' :=
        ⟨_, by have hm' := hP.2.2.2.2.2.2.2.2.2
               unfold v2IndTcSliceMem LkDecodeTcStateData.mem at hm'; fperm hm'⟩
      obtain ⟨_, hTdM⟩ := hTdM
      exact ⟨hte0, ws02_cell64_eq hTdM hRv, rE, hrE⟩⟩

/-- Compiled `lk_v2_ind_tc_check` on `sfV2IndCanonPreEnv` upgraded with
`r ≠ 0#64 → td'.envVer = lkTcEnvVerTag envRaw envData.ver`! -/
theorem v2ObsWire_tcCheck_ver_of_canon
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
    {st rt pool envRaw stRaw lh ln e lp : BitVec 64} {tmpErr : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {eE : LkExpr} {lps : List LkName}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m)
    (he : LiveExprIn H e eE)
    (heR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e)
    (hl : LiveLpsIn H lp lps)
    (hlR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) lp) :
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_tc_check" [i64, i64, i64] i64 (st, e, lp, ())
      (fun r m' => ∃ tmpErr' H' ext' td',
        v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td' lctxN rest F m' ∧
        (r = 0#64 → tmpErr' ≠ 0#32) ∧
        (r ≠ 0#64 → tmpErr' = 0#32 ∧ td'.envVer = lkTcEnvVerTag envRaw ed.ver ∧
          ∃ rE, LiveExprIn H' r rE)) m := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hConj : v2ObsEnvConj Γc :=
    v2ObsEnvAll_to_conj (sfV2IndCanonPreEnv_postMono L1Mod L2PlainMod semL2Plain ro hSemM)
      (sfV2IndCanonPreEnv_all L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA)
  have hSafe := (v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128).2.2.2.2.2.2.1
  have hSound := (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).2.2.1
  have h1 : v2Call1 Γc "lk_v2_ind_tc_check" [i64, i64, i64] i64 (st, e, lp, ())
      (fun r m' => ∃ tmpErr' H' ext' td',
        v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td' lctxN rest F m' ∧
        (r = 0#64 → tmpErr' ≠ 0#32) ∧ (r ≠ 0#64 → tmpErr' = 0#32 ∧ ∃ rE, LiveExprIn H' r rE)) m :=
    v2Obs_call1_of_has hSafe ⟨envRaw, stRaw, lh, ln, tmpErr, H, ext, ed, td, lctxN, rest, eE, lps,
      F, hPre, he, heR, hl, hlR, fun r te' H' ext' td' m' hP h0 hNe => ⟨te', H', ext', td', hP, h0,
        hNe⟩⟩
  have hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB := hB128
  have hExit : v2Mr128CacheExitBridge rt pool := v2Mr128CacheExitBridge_holds rt pool
  have hMemC : "lk_tc_check" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
    List.mem_map.mpr ⟨lk_tc_check, v2Obs_fb2_mem_core_fns (by
      dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
        List.mem_cons_of_mem)), rfl⟩
  have h2 : v2Call1 Γc "lk_v2_ind_tc_check" [i64, i64, i64] i64 (st, e, lp, ())
      (fun r m' => r ≠ 0#64 → ∃ Rv,
        (cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed.ver) ⋆ Rv) m') m :=
    ⟨_, hSound (st, e, lp, ()) m _ _ (ws02_tcExprWrap_ver_core deps api hL2Sub ro hL1Le hB128 hPre
      fun tcRaw tcCap H1 td1 m1 htcNe htc8Ne hcap120 htcFit hextNone hEnv1 hTc1 hVer1 hAr1 hNg1
        hLctx1 hle01 hInv1 hSp1 hFr1 hm1 => by
      obtain ⟨lkenv, cfg, rawBase, extInv, htc, hst, hrt, hpl, henv, hvr, hhk, hM, hRenv, hlk, hPin,
        hInvC, _, _, hCheck, _, _⟩ :=
        ws02_plainTc5_5entries_Γ1b api ro hB hPre.1 htc8Ne (by decide)
          hEnv1 hTc1 hVer1 hAr1 hNg1 hLctx1 hInv1 hSp1 hm1
      have he1 : LiveExprIn H1 e eE := liveExprIn_mono_on hle01 (heapClosed_reach H _) heR he
      have heR1 : HeapReach H1 (fun q => 0 < bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest) q) e :=
        heapReach_mono_leOn_sub (heapClosed_reach H _) hle01
          (fun _ hq => TwoZoneReach.root hq) e heR
      have hl1 : LiveLpsIn H1 lp lps := liveLpsIn_mono_on hle01 (heapClosed_reach H _) hlR hl
      have hlR1 : HeapReach H1 (fun q => 0 < bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest) q) lp :=
        heapReach_mono_leOn_sub (heapClosed_reach H _) hle01 (fun _ hq => TwoZoneReach.root hq) lp
          hlR
      refine ⟨_, ws02_tc5_l2_le_canon deps hL2Sub ro hL1Le hMemC (by decide) _ _ _ _ _
        (hCheck he1 heR1 hl1 hlR1 fun r Hc' m2 hStep hInvC' _ => by
          obtain ⟨H2, ext2, lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
            de1', de2', dnm', hooks', nms', td2, _, hPres12, _, hEnv2, hTc2, _, _, hInv2, hSp2,
            hFr2, hm2⟩ :=
            hExit hPre.1 htcNe htc8Ne (by decide) hEnv1 hTc1 hVer1 hAr1 hNg1 hLctx1 hInv1 hSp1
              htc hst hrt hpl henv hvr hhk hM hRenv hlk hPin hInvC hStep hInvC'
          have hExtTc : ext2 tcRaw = some tcCap :=
            (hPres12.1.2 tcRaw tcCap tcCap (Or.inl rfl)
              ⟨AllocMap.insert_self ext tcRaw tcCap, htcNe, Nat.le_refl _, by omega, htcFit⟩).1
          have hVer2 : td2.envVer = lkTcEnvVerTag envRaw ed.ver :=
            ws02_envVer_of_invC' hst henv hvr hInvC' (by fperm hm2)
          exact ⟨lh', ln', lp', lps', rd', mrd', fuel', de1', de2', dnm', hooks', nms',
            ds', er', err', pad', H2, ext2, td2, hExtTc, hVer2, hEnv2, hTc2, hInv2, hSp2, hFr2,
            hm2⟩),
        fun _ _ h => h⟩), fun _ _ h => h⟩
  refine v2Call1_mono (v2Obs_call1_conj hConj h1 h2) fun r m' ⟨⟨te', H', ext', td', hP, h0, hNe⟩,
      hV⟩ =>
    ⟨te', H', ext', td', hP, h0, fun hr => by
      obtain ⟨hte0, rE, hrE⟩ := hNe hr
      obtain ⟨Rv, hRv⟩ := hV hr
      have hTdM : ∃ Rt, (cell64 (stRaw + 208#64) td'.envVer ⋆ Rt) m' :=
        ⟨_, by have hm' := hP.2.2.2.2.2.2.2.2.2
               unfold v2IndTcSliceMem LkDecodeTcStateData.mem at hm'; fperm hm'⟩
      obtain ⟨_, hTdM⟩ := hTdM
      exact ⟨hte0, ws02_cell64_eq hTdM hRv, rE, hrE⟩⟩

/-- Compiled `lk_v2_ind_tc_is_def_eq` on `sfV2IndCanonPreEnv` upgraded with
`res = 1#32 → td'.envVer = lkTcEnvVerTag envRaw envData.ver`! -/
theorem v2ObsWire_tcIsDefEq_ver_of_canon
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
    {st rt pool envRaw stRaw lh ln t s : BitVec 64} {tmpErr : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {tE sE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m)
    (ht : LiveExprIn H t tE)
    (htR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) t)
    (hs : LiveExprIn H s sE)
    (hsR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) s) :
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_tc_is_def_eq" [i64, i64, i64] i32 (st, t, s, ())
      (fun res m' => ∃ tmpErr' H' ext' td',
        v2IndTcPost st rt pool envRaw stRaw lh ln 0#64 tmpErr' H H' ext ext' ed td' lctxN
          rest F m' ∧
        (res = 0#32 ∨ res = 1#32) ∧
        (res = 1#32 → td'.envVer = lkTcEnvVerTag envRaw ed.ver)) m := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hConj : v2ObsEnvConj Γc :=
    v2ObsEnvAll_to_conj (sfV2IndCanonPreEnv_postMono L1Mod L2PlainMod semL2Plain ro hSemM)
      (sfV2IndCanonPreEnv_all L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA)
  have hSafeAll := v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128
  have hSafe := hSafeAll.2.2.2.2.2.2.2.2.1
  have h1 : v2Call1 Γc "lk_v2_ind_tc_is_def_eq" [i64, i64, i64] i32 (st, t, s, ())
      (fun res m' => ∃ tmpErr' H' ext' td',
        v2IndTcPost st rt pool envRaw stRaw lh ln 0#64 tmpErr' H H' ext ext' ed td' lctxN
          rest F m' ∧
        (res = 0#32 ∨ res = 1#32)) m :=
    v2Obs_call1_of_has hSafe ⟨envRaw, stRaw, lh, ln, tmpErr, H, ext, ed, td, lctxN, rest, tE, sE,
      F, hPre, ht, htR, hs, hsR, fun res te' H' ext' td' m' hP hB0 => ⟨te', H', ext', td', hP, hB0⟩⟩
  have hSoundDeq : Γc.Has "lk_v2_ind_tc_is_def_eq" (v2IndTcIsDefEqSpec Γc) := by
    let Γ2 := sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro
    let p16 := lkSfV2SyncSrc_fns ++ [lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str,
      lk_v2_ind_mk_short_name, lk_v2_ind_name_in_list, lk_v2_ind_check_dup_lparams,
      lk_v2_ind_check_no_mvar_fvar, lk_v2_ind_mk_app_n, lk_v2_ind_has_occ,
      lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer, lk_v2_ind_tc_check, lk_v2_ind_tc_ensure_sort]
    let suf17 := [lk_v2_ind_mk_local_for, lk_v2_ind_is_valid_app, lk_v2_ind_check_positivity,
      lk_v2_ind_is_rec_arg] ++ lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++
      [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]
    have hSp : sfV2IndPreFns = p16 ++ lk_v2_ind_tc_is_def_eq :: suf17 := by
      dsimp only [sfV2IndPreFns, p16, suf17, lkSfV2IndHelperSrc_fns]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    intro xs mx Qx Xx hS
    have hx2 : EnvXFree Γ2 := by unfold Γ2 sfCanonΓ2Plain; exact extendSemEnv_xFree _ _ _
    unfold Γc sfV2IndCanonPreEnv sfV2IndPreEnv; rw [hSp]
    rw [foldFnEnv_append ro sfBotCodeSpec hx2 p16 (lk_v2_ind_tc_is_def_eq :: suf17)]
    have hEq1 : foldFnEnv ro sfBotCodeSpec (foldFnEnv ro sfBotCodeSpec Γ2 p16)
        (lk_v2_ind_tc_is_def_eq :: suf17) =
        foldFnEnv ro sfBotCodeSpec
          (extendFnEnv ro sfBotCodeSpec (foldFnEnv ro sfBotCodeSpec Γ2 p16) lk_v2_ind_tc_is_def_eq)
          suf17 := rfl
    rw [hEq1]
    have hNotSuf : "lk_v2_ind_tc_is_def_eq" ∉ suf17.map Fn.name := by decide
    rw [foldFnEnv_eq_of_not_mem hNotSuf]
    dsimp only [extendFnEnv, lk_v2_ind_tc_is_def_eq]
    rw [ite_eq_left rfl]
    have hSub : v2EnvSub (foldFnEnv ro sfBotCodeSpec Γ2 p16)
        (foldFnEnv ro sfBotCodeSpec Γ2 p16) := v2EnvSub_refl _
    have hRestr : v2IndTcIsDefEqSpec (foldFnEnv ro sfBotCodeSpec Γ2 p16) xs mx Qx Xx := by
      have hBack : ∀ f as bs xs' m' Q' X',
          f ∈ ["lk_sf_v2_alloc_tc", "lk_tc_is_def_eq", "lk_sf_v2_free_tc",
               "lk_sf_v2_tc_err_to_ad_err"] →
          Γc f as bs xs' m' Q' X' →
          foldFnEnv ro sfBotCodeSpec Γ2 p16 f as bs xs' m' Q' X' := by
        intro f as bs xs' m' Q' X' hf h'
        have hNotTail : f ∉ (lk_v2_ind_tc_is_def_eq :: suf17).map Fn.name := by
          rcases List.mem_cons.mp hf with rfl | hf1
          · decide
          · rcases List.mem_cons.mp hf1 with rfl | hf2
            · decide
            · rcases List.mem_cons.mp hf2 with rfl | hf3
              · decide
              · rcases List.mem_singleton.mp hf3 with rfl; decide
        unfold Γc sfV2IndCanonPreEnv sfV2IndPreEnv at h'
        rw [hSp, foldFnEnv_append ro sfBotCodeSpec hx2 p16 (lk_v2_ind_tc_is_def_eq :: suf17)] at h'
        rw [foldFnEnv_eq_of_not_mem hNotTail] at h'; exact h'
      rcases xs with ⟨st', t', s', ⟨⟩⟩
      dsimp only [v2IndTcIsDefEqSpec] at hS ⊢
      obtain ⟨v0, F0, hm0, h0⟩ := hS
      refine ⟨v0, F0, hm0, fun m0 hm0' => ?_⟩
      obtain ⟨e0, Fe0, hme0, Q1, hQ1, hk1⟩ := h0 m0 hm0'
      refine ⟨e0, Fe0, hme0, Q1, hBack _ _ _ _ _ _ _ (by simp) hQ1, fun tc m1 hq1 => ?_⟩
      rcases tc with ⟨tc, ⟨⟩⟩
      have h1 := hk1 (tc, ()) m1 hq1
      dsimp only at h1 ⊢
      by_cases htc : tc = 0#64
      · rw [ite_eq_left htc] at h1 ⊢; exact h1
      · rw [ite_eq_right htc] at h1 ⊢
        obtain ⟨Q2, hQ2, hk2⟩ := h1
        refine ⟨Q2, hBack _ _ _ _ _ _ _ (by simp) hQ2, fun r m2 hq2 => ?_⟩
        rcases r with ⟨r, ⟨⟩⟩
        obtain ⟨te, Fte, hmte, Q3, hQ3, hk3⟩ := hk2 (r, ()) m2 hq2
        refine ⟨te, Fte, hmte, Q3, hBack _ _ _ _ _ _ _ (by simp) hQ3, fun _ m3 hq3 => ?_⟩
        have h3 := hk3 () m3 hq3
        dsimp only at h3 ⊢
        by_cases hfl : r = 2#32 ∨ te ≠ 0#32
        · rw [ite_eq_left hfl] at h3 ⊢
          by_cases hte : te ≠ 0#32
          · rw [ite_eq_left hte] at h3 ⊢
            obtain ⟨Q4, hQ4, hk4⟩ := h3
            exact ⟨Q4, hBack _ _ _ _ _ _ _ (by simp) hQ4, hk4⟩
          · rw [ite_eq_right hte] at h3 ⊢; exact h3
        · rw [ite_eq_right hfl] at h3 ⊢; exact h3
    exact ⟨rfl, rfl, func_wp_to_wpRoInd
      (UnivV2SimpleIndSoundHelpers.lk_v2_ind_tc_is_def_eq_wp hSub xs mx Qx _ hRestr)⟩
  have hAlloc := v2Obs_canon_has_allocTc_clean deps api hL2Sub ro hL1Le hB128
  have hAf := v2Obs_canon_has_alloc_free_err_dec deps api hL2Sub ro hL1Le hB128
  have hFree := hAf.2.1; have hErrMap := hAf.2.2.1
  have hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB := hB128
  have hExit : v2Mr128CacheExitBridge rt pool := v2Mr128CacheExitBridge_holds rt pool
  have hMemD : "lk_tc_is_def_eq" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
    List.mem_map.mpr ⟨lk_tc_is_def_eq, v2Obs_fb2_mem_core_fns (by
      dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
        List.mem_cons_of_mem)), rfl⟩
  have h2 : v2Call1 Γc "lk_v2_ind_tc_is_def_eq" [i64, i64, i64] i32 (st, t, s, ())
      (fun res m' => res = 1#32 → ∃ Rv,
        (cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed.ver) ⋆ Rv) m') m := by
    refine ⟨_, hSoundDeq (st, t, s, ()) m _ _ ?_, fun _ _ h => h⟩
    dsimp only [v2IndTcIsDefEqSpec]
    have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨tmpErr, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0,
      fun m0 hm0' => ?_⟩
    refine ⟨envRaw, _, by fperm hm0', ?_⟩
    have hPre0 : v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H ext ed td lctxN rest F m0 :=
      ws02_tcPre_set0 hPre (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm0')
    refine ⟨_, ws02_allocTc_ver_step hAlloc hPre0
      (fun mO hmO => by
        dsimp only; rw [ite_eq_left rfl]; exact ⟨0#32, _, hmO, fun _ _ h => absurd h (by decide)⟩)
      (fun tcRaw tcCap H1 td1 m1 htcNe htc8Ne hcap120 htcFit hextNone hEnv1 hTc1 hVer1 hAr1 hNg1
        hLctx1 hle01 hInv1 hSp1 hFr1 hm1 => ?_), fun _ _ h => h⟩
    dsimp only; rw [ite_eq_right htcNe]
    obtain ⟨lkenv, cfg, rawBase, extInv, htc, hst, hrt, hpl, henv, hvr, hhk, hM, hRenv, hlk, hPin,
      hInvC, _, _, _, _, hDeq⟩ :=
      ws02_plainTc5_5entries_Γ1b api ro hB hPre.1 htc8Ne (by decide)
        hEnv1 hTc1 hVer1 hAr1 hNg1 hLctx1 hInv1 hSp1 hm1
    have ht1 : LiveExprIn H1 t tE := liveExprIn_mono_on hle01 (heapClosed_reach H _) htR ht
    have htR1 : HeapReach H1 (fun q => 0 < bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest) q) t :=
      heapReach_mono_leOn_sub (heapClosed_reach H _) hle01 (fun _ hq => TwoZoneReach.root hq) t htR
    have hs1 : LiveExprIn H1 s sE := liveExprIn_mono_on hle01 (heapClosed_reach H _) hsR hs
    have hsR1 : HeapReach H1 (fun q => 0 < bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest) q) s :=
      heapReach_mono_leOn_sub (heapClosed_reach H _) hle01 (fun _ hq => TwoZoneReach.root hq) s hsR
    refine ⟨_, ws02_tc5_l2_le_canon deps hL2Sub ro hL1Le hMemD (by decide) _ _ _ _ _
      (hDeq ht1 htR1 hs1 hsR1 fun res Hc' m2 hStep hInvC' => by
        obtain ⟨H2, ext2, lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
          de1', de2', dnm', hooks', nms', td2, _, hPres12, _, hEnv2, hTc2, _, _, hInv2, hSp2,
          hFr2, hm2⟩ :=
          hExit (r := 0#64) hPre.1 htcNe htc8Ne (by decide) hEnv1 hTc1 hVer1 hAr1 hNg1 hLctx1
            hInv1 hSp1 htc hst hrt hpl henv hvr hhk hM hRenv hlk hPin hInvC hStep
            (by simpa using hInvC')
        have hExtTc : ext2 tcRaw = some tcCap :=
          (hPres12.1.2 tcRaw tcCap tcCap (Or.inl rfl)
            ⟨AllocMap.insert_self ext tcRaw tcCap, htcNe, Nat.le_refl _, by omega, htcFit⟩).1
        have hVer2 : td2.envVer = lkTcEnvVerTag envRaw ed.ver :=
          ws02_envVer_of_invC'_zero hst henv hvr hInvC' (by fperm hm2)
        refine ⟨err', _, by unfold sfTcMem sfKernelDiagMem at hm2; fperm hm2, ?_⟩
        have hFr2' : LkExtFramed ext2
            (sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
               de1' de2' dnm' hooks' nms' ⋆ cell64 stRaw rt ⋆
             cell64 (stRaw + 208#64) td2.envVer ⋆ region (tcRaw + 120#64) (tcCap - 120) ⋆
             (cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
              TypeChecker.LocalCtxProofs.lkNameGenMem (stRaw + 24#64) td2.ngPfx td2.ngIdx ⋆
              td2.c0.mem (H2, ext2) (stRaw + 40#64) ⋆ td2.c1.mem (H2, ext2) (stRaw + 64#64) ⋆
              td2.c2.mem (H2, ext2) (stRaw + 88#64) ⋆ td2.c3.mem (H2, ext2) (stRaw + 112#64) ⋆
              td2.c4.mem (H2, ext2) (stRaw + 136#64) ⋆ td2.s0.mem (H2, ext2) (stRaw + 160#64) ⋆
              td2.s1.mem (H2, ext2) (stRaw + 184#64) ⋆ ed.mem (H2, ext2) envRaw ⋆
              v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) := fun q c hq mx hmx =>
          hFr2 q c hq mx (by unfold LkDecodeTcStateData.mem; fperm hmx)
        have hFrRem2 : LkExtFramed (AllocMap.erase ext2 tcRaw)
            (cell64 stRaw rt ⋆ cell64 (stRaw + 208#64) td2.envVer ⋆
             (cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
              TypeChecker.LocalCtxProofs.lkNameGenMem (stRaw + 24#64) td2.ngPfx td2.ngIdx ⋆
              td2.c0.mem (H2, ext2) (stRaw + 40#64) ⋆ td2.c1.mem (H2, ext2) (stRaw + 64#64) ⋆
              td2.c2.mem (H2, ext2) (stRaw + 88#64) ⋆ td2.c3.mem (H2, ext2) (stRaw + 112#64) ⋆
              td2.c4.mem (H2, ext2) (stRaw + 136#64) ⋆ td2.s0.mem (H2, ext2) (stRaw + 160#64) ⋆
              td2.s1.mem (H2, ext2) (stRaw + 184#64) ⋆ ed.mem (H2, ext2) envRaw ⋆
              v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) := by
          have hD := ws02_disj_of_sep_tcMem hEnv2 hTc2 (by fperm hm2)
          have hBase := ws02_extFr_erase_of_split (H2 := H2) (rt := rt) (pool := pool) hSp2
            (fun _ _ _ hq => by subst hq; exact hD) ⟨tcCap, hExtTc⟩
          exact fun q c hq mx hmx => hBase q c hq mx (by unfold LkDecodeTcStateData.mem; fperm hmx)
        refine ⟨_, ws02_freeTc_cell64_step hFree htcNe hcap120 htcFit hExtTc hInv2 hFr2' hFrRem2
          (by unfold LkDecodeTcStateData.mem at hm2; fperm hm2) fun _ m3 _ hm3 => ?_,
          fun _ _ h => h⟩
        by_cases hfail : res = 2#32 ∨ err' ≠ 0#32
        · rw [ite_eq_left hfail]
          have hm3c : (cell (t := i32) (st + 164#64) 0#32 ⋆ (fun _ => True)) m3 :=
            sep_mono_r (fun _ _ => trivial) (by unfold v2IndTcOuterMem at hm3; fperm hm3)
          by_cases he : err' ≠ 0#32
          · rw [ite_eq_left he]
            exact v2Obs_call1_of_has hErrMap ⟨0#32, _, hm3c, fun _ _ h => absurd h (by decide)⟩
          · rw [ite_eq_right he]; exact ⟨0#32, _, hm3c, fun _ _ h => absurd h (by decide)⟩
        · rw [ite_eq_right hfail]
          intro _; exact ⟨_, by rw [← hVer2]; fperm hm3⟩), fun _ _ h => h⟩
  refine v2Call1_mono (v2Obs_call1_conj hConj h1 h2) fun res m' ⟨⟨te', H', ext', td', hP, hB0⟩,
      hV⟩ =>
    ⟨te', H', ext', td', hP, hB0, fun h1' => by
      obtain ⟨Rv, hRv⟩ := hV h1'
      have hTdM : ∃ Rt, (cell64 (stRaw + 208#64) td'.envVer ⋆ Rt) m' :=
        ⟨_, by have hm' := hP.2.2.2.2.2.2.2.2.2
               unfold v2IndTcSliceMem LkDecodeTcStateData.mem at hm'; fperm hm'⟩
      obtain ⟨_, hTdM⟩ := hTdM
      exact ws02_cell64_eq hTdM hRv⟩

/-- Exact read-only WP spec of `lk_v2_ind_check_no_mvar_fvar(e)` exposing structural
`structHasFVar = false`, `structHasExprMVar = false`, and `structHasLevelMVar = false` whenever
it returns `0#32`! -/
@[expose] def v2ObsWireNoMvarFvarSpec : Spec [i64] [i32] :=
  fun (e, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (eE : LkExpr),
      LkLiveHeapInv rt H m ∧ LiveExprIn H e eE ∧
      ∀ rc : BitVec 32,
        (rc = 0#32 → eE.structHasFVar = false ∧ eE.structHasExprMVar = false ∧
          eE.structHasLevelMVar = false) →
        (rc = 0#32 ∨ rc = 13#32) → Q (rc, ()) m

/-- Compiled `lk_v2_ind_check_no_mvar_fvar` on `sfV2IndCanonPreEnv` exposing no-fvar/no-mvar
data flags on `rc = 0#32` (`0` semantic hypotheses!). -/
theorem v2ObsWire_checkNoMvarFvar_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_check_no_mvar_fvar"
      v2ObsWireNoMvarFvarSpec := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hL12 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hScal := hL12.1.2.2.1
  have hMvar := hL12.2.1.2.2.2.2.2.2.1
  have hFvar := hL12.2.1.2.2.2.2.2.2.2.1
  let Γ2 := sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro
  let p9 := lkSfV2SyncSrc_fns ++ [lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str,
    lk_v2_ind_mk_short_name, lk_v2_ind_name_in_list, lk_v2_ind_check_dup_lparams]
  let suf10 := [lk_v2_ind_mk_app_n, lk_v2_ind_has_occ, lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer,
    lk_v2_ind_tc_check, lk_v2_ind_tc_ensure_sort, lk_v2_ind_tc_is_def_eq, lk_v2_ind_mk_local_for,
    lk_v2_ind_is_valid_app, lk_v2_ind_check_positivity, lk_v2_ind_is_rec_arg] ++
    lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++ [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]
  have hSp : sfV2IndPreFns = p9 ++ lk_v2_ind_check_no_mvar_fvar :: suf10 := by
    dsimp only [sfV2IndPreFns, p9, suf10, lkSfV2IndHelperSrc_fns]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hx2 : EnvXFree Γ2 := by unfold Γ2 sfCanonΓ2Plain; exact extendSemEnv_xFree _ _ _
  have hBack : ∀ f as bs xs' m' Q' X',
      f ∈ ["lk_is_scalar", "lk_expr_has_mvar", "lk_expr_has_fvar"] →
      Γc f as bs xs' m' Q' X' →
      foldFnEnv ro sfBotCodeSpec Γ2 p9 f as bs xs' m' Q' X' := by
    intro f as bs xs' m' Q' X' hf h'
    have hNotTail : f ∉ (lk_v2_ind_check_no_mvar_fvar :: suf10).map Fn.name := by
      rcases List.mem_cons.mp hf with rfl | hf1
      · decide
      · rcases List.mem_cons.mp hf1 with rfl | hf2
        · decide
        · rcases List.mem_singleton.mp hf2 with rfl; decide
    unfold Γc sfV2IndCanonPreEnv sfV2IndPreEnv at h'
    rw [hSp, foldFnEnv_append ro sfBotCodeSpec hx2 p9 (lk_v2_ind_check_no_mvar_fvar :: suf10)] at h'
    rw [foldFnEnv_eq_of_not_mem hNotTail] at h'; exact h'
  rintro ⟨e, ⟨⟩⟩ m Q X ⟨rt, H, eE, hinv, he, hQ⟩
  unfold sfV2IndCanonPreEnv sfV2IndPreEnv
  rw [hSp, foldFnEnv_append ro sfBotCodeSpec hx2 p9 (lk_v2_ind_check_no_mvar_fvar :: suf10)]
  change foldFnEnv ro sfBotCodeSpec (extendFnEnv ro sfBotCodeSpec
      (foldFnEnv ro sfBotCodeSpec Γ2 p9) lk_v2_ind_check_no_mvar_fvar) suf10
    "lk_v2_ind_check_no_mvar_fvar" [i64] [i32] (e, ()) m Q X
  rw [foldFnEnv_eq_of_not_mem (by decide)]
  dsimp only [extendFnEnv, lk_v2_ind_check_no_mvar_fvar]
  rw [ite_eq_left rfl]
  refine ⟨rfl, rfl, func_wp_to_wpRoInd
    (UnivV2SimpleIndSoundBase.lk_v2_ind_check_no_mvar_fvar_wp (v2EnvSub_refl _)
      (e, ()) m Q _ ?_)⟩
  have hc := v2Obs_liveExpr_ctor_s1 he
  obtain ⟨hdrD, RD, hmData⟩ := v2_liveExpr_objDataAt hinv he
  have hInvD := lkExpr_data_invariant eE (liveExprIn_bvarBounded he)
  dsimp only [v2IndCheckNoMVarFVarSpec]
  rw [ite_eq_right hc.1]
  refine ⟨fun scV m1 => scV.1 = 0#32 ∧ m1 = m,
    hBack "lk_is_scalar" _ _ _ _ _ _ (by simp) (hScal (e, ()) m _ _
      (by dsimp only [lkIsScalarSpec]; rw [hc.2.1]; exact ⟨rfl, rfl⟩)), ?_⟩
  rintro ⟨scV, ⟨⟩⟩ m1 ⟨rfl, hm1⟩; cases hm1
  rw [ite_eq_right (by decide)]
  let w : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes (LeanObjHdr.bytesRep.toBytes hdrD))
  have hwEq : LeanObjHdr.bytesRep.atPtr e hdrD = cell64 e w := by
    funext mx
    show bytes e (LeanObjHdr.bytesRep.toBytes hdrD) mx =
      bytes e (Int.toBytes 8 w.toInt) mx
    rw [toBytes_ofInt_ofBytes 64 8 rfl (LeanObjHdr.bytesRep.toBytes_length hdrD)]
  refine ⟨w, _, by rw [← hwEq]; fperm hmData, ?_⟩
  dsimp only
  by_cases hBad1 : (w >>> 56).setWidth 32 = 2#32 ∨ (w >>> 56).setWidth 32 = 1#32 ∨
      (11#32 : BitVec 32).ult ((w >>> 56).setWidth 32) = true
  · rw [ite_eq_left hBad1]; exact hQ 13#32 (fun h => absurd h (by decide)) (Or.inr rfl)
  · rw [ite_eq_right hBad1]
    by_cases hBad2 : (((w >>> 32) &&& 0xFFFF#64).ult
        (16#64 + (((w >>> 48) &&& 255#64) <<< 3))) = true
    · rw [ite_eq_left hBad2]; exact hQ 13#32 (fun h => absurd h (by decide)) (Or.inr rfl)
    · rw [ite_eq_right hBad2]
      refine ⟨fun hm m2 => hm.1 = (if lkDataHasExprMVar eE.data || lkDataHasLevelMVar eE.data
            then 1#32 else 0#32) ∧ m2 = m,
        hBack "lk_expr_has_mvar" _ _ _ _ _ _ (by simp) (hMvar (e, ()) m _ _
          ⟨hdrD, eE.data, RD, hmData, rfl, rfl⟩), ?_⟩
      rintro ⟨hmV, ⟨⟩⟩ m2 ⟨rfl, hm2⟩; cases hm2
      by_cases hmv : (lkDataHasExprMVar eE.data || lkDataHasLevelMVar eE.data) = true
      · rw [hmv, ite_eq_left (by decide)]
        exact hQ 13#32 (fun h => absurd h (by decide)) (Or.inr rfl)
      · have hmvF : (lkDataHasExprMVar eE.data || lkDataHasLevelMVar eE.data) = false :=
          Bool.eq_false_iff.mpr hmv
        rw [hmvF, ite_eq_right (by decide)]
        refine ⟨fun hf m3 => hf.1 = (if lkDataHasFVar eE.data then 1#32 else 0#32) ∧ m3 = m,
          hBack "lk_expr_has_fvar" _ _ _ _ _ _ (by simp) (hFvar (e, ()) m _ _
            ⟨hdrD, eE.data, RD, hmData, rfl, rfl⟩), ?_⟩
        rintro ⟨hfV, ⟨⟩⟩ m3 ⟨rfl, hm3⟩; cases hm3
        by_cases hfv : lkDataHasFVar eE.data = true
        · rw [hfv, ite_eq_left (by decide)]
          exact hQ 13#32 (fun h => absurd h (by decide)) (Or.inr rfl)
        · have hfvF : lkDataHasFVar eE.data = false := Bool.eq_false_iff.mpr hfv
          rw [hfvF, ite_eq_right (by decide)]
          have hMvBoth := Bool.or_eq_false_iff.mp hmvF
          exact hQ 0#32 (fun _ => ⟨hInvD.2.1 ▸ hfvF, hInvD.2.2.1 ▸ hMvBoth.1,
            hInvD.2.2.2.1 ▸ hMvBoth.2⟩) (Or.inl rfl)

/-- Exact `lk_ngen_init_kernel_fresh(rt, ng)` spec fixing `pfxNm = lkKernelFreshName`. -/
@[expose] def v2ObsWireNgenInitKfSpec : Spec [i64, i64] [i32] :=
  fun (rt, ng, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext (region ng 16 ⋆ F) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ region ng 16 ⋆ F) m ∧
      (∀ (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' R →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ region ng 16 ⋆ F) m' →
        Q (0#32, ()) m') ∧
      (∀ (pfx : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        H ⊆_heap H' → v2HeapInv H' (rcAdd1 R pfx) → LiveNameIn H' pfx lkKernelFreshName →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ sfNameGenMem ng pfx 0#64 ⋆ F) m' →
        Q (1#32, ()) m')

/-- Compiled `lk_ngen_init_kernel_fresh` on `sfV2IndCanonPreEnv` proving exact
`LiveNameIn H' pfx lkKernelFreshName` (`0` semantic hypotheses!). -/
theorem v2ObsWire_ngenInit_kf_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_ngen_init_kernel_fresh"
      v2ObsWireNgenInitKfSpec := by
  have hL1 : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ngen_init_kernel_fresh"
      v2ObsWireNgenInitKfSpec := by
    have hnd := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
    rintro ⟨rt, ng, ⟨⟩⟩ m Q X ⟨H, ext, R, F, hInv, hFr, hm, hQ0, hQ1⟩
    refine sfCanonΓL1_has_ngen_init_kernel_fresh_ext ro hnd (rt, ng, ()) m Q X ?_
    obtain ⟨mTZ, mRF, hu, hd, hTZ, hRF⟩ := sep_iff.mp (by fperm hm :
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (region ng 16 ⋆ F)) m)
    obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ :=
      lkTwoZoneExt_unpack_mh (F := emp) (by rw [sep_emp]; exact hTZ)
    have hmAll : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ region ng 16 ⋆ (R0 ⋆ F)) m := by
      have h1 := sep_iff.mpr ⟨mTZ, mRF, hu, hd, hmU, hRF⟩; fperm h1
    have hNgToReg : ∀ {p0 n0 : BitVec 64} {mx : Mem 64},
        lkNameGenMem ng p0 n0 mx → region ng 16 mx := fun {p0 n0 mx} h => by
      unfold lkNameGenMem at h
      have h1 : (region ng 8 ⋆ region (ng + 8#64) 8) mx :=
        sep_mono (fun _ => cell_to_region) (sep_mono_r (fun _ => cell_to_region) h)
      rwa [region_merge_eq (n := 16) (by decide) (by decide)] at h1
    refine ⟨regs, live, rm, R0 ⋆ F, hmAll, fun m1 _ hm1 => ?_, fun s m1 hsRes => ?_⟩
    · obtain ⟨mA, mB, hu1, hd1, hA, hB⟩ := sep_iff.mp (by fperm hm1 :
        ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R0) ⋆ (lkNameGenMem ng 1#64 0#64 ⋆ F)) m1)
      have hTZ1 : LkTwoZoneExtInv rt H LkPersistMap.empty ext mA := by
        have := hKeep regs mA ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hA; rwa [sep_emp] at this
      have hB' : (region ng 16 ⋆ F) mB := sep_mono (fun _ h => hNgToReg h) hB
      exact hQ0 H m1 (LkHeapLeOn.refl _ H) hInv (by
        have h1 := sep_iff.mpr ⟨mA, mB, hu1, hd1, hTZ1, hB'⟩; fperm h1)
    · rcases hsRes with ⟨regs1, cap1, hgeom, hs0, hsAl, hsNs, h46, hcapEq, hsNone, hm1⟩
      have hcapLt : cap1 ≤ 2 ^ 64 := by rw [hcapEq]; decide
      let eoS : LkHeapObj :=
        { hdr := Env.ProofsDeclCtors.lkStrHdr, cap := cap1,
          pay := .string 14 14 13 lkKernelFreshBytes }
      have hwfS : eoS.pay.Wf eoS.hdr eoS.cap := by
        dsimp only [eoS, LkObjPayload.Wf, Env.ProofsDeclCtors.lkStrHdr, lkTagString,
          lkKernelFreshBytes]
        exact ⟨rfl, by decide, by decide, rfl, by omega, hcapLt⟩
      have hcsS : LkObjCsSzWf eoS := fun _ _ hp => by cases hp
      have hm1Pay : ((MultiHeapInv rt regs1 (AllocMap.insert live s cap1) ⋆
          lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
          LeanObjHdr.bytesRep.atPtr s eoS.hdr ⋆ eoS.pay.atPtr s cap1 ⋆ R0) ⋆
         (region ng 16 ⋆ F)) m1 := by
        dsimp only [eoS, LkObjPayload.atPtr]; fperm hm1
      obtain ⟨mA, mB, hu1, hd1, hA, hB⟩ := sep_iff.mp hm1Pay
      obtain ⟨hsHnone, hmTZ'⟩ := hIns s cap1 regs1 mA eoS.hdr eoS.pay hgeom hs0 hsAl hsNs
        (by dsimp only [eoS, Env.ProofsDeclCtors.lkStrHdr]; decide) hsNone hwfS rfl hA
      rw [sep_emp] at hmTZ'
      have hm1TZ : (LkTwoZoneExtInv rt (LkHeapMap.insert H s eoS) LkPersistMap.empty ext ⋆
          (region ng 16 ⋆ F)) m1 := sep_iff.mpr ⟨mA, mB, hu1, hd1, hmTZ', hB⟩
      have ⟨hle1, hInv1⟩ := v2HeapInv_insert_fresh_steal (R := R) (cs := []) hInv
        hs0 hsNs hsHnone rfl rfl (fun _ _ _ _ _ h => by cases h)
        hcsS (fun _ h => by cases h)
        (fun e he => by
          cases e with
          | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
            rcases he with ⟨_, ⟨_, _, ⟨ox, hox, _, _, hp⟩ | ⟨_, hpe, _⟩⟩, _⟩
            · rw [lkHeapMap_insert_self] at hox; cases hox; cases hp
            · cases hpe
          | const _ _ | app _ _ | mdata _ _ =>
            rcases he with ⟨_, _, ⟨_, _, ⟨ox, hox, _, _, hp⟩ | ⟨_, hpe, _⟩⟩, _⟩
            · rw [lkHeapMap_insert_self] at hox; cases hox; cases hp
            · cases hpe
          | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
            rcases he with ⟨_, _, _, ⟨_, _, ⟨ox, hox, _, _, hp⟩ | ⟨_, hpe, _⟩⟩, _⟩
            · rw [lkHeapMap_insert_self] at hox; cases hox; cases hp
            · cases hpe
          | letE _ _ _ _ _ =>
            rcases he with ⟨_, _, _, _, ⟨_, _, ⟨ox, hox, _, _, hp⟩ | ⟨_, hpe, _⟩⟩, _⟩
            · rw [lkHeapMap_insert_self] at hox; cases hox; cases hp
            · cases hpe)
      let bsKF : List UInt8 := lkKernelFreshBytes.take 13
      have hKF : bsKF ++ [0] = lkKernelFreshBytes := rfl
      have hsStr : LiveStrIn (LkHeapMap.insert H s eoS) s bsKF :=
        ⟨hs0, hsNs, by decide, Or.inl ⟨eoS, 14, 14, 13, lkHeapMap_insert_self H s eoS,
          by dsimp only [eoS, Env.ProofsDeclCtors.lkStrHdr]; decide,
          by dsimp only [eoS]; rw [hKF], rfl⟩⟩
      have hInv1a : v2HeapInv (LkHeapMap.insert H s eoS) (rcAdd1 (rcAdd1 R 1#64) s) := by
        have hSwap : rcAdd1 (rcAdd1 R 1#64) s = rcAdd1 (rcAdd1 R s) 1#64 := by
          funext q; unfold rcAdd1; split <;> split <;> omega
        rw [hSwap]; exact v2HeapInv_add_scalar hInv1 (Or.inr (by decide))
      dsimp only [Env.QuotProofs.lkCps, lkNameMkStrExtDecSpec]
      have hStep := v2HeapInv_name_mk_str_step (preN := .anonymous) (F := region ng 16 ⋆ F)
        (Q := fun (nm, ()) m2 => ∃ R2 : Mem 64 → Prop, (region ng 16 ⋆ R2) m2 ∧
          if nm = 0#64 then ∀ m3, (lkNameGenMem ng 1#64 0#64 ⋆ R2) m3 → Q (0#32, ()) m3
          else ∀ m3, (lkNameGenMem ng nm 0#64 ⋆ R2) m3 → Q (1#32, ()) m3)
        (X := fun _ _ _ _ => False) hFr hInv1a
          (by rfl : LiveNameIn (LkHeapMap.insert H s eoS) 1#64 .anonymous)
        hsStr hm1TZ fun nm H2 m2 hres2 => by
          rcases hres2 with ⟨rfl, hle2, hInv2, hm2⟩ | ⟨hnm0, hle2, _, hInv2, hnmL, hm2⟩
          · refine ⟨LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ F, by fperm hm2, ?_⟩
            rw [ite_eq_left rfl]; intro m3 hm3
            refine hQ0 H2 m3 (lkHeapLeOn_reach_trans hle1.to_on hle2) hInv2 ?_
            have hm3' := sep_mono (fun _ h => hNgToReg h) hm3; fperm hm3'
          · refine ⟨LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ F, by fperm hm2, ?_⟩
            rw [ite_eq_right hnm0]; intro m3 hm3
            refine hQ1 nm H2 m3 (hle1.trans hle2) hInv2 hnmL ?_
            unfold lkNameGenMem at hm3; unfold sfNameGenMem; fperm hm3
      rcases hStep with ⟨preH, bs, regs2, live2, rm2, R2, hN, hS, hm2, hOom, hOk⟩
      exact ⟨preH, bs, regs2, live2, rm2, R2, hN, hS, hm2,
        fun m2 ho hm2' => Or.inl (UnivTcCicEnvWpZoneEx.lkDecExtCoreSpec_mono (hOom m2 ho hm2')
          fun _ _ h2 => Or.inl h2), hOk⟩
  intro xs m Q X hs
  have hX : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
    unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
  have h1 : sfCanonΓL1 lkSfRtLiveMod ro "lk_ngen_init_kernel_fresh" [i64, i64] [i32] xs m Q
      (fun _ _ _ _ => False) :=
    hX _ _ _ _ _ _ X _ (hL1 xs m Q X hs)
  have hDom : EnvDomSub (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfRtLiveMod.fns.map Fn.name) := by
    unfold sfCanonΓL1
    simpa only [List.append_nil] using
      envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfRtLiveMod.fns) envDomSub_bot
  exact sfV2IndPreEnv_l1l2_le_canon deps api hL2Sub ro hL1Le hB128 _ _ _ xs m Q X
    (sfV2IndL1L2Base_le_preEnv ro sfBotCodeSpec _ _ _ xs m Q X
      (Or.inl ⟨hDom _ _ _ xs m Q _ h1, h1⟩))

private theorem ws02_easy_ngPfx_core
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {st e envRaw stRaw lh ln : BitVec 64} {te : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {eE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {as : List Ty} {tcFn : Sym} {mkArgs : BitVec 64 → Tup Val as}
    {errFb : BitVec 32}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m)
    (he : LiveExprIn H e eE)
    (heR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e)
    (hInner : ∀ (tcRaw : BitVec 64) (tcCap : Nat) (H1 : LkHeapMap) (td1 : LkDecodeTcStateData)
        (m1 : Mem 64),
      let ext1 := AllocMap.insert ext tcRaw tcCap
      let Rbase := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)
      tcRaw ≠ 0#64 → LiveExprIn H1 e eE →
      HeapReach H1 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag Rbase))) e →
      v2HeapInv H1 (bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag Rbase)) →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
        sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
          0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
        td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ ed.mem (H1, ext1) envRaw ⋆
        region (tcRaw + 120#64) (tcCap - 120) ⋆
        v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m1 →
      sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro tcFn as [i64] (mkArgs tcRaw) m1
        (fun r m2 => r.1 = e ∧ LkHeapLeOn (fun _ => True) H1 (H1.incAtN e 1) ∧
          v2HeapInv (H1.incAtN e 1) (rcAdd1 (bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag Rbase)) e) ∧
          (LkTwoZoneExtInv rt (H1.incAtN e 1) LkPersistMap.empty ext1 ⋆
            sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
              0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
            td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ ed.mem (H1, ext1) envRaw ⋆
            region (tcRaw + 120#64) (tcCap - 120) ⋆
            v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m2) (fun _ _ _ _ => False))
    (hQ : ∀ (r : BitVec 64) (tmpErr' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
      v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td' lctxN rest F m' →
      td'.ngPfx = td.ngPfx →
      LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H' →
      (r = 0#64 → tmpErr' ≠ 0#32) →
      (r ≠ 0#64 → tmpErr' = 0#32 ∧ r = e ∧ LiveExprIn H' r eE) →
      Q (r, ()) m') :
    v2IndTcExprWrapSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) tcFn mkArgs errFb st Q
      m := by
  have hAlloc := v2Obs_canon_has_allocTc_all5Clean deps api hL2Sub ro hL1Le hB128
  have hAf := v2Obs_canon_has_alloc_free_err_dec deps api hL2Sub ro hL1Le hB128
  have hFree := hAf.2.1; have hErrMap := hAf.2.2.1
  dsimp only [v2IndTcExprWrapSpec]
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨te, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0, fun m0 hm0' => ?_⟩
  refine ⟨envRaw, _, by fperm hm0', ?_⟩
  have hPre0 : v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H ext ed td lctxN rest F m0 := by
    rcases hPre with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, _⟩
    have hDom : ∀ q mx, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mx →
        (∀ mA, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te F mA → q ∈ mA) → q ∈ mx :=
      fun q mx hmx h0 =>
        v2Obs_fb2_cell32_dom_eq (st + 164#64) te 0#32
          (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
            sfLocalCtxMem (st + 168#64) lh ln pool ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)
          (by unfold v2IndTcOuterMem at hmx; fperm hmx)
          (fun mA hmA => h0 mA (by unfold v2IndTcOuterMem; fperm hmA))
    have h10' := v2Obs_extSplit_dom_eq h10 hDom
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10',
      fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool) h10' q c hq mx
        (by unfold v2IndTcSliceMem at hmx; fperm hmx),
      by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm0'⟩
  let Png : LkHeapMap → LkDecodeTcStateData → Prop := fun Hx tdx =>
    tdx.ngPfx = td.ngPfx ∧ LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H Hx
  refine ⟨_, v2Obs_fb_allocTc_all5Clean_step_gen (P := Png)
    hAlloc hPre0 (Or.inr ⟨rfl, LkHeapLeOn.refl _ H⟩)
    (fun _ _ hNgEq hLeNg _ _ _ _ _ _ _ => ⟨hNgEq, hLeNg⟩)
    (fun _ _ td1 _ _ _ hle hP => ⟨hP.1, lkHeapLeOn_reach_trans hP.2 (hP.1 ▸ hle.anti fun _ =>
      heapReach_mono_roots fun q hq => by
        simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd] at hq ⊢; omega)⟩)
    (fun H1 td1 m1 hPost1 hPng1 => ?_)
    (fun tcRaw tcCap H1 td1 m1 htcNe _ hcap120 htcFit hextNone hle01 hEnv1 hTc1 _ hAr1 hNg1
        _ hPng1 hInv1 hSplit1 hFr1 hm1 => ?_),
    fun _ _ h => h⟩
  · dsimp only; rw [ite_eq_left rfl]
    have hm1 := hPost1.2.2.2.2.2.2.2.2.2
    refine ⟨0#32, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm1; fperm hm1, fun m2 hm2 => ?_⟩
    have hPost2 : v2IndTcPost st rt pool envRaw stRaw lh ln 0#64 15#32 H H1 ext ext ed td1 lctxN
        rest F m2 := by
      rcases hPost1 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, _⟩
      have hDom : ∀ q mx, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 15#32 F mx →
          (∀ m0, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F m0 → q ∈ m0) → q ∈ mx :=
        fun q mx hmx h0 =>
          v2Obs_fb2_cell32_dom_eq (st + 164#64) 0#32 15#32
            (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
              sfLocalCtxMem (st + 168#64) lh ln pool ⋆
              sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)
            (by unfold v2IndTcOuterMem at hmx; fperm hmx)
            (fun m0 hm0 => h0 m0 (by unfold v2IndTcOuterMem; fperm hm0))
      have h8' := v2Obs_extSplit_dom_eq h8 hDom
      have h1' : LkDecodePreservesReach (H, ext) (H1, ext)
          (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
          (fun q => q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
            ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 15#32 F mF → q ∈ mF) :=
        ⟨⟨h1.1.1, fun q sz tok hK hr => h1.1.2 q sz tok
          (hK.imp id (fun h => h.imp id (fun h => h.imp id (fun hF mF hmF =>
            v2Obs_fb2_cell32_dom_eq (st + 164#64) 15#32 0#32
              (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
                sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)
              (by unfold v2IndTcOuterMem at hmF; fperm hmF)
              (fun m0 hm0 => hF m0 (by unfold v2IndTcOuterMem; fperm hm0)))))) hr⟩, h1.2⟩
      exact ⟨h1', h2, h3, h4, h5, h6, h7, h8',
        fun q c hq mx hmx => v2ExtFramed_of_split (H := H1) (rt := rt) (pool := pool) h8' q c hq mx
          (by unfold v2IndTcSliceMem at hmx; fperm hmx),
        by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm2⟩
    exact hQ 0#64 15#32 H1 ext td1 m2 hPost2 hPng1.1 hPng1.2 (fun _ => by decide)
      (fun h => absurd rfl h)
  · dsimp only; rw [ite_eq_right htcNe]
    let ext1 := AllocMap.insert ext tcRaw tcCap
    let Rbase := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)
    have he1 : LiveExprIn H1 e eE := liveExprIn_mono_on hle01 (heapClosed_reach H _) heR he
    have he0 : e ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 he1).1
    have heR1 : HeapReach H1 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag Rbase))) e :=
      heapReach_mono_roots (fun q hq => by simp only [Rbase, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hle01 (fun _ hx => TwoZoneReach.root hx) e
          heR)
    refine ⟨_, hInner tcRaw tcCap H1 td1 m1 htcNe he1 heR1 hInv1 hm1,
      fun r m2 ⟨hrEq, hle12a, hInv2, hm2⟩ => ?_⟩
    rcases r with ⟨rVal, ⟨⟩⟩; dsimp only at hrEq; cases hrEq
    let H2 := H1.incAtN e 1
    have hle12 : LkHeapLeOn (HeapReach H1 (rcSupp Rbase)) H1 H2 := hle12a.anti fun _ _ => trivial
    have hEnv2 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv1
      (lkDecodePreservesOn_of_heapLeOn (hle12a.anti fun _ _ => trivial) (fun _ _ _ h => h))
      hInv2.1.1
    have hTc2 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc1
      (lkDecodePreservesOn_of_heapLeOn (hle12a.anti fun _ _ => trivial) (fun _ _ _ h => h))
    have hAr2 : v2EnvRecArityOk (H2, ext1) ed :=
      v2Obs_fb2_envRecArityOk_mono hEnv1 hAr1 hInv2.1.1 hle12
    have hPres12 : LkDecodePreservesReach (H1, ext1) (H2, ext1) Rbase
        (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
          ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mF → q ∈ mF) :=
      ⟨lkDecodePreservesOn_of_heapLeOn hle12 (fun _ _ _ h => h), hle12⟩
    have hBag2 : rcAdd1 (bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag Rbase)) e =
        bagAdd (v2BagOfOptPtr e) (bagAdd (v2BagOfTcTmp lh 0#64 0#64 0#64)
          (bagAdd td1.bag Rbase)) := by
      funext q; simp only [rcAdd1, v2BagOfTcTmp, v2BagOfOptPtr, he0, ↓reduceIte, bagAdd, bagSingle,
        bagEmpty]
      split <;> omega
    have hPng2 : Png H2 td1 :=
      ⟨hPng1.1, lkHeapLeOn_reach_trans hPng1.2 (hle12a.anti fun _ _ => trivial)⟩
    have hSwap : ∀ {Ha Hb : LkHeapMap} {P0 : Mem 64 → Prop} {mx : Mem 64},
        (td1.mem (Ha, ext1) stRaw rt pool envRaw ⋆ ed.mem (Ha, ext1) envRaw ⋆ P0) mx →
        (td1.mem (Hb, ext1) stRaw rt pool envRaw ⋆ ed.mem (Hb, ext1) envRaw ⋆ P0) mx := by
      intro Ha Hb P0 mx h
      have h1 := sep_mono (fun _ hx => v2_pos_tc_mem_mono (HA := Ha) (HB := Hb) hx)
        (by fperm h : (td1.mem (Ha, ext1) stRaw rt pool envRaw ⋆ _) mx)
      have h2 := sep_mono (fun _ hx => v2_pos_env_mem_mono (HA := Ha) (HB := Hb) hx)
        (by fperm h1 : (ed.mem (Ha, ext1) envRaw ⋆ _) mx)
      fperm h2
    have hm2' := hSwap (Ha := H1) (Hb := H2) (by fperm hm2)
    have hFr2 : LkExtFramed ext1
        (sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
           0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
         td1.mem (H2, ext1) stRaw rt pool envRaw ⋆ ed.mem (H2, ext1) envRaw ⋆
         region (tcRaw + 120#64) (tcCap - 120) ⋆
         v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) := fun q c hq mx hmx =>
      hFr1 q c hq mx (by have h1 := hSwap (Ha := H2) (Hb := H1) (by fperm hmx); fperm h1)
    refine ⟨0#32, _, by unfold sfTcMem sfKernelDiagMem at hm2'; fperm hm2', ?_⟩
    refine ⟨_, v2Obs_fb_freeTc_post_step_gen (P := Png)
      hFree htcNe hcap120 htcFit hextNone rfl hle01 hPres12 hSplit1 hEnv2 hTc2 hAr2 hNg1
      hPre0.2.2.2.2.2.2.2.1 hPng2
      (fun H3 _ _ hle23 hP => ⟨hP.1, lkHeapLeOn_reach_trans hP.2 (hP.1 ▸ hle23.anti fun _ =>
        heapReach_mono_roots fun q hq => by
          simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd] at hq ⊢; omega)⟩)
      (hBag2 ▸ hInv2) hFr2 (by fperm hm2')
      (fun H3 m3 hle23 hPost3 hPng3 => ?_), fun _ _ h => h⟩
    refine v2Obs_fb2_exprTail_step hErrMap hPost3 hPng3 (Or.inl ⟨he0, rfl⟩)
      (fun rOut teOut m4 hPost4 hPng4 h0 hne => ?_)
    have he3 : LiveExprIn H3 e eE :=
      liveExprIn_mono_on hle23 (heapClosed_reach H2 _)
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, he0, ↓reduceIte, bagSingle]; omega))
        (liveExprIn_mono_on (hle12a.anti fun _ _ => trivial) (heapClosed_reach H1 _) heR1 he1)
    exact hQ rOut teOut H3 (AllocMap.erase ext1 tcRaw) td1 m4 hPost4 hPng4.1 hPng4.2 h0
      fun hrNe => by obtain ⟨hEq1, hEq2⟩ := hne hrNe; subst hEq1; subst hEq2; exact ⟨rfl, rfl, he3⟩

/-- Compiled easy-tag (`v2ObsIsPiSort`) `lk_v2_ind_tc_whnf` preserving `td.ngPfx` (`0` cache
preconditions, `0` semantic TC hypotheses!). -/
theorem v2ObsWire_whnfEasy_ngPfx_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {st e envRaw stRaw lh ln : BitVec 64} {te : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {eE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m)
    (he : LiveExprIn H e eE) (hPiS : v2ObsIsPiSort eE = true)
    (heR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e)
    (hQ : ∀ (r : BitVec 64) (tmpErr' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
      v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td' lctxN rest F m' →
      td'.ngPfx = td.ngPfx →
      LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H' →
      (r = 0#64 → tmpErr' ≠ 0#32) →
      (r ≠ 0#64 → tmpErr' = 0#32 ∧ r = e ∧ LiveExprIn H' r eE) →
      Q (r, ()) m') :
    sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_tc_whnf" [i64, i64] [i64]
      (st, e, ()) m Q X := by
  have hSound := (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).1
  have hMemLk : lk_tc_whnf ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hMemLean : lean__tc_whnf ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hk5 : minFloor + 5 * stepCost ≤ maxB := by
    have h1 : 5 * stepCost ≤ sfTcSoundBudgetC 0 * (128 + 1) * stepCost :=
      Nat.mul_le_mul_right stepCost (by decide)
    omega
  refine hSound (st, e, ()) m Q X (ws02_easy_ngPfx_core deps api hL2Sub ro rt pool hL1Le hB128
    hPre he heR (fun tcRaw tcCap H1 td1 m1 _ he1 heR1 hInv1 hm1 => ?_) hQ)
  have hC := sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec
  have hTag := v2Obs_fb_lift_ext api ro (k := minFloor + 3 * stepCost) (Nat.le_refl _) (by omega)
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has)
  have hInc := v2Obs_fb_lift_ext api ro (k := minFloor + 3 * stepCost) (Nat.le_refl _) (by omega)
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.inc_has)
  have hDec1 := v2Obs_fb_lift_ext api ro (k := minFloor + 4 * stepCost) (by omega) (by omega)
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hDecExt)
  refine v2Obs_fb2_lift_l2_to_canon (as := [i64, i64]) (bs := [i64])
    (S := fun xs m' Q' _ => semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
      lkSfAccHookMod.fns) (minFloor + 5 * stepCost) "lk_tc_whnf" [i64, i64] [i64] xs m' Q'
      (fun _ _ _ _ => False))
    deps hL2Sub ro hL1Le (List.mem_map_of_mem hMemLk) (by decide) (fun _ _ _ _ h => h)
    (fun xs m' Q' _ hs => deps.hSemPlainXMono _
      (v2Obs_envXFree_to_xMono (foldFnEnv_xFree _ _ _ _)) _ _ _ _ _ _ _ _
      (fun _ _ _ _ h => h.elim) (api.hsem _ _ _ _ _ _ _ _
        (api.hbmono _ (minFloor + 5 * stepCost) maxB hk5 _ _ _ _ _ _ _ hs)))
    (tcRaw, e, ()) m1 _ _ ?_
  refine api.step (k := minFloor + 5 * stepCost) hMemLk (by omega) (by omega) hk5 ?_
  rw [show minFloor + 5 * stepCost - stepCost = minFloor + 4 * stepCost by omega]
  refine lk_tc_whnf_wp _ _ (fun _ _ _ _ _ _ _ h => h) _ m1 _ _ ?_
  refine ⟨stRaw, _, by unfold sfTcMem at hm1; fperm hm1, rt, _,
    by unfold LkDecodeTcStateData.mem at hm1; fperm hm1,
    fun (ok, r, err, ()) m2 => ok = true ∧ r = e ∧ err = 0#32 ∧
      LkHeapLeOn (fun _ => True) H1 (H1.incAtN e 1) ∧
      v2HeapInv (H1.incAtN e 1) (rcAdd1 (bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag
        (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) e) ∧
      (LkTwoZoneExtInv rt (H1.incAtN e 1) LkPersistMap.empty (AllocMap.insert ext tcRaw tcCap) ⋆
        sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
          0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
        td1.mem (H1, AllocMap.insert ext tcRaw tcCap) stRaw rt pool envRaw ⋆
        ed.mem (H1, AllocMap.insert ext tcRaw tcCap) envRaw ⋆
        region (tcRaw + 120#64) (tcCap - 120) ⋆
        v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m2, ?_,
    fun ⟨ok, r, err, ⟨⟩⟩ m2 ⟨hok, hr, herr, h1, h2, h3⟩ => by
      subst hok; subst hr; subst herr; simp only [Bool.true_eq_false, ↓reduceIte]
      refine ⟨fun _ m3 => m3 = m2,
        hDec1 (rt, 1#64, ()) m2 _ _ (Or.inl (Or.inr (by simp [lkDecNonFreeSpec, isTaggedScalar]))),
        ?_⟩
      rintro _ m3 rfl; exact ⟨trivial, h1, h2, h3⟩⟩
  refine api.step (k := minFloor + 4 * stepCost) hMemLean (by omega) (by omega) (by omega) ?_
  rw [show minFloor + 4 * stepCost - stepCost = minFloor + 3 * stepCost by omega]
  refine lean__tc_whnf_wp _ _ (fun _ _ _ _ _ _ _ h => h) _ m1 _ _ ?_
  refine ⟨0#32, _, by unfold sfTcMem sfKernelDiagMem at hm1; fperm hm1, ?_⟩
  dsimp only; rw [ite_eq_right (fun h : (0#32 : BitVec 32) ≠ 0#32 => h rfl)]
  have hLh1 := lkTwoZoneExt_to_liveHeapInv (by fperm hm1) hInv1.1.2.2.2.2.2.1
  refine ⟨fun r mx => r.1 = BitVec.ofNat 32 (lkExprTag eE) ∧ m1 = mx,
    hTag (e, ()) m1 _ _ (liveExprIn_lkObjTagSpec hLh1 he1 ⟨rfl, rfl⟩), ?_⟩
  rintro ⟨tg, ⟨⟩⟩ mx ⟨htg, rfl⟩
  have htg' : tg = BitVec.ofNat 32 (lkExprTag eE) := htg; subst htg'
  cases eE with
  | sort _ | forallE _ _ _ _ =>
    rw [ite_eq_left (by dsimp only [lkExprTag]; decide)]
    refine ⟨fun () m2 => LkHeapLeOn (fun _ => True) H1 (H1.incAtN e 1) ∧
        v2HeapInv (H1.incAtN e 1) (rcAdd1 (bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag
          (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) e) ∧
        (LkTwoZoneExtInv rt (H1.incAtN e 1) LkPersistMap.empty (AllocMap.insert ext tcRaw tcCap) ⋆
          sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
            0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
          td1.mem (H1, AllocMap.insert ext tcRaw tcCap) stRaw rt pool envRaw ⋆
          ed.mem (H1, AllocMap.insert ext tcRaw tcCap) envRaw ⋆
          region (tcRaw + 120#64) (tcCap - 120) ⋆
          v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m2,
      hInc (e, ()) m1 _ _ (v2HeapInv_inc hInv1 (liveExprIn_liveObjAtH he1) (Or.inr (Or.inr heR1))
        (by fperm hm1) fun m2 hSub2 hInv2 hm2 => ⟨hSub2, hInv2, by fperm hm2⟩), ?_⟩
    rintro ⟨⟩ m2 ⟨hSub2, hInv2, hm2⟩; exact ⟨rfl, rfl, rfl, hSub2, hInv2, hm2⟩
  | _ => cases hPiS

/-- Compiled easy-tag (`.sort uE`) `lk_v2_ind_tc_ensure_sort` preserving `td.ngPfx` (`0` cache
preconditions, `0` semantic TC hypotheses!). -/
theorem v2ObsWire_ensureSortEasy_ngPfx_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {st e envRaw stRaw lh ln : BitVec 64} {te : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {uE : LkLevel} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m)
    (he : LiveExprIn H e (.sort uE))
    (heR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e)
    (hQ : ∀ (r : BitVec 64) (tmpErr' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
      v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td' lctxN rest F m' →
      td'.ngPfx = td.ngPfx →
      LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H' →
      (r = 0#64 → tmpErr' ≠ 0#32) →
      (r ≠ 0#64 → tmpErr' = 0#32 ∧ r = e ∧ LiveExprIn H' r (.sort uE)) →
      Q (r, ()) m') :
    sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_tc_ensure_sort" [i64, i64] [i64]
      (st, e, ()) m Q X := by
  have hSound := (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).2.2.2.1
  have hMemLk : lk_tc_ensure_sort ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hMemLean : lean__tc_ensure_sort ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hMemCore : lean__tc_ensure_sort_core ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hk6 : minFloor + 6 * stepCost ≤ maxB := by
    have h1 : 6 * stepCost ≤ sfTcSoundBudgetC 0 * (128 + 1) * stepCost :=
      Nat.mul_le_mul_right stepCost (by decide)
    omega
  refine hSound (st, e, ()) m Q X (ws02_easy_ngPfx_core deps api hL2Sub ro rt pool hL1Le hB128
    hPre he heR (fun tcRaw tcCap H1 td1 m1 _ he1 heR1 hInv1 hm1 => ?_) hQ)
  have hC := sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec
  have hTag := v2Obs_fb_lift_ext api ro (k := minFloor + 3 * stepCost) (Nat.le_refl _) (by omega)
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has)
  have hInc := v2Obs_fb_lift_ext api ro (k := minFloor + 3 * stepCost) (Nat.le_refl _) (by omega)
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.inc_has)
  have hDec := v2Obs_fb_lift_ext api ro (k := minFloor + 5 * stepCost) (by omega) (by omega)
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hDecExt)
  refine v2Obs_fb2_lift_l2_to_canon (as := [i64, i64, i64]) (bs := [i64])
    (S := fun xs m' Q' _ => semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
      lkSfAccHookMod.fns) (minFloor + 6 * stepCost) "lk_tc_ensure_sort" [i64, i64, i64] [i64]
      xs m' Q' (fun _ _ _ _ => False))
    deps hL2Sub ro hL1Le (List.mem_map_of_mem hMemLk) (by decide) (fun _ _ _ _ h => h)
    (fun xs m' Q' _ hs => deps.hSemPlainXMono _
      (v2Obs_envXFree_to_xMono (foldFnEnv_xFree _ _ _ _)) _ _ _ _ _ _ _ _
      (fun _ _ _ _ h => h.elim) (api.hsem _ _ _ _ _ _ _ _
        (api.hbmono _ (minFloor + 6 * stepCost) maxB hk6 _ _ _ _ _ _ _ hs)))
    (tcRaw, e, e, ()) m1 _ _ ?_
  refine api.step (k := minFloor + 6 * stepCost) hMemLk (by omega) (by omega) hk6 ?_
  rw [show minFloor + 6 * stepCost - stepCost = minFloor + 5 * stepCost by omega]
  refine lk_tc_ensure_sort_wp _ _ (fun _ _ _ _ _ _ _ h => h) _ m1 _ _ ?_
  let Qmid : Post tExpE := fun (ok, r, err, ()) m2 => ok = true ∧ r = e ∧ err = 0#32 ∧
    LkHeapLeOn (fun _ => True) H1 (H1.incAtN e 1) ∧
    v2HeapInv (H1.incAtN e 1) (rcAdd1 (bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag
      (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) e) ∧
    (LkTwoZoneExtInv rt (H1.incAtN e 1) LkPersistMap.empty (AllocMap.insert ext tcRaw tcCap) ⋆
      sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
        0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
      td1.mem (H1, AllocMap.insert ext tcRaw tcCap) stRaw rt pool envRaw ⋆
      ed.mem (H1, AllocMap.insert ext tcRaw tcCap) envRaw ⋆
      region (tcRaw + 120#64) (tcCap - 120) ⋆
      v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m2
  refine ⟨stRaw, _, by unfold sfTcMem at hm1; fperm hm1, rt, _,
    by unfold LkDecodeTcStateData.mem at hm1; fperm hm1, Qmid, ?_, ?_⟩
  · refine api.step (k := minFloor + 5 * stepCost) hMemLean (by omega) (by omega) (by omega) ?_
    rw [show minFloor + 5 * stepCost - stepCost = minFloor + 4 * stepCost by omega]
    refine lean__tc_ensure_sort_wp _ _ (fun _ _ _ _ _ _ _ h => h) _ m1 Qmid _ ?_
    refine ⟨Qmid, ?_, fun _ _ h => h⟩
    refine api.step (k := minFloor + 4 * stepCost) hMemCore (by omega) (by omega) (by omega) ?_
    rw [show minFloor + 4 * stepCost - stepCost = minFloor + 3 * stepCost by omega]
    refine lean__tc_ensure_sort_core_wp _ _ (fun _ _ _ _ _ _ _ h => h) _ m1 Qmid _ ?_
    have hLh1 := lkTwoZoneExt_to_liveHeapInv (by fperm hm1) hInv1.1.2.2.2.2.2.1
    refine ⟨fun r mx => r.1 = 3#32 ∧ m1 = mx,
      hTag (e, ()) m1 _ _ (liveExprIn_lkObjTagSpec hLh1 he1 ⟨rfl, rfl⟩), ?_⟩
    rintro ⟨tg, ⟨⟩⟩ mx ⟨rfl, rfl⟩
    dsimp only; rw [ite_eq_left rfl]
    refine ⟨fun () m2 => LkHeapLeOn (fun _ => True) H1 (H1.incAtN e 1) ∧
        v2HeapInv (H1.incAtN e 1) (rcAdd1 (bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag
          (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) e) ∧
        (LkTwoZoneExtInv rt (H1.incAtN e 1) LkPersistMap.empty (AllocMap.insert ext tcRaw tcCap) ⋆
          sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
            0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
          td1.mem (H1, AllocMap.insert ext tcRaw tcCap) stRaw rt pool envRaw ⋆
          ed.mem (H1, AllocMap.insert ext tcRaw tcCap) envRaw ⋆
          region (tcRaw + 120#64) (tcCap - 120) ⋆
          v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m2,
      hInc (e, ()) m1 _ _ (v2HeapInv_inc hInv1 (liveExprIn_liveObjAtH he1) (Or.inr (Or.inr heR1))
        (by fperm hm1) fun m2 hSub2 hInv2 hm2 => ⟨hSub2, hInv2, by fperm hm2⟩), ?_⟩
    rintro ⟨⟩ m2 ⟨hSub2, hInv2, hm2⟩; exact ⟨rfl, rfl, rfl, hSub2, hInv2, hm2⟩
  · rintro ⟨_, _, _, ⟨⟩⟩ m2 ⟨rfl, rfl, rfl, hSub2, hInv2, hm2⟩
    simp only [Bool.true_eq_false, ↓reduceIte]
    refine ⟨fun _ m3 => m3 = m2,
      hDec (rt, 1#64, ()) m2 _ _ (Or.inl (Or.inr (by simp [lkDecNonFreeSpec, isTaggedScalar]))),
      ?_⟩
    rintro _ m3 rfl; exact ⟨trivial, hSub2, hInv2, hm2⟩

end


#assert_std3 v2ObsWire_tcEnsureSort_ver_of_canon
#assert_std3 v2ObsWire_tcWhnf_ver_of_canon
#assert_std3 v2ObsWire_tcInfer_ver_of_canon
#assert_std3 v2ObsWire_tcCheck_ver_of_canon
#assert_std3 v2ObsWire_tcIsDefEq_ver_of_canon
#assert_std3 v2ObsWireNoMvarFvarSpec
#assert_std3 v2ObsWire_checkNoMvarFvar_of_canon
#assert_std3 v2ObsWireNgenInitKfSpec
#assert_std3 v2ObsWire_ngenInit_kf_of_canon
#assert_std3 v2ObsWire_whnfEasy_ngPfx_of_canon
#assert_std3 v2ObsWire_ensureSortEasy_ngPfx_of_canon

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireTcVer
