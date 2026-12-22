/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermClose
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeReach
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3a
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3b
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3c
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart4
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Reachable-MPZ Top Assembly — ALL `153/153` Fields (`SingleFile/UnivMpzBoundLeTop`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) 100%-complete assembly of ALL
`153/153` fields of `TcMemSafeLower` over reachable-only MPZ invariant
`SfTcMemSafeInvAtMemReachClean cfg Ψ` directly inside closed zero-mock `725`-fn
`sfMpzBoundLeClosedEnv ro Ψ` (`0` mocks, `0` externs, `0` exits, `0` boundary hypotheses!):

1. **Part 1/4 (`TcMsInvOps`, `41/41`):** `sfMpzBoundLe_invOps_compiled`.
2. **Part 2/4 (`TcMsVecLctxOps`, `15/15`):** `sfMpzBoundLe_vecLctxOps_compiled`.
3. **Part 3/4 (`TcMsExprOps`, `56/56`, including `#153/153` `reduceNatBinop_checked_ok`!):**
   `sfMpzBoundLe_exprOps_compiled` (ZERO `hMaxLimb` boundary hypothesis!).
4. **Part 4/4 (`TcMsEnvOps`, `41/41`):** `sfMpzBoundLe_envOps_compiled`.
5. **Closed `725`-Fn `Func.wpRoInd` Total Memory-Safety Capstone (`lkTcFullMemSafe_reach_closed`,
   `lkTcFullMemSafe_reach_plain`, plus ALL `7` top-level TypeChecker entry points: `whnf`, `infer`,
   `isDefEq`, `check`, `ensureSortCore`, `ensureSort`, `isProp`):** ready to plug straight into
   `MR 101` (`UnivSafeSnapReachMpzTop`) via `sfTcMemSafeInvAtMem_to_reachClean`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeTop

open LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt (LkExtFramed)
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Proofs (func_wp_to_wpRoInd)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
  (EnvSub cGet cCall1 mRd32 cDec)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (rcAdd1 rcSupp LkLiveObjAtH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermClose
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
  (sfDefaultHooksExtInv sfDefaultHooksExtInv_mono sfDefaultHooksExtInv_framed)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeReach
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart1
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3a
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3b
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3c
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart4
open scoped LeanQbe.T.FC

/-! ## 0. Architecture-Free Guard -/

meta section
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeTop leaked arch imports: {arch.toList}"
end

private theorem wpRoInd_env_lift_top {ro : RoState} {Γ1 Γ2 : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (hle : EnvSub Γ1 Γ2) (h : Func.wpRoInd ro Γ1 Ψ f xs m Q X) :
    Func.wpRoInd ro Γ2 Ψ f xs m Q X :=
  wpRoInd_conseq ⟨⟨fun _ _ h0 => h0, fun _ _ h0 => h0⟩, fun _ _ h0 => h0⟩
    (fun nm a b x m0 P E hg => hle nm a b x m0 P E hg)
    (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m h

public section

/-! ## 1. Complete Part 3/4 (`TcMsExprOps`, ALL `56/56` Fields, ZERO Boundary Hypotheses!) -/

/-- **Parametric Part 3/4 (`TcMsExprOps`, ALL `56/56` Fields including `#153/153`
`reduceNatBinop_checked_ok`)** over `SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv` directly
inside closed zero-mock `sfMpzBoundLeCompiledEnv Ψ`! -/
theorem sfMpzBoundLe_exprOps_compiled_rawExt (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (Ψ : CodeSpecEnv)
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachExtOk cfg Ψ rawBase extInv) :
    TcMsExprOps cfg.R_env cfg.rt cfg.pool cfg.tc
      (SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv) (sfMpzBoundLeCompiledEnv Ψ) :=
  { accelDispatch_ok := fun hm he hRe hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_accelDispatch_ok ⟨hm0, hAcc⟩ (fun hle h => extMono hle h)
        (fun h => extFramed h) (liveExprIn_mask_iff.mp he) (rcReachMs_mask_iff.mp hRe)
        fun r H' m' hst hm' hr =>
          hQ r (lkHeapMaskTwoZone H') m' (msStep_mask hst) ⟨H', hm'.1, rfl⟩ fun hne =>
            let ⟨rE, hrE⟩ := hr hne; ⟨rE, liveExprIn_mask_iff.mpr hrE⟩
    unfoldDef_ok := fun hm he hRe hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_unfoldDef_ok hm0 (fun hle h => extMono hle h) (fun h => extFramed h)
        (liveExprIn_mask_iff.mp he) (rcReachMs_mask_iff.mp hRe)
        fun r H' m' hst hm' hr =>
          hQ r (lkHeapMaskTwoZone H') m' (msStep_mask hst) ⟨H', hm', rfl⟩ fun hne =>
            let ⟨rE, hrE⟩ := hr hne; ⟨rE, liveExprIn_mask_iff.mpr hrE⟩
    hasLooseBvars_ok := fun hm he hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_hasLooseBvars_ok hm0 (liveExprIn_mask_iff.mp he) fun r m' hm' =>
        hQ r m' ⟨H0, hm', rfl⟩
    hasFvar_ok := fun hm he hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_hasFvar_ok hm0 (liveExprIn_mask_iff.mp he) fun r m' hm' =>
        hQ r m' ⟨H0, hm', rfl⟩
    binderInfo_ok := fun hm he hbi hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_binderInfo_ok hm0 (liveExprIn_mask_iff.mp he) hbi fun r m' hm' =>
        hQ r m' ⟨H0, hm', rfl⟩
    exprEqv_ok := fun hm ha hb hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_exprEqv_compiled_ok hm0 (liveExprIn_mask_iff.mp ha) (liveExprIn_mask_iff.mp hb)
        fun r m' hm' => hQ r m' ⟨H0, hm', rfl⟩
    getAppFn_ok := fun hm he hRe hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_getAppFn_ok hm0 (liveExprIn_mask_iff.mp he) (rcReachMs_mask_iff.mp hRe)
        fun f hRf hf => hQ f (rcReachMs_mask_iff.mpr hRf) (liveExprIn_mask_iff.mpr hf)
    getAppNumArgs_ok := fun hm he hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_getAppNumArgs_ok hm0 (liveExprIn_mask_iff.mp he) hQ
    normZero_ok := fun hm hu hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_normZero_ok hm0 (liveLevelIn_mask_iff.mp hu) fun r m' hm' =>
        hQ r m' ⟨H0, hm', rfl⟩
    levelEquiv_ok := fun hm ha _ hb _ hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_levelEquiv_ok hm0 (fun hle h => extMono hle h) (fun h => extFramed h)
        (liveLevelIn_mask_iff.mp ha) (liveLevelIn_mask_iff.mp hb)
        fun r H' m' hst hm' => hQ r (lkHeapMaskTwoZone H') m' (msStep_mask hst) ⟨H', hm', rfl⟩
    levelListEquiv_ok := fun hm ha _ hb _ hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_levelListEquiv_ok hm0 (fun hle h => extMono hle h) (fun h => extFramed h)
        (liveLvlsIn_mask_iff.mp ha) (liveLvlsIn_mask_iff.mp hb)
        fun r H' m' hst hm' => hQ r (lkHeapMaskTwoZone H') m' (msStep_mask hst) ⟨H', hm', rfl⟩
    checkLevel_ok := fun hm hu _ hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_checkLevel_ok hm0 (fun hle h => extMono hle h) (fun h => extFramed h)
        (liveLevelIn_mask_iff.mp hu) fun r H' m' hext hm' =>
        hQ r (lkHeapMaskTwoZone H') m' (lkHeapExt_mask hext) ⟨H', hm', rfl⟩
    levelMkSucc_ok := fun hm hu hdb hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_levelMkSucc_ok hm0 (fun hle h => extMono hle h) (fun h => extFramed h)
        (liveLevelIn_mask_iff.mp hu) hdb
        fun r H' m' hst hm' hr =>
          hQ r (lkHeapMaskTwoZone H') m' (msStep_mask hst) ⟨H', hm', rfl⟩ fun hne =>
            let ⟨u', hu', hdb'⟩ := hr hne; ⟨u', liveLevelIn_mask_iff.mpr hu', hdb'⟩
    levelMkIMax_ok := fun hm hu hdbu _ hv hdbv _ hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_levelMkIMax_ok hm0 (fun hle h => extMono hle h) (fun h => extFramed h)
        (liveLevelIn_mask_iff.mp hu) hdbu
        (liveLevelIn_mask_iff.mp hv) hdbv fun r H' m' hst hm' hr =>
          hQ r (lkHeapMaskTwoZone H') m' (msStep_mask hst) ⟨H', hm', rfl⟩ fun hne =>
            let ⟨w, hw, hdbw⟩ := hr hne; ⟨w, liveLevelIn_mask_iff.mpr hw, hdbw⟩
    exprMkSort_ok := fun hm hu hdb hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_exprMkSort_ok hm0 (fun hle h => extMono hle h) (fun h => extFramed h)
        (liveLevelIn_mask_iff.mp hu) hdb
        fun r H' m' hst hm' hr =>
          hQ r (lkHeapMaskTwoZone H') m' (msStep_mask hst) ⟨H', hm', rfl⟩ fun hne =>
            let ⟨rE, hrE⟩ := hr hne; ⟨rE, liveExprIn_mask_iff.mpr hrE⟩
    exprMkApp_ok := fun hm hf ha hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_exprMkApp_ok hm0 (fun hle h => extMono hle h) (fun h => extFramed h)
        (liveExprIn_mask_iff.mp hf) (liveExprIn_mask_iff.mp ha)
        fun r H' m' hst hm' hr =>
          hQ r (lkHeapMaskTwoZone H') m' (msStep_mask hst) ⟨H', hm', rfl⟩ fun hne =>
            let ⟨rE, hrE⟩ := hr hne; ⟨rE, liveExprIn_mask_iff.mpr hrE⟩
    exprMkConst_ok := fun hm hnm hus hdb hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_exprMkConst_ok hm0 (fun hle h => extMono hle h) (fun h => extFramed h)
        (liveNameIn_mask_iff.mp hnm) (liveLvlsIn_mask_iff.mp hus)
        hdb fun r H' m' hst hm' hr =>
          hQ r (lkHeapMaskTwoZone H') m' (msStep_mask hst) ⟨H', hm', rfl⟩ fun hne =>
            let ⟨rE, hrE⟩ := hr hne; ⟨rE, liveExprIn_mask_iff.mpr hrE⟩
    exprMkBVar_ok := fun hm hn hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_exprMkBVar_ok hm0 (fun hle h => extMono hle h) (fun h => extFramed h)
        (liveNatIn_mask_iff.mp hn) fun r H' m' hst hm' hr =>
        hQ r (lkHeapMaskTwoZone H') m' (msStep_mask hst) ⟨H', hm', rfl⟩ fun hne =>
          let ⟨rE, hrE⟩ := hr hne; ⟨rE, liveExprIn_mask_iff.mpr hrE⟩
    exprMkLam_ok := fun hm hnm hd hb hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_exprMkLam_ok hm0 (fun hle h => extMono hle h) (fun h => extFramed h)
        (liveNameIn_mask_iff.mp hnm) (liveExprIn_mask_iff.mp hd)
        (liveExprIn_mask_iff.mp hb) fun r H' m' hst hm' hr =>
          hQ r (lkHeapMaskTwoZone H') m' (msStep_mask hst) ⟨H', hm', rfl⟩ fun hne =>
            let ⟨rE, hrE⟩ := hr hne; ⟨rE, liveExprIn_mask_iff.mpr hrE⟩
    exprMkProj_ok := fun hm hsn hidx hp hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_exprMkProj_ok hm0 (fun hle h => extMono hle h) (fun h => extFramed h)
        (liveNameIn_mask_iff.mp hsn) (liveNatIn_mask_iff.mp hidx)
        (liveExprIn_mask_iff.mp hp) fun r H' m' hst hm' hr =>
          hQ r (lkHeapMaskTwoZone H') m' (msStep_mask hst) ⟨H', hm', rfl⟩ fun hne =>
            let ⟨rE, hrE⟩ := hr hne; ⟨rE, liveExprIn_mask_iff.mpr hrE⟩
    litMkNat_ok := fun hm hn hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_litMkNat_ok hm0 (fun hle h => extMono hle h) (fun h => extFramed h)
        (liveNatIn_mask_iff.mp hn) fun r H' m' hst hm' hr =>
        hQ r (lkHeapMaskTwoZone H') m' (msStep_mask hst) ⟨H', hm', rfl⟩ fun hne =>
          let ⟨l, hl⟩ := hr hne; ⟨l, liveLitIn_mask_iff.mpr hl⟩
    exprMkLit_ok := fun hm hl hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_exprMkLit_ok hm0 (fun hle h => extMono hle h) (fun h => extFramed h)
        (liveLitIn_mask_iff.mp hl) fun r H' m' hst hm' hr =>
        hQ r (lkHeapMaskTwoZone H') m' (msStep_mask hst) ⟨H', hm', rfl⟩ fun hne =>
          let ⟨rE, hrE⟩ := hr hne; ⟨rE, liveExprIn_mask_iff.mpr hrE⟩
    litType_ok := fun hm hl _ hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_litType_ok hm0 (fun hle h => extMono hle h) (fun h => extFramed h)
        (liveLitIn_mask_iff.mp hl) fun r H' m' hst hm' hr =>
        hQ r (lkHeapMaskTwoZone H') m' (msStep_mask hst) ⟨H', hm', rfl⟩ fun hne =>
          let ⟨rE, hrE⟩ := hr hne; ⟨rE, liveExprIn_mask_iff.mpr hrE⟩
    litEq_ok := fun hm ha hb hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_litEq_ok hm0 (liveLitIn_mask_iff.mp ha) (liveLitIn_mask_iff.mp hb)
        fun r m' hm' => hQ r m' ⟨H0, hm', rfl⟩
    mkDontCare_ok := fun hm hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_mkDontCare_ok hm0 (fun hle h => extMono hle h) (fun h => extFramed h)
        fun r H' m' hst hm' hr =>
        hQ r (lkHeapMaskTwoZone H') m' (msStep_mask hst) ⟨H', hm', rfl⟩ fun hne =>
          let ⟨rE, hrE⟩ := hr hne; ⟨rE, liveExprIn_mask_iff.mpr hrE⟩
    instLParams_ok := fun hm he hRe hps hRps hvs hdb hRvs hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_instLParams_ok hm0 (fun hle h => extMono hle h) (fun h => extFramed h)
        (liveExprIn_mask_iff.mp he) (rcReachMs_mask_iff.mp hRe)
        (liveLpsIn_mask_iff.mp hps) (rcReachMs_mask_iff.mp hRps)
        (liveLvlsIn_mask_iff.mp hvs) hdb (rcReachMs_mask_iff.mp hRvs)
        fun r H' m' hst hm' hr =>
          hQ r (lkHeapMaskTwoZone H') m' (msStep_mask hst) ⟨H', hm', rfl⟩ fun hne =>
            let ⟨rE, hrE⟩ := hr hne; ⟨rE, liveExprIn_mask_iff.mpr hrE⟩
    inst1_ok := fun hm he hRe hs hRs hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_inst1_ok hm0 (fun hle h => extMono hle h) (fun h => extFramed h)
        (liveExprIn_mask_iff.mp he) (rcReachMs_mask_iff.mp hRe)
        (liveExprIn_mask_iff.mp hs) (rcReachMs_mask_iff.mp hRs) fun r H' m' hst hm' hr =>
          hQ r (lkHeapMaskTwoZone H') m' (msStep_mask hst) ⟨H', hm', rfl⟩ fun hne =>
            let ⟨rE, hrE, hsz⟩ := hr hne; ⟨rE, liveExprIn_mask_iff.mpr hrE, hsz⟩
    inst_buf_ok := fun hm hd hlen he hRe hptrs hsc hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_inst_buf_ok hm0 (fun hle h => extMono hle h) (fun h => extFramed h)
        hd hlen (liveExprIn_mask_iff.mp he) (rcReachMs_mask_iff.mp hRe)
        (fun p hp => let ⟨aE, ha, hRa⟩ := hptrs p hp
          ⟨aE, liveExprIn_mask_iff.mp ha, rcReachMs_mask_iff.mp hRa⟩)
        hsc fun r H' m' hst hm' hr =>
          hQ r (lkHeapMaskTwoZone H') m' (msStep_mask hst) ⟨H', hm', rfl⟩ fun hne =>
            let ⟨rE, hrE⟩ := hr hne; ⟨rE, liveExprIn_mask_iff.mpr hrE⟩
    instRev_buf_ok := fun hm hd hlen he hRe hptrs hsc hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_instRev_buf_ok hm0 (fun hle h => extMono hle h) (fun h => extFramed h)
        hd hlen (liveExprIn_mask_iff.mp he) (rcReachMs_mask_iff.mp hRe)
        (fun p hp => let ⟨aE, ha, hRa⟩ := hptrs p hp
          ⟨aE, liveExprIn_mask_iff.mp ha, rcReachMs_mask_iff.mp hRa⟩)
        hsc fun r H' m' hst hm' hr =>
          hQ r (lkHeapMaskTwoZone H') m' (msStep_mask hst) ⟨H', hm', rfl⟩ fun hne =>
            let ⟨rE, hrE⟩ := hr hne; ⟨rE, liveExprIn_mask_iff.mpr hrE⟩
    instRev_objVec_ok := fun htok hm he hRe hptrs hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_instRev_objVec_ok htok hm0 (fun hle h => extMono hle h) (fun h => extFramed h)
        (liveExprIn_mask_iff.mp he) (rcReachMs_mask_iff.mp hRe)
        (fun p hp => let ⟨aE, ha, hRa⟩ := hptrs p hp
          ⟨aE, liveExprIn_mask_iff.mp ha, rcReachMs_mask_iff.mp hRa⟩)
        fun r H' m' hst hm' hr =>
          hQ r (lkHeapMaskTwoZone H') m' (msStep_mask hst) ⟨H', hm', rfl⟩ fun hne =>
            let ⟨rE, hrE⟩ := hr hne; ⟨rE, liveExprIn_mask_iff.mpr hrE⟩
    cheapBeta_ok := fun hm he hRe hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_cheapBeta_ok hm0 (fun hle h => extMono hle h) (fun h => extFramed h)
        (liveExprIn_mask_iff.mp he) (rcReachMs_mask_iff.mp hRe)
        fun r H' m' hst hm' hr =>
          hQ r (lkHeapMaskTwoZone H') m' (msStep_mask hst) ⟨H', hm', rfl⟩ fun hne =>
            let ⟨rE, hrE⟩ := hr hne; ⟨rE, liveExprIn_mask_iff.mpr hrE⟩
    applyRevArgs_ok := fun hm hd hlen hfn hptrs hc hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_applyRevArgs_ok hm0 (fun hle h => extMono hle h) (fun h => extFramed h)
        hd hlen (liveExprIn_mask_iff.mp hfn)
        (fun p hp => let ⟨aE, ha, hRa⟩ := hptrs p hp
          ⟨aE, liveExprIn_mask_iff.mp ha, rcReachMs_mask_iff.mp hRa⟩)
        hc fun r H' m' hst hm' hr =>
          hQ r (lkHeapMaskTwoZone H') m' (msStep_mask hst) ⟨H', hm', rfl⟩ fun hne =>
            let ⟨rE, hrE⟩ := hr hne; ⟨rE, liveExprIn_mask_iff.mpr hrE⟩
    mkAppSlice_buf_ok := fun hm hd hlen hfn hptrs hsc hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_mkAppSlice_buf_ok hm0 (fun hle h => extMono hle h) (fun h => extFramed h)
        hd hlen (liveExprIn_mask_iff.mp hfn)
        (fun p hp => let ⟨aE, ha, hRa⟩ := hptrs p hp
          ⟨aE, liveExprIn_mask_iff.mp ha, rcReachMs_mask_iff.mp hRa⟩)
        hsc fun r H' m' hst hm' hr =>
          hQ r (lkHeapMaskTwoZone H') m' (msStep_mask hst) ⟨H', hm', rfl⟩ fun hne =>
            let ⟨rE, hrE⟩ := hr hne; ⟨rE, liveExprIn_mask_iff.mpr hrE⟩
    mkAppSlice_objVec_ok := fun htok hm hfn hptrs hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_mkAppSlice_objVec_ok htok hm0 (fun hle h => extMono hle h)
        (fun h => extFramed h) (liveExprIn_mask_iff.mp hfn)
        (fun p hp => let ⟨aE, ha, hRa⟩ := hptrs p hp
          ⟨aE, liveExprIn_mask_iff.mp ha, rcReachMs_mask_iff.mp hRa⟩)
        fun r H' m' hst hm' hr =>
          hQ r (lkHeapMaskTwoZone H') m' (msStep_mask hst) ⟨H', hm', rfl⟩ fun hne =>
            let ⟨rE, hrE⟩ := hr hne; ⟨rE, liveExprIn_mask_iff.mpr hrE⟩
    toProjIdx_ok := fun hm hi hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_toProjIdx_ok hm0 (liveNatIn_mask_iff.mp hi) hQ
    natSizeInBytes_ok := fun hm hn hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_natSizeInBytes_ok hm0 (liveNatIn_mask_iff.mp hn) hQ
    checkNatSize_ok := fun hm hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_checkNatSize_ok hm0 fun r m' hm' => hQ r m' ⟨H0, hm', rfl⟩
    natToU64Sat_ok := fun hm hn hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_natToU64Sat_ok hm0 (liveNatIn_mask_iff.mp hn) hQ
    natBeq_ok := fun hm ha hb hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_natBeq_ok hm0 (liveNatIn_mask_iff.mp ha) (liveNatIn_mask_iff.mp hb) hQ
    exprToNatVal_ok := fun hm he hRe hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_exprToNatVal_ok hm0 (liveExprIn_mask_iff.mp he) (rcReachMs_mask_iff.mp hRe)
        fun r hr => hQ r fun hr0 =>
          let ⟨n, hn, hRn⟩ := hr hr0
          ⟨n, liveNatIn_mask_iff.mpr hn, rcReachMs_mask_iff.mpr hRn⟩
    natSucc_ok := fun hm hv hRv hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_natSucc_ok hm0 (fun hle h => extMono hle h) (fun h => extFramed h)
        (liveNatIn_mask_iff.mp hv) (rcReachMs_mask_iff.mp hRv)
        fun r H' m' hst hbr =>
          hQ r (lkHeapMaskTwoZone H') m' (msStep_mask hst)
            (hbr.imp
              (fun ⟨hm', hr⟩ => ⟨⟨H', hm', rfl⟩, fun hne =>
                let ⟨n', hn'⟩ := hr hne; ⟨n', liveNatIn_mask_iff.mpr hn'⟩⟩)
              (fun ⟨hr0, hOv⟩ => ⟨hr0, fun hΓ' hCont =>
                hOv hΓ' fun ec H'' m'' hst'' hm'' =>
                  hCont ec (lkHeapMaskTwoZone H'') m'' (msStep_mask hst'') ⟨H'', hm'', rfl⟩⟩))
    reduceNatBinop_strict_ok := fun hm hv1 hRv1 hv2 hRv2 hSt hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_reduceNatBinop_strict_all_ok hm0 (fun hle h => extMono hle h)
        (fun h => extFramed h)
        (liveNatIn_mask_iff.mp hv1) (rcReachMs_mask_iff.mp hRv1)
        (liveNatIn_mask_iff.mp hv2) (rcReachMs_mask_iff.mp hRv2) hSt
        fun r H' m' hst hm' hr =>
          hQ r (lkHeapMaskTwoZone H') m' (msStep_mask hst) ⟨H', hm', rfl⟩ fun hne =>
            let ⟨rE, hrE, h234⟩ := hr hne; ⟨rE, liveExprIn_mask_iff.mpr hrE, h234⟩
    reduceNatBinop_checked_ok := fun hm hv1 hRv1 hv2 hRv2 h24 hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_reduceNatBinop_checked_compiled_ok hm0 (fun hle h => extMono hle h)
        (fun h => extFramed h)
        (liveNatIn_mask_iff.mp hv1) (rcReachMs_mask_iff.mp hRv1)
        (liveNatIn_mask_iff.mp hv2) (rcReachMs_mask_iff.mp hRv2) h24
        fun r H' m' hst hbr =>
          hQ r (lkHeapMaskTwoZone H') m' (msStep_mask hst)
            (hbr.imp
              (fun ⟨hm', hr⟩ => ⟨⟨H', hm', rfl⟩, fun hne =>
                let ⟨n, hn⟩ := hr hne; ⟨n, liveExprIn_mask_iff.mpr hn⟩⟩)
              (fun ⟨hr0, hOv⟩ => ⟨hr0, fun hΓ' hCont =>
                hOv hΓ' fun ec H'' m'' hst'' hm'' =>
                  hCont ec (lkHeapMaskTwoZone H'') m'' (msStep_mask hst'') ⟨H'', hm'', rfl⟩⟩))
    getCountArg_ok := fun hm hn hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_getCountArg_ok hm0 (liveNatIn_mask_iff.mp hn) fun kOut H' m' hext hm' hk =>
        hQ kOut (lkHeapMaskTwoZone H') m' (lkHeapExt_mask hext) ⟨H', hm', rfl⟩ hk
    nameIsNatOp_ok := fun hm hnm hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_nameIsNatOp_ok hm0 (liveNameIn_mask_iff.mp hnm) hQ
    isNatZero_ok := fun hm he hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_isNatZero_ok hm0 (liveExprIn_mask_iff.mp he) hQ
    isNatSucc_ok := fun hm he hRe hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_isNatSucc_ok hm0 (fun hle h => extMono hle h) (fun h => extFramed h)
        (liveExprIn_mask_iff.mp he) (rcReachMs_mask_iff.mp hRe)
        fun r H' m' hst hm' hr =>
          hQ r (lkHeapMaskTwoZone H') m' (msStep_mask hst) ⟨H', hm', rfl⟩ fun hne =>
            let ⟨rE, hrE⟩ := hr hne; ⟨rE, liveExprIn_mask_iff.mpr hrE⟩
    natLitToCtor_ok := fun hm he hRe hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_natLitToCtor_ok hm0 (fun hle h => extMono hle h) (fun h => extFramed h)
        (liveExprIn_mask_iff.mp he) (rcReachMs_mask_iff.mp hRe)
        fun r H' m' hst hm' hr =>
          hQ r (lkHeapMaskTwoZone H') m' (msStep_mask hst) ⟨H', hm', rfl⟩ fun hne =>
            let ⟨rE, hrE⟩ := hr hne; ⟨rE, liveExprIn_mask_iff.mpr hrE⟩
    isStrOfList_ok := fun hm hs hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_isStrOfList_ok hm0 (liveExprIn_mask_iff.mp hs) hQ
    strLitToCtor_ok := fun hm he hRe hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_strLitToCtor_ok hm0 (fun hle h => extMono hle h) (fun h => extFramed h)
        (liveExprIn_mask_iff.mp he) (rcReachMs_mask_iff.mp hRe)
        fun r H' m' hst hm' hr =>
          hQ r (lkHeapMaskTwoZone H') m' (msStep_mask hst) ⟨H', hm', rfl⟩ fun hne =>
            let ⟨rE, hrE⟩ := hr hne; ⟨rE, liveExprIn_mask_iff.mpr hrE⟩
    isEagerReduce_ok := fun hm he hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_isEagerReduce_ok hm0 (liveExprIn_mask_iff.mp he) hQ
    isBoolTrue_ok := fun hm he hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_isBoolTrue_ok hm0 (liveExprIn_mask_iff.mp he) hQ
    isQuotName_ok := fun hm hnm hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_isQuotName_ok hm0 (liveNameIn_mask_iff.mp hnm) hQ
    isCtorApp_ok := fun hm he hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_isCtorApp_ok hm0 (liveExprIn_mask_iff.mp he) hQ
    isDelta_ok := fun hm he hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_isDelta_ok hm0 (liveExprIn_mask_iff.mp he) fun ci hci => hQ ci fun hci0 =>
        let ⟨⟨cinfo, hciL, hRci⟩, hfn⟩ := hci hci0
        ⟨⟨cinfo, liveCInfoIn_mask_iff.mpr hciL, rcReachMs_mask_iff.mpr hRci⟩, hfn⟩
    nameEq_ok := fun hm ha hb hQ => by
      rcases hm with ⟨H0, hm0, rfl⟩
      exact msReach_nameEq_ok hm0 (liveNameIn_mask_iff.mp ha) (liveNameIn_mask_iff.mp hb) hQ }

/-- **Complete Part 3/4 (`TcMsExprOps`, ALL `56/56` Fields including `#153/153`
`reduceNatBinop_checked_ok`)** over `SfTcMemSafeInvAtMemReachClean cfg Ψ` directly inside closed
zero-mock `sfMpzBoundLeCompiledEnv Ψ` (100% backwards-compatible specialization)! -/
theorem sfMpzBoundLe_exprOps_compiled (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv)
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachErrZeroOk cfg Ψ) :
    TcMsExprOps cfg.R_env cfg.rt cfg.pool cfg.tc
      (SfTcMemSafeInvAtMemReachClean cfg Ψ) (sfMpzBoundLeCompiledEnv Ψ) :=
  sfMpzBoundLe_exprOps_compiled_rawExt cfg AllocMap.empty (sfDefaultHooksExtInv cfg Ψ)
    (fun hle h => sfDefaultHooksExtInv_mono hle h) (fun h => sfDefaultHooksExtInv_framed h) Ψ
    (fun hp => sfMemSafeAccelReachErrZeroOk_to_ext hp (hAcc hp))

/-! ## 2. Unified `153/153` `TcMemSafeLower` & Closed `725`-Fn `Func.wpRoInd` Capstones -/

/-- **Parametric `4/4`-Part `TcMemSafeLower` Assembly (ALL `153/153` Fields!)** over
`SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv` inside closed zero-mock
`sfMpzBoundLeCompiledEnv Ψ`! -/
theorem sfMpzBoundLe_lowerOps_compiled_rawExt (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (Ψ : CodeSpecEnv)
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachExtOk cfg Ψ rawBase extInv) :
    TcMemSafeLower cfg.R_env cfg.rt cfg.pool cfg.st cfg.tc cfg.M
      (SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv) (sfMpzBoundLeCompiledEnv Ψ) :=
  { inv := sfMpzBoundLe_invOps_compiled_rawExt cfg rawBase extInv
      (fun hle h => extMono hle h) (fun h => extFramed h) Ψ
    vl := sfMpzBoundLe_vecLctxOps_compiled_rawExt cfg rawBase extInv
      (fun hle h => extMono hle h) (fun h => extFramed h) Ψ
    expr := sfMpzBoundLe_exprOps_compiled_rawExt cfg rawBase extInv
      (fun hle h => extMono hle h) (fun h => extFramed h) Ψ hAcc
    env := sfMpzBoundLe_envOps_compiled_rawExt cfg rawBase extInv Ψ }

/-- **Unified `4/4`-Part `TcMemSafeLower` Assembly (ALL `153/153` Fields!)** over reachable-only
MPZ invariant `SfTcMemSafeInvAtMemReachClean cfg Ψ` inside closed zero-mock
`sfMpzBoundLeCompiledEnv Ψ` (100% backwards-compatible specialization)! -/
theorem sfMpzBoundLe_lowerOps_compiled (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv)
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachErrZeroOk cfg Ψ) :
    TcMemSafeLower cfg.R_env cfg.rt cfg.pool cfg.st cfg.tc cfg.M
      (SfTcMemSafeInvAtMemReachClean cfg Ψ) (sfMpzBoundLeCompiledEnv Ψ) :=
  sfMpzBoundLe_lowerOps_compiled_rawExt cfg AllocMap.empty (sfDefaultHooksExtInv cfg Ψ)
    (fun hle h => sfDefaultHooksExtInv_mono hle h) (fun h => sfDefaultHooksExtInv_framed h) Ψ
    (fun hp => sfMemSafeAccelReachErrZeroOk_to_ext hp (hAcc hp))

/-- **Closed `Func.wp` Total Memory-Safety Induction Theorem (`lkTcFullMemSafe_reach_closed`)**:
fires `lkTcFullMemSafe_ind` across ALL `153/153` fields over closed zero-mock
`sfMpzBoundLeCompiledEnv Ψ` with ZERO MPZ boundary hypotheses! -/
theorem lkTcFullMemSafe_reach_closed (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv)
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachErrZeroOk cfg Ψ) :
    ∀ fl : Nat, TcMemSafeAt cfg.R_env cfg.rt cfg.tc cfg.M
      (SfTcMemSafeInvAtMemReachClean cfg Ψ) (sfMpzBoundLeCompiledEnv Ψ) fl :=
  lkTcFullMemSafe_ind (sfMpzBoundLe_lowerOps_compiled cfg Ψ hAcc)

/-- **Plain-Mode (`cfg.hooks = 0#64`) Zero-Callback Total Memory-Safety Induction Theorem**:
fires `lkTcFullMemSafe_ind` with ZERO Mode-V callback hypothesis and ZERO MPZ boundary hyp! -/
theorem lkTcFullMemSafe_reach_plain (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv)
    (hPlain : cfg.hooks = 0#64) :
    ∀ fl : Nat, TcMemSafeAt cfg.R_env cfg.rt cfg.tc cfg.M
      (SfTcMemSafeInvAtMemReachClean cfg Ψ) (sfMpzBoundLeCompiledEnv Ψ) fl :=
  lkTcFullMemSafe_reach_closed cfg Ψ (fun h => absurd hPlain h)

/-- **Closed `725`-Fn `Func.wpRoInd` Total Memory-Safety for `lk_tc_whnf`** directly inside
`sfMpzBoundLeClosedEnv ro Ψ` (`0` mocks, `0` externs, `0` exits, `0` boundary hypotheses)! -/
theorem sfMpzBoundLe_whnf_closed_wpRoInd {ro : RoState} {cfg : SfTcMemSafeCfg} {Ψ : CodeSpecEnv}
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachErrZeroOk cfg Ψ)
    {H R A F d k e eE m Q}
    (hm : SfTcMemSafeInvAtMemReachClean cfg Ψ H R A F d k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachClean cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    Func.wpRoInd ro (sfMpzBoundLeClosedEnv ro Ψ) Ψ lk_tc_whnf.body
      (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) :=
  wpRoInd_env_lift_top (sfMpzBoundLeRec_envSub_closed ro Ψ)
    (func_wp_to_wpRoInd
      (lkTcFullRec_whnf_totalMemSafe (sfMpzBoundLe_lowerOps_compiled cfg Ψ hAcc) hm he hRe hQ))

/-- **Closed `725`-Fn `Func.wpRoInd` Total Memory-Safety for `lk_tc_infer`** directly inside
`sfMpzBoundLeClosedEnv ro Ψ` (`0` mocks, `0` externs, `0` exits, `0` boundary hypotheses)! -/
theorem sfMpzBoundLe_infer_closed_wpRoInd {ro : RoState} {cfg : SfTcMemSafeCfg} {Ψ : CodeSpecEnv}
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachErrZeroOk cfg Ψ)
    {H R A F d k e eE m Q}
    (hm : SfTcMemSafeInvAtMemReachClean cfg Ψ H R A F d k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachClean cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    Func.wpRoInd ro (sfMpzBoundLeClosedEnv ro Ψ) Ψ lk_tc_infer.body
      (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) :=
  wpRoInd_env_lift_top (sfMpzBoundLeRec_envSub_closed ro Ψ)
    (func_wp_to_wpRoInd
      (lkTcFullRec_infer_totalMemSafe (sfMpzBoundLe_lowerOps_compiled cfg Ψ hAcc) hm he hRe hQ))

/-- **Closed `725`-Fn `Func.wpRoInd` Total Memory-Safety for `lk_tc_is_def_eq`** directly inside
`sfMpzBoundLeClosedEnv ro Ψ` (`0` mocks, `0` externs, `0` exits, `0` boundary hypotheses)! -/
theorem sfMpzBoundLe_isDefEq_closed_wpRoInd {ro : RoState} {cfg : SfTcMemSafeCfg} {Ψ : CodeSpecEnv}
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachErrZeroOk cfg Ψ)
    {H R A F d k t s tE sE m Q}
    (hm : SfTcMemSafeInvAtMemReachClean cfg Ψ H R A F d k m)
    (ht : LiveExprIn H t tE) (hRt : RcReachMs cfg.R_env R H t)
    (hsE : LiveExprIn H s sE) (hRs : RcReachMs cfg.R_env R H s)
    (hQ : ∀ res H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachClean cfg Ψ H' R A F d k m' → Q (res, ()) m') :
    Func.wpRoInd ro (sfMpzBoundLeClosedEnv ro Ψ) Ψ lk_tc_is_def_eq.body
      (cfg.tc, t, s, ()) m Q (fun _ _ _ _ => False) :=
  wpRoInd_env_lift_top (sfMpzBoundLeRec_envSub_closed ro Ψ)
    (func_wp_to_wpRoInd
      (lkTcFullRec_isDefEq_totalMemSafe (sfMpzBoundLe_lowerOps_compiled cfg Ψ hAcc)
        hm ht hRt hsE hRs hQ))

/-- **Closed `725`-Fn `Func.wpRoInd` Total Memory-Safety for `lk_tc_check`** directly inside
`sfMpzBoundLeClosedEnv ro Ψ` (`0` mocks, `0` externs, `0` exits, `0` boundary hypotheses)! -/
theorem sfMpzBoundLe_check_closed_wpRoInd {ro : RoState} {cfg : SfTcMemSafeCfg} {Ψ : CodeSpecEnv}
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachErrZeroOk cfg Ψ)
    {H R A F d k e lp eE lps m Q}
    (hm : SfTcMemSafeInvAtMemReachClean cfg Ψ H R A F d k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hlp : LiveLpsIn H lp lps) (hRlp : HeapReach H (rcSupp cfg.R_env) lp)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachClean cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    Func.wpRoInd ro (sfMpzBoundLeClosedEnv ro Ψ) Ψ lk_tc_check.body
      (cfg.tc, e, lp, ()) m Q (fun _ _ _ _ => False) :=
  wpRoInd_env_lift_top (sfMpzBoundLeRec_envSub_closed ro Ψ)
    (func_wp_to_wpRoInd
      (lkTcFullRec_check_totalMemSafe (sfMpzBoundLe_lowerOps_compiled cfg Ψ hAcc)
        hm he hRe hlp hRlp hQ))

/-- **Closed `725`-Fn `Func.wpRoInd` Total Memory-Safety for `lk_tc_ensure_sort_core`** directly
inside `sfMpzBoundLeClosedEnv ro Ψ` (`0` mocks, `0` externs, `0` exits, `0` boundary hyps)! -/
theorem sfMpzBoundLe_ensureSortCore_closed_wpRoInd {ro : RoState} {cfg : SfTcMemSafeCfg}
    {Ψ : CodeSpecEnv} (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachErrZeroOk cfg Ψ)
    {H R A F d k e s eE m Q}
    (hm : SfTcMemSafeInvAtMemReachClean cfg Ψ H R A F d k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hsL : LkLiveObjAtH H s) (hRs : s = 0#64 ∨ RcReachMs cfg.R_env R H s)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachClean cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') :
    Func.wpRoInd ro (sfMpzBoundLeClosedEnv ro Ψ) Ψ lk_tc_ensure_sort_core.body
      (cfg.tc, e, s, ()) m Q (fun _ _ _ _ => False) :=
  wpRoInd_env_lift_top (sfMpzBoundLeRec_envSub_closed ro Ψ)
    (func_wp_to_wpRoInd
      (lkTcFullRec_ensureSortCore_totalMemSafe (sfMpzBoundLe_lowerOps_compiled cfg Ψ hAcc)
        hm he hRe hsL hRs hQ))

/-- **Closed `725`-Fn `Func.wpRoInd` Total Memory-Safety for `lk_tc_ensure_sort`** directly inside
`sfMpzBoundLeClosedEnv ro Ψ` (`0` mocks, `0` externs, `0` exits, `0` boundary hypotheses)! -/
theorem sfMpzBoundLe_ensureSort_closed_wpRoInd {ro : RoState} {cfg : SfTcMemSafeCfg}
    {Ψ : CodeSpecEnv} (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachErrZeroOk cfg Ψ)
    {H R A F d k e s eE m Q}
    (hm : SfTcMemSafeInvAtMemReachClean cfg Ψ H R A F d k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hsL : LkLiveObjAtH H s) (hRs : s = 0#64 ∨ RcReachMs cfg.R_env R H s)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachClean cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') :
    Func.wpRoInd ro (sfMpzBoundLeClosedEnv ro Ψ) Ψ lk_tc_ensure_sort.body
      (cfg.tc, e, s, ()) m Q (fun _ _ _ _ => False) :=
  wpRoInd_env_lift_top (sfMpzBoundLeRec_envSub_closed ro Ψ)
    (func_wp_to_wpRoInd
      (lkTcFullRec_ensureSort_totalMemSafe (sfMpzBoundLe_lowerOps_compiled cfg Ψ hAcc)
        hm he hRe hsL hRs hQ))

/-- **Closed `725`-Fn `Func.wpRoInd` Total Memory-Safety for `lk_tc_is_prop`** directly inside
`sfMpzBoundLeClosedEnv ro Ψ` (`0` mocks, `0` externs, `0` exits, `0` boundary hypotheses)! -/
theorem sfMpzBoundLe_isProp_closed_wpRoInd {ro : RoState} {cfg : SfTcMemSafeCfg} {Ψ : CodeSpecEnv}
    (hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachErrZeroOk cfg Ψ)
    {H R A F d k e eE m Q}
    (hm : SfTcMemSafeInvAtMemReachClean cfg Ψ H R A F d k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hQ : ∀ res H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachClean cfg Ψ H' R A F d k m' → Q (res, ()) m') :
    Func.wpRoInd ro (sfMpzBoundLeClosedEnv ro Ψ) Ψ lk_tc_is_prop.body
      (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) :=
  wpRoInd_env_lift_top (sfMpzBoundLeRec_envSub_closed ro Ψ)
    (func_wp_to_wpRoInd
      (lkTcFullRec_isProp_totalMemSafe (sfMpzBoundLe_lowerOps_compiled cfg Ψ hAcc)
        hm he hRe hQ))

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 sfMpzBoundLe_exprOps_compiled_rawExt
#assert_std3 sfMpzBoundLe_exprOps_compiled
#assert_std3 sfMpzBoundLe_lowerOps_compiled_rawExt
#assert_std3 sfMpzBoundLe_lowerOps_compiled
#assert_std3 lkTcFullMemSafe_reach_closed
#assert_std3 lkTcFullMemSafe_reach_plain
#assert_std3 sfMpzBoundLe_whnf_closed_wpRoInd
#assert_std3 sfMpzBoundLe_infer_closed_wpRoInd
#assert_std3 sfMpzBoundLe_isDefEq_closed_wpRoInd
#assert_std3 sfMpzBoundLe_check_closed_wpRoInd
#assert_std3 sfMpzBoundLe_ensureSortCore_closed_wpRoInd
#assert_std3 sfMpzBoundLe_ensureSort_closed_wpRoInd
#assert_std3 sfMpzBoundLe_isProp_closed_wpRoInd

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeTop
