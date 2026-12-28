/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireStage3a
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
# V2 IndObs End-to-End Wire — Stage-3 Telescope, Dup-Scan & Epilogue Lifters (`0` `hNonEasy`)
  (`SingleFile/UnivV2IndObsWireStage3b`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Stage-3 Pure-Data Lifters (`ws3_lift_teleLoop` + call-conjunction combinators):**
   lifts `v2IndCtorTeleLoop (ws3_posEnv Γc ...)` back to real compiled `Γc`
   by threading `v2ObsCtorTypeClean`, `v2ObsEnvSlotsMatch`, `v2ObsLctxAllCdecl`,
   `v2ObsLctxFreshAt`, `v2ObsLctxNoDup`, `v2ObsWireS3CacheReady` (`c2`/`c3` WHNF + all-5-cache
   `c0`..`c4` `.letE`-freedom + `tdCicOk`), and exact `ed.ver` / `td.envVer` tracking
   (`1 ≤ d ≤ 3`). (`ws3DataPost`, `ws3_lift_dupLoop`, `ws3_lift_checkCtorsEnd`, and top-level
   `v2ObsWire_stage3_check_ctors*` live in `UnivV2IndObsWireStage3`.)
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
    throwError "SingleFile.UnivV2IndObsWireStage3b leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireStage3b

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone Core.ProofsCoreAlgLevel2
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open TypeChecker.EngineWpState
open Spec Spec.Model Spec.ModelCastBase
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcDefEqStructWpBase (lc_of_open_fvar)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcFullCicBase (lkExprLC)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSoundCtors UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeTcAdapters
open UnivV2SimpleIndSafeChecks1 UnivV2SimpleIndSafeCheckCtorsBase
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage1Loop
open UnivV2IndObsStage1Walk UnivV2IndObsStage12 UnivV2IndObsStage3Base UnivV2IndObsStage3Pos
open UnivV2IndObsStage3Walk UnivV2IndObsStage3TeleBase UnivV2IndObsStage3Main
open UnivV2IndObsDischargePass5Base (v2Obs_p5_inst1_step)
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe UnivV2IndObsCalleesCloseStages
open UnivV2SoundStepLeafCloseInd
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnfCore
open UnivV2IndObsFieldBridgeC1 UnivV2IndObsFieldBridgeClean
open UnivV2IndObsWireBase UnivV2IndObsWireEnv UnivV2IndObsWireTcVer UnivV2IndObsWirePos
open UnivV2IndObsWireStage3a
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Call-Conjunction & Memory Combinators -/

public section

/-- Drops `ws3_posEnv` wrapper for non-intercepted callees. -/
theorem ws3_posEnv_to_real {Γc : Env}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    {lkenvTmp : LkEnv} {rt pool st0 : BitVec 64}
    {f : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h1 : f ≠ "lk_v2_ind_check_ctors") (h2 : f ≠ "lk_v2_ind_check_type")
    (h3 : f ≠ "lk_v2_ind_check_positivity")
    (h4 : f ≠ "lk_v2_ind_mk_local_for" := by decide)
    (h5 : f ≠ "lk_v2_ind_tc_check" := by decide) (h6 : f ≠ "lk_v2_ind_tc_infer" := by decide)
    (h7 : f ≠ "lk_v2_ind_tc_ensure_sort" := by decide)
    (h : ws3_posEnv Γc tdCicOk lkenvTmp rt pool st0 f as bs xs m Q X) : Γc f as bs xs m Q X := by
  unfold ws3_posEnv at h
  rw [ite_eq_right (fun hc => hc.elim h1 h2), dite_eq_right (fun hc => h3 hc.1),
    dite_eq_right (fun hc => h4 hc.1), dite_eq_right (fun hc => h5 hc.1),
    dite_eq_right (fun hc => h6 hc.1), dite_eq_right (fun hc => h7 hc.1)] at h
  exact h

/-- Conjoins a `ws3_posEnv` 1-result call with a real `Γc` call. -/
theorem ws3_c1_conj {Γc : Env}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    {lkenvTmp : LkEnv} {rt pool st0 : BitVec 64}
    {f : Sym} {as : List Ty} {b : Ty} {xs : Tup Val as} {m : Mem 64}
    {k1 k2 k3 : Val b → Mem 64 → Prop}
    (hConj : v2ObsEnvConj Γc)
    (h1 : f ≠ "lk_v2_ind_check_ctors") (h2 : f ≠ "lk_v2_ind_check_type")
    (h3 : f ≠ "lk_v2_ind_check_positivity")
    (hW : v2Call1 (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st0) f as b xs k1 m)
    (hD : v2Call1 Γc f as b xs k2 m)
    (hK : ∀ r m', k1 r m' → k2 r m' → k3 r m')
    (h4 : f ≠ "lk_v2_ind_mk_local_for" := by decide)
    (h5 : f ≠ "lk_v2_ind_tc_check" := by decide) (h6 : f ≠ "lk_v2_ind_tc_infer" := by decide)
    (h7 : f ≠ "lk_v2_ind_tc_ensure_sort" := by decide) :
    v2Call1 Γc f as b xs k3 m := by
  obtain ⟨Q1, hQ1, hk1⟩ := hW
  have hW' : v2Call1 Γc f as b xs k1 m := ⟨Q1, ws3_posEnv_to_real h1 h2 h3 h4 h5 h6 h7 hQ1, hk1⟩
  obtain ⟨Q, hQ, hk⟩ := v2Obs_call1_conj hConj hW' hD
  exact ⟨Q, hQ, fun r m' hq => let ⟨a, b⟩ := hk r m' hq; hK r.1 m' a b⟩

/-- Conjoins a `ws3_posEnv` 0-result call with a real `Γc` call. -/
theorem ws3_c0_conj {Γc : Env}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    {lkenvTmp : LkEnv} {rt pool st0 : BitVec 64}
    {f : Sym} {as : List Ty} {xs : Tup Val as} {m : Mem 64} {k1 k2 k3 : Mem 64 → Prop}
    (hConj : v2ObsEnvConj Γc)
    (h1 : f ≠ "lk_v2_ind_check_ctors") (h2 : f ≠ "lk_v2_ind_check_type")
    (h3 : f ≠ "lk_v2_ind_check_positivity")
    (hW : v2Call0 (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st0) f as xs k1 m)
    (hD : v2Call0 Γc f as xs k2 m)
    (hK : ∀ m', k1 m' → k2 m' → k3 m')
    (h4 : f ≠ "lk_v2_ind_mk_local_for" := by decide)
    (h5 : f ≠ "lk_v2_ind_tc_check" := by decide) (h6 : f ≠ "lk_v2_ind_tc_infer" := by decide)
    (h7 : f ≠ "lk_v2_ind_tc_ensure_sort" := by decide) :
    v2Call0 Γc f as xs k3 m := by
  obtain ⟨Q1, hQ1, hk1⟩ := hW
  have hW' : v2Call0 Γc f as xs k1 m := ⟨Q1, ws3_posEnv_to_real h1 h2 h3 h4 h5 h6 h7 hQ1, hk1⟩
  obtain ⟨Q, hQ, hk⟩ := v2Obs_call0_conj hConj hW' hD
  exact ⟨Q, hQ, fun _ m' hq => let ⟨a, b⟩ := hk () m' hq; hK m' a b⟩

/-- Conjoins a general `ws3_posEnv` call with a real `Γc` call. -/
theorem ws3_c_conj {Γc : Env}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    {lkenvTmp : LkEnv} {rt pool st0 : BitVec 64}
    {f : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64}
    {k1 k2 k3 : Tup Val bs → Mem 64 → Prop}
    (hConj : v2ObsEnvConj Γc)
    (h1 : f ≠ "lk_v2_ind_check_ctors") (h2 : f ≠ "lk_v2_ind_check_type")
    (h3 : f ≠ "lk_v2_ind_check_positivity")
    (hW : v2Call (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st0) f as bs xs k1 m)
    (hD : v2Call Γc f as bs xs k2 m)
    (hK : ∀ r m', k1 r m' → k2 r m' → k3 r m')
    (h4 : f ≠ "lk_v2_ind_mk_local_for" := by decide)
    (h5 : f ≠ "lk_v2_ind_tc_check" := by decide) (h6 : f ≠ "lk_v2_ind_tc_infer" := by decide)
    (h7 : f ≠ "lk_v2_ind_tc_ensure_sort" := by decide) :
    v2Call Γc f as bs xs k3 m := by
  obtain ⟨Q1, hQ1, hk1⟩ := hW
  obtain ⟨Q2, hQ2, hk2⟩ := hD
  exact ⟨fun r m' => Q1 r m' ∧ Q2 r m', hConj (ws3_posEnv_to_real h1 h2 h3 h4 h5 h6 h7 hQ1) hQ2,
    fun r m' ⟨hq1, hq2⟩ => hK r m' (hk1 r m' hq1) (hk2 r m' hq2)⟩

/-- Drops `ws3_posEnv` wrapper on `"lk_v2_ind_check_positivity"` once `ws3PosGuard` is proved. -/
theorem ws3_pos_unguard {Γc : Env}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    {lkenvTmp : LkEnv} {rt pool st0 st dom : BitVec 64}
    {m : Mem 64} {k : Val i32 → Mem 64 → Prop}
    (hG : ws3PosGuard lkenvTmp rt pool st0 st dom m)
    (hW : v2Call1 (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st0) "lk_v2_ind_check_positivity"
      [i64, i64] i32 (st, dom, ()) k m) :
    v2Call1 Γc "lk_v2_ind_check_positivity" [i64, i64] i32 (st, dom, ()) k m := by
  obtain ⟨Q, hQ, hk⟩ := hW
  unfold ws3_posEnv at hQ
  rw [ite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩] at hQ
  exact ⟨Q, hQ hG, hk⟩

/-- Drops `ws3_posEnv` wrapper on `"lk_v2_ind_mk_local_for"` once `ws3MkLocGuard` is proved. -/
theorem ws3_mkLoc_unguard {Γc : Env}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    {lkenvTmp : LkEnv} {rt pool st0 st pi : BitVec 64}
    {m : Mem 64} {k : Val i64 → Mem 64 → Prop}
    (hG : ws3MkLocGuard rt st0 st m)
    (hW : v2Call1 (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st0) "lk_v2_ind_mk_local_for"
      [i64, i64] i64 (st, pi, ()) k m) :
    v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, pi, ()) k m := by
  obtain ⟨Q, hQ, hk⟩ := hW
  unfold ws3_posEnv at hQ
  rw [ite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩] at hQ
  exact ⟨Q, hQ hG, hk⟩

/-- Drops `ws3_posEnv` wrapper on `"lk_v2_ind_tc_check"` and exposes `ws3TcPostGuard`. -/
theorem ws3_tcCheck_unguard {Γc : Env}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    {lkenvTmp : LkEnv} {rt pool st0 st e lp : BitVec 64} {pfxNm : LkName} {ngIdx : BitVec 64}
    {m : Mem 64} {k : Val i64 → Mem 64 → Prop}
    (hG : ws3TcPreGuard tdCicOk lkenvTmp rt pool st0 st e pfxNm ngIdx true true m)
    (hW : v2Call1 (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st0) "lk_v2_ind_tc_check"
      [i64, i64, i64] i64 (st, e, lp, ()) k m) :
    v2Call1 Γc "lk_v2_ind_tc_check" [i64, i64, i64] i64 (st, e, lp, ())
      (fun r m' => k r m' ∧ ws3TcPostGuard tdCicOk rt pool st0 pfxNm ngIdx (r, ()) m') m := by
  obtain ⟨Q, hQ, hk⟩ := hW; unfold ws3_posEnv at hQ
  rw [ite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
    dite_eq_left ⟨rfl, rfl, rfl⟩] at hQ
  exact ⟨_, hQ pfxNm ngIdx hG, fun ⟨r, ⟨⟩⟩ m' ⟨hq, hp⟩ => ⟨hk (r, ()) m' hq, hp⟩⟩

/-- Drops `ws3_posEnv` wrapper on `"lk_v2_ind_tc_infer"` and exposes `ws3TcPostGuard` +
`ws3TcPostNoLet`. -/
theorem ws3_tcInfer_unguard {Γc : Env}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    {lkenvTmp : LkEnv} {rt pool st0 st e : BitVec 64} {pfxNm : LkName} {ngIdx : BitVec 64}
    {m : Mem 64} {k : Val i64 → Mem 64 → Prop}
    (hG : ws3TcPreGuard tdCicOk lkenvTmp rt pool st0 st e pfxNm ngIdx false true m)
    (hW : v2Call1 (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st0) "lk_v2_ind_tc_infer"
      [i64, i64] i64 (st, e, ()) k m) :
    v2Call1 Γc "lk_v2_ind_tc_infer" [i64, i64] i64 (st, e, ())
      (fun r m' => k r m' ∧ ws3TcPostGuard tdCicOk rt pool st0 pfxNm ngIdx (r, ()) m' ∧
        ws3TcPostNoLet rt (r, ()) m') m := by
  obtain ⟨Q, hQ, hk⟩ := hW; unfold ws3_posEnv at hQ
  rw [ite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
    dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩] at hQ
  exact ⟨_, hQ pfxNm ngIdx hG, fun ⟨r, ⟨⟩⟩ m' ⟨hq, hp, hn⟩ => ⟨hk (r, ()) m' hq, hp, hn⟩⟩

/-- Drops `ws3_posEnv` wrapper on `"lk_v2_ind_tc_ensure_sort"` and exposes `ws3TcPostGuard`. -/
theorem ws3_tcEnsureSort_unguard {Γc : Env}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    {lkenvTmp : LkEnv} {rt pool st0 st e : BitVec 64} {pfxNm : LkName} {ngIdx : BitVec 64}
    {m : Mem 64} {k : Val i64 → Mem 64 → Prop}
    (hG : ws3TcPreGuard tdCicOk lkenvTmp rt pool st0 st e pfxNm ngIdx false false m)
    (hW : v2Call1 (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st0) "lk_v2_ind_tc_ensure_sort"
      [i64, i64] i64 (st, e, ()) k m) :
    v2Call1 Γc "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, e, ())
      (fun r m' => k r m' ∧ ws3TcPostGuard tdCicOk rt pool st0 pfxNm ngIdx (r, ()) m') m := by
  obtain ⟨Q, hQ, hk⟩ := hW; unfold ws3_posEnv at hQ
  rw [ite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
    dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩] at hQ
  exact ⟨_, hQ pfxNm ngIdx hG, fun ⟨r, ⟨⟩⟩ m' ⟨hq, hp⟩ => ⟨hk (r, ()) m' hq, hp⟩⟩

/-- Builds `ws3TcPreGuard` from any `v2IndTcPre` state + Stage-3 pure-data/cache invariants. -/
theorem ws3_mk_tcPreGuard {st rt pool envRaw stRaw lh ln e : BitVec 64} {te : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {lkenvTmp : LkEnv} {pfxNm : LkName} {ngIdx : BitVec 64}
    {eE : LkExpr} {chkClosed chkNoLit : Bool} {F : Mem 64 → Prop} {m : Mem 64}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m)
    (hLive : LiveExprIn H e eE) (hNl : v2ObsExprNoLet eE = true)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenvTmp) (hMeta : v2ObsEnvMetaMatch ed lkenvTmp)
    (hCd : v2ObsLctxAllCdeclNoLet H lctxN) (hFr : v2ObsLctxFreshAt pfxNm ngIdx H lctxN)
    (hNd : v2ObsLctxNoDup H lctxN)
    (hCl : chkClosed = true → lkExprLC eE ∧ eE.structHasFVar = false ∧
      eE.structHasExprMVar = false ∧ eE.structHasLevelMVar = false)
    (hNlit : chkNoLit = true → v2ObsExprNoLit eE = true)
    (hRdy : v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H envRaw ed lctxN td) :
    ws3TcPreGuard tdCicOk lkenvTmp rt pool st st e pfxNm ngIdx chkClosed chkNoLit m := by
  have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨rfl, envRaw, stRaw, lh, H, ext, ed, td, lctxN, eE, _, _, _,
    (by unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem sfCtxMem at hm; fperm hm),
    lkTwoZoneExt_to_liveHeapInv (by fperm hm) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1,
    hPre.2.2.2.1, hPre.2.2.2.2.1, hPre.2.2.2.2.2.2.2.1, hLive,
    (by unfold v2IndTcSliceMem at hm; fperm hm), (by unfold v2IndTcSliceMem at hm; fperm hm),
    hSlot, hMeta, hCd, hFr, hNd, hNl, hCl, hNlit, hRdy⟩

/-- Extracts `v2ObsWireS3CacheReady` from `ws3TcPostGuard` at any `v2IndTcPost` state. -/
theorem ws3_tcPostGuard_extract {st rt pool envRaw stRaw lh ln r : BitVec 64} {te' : BitVec 32}
    {H H' : LkHeapMap} {ext ext' : AllocMap} {ed : LkDecodeEnvData} {td' : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {pfxNm : LkName} {ngIdx : BitVec 64}
    {F : Mem 64 → Prop} {m' : Mem 64}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    (hrNe : r ≠ 0#64)
    (hPost : v2IndTcPost st rt pool envRaw stRaw lh ln r te' H H' ext ext' ed td' lctxN rest F m')
    (hPg : ws3TcPostGuard tdCicOk rt pool st pfxNm ngIdx (r, ()) m') :
    v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H' envRaw ed lctxN td' := by
  have hm' := hPost.2.2.2.2.2.2.2.2.2
  exact hPg hrNe envRaw stRaw lh H' ext' ed td' lctxN _ _ _
    (by unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem sfCtxMem at hm'; fperm hm')
    (lkTwoZoneExt_to_liveHeapInv (by fperm hm') hPost.2.2.2.2.2.2.1.1.2.2.2.2.2.1)
    hPost.2.1 hPost.2.2.1 hPost.2.2.2.2.2.1
    (by unfold v2IndTcSliceMem at hm'; fperm hm') (by unfold v2IndTcSliceMem at hm'; fperm hm')

/-- Lifts a read-only 1-result call from `ws3_posEnv` to `Γc`. -/
theorem ws3_ro1 {Γc : Env}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    {lkenvTmp : LkEnv} {rt pool st0 : BitVec 64}
    {f : Sym} {as : List Ty} {b : Ty} {xs : Tup Val as} {m : Mem 64}
    {k1 k2 : Val b → Mem 64 → Prop}
    (hConj : v2ObsEnvConj Γc)
    (h1 : f ≠ "lk_v2_ind_check_ctors") (h2 : f ≠ "lk_v2_ind_check_type")
    (h3 : f ≠ "lk_v2_ind_check_positivity")
    (hW : v2Call1 (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st0) f as b xs k1 m)
    (hRo : v2Call1 Γc f as b xs (fun _ m' => m' = m) m)
    (hK : ∀ r, k1 r m → k2 r m)
    (h4 : f ≠ "lk_v2_ind_mk_local_for" := by decide)
    (h5 : f ≠ "lk_v2_ind_tc_check" := by decide) (h6 : f ≠ "lk_v2_ind_tc_infer" := by decide)
    (h7 : f ≠ "lk_v2_ind_tc_ensure_sort" := by decide) :
    v2Call1 Γc f as b xs k2 m :=
  ws3_c1_conj hConj h1 h2 h3 hW hRo (fun r _m' h1' h2' => h2' ▸ hK r (h2' ▸ h1')) h4 h5 h6 h7

/-- Specializes `v2Rd64` using an exact `cell64` witness. -/
theorem ws3_rd64_eq {a v : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    {k1 k2 : BitVec 64 → Mem 64 → Prop}
    (hm : (cell64 a v ⋆ F) m) (h1 : v2Rd64 a k1 m) (hK : k1 v m → k2 v m) :
    v2Rd64 a k2 m := by
  obtain ⟨v1, F1, hm1, hk1⟩ := h1
  have hEq : v1 = v := Option.some.inj ((loadVal_cell64 hm1).symm.trans (loadVal_cell64 hm))
  subst v1; exact ⟨v, F, hm, hK hk1⟩

/-- Specializes `v2Rd32` using an exact `cell (t := i32)` witness. -/
theorem ws3_rd32_eq {a : BitVec 64} {v : BitVec 32} {F : Mem 64 → Prop} {m : Mem 64}
    {k1 k2 : BitVec 32 → Mem 64 → Prop}
    (hm : (cell (t := i32) a v ⋆ F) m) (h1 : v2Rd32 a k1 m) (hK : k1 v m → k2 v m) :
    v2Rd32 a k2 m := by
  obtain ⟨v1, F1, hm1, hk1⟩ := h1
  have hEq : v1 = v :=
    v2Obs_cell_eq_of_sep (t := i32) hm1 hm (by decide) fun x y hxy => by
      have h := congrArg (scalarFromBytes i32) hxy
      rwa [scalarFromBytes_toBytes i32 rfl, scalarFromBytes_toBytes i32 rfl] at h
  subst v1; exact ⟨v, F, hm, hK hk1⟩

/-- Updates a `v2Wr64` cell while preserving the exact spatial frame. -/
theorem ws3_wr64_exact {a old v : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    {k1 k2 : Mem 64 → Prop}
    (hm : (cell64 a old ⋆ F) m) (h1 : v2Wr64 a v k1 m)
    (hK : ∀ m', (cell64 a v ⋆ F) m' → k1 m' → k2 m') : v2Wr64 a v k2 m := by
  obtain ⟨old1, F1, hm1, hk1⟩ := h1
  obtain ⟨mA, mF, hu, hd, hmA, hmF⟩ := sep_iff.mp hm
  obtain ⟨mA1, mF1, hu1, hd1, hmA1, hmF1⟩ := sep_iff.mp hm1
  have hEqOld : old1 = old := Option.some.inj ((loadVal_cell64 hm1).symm.trans (loadVal_cell64 hm))
  subst old1
  have hEqA : mA1 = mA := hmA1.symm.trans hmA
  subst hEqA
  have hEqF : mF1 = mF := by
    apply ExtHashMap.ext_getElem?; intro p
    by_cases hpa : p ∈ mA1
    · have h1' : p ∉ mF1 := fun hf => by
        have hi : p ∈ mA1.inter mF1 := ExtHashMap.mem_inter_iff.mpr ⟨hpa, hf⟩
        rw [hd1] at hi; exact absurd hi (by simp)
      have h2' : p ∉ mF := fun hf => by
        have hi : p ∈ mA1.inter mF := ExtHashMap.mem_inter_iff.mpr ⟨hpa, hf⟩
        rw [hd] at hi; exact absurd hi (by simp)
      rw [ExtHashMap.getElem?_eq_none h1', ExtHashMap.getElem?_eq_none h2']
    · have haNone : mA1[p]? = none := ExtHashMap.getElem?_eq_none hpa
      have huEq := congrArg (fun mp => mp[p]?) (hu1.trans hu.symm)
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, haNone, Option.or_none,
        ExtHashMap.union_eq, ExtHashMap.getElem?_union, haNone, Option.or_none] at huEq
      exact huEq
  subst hEqF
  refine ⟨old, Eq mF1, sep_iff.mpr ⟨mA1, mF1, hu, hd, hmA, rfl⟩, fun m' hm' => ?_⟩
  obtain ⟨mA', mF', hu', hd', hmA', rfl⟩ := sep_iff.mp hm'
  exact hK m' (sep_iff.mpr ⟨mA', mF1, hu', hd', hmA', hmF⟩)
    (hk1 m' (sep_iff.mpr ⟨mA', mF1, hu', hd', hmA', hmF1⟩))

/-- Reachability of a non-nil `lctx` head pointer in its own bag. -/
theorem ws3_lctx_lh_reach {H : LkHeapMap} {lh : BitVec 64} {lctxN : List (BitVec 64)}
    (hLctx : LiveLctxChainMemSafe H lctxN lh) (hne : lh ≠ 1#64) :
    HeapReach H (rcSupp (v2BagOfOptPtr lh)) lh := by
  cases hLctx with
  | nil => exact absurd rfl hne
  | cons _ hc _ _ =>
    exact TwoZoneReach.root (by
      simp only [rcSupp, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
      simp only [bagSingle, ↓reduceIte]; omega)

end

private theorem ws3_lctxAllCdeclNoLet_of_mkLocalFor {H H1 : LkHeapMap}
    {pfxNm : LkName} {ngIdx lh lh1 : BitVec 64} {lctxN lctxN1 : List (BitVec 64)}
    {domE : LkExpr} {S : BitVec 64 → Prop}
    (hLe : LkHeapLeOn (HeapReach H S) H H1) (hWf1 : LkHeapWf H1)
    (hLctx0 : LiveLctxChainMemSafe H lctxN lh)
    (hLhR0 : lh ≠ 1#64 → HeapReach H S lh)
    (hFrL : v2ObsLctxFreshAt pfxNm ngIdx H lctxN)
    (hCd : v2ObsLctxAllCdeclNoLet H lctxN)
    (hDomNl : v2ObsExprNoLet domE = true)
    (hPush : lctxN1 = lh1 :: lctxN)
    (hTy : v2ObsLctxFvarTy H1 lctxN1 (.num pfxNm ngIdx.toNat) domE) :
    v2ObsLctxAllCdeclNoLet H1 lctxN1 := by
  subst hPush
  have hCdTail := v2Obs_lctxAllCdeclNoLet_mono hLe hLctx0 hLhR0 hCd
  have hFrTail := v2ObsLctxFreshAt_mono hLe hWf1 hLctx0 hLhR0 (Nat.le_refl _) hFrL
  obtain ⟨q, dp, np, ip, fp, up, tp, idx, un, bi, hq, hc, hcD, hi, hf, hu, ht⟩ := hTy
  rcases List.mem_cons.mp hq with rfl | htl
  · exact v2Obs_lctxAllCdeclNoLet_push ⟨dp, np, _, hc, ip, fp, up, tp, _, domE, hcD, ht, hDomNl⟩
      hCdTail
  · have hlt := hFrTail q htl dp np _ (.num pfxNm ngIdx.toNat) hc
      (Or.inl ⟨ip, fp, up, tp, idx, un, domE, bi, hcD, hi, hf, hu, ht⟩) ngIdx.toNat rfl
    omega

/-! ## 2. Pure-Data Lift Helpers (`DupLoop`, `FieldUniv`, `CheckCtorsEnd`) -/

public section

/-- Wraps `v2_pos_dec_extra_step` into a typed `v2Call` for clean `ws3_c_conj` conjunction. -/
theorem ws3_dec_step_call {Γc : Env} {st rt pool envRaw stRaw lh ln p : BitVec 64}
    {te : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {rest : Bag}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec) (hp : p ≠ 0#64)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr p) rest) F m) :
    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, p, ())
      (fun _ m' => ∃ H',
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
          (bagAdd (v2BagOfOptPtr lh) rest))))) H H' ∧
        v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN rest F m') m :=
  ⟨_, v2_pos_dec_extra_step hDec hp hPre fun _ H' _ hLe hPre' => ⟨H', hLe, hPre'⟩,
    fun _ _ h => h⟩

/-- Wraps `v2Obs_p5_inst1_step` into a typed `v2Call1` for clean `ws3_c1_conj` conjunction. -/
theorem ws3_inst1_step_call {Γc : Env} {st rt pool envRaw stRaw lh ln bd a : BitVec 64}
    {te : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {rest : Bag}
    {bdE aE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64}
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m)
    (hBdL : LiveExprIn H bd bdE)
    (hBdR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))))
      bd)
    (hAL : LiveExprIn H a aE)
    (hAR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))))
      a) :
    v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, a, ())
      (fun nxt m' => ∃ H',
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
          (bagAdd (v2BagOfOptPtr lh) rest))))) H H' ∧
        (nxt ≠ 0#64 → LiveExprIn H' nxt (bdE.instantiatePure 0 [aE] false)) ∧
        v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN
          (bagAdd (v2BagOfOptPtr nxt) rest) F m') m :=
  ⟨_, v2Obs_p5_inst1_step hInst hPre hBdL hBdR hAL hAR fun _ H' _ hLe hL hPre' =>
    ⟨H', hLe, hL, hPre'⟩, fun _ _ h => h⟩

/-- Wraps `v2_pos_inc_step` into a typed `v2Call0` for clean `ws3_c0_conj` conjunction. -/
theorem ws3_inc_step_call {Γc : Env} {st rt pool envRaw stRaw lh ln p : BitVec 64}
    {te : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {rest : Bag}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hInc : Γc.Has "lk_inc" lkIncSpec) (hp : p ≠ 0#64)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m)
    (hObj : UnivTcWhnfDeepWpBase.LkLiveObjAtH H p)
    (hReach : p = 0#64 ∨ isTaggedScalar p = true ∨
      HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) p) :
    v2Call0 Γc "lk_inc" [i64] (p, ())
      (fun m' =>
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))))
          H (H.incAtN p 1) ∧
        v2IndTcPre st rt pool envRaw stRaw lh ln te (H.incAtN p 1) ext ed td lctxN
          (bagAdd (v2BagOfOptPtr p) rest) F m') m :=
  ⟨_, v2_pos_inc_step hInc hp hPre hObj hReach fun _ hLe hPre' => ⟨hLe, hPre'⟩,
    fun _ _ h => h⟩

end

private theorem ws3_lift_fieldUniv {Γc : Env}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop} {lkenvTmp : LkEnv}
    {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx ngIdx nindices lparams origTy ctors
      rl rn ds : BitVec 64} {te isImp hasPrj hasLE : BitVec 32}
    {par ta seen lctxN : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {Rown : Bag}
    {uRes uF : LkLevel} {F : Mem 64 → Prop} {m : Mem 64}
    {onOk1 onOk2 : Mem 64 → Prop} {onErr1 onErr2 : BitVec 32 → Mem 64 → Prop}
    (hConj : v2ObsEnvConj Γc)
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hGeq : Γc.Has "lk_level_is_geq" v2LevelIsGeqSpec)
    (hNorm0 : Γc.Has "lk_level_normalizes_to_zero" lkLevelNormalizesToZeroSpec)
    (hDsNe : ds ≠ 0#64) (hDsL : LiveExprIn H ds (.sort uF))
    (hRlL : LiveLevelIn H rl uRes)
    (hRlR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) rl)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr ds) Rown)
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m)
    (hW : v2IndCtorFieldUniv (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) st rt ds onOk1 onErr1 m)
    (hOk : ∀ H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ds) Rown)))))) H H' →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN
        (bagAdd (v2BagOfOptPtr ds) Rown)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
      onOk1 m' → onOk2 m')
    (hErr : ∀ rcE H' m', rcE ≠ 0#32 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        Rown))))) H H' →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN Rown
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
      onErr1 rcE m' → onErr2 rcE m') :
    v2IndCtorFieldUniv Γc st rt ds onOk2 onErr2 m := by
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
  have hLh0 : LkLiveHeapInv rt H m :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm0) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  unfold v2IndCtorFieldUniv at hW ⊢
  refine ws3_rd32_eq (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm0; fperm hm0) hW
    fun hW1 => ?_
  by_cases himp : isImp = 0#32
  · rw [ite_eq_left himp] at hW1 ⊢
    refine ws3_rd64_eq (by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0) hW1 fun hW2 => ?_
    refine ws3_rd64_eq (by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm0; fperm hm0) hW2
      fun hW3 => ?_
    obtain ⟨dslP, hcDs, hDslL⟩ := hDsL
    have ⟨eDsl, _, _, hGetDsl⟩ := v2_ctor_obj_cell64 (rt := rt) hcDs (k := 0) (by simp) (by simp)
    refine ws3_c1_conj hConj (by decide) (by decide) (by decide) hW3
      (v2Obs_call1_of_has (k := fun r mx => r = dslP ∧ mx = m) hGet
        (hGetDsl (by decide) m hLh0 _ _ ⟨rfl, rfl⟩)) fun dsl mx hW4 ⟨hdslEq, hmx⟩ => ?_
    cases hdslEq; cases hmx
    let Rall := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ds) Rown)))
    have hRlRa : HeapReach H (rcSupp Rall) rl :=
      heapReach_mono_roots (fun q hq => by simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega) hRlR
    have hDslRa : HeapReach H (rcSupp Rall) dslP :=
      TwoZoneReach.step (TwoZoneReach.root (by
        simp only [Rall, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hDsNe]
        simp only [bagSingle, ↓reduceIte]; omega)) eDsl
    refine ws3_c1_conj hConj (by decide) (by decide) (by decide) hW4
      (v2Obs_call1_of_has (k := fun _ m1 => ∃ H1, LkHeapLeOn (HeapReach H (rcSupp Rall)) H H1 ∧
        v2IndTcPre st rt pool envRaw stRaw lh ln te H1 ext ed td lctxN
          (bagAdd (v2BagOfOptPtr ds) Rown)
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
            (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m1) hGeq
        ⟨H, ext, Rall, uRes, uF, _, hPre.2.2.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.2.2.2.1,
         hRlL, hRlRa, hDslL.1, hDslRa, hm0, fun _ H1 m1 hLe01 hInv1 _ hm1 =>
          ⟨H1, hLe01, v2_ct_tcPre_of_heapStep hPre hLe01 hInv1 hm1⟩⟩)
      fun geq m1 hW5 ⟨H1, hLe01, hPre1⟩ => ?_
    have hDecErr : ∀ rcE, rcE ≠ 0#32 →
        v2Call (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) "lk_dec" [i64, i64] [i32] (rt, ds, ())
          (fun _ => onErr1 rcE) m1 →
        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ds, ()) (fun _ => onErr2 rcE) m1 :=
      fun rcE hrc hWd => ws3_c_conj hConj (by decide) (by decide) (by decide) hWd
        (ws3_dec_step_call hDec hDsNe hPre1) fun _ m2 ho1 ⟨H2, hLe12, hPre2⟩ =>
          hErr rcE H2 m2 hrc
            (LkHeapLeOn.trans (hLe01.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega)
              (hLe12.anti fun p hp => heapReach_mono_roots
                (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                (heapReach_mono_leOn_sub (heapClosed_reach H _)
                  (hLe01.anti fun _ => heapReach_mono_roots fun q hq => by
                    simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega)
                  (fun _ hq => TwoZoneReach.root hq) p hp))) hPre2 ho1
    by_cases hgeq2 : geq = 2#32
    · rw [ite_eq_left hgeq2] at hW5 ⊢; exact hDecErr 15#32 (by decide) hW5
    · rw [ite_eq_right hgeq2] at hW5 ⊢
      by_cases hgeq0 : geq = 0#32
      · rw [ite_eq_left hgeq0] at hW5 ⊢
        have hm1 := hPre1.2.2.2.2.2.2.2.2.2.2.2
        have hAfterP : ∀ (pok : BitVec 32) (H2 : LkHeapMap) (m2 : Mem 64),
            LkHeapLeOn (HeapReach H (rcSupp Rall)) H H2 →
            v2IndTcPre st rt pool envRaw stRaw lh ln te H2 ext ed td lctxN
              (bagAdd (v2BagOfOptPtr ds) Rown)
              (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
                (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m2 →
            (if pok = 0#32 then v2Call (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) "lk_dec"
                [i64, i64] [i32] (rt, ds, ()) (fun _ => onErr1 13#32) m2 else onOk1 m2) →
            (if pok = 0#32 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ds, ())
                (fun _ => onErr2 13#32) m2 else onOk2 m2) := fun pok H2 m2 hLe02 hPre2 hWp => by
          by_cases hpk : pok = 0#32
          · rw [ite_eq_left hpk] at hWp ⊢
            exact ws3_c_conj hConj (by decide) (by decide) (by decide) hWp
              (ws3_dec_step_call hDec hDsNe hPre2) fun _ m3 ho1 ⟨H3, hLe23, hPre3⟩ =>
                hErr 13#32 H3 m3 (by decide)
                  (LkHeapLeOn.trans (hLe02.anti fun _ => heapReach_mono_roots fun q hq => by
                    simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega)
                    (hLe23.anti fun p hp => heapReach_mono_roots
                      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                      (heapReach_mono_leOn_sub (heapClosed_reach H _)
                        (hLe02.anti fun _ => heapReach_mono_roots fun q hq => by
                          simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega)
                        (fun _ hq => TwoZoneReach.root hq) p hp))) hPre3 ho1
          · rw [ite_eq_right hpk] at hWp ⊢; exact hOk H2 m2 hLe02 hPre2 hWp
        refine ws3_rd32_eq (by
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm1
            fperm hm1)
          hW5 fun hW6 => ?_
        by_cases hle0 : hasLE = 0#32
        · rw [ite_eq_left hle0] at hW6 ⊢
          refine ws3_rd32_eq (by
              unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm1
              fperm hm1)
            hW6 fun hW7 => ?_
          by_cases hhp0 : hasPrj = 0#32
          · rw [ite_eq_left hhp0] at hW7 ⊢
            refine ws3_rd64_eq (by
                unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm1
                fperm hm1) hW7 fun hW8 => ?_
            have hRl1 := liveLevelIn_mono_on hLe01 (heapClosed_reach H _) hRlRa hRlL
            have hRlR1 : HeapReach H1 (rcSupp Rall) rl :=
              heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01
                (fun _ hq => TwoZoneReach.root hq) rl hRlRa
            refine ws3_c1_conj hConj (by decide) (by decide) (by decide) hW8
              (v2Obs_call1_of_has (k := fun _ m2 =>
                (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
                 v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H1 ext ed td
                   (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
                     (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F))) m2)
                hNorm0 (v2Obs_twoZoneExt_level_norm_zero hm1 hRl1 fun _ m2 hm2 _ => hm2))
              fun z0 m2 hW9 hm2 => ?_
            have hPre2 : v2IndTcPre st rt pool envRaw stRaw lh ln te H1 ext ed td lctxN
                (bagAdd (v2BagOfOptPtr ds) Rown)
                (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
                  (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m2 :=
              ⟨hPre1.1, hPre1.2.1, hPre1.2.2.1, hPre1.2.2.2.1, hPre1.2.2.2.2.1, hPre1.2.2.2.2.2.1,
               hPre1.2.2.2.2.2.2.1, hPre1.2.2.2.2.2.2.2.1, hPre1.2.2.2.2.2.2.2.2.1,
               hPre1.2.2.2.2.2.2.2.2.2.1, hPre1.2.2.2.2.2.2.2.2.2.2.1, hm2⟩
            by_cases hz2 : z0 = 2#32
            · rw [ite_eq_left hz2] at hW9 ⊢
              exact ws3_c_conj hConj (by decide) (by decide) (by decide) hW9
                (ws3_dec_step_call hDec hDsNe hPre2) fun _ m3 ho1 ⟨H3, hLe23, hPre3⟩ =>
                  hErr 15#32 H3 m3 (by decide)
                    (LkHeapLeOn.trans (hLe01.anti fun _ => heapReach_mono_roots fun q hq => by
                      simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega)
                      (hLe23.anti fun p hp => heapReach_mono_roots
                        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                        (heapReach_mono_leOn_sub (heapClosed_reach H _)
                          (hLe01.anti fun _ => heapReach_mono_roots fun q hq => by
                            simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega)
                          (fun _ hq => TwoZoneReach.root hq) p hp))) hPre3 ho1
            · rw [ite_eq_right hz2] at hW9 ⊢; exact hAfterP z0 H1 m2 hLe01 hPre2 hW9
          · rw [ite_eq_right hhp0] at hW7 ⊢; exact hAfterP 0#32 H1 m1 hLe01 hPre1 hW7
        · rw [ite_eq_right hle0] at hW6 ⊢; exact hAfterP 0#32 H1 m1 hLe01 hPre1 hW6
      · rw [ite_eq_right hgeq0] at hW5 ⊢; exact hOk H1 m1 hLe01 hPre1 hW5
  · rw [ite_eq_right himp] at hW1 ⊢; exact hOk H m (LkHeapLeOn.refl _ H) hPre hW1

/-! ## 3. Pure-Data Telescope, After-Tele, & Outer Loop Lifts -/

private theorem ws3_lift_afterTele {Γc : Env}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop} {lkenvTmp : LkEnv}
    {st rt pool envRaw stRaw lh ln sh sn nparams indName ic ngPfx ngIdx nindices lparams origTy
      ctors rl rn cs c0P tlP cur i : BitVec 64} {te isImp hasPrj hasLE rc0 : BitVec 32}
    {par ta seen lctxN lctxNSav : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {Rown : Bag}
    {indNm : LkName} {icE curE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64}
    {onCont1 onCont2 : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (hConj : v2ObsEnvConj Γc)
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hValAppS : Γc.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16) (hparL : par.length = 16)
    (htaL : ta.length = 32)
    (hCurNe : rc0 = 0#32 → cur ≠ 0#64)
    (hCurL : cur ≠ 0#64 → LiveExprIn H cur curE)
    (hIndNm : LiveNameIn H indName indNm)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) Rown)) indName)
    (hIc : LiveExprIn H ic icE)
    (hIcR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) Rown)) ic)
    (hPar : ∀ k (_hk : k < nparams.toNat) (hkl : k < par.length),
      ∃ pe, LiveExprIn H (par[k]'hkl) pe ∧
        HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) Rown)) (par[k]'hkl))
    (hCs : LkTwoZoneCtor H LkPersistMap.empty cs 1 [c0P, tlP] [])
    (hCsR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) Rown)) cs)
    (hSav : LiveLctxChainMemSafe H lctxNSav sh)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rown))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m)
    (hW : v2IndCtorAfterTele (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) st rt sh sn
      (fun rc2 => v2Call1 (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) "lk_ctor_get" [i64, i32] i64
        (cs, 1#32, ()) fun tl => onCont1 tl rc2) cur i rc0 m)
    (hDone : ∀ rc2 ta' H' m', (rc2 = 0#32 → rc0 = 0#32) → ta'.length = 32 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr sh) Rown))))) H H' →
      v2IndTcPre st rt pool envRaw stRaw sh sn te H' ext ed td lctxNSav Rown
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta'
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
      onCont1 tlP rc2 m' → onCont2 tlP rc2 m') :
    v2IndCtorAfterTele Γc st rt sh sn
      (fun rc2 => v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl =>
        onCont2 tl rc2) cur i rc0 m := by
  have hAfterNp : ∀ (rc1 : BitVec 32), (rc1 = 0#32 → rc0 = 0#32) → (rc1 = 0#32 → cur ≠ 0#64) →
      (let afterVid : BitVec 32 → Mem 64 → Prop := fun rc2 m2 =>
         let afterDec : Mem 64 → Prop := fun m3 =>
           v2Rd64 (st + 168#64) (fun oldH => v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
             (v2Call (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) "lk_dec" [i64, i64] [i32]
               (rt, oldH, ()) fun _ => v2Call1 (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st)
                 "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onCont1 tl rc2))) m3
         if cur ≠ 0#64 then v2Call (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) "lk_dec" [i64, i64]
           [i32] (rt, cur, ()) (fun _ => afterDec) m2 else afterDec m2
       if rc1 = 0#32 then
         v2Call1 (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) "lk_v2_ind_is_valid_app"
           [i64, i64, i64] i32 (st, cur, 0#64, ()) (fun vid m2 =>
             afterVid (if vid = 2#32 then 15#32 else if vid = 0#32 then 13#32 else 0#32) m2) m
       else afterVid rc1 m) →
      (let afterVid : BitVec 32 → Mem 64 → Prop := fun rc2 m2 =>
         let afterDec : Mem 64 → Prop := fun m3 =>
           v2Rd64 (st + 168#64) (fun oldH => v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
             (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ())
               fun _ => v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl =>
                 onCont2 tl rc2))) m3
         if cur ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ())
           (fun _ => afterDec) m2 else afterDec m2
       if rc1 = 0#32 then
         v2Call1 Γc "lk_v2_ind_is_valid_app" [i64, i64, i64] i32 (st, cur, 0#64, ()) (fun vid m2 =>
           afterVid (if vid = 2#32 then 15#32 else if vid = 0#32 then 13#32 else 0#32) m2) m
       else afterVid rc1 m) := by
    intro rc1 hRc1Imp hCurNe1 hW1
    have hAfterVid : ∀ (rc2 : BitVec 32) (ta1 : List (BitVec 64)) (m2 : Mem 64),
        (rc2 = 0#32 → rc0 = 0#32) → ta1.length = 32 →
        v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
          (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rown))
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta1
            (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m2 →
        (let afterDec : Mem 64 → Prop := fun m3 =>
           v2Rd64 (st + 168#64) (fun oldH => v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
             (v2Call (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) "lk_dec" [i64, i64] [i32]
               (rt, oldH, ()) fun _ => v2Call1 (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st)
                 "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onCont1 tl rc2))) m3
         if cur ≠ 0#64 then v2Call (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) "lk_dec" [i64, i64]
           [i32] (rt, cur, ()) (fun _ => afterDec) m2 else afterDec m2) →
        (let afterDec : Mem 64 → Prop := fun m3 =>
           v2Rd64 (st + 168#64) (fun oldH => v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
             (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ())
               fun _ => v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl =>
                 onCont2 tl rc2))) m3
         if cur ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ())
           (fun _ => afterDec) m2 else afterDec m2) := by
      intro rc2 ta1 m2 hRc2Imp hta1 hPre2 hW2
      have hRest : ∀ (H3 : LkHeapMap) (m3 : Mem 64),
          LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
            (bagAdd (v2BagOfOptPtr sh) Rown))))) H H3 →
          v2IndTcPre st rt pool envRaw stRaw lh ln te H3 ext ed td lctxN
            (bagAdd (v2BagOfOptPtr sh) Rown)
            (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta1
              (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m3 →
          (v2Rd64 (st + 168#64) (fun oldH => v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
            (v2Call (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) "lk_dec" [i64, i64] [i32]
              (rt, oldH, ()) fun _ => v2Call1 (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st)
                "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onCont1 tl rc2))) m3) →
          (v2Rd64 (st + 168#64) (fun oldH => v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
            (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ())
              fun _ => v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl =>
                onCont2 tl rc2))) m3) := by
        intro H3 m3 hLe03 hPre3 hW3
        have hm3 := hPre3.2.2.2.2.2.2.2.2.2.2.2
        have hm3Sp : (cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆
            (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆ td.mem (H3, ext) stRaw rt pool envRaw ⋆
             ed.mem (H3, ext) envRaw ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
             cell (t := i32) (st + 164#64) te ⋆ cell64 (st + 184#64) pool ⋆
             sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
             v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta1
               (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F))) m3 := by
          unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm3
          rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
            show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
            show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm3
          fperm hm3
        refine ws3_rd64_eq (by fperm hm3Sp) hW3 fun hW4 => ?_
        refine ws3_wr64_exact (by fperm hm3Sp) hW4 fun m4 hm4 hW5 => ?_
        refine ws3_wr64_exact (by fperm hm4) hW5 fun m5 hm5 hW6 => ?_
        have hSav3 : LiveLctxChainMemSafe H3 lctxNSav sh := by
          cases hSav with
          | nil => exact .nil
          | cons hnin hc hent htl =>
            exact liveLctxChainMemSafe_mono_on hLe03 (heapClosed_reach H _)
              (TwoZoneReach.root (by
                simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
                simp only [bagSingle, ↓reduceIte]; omega)) (.cons hnin hc hent htl)
        have hPre5 : v2IndTcPre st rt pool envRaw stRaw sh sn te H3 ext ed td lctxNSav
            (bagAdd (v2BagOfOptPtr lh) Rown)
            (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta1
              (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m5 := by
          have ⟨h1, h2, h3, h4, h5, h6, h7, _, hInv3, hSp3, hFr3, _⟩ := hPre3
          have hInv5 : v2HeapInv H3 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
              (bagAdd (v2BagOfOptPtr lh) Rown)))) := by
            have hEq : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
                (bagAdd (v2BagOfOptPtr lh) Rown))) =
                bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
                  (bagAdd (v2BagOfOptPtr sh) Rown))) := by funext q; simp only [bagAdd]; omega
            exact hEq ▸ hInv3
          have hSp5 := v2Obs_extSplit_dom_eq
            (F2 := v2IndTcOuterMem st rt pool envRaw stRaw sh sn te
              (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta1
                (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)))
            hSp3 fun q mx hmx hq => by
            unfold v2IndTcOuterMem sfLocalCtxMem at hmx
            rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
              show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
              show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hmx
            exact v2Obs_cell64_dom_eq (st + 168#64) lh sh
              (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
                cell64 (st + 176#64) sn ⋆ cell64 (st + 184#64) pool ⋆
                sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta1
                  (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F))
              mx (by fperm hmx) fun my hmy =>
              v2Obs_cell64_dom_eq (st + 176#64) ln sn
                (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
                  cell64 (st + 168#64) lh ⋆ cell64 (st + 184#64) pool ⋆
                  sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                  v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta1
                    (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F))
                my (by fperm hmy) fun mz hmz => hq mz (by
                  unfold v2IndTcOuterMem sfLocalCtxMem
                  rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                    show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                    show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]; fperm hmz)
          exact ⟨h1, h2, h3, h4, h5, h6, h7, hSav3, hInv5, hSp5,
            fun q c hq mx hmx => v2ExtFramed_of_split (H := H3) (rt := rt) (pool := pool)
              hSp5 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), by
              unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem
              rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]; fperm hm5⟩
        have hLhNe0 : lh ≠ 0#64 := by
          cases hPre3.2.2.2.2.2.2.2.1 with
          | nil => decide
          | cons _ hc _ _ => exact hc.1
        refine ws3_c_conj hConj (by decide) (by decide) (by decide) hW6
          (ws3_dec_step_call hDec hLhNe0 hPre5) fun _ m6 hW7 ⟨H4, hLe34, hPre6⟩ => ?_
        have hLe04 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
            (bagAdd (v2BagOfOptPtr sh) Rown))))) H H4 :=
          LkHeapLeOn.trans hLe03 (hLe34.anti fun p hp =>
            heapReach_mono_leOn_sub (heapClosed_reach H _) hLe03
              (fun _ hq => TwoZoneReach.root hq) p hp)
        have hLh6 : LkLiveHeapInv rt H4 m6 :=
          lkTwoZoneExt_to_liveHeapInv (by fperm hPre6.2.2.2.2.2.2.2.2.2.2.2)
            hPre6.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
        have hCs4 := lkTwoZoneCtor_monoOn (hLe04.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega).to_lkHeapMonoOn hCsR hCs
        have ⟨_, _, _, hGetTl⟩ := v2_ctor_obj_cell64 (rt := rt) hCs4 (k := 1) (by simp) (by simp)
        refine ws3_c1_conj hConj (by decide) (by decide) (by decide) hW7
          (v2Obs_call1_of_has (k := fun tl mx => tl = tlP ∧ mx = m6) hGet
            (hGetTl (by decide) m6 hLh6 _ _ ⟨rfl, rfl⟩)) fun tl mx hW8 ⟨htlEq, hmx⟩ => ?_
        cases htlEq; cases hmx
        exact hDone rc2 ta1 H4 m6 hRc2Imp hta1 hLe04 hPre6 hW8
      by_cases hc0 : cur ≠ 0#64
      · rw [ite_eq_left hc0] at hW2 ⊢
        refine ws3_c_conj hConj (by decide) (by decide) (by decide) hW2
          (ws3_dec_step_call hDec hc0 hPre2) fun _ m3 hW3 ⟨H3, hLe23, hPre3⟩ =>
          hRest H3 m3 (hLe23.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) hPre3 hW3
      · rw [ite_eq_right hc0] at hW2 ⊢
        have hcZ : cur = 0#64 := Classical.not_not.mp hc0
        have hPre2' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr sh) Rown)
          (fun q => by rw [hcZ]; simp only [v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega)
          hPre2
        exact hRest H m2 (LkHeapLeOn.refl _ H) hPre2' hW2
    by_cases hrc1 : rc1 = 0#32
    · rw [ite_eq_left hrc1] at hW1 ⊢
      have hc0 : cur ≠ 0#64 := hCurNe1 hrc1
      have hCurL' := hCurL hc0
      let Rall := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rown))))
      let Fva := td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
        cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
        sfLocalCtxMem (st + 168#64) lh ln pool ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆
        v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F
      have hFeq : v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
            (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) =
          (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
           cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) ic ⋆
           cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
           array64 (st + 2096#64) ta ⋆ Fva) := by
        funext mx; apply propext
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; dsimp only [Fva]
        constructor <;> intro h <;> fperm h
      refine ws3_c1_conj hConj (by decide) (by decide) (by decide) hW1
        (v2Obs_call1_of_has (k := fun _ m2 => ∃ ta1, ta1.length = 32 ∧
          v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
            (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rown))
            (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta1
              (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m2)
          hValAppS ⟨rt, pool, nparams, indName, ic, nindices, par, ta, [], H, ext, Rall,
            curE, icE, indNm, Fva, hnpLe, hniLe, hparL, htaL, (fun h => absurd rfl h),
              hPre.2.2.2.2.2.2.2.2.1, hCurL', TwoZoneReach.root (by
                simp only [Rall, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc0]
                simp only [bagSingle, ↓reduceIte]; omega),
              hIc,
              heapReach_mono_roots (fun q hq => by simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega)
                hIcR,
              hIndNm,
              heapReach_mono_roots (fun q hq => by simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega)
                hIndNmR,
              (fun j hj hjl =>
                let ⟨pe, hL, hR⟩ := hPar j hj hjl
                ⟨pe, hL, heapReach_mono_roots (fun q hq => by
                  simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega) hR⟩),
              (fun q c hqc mx hmx => hPre.2.2.2.2.2.2.2.2.2.2.1 q c hqc mx (by
                rw [hFeq]; simp only [ite_true, sep_emp] at hmx; fperm hmx)),
              (by have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2; rw [hFeq] at hm0
                  simp only [ite_true, sep_emp]; fperm hm0),
              fun _ ta1 _ m2 _ hta1 _ _ hm2 => ⟨ta1, hta1, by
                have hSp2 := v2Obs_extSplit_dom_eq
                  (F2 := v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
                    (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta1
                      (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)))
                  hPre.2.2.2.2.2.2.2.2.2.1 fun q mx hmx hq => by
                    unfold v2IndTcOuterMem v2IndPosExtraMem at hmx
                    exact v2ObsWire_array64_dom_eq (arr := st + 2096#64) (xs := ta) (ys := ta1)
                      (by omega) mx (by fperm hmx) fun my hmy => hq my (by
                        unfold v2IndTcOuterMem v2IndPosExtraMem; fperm hmy)
                exact ⟨hPre.1, hPre.2.1, hPre.2.2.1, hPre.2.2.2.1, hPre.2.2.2.2.1,
                  hPre.2.2.2.2.2.1, hPre.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.1,
                  hPre.2.2.2.2.2.2.2.2.1, hSp2,
                  fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool)
                    hSp2 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
                  by simp only [ite_true, sep_emp] at hm2
                     unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                     dsimp only [Fva] at hm2; fperm hm2⟩⟩⟩)
          fun vid m2 hW2 ⟨ta1, hta1, hPre2⟩ => hAfterVid _ ta1 m2 (fun _ => hRc1Imp hrc1) hta1
            hPre2 hW2
    · rw [ite_eq_right hrc1] at hW1 ⊢
      exact hAfterVid rc1 ta m (fun h => absurd h hrc1) htaL hPre hW1
  unfold v2IndCtorAfterTele at hW ⊢
  by_cases hrc0 : rc0 = 0#32
  · rw [ite_eq_left hrc0] at hW ⊢
    refine ws3_rd64_eq (by
        have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0) hW fun hW1 => ?_
    by_cases hlt : i.ult nparams = true
    · rw [ite_eq_left hlt] at hW1 ⊢
      exact hAfterNp 13#32 (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hW1
    · rw [ite_eq_right hlt] at hW1 ⊢
      exact hAfterNp 0#32 (fun _ => hrc0) (fun _ => hCurNe hrc0) hW1
  · rw [ite_eq_right hrc0] at hW ⊢
    exact hAfterNp rc0 (fun h => absurd h hrc0) (fun h => absurd h hrc0) hW


private theorem ws3_lift_tele_afterPos {Γc : Env}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop} {lkenvTmp : LkEnv}
    {st rt pool envRaw stRaw sh sn nparams indName ic ngPfx nindices lparams origTy ctors
      rl rn cs cur i lh ln ng6 : BitVec 64} {te6 isImp hasPrj hasLE : BitVec 32}
    {par ta6 seen lctxN lctxNSav : List (BitVec 64)} {H6 : LkHeapMap} {ext6 : AllocMap}
    {ed : LkDecodeEnvData} {td6 : LkDecodeTcStateData} {Rrest : Bag}
    {pfxNm unE : LkName} {domE bdE : LkExpr} {biE : LkBinderInfo}
    {parFids : List LkName} {F : Mem 64 → Prop} {m6 : Mem 64}
    {kt : Nat} {onCont1 onCont2 : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (hConj : v2ObsEnvConj Γc)
    (hProps : v2ObsWireS3TdOkProps rt pool tdCicOk)
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForExactSpec)
    (hst192 : st + 192#64 ≠ 0#64) (hta6L : ta6.length = 32)
    (hng6B : ng6.toNat + 1 ≤ 0xFFFFFFFF)
    (hcurNe : cur ≠ 0#64)
    (hcurL6 : LiveExprIn H6 cur (.forallE unE domE bdE biE))
    (hcurLc : (LkExpr.forallE unE domE bdE biE).structLooseBVarRange = 0)
    (hDomNl : v2ObsExprNoLet domE = true)
    (hBdClean : v2ObsCtorTypeClean lkenvTmp bdE = true)
    (hPfx6 : LiveNameIn H6 ngPfx pfxNm)
    (hParF6 : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
      LiveExprIn H6 (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      v2FvarInLctx H6 lctxN (parFids[j]'hjf) ∧
      HeapReach H6 (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
        (par[j]'hjl))
    (hSl6 : v2ObsEnvSlotsMatch H6 ed lkenvTmp) (hCd6 : v2ObsLctxAllCdeclNoLet H6 lctxN)
    (hFr6 : v2ObsLctxFreshAt pfxNm ng6 H6 lctxN) (hNd6 : v2ObsLctxNoDup H6 lctxN)
    (hRdy6 : v2ObsWireS3CacheReady tdCicOk pfxNm ng6 H6 envRaw ed lctxN td6)
    (hSav6 : LiveLctxChainMemSafe H6 lctxNSav sh) (hSCd6 : v2ObsLctxAllCdeclNoLet H6 lctxNSav)
    (hSFr6 : v2ObsLctxFreshAt pfxNm ng6 H6 lctxNSav) (hSNd6 : v2ObsLctxNoDup H6 lctxNSav)
    (hVer6 : td6.envVer = lkTcEnvVerTag envRaw ed.ver)
    (hPre6 : v2IndTcPre st rt pool envRaw stRaw lh ln te6 H6 ext6 ed td6 lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ng6 nindices par ta6
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m6)
    (hW10 : v2Call1 (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) "lk_v2_ind_mk_local_for" [i64, i64]
      i64 (st, cur, ()) (fun loc m7 =>
        if loc = 0#64 then
          v2IndCtorAfterTele (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) st rt sh sn
            (fun rc2 => v2Call1 (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) "lk_ctor_get"
              [i64, i32] i64 (cs, 1#32, ()) fun tl => onCont1 tl rc2) cur i 15#32 m7
        else v2Call1 (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) "lk_ctor_get" [i64, i32] i64
          (cur, 2#32, ()) (fun bd =>
            v2Call1 (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) "lk_expr_instantiate1"
              [i64, i64, i64] i64 (rt, bd, loc, ()) fun nxt =>
              v2Call (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) "lk_dec" [i64, i64] [i32]
                (rt, loc, ()) fun _ =>
                  v2Call (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) "lk_dec" [i64, i64] [i32]
                    (rt, cur, ()) fun _ m11 =>
                      if nxt = 0#64 then
                        v2IndCtorAfterTele (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) st rt sh sn
                          (fun rc2 => v2Call1 (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st)
                            "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onCont1 tl rc2)
                          0#64 i 15#32 m11
                      else v2IndCtorTeleLoop (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) st rt
                        (v2IndCtorAfterTele (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) st rt sh sn
                          fun rc2 => v2Call1 (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st)
                            "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onCont1 tl rc2)
                        kt nxt (i + 1#64) m11) m7) m6)
    (hRunAfter6 : ∀ (rcE : BitVec 32) (curX lhX lnX ngX : BitVec 64) (teX : BitVec 32)
        (taX lctxX : List (BitVec 64)) (HX : LkHeapMap) (extX : AllocMap)
        (tdX : LkDecodeTcStateData) (curEX : LkExpr) (mX : Mem 64),
      taX.length = 32 → ng6.toNat ≤ ngX.toNat → ngX.toNat ≤ ng6.toNat + 1 →
      (rcE = 0#32 → curX ≠ 0#64) → (curX ≠ 0#64 → LiveExprIn HX curX curEX) →
      LkHeapLeOn (HeapReach H6 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H6 HX →
      v2ObsEnvSlotsMatch HX ed lkenvTmp →
      LiveLctxChainMemSafe HX lctxNSav sh → v2ObsLctxAllCdeclNoLet HX lctxNSav →
      v2ObsLctxFreshAt pfxNm ngX HX lctxNSav → v2ObsLctxNoDup HX lctxNSav →
      (rcE = 0#32 → tdX.envVer = lkTcEnvVerTag envRaw ed.ver ∧
        v2ObsWireS3CacheReady tdCicOk pfxNm ngX HX envRaw ed lctxNSav tdX) →
      v2IndTcPre st rt pool envRaw stRaw lhX lnX teX HX extX ed tdX lctxX
        (bagAdd (v2BagOfOptPtr curX) (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngX nindices par taX
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) mX →
      v2IndCtorAfterTele (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) st rt sh sn
        (fun rc2 => v2Call1 (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) "lk_ctor_get" [i64, i32]
          i64 (cs, 1#32, ()) fun tl => onCont1 tl rc2) curX i rcE mX →
      v2IndCtorAfterTele Γc st rt sh sn
        (fun rc2 => v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl =>
          onCont2 tl rc2) curX i rcE mX)
    (hRec : ∀ (nxt lhX lnX ngX : BitVec 64) (teX : BitVec 32) (taX lctxX : List (BitVec 64))
        (HX : LkHeapMap) (extX : AllocMap) (tdX : LkDecodeTcStateData) (nxtE : LkExpr)
        (mX : Mem 64),
      taX.length = 32 → ng6.toNat ≤ ngX.toNat → ngX.toNat = ng6.toNat + 1 →
      nxt ≠ 0#64 → LiveExprIn HX nxt nxtE → nxtE.structLooseBVarRange = 0 →
      v2ObsCtorTypeClean lkenvTmp nxtE = true ∧
      (v2ObsExprNoLit bdE = true → v2ObsExprNoLit nxtE = true) →
      LkHeapLeOn (HeapReach H6 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H6 HX →
      (∀ j (_hj : j < nparams.toNat) (_hjl : j < par.length) (hjf : j < parFids.length),
        v2FvarInLctx HX lctxX (parFids[j]'hjf)) →
      lctxX = lhX :: lctxN →
      v2ObsEnvSlotsMatch HX ed lkenvTmp → v2ObsLctxAllCdeclNoLet HX lctxX →
      v2ObsLctxFreshAt pfxNm ngX HX lctxX → v2ObsLctxNoDup HX lctxX →
      v2ObsWireS3CacheReady tdCicOk pfxNm ngX HX envRaw ed lctxX tdX →
      LiveLctxChainMemSafe HX lctxNSav sh → v2ObsLctxAllCdeclNoLet HX lctxNSav →
      v2ObsLctxFreshAt pfxNm ngX HX lctxNSav → v2ObsLctxNoDup HX lctxNSav →
      tdX.envVer = lkTcEnvVerTag envRaw ed.ver →
      v2IndTcPre st rt pool envRaw stRaw lhX lnX teX HX extX ed tdX lctxX
        (bagAdd (v2BagOfOptPtr nxt) (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngX nindices par taX
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) mX →
      v2IndCtorTeleLoop (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) st rt
        (v2IndCtorAfterTele (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) st rt sh sn fun rc2 =>
          v2Call1 (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) "lk_ctor_get" [i64, i32] i64
            (cs, 1#32, ()) fun tl => onCont1 tl rc2) kt nxt (i + 1#64) mX →
      v2IndCtorTeleLoop Γc st rt
        (v2IndCtorAfterTele Γc st rt sh sn fun rc2 =>
          v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onCont2 tl rc2)
        kt nxt (i + 1#64) mX) :
    v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ()) (fun loc m7 =>
      if loc = 0#64 then
        v2IndCtorAfterTele Γc st rt sh sn
          (fun rc2 => v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl =>
            onCont2 tl rc2) cur i 15#32 m7
      else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd =>
        v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, loc, ()) fun nxt =>
          v2Call Γc "lk_dec" [i64, i64] [i32] (rt, loc, ()) fun _ =>
            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) fun _ m11 =>
              if nxt = 0#64 then
                v2IndCtorAfterTele Γc st rt sh sn
                  (fun rc2 => v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl =>
                    onCont2 tl rc2) 0#64 i 15#32 m11
              else v2IndCtorTeleLoop Γc st rt
                (v2IndCtorAfterTele Γc st rt sh sn fun rc2 =>
                  v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onCont2 tl rc2)
                kt nxt (i + 1#64) m11) m7) m6 := by
  let Rown := bagAdd (v2BagOfOptPtr ngPfx) Rrest
  let Rloc := bagAdd td6.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr cur)
    (bagAdd (v2BagOfOptPtr sh) Rrest)))
  let FLoc := td6.mem (H6, ext6) stRaw rt pool envRaw ⋆ ed.mem (H6, ext6) envRaw ⋆
    cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te6 ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 104#64) ic ⋆ cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
    array64 (st + 2096#64) ta6 ⋆
    v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F
  have hm6 := hPre6.2.2.2.2.2.2.2.2.2.2.2
  have hCurR6 : HeapReach H6 (rcSupp Rloc) cur := TwoZoneReach.root (by
    simp only [Rloc, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcurNe]
    simp only [bagSingle, ↓reduceIte]; omega)
  have hcurL6' := hcurL6
  obtain ⟨_, _, bdP, hcCur6, _, _, hBdL6⟩ := hcurL6'
  have ⟨eBd6, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCur6 (k := 2) (by simp) (by simp)
  have h168_6 : st + 168#64 ≠ 0#64 := hPre6.2.2.1
  have hLc6 : LiveLctxChainMemSafe H6 lctxN lh := hPre6.2.2.2.2.2.2.2.1
  have hInv6 : v2HeapInv H6 (bagAdd td6.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rown))))) := hPre6.2.2.2.2.2.2.2.2.1
  have hFr6_0 := hPre6.2.2.2.2.2.2.2.2.2.2.1
  have hMkLocCall : v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ())
      (fun loc m7 => ∃ lh7 ln7 ng7 H7 lctx7,
        LkHeapLeOn (HeapReach H6 (rcSupp (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) Rloc)))) H6 H7 ∧
        (ng7 = ng6 ∨ ng7 = ng6 + 1#64) ∧ LiveLctxChainMemSafe H7 lctx7 lh7 ∧
        v2ObsLctxFreshAt pfxNm ng7 H7 lctx7 ∧ v2ObsLctxNoDup H7 lctx7 ∧
        v2HeapInv H7 (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr lh7)
          (bagAdd (v2BagOfOptPtr ngPfx) Rloc))) ∧
        (loc ≠ 0#64 → ng7 = ng6 + 1#64 ∧ LiveExprIn H7 loc (.fvar (.num pfxNm ng6.toNat)) ∧
          lctx7 = lh7 :: lctxN ∧ v2ObsLctxFvarTy H7 lctx7 (.num pfxNm ng6.toNat) domE) ∧
        (LkTwoZoneExtInv rt H7 LkPersistMap.empty ext6 ⋆ cell64 st rt ⋆
          sfLocalCtxMem (st + 168#64) lh7 ln7 pool ⋆ sfNameGenMem (st + 192#64) ngPfx ng7 ⋆ FLoc)
          m7) m6 := by
    refine v2Obs_call1_of_has hMkLoc ?_
    dsimp only [v2ObsMkLocalForExactSpec]
    refine ⟨rt, lh, ln, pool, ngPfx, ng6, H6, ext6, Rloc, lctxN, pfxNm, unE, domE, bdE, biE, FLoc,
      ?_⟩
    refine ⟨h168_6, hst192, Nat.lt_of_succ_le hng6B, hLc6, hPfx6, hFr6, hNd6, hcurL6, hCurR6, ?_,
      ?_, ?_, ?_⟩
    · have hEq : bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rloc) =
          bagAdd td6.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur)
            (bagAdd (v2BagOfOptPtr sh) Rown)))) := by
        funext q; simp only [Rloc, Rown, bagAdd]; omega
      exact hEq ▸ hInv6
    · exact fun q c hq mx hmx => hFr6_0 q c hq mx (by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; dsimp only [FLoc] at hmx
        fperm hmx)
    · unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm6; dsimp only [FLoc]; fperm hm6
    · intro loc lh7 ln7 ng7 H7 lctx7 m7 hLe67 hng7 hLc7 hFr7 hNd7 hInv7 _ hLocF hm7
      exact ⟨lh7, ln7, ng7, H7, lctx7, hLe67, hng7, hLc7, hFr7, hNd7, hInv7,
        (fun hne => let ⟨a, b, c, _, d, _⟩ := hLocF hne; ⟨a, b, c, d⟩), hm7⟩
  have hMkLocGuard6 : ws3MkLocGuard rt st st m6 := by
    refine ⟨rfl, lh, ngPfx, ng6, H6, lctxN, pfxNm,
      LkTwoZoneExtInv rt H6 LkPersistMap.empty ext6 ⋆ cell64 st rt ⋆
        cell64 (st + 168#64 + 8#64) ln ⋆ cell64 (st + 168#64 + 16#64) pool ⋆ FLoc, ?_,
      lkTwoZoneExt_to_liveHeapInv (by fperm hm6) hInv6.1.2.2.2.2.2.1, hLc6, hPfx6,
      Nat.lt_of_succ_le hng6B, v2Obs_lctxAllCdeclNoLet_to_allCdecl hCd6, hFr6, hNd6⟩
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem sfLocalCtxMem sfNameGenMem at hm6
    rw [BitVec.add_assoc st 192#64 8#64, show (192#64 : BitVec 64) + 8#64 = 200#64 by decide] at hm6
    dsimp only [FLoc]; fperm hm6
  refine v2Call1_mono (v2Obs_call1_conj hConj (ws3_mkLoc_unguard hMkLocGuard6 hW10) hMkLocCall)
    fun loc m7 ⟨hW11, ⟨lh7, ln7, ng7, H7, lctx7, hLe67, hng7, hLc7, hFr7, hNd7, hInv7, hLocF,
      hm7⟩⟩ => ?_
  have hLe67S : LkHeapLeOn (HeapReach H6 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh) Rown))))
      H6 H7 := hLe67.anti fun _ => heapReach_mono_roots fun q hq => by
    simp only [Rloc, Rown, rcSupp, bagAdd] at hq ⊢; omega
  have hng7Ge : ng6.toNat ≤ ng7.toNat := by
    rcases hng7 with rfl | rfl
    · exact Nat.le_refl _
    · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hng7Le : ng7.toNat ≤ ng6.toNat + 1 := by
    rcases hng7 with rfl | rfl
    · omega
    · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hInv7' : v2HeapInv H7 (bagAdd td6.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh7)
      (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfOptPtr sh) Rown)))))) := by
    have hEq : bagAdd td6.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh7)
        (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rown)))))
        = bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr lh7)
          (bagAdd (v2BagOfOptPtr ngPfx) Rloc)) := by funext q; simp only [Rloc, Rown, bagAdd]; omega
    exact hEq ▸ hInv7
  have hPre7 : v2IndTcPre st rt pool envRaw stRaw lh7 ln7 te6 H7 ext6 ed td6 lctx7
      (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rown)))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ng7 nindices par ta6
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m7 := by
    have hEnv7 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hPre6.2.2.2.1
      (lkDecodePreservesOn_of_heapLeOn (hLe67.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [Rloc, rcSupp, bagAdd] at hq ⊢; omega) (fun _ _ _ h => h)) hInv7'.1.1
    have hTc7 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hPre6.2.2.2.2.1
      (lkDecodePreservesOn_of_heapLeOn (hLe67.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [Rloc, rcSupp, bagAdd] at hq ⊢; omega) (fun _ _ _ h => h))
    have hAr7 := v2_pos_envRecArityOk_mono (R := bagEmpty) hPre6.2.2.2.1 hPre6.2.2.2.2.2.1
      hInv7'.1.1 (hLe67.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [Rloc, rcSupp, bagAdd, bagEmpty] at hq ⊢; omega)
    have hSp7 := v2Obs_extSplit_dom_eq
      (F2 := v2IndTcOuterMem st rt pool envRaw stRaw lh7 ln7 te6
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ng7 nindices par ta6
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)))
      hPre6.2.2.2.2.2.2.2.2.2.1 fun q mx hmx hq => by
        unfold v2IndTcOuterMem v2IndPosExtraMem sfLocalCtxMem sfNameGenMem at hmx
        rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
          show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
          show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hmx
        exact v2Obs_cell64_dom_eq (st + 168#64) lh lh7
          (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te6 ⋆
            cell64 (st + 176#64) ln7 ⋆ cell64 (st + 184#64) pool ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
            cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) ic ⋆
            cell64 (st + 192#64) ngPfx ⋆ cell64 (st + 192#64 + 8#64) ng7 ⋆
            cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
            array64 (st + 2096#64) ta6 ⋆
            v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)
          mx (by fperm hmx) fun mA hmA =>
          v2Obs_cell64_dom_eq (st + 176#64) ln ln7
            (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te6 ⋆
              cell64 (st + 168#64) lh ⋆ cell64 (st + 184#64) pool ⋆
              sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
              cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) ic ⋆
              cell64 (st + 192#64) ngPfx ⋆ cell64 (st + 192#64 + 8#64) ng7 ⋆
              cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
              array64 (st + 2096#64) ta6 ⋆
              v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)
            mA (by fperm hmA) fun mB hmB =>
            v2Obs_cell64_dom_eq (st + 192#64 + 8#64) ng6 ng7
              (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te6 ⋆
                cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆ cell64 (st + 184#64) pool ⋆
                sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
                cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) ic ⋆
                cell64 (st + 192#64) ngPfx ⋆ cell64 (st + 216#64) nindices ⋆
                array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta6 ⋆
                v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)
              mB (by fperm hmB) fun mC hmC => hq mC (by
                unfold v2IndTcOuterMem v2IndPosExtraMem sfLocalCtxMem sfNameGenMem
                rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                  show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                  show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]
                fperm hmC)
    have hm7' : (LkTwoZoneExtInv rt H7 LkPersistMap.empty ext6 ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw lh7 ln7 te6 H7 ext6 ed td6
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ng7 nindices par ta6
            (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F))) m7 := by
      have h1a := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H6) (HB := H7))
        (by dsimp only [FLoc] at hm7; fperm hm7 : (td6.mem (H6, ext6) stRaw rt pool envRaw ⋆ _) m7)
      have h2a := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H6) (HB := H7))
        (by fperm h1a : (ed.mem (H6, ext6) envRaw ⋆ _) m7)
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm h2a
    exact ⟨hPre6.1, hPre6.2.1, hPre6.2.2.1, hEnv7, hTc7, hAr7, hPre6.2.2.2.2.2.2.1, hLc7, hInv7',
      hSp7, fun q c hq mx hmx => v2ExtFramed_of_split (H := H7) (rt := rt) (pool := pool) hSp7
        q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm7'⟩
  have hWf7 := hPre7.2.2.2.2.2.2.2.2.1.1.1
  have hShR6 : sh ≠ 1#64 → HeapReach H6 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh) Rown)))
      sh := fun hne => heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢
                                                            omega) (ws3_lctx_lh_reach hSav6 hne)
  have hSav7 : LiveLctxChainMemSafe H7 lctxNSav sh := by
    cases hSav6 with
    | nil => exact .nil
    | cons hnin hc hent htl =>
      exact liveLctxChainMemSafe_mono_on hLe67S (heapClosed_reach H6 _)
        (hShR6 (fun h1 => by rw [h1] at hc; exact absurd hc.2.1 (by decide)))
        (.cons hnin hc hent htl)
  have hSl7 := v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr sh) Rown) hPre6.2.2.2.1 hWf7
    hLe67S hSl6
  have hSCd7 := v2Obs_lctxAllCdeclNoLet_mono hLe67S hSav6 hShR6 hSCd6
  have hSFr7 := v2ObsLctxFreshAt_mono hLe67S hWf7 hSav6 hShR6 hng7Ge hSFr6
  have hSNd7 := v2ObsLctxNoDup_mono hLe67S hWf7 hSav6 hShR6 hSNd6
  have hCurR6a : HeapReach H6 (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rloc))) cur :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hCurR6
  have hCurL7 : LiveExprIn H7 cur (.forallE unE domE bdE biE) :=
    liveExprIn_mono_on hLe67 (heapClosed_reach H6 _) hCurR6a hcurL6
  by_cases hloc0 : loc = 0#64
  · rw [ite_eq_left hloc0] at hW11 ⊢
    have hPre7' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
      (bagAdd (v2BagOfOptPtr sh) Rown))
      (fun q => by rw [hloc0]; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre7
    exact hRunAfter6 15#32 cur lh7 ln7 ng7 te6 ta6 lctx7 H7 ext6 td6 _ m7 hta6L hng7Ge hng7Le
      (fun h => absurd h (by decide)) (fun _ => hCurL7) hLe67S hSl7 hSav7 hSCd7 hSFr7 hSNd7
      (fun h => absurd h (by decide)) hPre7' hW11
  · rw [ite_eq_right hloc0] at hW11 ⊢
    obtain ⟨hng7E, hLocL7, hPush7, hLocTy7⟩ := hLocF hloc0
    have hLhR6 : lh ≠ 1#64 → HeapReach H6 (rcSupp (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rloc))) lh := fun hne =>
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (ws3_lctx_lh_reach hPre6.2.2.2.2.2.2.2.1 hne)
    have hCd7 := ws3_lctxAllCdeclNoLet_of_mkLocalFor hLe67 hWf7 hPre6.2.2.2.2.2.2.2.1 hLhR6 hFr6
      hCd6 hDomNl hPush7 hLocTy7
    have hLh7 : LkLiveHeapInv rt H7 m7 :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hPre7.2.2.2.2.2.2.2.2.2.2.2)
        hPre7.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    have hcCur7 := lkTwoZoneCtor_monoOn hLe67.to_lkHeapMonoOn hCurR6a hcCur6
    have ⟨eBd7, _, _, hGetBd7⟩ := v2_ctor_obj_cell64 (rt := rt) hcCur7 (k := 2) (by simp) (by simp)
    refine ws3_c1_conj hConj (by decide) (by decide) (by decide) hW11
      (v2Obs_call1_of_has (k := fun r mx => r = bdP ∧ mx = m7) hGet
        (hGetBd7 (by decide) m7 hLh7 _ _ ⟨rfl, rfl⟩)) fun bd mx hW12 ⟨hbdEq, hmx⟩ => ?_
    cases hbdEq; cases hmx
    have hBdL7 : LiveExprIn H7 bdP bdE :=
      liveExprIn_mono_on hLe67 (heapClosed_reach H6 _) (TwoZoneReach.step hCurR6a eBd6) hBdL6
    have hCurR7 : HeapReach H7 (rcSupp (bagAdd td6.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh7)
        (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr cur)
          (bagAdd (v2BagOfOptPtr sh) Rown))))))) cur :=
      TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcurNe]
        simp only [bagSingle, ↓reduceIte]; omega)
    have hLocR7 : HeapReach H7 (rcSupp (bagAdd td6.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh7)
        (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr cur)
          (bagAdd (v2BagOfOptPtr sh) Rown))))))) loc :=
      TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hloc0]
        simp only [bagSingle, ↓reduceIte]; omega)
    refine ws3_c1_conj hConj (by decide) (by decide) (by decide) hW12
      (ws3_inst1_step_call hInst hPre7 hBdL7 (TwoZoneReach.step hCurR7 eBd7) hLocL7 hLocR7)
      fun nxt m8 hW13 ⟨H8, hLe78, hNxtL8, hPre8⟩ => ?_
    have hPre8Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr cur)
      (bagAdd (v2BagOfOptPtr nxt) (bagAdd (v2BagOfOptPtr sh) Rown))))
      (fun q => by simp only [bagAdd]; omega) hPre8
    refine ws3_c_conj hConj (by decide) (by decide) (by decide) hW13
      (ws3_dec_step_call hDec hloc0 hPre8Sw) fun _ m9 hW14 ⟨H9, hLe89, hPre9⟩ => ?_
    refine ws3_c_conj hConj (by decide) (by decide) (by decide) hW14
      (ws3_dec_step_call hDec hcurNe hPre9) fun _ m10 hW15 ⟨H10, hLe910, hPre10⟩ => ?_
    have hLe710 : LkHeapLeOn (HeapReach H7 (rcSupp (bagAdd td6.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh7) (bagAdd (v2BagOfOptPtr sh) Rown)))))) H7 H10 :=
      LkHeapLeOn.trans (hLe78.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (LkHeapLeOn.trans (hLe89.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H7 _)
            (hLe78.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (fun _ hq => TwoZoneReach.root hq) p hp))
          (hLe910.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H8 _)
              (hLe89.anti fun _ => heapReach_mono_roots fun q hq => by
                simp only [rcSupp, bagAdd] at hq ⊢; omega)
              (fun _ hq => TwoZoneReach.root hq) p
              (heapReach_mono_leOn_sub (heapClosed_reach H7 _)
                (hLe78.anti fun _ => heapReach_mono_roots fun q hq => by
                  simp only [rcSupp, bagAdd] at hq ⊢; omega)
                (fun _ hq => TwoZoneReach.root hq) p hp))))
    have hLe610S : LkHeapLeOn (HeapReach H6 (rcSupp (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr sh) Rown)))) H6 H10 :=
      LkHeapLeOn.trans hLe67S (hLe710.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H6 _) hLe67S
          (fun _ hq => TwoZoneReach.root hq) p hp))
    have hWf10 := hPre10.2.2.2.2.2.2.2.2.1.1.1
    have hRdy7 : v2ObsWireS3CacheReady tdCicOk pfxNm ng7 H7 envRaw ed lctx7 td6 :=
      hng7E ▸ v2ObsWire_s3CacheReady_push (R1 := bagEmpty) hProps hPre6.2.2.2.2.1
        hPre6.2.2.2.2.2.2.2.1 hLc7 hWf7 (Nat.lt_of_succ_le hng6B) hFr6 hNd6 hPush7 hLocTy7
        (hLe67.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [Rloc, bagEmpty, rcSupp, bagAdd] at hq ⊢; omega) hRdy6
    have hRdy10 := v2ObsWire_s3CacheReady_mono hProps hPre7.2.2.2.2.1 hLc7 hWf10
      (Nat.le_refl _) hLe710 hRdy7
    have hSav10 : LiveLctxChainMemSafe H10 lctxNSav sh := by
      cases hSav6 with
      | nil => exact .nil
      | cons hnin hc hent htl =>
        exact liveLctxChainMemSafe_mono_on hLe610S (heapClosed_reach H6 _)
          (hShR6 (fun h1 => by rw [h1] at hc; exact absurd hc.2.1 (by decide)))
          (.cons hnin hc hent htl)
    have hSl10 := v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr sh) Rown) hPre6.2.2.2.1
      hWf10 hLe610S hSl6
    have hSCd10 := v2Obs_lctxAllCdeclNoLet_mono hLe610S hSav6 hShR6 hSCd6
    have hSFr10 := v2ObsLctxFreshAt_mono hLe610S hWf10 hSav6 hShR6 hng7Ge hSFr6
    have hSNd10 := v2ObsLctxNoDup_mono hLe610S hWf10 hSav6 hShR6 hSNd6
    by_cases hnxt0 : nxt = 0#64
    · rw [ite_eq_left hnxt0] at hW15 ⊢
      exact hRunAfter6 15#32 0#64 lh7 ln7 ng7 te6 ta6 lctx7 H10 ext6 td6 bdE m10 hta6L hng7Ge
        hng7Le (fun h => absurd h (by decide)) (fun h => absurd rfl h) hLe610S hSl10 hSav10 hSCd10
        hSFr10 hSNd10 (fun h => absurd h (by decide)) (hnxt0 ▸ hPre10) hW15
    · rw [ite_eq_right hnxt0] at hW15 ⊢
      have hLe810 : LkHeapLeOn (HeapReach H8 (rcSupp (v2BagOfOptPtr nxt))) H8 H10 :=
        LkHeapLeOn.trans (hLe89.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (hLe910.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H8 _)
              (hLe89.anti fun _ => heapReach_mono_roots fun q hq => by
                simp only [rcSupp, bagAdd] at hq ⊢; omega)
              (fun _ hq => TwoZoneReach.root hq) p hp))
      have hNxtL10 := liveExprIn_mono_on hLe810 (heapClosed_reach H8 _) (TwoZoneReach.root (by
        simp only [rcSupp, v2BagOfOptPtr]; rw [ite_eq_right hnxt0]
        simp only [bagSingle, ↓reduceIte]; omega)) (hNxtL8 hnxt0)
      have hLhR7 : lh7 ≠ 1#64 → HeapReach H7 (rcSupp (bagAdd td6.bag (bagAdd ed.bag
          (bagAdd (v2BagOfOptPtr lh7) (bagAdd (v2BagOfOptPtr sh) Rown))))) lh7 := fun hne =>
        heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (ws3_lctx_lh_reach hLc7 hne)
      have hng7Eq : ng7.toNat = ng6.toNat + 1 := by
        rw [hng7E, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hBdBv : bdE.structLooseBVarRange ≤ 1 := by
        simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hcurLc; omega
      exact hRec nxt lh7 ln7 ng7 te6 ta6 lctx7 H10 ext6 td6 _ m10 hta6L hng7Ge hng7Eq hnxt0 hNxtL10
        (Nat.le_zero.mp (lc_of_open_fvar (off := 0) hBdBv))
        ⟨v2Obs_ctorTypeClean_inst1_fvar _ 0 hBdClean,
         fun h => v2ObsWire_exprNoLit_instFvar _ 0 h⟩ hLe610S
        (fun j hj hjl hjf =>
          let ⟨p, dp, np, hp, hc, he⟩ := v2FvarInLctx_mono hLe67 hPre6.2.2.2.2.2.2.2.1 hLhR6
            (hParF6 j hj hjl hjf).2.1
          v2FvarInLctx_mono hLe710 hLc7 hLhR7 ⟨p, dp, np, hPush7 ▸ List.mem_cons_of_mem _ hp, hc,
            he⟩)
        hPush7 hSl10 (v2Obs_lctxAllCdeclNoLet_mono hLe710 hLc7 hLhR7 hCd7)
        (v2ObsLctxFreshAt_mono hLe710 hWf10 hLc7 hLhR7 (Nat.le_refl _) hFr7)
        (v2ObsLctxNoDup_mono hLe710 hWf10 hLc7 hLhR7 hNd7) hRdy10
        hSav10 hSCd10 hSFr10 hSNd10 hVer6 hPre10 hW15

private theorem ws3_leOn_trans {H1 H2 H3 : LkHeapMap} {R1 R2 R3 : Bag}
    (h12 : LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2)
    (h23 : LkHeapLeOn (HeapReach H2 (rcSupp R2)) H2 H3)
    (hSub1 : ∀ q, R3 q ≤ R1 q) (hSub2 : ∀ q, R3 q ≤ R2 q) :
    LkHeapLeOn (HeapReach H1 (rcSupp R3)) H1 H3 :=
  LkHeapLeOn.trans (h12.anti fun _ => heapReach_mono_roots fun q hq => by
    have := hSub1 q; simp only [rcSupp] at hq ⊢; omega)
    (h23.anti fun p hp => heapReach_mono_roots
      (fun q hq => by have := hSub2 q; simp only [rcSupp] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H1 _)
        (h12.anti fun _ => heapReach_mono_roots fun q hq => by
          have := hSub1 q; simp only [rcSupp] at hq ⊢; omega)
        (fun _ hq => TwoZoneReach.root hq) p hp))

private theorem ws3_sav_bundle {H H' : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {envRaw sh ngIdx ng' : BitVec 64} {lctxNSav : List (BitVec 64)} {Rown : Bag}
    {lkenvTmp : LkEnv} {pfxNm : LkName}
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed) (hWf' : LkHeapWf H')
    (hLeS : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh) Rown))))
      H H')
    (hngGe : ngIdx.toNat ≤ ng'.toNat)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenvTmp) (hSav : LiveLctxChainMemSafe H lctxNSav sh)
    (hSavCd : v2ObsLctxAllCdeclNoLet H lctxNSav) (hSavFr : v2ObsLctxFreshAt pfxNm ngIdx H lctxNSav)
    (hSavNd : v2ObsLctxNoDup H lctxNSav) :
    LiveLctxChainMemSafe H' lctxNSav sh ∧ v2ObsEnvSlotsMatch H' ed lkenvTmp ∧
    v2ObsLctxAllCdeclNoLet H' lctxNSav ∧ v2ObsLctxFreshAt pfxNm ng' H' lctxNSav ∧
    v2ObsLctxNoDup H' lctxNSav := by
  have hShR0 : sh ≠ 1#64 → HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh) Rown)))
      sh := fun hne => heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢
                                                            omega) (ws3_lctx_lh_reach hSav hne)
  refine ⟨?_, v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr sh) Rown) hEnv hWf' hLeS hSlot,
    v2Obs_lctxAllCdeclNoLet_mono hLeS hSav hShR0 hSavCd,
    v2ObsLctxFreshAt_mono hLeS hWf' hSav hShR0 hngGe hSavFr,
    v2ObsLctxNoDup_mono hLeS hWf' hSav hShR0 hSavNd⟩
  cases hSav with
  | nil => exact .nil
  | cons hnin hc hent htl =>
    exact liveLctxChainMemSafe_mono_on hLeS (heapClosed_reach H _)
      (hShR0 (fun h1 => by rw [h1] at hc; exact absurd hc.2.1 (by decide))) (.cons hnin hc hent htl)

private theorem ws3_mk_posGuard {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx ngIdx
    nindices lparams origTy ctors rl rn domP : BitVec 64}
    {te2 isImp hasPrj hasLE : BitVec 32} {par ta seen lctxN : List (BitVec 64)}
    {H5 : LkHeapMap} {ext2 : AllocMap} {ed : LkDecodeEnvData} {td2 : LkDecodeTcStateData}
    {Rrest : Bag} {lkenvTmp : LkEnv} {pfxNm : LkName} {domE : LkExpr}
    {F : Mem 64 → Prop} {m5 : Mem 64}
    (hPre5 : v2IndTcPre st rt pool envRaw stRaw lh ln te2 H5 ext2 ed td2 lctxN Rrest
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m5)
    (hPfx5 : LiveNameIn H5 ngPfx pfxNm) (hDomL5 : LiveExprIn H5 domP domE)
    (hDomPi : v2ObsPiSpineInert lkenvTmp domE = true)
    (hSl5 : v2ObsEnvSlotsMatch H5 ed lkenvTmp) (hCd5 : v2ObsLctxAllCdecl H5 lctxN)
    (hFr5 : v2ObsLctxFreshAt pfxNm ngIdx H5 lctxN) (hNd5 : v2ObsLctxNoDup H5 lctxN)
    (hRdy5 : v2ObsTcWhnfReady H5 envRaw ed td2) :
    ws3PosGuard lkenvTmp rt pool st st domP m5 := by
  have hm5 := hPre5.2.2.2.2.2.2.2.2.2.2.2
  have hLh5 : LkLiveHeapInv rt H5 m5 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm5) hPre5.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  let R1g := LkTwoZoneExtInv rt H5 LkPersistMap.empty ext2 ⋆
    td2.mem (H5, ext2) stRaw rt pool envRaw ⋆ ed.mem (H5, ext2) envRaw ⋆ cell64 st rt ⋆
    cell (t := i32) (st + 164#64) te2 ⋆ cell64 (st + 168#64 + 8#64) ln ⋆
    cell64 (st + 168#64 + 16#64) pool ⋆ cell64 (st + 4912#64 + 8#64) 0#64 ⋆
    cell64 (st + 4912#64 + 16#64) 64#64 ⋆ cell64 (st + 4912#64 + 24#64) 128#64 ⋆
    cell (t := i32) (st + 4912#64 + 32#64) 0#32 ⋆ cell (t := i32) (st + 4912#64 + 36#64) 0#32 ⋆
    cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 104#64) ic ⋆ cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
    array64 (st + 2096#64) ta ⋆ v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F
  let R2g := LkTwoZoneExtInv rt H5 LkPersistMap.empty ext2 ⋆
    td2.mem (H5, ext2) stRaw rt pool envRaw ⋆ v2IndTcOuterMem st rt pool envRaw stRaw lh ln te2
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F))
  let R3g := LkTwoZoneExtInv rt H5 LkPersistMap.empty ext2 ⋆ ed.mem (H5, ext2) envRaw ⋆
    v2IndTcOuterMem st rt pool envRaw stRaw lh ln te2
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F))
  refine ⟨rfl, envRaw, stRaw, lh, ngPfx, ngIdx, H5, ext2, ed, td2, lctxN, pfxNm, domE,
    R1g, R2g, R3g, ?_, hLh5, hPre5.2.2.2.1, hPre5.2.2.2.2.1, hPre5.2.2.2.2.2.2.2.1, hPfx5,
    hDomL5, (by unfold v2IndTcSliceMem at hm5; dsimp only [R2g]; fperm hm5),
    (by unfold v2IndTcSliceMem at hm5; dsimp only [R3g]; fperm hm5),
    hDomPi, hSl5, hCd5, hFr5, hNd5, hRdy5⟩
  unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem sfLocalCtxMem sfNameGenMem sfCtxMem at hm5
  rw [BitVec.add_assoc st 192#64 8#64, show (192#64 : BitVec 64) + 8#64 = 200#64 by decide] at hm5
  dsimp only [R1g]; fperm hm5

private theorem ws3_lift_tele_field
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
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    {st rt pool envRaw stRaw sh sn nparams indName ic ngPfx nindices lparams origTy ctors
      rl rn cs cur i lh ln ngIdx domP : BitVec 64} {te isImp hasPrj hasLE : BitVec 32}
    {par ta seen lctxN lctxNSav : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {Rrest : Bag}
    {pfxNm unE : LkName} {domE bdE : LkExpr} {biE : LkBinderInfo}
    {uRes : LkLevel} {parFids : List LkName} {F : Mem 64 → Prop} {m : Mem 64}
    {kt : Nat} {onCont1 onCont2 : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (hProps : v2ObsWireS3TdOkProps rt pool tdCicOk)
    (hMeta : v2ObsEnvMetaMatch ed
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hst192 : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hparL : par.length = 16) (hFidsL : parFids.length = nparams.toNat) (htaL : ta.length = 32)
    (hngB : ngIdx.toNat + 260 ≤ 0xFFFFFFFF)
    (hcurNe : cur ≠ 0#64) (hcurL : LiveExprIn H cur (.forallE unE domE bdE biE))
    (hcurLc : (LkExpr.forallE unE domE bdE biE).structLooseBVarRange = 0)
    (hDomL : LiveExprIn H domP domE) (hDomEdge : TwoZoneEdge H LkPersistMap.empty cur domP)
    (hDomPi : v2ObsPiSpineInert (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩))
      domE = true)
    (hDomClean : v2ObsExprClean domE = true ∧ v2ObsExprNoLit domE = true)
    (hBdClean : v2ObsCtorTypeClean (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩))
      bdE = true ∧ v2ObsExprNoLit bdE = true)
    (hPfx : LiveNameIn H ngPfx pfxNm) (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
      indName)
    (hIc : LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
      ic)
    (hRl : LiveLevelIn H rl uRes)
    (hRlR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
      rl)
    (hParF : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
      LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      v2FvarInLctx H lctxN (parFids[j]'hjf) ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
        (par[j]'hjl))
    (hSlot : v2ObsEnvSlotsMatch H ed
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hCd : v2ObsLctxAllCdeclNoLet H lctxN) (hFr : v2ObsLctxFreshAt pfxNm ngIdx H lctxN)
    (hNd : v2ObsLctxNoDup H lctxN)
    (hRdy : v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H envRaw ed lctxN td)
    (hSav : LiveLctxChainMemSafe H lctxNSav sh)
    (hSavCd : v2ObsLctxAllCdeclNoLet H lctxNSav) (hSavFr : v2ObsLctxFreshAt pfxNm ngIdx H lctxNSav)
    (hSavNd : v2ObsLctxNoDup H lctxNSav)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m)
    (hRunAfter : ∀ (rcE : BitVec 32) (curX lhX lnX ngX : BitVec 64) (teX : BitVec 32)
        (taX lctxX : List (BitVec 64)) (HX : LkHeapMap) (extX : AllocMap)
        (tdX : LkDecodeTcStateData) (curEX : LkExpr) (mX : Mem 64),
      taX.length = 32 → ngIdx.toNat ≤ ngX.toNat → ngX.toNat ≤ ngIdx.toNat + 260 →
      (rcE = 0#32 → curX ≠ 0#64) → (curX ≠ 0#64 → LiveExprIn HX curX curEX) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H HX →
      v2ObsEnvSlotsMatch HX ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
      LiveLctxChainMemSafe HX lctxNSav sh → v2ObsLctxAllCdeclNoLet HX lctxNSav →
      v2ObsLctxFreshAt pfxNm ngX HX lctxNSav → v2ObsLctxNoDup HX lctxNSav →
      (rcE = 0#32 → tdX.envVer = lkTcEnvVerTag envRaw ed.ver ∧
        v2ObsWireS3CacheReady tdCicOk pfxNm ngX HX envRaw ed lctxNSav tdX) →
      v2IndTcPre st rt pool envRaw stRaw lhX lnX teX HX extX ed tdX lctxX
        (bagAdd (v2BagOfOptPtr curX) (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngX nindices par taX
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) mX →
      v2IndCtorAfterTele (ws3_posEnv (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) tdCicOk
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) rt pool st) st rt sh sn
        (fun rc2 => v2Call1 (ws3_posEnv (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) tdCicOk
            (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) rt pool st)
          "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onCont1 tl rc2) curX i rcE mX →
      v2IndCtorAfterTele (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt sh sn
        (fun rc2 => v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
          "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onCont2 tl rc2) curX i rcE mX)
    (hRec : ∀ (nxt lhX lnX ngX : BitVec 64) (teX : BitVec 32) (taX lctxX : List (BitVec 64))
        (HX : LkHeapMap) (extX : AllocMap) (tdX : LkDecodeTcStateData) (nxtE : LkExpr)
        (mX : Mem 64),
      taX.length = 32 → ngIdx.toNat ≤ ngX.toNat → ngX.toNat ≤ ngIdx.toNat + 260 →
      nxt ≠ 0#64 → LiveExprIn HX nxt nxtE → nxtE.structLooseBVarRange = 0 →
      v2ObsCtorTypeClean (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩))
        nxtE = true ∧ v2ObsExprNoLit nxtE = true →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H HX →
      (∀ j (_hj : j < nparams.toNat) (_hjl : j < par.length) (hjf : j < parFids.length),
        v2FvarInLctx HX lctxX (parFids[j]'hjf)) →
      lctxX = lhX :: lctxN →
      v2ObsEnvSlotsMatch HX ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
      v2ObsLctxAllCdeclNoLet HX lctxX → v2ObsLctxFreshAt pfxNm ngX HX lctxX →
      v2ObsLctxNoDup HX lctxX →
      v2ObsWireS3CacheReady tdCicOk pfxNm ngX HX envRaw ed lctxX tdX →
      LiveLctxChainMemSafe HX lctxNSav sh →
      v2ObsLctxAllCdeclNoLet HX lctxNSav → v2ObsLctxFreshAt pfxNm ngX HX lctxNSav →
      v2ObsLctxNoDup HX lctxNSav → tdX.envVer = lkTcEnvVerTag envRaw ed.ver →
      v2IndTcPre st rt pool envRaw stRaw lhX lnX teX HX extX ed tdX lctxX
        (bagAdd (v2BagOfOptPtr nxt) (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngX nindices par taX
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) mX →
      v2IndCtorTeleLoop (ws3_posEnv (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) tdCicOk
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) rt pool st) st rt
        (v2IndCtorAfterTele (ws3_posEnv (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) tdCicOk
            (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) rt pool st) st rt sh sn
          fun rc2 => v2Call1 (ws3_posEnv (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) tdCicOk
              (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) rt pool st)
            "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onCont1 tl rc2)
        kt nxt (i + 1#64) mX →
      v2IndCtorTeleLoop (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt
        (v2IndCtorAfterTele (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt sh sn
          fun rc2 => v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
            "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onCont2 tl rc2)
        kt nxt (i + 1#64) mX) :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
    let Γp := ws3_posEnv Γc tdCicOk lkenvTmp rt pool st
    let onDoneP := v2IndCtorAfterTele Γp st rt sh sn fun rc2 =>
      v2Call1 Γp "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onCont1 tl rc2
    let onDoneC := v2IndCtorAfterTele Γc st rt sh sn fun rc2 =>
      v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onCont2 tl rc2
    v2Call1 Γp "lk_v2_ind_tc_infer" [i64, i64] i64 (st, domP, ()) (fun dty m2 =>
      if dty = 0#64 then v2Rd32 (st + 164#64) (fun te => onDoneP cur i te) m2
      else v2Call1 Γp "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, dty, ()) (fun ds =>
        v2Call Γp "lk_dec" [i64, i64] [i32] (rt, dty, ()) fun _ m4 =>
          if ds = 0#64 then v2Rd32 (st + 164#64) (fun te => onDoneP cur i te) m4
          else v2IndCtorFieldUniv Γp st rt ds
            (v2IndCtorAfterUniv Γp st rt cur i domP ds onDoneP
              (fun nxt => v2IndCtorTeleLoop Γp st rt onDoneP kt nxt (i + 1#64)))
            (onDoneP cur i) m4) m2) m →
    v2Call1 Γc "lk_v2_ind_tc_infer" [i64, i64] i64 (st, domP, ()) (fun dty m2 =>
      if dty = 0#64 then v2Rd32 (st + 164#64) (fun te => onDoneC cur i te) m2
      else v2Call1 Γc "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, dty, ()) (fun ds =>
        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, dty, ()) fun _ m4 =>
          if ds = 0#64 then v2Rd32 (st + 164#64) (fun te => onDoneC cur i te) m4
          else v2IndCtorFieldUniv Γc st rt ds
            (v2IndCtorAfterUniv Γc st rt cur i domP ds onDoneC
              (fun nxt => v2IndCtorTeleLoop Γc st rt onDoneC kt nxt (i + 1#64)))
            (onDoneC cur i) m4) m2) m := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let Rown := bagAdd (v2BagOfOptPtr ngPfx) Rrest
  have hConj : v2ObsEnvConj Γc :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  have hL12 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hGet := hL12.1.2.2.2.2.1; have hDec := hL12.1.2.2.2.2.2.2.1
  have hInst := hL12.2.1.2.2.2.2.2.2.2.2.2.2.2.1; have hGeq := hL12.2.1.2.2.2.1
  have hMkLoc := v2Obs_mkLocalForExact_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hNorm0 := v2ObsWire_canon_has_level_norm_zero deps api hL2Sub ro hL1Le hB128
  dsimp only; intro hW4
  have hCurR0 : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rown))))) cur :=
    TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcurNe]
      simp only [bagSingle, ↓reduceIte]; omega)
  have hInf1 := v2ObsWire_tcInfer_ver_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
    hPre hDomL (TwoZoneReach.step hCurR0 hDomEdge)
  have hInfW := ws3_tcInfer_unguard
    (ws3_mk_tcPreGuard hPre hDomL (v2ObsWire_exprClean_to_noLet hDomClean.1) hSlot hMeta hCd hFr hNd
      (fun h => absurd h (by decide)) (fun _ => hDomClean.2) hRdy) hW4
  refine v2Call1_mono (v2Obs_call1_conj hConj hInfW hInf1)
    fun dty m1 ⟨⟨hW5, hPg1, hNl1⟩, ⟨te1, H1, ext1, td1, hPost1, hdty0, hdtyNe⟩⟩ => ?_
  have hPre1 := v2Obs_tcPost_to_tcPre hPre.1 hPre.2.1 hPre.2.2.1 hPost1
  have hLe01 := hPost1.1.2
  have hLe01S : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh) Rown))))
      H H1 := hLe01.anti fun _ => heapReach_mono_roots fun q hq => by
    simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega
  have hWf1 := hPre1.2.2.2.2.2.2.2.2.1.1.1
  obtain ⟨hSav1, hSl1, hSCd1, hSFr1, hSNd1⟩ := ws3_sav_bundle hPre.2.2.2.1 hWf1 hLe01S
    (Nat.le_refl _) hSlot hSav hSavCd hSavFr hSavNd
  have hCurL1 : LiveExprIn H1 cur (.forallE unE domE bdE biE) :=
    liveExprIn_mono_on hLe01 (heapClosed_reach H _) hCurR0 hcurL
  by_cases hd0 : dty = 0#64
  · rw [ite_eq_left hd0] at hW5 ⊢
    have hm1 := hPre1.2.2.2.2.2.2.2.2.2.2.2
    refine ws3_rd32_eq (by unfold v2IndTcSliceMem v2IndTcOuterMem at hm1; fperm hm1) hW5 fun hW6 =>
      ?_
    have hPre1' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
      (bagAdd (v2BagOfOptPtr sh) Rown))
      (fun q => by rw [hd0]; simp only [Rown, v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega)
      hPre1
    exact hRunAfter te1 cur lh ln ngIdx te1 ta lctxN H1 ext1 td1 _ m1 htaL (Nat.le_refl _)
      (by omega) (fun h => absurd h (hdty0 hd0)) (fun _ => hCurL1) hLe01S hSl1 hSav1 hSCd1 hSFr1
      hSNd1 (fun h => absurd h (hdty0 hd0)) hPre1' hW6
  · rw [ite_eq_right hd0] at hW5 ⊢
    obtain ⟨_, _, dtyE, hDtyL1⟩ := hdtyNe hd0
    have hLhR0 : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rown))))) lh := fun hne =>
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (ws3_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 hne)
    have hCd1 := v2Obs_lctxAllCdeclNoLet_mono hLe01 hPre.2.2.2.2.2.2.2.1 hLhR0 hCd
    have hFr1 := v2ObsLctxFreshAt_mono hLe01 hWf1 hPre.2.2.2.2.2.2.2.1 hLhR0 (Nat.le_refl _) hFr
    have hNd1 := v2ObsLctxNoDup_mono hLe01 hWf1 hPre.2.2.2.2.2.2.2.1 hLhR0 hNd
    have hDtyR1 : HeapReach H1 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr dty) (bagAdd (v2BagOfOptPtr cur)
          (bagAdd (v2BagOfOptPtr sh) Rown)))))) dty :=
      TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hd0]
        simp only [bagSingle, ↓reduceIte]; omega)
    have hRdy1 := ws3_tcPostGuard_extract hd0 hPost1 hPg1
    have hDtyNl1 := hNl1 hd0 H1 dtyE
      (lkTwoZoneExt_to_liveHeapInv (by fperm hPre1.2.2.2.2.2.2.2.2.2.2.2)
        hPre1.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1) hDtyL1
    have hEs1 := v2ObsWire_tcEnsureSort_ver_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM
      hSemA hPre1 hDtyL1 hDtyR1
    have hEsW := ws3_tcEnsureSort_unguard
      (ws3_mk_tcPreGuard hPre1 hDtyL1 hDtyNl1 hSl1 hMeta hCd1 hFr1 hNd1
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hRdy1) hW5
    refine v2Call1_mono (v2Obs_call1_conj hConj hEsW hEs1)
      fun ds m2 ⟨⟨hW6, hPg2⟩, ⟨te2, H2, ext2, td2, hPost2, hds0, hdsNe⟩⟩ => ?_
    have hPre2 := v2Obs_tcPost_to_tcPre hPre1.1 hPre1.2.1 hPre1.2.2.1 hPost2
    have hPre2Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr dty)
      (bagAdd (v2BagOfOptPtr ds) (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rown))))
      (fun q => by simp only [Rown, bagAdd]; omega) hPre2
    refine ws3_c_conj hConj (by decide) (by decide) (by decide) hW6
      (ws3_dec_step_call hDec hd0 hPre2Sw) fun _ m3 hW7 ⟨H3, hLe23, hPre3⟩ => ?_
    have hLe13 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rown)))))) H1 H3 :=
      ws3_leOn_trans hPost2.1.2 hLe23 (fun q => by simp only [Rown, bagAdd]; omega)
        (fun q => by simp only [Rown, bagAdd]; omega)
    have hLe03 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rown)))))) H H3 :=
      ws3_leOn_trans hLe01 hLe13 (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)
    have hLe03S : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh) Rown))))
        H H3 := hLe03.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega
    have hWf3 := hPre3.2.2.2.2.2.2.2.2.1.1.1
    obtain ⟨hSav3, hSl3, hSCd3, hSFr3, hSNd3⟩ := ws3_sav_bundle hPre.2.2.2.1 hWf3 hLe03S
      (Nat.le_refl _) hSlot hSav hSavCd hSavFr hSavNd
    have hCurL3 : LiveExprIn H3 cur (.forallE unE domE bdE biE) :=
      liveExprIn_mono_on hLe03 (heapClosed_reach H _) hCurR0 hcurL
    by_cases hdsz : ds = 0#64
    · rw [ite_eq_left hdsz] at hW7 ⊢
      have hm3 := hPre3.2.2.2.2.2.2.2.2.2.2.2
      refine ws3_rd32_eq (by unfold v2IndTcSliceMem v2IndTcOuterMem at hm3; fperm hm3) hW7
        fun hW8 => ?_
      have hPre3' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfOptPtr sh) Rown))
        (fun q => by rw [hdsz]; simp only [v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega)
        hPre3
      exact hRunAfter te2 cur lh ln ngIdx te2 ta lctxN H3 ext2 td2 _ m3 htaL (Nat.le_refl _)
        (by omega) (fun h => absurd h (hds0 hdsz)) (fun _ => hCurL3) hLe03S hSl3 hSav3 hSCd3 hSFr3
        hSNd3 (fun h => absurd h (hds0 hdsz)) hPre3' hW8
    · rw [ite_eq_right hdsz] at hW7 ⊢
      obtain ⟨_, _, uF, hDsL2⟩ := hdsNe hdsz
      have hRdy2 := ws3_tcPostGuard_extract hdsz hPost2 hPg2
      have hRdy3 : v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H3 envRaw ed lctxN td2 :=
        v2ObsWire_s3CacheReady_mono hProps hPre2.2.2.2.2.1 hPre2.2.2.2.2.2.2.2.1 hWf3
          (Nat.le_refl _)
          (hLe23.anti fun _ => heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq
                                                                   simp only [rcSupp, bagAdd]
                                                                   omega) hRdy2
      have hDsL3 : LiveExprIn H3 ds (.sort uF) :=
        liveExprIn_mono_on hLe23 (heapClosed_reach H2 _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hdsz]
          simp only [bagSingle, ↓reduceIte]; omega)) hDsL2
      have hSubS : ∀ p, HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) Rown)) p →
          HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh) Rown))) p := fun _ =>
        heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega
      have hRl3 := liveLevelIn_mono_on hLe03S (heapClosed_reach H _) (hSubS _ hRlR) hRl
      have hRlR3 : HeapReach H3 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur)
          (bagAdd (v2BagOfOptPtr sh) Rown)))) rl :=
        heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H _) (hLe03S.anti fun _ => hSubS _)
            (fun _ hq => TwoZoneReach.root hq) rl hRlR)
      refine ws3_lift_fieldUniv hConj hGet hDec hGeq hNorm0 hdsz hDsL3 hRl3 hRlR3 hPre3 hW7
        (fun H4 m4 hLe34 hPre4 hW8 => ?_) (fun rcE H4 m4 hrcE hLe34 hPre4 hW8 => ?_)
      · unfold v2IndCtorAfterUniv at hW8 ⊢
        refine ws3_c_conj hConj (by decide) (by decide) (by decide) hW8
          (ws3_dec_step_call hDec hdsz hPre4) fun _ m5 hW9 ⟨H5, hLe45, hPre5⟩ => ?_
        have hLe35 : LkHeapLeOn (HeapReach H3 (rcSupp (bagAdd td2.bag (bagAdd ed.bag
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur)
              (bagAdd (v2BagOfOptPtr sh) Rown))))))) H3 H5 :=
          ws3_leOn_trans hLe34 hLe45 (fun q => by simp only [bagAdd]; omega)
            (fun q => by simp only [bagAdd]; omega)
        have hLe05 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rown)))))) H H5 :=
          ws3_leOn_trans hLe03 hLe35 (fun _ => Nat.le_refl _)
            (fun q => by simp only [bagAdd]; omega)
        have hLe05S : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag
            (bagAdd (v2BagOfOptPtr sh) Rown)))) H H5 :=
          hLe05.anti fun _ => heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢
                                                                  omega
        have hWf5 := hPre5.2.2.2.2.2.2.2.2.1.1.1
        have hSl5 := v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr sh) Rown) hPre.2.2.2.1
          hWf5 hLe05S hSlot
        have hCd5 := v2Obs_lctxAllCdeclNoLet_mono hLe05 hPre.2.2.2.2.2.2.2.1 hLhR0 hCd
        have hFr5 := v2ObsLctxFreshAt_mono hLe05 hWf5 hPre.2.2.2.2.2.2.2.1 hLhR0 (Nat.le_refl _) hFr
        have hNd5 := v2ObsLctxNoDup_mono hLe05 hWf5 hPre.2.2.2.2.2.2.2.1 hLhR0 hNd
        have hRdy5 : v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H5 envRaw ed lctxN td2 :=
          v2ObsWire_s3CacheReady_mono hProps hPre3.2.2.2.2.1 hPre3.2.2.2.2.2.2.2.1 hWf5
            (Nat.le_refl _) hLe35 hRdy3
        have hDomL5 : LiveExprIn H5 domP domE :=
          liveExprIn_mono_on hLe05 (heapClosed_reach H _) (TwoZoneReach.step hCurR0 hDomEdge) hDomL
        have hPfx5 : LiveNameIn H5 ngPfx pfxNm :=
          liveNameIn_mono_on hLe05S (heapClosed_reach H _) (hSubS _ (TwoZoneReach.root (by
            have hne := v2_pos_liveName_ne_zero hPfx
            simp only [Rown, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
            simp only [bagSingle, ↓reduceIte]; omega))) hPfx
        have hLift5 : ∀ p, HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) Rown)) p →
            HeapReach H5 (rcSupp (bagAdd (v2BagOfOptPtr sh) Rown)) p := fun p hp =>
          heapReach_mono_leOn_sub (heapClosed_reach H _) (hLe05S.anti fun _ => hSubS _)
            (fun _ hq => TwoZoneReach.root hq) p hp
        have hGuard5 := ws3_mk_posGuard hPre5 hPfx5 hDomL5 hDomPi hSl5
          (v2Obs_lctxAllCdeclNoLet_to_allCdecl hCd5) hFr5 hNd5
          (v2Obs_tcWhnfNoLetReady_to_whnfReady (v2ObsWire_s3CacheReady_to_whnfNoLetReady hRdy5))
        let RposRest := bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rrest)
        have hPre5Pos : v2IndTcPre st rt pool envRaw stRaw lh ln te2 H5 ext2 ed td2 lctxN
            (bagAdd (v2BagOfOptPtr ngPfx) RposRest)
            (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
              (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m5 :=
          v2_pos_tcPre_rebag (fun q => by simp only [RposRest, Rown, bagAdd]; omega) hPre5
        have hPosPre5 : v2IndPosPre st rt pool envRaw stRaw lh ln te2 nparams indName ic ngPfx ngIdx
            nindices par ta H5 ext2 ed td2 lctxN RposRest pfxNm lkIt.name
            (.const lkIt.name (lps.map LkLevel.param))
            (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F) m5 :=
          ⟨hst192, by omega, hnpLe, hniLe, hparL, htaL, hPfx5,
           liveNameIn_mono_on hLe05S (heapClosed_reach H _) (hSubS _ hIndNmR) hIndNm,
           heapReach_mono_roots (fun q hq => by
             simp only [RposRest, Rown, rcSupp, bagAdd] at hq ⊢; omega) (hLift5 indName hIndNmR),
           liveExprIn_mono_on hLe05S (heapClosed_reach H _) (hSubS _ hIcR) hIc,
           heapReach_mono_roots (fun q hq => by
             simp only [RposRest, Rown, rcSupp, bagAdd] at hq ⊢; omega) (hLift5 ic hIcR),
           (fun j hj hjl =>
             let ⟨hL, _, hR⟩ := hParF j hj hjl (by omega)
             ⟨_, liveExprIn_mono_on hLe05S (heapClosed_reach H _) (hSubS _ hR) hL,
              heapReach_mono_roots (fun q hq => by
                simp only [RposRest, Rown, rcSupp, bagAdd] at hq ⊢; omega) (hLift5 _ hR)⟩),
           hPre5Pos⟩
        have hDomR5 : HeapReach H5 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr ngPfx) RposRest)))) domP :=
          heapReach_mono_roots (fun q hq => by
            simp only [RposRest, Rown, rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe05
              (fun _ hq => TwoZoneReach.root hq) domP (TwoZoneReach.step hCurR0 hDomEdge))
        have hDomLc : domE.structLooseBVarRange = 0 := by
          simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hcurLc; exact hcurLc.1
        refine v2Call1_mono (v2Obs_call1_conj hConj (ws3_pos_unguard hGuard5 hW9)
          (v2ObsWire_checkPositivity_ver_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
            hProps hPosPre5 hDomL5 hDomR5 hDomLc hDomPi (v2ObsWire_exprClean_to_noLet hDomClean.1)
            hSl5 (v2Obs_lctxAllCdeclNoLet_to_allCdecl hCd5) hFr5 hNd5 hRdy5))
          fun prc m6 ⟨hW10, te6, ng6, ta6, H6, ext6, td6, hPosP6, hng6Ge, hVer6, hRdy6⟩ => ?_
        have hPre6 : v2IndTcPre st rt pool envRaw stRaw lh ln te6 H6 ext6 ed td6 lctxN
            (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rown))
            (v2IndPosExtraMem st pool nparams indName ic ngPfx ng6 nindices par ta6
              (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m6 :=
          v2_pos_tcPre_rebag (fun q => by simp only [RposRest, Rown, bagAdd]; omega) hPosP6.2.2.2
        have hta6L : ta6.length = 32 := hPosP6.1
        have hng6Le : ng6.toNat ≤ ngIdx.toNat + 256 := hPosP6.2.1
        have hLe56 : LkHeapLeOn (HeapReach H5 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rown)))))) H5 H6 :=
          hPosP6.2.2.1.2.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [RposRest, Rown, rcSupp, bagAdd] at hq ⊢; omega
        have hLe06 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rown)))))) H H6 :=
          LkHeapLeOn.trans hLe05 (hLe56.anti fun p hp =>
            heapReach_mono_leOn_sub (heapClosed_reach H _) hLe05
              (fun _ hq => TwoZoneReach.root hq) p hp)
        have hLe06S : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag
            (bagAdd (v2BagOfOptPtr sh) Rown)))) H H6 :=
          hLe06.anti fun _ => heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢
                                                                  omega
        have hWf6 := hPre6.2.2.2.2.2.2.2.2.1.1.1
        obtain ⟨hSav6, hSl6, hSCd6, hSFr6, hSNd6⟩ := ws3_sav_bundle hPre.2.2.2.1 hWf6 hLe06S
          hng6Ge hSlot hSav hSavCd hSavFr hSavNd
        have hCurL6 : LiveExprIn H6 cur (.forallE unE domE bdE biE) :=
          liveExprIn_mono_on hLe06 (heapClosed_reach H _) hCurR0 hcurL
        by_cases hprc : prc ≠ 0#32
        · rw [ite_eq_left hprc] at hW10 ⊢
          exact hRunAfter prc cur lh ln ng6 te6 ta6 lctxN H6 ext6 td6 _ m6 hta6L hng6Ge (by omega)
            (fun h => absurd h hprc) (fun _ => hCurL6) hLe06S hSl6 hSav6 hSCd6 hSFr6 hSNd6
            (fun h => absurd h hprc) hPre6 hW10
        · rw [ite_eq_right hprc] at hW10 ⊢
          have hLift6 : ∀ p, HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) Rown)) p →
              HeapReach H6 (rcSupp (bagAdd (v2BagOfOptPtr sh) Rown)) p := fun p hp =>
            heapReach_mono_leOn_sub (heapClosed_reach H _) (hLe06S.anti fun _ => hSubS _)
              (fun _ hq => TwoZoneReach.root hq) p hp
          exact ws3_lift_tele_afterPos hConj hProps hGet hDec hInst hMkLoc hst192 hta6L (by omega)
            hcurNe hCurL6 hcurLc (v2ObsWire_exprClean_to_noLet hDomClean.1) hBdClean.1
            (liveNameIn_mono_on hLe06S (heapClosed_reach H _) (hSubS _ (TwoZoneReach.root (by
              have hne := v2_pos_liveName_ne_zero hPfx
              simp only [Rown, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
              simp only [bagSingle, ↓reduceIte]; omega))) hPfx)
            (fun j hj hjl hjf =>
              let ⟨hL, hIn, hR⟩ := hParF j hj hjl hjf
              ⟨liveExprIn_mono_on hLe06S (heapClosed_reach H _) (hSubS _ hR) hL,
               v2FvarInLctx_mono hLe06 hPre.2.2.2.2.2.2.2.1 hLhR0 hIn, hLift6 _ hR⟩)
            hSl6 (v2Obs_lctxAllCdeclNoLet_mono hLe06 hPre.2.2.2.2.2.2.2.1 hLhR0 hCd)
            (v2ObsLctxFreshAt_mono hLe06 hWf6 hPre.2.2.2.2.2.2.2.1 hLhR0 hng6Ge hFr)
            (v2ObsLctxNoDup_mono hLe06 hWf6 hPre.2.2.2.2.2.2.2.1 hLhR0 hNd) hRdy6
            hSav6 hSCd6 hSFr6 hSNd6 (hVer6 (Classical.not_not.mp hprc)) hPre6 hW10
            (fun rcE curX lhX lnX ngX teX taX lctxX HX extX tdX curEX mX htaX hngX hngXL hNeX hLX
                hLe6X =>
              hRunAfter rcE curX lhX lnX ngX teX taX lctxX HX extX tdX curEX mX htaX
                (Nat.le_trans hng6Ge hngX) (by omega) hNeX hLX
                (LkHeapLeOn.trans hLe06S (hLe6X.anti fun p hp =>
                  heapReach_mono_leOn_sub (heapClosed_reach H _) hLe06S
                    (fun _ hq => TwoZoneReach.root hq) p hp)))
            (fun nxt lhX lnX ngX teX taX lctxX HX extX tdX nxtE mX htaX hngX hngXEq hNeX hLX hLcX
                hClX hLe6X hParFvX hPushX =>
              hRec nxt lhX lnX ngX teX taX lctxX HX extX tdX nxtE mX htaX
                (Nat.le_trans hng6Ge hngX) (by omega) hNeX hLX hLcX ⟨hClX.1, hClX.2 hBdClean.2⟩
                (LkHeapLeOn.trans hLe06S (hLe6X.anti fun p hp =>
                  heapReach_mono_leOn_sub (heapClosed_reach H _) hLe06S
                    (fun _ hq => TwoZoneReach.root hq) p hp)) hParFvX hPushX)
      · have hLe04S : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag
            (bagAdd (v2BagOfOptPtr sh) Rown)))) H H4 :=
          ws3_leOn_trans hLe03S hLe34 (fun _ => Nat.le_refl _)
            (fun q => by simp only [bagAdd]; omega)
        have hLe04 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rown)))))) H H4 :=
          ws3_leOn_trans hLe03 hLe34 (fun _ => Nat.le_refl _)
            (fun q => by simp only [bagAdd]; omega)
        have hWf4 := hPre4.2.2.2.2.2.2.2.2.1.1.1
        obtain ⟨hSav4, hSl4, hSCd4, hSFr4, hSNd4⟩ := ws3_sav_bundle hPre.2.2.2.1 hWf4 hLe04S
          (Nat.le_refl _) hSlot hSav hSavCd hSavFr hSavNd
        have hCurL4 : LiveExprIn H4 cur (.forallE unE domE bdE biE) :=
          liveExprIn_mono_on hLe04 (heapClosed_reach H _) hCurR0 hcurL
        exact hRunAfter rcE cur lh ln ngIdx te2 ta lctxN H4 ext2 td2 _ m4 htaL (Nat.le_refl _)
          (by omega) (fun h => absurd h hrcE) (fun _ => hCurL4) hLe04S hSl4 hSav4 hSCd4 hSFr4
          hSNd4 (fun h => absurd h hrcE) hPre4 hW8

private theorem ws3_tcSlice_par_cell {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx ngIdx
    nindices lparams origTy ctors rl rn : BitVec 64} {te isImp hasPrj hasLE : BitVec 32}
    {par ta seen : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {F Rpar : Mem 64 → Prop} {m : Mem 64} {i : Nat}
    (hi : i < par.length)
    (hP1 : array64 (st + 272#64) par =
      (cell64 (st + 272#64 + BitVec.ofNat 64 (i * 8)) (par[i]'hi) ⋆ Rpar))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F))) m) :
    (cell64 (st + 272#64 + BitVec.ofNat 64 (i * 8)) (par[i]'hi) ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
       ed.mem (H, ext) envRaw ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
       cell (t := i32) (st + 164#64) te ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
       cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) ic ⋆
       sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) nindices ⋆ Rpar ⋆
       array64 (st + 2096#64) ta ⋆
       v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m := by
  unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; rw [hP1] at hm; fperm hm

private theorem ws3_tele_runAfter {Γc : Env}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    {lkenvTmp : LkEnv} {st rt pool envRaw stRaw sh sn nparams indName ic ngPfx nindices lparams
      origTy ctors rl rn cs c0P tlP i ngIdx : BitVec 64} {isImp hasPrj hasLE : BitVec 32}
    {par seen lctxNSav : List (BitVec 64)} {H : LkHeapMap} {ed : LkDecodeEnvData} {Rrest : Bag}
    {pfxNm indNm : LkName} {icE : LkExpr} {parFids : List LkName} {F : Mem 64 → Prop}
    {onCont1 onCont2 : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (hConj : v2ObsEnvConj Γc) (hProps : v2ObsWireS3TdOkProps rt pool tdCicOk)
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec) (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hValAppS : Γc.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16) (hparL : par.length = 16)
    (hFidsL : parFids.length = nparams.toNat)
    (hIndNm : LiveNameIn H indName indNm)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
      indName)
    (hIc : LiveExprIn H ic icE)
    (hIcR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
      ic)
    (hCs : LkTwoZoneCtor H LkPersistMap.empty cs 1 [c0P, tlP] [])
    (hCsR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
      cs)
    (hParF : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
      LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
        (par[j]'hjl))
    (hDone : ∀ rc2 ng' te' ta' H' ext' td' m', ta'.length = 32 → ngIdx.toNat ≤ ng'.toNat →
      ng'.toNat ≤ ngIdx.toNat + (nparams.toNat + 64 - max i.toNat nparams.toNat) * 260 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))) H H' →
      v2ObsEnvSlotsMatch H' ed lkenvTmp → v2ObsLctxAllCdeclNoLet H' lctxNSav →
      v2ObsLctxFreshAt pfxNm ng' H' lctxNSav → v2ObsLctxNoDup H' lctxNSav →
      (rc2 = 0#32 → td'.envVer = lkTcEnvVerTag envRaw ed.ver ∧
        v2ObsWireS3CacheReady tdCicOk pfxNm ng' H' envRaw ed lctxNSav td') →
      v2IndTcPre st rt pool envRaw stRaw sh sn te' H' ext' ed td' lctxNSav
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
      onCont1 tlP rc2 m' → onCont2 tlP rc2 m') :
    let Rown := bagAdd (v2BagOfOptPtr ngPfx) Rrest
    ∀ (rcE : BitVec 32) (curX lhX lnX ngX : BitVec 64) (teX : BitVec 32)
      (taX lctxX : List (BitVec 64)) (HX : LkHeapMap) (extX : AllocMap)
      (tdX : LkDecodeTcStateData) (curEX : LkExpr) (mX : Mem 64),
      taX.length = 32 → ngIdx.toNat ≤ ngX.toNat →
      ngX.toNat ≤ ngIdx.toNat + (nparams.toNat + 64 - max i.toNat nparams.toNat) * 260 →
      (rcE = 0#32 → curX ≠ 0#64) → (curX ≠ 0#64 → LiveExprIn HX curX curEX) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh) Rown)))) H HX →
      v2ObsEnvSlotsMatch HX ed lkenvTmp → LiveLctxChainMemSafe HX lctxNSav sh →
      v2ObsLctxAllCdeclNoLet HX lctxNSav → v2ObsLctxFreshAt pfxNm ngX HX lctxNSav →
      v2ObsLctxNoDup HX lctxNSav →
      (rcE = 0#32 → tdX.envVer = lkTcEnvVerTag envRaw ed.ver ∧
        v2ObsWireS3CacheReady tdCicOk pfxNm ngX HX envRaw ed lctxNSav tdX) →
      v2IndTcPre st rt pool envRaw stRaw lhX lnX teX HX extX ed tdX lctxX
        (bagAdd (v2BagOfOptPtr curX) (bagAdd (v2BagOfOptPtr sh) Rown))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngX nindices par taX
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) mX →
      v2IndCtorAfterTele (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) st rt sh sn
        (fun rc2 => v2Call1 (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) "lk_ctor_get"
          [i64, i32] i64 (cs, 1#32, ()) fun tl => onCont1 tl rc2) curX i rcE mX →
      v2IndCtorAfterTele Γc st rt sh sn
        (fun rc2 => v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl =>
          onCont2 tl rc2) curX i rcE mX := by
  dsimp only
  let Rown := bagAdd (v2BagOfOptPtr ngPfx) Rrest
  have hSubS : ∀ p, HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) Rown)) p →
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh) Rown))) p := fun _ =>
    heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega
  intro rcE curX lhX lnX ngX teX taX lctxX HX extX tdX curEX mX htaX hngX hngXLe hNeX hLX hLeX
    hSlX hSavX hSCdX hSFrX hSNdX hVX hPreX hWA
  have hLiftX : ∀ p, HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) Rown)) p →
      HeapReach HX (rcSupp (bagAdd (v2BagOfOptPtr sh) Rown)) p := fun p hp =>
    heapReach_mono_leOn_sub (heapClosed_reach H _) (hLeX.anti fun _ => hSubS _)
      (fun _ hq => TwoZoneReach.root hq) p hp
  exact ws3_lift_afterTele hConj hGet hDec hValAppS hnpLe hniLe hparL htaX hNeX hLX
    (liveNameIn_mono_on hLeX (heapClosed_reach H _) (hSubS _ hIndNmR) hIndNm)
    (hLiftX indName hIndNmR)
    (liveExprIn_mono_on hLeX (heapClosed_reach H _) (hSubS _ hIcR) hIc) (hLiftX ic hIcR)
    (fun j hj hjl => let ⟨hL, hR⟩ := hParF j hj hjl (by omega)
      ⟨_, liveExprIn_mono_on hLeX (heapClosed_reach H _) (hSubS _ hR) hL, hLiftX _ hR⟩)
    (lkTwoZoneCtor_monoOn hLeX.to_lkHeapMonoOn (hSubS _ hCsR) hCs) (hLiftX cs hCsR) hSavX
    hPreX hWA fun rc2 ta' H' m' hRc2Imp hta' hLe' hPre' ho1 =>
      have hLeE : LkHeapLeOn (HeapReach HX (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
          Rown)))) HX H' := hLe'.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega
      have ⟨_, hSl', hSCd', hSFr', hSNd'⟩ := ws3_sav_bundle hPreX.2.2.2.1
        hPre'.2.2.2.2.2.2.2.2.1.1.1 hLeE (Nat.le_refl _) hSlX hSavX hSCdX hSFrX hSNdX
      hDone rc2 ngX teX ta' H' extX tdX m' hta' hngX hngXLe
        (ws3_leOn_trans hLeX hLeE (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _))
        hSl' hSCd' hSFr' hSNd'
        (fun hrc2 => let ⟨hV1, hR1⟩ := hVX (hRc2Imp hrc2)
          ⟨hV1, v2ObsWire_s3CacheReady_mono hProps hPreX.2.2.2.2.1 hSavX
            hPre'.2.2.2.2.2.2.2.2.1.1.1 (Nat.le_refl _) hLe' hR1⟩)
        hPre' ho1

public section

/-- Lifts `v2IndCtorTeleLoop` (with `v2IndCtorAfterTele`) from `ws3_posEnv` back to real `Γc`
by threading pure-data invariants and discharging `ws3PosGuard` at every field positivity call! -/
theorem ws3_lift_teleLoop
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
    {st rt pool envRaw stRaw sh sn nparams indName ic ngPfx nindices lparams origTy ctors
      rl rn cs c0P tlP : BitVec 64} {isImp hasPrj hasLE : BitVec 32}
    {par seen lctxNSav : List (BitVec 64)} {ed : LkDecodeEnvData} {Rrest : Bag}
    {pfxNm : LkName} {uRes : LkLevel} {parFids : List LkName} {F : Mem 64 → Prop}
    (hS3Tc : v2ObsWireS3TcSound L1Mod L2PlainMod semL2Plain ro rt pool InBound budInd envInd
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps okInd tdCicOk)
    (hMeta : v2ObsEnvMetaMatch ed
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hEnvNl : v2ObsEnvNoLet (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hst192 : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hparL : par.length = 16) (hFidsL : parFids.length = nparams.toNat) :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
    let Γp := ws3_posEnv Γc tdCicOk lkenvTmp rt pool st
    let Rown := bagAdd (v2BagOfOptPtr ngPfx) Rrest
    ∀ (kt : Nat) (cur i lh ln ngIdx : BitVec 64) (te : BitVec 32)
      (ta lctxN : List (BitVec 64)) (H : LkHeapMap) (ext : AllocMap)
      (td : LkDecodeTcStateData) (curE : LkExpr) (m : Mem 64)
      (onCont1 onCont2 : BitVec 64 → BitVec 32 → Mem 64 → Prop),
      ta.length = 32 → i.toNat ≤ nparams.toNat + 64 →
      ngIdx.toNat + (nparams.toNat + 64 - max i.toNat nparams.toNat) * 260 ≤ 0xFFFFFFFF →
      cur ≠ 0#64 → LiveExprIn H cur curE → curE.structLooseBVarRange = 0 →
      v2ObsCtorTypeClean lkenvTmp curE = true ∧ v2ObsExprNoLit curE = true →
      LiveNameIn H ngPfx pfxNm → LiveNameIn H indName lkIt.name →
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) Rown)) indName →
      LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)) →
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) Rown)) ic →
      LiveLevelIn H rl uRes → HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) Rown)) rl →
      LkTwoZoneCtor H LkPersistMap.empty cs 1 [c0P, tlP] [] →
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) Rown)) cs →
      (∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
        LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
        v2FvarInLctx H lctxN (parFids[j]'hjf) ∧
        HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) Rown)) (par[j]'hjl)) →
      v2ObsEnvSlotsMatch H ed lkenvTmp → v2ObsLctxAllCdeclNoLet H lctxN →
      v2ObsLctxFreshAt pfxNm ngIdx H lctxN → v2ObsLctxNoDup H lctxN →
      v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H envRaw ed lctxN td →
      LiveLctxChainMemSafe H lctxNSav sh → v2ObsLctxAllCdeclNoLet H lctxNSav →
      v2ObsLctxFreshAt pfxNm ngIdx H lctxNSav → v2ObsLctxNoDup H lctxNSav →
      (∃ Δpar, v2ObsWireLctxOk envInd lkenvTmp lps H lctxNSav sh Δpar) →
      (i.toNat < nparams.toNat → lh = sh ∧ lctxN = lctxNSav) →
      (∃ extL, lctxN = extL ++ lctxNSav) →
      td.envVer = lkTcEnvVerTag envRaw ed.ver →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rown))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m →
      v2IndCtorTeleLoop Γp st rt
        (v2IndCtorAfterTele Γp st rt sh sn fun rc2 =>
          v2Call1 Γp "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onCont1 tl rc2)
        kt cur i m →
      (∀ rc2 ng' te' ta' H' ext' td' m', ta'.length = 32 → ngIdx.toNat ≤ ng'.toNat →
        ng'.toNat ≤ ngIdx.toNat + (nparams.toNat + 64 - max i.toNat nparams.toNat) * 260 →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh) Rown)))) H H' →
        v2ObsEnvSlotsMatch H' ed lkenvTmp → v2ObsLctxAllCdeclNoLet H' lctxNSav →
        v2ObsLctxFreshAt pfxNm ng' H' lctxNSav → v2ObsLctxNoDup H' lctxNSav →
        (rc2 = 0#32 → td'.envVer = lkTcEnvVerTag envRaw ed.ver ∧
          v2ObsWireS3CacheReady tdCicOk pfxNm ng' H' envRaw ed lctxNSav td') →
        v2IndTcPre st rt pool envRaw stRaw sh sn te' H' ext' ed td' lctxNSav Rown
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
            (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
        onCont1 tlP rc2 m' → onCont2 tlP rc2 m') →
      v2IndCtorTeleLoop Γc st rt
        (v2IndCtorAfterTele Γc st rt sh sn fun rc2 =>
          v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onCont2 tl rc2)
        kt cur i m := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let Rown := bagAdd (v2BagOfOptPtr ngPfx) Rrest
  have hConj : v2ObsEnvConj Γc :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  have hL12 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hPosHelp := v2Obs_posHelperCallees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hTag := hL12.1.2.2.2.1; have hGet := hL12.1.2.2.2.2.1; have hDec := hL12.1.2.2.2.2.2.2.1
  have hInst := hL12.2.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hLctxTy := hL12.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hValAppS : Γc.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec := hPosHelp.2.2.2.2.2.1
  dsimp only
  intro kt; induction kt with
  | zero =>
    intro cur i lh ln ngIdx te ta lctxN H ext td curE m onCont1 onCont2 htaL _ _ hcurNe hcurL _ _
      _ hIndNm hIndNmR hIc hIcR _ _ hCs hCsR hParF hSlot _ _ _ hRdy hSav hSavCd hSavFr hSavNd
      _ _ hSuf hVer hPre hW hDone
    have hLh : LkLiveHeapInv rt H m :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hPre.2.2.2.2.2.2.2.2.2.2.2)
        hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    obtain ⟨tag, hTagSpec, _⟩ := v2Obs_ctor_tag_of_liveExpr hLh hcurL
    refine ws3_ro1 hConj (by decide) (by decide) (by decide) hW
      ⟨fun r mx => r.1 = tag ∧ mx = m, hTag _ _ _ _ hTagSpec, fun _ _ h => h.2⟩
      fun tg ⟨htg, hAft⟩ =>
      ⟨htg, ws3_lift_afterTele hConj hGet hDec hValAppS hnpLe hniLe hparL htaL (fun _ => hcurNe)
        (fun _ => hcurL) hIndNm hIndNmR hIc hIcR
        (fun j hj hjl => let ⟨hL, _, hR⟩ := hParF j hj hjl (by omega); ⟨_, hL, hR⟩)
        hCs hCsR hSav hPre hAft fun rc2 ta' H' m' _ hta' hLe' hPre' ho1 =>
          have hLeE : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
              Rown)))) H H' := hLe'.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega
          have ⟨_, hSl', hSCd', hSFr', hSNd'⟩ := ws3_sav_bundle hPre.2.2.2.1
            hPre'.2.2.2.2.2.2.2.2.1.1.1 hLeE (Nat.le_refl _) hSlot hSav hSavCd hSavFr hSavNd
          let ⟨_, hSufEq⟩ := hSuf
          hDone rc2 ngIdx te ta' H' ext td m' hta' (Nat.le_refl _) (by omega) hLeE hSl' hSCd' hSFr'
            hSNd' (fun _ => ⟨hVer, v2ObsWire_s3CacheReady_mono hS3Tc.1 hPre.2.2.2.2.1 hSav
              hPre'.2.2.2.2.2.2.2.2.1.1.1 (Nat.le_refl _) hLe'
              (v2ObsWire_s3CacheReady_restore hS3Tc.1 (hSufEq ▸ hRdy))⟩) hPre' ho1⟩
  | succ kt ih =>
    intro cur i lh ln ngIdx te ta lctxN H ext td curE m onCont1 onCont2 htaL hiLe hngB hcurNe hcurL
      hcurLc hClean hPfx hIndNm hIndNmR hIc hIcR hRl hRlR hCs hCsR hParF hSlot hCd hFr hNd hRdy
      hSav hSavCd hSavFr hSavNd hParOkSav hLtSav hSuf hVer hPre hW hDone
    have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
    have hLh0 : LkLiveHeapInv rt H m :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hm0) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    obtain ⟨tag, hTagSpec, hTagIff⟩ := v2Obs_ctor_tag_of_liveExpr hLh0 hcurL
    unfold v2IndCtorTeleLoop at hW ⊢
    refine ws3_c1_conj hConj (by decide) (by decide) (by decide) hW
      (v2Obs_call1_of_has (k := fun r mx => r = tag ∧ mx = m) hTag hTagSpec)
      fun tg mx hW1 ⟨htgEq, hmx⟩ => ?_
    cases htgEq; cases hmx
    have hSubS : ∀ p, HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) Rown)) p →
        HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh) Rown))) p := fun _ =>
      heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega
    have hRunAfter := ws3_tele_runAfter (lkenvTmp := lkenvTmp) (i := i) (ngIdx := ngIdx)
      (onCont1 := onCont1) (onCont2 := onCont2) hConj hS3Tc.1 hGet hDec hValAppS hnpLe hniLe hparL
      hFidsL hIndNm hIndNmR hIc hIcR hCs hCsR
      (fun j hj hjl hjf => ⟨(hParF j hj hjl hjf).1, (hParF j hj hjl hjf).2.2⟩) hDone
    by_cases htg7 : tag = 7#32
    · rw [ite_eq_left htg7] at hW1 ⊢
      obtain ⟨unE, domE, bdE, biE, rfl⟩ := hTagIff.mp htg7
      have hcurL' := hcurL
      obtain ⟨_, domP, bdP, hcCur, _, hDomL, hBdL⟩ := hcurL'
      have ⟨eDom, _, _, hGetDom⟩ := v2_ctor_obj_cell64 (rt := rt) hcCur (k := 1) (by simp) (by simp)
      have ⟨eBd, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCur (k := 2) (by simp) (by simp)
      simp only [v2ObsCtorTypeClean, v2ObsExprNoLit, Bool.and_eq_true] at hClean
      have hDomPi : v2ObsPiSpineInert lkenvTmp domE = true := hClean.1.1.1.1
      have hDomClean : v2ObsExprClean domE = true := hClean.1.1.1.2
      have hBdClean : v2ObsCtorTypeClean lkenvTmp bdE = true := hClean.1.2
      have hDomNoLit : v2ObsExprNoLit domE = true := hClean.2.1
      have hBdNoLit : v2ObsExprNoLit bdE = true := hClean.2.2
      unfold v2IndCtorTeleStep at hW1 ⊢
      refine ws3_c1_conj hConj (by decide) (by decide) (by decide) hW1
        (v2Obs_call1_of_has (k := fun r mx => r = domP ∧ mx = m) hGet
          (hGetDom (by decide) m hLh0 _ _ ⟨rfl, rfl⟩)) fun dom mx hW2 ⟨hdomEq, hmx⟩ => ?_
      cases hdomEq; cases hmx
      refine ws3_rd64_eq (by
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0) hW2
        fun hW3 => ?_
      by_cases hltNp : i.ult nparams = true
      · rw [ite_eq_left hltNp] at hW3 ⊢
        have hiLt : i.toNat < nparams.toNat := by simpa [BitVec.ult] using hltNp
        have hiPar : i.toNat < par.length := by omega
        have hOffI : st + 272#64 + i * 8#64 = st + 272#64 + BitVec.ofNat 64 (i.toNat * 8) :=
          congrArg (st + 272#64 + ·) (BitVec.eq_of_toNat_eq (by
            simp [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega : i.toNat * 8 < 2 ^ 64)]))
        obtain ⟨Rpar, hP1, _⟩ := v2Obs_array64_split_idx par (st + 272#64) i.toNat hiPar 0#64
        rw [hOffI] at hW3 ⊢
        refine ws3_rd64_eq (ws3_tcSlice_par_cell hiPar hP1 hm0) hW3 fun hW4 => ?_
        obtain ⟨⟨pnmP, hcPi, hPnmL⟩, hPiIn, hPiR⟩ := hParF i.toNat hiLt hiPar (by omega)
        have ⟨ePnm, _, _, hGetPnm⟩ :=
          v2_ctor_obj_cell64 (rt := rt) hcPi (k := 0) (by simp) (by simp)
        refine ws3_c1_conj hConj (by decide) (by decide) (by decide) hW4
          (v2Obs_call1_of_has (k := fun r mx => r = pnmP ∧ mx = m) hGet
            (hGetPnm (by decide) m hLh0 _ _ ⟨rfl, rfl⟩)) fun pnm mx hW5 ⟨hpnmEq, hmx⟩ => ?_
        cases hpnmEq; cases hmx
        have hPnmR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rown)))))) pnmP :=
          TwoZoneReach.step (heapReach_mono_roots (fun q hq => by
            simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega) hPiR) ePnm
        have hLctxTy1 : v2Call1 Γc "lk_lctx_get_type" [i64, i64] i64 (st + 168#64, pnmP, ())
            (fun pty m' => m' = m ∧ ∃ ptyE, LiveExprIn H pty ptyE ∧
              HeapReach H (rcSupp (v2BagOfOptPtr lh)) pty) m :=
          ⟨_, v2_cc_lctx_get_type_step hLctxTy hPre hPnmL hPnmR hPiIn fun pty ptyE hPtyL hPtyR =>
            ⟨rfl, ptyE, hPtyL, hPtyR⟩, fun _ _ h => h⟩
        have hLctxTy2 := ws3a_lctx_get_type_noLet_step hLctxTy hPre hCd hNd hcPi hPnmL
          (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hPiR)
          hPiIn
        refine ws3_c1_conj hConj (by decide) (by decide) (by decide) hW5
          (v2Obs_call1_conj hConj hLctxTy1 hLctxTy2)
          fun pty m1 hW6 ⟨⟨hm1, ptyE, hPtyL, hPtyR⟩, ⟨_, ptyE2, hPtyL2, hNl2⟩⟩ => ?_
        cases hm1
        have hPtyNl : v2ObsExprNoLet ptyE = true :=
          liveExprIn_func hPre.2.2.2.2.2.2.2.2.1.1.1 hPtyL hPtyL2 ▸ hNl2
        have hCurR0 : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rown))))) cur :=
          TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcurNe]
            simp only [bagSingle, ↓reduceIte]; omega)
        have hDeq1 := v2ObsWire_tcIsDefEq_ver_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM
          hSemA hPre hDomL (TwoZoneReach.step hCurR0 eDom) hPtyL
          (heapReach_mono_roots (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hPtyR)
        obtain ⟨Δpar, hΔpar0⟩ := hParOkSav
        have hLtEq := hLtSav hiLt
        have hΔpar : v2ObsWireLctxOk envInd lkenvTmp lps H lctxN lh Δpar :=
          hLtEq.1.symm ▸ hLtEq.2.symm ▸ hΔpar0
        have hDeq2 : v2Call1 Γc "lk_v2_ind_tc_is_def_eq" [i64, i64, i64] i32 (st, domP, pty, ())
            (fun deq m2 => deq = 1#32 → ∀ te2 H2 ext2 td2,
              v2IndTcPost st rt pool envRaw stRaw lh ln 0#64 te2 H H2 ext ext2 ed td2 lctxN
                (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rown))
                (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
                  (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m2 →
              v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H2 envRaw ed lctxN td2) m :=
          ⟨_, hS3Tc.2.2.1 hPre hSlot hMeta hEnvNl hCd hFr hNd hΔpar hRdy
            (v2ObsWire_lctxFreshAt_of_tdNgenFresh hPre.2.2.2.2.2.2.2.2.1.1.1 hRdy.1) hDomL
            (v2ObsWire_exprClean_to_noLet hDomClean) (TwoZoneReach.step hCurR0 eDom)
            hPtyL hPtyNl (heapReach_mono_roots (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢
                                                               omega) hPtyR), fun _ _ h => h⟩
        refine ws3_c1_conj hConj (by decide) (by decide) (by decide) hW6
          (v2Obs_call1_conj hConj hDeq1 hDeq2)
          fun deq m2 hW7 ⟨⟨te2, H2, ext2, td2, hPost2, hDeq01, hVer2⟩, hRdy2Of⟩ => ?_
        have hPre2 := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
          (bagAdd (v2BagOfOptPtr sh) Rown))
          (fun q => by simp only [Rown, v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega)
          (v2Obs_tcPost_to_tcPre hPre.1 hPre.2.1 hPre.2.2.1 hPost2)
        have hLe02 := hPost2.1.2
        have hLe02S : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag
            (bagAdd (v2BagOfOptPtr sh) Rown)))) H H2 :=
          hLe02.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega
        have hWf2 := hPre2.2.2.2.2.2.2.2.2.1.1.1
        obtain ⟨hSav2, hSl2, hSCd2, hSFr2, hSNd2⟩ := ws3_sav_bundle hPre.2.2.2.1 hWf2 hLe02S
          (Nat.le_refl _) hSlot hSav hSavCd hSavFr hSavNd
        have hCurL2 : LiveExprIn H2 cur (.forallE unE domE bdE biE) :=
          liveExprIn_mono_on hLe02 (heapClosed_reach H _) hCurR0 hcurL
        have hm2 := hPre2.2.2.2.2.2.2.2.2.2.2.2
        refine ws3_rd32_eq (by unfold v2IndTcSliceMem v2IndTcOuterMem at hm2; fperm hm2) hW7
          fun hW8 => ?_
        by_cases hte2 : te2 ≠ 0#32
        · rw [ite_eq_left hte2] at hW8 ⊢
          exact hRunAfter te2 cur lh ln ngIdx te2 ta lctxN H2 ext2 td2 _ m2 htaL (Nat.le_refl _)
            (by omega) (fun h => absurd h hte2) (fun _ => hCurL2) hLe02S hSl2 hSav2 hSCd2 hSFr2
            hSNd2 (fun h => absurd h hte2) hPre2 hW8
        · rw [ite_eq_right hte2] at hW8 ⊢
          by_cases hdeq0 : deq = 0#32
          · rw [ite_eq_left hdeq0] at hW8 ⊢
            exact hRunAfter 13#32 cur lh ln ngIdx te2 ta lctxN H2 ext2 td2 _ m2 htaL (Nat.le_refl _)
              (by omega) (fun h => absurd h (by decide)) (fun _ => hCurL2) hLe02S hSl2 hSav2 hSCd2
              hSFr2 hSNd2 (fun h => absurd h (by decide)) hPre2 hW8
          · rw [ite_eq_right hdeq0] at hW8 ⊢
            have hDeq1Eq : deq = 1#32 := hDeq01.resolve_left hdeq0
            have hVer2' := hVer2 hDeq1Eq
            have hRdy2' := hRdy2Of hDeq1Eq te2 H2 ext2 td2 hPost2
            have hLh2 : LkLiveHeapInv rt H2 m2 :=
              lkTwoZoneExt_to_liveHeapInv (by fperm hm2) hPre2.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
            have hcCur2 := lkTwoZoneCtor_monoOn hLe02.to_lkHeapMonoOn hCurR0 hcCur
            have ⟨eBd2, _, _, hGetBd2⟩ :=
              v2_ctor_obj_cell64 (rt := rt) hcCur2 (k := 2) (by simp) (by simp)
            refine ws3_c1_conj hConj (by decide) (by decide) (by decide) hW8
              (v2Obs_call1_of_has (k := fun r mx => r = bdP ∧ mx = m2) hGet
                (hGetBd2 (by decide) m2 hLh2 _ _ ⟨rfl, rfl⟩)) fun bd mx hW9 ⟨hbdEq, hmx⟩ => ?_
            cases hbdEq; cases hmx
            refine ws3_rd64_eq (ws3_tcSlice_par_cell hiPar hP1 hm2) hW9 fun hW10 => ?_
            have hBdL2 : LiveExprIn H2 bdP bdE :=
              liveExprIn_mono_on hLe02 (heapClosed_reach H _) (TwoZoneReach.step hCurR0 eBd) hBdL
            have hCurR2 : HeapReach H2 (rcSupp (bagAdd td2.bag (bagAdd ed.bag
                (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur)
                  (bagAdd (v2BagOfOptPtr sh) Rown)))))) cur := TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hcurNe, bagSingle, ↓reduceIte]
              omega)
            have hPiL2 : LiveExprIn H2 (par[i.toNat]'hiPar) (.fvar (parFids[i.toNat]'(by omega))) :=
              liveExprIn_mono_on hLe02S (heapClosed_reach H _) (hSubS _ hPiR) ⟨pnmP, hcPi, hPnmL⟩
            have hPiR2 : HeapReach H2 (rcSupp (bagAdd td2.bag (bagAdd ed.bag
                (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur)
                  (bagAdd (v2BagOfOptPtr sh) Rown)))))) (par[i.toNat]'hiPar) :=
              heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                (heapReach_mono_leOn_sub (heapClosed_reach H _) (hLe02S.anti fun _ => hSubS _)
                  (fun _ hq => TwoZoneReach.root hq) _ hPiR)
            refine ws3_c1_conj hConj (by decide) (by decide) (by decide) hW10
              (ws3_inst1_step_call hInst hPre2 hBdL2 (TwoZoneReach.step hCurR2 eBd2) hPiL2 hPiR2)
              fun nxt m3 hW11 ⟨H3, hLe23, hNxtL3, hPre3⟩ => ?_
            have hPre3Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
              (bagAdd (v2BagOfOptPtr nxt) (bagAdd (v2BagOfOptPtr sh) Rown)))
              (fun q => by simp only [bagAdd]; omega) hPre3
            refine ws3_c_conj hConj (by decide) (by decide) (by decide) hW11
              (ws3_dec_step_call hDec hcurNe hPre3Sw) fun _ m4 hW12 ⟨H4, hLe34, hPre4⟩ => ?_
            have hLe24 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd td2.bag (bagAdd ed.bag
                (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr sh) Rown)))))) H2 H4 :=
              ws3_leOn_trans hLe23 hLe34 (fun q => by simp only [bagAdd]; omega)
                (fun q => by simp only [bagAdd]; omega)
            have hLe04 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
                (bagAdd (v2BagOfOptPtr sh) Rown))))) H H4 :=
              ws3_leOn_trans hLe02 hLe24 (fun q => by simp only [Rown, bagAdd]; omega)
                (fun q => by simp only [bagAdd]; omega)
            have hLe04S : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag
                (bagAdd (v2BagOfOptPtr sh) Rown)))) H H4 :=
              hLe04.anti fun _ => heapReach_mono_roots fun q hq => by
                simp only [rcSupp, bagAdd] at hq ⊢; omega
            have hWf4 := hPre4.2.2.2.2.2.2.2.2.1.1.1
            obtain ⟨hSav4, hSl4, hSCd4, hSFr4, hSNd4⟩ := ws3_sav_bundle hPre.2.2.2.1 hWf4 hLe04S
              (Nat.le_refl _) hSlot hSav hSavCd hSavFr hSavNd
            by_cases hnxt0 : nxt = 0#64
            · rw [ite_eq_left hnxt0] at hW12 ⊢
              exact hRunAfter 15#32 0#64 lh ln ngIdx te2 ta lctxN H4 ext2 td2
                (.forallE unE domE bdE biE) m4 htaL
                (Nat.le_refl _) (by omega) (fun h => absurd h (by decide)) (fun h => absurd rfl h)
                hLe04S hSl4 hSav4 hSCd4 hSFr4 hSNd4 (fun h => absurd h (by decide)) (hnxt0 ▸ hPre4)
                hW12
            · rw [ite_eq_right hnxt0] at hW12 ⊢
              have hNxtL4 := liveExprIn_mono_on hLe34 (heapClosed_reach H3 _) (TwoZoneReach.root
                (by simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hnxt0]
                    simp only [bagSingle, ↓reduceIte]; omega)) (hNxtL3 hnxt0)
              have hLhR0 : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
                  (bagAdd (v2BagOfOptPtr sh) Rown)))) lh := fun hne =>
                heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                  (ws3_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 hne)
              have hLift4 : ∀ p, HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) Rown)) p →
                  HeapReach H4 (rcSupp (bagAdd (v2BagOfOptPtr sh) Rown)) p := fun p hp =>
                heapReach_mono_leOn_sub (heapClosed_reach H _) (hLe04S.anti fun _ => hSubS _)
                  (fun _ hq => TwoZoneReach.root hq) p hp
              have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hMaxEq : max (i + 1#64).toNat nparams.toNat = max i.toNat nparams.toNat := by
                rw [hi1]; omega
              have hBdBv : bdE.structLooseBVarRange ≤ 1 := by
                simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hcurLc; omega
              exact ih nxt (i + 1#64) lh ln ngIdx te2 ta lctxN H4 ext2 td2 _ m4 onCont1 onCont2
                htaL (by omega) (by rw [hMaxEq]; exact hngB) hnxt0 hNxtL4
                (Nat.le_zero.mp (lc_of_open_fvar (off := 0) hBdBv))
                ⟨v2Obs_ctorTypeClean_inst1_fvar _ 0 hBdClean,
                 v2ObsWire_exprNoLit_instFvar _ 0 hBdNoLit⟩
                (liveNameIn_mono_on hLe04S (heapClosed_reach H _) (hSubS _ (TwoZoneReach.root (by
                  have hne := v2_pos_liveName_ne_zero hPfx
                  simp only [Rown, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
                  simp only [bagSingle, ↓reduceIte]; omega))) hPfx)
                (liveNameIn_mono_on hLe04S (heapClosed_reach H _) (hSubS _ hIndNmR) hIndNm)
                (hLift4 indName hIndNmR)
                (liveExprIn_mono_on hLe04S (heapClosed_reach H _) (hSubS _ hIcR) hIc)
                (hLift4 ic hIcR)
                (liveLevelIn_mono_on hLe04S (heapClosed_reach H _) (hSubS _ hRlR) hRl)
                (hLift4 rl hRlR)
                (lkTwoZoneCtor_monoOn hLe04S.to_lkHeapMonoOn (hSubS _ hCsR) hCs) (hLift4 cs hCsR)
                (fun j hj hjl hjf =>
                  let ⟨hL, hIn, hR⟩ := hParF j hj hjl hjf
                  ⟨liveExprIn_mono_on hLe04S (heapClosed_reach H _) (hSubS _ hR) hL,
                   v2FvarInLctx_mono hLe04 hPre.2.2.2.2.2.2.2.1 hLhR0 hIn, hLift4 _ hR⟩)
                hSl4 (v2Obs_lctxAllCdeclNoLet_mono hLe04 hPre.2.2.2.2.2.2.2.1 hLhR0 hCd)
                (v2ObsLctxFreshAt_mono hLe04 hWf4 hPre.2.2.2.2.2.2.2.1 hLhR0 (Nat.le_refl _) hFr)
                (v2ObsLctxNoDup_mono hLe04 hWf4 hPre.2.2.2.2.2.2.2.1 hLhR0 hNd)
                (v2ObsWire_s3CacheReady_mono hS3Tc.1 hPre2.2.2.2.2.1 hPre2.2.2.2.2.2.2.2.1 hWf4
                  (Nat.le_refl _) hLe24 hRdy2')
                hSav4 hSCd4 hSFr4 hSNd4
                ⟨Δpar, v2ObsWire_lctxOk_mono hLe04S (heapClosed_reach H _) (TwoZoneReach.root (by
                  have hne : sh ≠ 0#64 := by
                    cases hSav with | nil => decide | cons _ hc _ _ => exact hc.1
                  simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle, ↓reduceIte]
                  omega)) hΔpar0⟩
                (fun _ => hLtEq) hSuf hVer2' hPre4 hW12
                fun rc2 ng' te' ta' H' ext' td' m' hta' hng' hngLe' hLe4' hSl' hSCd' hSFr' hSNd' hV'
                  hPre' ho1 =>
                  hDone rc2 ng' te' ta' H' ext' td' m' hta' hng'
                    (by rw [hMaxEq] at hngLe'; exact hngLe')
                    (LkHeapLeOn.trans hLe04S (hLe4'.anti fun p hp =>
                      heapReach_mono_leOn_sub (heapClosed_reach H _) hLe04S
                        (fun _ hq => TwoZoneReach.root hq) p hp))
                    hSl' hSCd' hSFr' hSNd' hV' hPre' ho1
      · rw [ite_eq_right hltNp] at hW3 ⊢
        refine ws3_rd64_eq (by
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0) hW3
          fun hW4 => ?_
        by_cases h64 : ¬ ((i - nparams).ult 64#64 = true)
        · rw [ite_eq_left h64] at hW4 ⊢
          exact hRunAfter 13#32 cur lh ln ngIdx te ta lctxN H ext td _ m htaL (Nat.le_refl _)
            (by omega) (fun h => absurd h (by decide)) (fun _ => hcurL) (LkHeapLeOn.refl _ H) hSlot
            hSav hSavCd hSavFr hSavNd (fun h => absurd h (by decide)) hPre hW4
        · rw [ite_eq_right h64] at hW4 ⊢
          have hiGe : nparams.toNat ≤ i.toNat := by simp [BitVec.ult] at hltNp; omega
          have hiSub : (i - nparams).toNat = i.toNat - nparams.toNat := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hiGe)]
          have hiLt64 : i.toNat < nparams.toNat + 64 := by
            have h1 : (i - nparams).ult 64#64 = true := Classical.not_not.mp h64
            simp only [BitVec.ult, show (64#64 : BitVec 64).toNat = 64 from rfl,
              decide_eq_true_eq] at h1; omega
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hMaxI : max i.toNat nparams.toNat = i.toNat := Nat.max_eq_left hiGe
          have hMaxI1 : max (i + 1#64).toNat nparams.toNat = i.toNat + 1 := by rw [hi1]; omega
          exact ws3_lift_tele_field deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hS3Tc.1
            hMeta hst192 hnpLe hniLe hparL hFidsL htaL (by rw [hMaxI] at hngB; omega) hcurNe hcurL
            hcurLc hDomL eDom hDomPi ⟨hDomClean, hDomNoLit⟩ ⟨hBdClean, hBdNoLit⟩
            hPfx hIndNm hIndNmR hIc hIcR hRl hRlR hParF
            hSlot hCd hFr hNd hRdy hSav hSavCd hSavFr hSavNd hPre
            (fun _ _ _ _ _ _ _ _ _ _ _ _ _ htaX hngX hngXL =>
              hRunAfter _ _ _ _ _ _ _ _ _ _ _ _ _ htaX hngX (by rw [hMaxI]; omega))
            (fun nxt lhX lnX ngX teX taX lctxX HX extX tdX nxtE mX htaX hngX hngXL hNeX hLX hLcX
                hClX hLeX hParFvX hPushX hSlX hCdX hFrX hNdX hRdyX hSavX hSCdX hSFrX hSNdX hVX
                hPreX hWX =>
              have hLiftX : ∀ p, HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) Rown)) p →
                  HeapReach HX (rcSupp (bagAdd (v2BagOfOptPtr sh) Rown)) p := fun p hp =>
                heapReach_mono_leOn_sub (heapClosed_reach H _) (hLeX.anti fun _ => hSubS _)
                  (fun _ hq => TwoZoneReach.root hq) p hp
              let ⟨Δpar, hΔpar0⟩ := hParOkSav
              let ⟨extL, hSufEq⟩ := hSuf
              ih nxt (i + 1#64) lhX lnX ngX teX taX lctxX HX extX tdX nxtE mX onCont1 onCont2
                htaX (by omega) (by rw [hMaxI] at hngB; rw [hMaxI1]; omega) hNeX hLX hLcX hClX
                (liveNameIn_mono_on hLeX (heapClosed_reach H _) (hSubS _ (TwoZoneReach.root (by
                  have hne := v2_pos_liveName_ne_zero hPfx
                  simp only [Rown, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle,
                    ↓reduceIte]; omega))) hPfx)
                (liveNameIn_mono_on hLeX (heapClosed_reach H _) (hSubS _ hIndNmR) hIndNm)
                (hLiftX indName hIndNmR)
                (liveExprIn_mono_on hLeX (heapClosed_reach H _) (hSubS _ hIcR) hIc) (hLiftX ic hIcR)
                (liveLevelIn_mono_on hLeX (heapClosed_reach H _) (hSubS _ hRlR) hRl)
                (hLiftX rl hRlR)
                (lkTwoZoneCtor_monoOn hLeX.to_lkHeapMonoOn (hSubS _ hCsR) hCs) (hLiftX cs hCsR)
                (fun j hj hjl hjf => let ⟨hL, _, hR⟩ := hParF j hj hjl hjf
                  ⟨liveExprIn_mono_on hLeX (heapClosed_reach H _) (hSubS _ hR) hL,
                   hParFvX j hj hjl hjf, hLiftX _ hR⟩)
                hSlX hCdX hFrX hNdX hRdyX hSavX hSCdX hSFrX hSNdX
                ⟨Δpar, v2ObsWire_lctxOk_mono hLeX (heapClosed_reach H _) (TwoZoneReach.root (by
                  have hne : sh ≠ 0#64 := by
                    cases hSav with | nil => decide | cons _ hc _ _ => exact hc.1
                  simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle, ↓reduceIte]
                  omega)) hΔpar0⟩
                (fun h => absurd h (by omega))
                ⟨lhX :: extL, by rw [hPushX, hSufEq]; rfl⟩
                hVX hPreX hWX
                fun rc2 ng' te' ta' H' ext' td' m' hta' hng' hngLe' hLeX' =>
                  hDone rc2 ng' te' ta' H' ext' td' m' hta' (Nat.le_trans hngX hng')
                    (by rw [hMaxI1] at hngLe'; rw [hMaxI]; omega)
                    (ws3_leOn_trans hLeX hLeX' (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)))
            hW4
    · rw [ite_eq_right htg7] at hW1 ⊢
      let ⟨_, hSufEq⟩ := hSuf
      exact hRunAfter 0#32 cur lh ln ngIdx te ta lctxN H ext td curE m htaL (Nat.le_refl _)
        (by omega) (fun _ => hcurNe) (fun _ => hcurL) (LkHeapLeOn.refl _ H) hSlot hSav hSavCd
        hSavFr hSavNd (fun _ => ⟨hVer, v2ObsWire_s3CacheReady_restore hS3Tc.1 (hSufEq ▸ hRdy)⟩)
        hPre hW1

end

#assert_std3 ws3_posEnv_to_real
#assert_std3 ws3_c1_conj
#assert_std3 ws3_c0_conj
#assert_std3 ws3_c_conj
#assert_std3 ws3_pos_unguard
#assert_std3 ws3_mkLoc_unguard
#assert_std3 ws3_tcCheck_unguard
#assert_std3 ws3_tcInfer_unguard
#assert_std3 ws3_tcEnsureSort_unguard
#assert_std3 ws3_mk_tcPreGuard
#assert_std3 ws3_tcPostGuard_extract
#assert_std3 ws3_ro1
#assert_std3 ws3_rd64_eq
#assert_std3 ws3_rd32_eq
#assert_std3 ws3_wr64_exact
#assert_std3 ws3_lctx_lh_reach
#assert_std3 ws3_dec_step_call
#assert_std3 ws3_inst1_step_call
#assert_std3 ws3_inc_step_call
#assert_std3 ws3_lift_teleLoop

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireStage3b
