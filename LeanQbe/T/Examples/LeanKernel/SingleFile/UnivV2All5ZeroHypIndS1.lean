/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypIndS1Base
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFullyClosedTcEasy
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 All-5 Zero-Hyp Inductive Fusion — Shard 2c2: Compiled Stage-1 Loop & Entry
  (`SingleFile/UnivV2All5ZeroHypIndS1`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `set_option framecalc.check true`, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`v2All5ZeroHyp_stage1_walk`**:
   walks `v2IndCheckTypeSpec` directly on `sfV2IndCanonPreEnv` starting from `v2All5ZeroHypSt0` +
   `v2All5ZeroHypIndDecl = true` (ZERO `V2IndObsTcFamily`, ZERO `tdPfxNm ≠ lkKernelFreshName`!),
   delivering `v2Stage1CheckOk`, `v2All5ZeroHypSt1`, `v2ObsCtorFieldsClean`, `IsPosField`,
   constructor `TrExprS`, and `hS3Of`.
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
    throwError "SingleFile.UnivV2All5ZeroHypIndS1 leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypIndS1

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsData Core.ProofsTwoZone Core.ProofsCoreAlgName
open Core.ProofsCoreAlgLevel Core.ProofsCoreAlgLevel2
open Env.Spec Env.ProofsUpstreamBase Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open TypeChecker.EngineWpState
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn liveLevelsIn_mono_on)
open UnivTcDefEqStructWpBase (trExprS_open_fvar lc_of_open_fvar)
open UnivTcTotalTermBase (LiveLctxChainMemSafe)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndExtractTop
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeTcAdapters
open UnivV2SimpleIndSafeChecks1
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage1Loop
open UnivV2IndObsStage13SemProps (v2Obs_okInd1)
open UnivV2IndObsDischargeL1 (v2Obs_singleVd)
open UnivV2IndObsCalleesCloseEnv (sfCanonΓL1_has_v2Obs_mkRecName)
open UnivV2IndObsCalleesCloseSafe
open UnivV2IndObsFullyClosedTcEasy (v2Obs_whnfEasy_of_canon v2Obs_mkLocalForVal_of_canon)
open UnivV2IndObsFieldBridgeBase (v2ObsEnvSlotsMatch v2Obs_envSlotsMatch_mono
  v2ObsLctxAllCdecl v2Obs_lctxAllCdecl_mono)
open UnivV2IndObsFieldBridgeClean (v2ObsCtorFieldsClean)
open UnivV2IndObsWireBase (v2ObsEnvMetaMatch)
open UnivV2All5ZeroHypDom UnivV2All5ZeroHypIndSpec UnivV2All5ZeroHypIndHdr
open UnivV2All5ZeroHypIndS1Base
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Loop Invariant & Modular Param / Index Step Helpers -/

private def zs1LoopInv (env : Spec.VEnv) (lkenv : LkEnv)
    (rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx lvls rnm :
      BitVec 64)
    (isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 : BitVec 32)
    (ta seen0 added0 idx0 min0 : List (BitVec 64))
    (envData : LkDecodeEnvData) (pfxNm : LkName) (rest : Bag) (lps : List LkName)
    (lkIt : LkInductiveType) (resLvl : VLevel) (params indices : List VExpr)
    (F : Mem 64 → Prop) (remV : List VExpr)
    (ngIdx lh ln cur i nidx sh _sn : BitVec 64) (hs te : BitVec 32)
    (par : List (BitVec 64)) (H : LkHeapMap) (ext : AllocMap)
    (td : LkDecodeTcStateData) (lctxN lctxNSav : List (BitVec 64))
    (Δ : VLCtx) (curE : LkExpr) (parFids idxFids : List LkName)
    (parDomEs : List LkExpr) (m : Mem 64) : Prop :=
  let Rown := bagAdd (v2BagOfArrPrefix i.toNat par)
    (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
  let Rk := bagAdd (v2BagOfOptPtr ngPfx) rest
  i.toNat ≤ nparams.toNat ∧ nidx.toNat ≤ indices.length ∧
  remV = (params ++ indices).drop (i.toNat + nidx.toNat) ∧
  (i.toNat < nparams.toNat → nidx = 0#64 ∧ hs = 0#32 ∧ lctxNSav = lctxN ∧ idxFids = []) ∧
  (i.toNat = nparams.toNat → (nidx = 0#64 ↔ hs = 0#32)) ∧
  (hs = 0#32 → lctxNSav = lctxN) ∧
  par.length = 16 ∧ ngIdx.toNat + 5000000 + remV.length ≤ 0xFFFFFFFF ∧
  parFids.length = i.toNat ∧ parDomEs.length = i.toNat ∧ idxFids.length = nidx.toNat ∧
  (parFids ++ idxFids).Nodup ∧
  Δ = ⟨((parFids ++ idxFids).zip ((params ++ indices).take (i.toNat + nidx.toNat))).reverse.map
    fun p => (some p.1, .vlam p.2)⟩ ∧
  (v2ObsIsPiSort curE = true ∧ curE.structLooseBVarRange = 0) ∧ cur ≠ 0#64 ∧ LiveExprIn H cur curE ∧
  TrExprS env lkenv lps Δ curE (VExpr.foralls remV (.sort resLvl)) ∧
  LiveLctxChainMemSafe H lctxNSav (if hs ≠ 0#32 then sh else lh) ∧
  (∀ k (_hk : k < i.toNat) (hkl : k < par.length) (hkf : k < parFids.length)
      (hkd : k < parDomEs.length) (hkp : k < params.length),
    LiveExprIn H (par[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
    v2FvarInLctx H lctxNSav (parFids[k]'hkf) ∧
    v2ObsLctxFvarTy H lctxNSav (parFids[k]'hkf) (parDomEs[k]'hkd) ∧
    TrExprS env lkenv lps
      ⟨((parFids.take k).zip (params.take k)).reverse.map (fun p => (some p.1, .vlam p.2))⟩
      (parDomEs[k]'hkd) (params[k]'hkp)) ∧
  (∀ f ∈ parFids ++ idxFids, ∃ ty, v2ObsLctxFvarTy H lctxN f ty) ∧
  v2ObsLctxFreshAt pfxNm ngIdx H lctxN ∧ v2ObsLctxNoDup H lctxN ∧ v2ObsLctxAllCdecl H lctxN ∧
  v2ObsLctxFreshAt pfxNm ngIdx H lctxNSav ∧ v2ObsLctxNoDup H lctxNSav ∧
  v2ObsLctxAllCdecl H lctxNSav ∧
  LiveLpsIn H lparams lps ∧
  LkInductiveType.Realizes H LkPersistMap.empty lkIt indType ∧
  LiveNameIn H indName lkIt.name ∧ LiveExprIn H origTy lkIt.type ∧
  LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
    lkIt.ctors ctors ∧
  LiveNameIn H ngPfx pfxNm ∧ LiveNameIn H rnm (LkName.str lkIt.name "rec".toUTF8.toList) ∧
  LiveLevelsIn H lvls (lps.map LkLevel.param) ∧
  (HeapReach H (rcSupp Rk) lparams ∧ HeapReach H (rcSupp Rk) indType ∧
   HeapReach H (rcSupp Rk) indName ∧ HeapReach H (rcSupp Rk) origTy ∧
   HeapReach H (rcSupp Rk) ctors) ∧
  V2IndObsEnvTableAligned m envData lkenv ∧ v2ObsEnvSlotsMatch H envData lkenv ∧
  v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
    (bagAdd (v2BagOfOptPtr cur) (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown))
    (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
      (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i
        (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
         cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
         cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
         cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
         cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
         v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F))) m

public theorem zs1_tcPre_of_mkLoc {st rt pool envRaw stRaw lh ln lh1 ln1 : BitVec 64}
    {te : BitVec 32} {H H1 : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {lctxN lctxN1 : List (BitVec 64)} {R R1 : Bag}
    {F F1 : Mem 64 → Prop} {m m1 : Mem 64}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN R F m)
    (hLe : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (v2BagOfOptPtr lh)))))
      H H1)
    (hLc1 : LiveLctxChainMemSafe H1 lctxN1 lh1)
    (hInv1 : v2HeapInv H1 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1) R1))))
    (hSp1 : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 te F1))
    (hm1 : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
      ed.mem (H, ext) envRaw ⋆ v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 te F1) m1) :
    v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te H1 ext ed td lctxN1 R1 F1 m1 := by
  have hEnv1 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hPre.2.2.2.1
    (lkDecodePreservesOn_of_heapLeOn (hLe.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega) fun _ _ _ h => h) hInv1.1.1
  have hAr1 := v2_pos_envRecArityOk_mono (R := bagEmpty) hPre.2.2.2.1 hPre.2.2.2.2.2.1 hInv1.1.1
    (hLe.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega)
  have hTc1 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hPre.2.2.2.2.1
    (lkDecodePreservesOn_of_heapLeOn (hLe.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega) fun _ _ _ h => h)
  have hm1' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh1 ln1 te H1 ext ed td F1) m1 := by
    have h1 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H) (HB := H1))
      (by fperm hm1 : (ed.mem (H, ext) envRaw ⋆ _) m1)
    have h2 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H) (HB := H1))
      (by fperm h1 : (td.mem (H, ext) stRaw rt pool envRaw ⋆ _) m1)
    unfold v2IndTcSliceMem; fperm h2
  exact ⟨hPre.1, hPre.2.1, hPre.2.2.1, hEnv1, hTc1, hAr1, hPre.2.2.2.2.2.2.1, hLc1, hInv1, hSp1,
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H1) (rt := rt) (pool := pool) hSp1 q c hq mx
      (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm1'⟩

private theorem zs1_sp_upd_lctx_ng {ext : AllocMap}
    {st rt pool envRaw stRaw lh lh1 ln ln1 ngIdx ng1 nparams indName ngPfx lparams origTy lvls rnm
      i : BitVec 64} {te isNz0 : BitVec 32} {par ta : List (BitVec 64)}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {Frest : Mem 64 → Prop}
    (hSp : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
          (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i Frest)))) :
    v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 te
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ng1 0#64 par ta
          (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i Frest))) := by
  let F0 := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
    cell64 (st + 168#64 + 16#64) pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
    cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
    cell64 (st + 192#64) ngPfx ⋆ cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) par ⋆
    array64 (st + 2096#64) ta ⋆ v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i Frest
  refine v2Obs_extSplit_dom_eq hSp fun q mx hmx hq =>
    v2Obs_cell64_dom_eq (st + 168#64) lh lh1
      (F := cell64 (st + 168#64 + 8#64) ln1 ⋆ cell64 (st + 192#64 + 8#64) ng1 ⋆ F0) mx
      (by dsimp only [F0]; unfold v2IndTcOuterMem v2IndPosExtraMem sfLocalCtxMem sfNameGenMem at hmx
          fperm hmx) fun mA hmA =>
    v2Obs_cell64_dom_eq (st + 168#64 + 8#64) ln ln1
      (F := cell64 (st + 168#64) lh ⋆ cell64 (st + 192#64 + 8#64) ng1 ⋆ F0) mA (by fperm hmA)
      fun mB hmB =>
    v2Obs_cell64_dom_eq (st + 192#64 + 8#64) ngIdx ng1
      (F := cell64 (st + 168#64) lh ⋆ cell64 (st + 168#64 + 8#64) ln ⋆ F0) mB (by fperm hmB)
      fun mC hmC => hq mC (by dsimp only [F0] at hmC
                              unfold v2IndTcOuterMem v2IndPosExtraMem sfLocalCtxMem sfNameGenMem
                              fperm hmC)

private theorem zs1_le_trans_sub {H1 H2 H3 : LkHeapMap} {R1 R2 R3 : Bag}
    (h12 : LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2)
    (h23 : LkHeapLeOn (HeapReach H2 (rcSupp R2)) H2 H3)
    (hR1 : ∀ q, rcSupp R3 q → rcSupp R1 q) (hR2 : ∀ q, rcSupp R3 q → rcSupp R2 q) :
    LkHeapLeOn (HeapReach H1 (rcSupp R3)) H1 H3 :=
  let h12' := h12.anti fun _ => heapReach_mono_roots hR1
  LkHeapLeOn.trans h12' (h23.anti fun p hp => heapReach_mono_roots hR2
    (heapReach_mono_leOn_sub (heapClosed_reach H1 _) h12' (fun _ hq => TwoZoneReach.root hq) p hp))

private theorem zs1_indType_looseBVarRange_zero {lps : List LkName} {np : Nat}
    {lkIt : LkInductiveType}
    (hIndDom : v2All5ZeroHypIndDecl (.inductDecl lps np [lkIt] false) = true) :
    lkIt.type.structLooseBVarRange = 0 := by
  unfold v2All5ZeroHypIndDecl at hIndDom
  rcases Bool.or_eq_true_iff.mp hIndDom with hZ | hP6
  · cases np with
    | succ _ => simp [v2All5ZeroHypZeroParamInd] at hZ
    | zero =>
      simp only [v2All5ZeroHypZeroParamInd, Bool.and_eq_true] at hZ
      cases ht : lkIt.type <;> simp [ht] at hZ ⊢; rfl
  · unfold v2All5ZeroHypParam6Ind at hP6; simp only [Bool.or_eq_true] at hP6
    rcases hP6 with ((((h | h) | h) | h) | h) | h <;>
      (have hE := v2All5ZeroHypIndDeclEq_eq h; injection hE with _ _ h3
       have hIt := (List.cons.inj h3).1; rw [hIt]; rfl)

private theorem zs1_loop_param_step {Γc : Env} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx lvls rnm :
      BitVec 64}
    {isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 : BitVec 32}
    {ta seen0 added0 idx0 min0 : List (BitVec 64)}
    {envData : LkDecodeEnvData} {pfxNm : LkName} {rest : Bag} {lps : List LkName}
    {lkIt : LkInductiveType} {resLvl : VLevel} {params indices : List VExpr}
    {F : Mem 64 → Prop} {A : VExpr} {restV : List VExpr}
    {ngIdx lh ln cur i nidx sh sn : BitVec 64} {hs te : BitVec 32}
    {par : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {td : LkDecodeTcStateData} {lctxN lctxNSav : List (BitVec 64)}
    {Δ : VLCtx} {un : LkName} {domE bdE : LkExpr} {bi : LkBinderInfo}
    {parFids idxFids : List LkName} {parDomEs : List LkExpr} {m : Mem 64}
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForValSpec)
    (hWhnfEasy : Γc.Has "lk_v2_ind_tc_whnf" (v2ObsWhnfEasySpec rt pool))
    (hst192 : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16)
    (hParTot : nparams.toNat = params.length) (hRnmNe : rnm ≠ 0#64) (hLvlsNe : lvls ≠ 0#64)
    (hiLt : i.toNat < nparams.toNat)
    (hInv : zs1LoopInv env lkenv rt pool st envRaw stRaw lparams nparams indType indName origTy
      ctors nctors ngPfx lvls rnm isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 ta seen0 added0
      idx0 min0 envData pfxNm rest lps lkIt resLvl params indices F (A :: restV) ngIdx lh ln cur i
      nidx sh sn hs te par H ext td lctxN lctxNSav Δ (.forallE un domE bdE bi) parFids idxFids
      parDomEs m)
    (ih : ∀ {ngIdx' lh' ln' cur' i' nidx' sh' sn' : BitVec 64} {hs' te' : BitVec 32}
      {par' : List (BitVec 64)} {H' : LkHeapMap} {ext' : AllocMap}
      {td' : LkDecodeTcStateData} {lctxN' lctxNSav' : List (BitVec 64)}
      {Δ' : VLCtx} {curE' : LkExpr} {parFids' idxFids' : List LkName}
      {parDomEs' : List LkExpr} {m' : Mem 64},
      zs1LoopInv env lkenv rt pool st envRaw stRaw lparams nparams indType indName origTy ctors
        nctors ngPfx lvls rnm isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 ta seen0 added0 idx0
        min0 envData pfxNm rest lps lkIt resLvl params indices F restV ngIdx' lh' ln' cur' i'
        nidx' sh' sn' hs' te' par' H' ext' td' lctxN' lctxNSav' Δ' curE' parFids' idxFids'
        parDomEs' m' →
      v2IndCheckTypeLoop Γc st rt (v2IndCheckTypeTail Γc st rt (fun r m1 => r.1 = 0#32 →
        v2All5ZeroHypSt1 env lkenv rt pool envRaw st lps lkIt params indices resLvl m1))
        restV.length cur' i' nidx' sh' sn' hs' m') :
    let onDone := v2IndCheckTypeTail Γc st rt (fun r m1 => r.1 = 0#32 →
      v2All5ZeroHypSt1 env lkenv rt pool envRaw st lps lkIt params indices resLvl m1)
    v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ()) (fun pfv m3 =>
      if pfv = 0#64 then onDone cur i nidx sh sn hs 15#32 m3
      else v2Wr64 (st + 272#64 + i * 8#64) pfv (fun m4 =>
        v2Wr64 (st + 208#64) (i + 1#64) (fun m5 =>
          v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m6 =>
            v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, pfv, ()) (fun inst m7 =>
              v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m8 =>
                if inst = 0#64 then onDone 0#64 i nidx sh sn hs 15#32 m8
                else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ()) (fun cur' m9 =>
                  v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m10 =>
                    if cur' = 0#64 then
                      v2Rd32 (st + 164#64) (fun te => onDone 0#64 i nidx sh sn hs te) m10
                    else v2IndCheckTypeLoop Γc st rt onDone restV.length cur' (i + 1#64) nidx
                      sh sn hs m10)
                  m9) m8) m7) m6) m5) m4) m3) m := by
  obtain ⟨hiLe, _, hRemEq, hParBranch, _, _, hparL, hngB, hPfL, hPdL, _, hNdAll, hΔEq, hPiS,
    hCurNe, hCurL, hCurTr, _, hParFv, hFidsIn, hFrL, hNdL, hCdL, _, _, _, hLps, hIndT, hIndNm,
    hOrig, hCtors, hPfx, hRnm, hLvls, hRk, hAl, hSlot, hPre⟩ := hInv
  obtain ⟨A', restV', hEqA, hTrDom, hTrBd⟩ := zs1_tr_forall_inv hCurTr
  injection hEqA with hAA hRR; subst hAA; subst hRR
  obtain ⟨hni0, hhs0, hSavEq, hIfNil⟩ := hParBranch hiLt
  subst hni0; subst hhs0; subst hSavEq; subst hIfNil
  let Frest := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
    cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
    cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
    cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
    v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
  let Rown := bagAdd (v2BagOfArrPrefix i.toNat par)
    (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
  have hPreP : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxNSav
      (bagAdd (v2BagOfOptPtr cur) Rown)
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
        (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i Frest)) m := by simpa using hPre
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun pfv m3 => ∃ lh1 ln1 ng1 H1 lctxN1,
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
        (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr cur)
          (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
            (bagAdd (v2BagOfOptPtr lvls) rest)))))))))) H H1 ∧
      (ng1 = ngIdx ∨ ng1 = ngIdx + 1#64) ∧
      LiveLctxChainMemSafe H1 lctxN1 lh1 ∧ v2ObsLctxFreshAt pfxNm ng1 H1 lctxN1 ∧
      v2ObsLctxNoDup H1 lctxN1 ∧
      v2HeapInv H1 (bagAdd (v2BagOfOptPtr pfv) (bagAdd (v2BagOfOptPtr lh1)
        (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd td.bag (bagAdd envData.bag
          (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix i.toNat par)
            (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls) rest))))))))) ∧
      (pfv ≠ 0#64 → ∃ fid, LiveExprIn H1 pfv (.fvar fid) ∧ lctxN1 = lh1 :: lctxNSav ∧
        v2FvarInLctx H1 lctxN1 fid ∧ v2ObsLctxFvarTy H1 lctxN1 fid domE ∧
        (∀ fid' ty', v2ObsLctxFvarTy H lctxNSav fid' ty' → fid' ≠ fid)) ∧
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ cell64 st rt ⋆
       sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆ sfNameGenMem (st + 192#64) ngPfx ng1 ⋆
       (td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆
        cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) 0#64 ⋆ cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) par ⋆
        array64 (st + 2096#64) ta ⋆ v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i Frest)) m3)
    hMkLoc ⟨rt, lh, ln, pool, ngPfx, ngIdx, H, ext,
      bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr lvls) rest))))), lctxNSav, pfxNm, un, domE, bdE, bi, _,
      hPreP.2.2.1, hst192, by simp only [List.length_cons] at hngB; omega, hPreP.2.2.2.2.2.2.2.1,
      hPfx, hFrL, hNdL, hCurL,
      TwoZoneReach.root (by simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe,
        bagSingle, ↓reduceIte]; omega),
      v2HeapInv_weaken (fun q => by simp only [Rown, bagAdd]; omega) hPreP.2.2.2.2.2.2.2.2.1,
      fun q c hq mx hmx => hPreP.2.2.2.2.2.2.2.2.2.2.1 q c hq mx
        (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm hmx),
      by have hmP := hPreP.2.2.2.2.2.2.2.2.2.2.2
         unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hmP; fperm hmP,
      fun pfv lh1 ln1 ng1 H1 lctxN1 m3 a1 a2 a3 a4 a5 a6 _ a8 a9 =>
        ⟨lh1, ln1, ng1, H1, lctxN1, a1, a2, a3, a4, a5, a6, a8, a9⟩⟩)
    fun pfv m3 ⟨lh1, ln1, ng1, H1, lctxN1, hLe01, hNg1, hLc1, hFr1, hNd1, hInv1, hpNe, hm3⟩ => ?_
  have hLe01All : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur) Rown)))))) H H1 :=
    hLe01.anti fun _ => heapReach_mono_roots fun q hq => by simp only [Rown, rcSupp, bagAdd] at hq ⊢
                                                            omega
  have hSp1 := zs1_sp_upd_lctx_ng (lh1 := lh1) (ln1 := ln1) (ng1 := ng1) hPreP.2.2.2.2.2.2.2.2.2.1
  by_cases hpfv0 : pfv = 0#64
  · rw [ite_eq_left hpfv0]; subst hpfv0
    have hInv1' : v2HeapInv H1 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1)
        (bagAdd (v2BagOfOptPtr cur) Rown)))) :=
      v2HeapInv_weaken (fun q => by
        simp only [Rown, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hInv1
    have hPre3 := zs1_tcPre_of_mkLoc hPreP
      (hLe01All.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega) hLc1 hInv1' hSp1
      (by unfold v2IndTcOuterMem v2IndPosExtraMem; fperm hm3)
    exact v2Obs_checkTypeTail_err (i := i) (sn := sn) (nidx := 0#64) (hs := 0#32)
      (Q := fun r m1 => r.1 = 0#32 →
        v2All5ZeroHypSt1 env lkenv rt pool envRaw st lps lkIt params indices resLvl m1) hDec
      (by decide : (15#32 : BitVec 32) ≠ 0#32) (fun _ h0 => absurd h0 (by decide))
      (by rw [ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32))]; exact hPre3)
  rw [ite_eq_right hpfv0]
  obtain ⟨fid, hFvL1, hLcN1Eq, hFvIn1, hTyDom1, hFreshDom⟩ := hpNe hpfv0
  have hiPar : i.toNat < par.length := by omega
  let par1 := par.set i.toNat pfv
  let i1 := i + 1#64
  have hi1Nat : i1.toNat = i.toNat + 1 := by dsimp only [i1]; rw [BitVec.toNat_add]; simp; omega
  obtain ⟨Rs, hArr0Eq, hArr1Eq⟩ := v2Obs_array64_split_idx par (st + 272#64) i.toNat hiPar pfv
  have hIdxAddr : st + 272#64 + BitVec.ofNat 64 (i.toNat * 8) = st + 272#64 + i * 8#64 :=
    congrArg (st + 272#64 + ·) (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul])
  rw [hIdxAddr] at hArr0Eq hArr1Eq
  let R3 := LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ cell64 st rt ⋆
    sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆ sfNameGenMem (st + 192#64) ngPfx ng1 ⋆
    td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆
    cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
    cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
    cell64 (st + 216#64) 0#64 ⋆ array64 (st + 2096#64) ta ⋆
    v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i Frest
  have hm3Arr : (cell64 (st + 272#64 + i * 8#64) (par[i.toNat]'hiPar) ⋆ Rs ⋆ R3) m3 := by
    dsimp only [R3]; rw [hArr0Eq] at hm3; fperm hm3
  refine ⟨par[i.toNat]'hiPar, Rs ⋆ R3, by fperm hm3Arr, fun m4 hm4 => ?_⟩
  have hm4Par1 : (array64 (st + 272#64) par1 ⋆ R3) m4 := by
    dsimp only [par1]; rw [hArr1Eq]; fperm hm4
  refine ⟨i, _, by dsimp only [R3] at hm4Par1; unfold v2CtExtraMem at hm4Par1; fperm hm4Par1,
    fun m5 hm5 => ?_⟩
  let Rown1 := bagAdd (v2BagOfArrPrefix i1.toNat par1)
    (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
  have hInv5 : v2HeapInv H1 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1)
      (bagAdd (v2BagOfOptPtr cur) Rown1)))) := by
    have hEq : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1)
        (bagAdd (v2BagOfOptPtr cur) Rown1))) =
        bagAdd (v2BagOfOptPtr pfv) (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr ngPfx)
          (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr cur)
            (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
              (bagAdd (v2BagOfOptPtr lvls) rest)))))))) := by
      funext q; simp only [Rown1, par1, hi1Nat, v2_bagOfArrPrefix_set_append hiPar, bagAdd]; omega
    exact hEq ▸ hInv1
  let FpDom := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
    sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
    cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
    sfNameGenMem (st + 192#64) ngPfx ng1 ⋆ cell64 (st + 216#64) 0#64 ⋆
    array64 (st + 2096#64) ta ⋆ cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆
    cell64 (st + 96#64) lvls ⋆ cell64 (st + 112#64) 0#64 ⋆ cell64 (st + 128#64) rnm ⋆
    cell (t := i32) (st + 136#64) isNz0 ⋆ Frest
  have hSp5 : v2ExtFramedSplit ext 0#64 stRaw envRaw envData td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 te
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ng1 0#64 par1 ta
          (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i1 Frest))) :=
    v2Obs_extSplit_dom_eq hSp1 fun q mx hmx hq => by
      refine v2Obs_cell64_dom_eq (st + 208#64) i i1 (F := array64 (st + 272#64) par1 ⋆ FpDom) mx
        (by dsimp only [FpDom]; unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hmx
            fperm hmx) fun mD hmD => ?_
      refine v2Obs_cell64_dom_eq (st + 272#64 + i * 8#64) (par[i.toNat]'hiPar) pfv
        (F := Rs ⋆ cell64 (st + 208#64) i ⋆ FpDom) mD
        (by dsimp only [par1] at hmD; rw [hArr1Eq] at hmD; fperm hmD) fun mE hmE =>
        hq mE (by dsimp only [FpDom] at hmE
                  unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; rw [hArr0Eq]; fperm hmE)
  have hPre5 := zs1_tcPre_of_mkLoc hPreP
    (hLe01All.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega) hLc1 hInv5 hSp5
    (by unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hm5)
  have hCurL1 : LiveExprIn H1 cur (.forallE un domE bdE bi) :=
    liveExprIn_mono_on hLe01All (heapClosed_reach H _) (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle, ↓reduceIte]; omega))
      hCurL
  have hPfvInR1 : 0 < Rown1 pfv := by
    have hp : 0 < v2BagOfArrPrefix i1.toNat par1 pfv := by
      rw [hi1Nat, v2_bagOfArrPrefix_set_append hiPar]
      simp only [bagAdd, v2BagOfOptPtr, ite_eq_right hpfv0, bagSingle, ↓reduceIte]; omega
    simp only [Rown1, bagAdd]; omega
  have hPiSNext : v2ObsIsPiSort (bdE.instantiatePure 0 [.fvar fid] false) = true :=
    v2Obs_isPiSort_instPure (e := bdE) (off := 0) hPiS.1
  have hBdLc : bdE.structLooseBVarRange ≤ 1 := by
    have h0 := hPiS.2
    simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at h0; omega
  have hLcNext : (bdE.instantiatePure 0 [.fvar fid] false).structLooseBVarRange = 0 :=
    Nat.eq_zero_of_le_zero (lc_of_open_fvar (off := 0) hBdLc)
  refine zs1_open_whnf_step hGet hInst hDec hWhnfEasy hCurNe hPfvInR1 hCurL1 hPiSNext hFvL1 hPre5
    ?_ ?_ ?_
  · intro _ _ _
    unfold v2IndCheckTypeTail; dsimp only
    rw [ite_eq_right (by decide : ¬ ((15#32 : BitVec 32) = 0#32)),
      ite_eq_right (by decide : ¬ ((15#32 : BitVec 32) = 0#32)),
      ite_eq_right (by decide : ¬ ((0#64 : BitVec 64) ≠ 0#64)),
      ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32))]
    unfold v2IndCheckTypeFinish; rw [ite_eq_left (by decide : (15#32 : BitVec 32) ≠ 0#32)]
    intro h; exact absurd h (by decide)
  · intro teE _ _ _ mE hteNe hPreE
    have hmE := hPreE.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨teE, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hmE; fperm hmE, ?_⟩
    unfold v2IndCheckTypeTail; dsimp only
    rw [ite_eq_right hteNe, ite_eq_right hteNe,
      ite_eq_right (by decide : ¬ ((0#64 : BitVec 64) ≠ 0#64)),
      ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32))]
    unfold v2IndCheckTypeFinish; rw [ite_eq_left hteNe]; intro h; exact absurd h hteNe
  · intro cur' te' H4 ext4 td4 m10 hc'Ne hLe14 hCur'L hPre10
    have hLe04R : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag Rown))) H H4 :=
      LkHeapLeOn.trans (hLe01All.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (hLe14.anti fun p hp => heapReach_mono_roots (fun q hq => by
          simp only [Rown1, Rown, par1, hi1Nat, v2_bagOfArrPrefix_set_append hiPar, rcSupp,
            bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H _)
            (hLe01All.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (fun _ hq => TwoZoneReach.root hq) p hp))
    have hWf4 : LkHeapWf H4 := hPre10.2.2.2.2.2.2.2.2.1.1.1
    have hLhR0 := zs1_lctx_lhR hPreP.2.2.2.2.2.2.2.1
      (R := bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) Rown))
      fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega
    have hLh1R := zs1_lctx_lhR hLc1 (R := bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1) Rown1))
      fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega
    have hCd1 : v2ObsLctxAllCdecl H1 lctxN1 :=
      hLcN1Eq ▸ zs1_lctxAllCdecl_of_mkLocalFor
        (hLe01All.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega)
        hPreP.2.2.2.2.2.2.2.1 hLhR0 hCdL (hLcN1Eq ▸ hTyDom1) hFreshDom
        hPre5.2.2.2.2.2.2.2.2.1.1.1
    have hFidNotIn : fid ∉ parFids := fun hm =>
      let ⟨ty, hty⟩ := hFidsIn fid (by simpa using hm); hFreshDom fid ty hty rfl
    have hTrNext := trExprS_open_fvar (fid := fid) (A := A)
      (zs1_vLCtxFresh_of_fids (by simpa using hΔEq) hFidNotIn) hBdLc hTrBd
    have hTakeNext : (params ++ indices).take (i1.toNat + 0) =
        (params ++ indices).take (i.toNat + 0) ++ [A] := by
      have hlt : i.toNat < (params ++ indices).length := by simp; omega
      rw [Nat.add_zero, Nat.add_zero, hi1Nat, List.take_add_one, List.getElem?_eq_getElem hlt,
        Option.toList_some]
      have h0 := congrArg List.head? hRemEq
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero, List.head?_drop,
        List.getElem?_eq_getElem hlt, List.head?_cons, Option.some.injEq] at h0
      rw [← h0]
    have hΔNext : Δ.pushLam (some fid) A =
        ⟨((parFids ++ [fid] ++ []).zip
          ((params ++ indices).take (i1.toNat + (0#64 : BitVec 64).toNat))).reverse.map
          fun (p : LkName × VExpr) => (some p.1, .vlam p.2)⟩ := by
      simp only [List.append_nil, BitVec.toNat_ofNat, Nat.zero_mod] at hΔEq ⊢
      rw [hΔEq, hTakeNext, List.zip_append (by simp; omega), List.zip_cons_cons,
        List.zip_nil_right, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons]; rfl
    have hAl10 := v2Obs_envTableAligned_of_leOn hPreP.2.2.2.1
      (hLe04R.anti fun _ => heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢
                                                                omega)
      ((show bagAdd envData.bag (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr cur) Rown))) =
          bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr cur) Rown))) from by funext q; simp only [bagAdd]; omega) ▸
        hPreP.2.2.2.2.2.2.2.2.1)
      ((show bagAdd envData.bag (bagAdd td4.bag (bagAdd (v2BagOfOptPtr lh1)
          (bagAdd (v2BagOfOptPtr cur') Rown1))) =
          bagAdd td4.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1)
          (bagAdd (v2BagOfOptPtr cur') Rown1))) from by funext q; simp only [bagAdd]; omega) ▸
        hPre10.2.2.2.2.2.2.2.2.1)
      (by have h := hPreP.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at h; fperm h)
      (by have h := hPre10.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at h; fperm h) hAl
    have hSlot10 := v2Obs_envSlotsMatch_mono hPreP.2.2.2.1 hWf4
      (hLe04R.anti fun _ => heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢
                                                                omega) hSlot
    obtain ⟨hLps4, hIndT4, hIndNm4, hOrig4, hCtors4, hPfx4, hRk4⟩ :=
      zs1_lift_keep (hLe04R.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega) hLps hIndT hIndNm hOrig hCtors hPfx hRk
    have hRemNext : restV = (params ++ indices).drop (i1.toNat + 0) := by
      rw [Nat.add_zero, hi1Nat]; have h0 := congrArg List.tail hRemEq
      simpa [Nat.add_zero, List.tail_drop] using h0
    have hNg1B : ng1.toNat + 5000000 + restV.length ≤ 0xFFFFFFFF := by
      simp only [List.length_cons] at hngB
      rcases hNg1 with rfl | rfl; omega; rw [BitVec.toNat_add]; simp; omega
    have hNdNext : (parFids ++ [fid] ++ []).Nodup := by
      simp only [List.append_nil] at hNdAll ⊢; rw [List.nodup_append]
      exact ⟨hNdAll, List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩, fun x hx y hy he => by
        rcases List.mem_singleton.mp hy with rfl; subst he; exact hFidNotIn hx⟩
    refine ih (ngIdx' := ng1) (lh' := lh1) (ln' := ln1) (cur' := cur') (i' := i1) (nidx' := 0#64)
      (sh' := sh) (sn' := sn) (hs' := 0#32) (te' := te') (par' := par1) (H' := H4) (ext' := ext4)
      (td' := td4) (lctxN' := lctxN1) (lctxNSav' := lctxN1) (Δ' := Δ.pushLam (some fid) A)
      (curE' := bdE.instantiatePure 0 [.fvar fid] false) (parFids' := parFids ++ [fid])
      (idxFids' := []) (parDomEs' := parDomEs ++ [domE]) (m' := m10)
      ⟨by omega, Nat.zero_le _, by simpa using hRemNext, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
       fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, by simp [par1, hparL], hNg1B,
       by simp [hi1Nat, hPfL], by simp [hi1Nat, hPdL], rfl, hNdNext, hΔNext, ⟨hPiSNext, hLcNext⟩,
       hc'Ne,
       hCur'L, hTrNext, hPre10.2.2.2.2.2.2.2.1, ?_, ?_,
       v2ObsLctxFreshAt_mono hLe14 hWf4 hLc1 hLh1R (Nat.le_refl _) hFr1,
       v2ObsLctxNoDup_mono hLe14 hWf4 hLc1 hLh1R hNd1,
       v2Obs_lctxAllCdecl_mono hLe14 hLc1 hLh1R hCd1,
       v2ObsLctxFreshAt_mono hLe14 hWf4 hLc1 hLh1R (Nat.le_refl _) hFr1,
       v2ObsLctxNoDup_mono hLe14 hWf4 hLc1 hLh1R hNd1,
       v2Obs_lctxAllCdecl_mono hLe14 hLc1 hLh1R hCd1,
       hLps4, hIndT4, hIndNm4, hOrig4, hCtors4, hPfx4,
       liveNameIn_mono_on hLe04R (heapClosed_reach H _) (TwoZoneReach.root (by
         simp only [Rown, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hRnmNe, bagSingle,
           ↓reduceIte]; omega)) hRnm,
       liveLevelsIn_mono_on hLe04R (heapClosed_reach H _) (TwoZoneReach.root (by
         simp only [Rown, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hLvlsNe, bagSingle,
           ↓reduceIte]; omega)) hLvls,
       hRk4, hAl10, hSlot10, by simpa using hPre10⟩
    · intro k hk hkl hkf hkd hkp
      by_cases hki : k < i.toNat
      · have hSetNe : par1[k]'hkl = par[k]'(by omega) := List.getElem_set_ne (by omega) hkl
        rw [hSetNe, List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.take_append_of_le_length (by omega)]
        obtain ⟨a, b, c, d⟩ := hParFv k hki (by omega) (by omega) (by omega) hkp
        have hne : par[k]'(by omega) ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 a).1
        have hpR : HeapReach H (rcSupp (bagAdd envData.bag Rown))
            (par[k]'(by omega)) := TwoZoneReach.root (by
          have hp := v2Obs_bagOfArrPrefix_pos hki (by omega) hne
          simp only [Rown, rcSupp, bagAdd]; omega)
        have hIn1 : v2FvarInLctx H1 lctxN1 (parFids[k]'(by omega)) := by
          rw [hLcN1Eq]
          obtain ⟨q, dp, np, hq, hrest⟩ := v2FvarInLctx_mono (hLe01All.anti fun _ =>
            heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
            hPreP.2.2.2.2.2.2.2.1 hLhR0 b
          exact ⟨q, dp, np, List.mem_cons_of_mem _ hq, hrest⟩
        have hTy1 : v2ObsLctxFvarTy H1 lctxN1 (parFids[k]'(by omega)) (parDomEs[k]'(by omega)) := by
          rw [hLcN1Eq]
          obtain ⟨q, dp, np, idxp, fidp, unp, typ, idx, un', bi', hmem, hrest⟩ :=
            v2ObsLctxFvarTy_mono (hLe01All.anti fun _ => heapReach_mono_roots
              fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
              hPreP.2.2.2.2.2.2.2.1 hLhR0 c
          exact ⟨q, dp, np, idxp, fidp, unp, typ, idx, un', bi', List.mem_cons_of_mem _ hmem, hrest⟩
        exact ⟨liveExprIn_mono_on hLe04R (heapClosed_reach H _) hpR a,
          v2FvarInLctx_mono hLe14 hLc1 hLh1R hIn1,
          v2ObsLctxFvarTy_mono hLe14 hLc1 hLh1R hTy1, d⟩
      · have hke : k = i.toNat := by omega
        subst hke
        have hSetEq : par1[i.toNat]'hkl = pfv := List.getElem_set_self hkl
        rw [hSetEq, List.getElem_append_right (by omega : parFids.length ≤ i.toNat),
          List.getElem_append_right (by omega : parDomEs.length ≤ i.toNat),
          List.take_append_of_le_length (by omega : i.toNat ≤ parFids.length),
          List.take_of_length_le (by omega : parFids.length ≤ i.toNat)]
        simp only [hPfL, hPdL, Nat.sub_self, List.getElem_cons_zero]
        have hAEq : params[i.toNat]'hkp = A := by
          have hlt : i.toNat < (params ++ indices).length := by simp; omega
          have h0 := congrArg List.head? hRemEq
          simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero, List.head?_drop,
            List.getElem?_eq_getElem hlt, List.head?_cons, Option.some.injEq] at h0
          rw [List.getElem_append_left hkp] at h0; exact h0.symm
        have hΔPar : Δ = ⟨(parFids.zip (params.take i.toNat)).reverse.map
            fun p => (some p.1, .vlam p.2)⟩ := by
          rw [hΔEq]; simp only [List.append_nil, BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero,
            List.take_append_of_le_length (by omega : i.toNat ≤ params.length)]
        exact ⟨liveExprIn_mono_on hLe14 (heapClosed_reach H1 _) (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd]; omega)) hFvL1,
          v2FvarInLctx_mono hLe14 hLc1 hLh1R hFvIn1,
          v2ObsLctxFvarTy_mono hLe14 hLc1 hLh1R hTyDom1, by rw [hAEq, ← hΔPar]; exact hTrDom⟩
    · intro f hf
      simp only [List.append_nil, List.mem_append, List.mem_singleton] at hf
      rcases hf with hfOld | rfl
      · obtain ⟨ty, hty⟩ := hFidsIn f (by simp [hfOld])
        have hty1 := v2ObsLctxFvarTy_mono (hLe01All.anti fun _ => heapReach_mono_roots
          fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          hPreP.2.2.2.2.2.2.2.1 hLhR0 hty
        have hty1' : v2ObsLctxFvarTy H1 lctxN1 f ty := by
          rw [hLcN1Eq]
          obtain ⟨q, dp, np, idxp, fidp, unp, typ, idx, un', bi', hmem, hrest⟩ := hty1
          exact ⟨q, dp, np, idxp, fidp, unp, typ, idx, un', bi', List.mem_cons_of_mem _ hmem, hrest⟩
        exact ⟨ty, v2ObsLctxFvarTy_mono hLe14 hLc1 hLh1R hty1'⟩
      · exact ⟨domE, v2ObsLctxFvarTy_mono hLe14 hLc1 hLh1R hTyDom1⟩

private theorem zs1_loop_index_afterSave {Γc : Env} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx lvls rnm :
      BitVec 64}
    {isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 : BitVec 32}
    {ta seen0 added0 idx0 min0 : List (BitVec 64)}
    {envData : LkDecodeEnvData} {pfxNm : LkName} {rest : Bag} {lps : List LkName}
    {lkIt : LkInductiveType} {resLvl : VLevel} {params indices : List VExpr}
    {F : Mem 64 → Prop} {A : VExpr} {restV : List VExpr}
    {ngIdx lh ln cur i nidx sh sn sh1 sn1 : BitVec 64} {hs hs1 te : BitVec 32}
    {par : List (BitVec 64)} {H HS : LkHeapMap} {ext : AllocMap}
    {td : LkDecodeTcStateData} {lctxN lctxNSav : List (BitVec 64)}
    {Δ : VLCtx} {un : LkName} {domE bdE : LkExpr} {bi : LkBinderInfo}
    {parFids idxFids : List LkName} {parDomEs : List LkExpr} {m mS : Mem 64}
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForValSpec)
    (hWhnfEasy : Γc.Has "lk_v2_ind_tc_whnf" (v2ObsWhnfEasySpec rt pool))
    (hst192 : st + 192#64 ≠ 0#64) (hParTot : nparams.toNat = params.length)
    (hIdxTot : indices.length ≤ 16) (hRnmNe : rnm ≠ 0#64) (hLvlsNe : lvls ≠ 0#64)
    (hiEq : i.toNat = nparams.toNat) (hSh1Eq : sh1 = if hs ≠ 0#32 then sh else lh)
    (hhs1Ne : hs1 ≠ 0#32)
    (hInv : zs1LoopInv env lkenv rt pool st envRaw stRaw lparams nparams indType indName origTy
      ctors nctors ngPfx lvls rnm isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 ta seen0 added0
      idx0 min0 envData pfxNm rest lps lkIt resLvl params indices F (A :: restV) ngIdx lh ln cur i
      nidx sh sn hs te par H ext td lctxN lctxNSav Δ (.forallE un domE bdE bi) parFids idxFids
      parDomEs m)
    (hLe0S : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
      else bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
        (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))) H HS)
    (hSavS : LiveLctxChainMemSafe HS lctxNSav sh1)
    (hCurLS : LiveExprIn HS cur (.forallE un domE bdE bi))
    (hPreS : v2IndTcPre st rt pool envRaw stRaw lh ln te HS ext envData td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh1)
        (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
        (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
           cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
           cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
           cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
           cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
           v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F))) mS)
    (ih : ∀ {ngIdx' lh' ln' cur' i' nidx' sh' sn' : BitVec 64} {hs' te' : BitVec 32}
      {par' : List (BitVec 64)} {H' : LkHeapMap} {ext' : AllocMap}
      {td' : LkDecodeTcStateData} {lctxN' lctxNSav' : List (BitVec 64)}
      {Δ' : VLCtx} {curE' : LkExpr} {parFids' idxFids' : List LkName}
      {parDomEs' : List LkExpr} {m' : Mem 64},
      zs1LoopInv env lkenv rt pool st envRaw stRaw lparams nparams indType indName origTy ctors
        nctors ngPfx lvls rnm isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 ta seen0 added0 idx0
        min0 envData pfxNm rest lps lkIt resLvl params indices F restV ngIdx' lh' ln' cur' i'
        nidx' sh' sn' hs' te' par' H' ext' td' lctxN' lctxNSav' Δ' curE' parFids' idxFids'
        parDomEs' m' →
      v2IndCheckTypeLoop Γc st rt (v2IndCheckTypeTail Γc st rt (fun r m1 => r.1 = 0#32 →
        v2All5ZeroHypSt1 env lkenv rt pool envRaw st lps lkIt params indices resLvl m1))
        restV.length cur' i' nidx' sh' sn' hs' m') :
    let onDone := v2IndCheckTypeTail Γc st rt (fun r m1 => r.1 = 0#32 →
      v2All5ZeroHypSt1 env lkenv rt pool envRaw st lps lkIt params indices resLvl m1)
    if ¬ (nidx.ult 16#64 = true) then onDone cur i nidx sh1 sn1 hs1 13#32 mS
    else v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ()) (fun lfv m4 =>
      if lfv = 0#64 then onDone cur i nidx sh1 sn1 hs1 15#32 m4
      else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m5 =>
        v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, lfv, ()) (fun inst m6 =>
          v2Call Γc "lk_dec" [i64, i64] [i32] (rt, lfv, ()) (fun _ m7 =>
            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m8 =>
              if inst = 0#64 then onDone 0#64 i nidx sh1 sn1 hs1 15#32 m8
              else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ()) (fun cur' m9 =>
                v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m10 =>
                  if cur' = 0#64 then
                    v2Rd32 (st + 164#64) (fun te => onDone 0#64 i nidx sh1 sn1 hs1 te) m10
                  else v2IndCheckTypeLoop Γc st rt onDone restV.length cur' i (nidx + 1#64)
                    sh1 sn1 hs1 m10)
                m9) m8) m7) m6) m5) m4) mS := by
  obtain ⟨hiLe, hniLe, hRemEq, _, _, _, hparL, hngB, hPfL, hPdL, hIfL, hNdAll, hΔEq, hPiS,
    hCurNe, _, hCurTr, hSavLctx, hParFv, hFidsIn, hFrL, hNdL, hCdL, hFrS, hNdS, hCdS, hLps,
    hIndT, hIndNm, hOrig, hCtors, hPfx, hRnm, hLvls, hRk, hAl, hSlot, hPre⟩ := hInv
  obtain ⟨A', restV', hEqA, _, hTrBd⟩ := zs1_tr_forall_inv hCurTr
  injection hEqA with hAA hRR; subst hAA; subst hRR
  have hniLt : nidx.toNat < indices.length := by
    have h0 := congrArg List.length hRemEq; simp at h0; omega
  have hniUlt16 : nidx.ult 16#64 = true := by
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]; omega
  rw [ite_eq_right (by rw [hniUlt16]; decide)]
  let Frest := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
    cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
    cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
    cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
    v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
  let Rown := bagAdd (v2BagOfArrPrefix i.toNat par)
    (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
  have hWfS : LkHeapWf HS := hPreS.2.2.2.2.2.2.2.2.1.1.1
  have hLhR0 := zs1_lctx_lhR hPre.2.2.2.2.2.2.2.1
    (R := bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown)))
    fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega
  have hFrLS := v2ObsLctxFreshAt_mono hLe0S hWfS hPre.2.2.2.2.2.2.2.1 hLhR0 (Nat.le_refl _) hFrL
  have hNdLS := v2ObsLctxNoDup_mono hLe0S hWfS hPre.2.2.2.2.2.2.2.1 hLhR0 hNdL
  have hCdLS := v2Obs_lctxAllCdecl_mono hLe0S hPre.2.2.2.2.2.2.2.1 hLhR0 hCdL
  have hPfxS : LiveNameIn HS ngPfx pfxNm := liveNameIn_mono_on hLe0S (heapClosed_reach H _)
    (TwoZoneReach.root (by
      have hne := v2_pos_liveName_ne_zero hPfx
      split <;> (simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle,
        ↓reduceIte]; omega))) hPfx
  let Rbase := bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr cur)
    (bagAdd (v2BagOfOptPtr sh1) (bagAdd (v2BagOfArrPrefix i.toNat par)
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls) rest))))))
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun lfv m4 => ∃ lh1 ln1 ng1 H1 lctxN1,
      LkHeapLeOn (HeapReach HS (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
        Rbase)))) HS H1 ∧
      (ng1 = ngIdx ∨ ng1 = ngIdx + 1#64) ∧ LiveLctxChainMemSafe H1 lctxN1 lh1 ∧
      v2ObsLctxFreshAt pfxNm ng1 H1 lctxN1 ∧ v2ObsLctxNoDup H1 lctxN1 ∧
      v2HeapInv H1 (bagAdd (v2BagOfOptPtr lfv) (bagAdd (v2BagOfOptPtr lh1)
        (bagAdd (v2BagOfOptPtr ngPfx) Rbase))) ∧
      (lfv ≠ 0#64 → ∃ fid, LiveExprIn H1 lfv (.fvar fid) ∧ lctxN1 = lh1 :: lctxN ∧
        v2FvarInLctx H1 lctxN1 fid ∧ v2ObsLctxFvarTy H1 lctxN1 fid domE ∧
        (∀ fid' ty', v2ObsLctxFvarTy HS lctxN fid' ty' → fid' ≠ fid)) ∧
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ cell64 st rt ⋆
       sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆ sfNameGenMem (st + 192#64) ngPfx ng1 ⋆
       (td.mem (HS, ext) stRaw rt pool envRaw ⋆ envData.mem (HS, ext) envRaw ⋆
        cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) 0#64 ⋆ cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) par ⋆
        array64 (st + 2096#64) ta ⋆ v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i Frest)) m4)
    hMkLoc ⟨rt, lh, ln, pool, ngPfx, ngIdx, HS, ext, Rbase, lctxN, pfxNm, un, domE, bdE, bi, _,
      hPreS.2.2.1, hst192, by simp only [List.length_cons] at hngB; omega, hPreS.2.2.2.2.2.2.2.1,
      hPfxS, hFrLS, hNdLS, hCurLS,
      TwoZoneReach.root (by simp only [Rbase, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe,
        bagSingle, ↓reduceIte]; omega),
      v2HeapInv_weaken (fun q => by simp only [Rbase, bagAdd]; omega) hPreS.2.2.2.2.2.2.2.2.1,
      fun q c hq mx hmx => hPreS.2.2.2.2.2.2.2.2.2.2.1 q c hq mx
        (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm hmx),
      by have hmS := hPreS.2.2.2.2.2.2.2.2.2.2.2
         unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hmS; fperm hmS,
      fun lfv lh1 ln1 ng1 H1 lctxN1 m4 a1 a2 a3 a4 a5 a6 _ a8 a9 =>
        ⟨lh1, ln1, ng1, H1, lctxN1, a1, a2, a3, a4, a5, a6, a8, a9⟩⟩)
    fun lfv m4 ⟨lh1, ln1, ng1, H1, lctxN1, hLeS1, hNg1, hLc1, hFr1, hNd1, hInv1, hlNe, hm4⟩ => ?_
  have hLeS1All : LkHeapLeOn (HeapReach HS (rcSupp (bagAdd td.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh1)
        Rown))))))) HS H1 :=
    hLeS1.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [Rbase, Rown, rcSupp, bagAdd] at hq ⊢; omega
  have hSp1 := zs1_sp_upd_lctx_ng (lh1 := lh1) (ln1 := ln1) (ng1 := ng1) hPreS.2.2.2.2.2.2.2.2.2.1
  by_cases hlfv0 : lfv = 0#64
  · rw [ite_eq_left hlfv0]; subst hlfv0
    have hInv1' : v2HeapInv H1 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1)
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh1) Rown))))) :=
      v2HeapInv_weaken (fun q => by
        simp only [Rbase, Rown, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hInv1
    have hPre4 := zs1_tcPre_of_mkLoc hPreS
      (hLeS1All.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega) hLc1 hInv1' hSp1
      (by unfold v2IndTcOuterMem v2IndPosExtraMem; fperm hm4)
    exact v2Obs_checkTypeTail_err (i := i) (sn := sn1) (nidx := nidx) (hs := hs1)
      (Q := fun r m1 => r.1 = 0#32 →
        v2All5ZeroHypSt1 env lkenv rt pool envRaw st lps lkIt params indices resLvl m1) hDec
      (by decide : (15#32 : BitVec 32) ≠ 0#32) (fun _ h0 => absurd h0 (by decide))
      (by rw [ite_eq_left hhs1Ne]; exact hPre4)
  rw [ite_eq_right hlfv0]
  obtain ⟨fid, hFvL1, hLcN1Eq, _, hTyDom1, hFreshDom⟩ := hlNe hlfv0
  let Rmk1 := bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1)
    (bagAdd (v2BagOfOptPtr lfv) (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh1) Rown)))))
  have hInv1' : v2HeapInv H1 Rmk1 :=
    v2HeapInv_weaken (fun q => by simp only [Rmk1, Rbase, Rown, bagAdd]; omega) hInv1
  have hPre4 := zs1_tcPre_of_mkLoc hPreS
    (hLeS1All.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega) hLc1 hInv1' hSp1
    (by unfold v2IndTcOuterMem v2IndPosExtraMem; fperm hm4)
  have hCurL1 : LiveExprIn H1 cur (.forallE un domE bdE bi) :=
    liveExprIn_mono_on hLeS1All (heapClosed_reach HS _) (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle, ↓reduceIte]; omega))
      hCurLS
  rcases hCurL1 with ⟨_, _, bdP, hcCur1, _, _, hBdL1⟩
  have hLh1Live : LkLiveHeapInv rt H1 m4 :=
    lkTwoZoneExt_to_liveHeapInv (by have h := hPre4.2.2.2.2.2.2.2.2.2.2.2; fperm h)
      hInv1'.1.2.2.2.2.2.1
  have ⟨eBd1, _, _, hGetBd1⟩ := v2_ctor_obj_cell64 (rt := rt) hcCur1 (k := 2) (by simp) (by simp)
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun bd m5 => bd = bdP ∧ m5 = m4) hGet
    (hGetBd1 (by decide) m4 hLh1Live _ _ ⟨rfl, rfl⟩)) fun bd m5 ⟨hbdEq, hm5Eq⟩ => ?_
  cases hbdEq; cases hm5Eq
  have hBdR1 : HeapReach H1 (rcSupp Rmk1) bdP :=
    TwoZoneReach.step (TwoZoneReach.root (by
      simp only [Rmk1, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle, ↓reduceIte]
      omega)) eBd1
  have hFvR1 : HeapReach H1 (rcSupp Rmk1) lfv :=
    TwoZoneReach.root (by
      simp only [Rmk1, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hlfv0, bagSingle, ↓reduceIte]
      omega)
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun inst m6 => ∃ H2,
      LkHeapLeOn (HeapReach H1 (rcSupp Rmk1)) H1 H2 ∧
      v2HeapInv H2 (if inst = 0#64 then Rmk1 else rcAdd1 Rmk1 inst) ∧
      (inst ≠ 0#64 → LiveExprIn H2 inst (bdE.instantiatePure 0 [.fvar fid] false)) ∧
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
       v2IndTcSliceMem st rt pool envRaw stRaw lh1 ln1 te H1 ext envData td
         (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ng1 0#64 par ta
           (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i Frest))) m6)
    hInst ⟨H1, ext, _, bdE, .fvar fid, _, hInv1', hPre4.2.2.2.2.2.2.2.2.2.2.1, hBdL1, hBdR1, hFvL1,
      hFvR1, hPre4.2.2.2.2.2.2.2.2.2.2.2,
      fun inst H2 m6 hle hInv2 hIL hm6 => ⟨H2, hle.anti (fun _ _ => trivial), hInv2, hIL, hm6⟩⟩)
    fun inst m6 ⟨H2, hLe12, hInv2, hInstL, hm6⟩ => ?_
  have hPre6 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te H2 ext envData td lctxN1
      (bagAdd (v2BagOfOptPtr lfv) (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr inst)
        (bagAdd (v2BagOfOptPtr sh1) Rown))))
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ng1 0#64 par ta
        (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i Frest)) m6 := by
    have hInv2' : v2HeapInv H2 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1)
        (bagAdd (v2BagOfOptPtr lfv) (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr inst)
          (bagAdd (v2BagOfOptPtr sh1) Rown))))))) := by
      by_cases hi0 : inst = 0#64
      · subst hi0; rw [ite_eq_left rfl] at hInv2
        exact v2HeapInv_weaken (fun q => by
          simp only [Rmk1, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hInv2
      · rw [ite_eq_right hi0] at hInv2
        have hEq : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1)
            (bagAdd (v2BagOfOptPtr lfv) (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr inst)
              (bagAdd (v2BagOfOptPtr sh1) Rown)))))) = rcAdd1 Rmk1 inst := by
          funext q; simp only [Rmk1, rcAdd1, bagAdd, v2BagOfOptPtr, ite_eq_right hi0, bagSingle]
          by_cases hq : q = inst <;> simp [hq] <;> omega
        exact hEq ▸ hInv2
    exact v2Obs_tcPre_of_heapStep_s1 hPre4
      (hLe12.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [Rmk1, rcSupp, bagAdd] at hq ⊢; omega) hInv2' hm6
  refine ⟨_, v2_pos_dec_extra_step hDec hlfv0 hPre6 fun _ H3 m7 hLe23 hPre7 => ?_, fun _ _ h => h⟩
  refine ⟨_, v2_pos_dec_extra_step hDec hCurNe hPre7 fun _ H4 m8 hLe34 hPre8 => ?_, fun _ _ h => h⟩
  have hCloseNz : ∀ {teE rcE : BitVec 32} {HE : LkHeapMap} {extE : AllocMap}
      {tdE : LkDecodeTcStateData} {mE : Mem 64}, rcE ≠ 0#32 →
      v2IndTcPre st rt pool envRaw stRaw lh1 ln1 teE HE extE envData tdE lctxN1
        (bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr sh1) Rown))
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ng1 0#64 par ta
          (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i Frest)) mE →
      v2IndCheckTypeTail Γc st rt (fun r m1 => r.1 = 0#32 →
        v2All5ZeroHypSt1 env lkenv rt pool envRaw st lps lkIt params indices resLvl m1)
        0#64 i nidx sh1 sn1 hs1 rcE mE := fun hrcE hPreE =>
    v2Obs_checkTypeTail_err (i := i) (sn := sn1) (nidx := nidx) (hs := hs1)
      (Q := fun r m1 => r.1 = 0#32 →
        v2All5ZeroHypSt1 env lkenv rt pool envRaw st lps lkIt params indices resLvl m1) hDec hrcE
      (fun _ h0 => absurd h0 hrcE)
      (by rw [ite_eq_left hhs1Ne]; exact hPreE)
  by_cases hi0 : inst = 0#64
  · rw [ite_eq_left hi0]; subst hi0; exact hCloseNz (by decide) hPre8
  rw [ite_eq_right hi0]
  have hLe13 := zs1_le_trans_sub
    (R3 := bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr sh1) Rown)))
    hLe12 hLe23
    (fun q hq => by simp only [Rmk1, rcSupp, bagAdd] at hq ⊢; omega)
    (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
  have hLe14 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1)
      (bagAdd (v2BagOfOptPtr sh1) Rown))))) H1 H4 :=
    zs1_le_trans_sub hLe13 hLe34 (fun _ h => h)
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
  have hInstL4 : LiveExprIn H4 inst (bdE.instantiatePure 0 [.fvar fid] false) :=
    have hLe24I : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr inst)
        (bagAdd (v2BagOfOptPtr sh1) Rown)))) H2 H4 :=
      zs1_le_trans_sub hLe23 hLe34
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
    liveExprIn_mono_on hLe24I (heapClosed_reach H2 _) (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hi0, bagSingle, ↓reduceIte]; omega))
      (hInstL hi0)
  have hInstR4 : HeapReach H4 (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1)
      (bagAdd (v2BagOfOptPtr inst) (bagAdd (v2BagOfOptPtr sh1) Rown))))) inst :=
    TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hi0, bagSingle, ↓reduceIte]; omega)
  have hPiSNext : v2ObsIsPiSort (bdE.instantiatePure 0 [.fvar fid] false) = true :=
    v2Obs_isPiSort_instPure (e := bdE) (off := 0) hPiS.1
  have hBdLc : bdE.structLooseBVarRange ≤ 1 := by
    have h0 := hPiS.2
    simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at h0; omega
  have hLcNext : (bdE.instantiatePure 0 [.fvar fid] false).structLooseBVarRange = 0 :=
    Nat.eq_zero_of_le_zero (lc_of_open_fvar (off := 0) hBdLc)
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun cur' m9 => ∃ te' H5 ext' td',
      v2IndTcPost st rt pool envRaw stRaw lh1 ln1 cur' te' H4 H5 ext ext' envData td' lctxN1
        (bagAdd (v2BagOfOptPtr inst) (bagAdd (v2BagOfOptPtr sh1) Rown))
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ng1 0#64 par ta
          (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i Frest)) m9 ∧
      (cur' = 0#64 → te' ≠ 0#32) ∧
      (cur' ≠ 0#64 → te' = 0#32 ∧ cur' = inst ∧
        LiveExprIn H5 cur' (bdE.instantiatePure 0 [.fvar fid] false)))
    hWhnfEasy ⟨envRaw, stRaw, lh1, ln1, te, H4, ext, envData, td, lctxN1,
      bagAdd (v2BagOfOptPtr inst) (bagAdd (v2BagOfOptPtr sh1) Rown),
      bdE.instantiatePure 0 [.fvar fid] false, _, hPre8, hInstL4, hPiSNext, hInstR4,
      fun cur' te' H5 ext' td' m9 hP h0 hNe => ⟨te', H5, ext', td', hP, h0, hNe⟩⟩)
    fun cur' m9 ⟨te', H5, ext', td', hPost5, hc0, hcNe⟩ => ?_
  have hPre9 := v2Obs_tcPost_to_tcPre hPreS.1 hPreS.2.1 hPreS.2.2.1 hPost5
  have hPre9' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr inst) (bagAdd (v2BagOfOptPtr cur')
    (bagAdd (v2BagOfOptPtr sh1) Rown))) (fun q => by simp only [bagAdd]; omega) hPre9
  refine ⟨_, v2_pos_dec_extra_step hDec hi0 hPre9' fun _ H6 m10 hLe56 hPre10 => ?_, fun _ _ h => h⟩
  by_cases hc'0 : cur' = 0#64
  · rw [ite_eq_left hc'0]; subst hc'0
    have hm10 := hPre10.2.2.2.2.2.2.2.2.2.2.2
    exact ⟨te', _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm10; fperm hm10,
      hCloseNz (hc0 rfl) hPre10⟩
  rw [ite_eq_right hc'0]
  have hCur'L6 : LiveExprIn H6 cur' (bdE.instantiatePure 0 [.fvar fid] false) :=
    liveExprIn_mono_on hLe56 (heapClosed_reach H5 _) (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc'0, bagSingle, ↓reduceIte]; omega))
      (hcNe hc'0).2.2
  have hLe15 := zs1_le_trans_sub hLe14 hPost5.1.2 (fun _ h => h)
    (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
  have hLe16 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1)
      (bagAdd (v2BagOfOptPtr sh1) Rown))))) H1 H6 :=
    zs1_le_trans_sub hLe15 hLe56 (fun _ h => h)
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
  have hLeS6 : LkHeapLeOn (HeapReach HS (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr sh1)
      Rown)))) HS H6 :=
    zs1_le_trans_sub hLeS1All hLe16 (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
  have hLe06R : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag Rown))) H H6 :=
    zs1_le_trans_sub hLe0S hLeS6
      (fun q hq => by
        by_cases hhs : hs ≠ 0#32
        · rw [ite_eq_left hhs]; simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega
        · rw [ite_eq_right hhs]; simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega)
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
  have hLe06Sav : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr (if hs ≠ 0#32 then sh else lh)) Rown)))) H H6 :=
    zs1_le_trans_sub hLe0S hLeS6
      (fun q hq => by
        by_cases hhs : hs ≠ 0#32
        · rw [ite_eq_left hhs] at hq ⊢; simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega
        · rw [ite_eq_right hhs] at hq ⊢; simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega)
      (fun q hq => by rw [hSh1Eq]; simp only [rcSupp, bagAdd] at hq ⊢; omega)
  have hWf6 : LkHeapWf H6 := hPre10.2.2.2.2.2.2.2.2.1.1.1
  have hLh1R := zs1_lctx_lhR hLc1 (R := bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1)
    (bagAdd (v2BagOfOptPtr sh1) Rown))) fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega
  have hLhSR := zs1_lctx_lhR hPreS.2.2.2.2.2.2.2.1 (R := bagAdd envData.bag (bagAdd (v2BagOfOptPtr
    lh) (bagAdd (v2BagOfOptPtr sh1) Rown))) fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega
  have hSavR0 := zs1_lctx_lhR hSavLctx (R := bagAdd envData.bag (bagAdd (v2BagOfOptPtr
    (if hs ≠ 0#32 then sh else lh)) Rown)) fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega
  have hCd1 : v2ObsLctxAllCdecl H1 lctxN1 :=
    hLcN1Eq ▸ zs1_lctxAllCdecl_of_mkLocalFor
      (hLeS1All.anti fun _ => heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢
                                                                  omega)
      hPreS.2.2.2.2.2.2.2.1 hLhSR hCdLS (hLcN1Eq ▸ hTyDom1) hFreshDom hPre4.2.2.2.2.2.2.2.2.1.1.1
  have hFidNotIn : fid ∉ parFids ++ idxFids := fun hm =>
    let ⟨ty, hty⟩ := hFidsIn fid hm
    hFreshDom fid ty (v2ObsLctxFvarTy_mono hLe0S hPre.2.2.2.2.2.2.2.1 hLhR0 hty) rfl
  have hTrNext := trExprS_open_fvar (fid := fid) (A := A)
    (zs1_vLCtxFresh_of_fids hΔEq hFidNotIn) hBdLc hTrBd
  let nidx1 := nidx + 1#64
  have hni1Nat : nidx1.toNat = nidx.toNat + 1 := by
    dsimp only [nidx1]; rw [BitVec.toNat_add]; simp; omega
  have hTakeNext : (params ++ indices).take (i.toNat + nidx1.toNat) =
      (params ++ indices).take (i.toNat + nidx.toNat) ++ [A] := by
    have hlt : i.toNat + nidx.toNat < (params ++ indices).length := by simp; omega
    rw [hni1Nat, show i.toNat + (nidx.toNat + 1) = (i.toNat + nidx.toNat) + 1 by omega,
      List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
    have h0 := congrArg List.head? hRemEq
    simp only [List.head?_drop, List.getElem?_eq_getElem hlt, List.head?_cons,
      Option.some.injEq] at h0
    rw [← h0]
  have hΔNext : Δ.pushLam (some fid) A =
      ⟨((parFids ++ (idxFids ++ [fid])).zip
        ((params ++ indices).take (i.toNat + nidx1.toNat))).reverse.map
        fun p => (some p.1, .vlam p.2)⟩ := by
    rw [hΔEq, hTakeNext, ← List.append_assoc, List.zip_append (by simp; omega), List.zip_cons_cons,
      List.zip_nil_right, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons]; rfl
  have hRemNext : restV = (params ++ indices).drop (i.toNat + nidx1.toNat) := by
    rw [hni1Nat, show i.toNat + (nidx.toNat + 1) = (i.toNat + nidx.toNat) + 1 by omega]
    have h0 := congrArg List.tail hRemEq; simpa [List.tail_drop] using h0
  have hNg1B : ng1.toNat + 5000000 + restV.length ≤ 0xFFFFFFFF := by
    simp only [List.length_cons] at hngB
    rcases hNg1 with rfl | rfl; omega; rw [BitVec.toNat_add]; simp; omega
  have hNgLe1 : ngIdx.toNat ≤ ng1.toNat := by
    rcases hNg1 with rfl | rfl; exact Nat.le_refl _; rw [BitVec.toNat_add]; simp; omega
  have hNdNext : (parFids ++ (idxFids ++ [fid])).Nodup := by
    rw [← List.append_assoc, List.nodup_append]
    exact ⟨hNdAll, List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩, fun x hx y hy he => by
      rcases List.mem_singleton.mp hy with rfl; subst he; exact hFidNotIn hx⟩
  have hAl10 := v2Obs_envTableAligned_of_leOn hPre.2.2.2.1
    (hLe06R.anti fun _ => heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢
                                                              omega)
    ((show bagAdd envData.bag (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr
        cur) (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown)))) =
        bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr
        cur) (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown)))) from by
          funext q; simp only [bagAdd]; omega) ▸ hPre.2.2.2.2.2.2.2.2.1)
    ((show bagAdd envData.bag (bagAdd td'.bag (bagAdd (v2BagOfOptPtr lh1)
        (bagAdd (v2BagOfOptPtr cur') (bagAdd (v2BagOfOptPtr sh1) Rown)))) =
        bagAdd td'.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1)
        (bagAdd (v2BagOfOptPtr cur') (bagAdd (v2BagOfOptPtr sh1) Rown)))) from by
          funext q; simp only [bagAdd]; omega) ▸ hPre10.2.2.2.2.2.2.2.2.1)
    (by have h := hPre.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at h; fperm h)
    (by have h := hPre10.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at h; fperm h) hAl
  have hSlot10 := v2Obs_envSlotsMatch_mono hPre.2.2.2.1 hWf6
    (hLe06R.anti fun _ => heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢
                                                              omega) hSlot
  obtain ⟨hLps6, hIndT6, hIndNm6, hOrig6, hCtors6, hPfx6, hRk6⟩ :=
    zs1_lift_keep (hLe06R.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega) hLps hIndT hIndNm hOrig hCtors hPfx hRk
  exact ih (ngIdx' := ng1) (lh' := lh1) (ln' := ln1) (cur' := cur') (i' := i) (nidx' := nidx1)
    (sh' := sh1) (sn' := sn1) (hs' := hs1) (te' := te') (par' := par) (H' := H6) (ext' := ext')
    (td' := td') (lctxN' := lctxN1) (lctxNSav' := lctxNSav) (Δ' := Δ.pushLam (some fid) A)
    (curE' := bdE.instantiatePure 0 [.fvar fid] false) (parFids' := parFids)
    (idxFids' := idxFids ++ [fid]) (parDomEs' := parDomEs) (m' := m10)
    ⟨hiLe, by omega, hRemNext, fun hlt => by omega,
     fun _ => ⟨fun h0 => by have := congrArg BitVec.toNat h0; rw [hni1Nat] at this; simp at this,
               fun h0 => absurd h0 hhs1Ne⟩,
     fun h0 => absurd h0 hhs1Ne, hparL, hNg1B, hPfL, hPdL, by simp [hni1Nat, hIfL], hNdNext, hΔNext,
     ⟨hPiSNext, hLcNext⟩, hc'0, hCur'L6, hTrNext,
     by rw [ite_eq_left hhs1Ne]
        exact zs1_lctx_mono hLeS6 (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hSavS,
     fun k hk hkl hkf hkd hkp =>
       let ⟨a, b, c, d⟩ := hParFv k hk hkl hkf hkd hkp
       have hne : par[k]'hkl ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 a).1
       ⟨liveExprIn_mono_on hLe06R (heapClosed_reach H _) (TwoZoneReach.root (by
          have hp := v2Obs_bagOfArrPrefix_pos hk hkl hne; simp only [Rown, rcSupp, bagAdd]; omega))
          a,
        v2FvarInLctx_mono hLe06Sav hSavLctx hSavR0 b,
        v2ObsLctxFvarTy_mono hLe06Sav hSavLctx hSavR0 c, d⟩,
     fun f hf => by
       rw [← List.append_assoc, List.mem_append, List.mem_singleton] at hf
       rcases hf with hfOld | rfl
       · obtain ⟨ty, hty⟩ := hFidsIn f hfOld
         have htyS := v2ObsLctxFvarTy_mono hLe0S hPre.2.2.2.2.2.2.2.1 hLhR0 hty
         have hty1 := v2ObsLctxFvarTy_mono (hLeS1All.anti fun _ => heapReach_mono_roots
           fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
           hPreS.2.2.2.2.2.2.2.1 hLhSR htyS
         have hty1' : v2ObsLctxFvarTy H1 lctxN1 f ty := by
           rw [hLcN1Eq]
           obtain ⟨q, dp, np, idxp, fidp, unp, typ, idx, un', bi', hmem, hrest⟩ := hty1
           exact ⟨q, dp, np, idxp, fidp, unp, typ, idx, un', bi',
             List.mem_cons_of_mem _ hmem, hrest⟩
         exact ⟨ty, v2ObsLctxFvarTy_mono hLe16 hLc1 hLh1R hty1'⟩
       · exact ⟨domE, v2ObsLctxFvarTy_mono hLe16 hLc1 hLh1R hTyDom1⟩,
     v2ObsLctxFreshAt_mono hLe16 hWf6 hLc1 hLh1R (Nat.le_refl _) hFr1,
     v2ObsLctxNoDup_mono hLe16 hWf6 hLc1 hLh1R hNd1,
     v2Obs_lctxAllCdecl_mono hLe16 hLc1 hLh1R hCd1,
     v2ObsLctxFreshAt_mono hLe06Sav hWf6 hSavLctx hSavR0 hNgLe1 hFrS,
     v2ObsLctxNoDup_mono hLe06Sav hWf6 hSavLctx hSavR0 hNdS,
     v2Obs_lctxAllCdecl_mono hLe06Sav hSavLctx hSavR0 hCdS,
     hLps6, hIndT6, hIndNm6, hOrig6, hCtors6, hPfx6,
     liveNameIn_mono_on hLe06R (heapClosed_reach H _) (TwoZoneReach.root (by
       simp only [Rown, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hRnmNe, bagSingle, ↓reduceIte]
       omega)) hRnm,
     liveLevelsIn_mono_on hLe06R (heapClosed_reach H _) (TwoZoneReach.root (by
       simp only [Rown, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hLvlsNe, bagSingle, ↓reduceIte]
       omega)) hLvls,
     hRk6, hAl10, hSlot10, by rw [ite_eq_left hhs1Ne]; exact hPre10⟩

private theorem zs1_loop_walk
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
    {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx lvls rnm :
      BitVec 64}
    {isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 : BitVec 32}
    {ta seen0 added0 idx0 min0 : List (BitVec 64)}
    {envData : LkDecodeEnvData} {pfxNm : LkName} {rest : Bag} {lps : List LkName}
    {lkIt : LkInductiveType} {resLvl : VLevel} {params indices : List VExpr}
    {F : Mem 64 → Prop}
    (hLpsNd : lps.Nodup) (hPiSort0 : v2ObsIsPiSort lkIt.type = true)
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64)
    (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hParTot : nparams.toNat = params.length)
    (hncEq : nctors.toNat = lkIt.ctors.length) (hncLe : lkIt.ctors.length ≤ 64)
    (hIdxTot : indices.length ≤ 16)
    (htaL : ta.length = 32) (hseenL : seen0.length = 64) (haddL : added0.length = 68)
    (hidxL : idx0.length = 16) (hminL : min0.length = 64)
    (hHook : V2IndObsHookGuard env lkenv lps nparams.toNat lkIt)
    (hIndTr : TrExprS env lkenv lps .empty lkIt.type
      (VExpr.foralls (params ++ indices) (.sort resLvl)))
    (hRnmNe : rnm ≠ 0#64) (hLvlsNe : lvls ≠ 0#64)
    (hMeta : v2ObsEnvMetaMatch envData lkenv) :
    ∀ (remV : List VExpr)
      {ngIdx lh ln cur i nidx sh sn : BitVec 64} {hs te : BitVec 32}
      {par : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
      {td : LkDecodeTcStateData} {lctxN lctxNSav : List (BitVec 64)}
      {Δ : VLCtx} {curE : LkExpr} {parFids idxFids : List LkName}
      {parDomEs : List LkExpr} {m : Mem 64},
      zs1LoopInv env lkenv rt pool st envRaw stRaw lparams nparams indType indName origTy ctors
        nctors ngPfx lvls rnm isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 ta seen0 added0 idx0
        min0 envData pfxNm rest lps lkIt resLvl params indices F remV ngIdx lh ln cur i nidx sh
        sn hs te par H ext td lctxN lctxNSav Δ curE parFids idxFids parDomEs m →
      v2IndCheckTypeLoop (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt
        (v2IndCheckTypeTail (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt
          (fun r m1 => r.1 = 0#32 →
            v2All5ZeroHypSt1 env lkenv rt pool envRaw st lps lkIt params indices resLvl m1))
        remV.length cur i nidx sh sn hs m := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  obtain ⟨hRt, hEL, _, _⟩ := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hTag : Γc.Has "lk_obj_tag" lkObjTagSpec := hRt.2.2.2.1
  have hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec := hRt.2.2.2.2.1
  have hInc : Γc.Has "lk_inc" lkIncSpec := hRt.2.2.2.2.2.1
  have hDec : Γc.Has "lk_dec" lkDecExtCoreSpec := hRt.2.2.2.2.2.2.1
  have hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec :=
    hEL.2.2.2.2.2.2.2.2.2.2.2.1
  have hMkLoc := v2Obs_mkLocalForVal_of_canon deps api hL2Sub ro hL1Le hB128
  have hWhnfEasy := v2Obs_whnfEasy_of_canon deps api hL2Sub ro rt pool hL1Le hB128 hL1Wf hSemM
    hSemA
  intro remV; induction remV with
  | nil =>
    intro ngIdx lh ln cur i nidx sh sn hs te par H ext td lctxN lctxNSav Δ curE parFids idxFids
      parDomEs m hInv
    obtain ⟨hiLe, hniLe, hRemEq, _, _, _, hparL, hngB, hPfL, hPdL, _, hNdAll, _, hPiS, hCurNe,
      hCurL, hCurTr, hSavLctx, hParFv, _, _, _, _, hFrS, hNdS, hCdS, hLps, hIndT, hIndNm, hOrig,
      hCtors, hPfx, hRnm, hLvls, hRk, hAl, hSlot, hPre⟩ := hInv
    have hSumEq : i.toNat + nidx.toNat = params.length + indices.length := by
      have h0 := congrArg List.length hRemEq; simp at h0; omega
    have hiEq : i.toNat = nparams.toNat := by omega
    have hniEq : nidx.toNat = indices.length := by omega
    cases curE with
    | sort u0 =>
      have ⟨_, hResTr⟩ := zs1_tr_sort_inv hCurTr
      have hLh : LkLiveHeapInv rt H m := lkTwoZoneExt_to_liveHeapInv
        (by have h := hPre.2.2.2.2.2.2.2.2.2.2.2; fperm h) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
      unfold v2IndCheckTypeLoop
      refine v2Call1_mono (v2Obs_obj_tag_liveExpr hTag hLh hCurL) fun tg m1 ⟨hm1Eq, htg⟩ => ?_
      cases hm1Eq; refine ⟨fun h7 => absurd (htg.mp h7) (by intro ⟨_, _, _, _, h⟩; cases h), ?_⟩
      let Δpar : VLCtx := ⟨(parFids.zip params).reverse.map fun p => (some p.1, .vlam p.2)⟩
      have hParFidsNd : parFids.Nodup := (List.nodup_append.mp hNdAll).1
      have hΔparCtx : Δpar.toVCtx = params.reverse := by
        dsimp only [Δpar, VLCtx.toVCtx]
        have go : ∀ (xs : List (LkName × VExpr)),
            vLCtxToVCtx (xs.map fun p => (some p.1, .vlam p.2)) = xs.map Prod.snd := by
          intro xs; induction xs with | nil => rfl | cons _ _ ih => simp [vLCtxToVCtx, ih]
        rw [go, List.map_reverse, List.map_snd_zip (by omega)]
      have hΔparLu : ∀ k (_hk : k < i.toNat) (hkf : k < parFids.length),
          Δpar.lookupFVar (parFids[k]'hkf) = some (.bvar (i.toNat - 1 - k)) := fun k _ hkf => by
        rw [← hPfL]; exact zs1_lookupFVar_zip (fids := parFids) (vs := params) (by omega)
          hParFidsNd k hkf
      have hΔparLam : ∀ entry ∈ Δpar.entries,
          match entry.2 with | .vlam _ => True | .vlet _ _ => False := fun _ he => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; trivial
      have hParLctx : V2IndObsParLctxOk env lkenv lps params H lctxNSav par :=
        ⟨parFids, parDomEs, by omega, by omega, hParFidsNd, fun k hk hkl hkf hkd =>
          let ⟨a, _, b, c⟩ := hParFv k (by omega) hkl hkf hkd hk; ⟨a, b, c⟩⟩
      exact zs1_tail_walk deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hLpsNd hPiSort0
        hst192 hst2352 hst2480 hnpLe hncEq hncLe (by omega) hparL htaL hseenL haddL hidxL hminL
        (by simpa using hngB) hHook hIndTr (by omega) hniEq hPfL hΔparCtx hΔparLu hΔparLam
        hCurL hCurNe hResTr hSavLctx
        (fun k hk hkl hkf => let ⟨a, b, _, _⟩ := hParFv k hk hkl hkf (by omega) (by omega); ⟨a, b⟩)
        hParLctx hFrS hNdS hCdS hLps hIndT hIndNm hOrig hCtors hPfx hRnm hRnmNe hLvls hLvlsNe
        hRk hAl hSlot hMeta hPre
    | forallE _ _ _ _ => cases hCurTr
    | bvar _ | fvar _ | mvar _ | const _ _ | app _ _ | lam _ _ _ _ | letE _ _ _ _ _
    | lit _ | mdata _ _ | proj _ _ _ => have h0 := hPiS.1; simp [v2ObsIsPiSort] at h0
  | cons A restV ih =>
    intro ngIdx lh ln cur i nidx sh sn hs te par H ext td lctxN lctxNSav Δ curE parFids idxFids
      parDomEs m hInv
    have hInvCopy := hInv
    obtain ⟨hiLe, _, _, _, _, hHs0, _, _, _, _, _, _, _, hPiS, hCurNe, hCurL, hCurTr, hSavLctx,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPre⟩ := hInv
    cases curE with
    | sort _ => cases hCurTr
    | bvar _ | fvar _ | mvar _ | const _ _ | app _ _ | lam _ _ _ _ | letE _ _ _ _ _
    | lit _ | mdata _ _ | proj _ _ _ => have h0 := hPiS.1; simp [v2ObsIsPiSort] at h0
    | forallE un domE bdE bi =>
      have hLh : LkLiveHeapInv rt H m := lkTwoZoneExt_to_liveHeapInv
        (by have h := hPre.2.2.2.2.2.2.2.2.2.2.2; fperm h) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
      unfold v2IndCheckTypeLoop
      refine v2Call1_mono (v2Obs_obj_tag_liveExpr hTag hLh hCurL) fun tg m1 ⟨hm1Eq, htg⟩ => ?_
      cases hm1Eq; rw [ite_eq_left (htg.mpr ⟨un, domE, bdE, bi, rfl⟩)]
      have hm1 := hPre.2.2.2.2.2.2.2.2.2.2.2
      refine ⟨nparams, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm1
                             fperm hm1, ?_⟩
      dsimp only
      by_cases hUlt : i.ult nparams = true
      · rw [ite_eq_left hUlt]
        exact zs1_loop_param_step hGet hDec hInst hMkLoc hWhnfEasy hst192 hnpLe hParTot hRnmNe
          hLvlsNe (by simpa [BitVec.ult] using hUlt) hInvCopy ih
      · rw [ite_eq_right hUlt]
        have hiEq : i.toNat = nparams.toNat := by
          have hNotLt : ¬ (i.toNat < nparams.toNat) := by simpa [BitVec.ult] using hUlt
          omega
        let Rown := bagAdd (v2BagOfArrPrefix i.toNat par)
          (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
            (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        by_cases hhs0 : hs = 0#32
        · rw [ite_eq_left hhs0]
          have hm1' := hPre.2.2.2.2.2.2.2.2.2.2.2
          unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm1'
          rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
            show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
            show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm1'
          refine ⟨lh, _, by fperm hm1', ⟨ln, _, by fperm hm1', ?_⟩⟩
          have hPre0' := hPre
          rw [ite_eq_right (Classical.not_not.mpr hhs0)] at hPre0'
          have hLhNe0 : lh ≠ 0#64 := by
            cases hPre0'.2.2.2.2.2.2.2.1 with | nil => decide | cons _ hc _ _ => exact hc.1
          have hLhLive : UnivTcWhnfDeepWpBase.LkLiveObjAtH H lh := by
            cases hPre0'.2.2.2.2.2.2.2.1 with
            | nil => exact Or.inr (Or.inl (by decide))
            | cons _ hc _ _ =>
              rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩
              · exact Or.inr (Or.inr ⟨o, ho⟩)
              · cases hp
          have hLhReach : lh = 0#64 ∨ isTaggedScalar lh = true ∨
              HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
                (bagAdd (v2BagOfOptPtr cur) Rown))))) lh := by
            cases hPre0'.2.2.2.2.2.2.2.1 with
            | nil => exact Or.inr (Or.inl (by decide))
            | cons _ hc _ _ =>
              right; right; exact TwoZoneReach.root (by
                simp only [Rown, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1, bagSingle,
                  ↓reduceIte]; omega)
          refine ⟨_, v2_pos_inc_step hInc hLhNe0 hPre0' hLhLive hLhReach fun mS hLe0S hPreS => ?_,
            fun _ _ h => h⟩
          have hPreS' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
            (bagAdd (v2BagOfOptPtr lh) Rown)) (fun q => by simp only [Rown, bagAdd]; omega) hPreS
          have hLe0SE : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr
              lh) (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown))))) H
              (H.incAtN lh 1) := by
            rw [ite_eq_right (Classical.not_not.mpr hhs0)]
            exact hLe0S.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega
          have hCurLS : LiveExprIn (H.incAtN lh 1) cur (.forallE un domE bdE bi) :=
            liveExprIn_mono_on hLe0S (heapClosed_reach H _) (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle,
                ↓reduceIte]; omega)) hCurL
          exact zs1_loop_index_afterSave (hs1 := 1#32) hGet hDec hInst hMkLoc hWhnfEasy hst192
            hParTot hIdxTot hRnmNe hLvlsNe hiEq (by rw [ite_eq_right (Classical.not_not.mpr hhs0)])
            (by decide) hInvCopy hLe0SE
            (by rw [hHs0 hhs0]; exact hPreS'.2.2.2.2.2.2.2.1) hCurLS hPreS' ih
        · rw [ite_eq_right hhs0]
          have hPreS' := hPre
          rw [ite_eq_left hhs0] at hPreS'
          exact zs1_loop_index_afterSave (sh1 := sh) (sn1 := sn) (hs1 := hs) (HS := H) hGet hDec
            hInst hMkLoc hWhnfEasy hst192 hParTot hIdxTot hRnmNe hLvlsNe hiEq
            (by rw [ite_eq_left hhs0]) hhs0 hInvCopy
            (fun _ o _ ho => ⟨o, ho, rfl, rfl, rfl, rfl⟩) (by simpa [hhs0] using hSavLctx) hCurL
            hPreS' ih

private theorem zs1_postMono {Γc : Env} {st rt : BitVec 64} {P Q : Post [i32]}
    (hPQ : ∀ r m, P r m → Q r m) :
    ∀ {k : Nat} {cur i nidx sh sn : BitVec 64} {hs : BitVec 32} {m : Mem 64},
      v2IndCheckTypeLoop Γc st rt (v2IndCheckTypeTail Γc st rt P) k cur i nidx sh sn hs m →
      v2IndCheckTypeLoop Γc st rt (v2IndCheckTypeTail Γc st rt Q) k cur i nidx sh sn hs m := by
  have hFinM : ∀ {nidx rc2 mx},
      v2IndCheckTypeFinish Γc st rt nidx rc2 P mx →
      v2IndCheckTypeFinish Γc st rt nidx rc2 Q mx := fun h => by
    unfold v2IndCheckTypeFinish at h ⊢
    refine v2Obs_if_mono h (fun _ hq => hPQ _ _ hq) fun _ h1 =>
      v2Wr64_mono h1 fun _ h2 => v2Rd64_mono h2 fun _ _ h3 =>
      v2Call_mono h3 fun _ _ h4 => v2Rd64_mono h4 fun _ _ h5 =>
      v2Call_mono h5 fun _ _ h6 => v2Rd64_mono h6 fun _ _ h7 =>
      v2Rd64_mono h7 fun _ _ h8 => v2Call1_mono h8 fun _ _ h9 =>
      v2Obs_if_mono h9 (fun _ hq => hPQ _ _ hq) fun _ h10 =>
      v2Wr64_mono h10 fun _ hq => hPQ _ _ hq
  have hTailM : ∀ {cur' i' nidx' sh' sn' hs' rc0' mx},
      v2IndCheckTypeTail Γc st rt P cur' i' nidx' sh' sn' hs' rc0' mx →
      v2IndCheckTypeTail Γc st rt Q cur' i' nidx' sh' sn' hs' rc0' mx := by
    intro cur' i' nidx' sh' sn' hs' rc0' mx h
    have hAfterSortM : ∀ {rc2 m2},
        (let afterRest := v2IndCheckTypeFinish Γc st rt nidx' rc2 P
         let afterDec := fun m3 => if hs' ≠ 0#32 then v2Rd64 (st + 168#64) (fun oldH =>
           v2Wr64 (st + 168#64) sh' (v2Wr64 (st + 176#64) sn'
             (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) fun _ => afterRest))) m3
           else afterRest m3
         if cur' ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur', ())
           (fun _ => afterDec) m2 else afterDec m2) →
        (let afterRest := v2IndCheckTypeFinish Γc st rt nidx' rc2 Q
         let afterDec := fun m3 => if hs' ≠ 0#32 then v2Rd64 (st + 168#64) (fun oldH =>
           v2Wr64 (st + 168#64) sh' (v2Wr64 (st + 176#64) sn'
             (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) fun _ => afterRest))) m3
           else afterRest m3
         if cur' ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur', ())
           (fun _ => afterDec) m2 else afterDec m2) := fun ha =>
      v2Obs_if_mono ha
        (fun _ h1 => v2Call_mono h1 fun _ _ h2 =>
          v2Obs_if_mono h2 (fun _ h3 => v2Rd64_mono h3 fun _ _ h4 => v2Wr64_mono h4 fun _ h5 =>
            v2Wr64_mono h5 fun _ h6 => v2Call_mono h6 fun _ _ h7 => hFinM h7) fun _ h3 => hFinM h3)
        (fun _ h2 =>
          v2Obs_if_mono h2 (fun _ h3 => v2Rd64_mono h3 fun _ _ h4 => v2Wr64_mono h4 fun _ h5 =>
            v2Wr64_mono h5 fun _ h6 => v2Call_mono h6 fun _ _ h7 => hFinM h7) fun _ h3 => hFinM h3)
    have hAfterRcM : ∀ {rc1 m1},
        (if rc1 = 0#32 then v2Call1 Γc "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, cur', ())
          (fun se m2 => if se = 0#64 then v2Rd32 (st + 164#64) (fun te m2' =>
              let afterRest := v2IndCheckTypeFinish Γc st rt nidx' te P
              let afterDec := fun m3 => if hs' ≠ 0#32 then v2Rd64 (st + 168#64) (fun oldH =>
                v2Wr64 (st + 168#64) sh' (v2Wr64 (st + 176#64) sn'
                  (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) fun _ => afterRest))) m3
                else afterRest m3
              if cur' ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur', ())
                (fun _ => afterDec) m2' else afterDec m2') m2
            else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (se, 0#32, ()) (fun rl =>
              v2Call0 Γc "lk_inc" [i64] (rl, ()) <| v2Call Γc "lk_dec" [i64, i64] [i32] (rt, se, ())
                (fun _ => v2Wr64 (st + 112#64) rl <|
                  v2Call1 Γc "lk_level_is_never_zero" [i64, i64] i32 (rt, rl, ()) (fun nz m7 =>
                    if nz = 2#32 then
                      let afterRest := v2IndCheckTypeFinish Γc st rt nidx' 15#32 P
                      let afterDec := fun m3 => if hs' ≠ 0#32 then v2Rd64 (st + 168#64)
                        (fun oldH => v2Wr64 (st + 168#64) sh' (v2Wr64 (st + 176#64) sn'
                          (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) fun _ => afterRest)))
                        m3 else afterRest m3
                      if cur' ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur', ())
                        (fun _ => afterDec) m7 else afterDec m7
                    else v2Wr32 (st + 136#64) nz (fun m8 =>
                      let afterRest := v2IndCheckTypeFinish Γc st rt nidx' 0#32 P
                      let afterDec := fun m3 => if hs' ≠ 0#32 then v2Rd64 (st + 168#64)
                        (fun oldH => v2Wr64 (st + 168#64) sh' (v2Wr64 (st + 176#64) sn'
                          (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) fun _ => afterRest)))
                        m3 else afterRest m3
                      if cur' ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur', ())
                        (fun _ => afterDec) m8 else afterDec m8) m7))) m2) m1
         else
          let afterRest := v2IndCheckTypeFinish Γc st rt nidx' rc1 P
          let afterDec := fun m3 => if hs' ≠ 0#32 then v2Rd64 (st + 168#64) (fun oldH =>
            v2Wr64 (st + 168#64) sh' (v2Wr64 (st + 176#64) sn'
              (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) fun _ => afterRest))) m3
            else afterRest m3
          if cur' ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur', ())
            (fun _ => afterDec) m1 else afterDec m1) →
        (if rc1 = 0#32 then v2Call1 Γc "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, cur', ())
          (fun se m2 => if se = 0#64 then v2Rd32 (st + 164#64) (fun te m2' =>
              let afterRest := v2IndCheckTypeFinish Γc st rt nidx' te Q
              let afterDec := fun m3 => if hs' ≠ 0#32 then v2Rd64 (st + 168#64) (fun oldH =>
                v2Wr64 (st + 168#64) sh' (v2Wr64 (st + 176#64) sn'
                  (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) fun _ => afterRest))) m3
                else afterRest m3
              if cur' ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur', ())
                (fun _ => afterDec) m2' else afterDec m2') m2
            else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (se, 0#32, ()) (fun rl =>
              v2Call0 Γc "lk_inc" [i64] (rl, ()) <| v2Call Γc "lk_dec" [i64, i64] [i32] (rt, se, ())
                (fun _ => v2Wr64 (st + 112#64) rl <|
                  v2Call1 Γc "lk_level_is_never_zero" [i64, i64] i32 (rt, rl, ()) (fun nz m7 =>
                    if nz = 2#32 then
                      let afterRest := v2IndCheckTypeFinish Γc st rt nidx' 15#32 Q
                      let afterDec := fun m3 => if hs' ≠ 0#32 then v2Rd64 (st + 168#64)
                        (fun oldH => v2Wr64 (st + 168#64) sh' (v2Wr64 (st + 176#64) sn'
                          (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) fun _ => afterRest)))
                        m3 else afterRest m3
                      if cur' ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur', ())
                        (fun _ => afterDec) m7 else afterDec m7
                    else v2Wr32 (st + 136#64) nz (fun m8 =>
                      let afterRest := v2IndCheckTypeFinish Γc st rt nidx' 0#32 Q
                      let afterDec := fun m3 => if hs' ≠ 0#32 then v2Rd64 (st + 168#64)
                        (fun oldH => v2Wr64 (st + 168#64) sh' (v2Wr64 (st + 176#64) sn'
                          (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) fun _ => afterRest)))
                        m3 else afterRest m3
                      if cur' ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur', ())
                        (fun _ => afterDec) m8 else afterDec m8) m7))) m2) m1
         else
          let afterRest := v2IndCheckTypeFinish Γc st rt nidx' rc1 Q
          let afterDec := fun m3 => if hs' ≠ 0#32 then v2Rd64 (st + 168#64) (fun oldH =>
            v2Wr64 (st + 168#64) sh' (v2Wr64 (st + 176#64) sn'
              (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) fun _ => afterRest))) m3
            else afterRest m3
          if cur' ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur', ())
            (fun _ => afterDec) m1 else afterDec m1) := fun ha =>
      v2Obs_if_mono ha (fun _ h1 => v2Call1_mono h1 fun _ _ h2 =>
        v2Obs_if_mono h2 (fun _ h3 => v2Rd32_mono h3 fun _ _ h4 => hAfterSortM h4) fun _ h3 =>
          v2Call1_mono h3 fun _ _ h4 => v2Call_mono h4 fun _ _ h5 => v2Call_mono h5 fun _ _ h6 =>
          v2Wr64_mono h6 fun _ h7 => v2Call1_mono h7 fun _ _ h8 =>
          v2Obs_if_mono h8 (fun _ h9 => hAfterSortM h9) fun _ h9 =>
            v2Wr32_mono h9 fun _ h10 => hAfterSortM h10)
        fun _ h1 => hAfterSortM h1
    unfold v2IndCheckTypeTail at h ⊢
    exact v2Obs_if_mono h (fun _ h1 => v2Rd64_mono h1 fun _ _ h2 =>
      v2Obs_if_mono h2 (fun _ h3 => hAfterRcM h3) fun _ h3 => hAfterRcM h3)
      fun _ h1 => hAfterRcM h1
  intro k; induction k with
  | zero => intro _ _ _ _ _ _ _ h; exact v2Call1_mono h fun _ _ ⟨hne, ht⟩ => ⟨hne, hTailM ht⟩
  | succ k' ihL =>
    intro cur i nidx sh sn hs m h; unfold v2IndCheckTypeLoop at h ⊢
    refine v2Call1_mono h fun _ _ h1 => v2Obs_if_mono h1 (fun _ h2 =>
      v2Rd64_mono h2 fun _ _ h3 => v2Obs_if_mono h3
        (fun _ h4 => v2Call1_mono h4 fun _ _ h5 => v2Obs_if_mono h5
          (fun _ h6 => hTailM h6) fun _ h6 => v2Wr64_mono h6 fun _ h7 =>
          v2Wr64_mono h7 fun _ h8 => v2Call1_mono h8 fun _ _ h9 =>
          v2Call1_mono h9 fun _ _ h10 => v2Call_mono h10 fun _ _ h11 =>
          v2Obs_if_mono h11 (fun _ h12 => hTailM h12) fun _ h12 =>
          v2Call1_mono h12 fun _ _ h13 => v2Call_mono h13 fun _ _ h14 =>
          v2Obs_if_mono h14 (fun _ h15 => v2Rd32_mono h15 fun _ _ h16 => hTailM h16)
            fun _ h15 => ihL h15)
        (fun _ h4 =>
          v2Obs_if_mono h4
            (fun _ h5 => v2Rd64_mono h5 fun _ _ h6 => v2Rd64_mono h6 fun _ _ h7 =>
              v2Call_mono h7 fun _ _ h8 => v2Obs_if_mono h8 (fun _ h9 => hTailM h9) fun _ h9 =>
              v2Call1_mono h9 fun _ _ h10 => v2Obs_if_mono h10 (fun _ h11 => hTailM h11)
                fun _ h11 => v2Call1_mono h11 fun _ _ h12 => v2Call1_mono h12 fun _ _ h13 =>
              v2Call_mono h13 fun _ _ h14 => v2Call_mono h14 fun _ _ h15 =>
              v2Obs_if_mono h15 (fun _ h16 => hTailM h16) fun _ h16 =>
              v2Call1_mono h16 fun _ _ h17 => v2Call_mono h17 fun _ _ h18 =>
              v2Obs_if_mono h18 (fun _ h19 => v2Rd32_mono h19 fun _ _ h20 => hTailM h20)
                fun _ h19 => ihL h19)
            (fun _ h5 => v2Obs_if_mono h5 (fun _ h6 => hTailM h6) fun _ h6 =>
              v2Call1_mono h6 fun _ _ h7 => v2Obs_if_mono h7 (fun _ h8 => hTailM h8) fun _ h8 =>
              v2Call1_mono h8 fun _ _ h9 => v2Call1_mono h9 fun _ _ h10 =>
              v2Call_mono h10 fun _ _ h11 => v2Call_mono h11 fun _ _ h12 =>
              v2Obs_if_mono h12 (fun _ h13 => hTailM h13) fun _ h13 =>
              v2Call1_mono h13 fun _ _ h14 => v2Call_mono h14 fun _ _ h15 =>
              v2Obs_if_mono h15 (fun _ h16 => v2Rd32_mono h16 fun _ _ h17 => hTailM h17)
                fun _ h16 => ihL h16)))
      fun _ h2 => hTailM h2

private theorem zs1_ind_arity_le16 {lps : List LkName} {np : Nat} {lkIt : LkInductiveType}
    (hIndDom : v2All5ZeroHypIndDecl (.inductDecl lps np [lkIt] false) = true) :
    v2ForallArity lkIt.type ≤ 16 := by
  unfold v2All5ZeroHypIndDecl at hIndDom
  rcases Bool.or_eq_true_iff.mp hIndDom with hZ | hP6
  · cases np with
    | succ _ => simp [v2All5ZeroHypZeroParamInd] at hZ
    | zero =>
      simp only [v2All5ZeroHypZeroParamInd, Bool.and_eq_true] at hZ
      have hTyB := hZ.1.1.1.1.1.1.2
      generalize hT : lkIt.type = ty at hTyB ⊢
      cases ty <;> simp [v2ForallArity] at hTyB ⊢
  · unfold v2All5ZeroHypParam6Ind at hP6; simp only [Bool.or_eq_true] at hP6
    rcases hP6 with ((((h | h) | h) | h) | h) | h <;>
      (have hE := v2All5ZeroHypIndDeclEq_eq h; injection hE with _ _ h3
       have hIt := (List.cons.inj h3).1; rw [hIt]; decide)

private theorem zs1_forall_arity_eq {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} :
    ∀ {Δ' e' vs' l'}, v2ObsIsPiSort e' = true →
      TrExprS env lkenv lps Δ' e' (VExpr.foralls vs' (.sort l')) →
      vs'.length = v2ForallArity e' := by
  intro Δ' e'; induction e' generalizing Δ' with
  | sort u => intro vs' l' _ h; obtain ⟨hvs, _⟩ := zs1_tr_sort_inv h; subst hvs; rfl
  | forallE un dom bd bi _ ihB =>
    intro vs' l' hp h; obtain ⟨A, restV, heq, _, hb⟩ := zs1_tr_forall_inv h
    subst heq; simp only [List.length_cons, v2ForallArity]
    have h2 := ihB (by simpa [v2ObsIsPiSort] using hp) hb; omega
  | _ => intro _ _ hp; simp [v2ObsIsPiSort] at hp

private theorem zs1_stage1_after_rec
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
    {rt pool envRaw st stRaw lparams nparams indType indName origTy ctors nctors ngPfx ngIdx0
      rnm : BitVec 64}
    {isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 tmpErr0 : BitVec 32}
    {params0 ta seen0 added0 idx0 min0 : List (BitVec 64)}
    {H0 H2 : LkHeapMap} {ext0 : AllocMap} {envData : LkDecodeEnvData}
    {td0 : LkDecodeTcStateData} {pfxNm : LkName} {rest : Bag} {F : Mem 64 → Prop}
    {lps : List LkName} {np : Nat} {lkIt : LkInductiveType} {m0 m3 : Mem 64}
    (hIndDom : v2All5ZeroHypIndDecl (.inductDecl lps np [lkIt] false) = true)
    (hFresh : EnvFreshAligned lkenv env) (hCl : env.Closed)
    (hLpsNd : lps.Nodup) (hPiSort : v2ObsIsPiSort lkIt.type = true)
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64) (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpEq : nparams.toNat = np) (hnpLe : nparams.toNat ≤ 16)
    (hncEq : nctors.toNat = lkIt.ctors.length) (hncLe : lkIt.ctors.length ≤ 64)
    (hparL : params0.length = 16) (htaL : ta.length = 32) (hseenL : seen0.length = 64)
    (haddL : added0.length = 68) (hidxL : idx0.length = 16) (hminL : min0.length = 64)
    (hng0Le : ngIdx0.toNat + 5000032 ≤ 0xFFFFFFFF) (hrnm0 : rnm ≠ 0#64)
    (hLps0 : LiveLpsIn H0 lparams lps)
    (hLpsR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) lparams)
    (hIndT0 : LkInductiveType.Realizes H0 LkPersistMap.empty lkIt indType)
    (hIndTR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indType)
    (hIndNm0 : LiveNameIn H0 indName lkIt.name)
    (hIndNmR0 : HeapReach H0 (rcSupp rest) indName)
    (hOrig0 : LiveExprIn H0 origTy lkIt.type)
    (hOrigR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) origTy)
    (hCtors0 : LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
      lkIt.ctors ctors)
    (hCtorsR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) ctors)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hIndAbs : lkenv.find? lkIt.name = none)
    (hRecAbs : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none)
    (hLe02 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd td0.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H0 H2)
    (hRn2 : LiveNameIn H2 rnm (LkName.str lkIt.name "rec".toUTF8.toList))
    (hPre0 : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 tmpErr0 H0 ext0 envData td0 []
      (bagAdd (v2BagOfOptPtr ngPfx) rest)
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
        (v2CtExtraMem st lparams origTy 0#64 0#64 0#64 isNz0 0#64
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
           cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
           cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
           cell (t := i32) (st + 160#64) isRec0 ⋆
           v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F))) m0)
    (hPre3 : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 tmpErr0 H2 ext0 envData td0 []
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
        (v2CtExtraMem st lparams origTy 0#64 0#64 rnm isNz0 0#64
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
           cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
           cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
           cell (t := i32) (st + 160#64) isRec0 ⋆
           v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F))) m3)
    (hAl0 : V2IndObsEnvTableAligned m0 envData lkenv) (hSlot0 : v2ObsEnvSlotsMatch H0 envData lkenv)
    (hMeta0 : v2ObsEnvMetaMatch envData lkenv) :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    let Q := fun (r : BitVec 32 × Unit) m1 => r.1 = 0#32 →
      ∃ (params indices : List VExpr) (resLvl : VLevel) (vCtors : List VInductCtor),
        params.length = np ∧
        v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl
          (v2Obs_okInd1 lps) ∧
        v2All5ZeroHypSt1 env lkenv rt pool envRaw st lps lkIt params indices resLvl m1 ∧
        v2ObsCtorFieldsClean lkenv lkIt = true ∧
        vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name) ∧
        (∀ vC ∈ vCtors, ∀ k (hk : k < vC.fields.length),
          (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
            resLvl false false).IsPosField k (vC.fields[k]'hk)) ∧
        (∀ (ci : Nat) (lkC : LkConstructor) (vC : VInductCtor),
          lkIt.ctors[ci]? = some lkC → vCtors[ci]? = some vC →
          let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
          let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl false false
          lkNameToVName lkC.name = vC.name ∧
          TrExprS (vd.addIndTypes env) lkenv lps .empty lkC.type (vd.ctorTypeExpr vIt vC)) ∧
        (∀ (isRecB isImpredB hasProjsB : Bool),
          (lkIt.ctors.map (fun c => lkNameToVName c.name)).Nodup →
          (∀ c ∈ lkIt.ctors,
            lkenv.find? c.name = none ∧ lkNameToVName c.name ≠ lkNameToVName lkIt.name ∧
            lkNameToVName c.name ≠ (lkNameToVName lkIt.name).mkRec) →
          (isRecB = false → ∀ c ∈ lkIt.ctors, ∀ dom, v2Obs_inForallDom c.type dom →
            v2Obs_lkExprHasOcc lkIt.name dom = false) →
          v2Stage3CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl
            vCtors (v2Obs_okInd1 lps) isRecB isImpredB false hasProjsB false)
    v2Rd64 (st + 72#64) (fun ot m4 =>
      v2Call1 Γc "lk_expr_check_structural" [i64, i64] i32 (rt, ot, ()) (fun sr m5 =>
        if sr ≠ 0#32 then Q (if sr = 15#32 then 15#32 else 13#32, ()) m5
        else v2Rd64 (st + 72#64) (fun ot2 m6 =>
          v2Call1 Γc "lk_expr_has_loose_bvars" [i64] i32 (ot2, ()) (fun lb m7 =>
            if lb ≠ 0#32 then Q (13#32, ()) m7
            else v2Rd64 (st + 72#64) (fun ot3 m8 =>
              v2Call1 Γc "lk_v2_ind_check_no_mvar_fvar" [i64] i32 (ot3, ()) (fun nf m9 =>
                if nf ≠ 0#32 then Q (nf, ()) m9
                else v2Rd64 (st + 72#64) (fun ot4 m10 =>
                  v2Rd64 (st + 40#64) (fun lp m11 =>
                    v2Call1 Γc "lk_v2_ind_tc_check" [i64, i64, i64] i64 (st, ot4, lp, ())
                      (fun chk m12 =>
                        if chk = 0#64 then v2Rd32 (st + 164#64) (fun te => Q (te, ())) m12
                        else v2Call Γc "lk_dec" [i64, i64] [i32] (rt, chk, ()) (fun _ m13 =>
                          v2Rd64 (st + 40#64) (fun lp2 m14 =>
                            v2Call1 Γc "lk_level_lparams_to_levels" [i64, i64] i64 (rt, lp2, ())
                              (fun lvls m15 =>
                                if lvls = 0#64 then Q (15#32, ()) m15
                                else v2Wr64 (st + 96#64) lvls (fun m16 =>
                                  v2Rd64 (st + 72#64) (fun ot5 m17 =>
                                    v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, ot5, ())
                                      (fun cur0 m18 =>
                                        if cur0 = 0#64 then
                                          v2Rd32 (st + 164#64) (fun te => Q (te, ())) m18
                                        else ∃ k, v2IndCheckTypeLoop Γc st rt
                                          (v2IndCheckTypeTail Γc st rt Q) k cur0 0#64 0#64 0#64
                                          0#64 0#32 m18)
                                      m17) m16) m15) m14) m13) m12) m11) m10) m9) m8) m7) m6) m5)
      m4) m3 := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  obtain ⟨hRt, hEL, _, _⟩ := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  obtain ⟨_, _, _, hNoMf, _, _, hChkS, _, _, _, _, _, _⟩ :=
    v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128
  have hChkStruct : Γc.Has "lk_expr_check_structural" v2ExprCheckStructSpec :=
    hEL.2.2.2.2.2.2.2.2.2.2.1
  have hLoose : Γc.Has "lk_expr_has_loose_bvars" lkExprHasLooseBVarsSpec :=
    hEL.2.2.2.2.2.2.2.2.1
  have hLpsToL : Γc.Has "lk_level_lparams_to_levels" v2LparamsToLevelsSpec := hEL.2.2.1
  have hDec : Γc.Has "lk_dec" lkDecExtCoreSpec := hRt.2.2.2.2.2.2.1
  have hWhnfEasy := v2Obs_whnfEasy_of_canon deps api hL2Sub ro rt pool hL1Le hB128 hL1Wf hSemM
    hSemA
  let Frest := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
    cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
    cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
    cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
    v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
  let Fst (lvV rnV : BitVec 64) :=
    v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
      (v2CtExtraMem st lparams origTy lvV 0#64 rnV isNz0 0#64 Frest)
  have hm0 := hPre0.2.2.2.2.2.2.2.2.2.2.2
  have hInv0 := hPre0.2.2.2.2.2.2.2.2.1
  have hEnv0 := hPre0.2.2.2.1
  have hm3' := hPre3.2.2.2.2.2.2.2.2.2.2.2
  have hInv2' := hPre3.2.2.2.2.2.2.2.2.1
  obtain ⟨params, indices, resLvl, vCtors, hParLen, hHook, hClean, hIndTr, hS1, hCMap,
    hPosAll, hCtorTr, hS3Of⟩ :=
    v2All5ZeroHyp_indDecl_specs (budSub := budSub) hIndDom hLpsNd hIndAbs hRecAbs hFresh hCl
  have hIdxTot : indices.length ≤ 16 := by
    have hLen := zs1_forall_arity_eq hPiSort hIndTr
    have hArLe := zs1_ind_arity_le16 hIndDom
    simp only [List.length_append] at hLen; omega
  have hLe02Rk : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H0 H2 :=
    hLe02.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega
  have hOrig2 := liveExprIn_mono_on hLe02Rk (heapClosed_reach H0 _) hOrigR0 hOrig0
  have hOrigR2 : HeapReach H2 (rcSupp (bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr
      1#64) (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) origTy :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe02Rk (fun _ hq => TwoZoneReach.root hq)
        origTy hOrigR0)
  have hLps2 := liveLpsIn_mono_on hLe02Rk (heapClosed_reach H0 _) hLpsR0 hLps0
  have hLpsR2 : HeapReach H2 (rcSupp (bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr
      1#64) (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) lparams :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe02Rk (fun _ hq => TwoZoneReach.root hq)
        lparams hLpsR0)
  refine ⟨origTy, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm3'
                        fperm hm3', ?_⟩
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun _ m5 => (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext0 ⋆
       v2IndTcSliceMem st rt pool envRaw stRaw 1#64 0#64 tmpErr0 H2 ext0 envData td0
         (Fst 0#64 rnm)) m5)
    hChkStruct ⟨H2, ext0, _, lkIt.type, _, hInv2', hOrig2, hOrigR2,
      hPre3.2.2.2.2.2.2.2.2.2.2.1, hm3', fun _ m5 hm5 => hm5⟩)
    fun sr m5 hm5 => ?_
  by_cases hsr : sr ≠ 0#32
  · rw [ite_eq_left hsr]; intro h; split at h <;> exact absurd h (by decide)
  rw [ite_eq_right hsr]
  have hPre5 : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 tmpErr0 H2 ext0 envData td0 []
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest)) (Fst 0#64 rnm) m5 :=
    ⟨hPre3.1, hPre3.2.1, hPre3.2.2.1, hPre3.2.2.2.1, hPre3.2.2.2.2.1, hPre3.2.2.2.2.2.1,
     hPre3.2.2.2.2.2.2.1, hPre3.2.2.2.2.2.2.2.1, hPre3.2.2.2.2.2.2.2.2.1,
     hPre3.2.2.2.2.2.2.2.2.2.1, hPre3.2.2.2.2.2.2.2.2.2.2.1, hm5⟩
  let H5 := H2
  have hLe25 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd td0.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr rnm)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) H2 H5 := LkHeapLeOn.refl _ H2
  have hOrig5 := hOrig2
  have hLps5 := hLps2
  have hLh5 : LkLiveHeapInv rt H5 m5 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm5) hInv2'.1.2.2.2.2.2.1
  refine ⟨origTy, _, by dsimp only [Fst] at hm5
                        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm5
                        fperm hm5, ?_⟩
  refine v2Obs_call1_of_has hLoose (v2_expr_has_loose_bvars_spec hLh5 hOrig5 fun lb => ?_)
  dsimp only
  by_cases hlb : lb ≠ 0#32
  · rw [ite_eq_left hlb]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hlb]
  refine ⟨origTy, _, by dsimp only [Fst] at hm5
                        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm5
                        fperm hm5, ?_⟩
  refine v2Obs_call1_of_has hNoMf ⟨rt, H5, lkIt.type, hLh5, hOrig5, fun nf _ => ?_⟩
  dsimp only
  by_cases hnf : nf ≠ 0#32
  · rw [ite_eq_left hnf]; intro h; exact absurd h hnf
  rw [ite_eq_right hnf]
  refine ⟨origTy, _, by dsimp only [Fst] at hm5
                        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm5
                        fperm hm5,
    ⟨lparams, _, by dsimp only [Fst] at hm5
                    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm5
                    fperm hm5, ?_⟩⟩
  have hLe05Rk := zs1_le_trans_sub hLe02Rk hLe25 (fun _ h => h)
    (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
  have hOrigR5E : HeapReach H5 (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) origTy :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe05Rk (fun _ hq => TwoZoneReach.root hq)
        origTy hOrigR0)
  have hLpsR5E : HeapReach H5 (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) lparams :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe05Rk (fun _ hq => TwoZoneReach.root hq)
        lparams hLpsR0)
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun chk m8 => ∃ te8 H8 ext8 td8,
      v2IndTcPost st rt pool envRaw stRaw 1#64 0#64 chk te8 H5 H8 ext0 ext8 envData td8 []
        (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest)) (Fst 0#64 rnm) m8 ∧
      (chk = 0#64 → te8 ≠ 0#32))
    hChkS ⟨envRaw, stRaw, 1#64, 0#64, tmpErr0, H5, ext0, envData, td0, [],
      bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest), lkIt.type, lps, Fst 0#64 rnm,
      hPre5, hOrig5, hOrigR5E, hLps5, hLpsR5E,
      fun chk te8 H8 ext8 td8 m8 hP h0 _ => ⟨te8, H8, ext8, td8, hP, h0⟩⟩)
    fun chk m8 ⟨te8, H8, ext8, td8, hPost8, hchk0⟩ => ?_
  have hPre8 := v2Obs_tcPost_to_tcPre hPre0.1 hPre0.2.1 hPre0.2.2.1 hPost8
  by_cases hchk : chk = 0#64
  · rw [ite_eq_left hchk]
    have hm8 := hPre8.2.2.2.2.2.2.2.2.2.2.2
    exact ⟨te8, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm8; fperm hm8,
      fun h0 => absurd h0 (hchk0 hchk)⟩
  rw [ite_eq_right hchk]
  refine ⟨_, v2_pos_dec_extra_step hDec hchk hPre8 fun _ H9 m9 hLe89 hPre9 => ?_, fun _ _ h => h⟩
  have hLe59 : LkHeapLeOn (HeapReach H5 (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H5 H9 :=
    zs1_le_trans_sub hPost8.1.2 hLe89 (fun _ h => h)
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
  have hLps9 := liveLpsIn_mono_on hLe59 (heapClosed_reach H5 _) hLpsR5E hLps5
  have hLpsR9 : HeapReach H9 (rcSupp (bagAdd td8.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr
      1#64) (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) lparams :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H5 _) hLe59 (fun _ hq => TwoZoneReach.root hq)
        lparams hLpsR5E)
  have hm9 := hPre9.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨lparams, _, by dsimp only [Fst] at hm9
                         unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm9
                         fperm hm9, ?_⟩
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun lvls m10 => lvls = 0#64 ∨ ∃ H10,
      LkHeapLeOn (HeapReach H9 (rcSupp (bagAdd td8.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr
        1#64) (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) H9 H10 ∧
      v2HeapInv H10 (rcAdd1 (bagAdd td8.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
        (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) lvls) ∧
      LiveLevelsIn H10 lvls (lps.map LkLevel.param) ∧
      (LkTwoZoneExtInv rt H10 LkPersistMap.empty ext8 ⋆
       v2IndTcSliceMem st rt pool envRaw stRaw 1#64 0#64 te8 H9 ext8 envData td8
         (Fst 0#64 rnm)) m10)
    hLpsToL ⟨H9, ext8, _, lps, _, hPre9.2.2.2.2.2.2.2.2.1, hPre9.2.2.2.2.2.2.2.2.2.2.1,
      hLps9, hLpsR9, hm9, fun lvls H10 m10 hle hInv10 hLv10 hm10 => by
        by_cases hl0 : lvls = 0#64
        · exact Or.inl hl0
        · rw [ite_eq_right hl0] at hInv10; exact Or.inr ⟨H10, hle, hInv10, hLv10 hl0, hm10⟩⟩)
    fun lvls m10 hres => ?_
  by_cases hlvls0 : lvls = 0#64
  · rw [ite_eq_left hlvls0]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hlvls0]
  rcases hres with h0 | ⟨H10, hLe910, hInv10, hLvls10, hm10⟩
  · exact absurd h0 hlvls0
  refine ⟨0#64, _, by dsimp only [Fst] at hm10
                      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm10
                      fperm hm10, fun m11 hm11 => ?_⟩
  have hInv10' : v2HeapInv H10 (bagAdd td8.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) := by
    have hEq : bagAdd td8.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
        (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
          (bagAdd (v2BagOfOptPtr ngPfx) rest))))) =
        rcAdd1 (bagAdd td8.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
          (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) lvls := by
      funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, ite_eq_right hlvls0, bagSingle]
      by_cases hq : q = lvls <;> simp [hq] <;> omega
    exact hEq ▸ hInv10
  let FlvDom := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te8 ⋆
    sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
    cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
    sfNameGenMem (st + 192#64) ngPfx ngIdx0 ⋆ cell64 (st + 216#64) 0#64 ⋆
    array64 (st + 272#64) params0 ⋆ array64 (st + 2096#64) ta ⋆ cell64 (st + 40#64) lparams ⋆
    cell64 (st + 72#64) origTy ⋆ cell64 (st + 112#64) 0#64 ⋆ cell64 (st + 128#64) rnm ⋆
    cell (t := i32) (st + 136#64) isNz0 ⋆ cell64 (st + 208#64) 0#64 ⋆ Frest
  have hSp11 : v2ExtFramedSplit ext8 0#64 stRaw envRaw envData td8
      (v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 te8 (Fst lvls rnm)) :=
    v2Obs_extSplit_dom_eq hPre9.2.2.2.2.2.2.2.2.2.1 fun q mx hmx hq =>
      v2Obs_cell64_dom_eq (st + 96#64) 0#64 lvls (F := FlvDom) mx
        (by dsimp only [Fst, FlvDom] at hmx ⊢
            unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hmx; fperm hmx)
        fun mA hmA => hq mA (by dsimp only [Fst, FlvDom] at hmA ⊢
                                unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hmA)
  have hPre11 := zs1_tcPre_of_mkLoc hPre9
    (hLe910.anti fun _ => heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢
                                                              omega)
    .nil hInv10' hSp11
    (by dsimp only [Fst]; unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hm11)
  have hLe510 : LkHeapLeOn (HeapReach H5 (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H5 H10 :=
    zs1_le_trans_sub hLe59 hLe910 (fun _ h => h)
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
  have hOrig10 := liveExprIn_mono_on hLe510 (heapClosed_reach H5 _) hOrigR5E hOrig5
  have hOrigR10 : HeapReach H10 (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) origTy :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H5 _) hLe510 (fun _ hq => TwoZoneReach.root hq)
        origTy hOrigR5E)
  refine ⟨origTy, _, by fperm hm11, ?_⟩
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun cur0 m12 => ∃ te12 H12 ext12 td12,
      v2IndTcPost st rt pool envRaw stRaw 1#64 0#64 cur0 te12 H10 H12 ext8 ext12 envData td12 []
        (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
          (bagAdd (v2BagOfOptPtr ngPfx) rest))) (Fst lvls rnm) m12 ∧
      (cur0 = 0#64 → te12 ≠ 0#32) ∧
      (cur0 ≠ 0#64 → te12 = 0#32 ∧ cur0 = origTy ∧ LiveExprIn H12 cur0 lkIt.type))
    hWhnfEasy ⟨envRaw, stRaw, 1#64, 0#64, te8, H10, ext8, envData, td8, [], _, lkIt.type,
      Fst lvls rnm, hPre11, hOrig10, hPiSort, hOrigR10,
      fun cur0 te12 H12 ext12 td12 m12 hP h0 hNe => ⟨te12, H12, ext12, td12, hP, h0, hNe⟩⟩)
    fun cur0 m12 ⟨te12, H12, ext12, td12, hPost12, hc0', hcNe'⟩ => ?_
  have hPre12 := v2Obs_tcPost_to_tcPre hPre0.1 hPre0.2.1 hPre0.2.2.1 hPost12
  by_cases hcur0 : cur0 = 0#64
  · rw [ite_eq_left hcur0]
    have hm12 := hPre12.2.2.2.2.2.2.2.2.2.2.2
    exact ⟨te12, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm12; fperm hm12,
      fun h0 => absurd h0 (hc0' hcur0)⟩
  rw [ite_eq_right hcur0]
  obtain ⟨_, _, hCur0L⟩ := hcNe' hcur0
  have hLe512 : LkHeapLeOn (HeapReach H5 (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H5 H12 :=
    zs1_le_trans_sub hLe510 hPost12.1.2 (fun _ h => h)
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
  have hLe212 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H2 H12 :=
    zs1_le_trans_sub hLe25 hLe512 (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
  have hLe012Env : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))) H0 H12 :=
    zs1_le_trans_sub hLe02 hLe212 (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
  have hRkeep0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) lparams ∧
      HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indType ∧
      HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indName ∧
      HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) origTy ∧
      HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) ctors :=
    ⟨hLpsR0, hIndTR0, heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢
                                                           omega) hIndNmR0, hOrigR0, hCtorsR0⟩
  obtain ⟨hLps12, hIndT12, hIndNm12, hOrig12, hCtors12, hPfx12, hRk12⟩ :=
    zs1_lift_keep (hLe012Env.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega) hLps0 hIndT0 hIndNm0 hOrig0 hCtors0 hPfx0 hRkeep0
  have hAl12 := v2Obs_envTableAligned_of_leOn hEnv0
    (hLe012Env.anti fun _ => heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢
                                                                 omega)
    ((show bagAdd envData.bag (bagAdd td0.bag (bagAdd (v2BagOfOptPtr 1#64)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) =
        bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) from by funext q; simp only [bagAdd]; omega) ▸ hInv0)
    ((show bagAdd envData.bag (bagAdd td12.bag (bagAdd (v2BagOfOptPtr 1#64)
        (bagAdd (v2BagOfOptPtr cur0) (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) =
        bagAdd td12.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
        (bagAdd (v2BagOfOptPtr cur0) (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) from by funext q; simp only [bagAdd]; omega) ▸
      hPre12.2.2.2.2.2.2.2.2.1)
    (by unfold v2IndTcSliceMem at hm0; fperm hm0)
    (by have h := hPre12.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at h; fperm h) hAl0
  have hSlot12 := v2Obs_envSlotsMatch_mono hEnv0 hPre12.2.2.2.2.2.2.2.2.1.1.1
    (hLe012Env.anti fun _ => heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢
                                                                 omega) hSlot0
  have hPre12' : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 te12 H12 ext12 envData td12 []
      (bagAdd (v2BagOfOptPtr cur0)
        (if (0#32 : BitVec 32) ≠ 0#32 then bagAdd (v2BagOfOptPtr 0#64)
          (bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat params0)
            (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
              (bagAdd (v2BagOfOptPtr ngPfx) rest))))
         else bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat params0)
          (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
            (bagAdd (v2BagOfOptPtr ngPfx) rest))))) (Fst lvls rnm) m12 := by
    have hEq : bagAdd (v2BagOfOptPtr cur0) (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) =
        bagAdd (v2BagOfOptPtr cur0)
          (if (0#32 : BitVec 32) ≠ 0#32 then bagAdd (v2BagOfOptPtr 0#64)
            (bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat params0)
              (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
                (bagAdd (v2BagOfOptPtr ngPfx) rest))))
           else bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat params0)
            (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
              (bagAdd (v2BagOfOptPtr ngPfx) rest)))) := by
      funext q
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, BitVec.toNat_ofNat, Nat.reducePow,
        Nat.zero_mod, v2BagOfArrPrefix, bagAdd, bagEmpty]; omega
    exact hEq ▸ hPre12
  have hLc0 : lkIt.type.structLooseBVarRange = 0 := zs1_indType_looseBVarRange_zero hIndDom
  have hLoop := zs1_loop_walk deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hLpsNd hPiSort
    hst192 hst2352 hst2480 hnpLe (by omega) hncEq hncLe hIdxTot htaL hseenL haddL hidxL hminL
    (hnpEq ▸ hHook) hIndTr hrnm0 hlvls0 hMeta0 (params ++ indices)
    (ngIdx := ngIdx0) (lh := 1#64) (ln := 0#64) (cur := cur0) (i := 0#64) (nidx := 0#64)
    (sh := 0#64) (sn := 0#64) (hs := 0#32) (te := te12) (par := params0) (H := H12) (ext := ext12)
    (td := td12) (lctxN := []) (lctxNSav := []) (Δ := .empty) (curE := lkIt.type)
    (parFids := []) (idxFids := []) (parDomEs := []) (m := m12)
    ⟨Nat.zero_le _, Nat.zero_le _, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
     fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, hparL,
     by simp only [List.length_append]; omega, rfl, rfl, rfl, List.nodup_nil, rfl,
     ⟨hPiSort, hLc0⟩, hcur0,
     hCur0L, hIndTr, LiveLctxChainMemSafe.nil, (fun _ hk => by simp at hk),
     (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
     (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
     (fun _ h => nomatch h), hLps12, hIndT12, hIndNm12, hOrig12, hCtors12,
     hPfx12,
     liveNameIn_mono_on hLe212 (heapClosed_reach H2 _) (TwoZoneReach.root (by
       simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hrnm0, bagSingle, ↓reduceIte]; omega))
       hRn2,
     liveLevelsIn_mono_on hPost12.1.2 (heapClosed_reach H10 _) (TwoZoneReach.root (by
       simp only [bagAdd, v2BagOfOptPtr, ite_eq_right hlvls0, bagSingle, ↓reduceIte]; omega))
       hLvls10,
     hRk12, hAl12, hSlot12, hPre12'⟩
  exact ⟨(params ++ indices).length, zs1_postMono (fun r m1 h h0 =>
    ⟨params, indices, resLvl, vCtors, hParLen, hS1, h h0, hClean, hCMap, hPosAll, hCtorTr, hS3Of⟩)
    hLoop⟩

/-! ## 2. Public Stage-1 Walk (`v2All5ZeroHyp_stage1_walk`) -/

public section

/-- **Compiled Stage-1 Walk (`0` `V2IndObsTcFamily`, `0` `tdPfxNm ≠ lkKernelFreshName`!)**:
conjoins any caller `hQ0` on `lk_v2_ind_check_type(st)` with our direct compiled walk of
`v2IndCheckTypeSpec` starting from `v2All5ZeroHypSt0` + `v2All5ZeroHypIndDecl = true`, delivering
`v2Stage1CheckOk`, `v2All5ZeroHypSt1`, `v2ObsCtorFieldsClean`, `IsPosField`, constructor `TrExprS`,
and the Stage-3 pure-spec builder `hS3Of`! -/
theorem v2All5ZeroHyp_stage1_walk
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
    {rt pool envRaw st : BitVec 64} {lps : List LkName} {np : Nat} {lkIt : LkInductiveType}
    {m0 : Mem 64} {Q0 : Post [i32]}
    (hIndDom : v2All5ZeroHypIndDecl (.inductDecl lps np [lkIt] false) = true)
    (hFresh : EnvFreshAligned lkenv env) (hCl : env.Closed)
    (hSt0 : v2All5ZeroHypSt0 lkenv rt pool envRaw st lps np lkIt m0)
    (hQ0 : sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_check_type" [i64] [i32]
      (st, ()) m0 Q0 (fun _ _ _ _ => False)) :
    sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_check_type" [i64] [i32]
      (st, ()) m0
      (fun r m1 => Q0 r m1 ∧ (r.1 = 0#32 →
        ∃ (params indices : List VExpr) (resLvl : VLevel) (vCtors : List VInductCtor),
          params.length = np ∧
          v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl
            (v2Obs_okInd1 lps) ∧
          v2All5ZeroHypSt1 env lkenv rt pool envRaw st lps lkIt params indices resLvl m1 ∧
          v2ObsCtorFieldsClean lkenv lkIt = true ∧
          vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name) ∧
          (∀ vC ∈ vCtors, ∀ k (hk : k < vC.fields.length),
            (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
              resLvl false false).IsPosField k (vC.fields[k]'hk)) ∧
          (∀ (ci : Nat) (lkC : LkConstructor) (vC : VInductCtor),
            lkIt.ctors[ci]? = some lkC → vCtors[ci]? = some vC →
            let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
            let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl false false
            lkNameToVName lkC.name = vC.name ∧
            TrExprS (vd.addIndTypes env) lkenv lps .empty lkC.type (vd.ctorTypeExpr vIt vC)) ∧
          (∀ (isRecB isImpredB hasProjsB : Bool),
            (lkIt.ctors.map (fun c => lkNameToVName c.name)).Nodup →
            (∀ c ∈ lkIt.ctors,
              lkenv.find? c.name = none ∧ lkNameToVName c.name ≠ lkNameToVName lkIt.name ∧
              lkNameToVName c.name ≠ (lkNameToVName lkIt.name).mkRec) →
            (isRecB = false → ∀ c ∈ lkIt.ctors, ∀ dom, v2Obs_inForallDom c.type dom →
              v2Obs_lkExprHasOcc lkIt.name dom = false) →
            v2Stage3CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl
              vCtors (v2Obs_okInd1 lps) isRecB isImpredB false hasProjsB false)))
      (fun _ _ _ _ => False) := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hConj : v2ObsEnvConj Γc :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  have hnd := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  obtain ⟨_, _, _, _, _, hChkTyC, _, _⟩ :=
    v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro
  have hEnvC : Γc.Has "lk_env_contains" lkSfEnvContainsLocalSpec :=
    zs1_l1_to_canon deps api hL2Sub ro hL1Le hB128 (sfCanonΓL1_has_env_contains_local ro hnd)
  refine hConj hQ0 (hChkTyC (st, ()) m0 _ _ ?_)
  obtain ⟨hLpsNd, hPiSort, _, _, stRaw, lparams, nparams, indType, indName, origTy, ctors, nctors,
    ngPfx, ngIdx0, isNz0, isImp0, isK0, hasPrj0, hasEta0, hasLE0, isRec0, tmpErr0, params0, ta,
    seen0, added0, idx0, min0, H0, ext0, envData, td0, pfxNm, rest, F,
    hst192, hst2352, hst2480, hnpEq, hnpLe, hncEq, hncLe, hparL, htaL, hseenL, haddL, hidxL,
    hminL, hng0Le, hLps0, hLpsR0, hIndT0, hIndTR0, hIndNm0, hIndNmR0, hUpInd0, hOrig0, hOrigR0,
    hCtors0, hCtorsR0, hPfx0, hPre0, hAl0, hSlot0, hMeta0⟩ := hSt0
  let Frest := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
    cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
    cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
    cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
    v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
  let Fst (lvV rnV : BitVec 64) :=
    v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
      (v2CtExtraMem st lparams origTy lvV 0#64 rnV isNz0 0#64 Frest)
  have hm0 := hPre0.2.2.2.2.2.2.2.2.2.2.2
  have hInv0 := hPre0.2.2.2.2.2.2.2.2.1
  have hEnv0 := hPre0.2.2.2.1
  unfold v2IndCheckTypeSpec; dsimp only
  refine ⟨rt, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0,
    ⟨pool, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0,
      ⟨envRaw, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0,
        ⟨indName, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0,
          ?_⟩⟩⟩⟩
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun c0 m1 => m1 = m0 ∧ (c0 = 0#32 → lkenv.find? lkIt.name = none)) hEnvC
    (v2Obs_env_contains_aligned (pool := pool) hEnv0 (by unfold v2IndTcSliceMem at hm0; fperm hm0)
      hUpInd0 hAl0)) fun c0 m1 ⟨hm1Eq, hFr1Of⟩ => ?_
  cases hm1Eq
  by_cases hc0 : c0 ≠ 0#32
  · rw [ite_eq_left hc0]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hc0]
  have hIndAbs : lkenv.find? lkIt.name = none := hFr1Of (Classical.not_not.mp hc0)
  refine ⟨indName, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0,
    ?_⟩
  have hMkRecCall : v2Call1 Γc "lk_mk_rec_name" [i64, i64] i64 (rt, indName, ())
      (fun rnm m2 => rnm = 0#64 ∨
        (rnm ≠ 0#64 ∧ ∃ H1,
          LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd td0.bag (bagAdd envData.bag
            (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H0 H1 ∧
          v2HeapInv H1 (rcAdd1 (bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
            (bagAdd (v2BagOfOptPtr ngPfx) rest)))) rnm) ∧
          LiveNameIn H1 rnm (LkName.str lkIt.name "rec".toUTF8.toList) ∧
          (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆
           v2IndTcSliceMem st rt pool envRaw stRaw 1#64 0#64 tmpErr0 H0 ext0 envData td0
             (Fst 0#64 0#64)) m2)) m0 := by
    have hIndNmRAll : HeapReach H0 (rcSupp (bagAdd td0.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) indName :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hIndNmR0
    obtain ⟨P, hP, hK⟩ := sfCanonΓL1_has_v2Obs_mkRecName ro hnd hInv0
      hPre0.2.2.2.2.2.2.2.2.2.2.1 hIndNm0 hIndNmRAll hm0
    have hP' := zs1_l1_to_canon deps api hL2Sub ro hL1Le hB128
      (S := fun xs mx Qx _ => sfCanonΓL1 lkSfRtLiveMod ro "lk_mk_rec_name" [i64, i64] [i64]
        xs mx Qx (fun _ _ _ _ => False))
      (fun _ _ _ _ h => by
        unfold sfCanonΓL1 at h ⊢; generalize lkSfRtLiveMod.fns = fns at h ⊢
        exact foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ _ h)
      (rt, indName, ()) m0 P (fun _ _ _ _ => False) hP
    exact ⟨P, hP', fun r m2 hp => by
      by_cases hr0 : r.1 = 0#64
      · exact Or.inl hr0
      · obtain ⟨H1, hSub, hInv1, hRn1, hm2⟩ := hK r m2 hp hr0
        exact Or.inr ⟨hr0, H1, hSub.anti (fun _ _ => trivial), hInv1, hRn1, hm2⟩⟩
  refine v2Call1_mono hMkRecCall fun rnm m2 hres => ?_
  by_cases hrnm0 : rnm = 0#64
  · rw [ite_eq_left hrnm0]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hrnm0]
  rcases hres with h0 | ⟨_, H2, hLe02, hInv2, hRn2, hm2⟩
  · exact absurd h0 hrnm0
  refine ⟨0#64, _, by dsimp only [Fst] at hm2
                      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm2
                      fperm hm2, fun m3 hm3 => ?_⟩
  have hInv2' : v2HeapInv H2 (bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) := by
    have hEq : bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
        (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest)))) =
        rcAdd1 (bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))) rnm := by
      funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, ite_eq_right hrnm0, bagSingle]
      by_cases hq : q = rnm <;> simp [hq] <;> omega
    exact hEq ▸ hInv2
  let FrnDom := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) tmpErr0 ⋆
    sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
    cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
    sfNameGenMem (st + 192#64) ngPfx ngIdx0 ⋆ cell64 (st + 216#64) 0#64 ⋆
    array64 (st + 272#64) params0 ⋆ array64 (st + 2096#64) ta ⋆ cell64 (st + 40#64) lparams ⋆
    cell64 (st + 72#64) origTy ⋆ cell64 (st + 96#64) 0#64 ⋆ cell64 (st + 112#64) 0#64 ⋆
    cell (t := i32) (st + 136#64) isNz0 ⋆ cell64 (st + 208#64) 0#64 ⋆ Frest
  have hSp3 : v2ExtFramedSplit ext0 0#64 stRaw envRaw envData td0
      (v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 tmpErr0 (Fst 0#64 rnm)) :=
    v2Obs_extSplit_dom_eq hPre0.2.2.2.2.2.2.2.2.2.1 fun q mx hmx hq =>
      v2Obs_cell64_dom_eq (st + 128#64) 0#64 rnm (F := FrnDom) mx
        (by dsimp only [Fst, FrnDom] at hmx ⊢
            unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hmx; fperm hmx)
        fun mA hmA => hq mA (by dsimp only [Fst, FrnDom] at hmA ⊢
                                unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hmA)
  have hPre3 := zs1_tcPre_of_mkLoc hPre0
    (hLe02.anti fun _ => heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢
                                                             omega)
    .nil hInv2' hSp3
    (by dsimp only [Fst]; unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hm3)
  have hm3' := hPre3.2.2.2.2.2.2.2.2.2.2.2
  have hAl3 := v2Obs_envTableAligned_of_leOn hEnv0
    (hLe02.anti fun _ => heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢
                                                             omega)
    ((show bagAdd envData.bag (bagAdd td0.bag (bagAdd (v2BagOfOptPtr 1#64)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) =
        bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) from by funext q; simp only [bagAdd]; omega) ▸ hInv0)
    ((show bagAdd envData.bag (bagAdd td0.bag (bagAdd (v2BagOfOptPtr 1#64)
        (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest)))) =
        bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
        (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest)))) from by
          funext q; simp only [bagAdd]; omega) ▸ hInv2')
    (by unfold v2IndTcSliceMem at hm0; fperm hm0) (by unfold v2IndTcSliceMem at hm3'; fperm hm3')
    hAl0
  have hUpRn3 := v2Obs_upNameAt_of_twoZone hInv2' (by fperm hm3') hRn2 (TwoZoneReach.root (by
    simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hrnm0, bagSingle, ↓reduceIte]; omega))
  refine ⟨pool, _, by dsimp only [Fst] at hm3'
                      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm3'; fperm hm3',
    ⟨envRaw, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm3'; fperm hm3', ?_⟩⟩
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun c1 m4 => m4 = m3 ∧ (c1 = 0#32 → lkenv.find? (LkName.str lkIt.name "rec".toUTF8.toList)
      = none)) hEnvC
    (v2Obs_env_contains_aligned (pool := pool) hPre3.2.2.2.1
      (by unfold v2IndTcSliceMem at hm3'; fperm hm3') hUpRn3 hAl3))
    fun c1 m4 ⟨hm4Eq, hFr2Of⟩ => ?_
  cases hm4Eq
  by_cases hc1 : c1 ≠ 0#32
  · rw [ite_eq_left hc1]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hc1]
  have hRecAbs : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none := by
    rw [← lkMkRecName_eq_vNameMkRec]; exact hFr2Of (Classical.not_not.mp hc1)
  exact zs1_stage1_after_rec deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hIndDom hFresh hCl
    hLpsNd hPiSort hst192 hst2352 hst2480 hnpEq hnpLe hncEq hncLe hparL htaL hseenL haddL hidxL
    hminL hng0Le hrnm0 hLps0 hLpsR0 hIndT0 hIndTR0 hIndNm0 hIndNmR0 hOrig0 hOrigR0 hCtors0 hCtorsR0
    hPfx0 hIndAbs hRecAbs hLe02 hRn2 hPre0 hPre3 hAl0 hSlot0 hMeta0

end

#assert_std3 zs1_tcPre_of_mkLoc
#assert_std3 v2All5ZeroHyp_stage1_walk

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypIndS1
