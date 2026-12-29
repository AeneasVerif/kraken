/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargePos
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeMinorIh
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseStages
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseInd
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalClosePass5Rule
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs End-to-End Wire — Stage-3 Compiled `lk_v2_ind_check_positivity` Closure
  (`SingleFile/UnivV2IndObsWirePos`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`v2ObsWireCheckPositivitySpec`:**
   strengthened compiled Stage-3 `lk_v2_ind_check_positivity` spec requiring ONLY genuinely
   maintained pure-data invariants (`v2ObsEnvSlotsMatch`, `v2ObsLctxAllCdecl`,
   `v2ObsLctxFreshAt`, `v2ObsLctxNoDup`, `c2`/`c3`-only `v2ObsTcWhnfReady`,
   `v2ObsPiSpineInert lkenvTmp domE = true`, `domE.structLooseBVarRange = 0`) and returning BOTH
   `prc = 0#32 → vd0.IsPosField fi domV` AND all preserved pure-data invariants!
2. **`v2ObsWire_checkPositivity_of_canon` (`0` `hNonEasy`, `0` `hSync`, `0` `V2IndObsTcFamily`!):**
   constructively walks ALL `k ≤ 256` iterations of compiled `lk_v2_ind_check_positivity`
   (`v2IndPosLoop` + `v2IndPosTail`) directly on real compiled `sfV2IndCanonPreEnv L1Mod
   L2PlainMod semL2Plain ro` using `v2Obs_whnfInert_whnfReady_of_canon` +
   `v2Obs_mkLocalForExact_of_canon` + `v2Obs_hasOcc_walk` + `v2Obs_validApp_walk` +
   `v2Obs_isPosField_forallE` for ALL WHNF-normal inductives (`False`, `True`, `Bool`, `Nat`,
   `Option`, `Prod`, `List`, `Vec`, `Eq`, `W`, `Tree`).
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
    throwError "SingleFile.UnivV2IndObsWirePos leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWirePos

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open TypeChecker.EngineWpState
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open UnivTcFullCicBase (TcInferPreCastB TrExprCohSub lkExprLC LkExprLevelsBound)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivV2SoundStepLeafCloseDet (LkCoreObjsRo lkLiveHeapInvCore_iff_at
  lkLiveHeapInvCoreAt_split_mObj sameMem_ctor_eq sameMem_name_det sameMem_expr_det)
open UnivV2IndObsFinalCloseTcBridge (v2Obs_liveHeapInv_expr_det)
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec
open UnivTcCicEnvWpBase (liveCtor_sep VLCtx.FVarsNodup)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcCicUnifiedWpExprEq (lkExprEqvHeapSpec)
open UnivTcDefEqDeltaWpBase (liveExprIn_liveObjAtH)
open UnivTcDefEqStructWpBase (vLCtxFreshFVar trExprS_open_fvar lc_of_open_fvar)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeTcAdapters
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage3Base
open UnivV2IndObsStage3Pos UnivV2IndObsStage3Walk UnivV2IndObsStage3TeleBase
open UnivV2IndObsDischargePos
open UnivV2IndObsDischargePass5Base (v2Obs_p5_inst1_step v2Obs_p5_lctxFvarTy_push)
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe UnivV2IndObsCalleesCloseStages
open UnivV2SoundStepLeafCloseInd
open UnivV2IndObsFinalCloseBuildMinorHelpers
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnfCore
open UnivV2IndObsFieldBridgeWhnf2 UnivV2IndObsFieldBridgeC1 UnivV2IndObsFieldBridgeClean
open UnivV2IndObsFieldBridgeRecArg (v2Obs_canon_has_exprEqv)
open UnivV2IndObsFieldBridgeMinorIh
open UnivV2IndObsWireBase
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Strengthened Pure-Data Stage-3 Positivity Spec -/

public section

/-- Strengthened compiled `lk_v2_ind_check_positivity` spec requiring ONLY genuinely maintained
pure-data invariants (`v2ObsEnvSlotsMatch`, `v2ObsLctxAllCdecl`, `v2ObsLctxFreshAt`,
`v2ObsLctxNoDup`, `c2`/`c3`-only `v2ObsTcWhnfReady`, `v2ObsPiSpineInert lkenvTmp domE = true`,
`domE.structLooseBVarRange = 0`) and returning BOTH `prc = 0#32 → vd0.IsPosField fi domV` AND all
preserved pure-data invariants (`0` `hNonEasy`, `0` `hSync`, `0` `V2IndObsTcFamily`!). -/
@[expose] def v2ObsWireCheckPositivitySpec (env : Spec.VEnv) (lkenv : LkEnv)
    (lps : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
    (resLvl : VLevel) (isKB hasLEB : Bool) (rt pool : BitVec 64) : Spec [i64, i64] [i32] :=
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  let envInd := vd0.addIndTypes env
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  fun (st, dom, ()) m Q _ =>
    ∃ (envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx nindices : BitVec 64)
      (tmpErr : BitVec 32) (par ta lctxN : List (BitVec 64))
      (H : LkHeapMap) (ext : AllocMap) (envData : LkDecodeEnvData) (td : LkDecodeTcStateData)
      (rest : Bag) (parFids : List LkName) (pfxNm : LkName) (domE : LkExpr) (domV : VExpr)
      (Δ : VLCtx) (fi : Nat) (F : Mem 64 → Prop),
      lps.Nodup ∧ nparams.toNat = params.length ∧ nindices.toNat = indices.length ∧
      parFids.length = nparams.toNat ∧
      (lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
       lkNameToVName lkIt.name ≠ vNameChar ∧ lkNameToVName lkIt.name ≠ vNameListNil ∧
       lkNameToVName lkIt.name ≠ vNameListCons ∧ lkNameToVName lkIt.name ≠ vNameCharOfNat ∧
       lkNameToVName lkIt.name ≠ vNameStringOfList) ∧
      (∀ {Δ' sname idx e e' eTy projE projTy},
        TrExprS envInd lkenvTmp lps Δ' e e' → vd0.hasIndOcc e' = false →
        TrProj envInd lkenvTmp lps.length Δ'.toVCtx sname idx e' eTy projE projTy →
        vd0.hasIndOcc projE = false) ∧
      v2IndPosPre st rt pool envRaw stRaw lh ln tmpErr nparams indName indConst ngPfx ngIdx
        nindices par ta H ext envData td lctxN rest pfxNm lkIt.name
        (.const lkIt.name (lps.map LkLevel.param)) F m ∧
      (∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
        LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
        HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
          (par[j]'hjl)) ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        indName ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        indConst ∧
      LiveExprIn H dom domE ∧
      HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))) dom ∧
      domE.structLooseBVarRange = 0 ∧ v2ObsPiSpineInert lkenvTmp domE = true ∧
      TrExprS envInd lkenvTmp lps Δ domE domV ∧
      (∀ entry ∈ Δ.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False) ∧
      (∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
        Δ.lookupFVar (parFids[j]'hjf) = some (.bvar (fi + (nparams.toNat - 1 - j)))) ∧
      (∀ f ∈ parFids, ∃ tyE, v2ObsLctxFvarTy H lctxN f tyE) ∧
      (∀ entry ∈ Δ.entries, ∀ f, entry.1 = some f → ∃ tyE, v2ObsLctxFvarTy H lctxN f tyE) ∧
      v2ObsEnvSlotsMatch H envData lkenvTmp ∧
      v2ObsLctxAllCdecl H lctxN ∧
      v2ObsLctxFreshAt pfxNm ngIdx H lctxN ∧
      v2ObsLctxNoDup H lctxN ∧
      v2ObsTcWhnfReady H envRaw envData td ∧
      ∀ (prc : BitVec 32) (te' : BitVec 32) (ng' : BitVec 64) (ta' : List (BitVec 64))
        (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
        v2IndPosPost st rt pool envRaw stRaw lh ln te' nparams indName indConst ngPfx ngIdx ng'
          nindices par ta' H H' ext ext' envData td' lctxN rest F m' →
        ngIdx.toNat ≤ ng'.toNat →
        v2ObsEnvSlotsMatch H' envData lkenvTmp →
        v2ObsLctxAllCdecl H' lctxN →
        v2ObsLctxFreshAt pfxNm ng' H' lctxN →
        v2ObsLctxNoDup H' lctxN →
        v2ObsTcWhnfReady H' envRaw envData td' →
        (prc = 0#32 → vd0.IsPosField fi domV) →
        Q (prc, ()) m'

end

/-! ## 2. Private Cache-Ready `v2IndPosTail` & `v2IndPosLoop` Walkers -/

private theorem wp_lctx_lh_reach {H : LkHeapMap} {lctxN : List (BitVec 64)} {lh : BitVec 64}
    (hLctx : LiveLctxChainMemSafe H lctxN lh) (hne : lh ≠ 1#64) :
    HeapReach H (rcSupp (v2BagOfOptPtr lh)) lh := by
  cases hLctx with
  | nil => exact absurd rfl hne
  | cons _ hc _ _ =>
    exact TwoZoneReach.root (by
      simp only [rcSupp, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
      simp only [bagSingle, ↓reduceIte]; omega)

private def wpPosEndOk (rt pool st envRaw stRaw lh ngBase : BitVec 64)
    (ed : LkDecodeEnvData) (lctxSav : List (BitVec 64)) (pfxNm : LkName) (lkenvTmp : LkEnv)
    (m : Mem 64) : Prop :=
  ∃ (ngEnd : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (td : LkDecodeTcStateData)
    (R1 R2 R3 : Mem 64 → Prop),
    ngBase.toNat ≤ ngEnd.toNat ∧
    LkLiveHeapInv rt H m ∧
    sfSafeEnvInv (H, ext) envRaw ed ∧
    sfSafeTcInv (H, ext) stRaw envRaw td ∧
    LiveLctxChainMemSafe H lctxSav lh ∧
    (cell64 (st + 200#64) ngEnd ⋆ R1) m ∧
    (ed.mem (H, ext) envRaw ⋆ R2) m ∧
    (td.mem (H, ext) stRaw rt pool envRaw ⋆ R3) m ∧
    v2ObsEnvSlotsMatch H ed lkenvTmp ∧
    v2ObsLctxAllCdecl H lctxSav ∧
    v2ObsLctxFreshAt pfxNm ngEnd H lctxSav ∧
    v2ObsLctxNoDup H lctxSav ∧
    v2ObsTcWhnfReady H envRaw ed td

private theorem wp_mkLocalForExact_whnfReady_step {Γc : Env}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ng nindices piP : BitVec 64}
    {te : BitVec 32} {par ta lctxN : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {lkenv4 : LkEnv}
    {rest : Bag} {pfxNm unV : LkName} {domE bdE : LkExpr} {bi : LkBinderInfo}
    {F : Mem 64 → Prop} {K : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForExactSpec)
    (hst192 : st + 192#64 ≠ 0#64) (hngLt : ng.toNat < 0xFFFFFFFF)
    (hPfx : LiveNameIn H ngPfx pfxNm)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenv4) (hAllCd : v2ObsLctxAllCdecl H lctxN)
    (hFr : v2ObsLctxFreshAt pfxNm ng H lctxN) (hNd : v2ObsLctxNoDup H lctxN)
    (hRdy : v2ObsTcWhnfReady H envRaw ed td)
    (hPi : LiveExprIn H piP (.forallE unV domE bdE bi))
    (hPiR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag rest))) piP)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) rest)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta F) m)
    (hK : ∀ fv lh' ln' ng' H' lctxN' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H H' →
      (ng' = ng ∨ ng' = ng + 1#64) →
      v2ObsEnvSlotsMatch H' ed lkenv4 → v2ObsLctxAllCdecl H' lctxN' →
      v2ObsLctxFreshAt pfxNm ng' H' lctxN' → v2ObsLctxNoDup H' lctxN' →
      v2ObsTcWhnfReady H' envRaw ed td →
      (fv = 0#64 → lh' = lh ∧ lctxN' = lctxN) →
      (fv ≠ 0#64 → ng' = ng + 1#64 ∧ LiveExprIn H' fv (.fvar (.num pfxNm ng.toNat)) ∧
        lctxN' = lh' :: lctxN ∧ v2FvarInLctx H' lctxN' (.num pfxNm ng.toNat) ∧
        v2ObsLctxFvarTy H' lctxN' (.num pfxNm ng.toNat) domE ∧
        (∀ fid' ty', v2ObsLctxFvarTy H lctxN fid' ty' → fid' ≠ .num pfxNm ng.toNat)) →
      v2IndTcPre st rt pool envRaw stRaw lh' ln' te H' ext ed td lctxN'
        (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta F) m' →
      K fv m') :
    v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, piP, ()) K m := by
  let Rmk := bagAdd td.bag (bagAdd ed.bag rest)
  have hInvMk : v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rmk)) := by
    have hEq : bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rmk) =
        bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) rest))) := by funext q; simp only [Rmk, bagAdd]; omega
    exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
  let Frest := cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
    array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆ F ⋆
    td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw
  have hFrMk : LkExtFramed ext (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
      sfNameGenMem (st + 192#64) ngPfx ng ⋆ Frest) := fun q c hq mx hmx =>
    hPre.2.2.2.2.2.2.2.2.2.2.1 q c hq mx (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; dsimp only [Frest] at hmx; fperm hmx)
  have hmMk : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
      sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆ Frest) m := by
    have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; dsimp only [Frest]; fperm hm
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun fv m' => ∃ lh' ln' ng' H' lctxN',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rmk)))) H H' ∧
      (ng' = ng ∨ ng' = ng + 1#64) ∧ LiveLctxChainMemSafe H' lctxN' lh' ∧
      v2ObsLctxFreshAt pfxNm ng' H' lctxN' ∧ v2ObsLctxNoDup H' lctxN' ∧
      v2HeapInv H' (bagAdd (v2BagOfOptPtr fv)
        (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) Rmk))) ∧
      (fv = 0#64 → lh' = lh ∧ lctxN' = lctxN) ∧
      (fv ≠ 0#64 → ng' = ng + 1#64 ∧
        LiveExprIn H' fv (.fvar (.num pfxNm ng.toNat)) ∧ lctxN' = lh' :: lctxN ∧
        v2FvarInLctx H' lctxN' (.num pfxNm ng.toNat) ∧
        v2ObsLctxFvarTy H' lctxN' (.num pfxNm ng.toNat) domE ∧
        (∀ fid' ty', v2ObsLctxFvarTy H lctxN fid' ty' → fid' ≠ .num pfxNm ng.toNat)) ∧
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ cell64 st rt ⋆
        sfLocalCtxMem (st + 168#64) lh' ln' pool ⋆ sfNameGenMem (st + 192#64) ngPfx ng' ⋆
        Frest) m') hMkLoc
    ⟨rt, lh, ln, pool, ngPfx, ng, H, ext, Rmk, lctxN, pfxNm, unV, domE, bdE, bi, Frest,
     hPre.2.2.1, hst192, hngLt, hPre.2.2.2.2.2.2.2.1, hPfx, hFr, hNd, hPi, hPiR,
     hInvMk, hFrMk, hmMk,
     fun fv lh' ln' ng' H' lctxN' m' hle hng hLctx' hFr' hNd' hInv' h0f hne hm' =>
       ⟨lh', ln', ng', H', lctxN', hle, hng, hLctx', hFr', hNd', hInv', h0f, hne, hm'⟩⟩)
    fun fv m' ⟨lh', ln', ng', H', lctxN', hle, hng, hLctx', hFr', hNd', hInv', h0f, hne, hm'⟩ => ?_
  have hleAll : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H H' :=
    hle.anti fun q hq => heapReach_mono_roots
      (fun x hx => by simp only [Rmk, rcSupp, bagAdd] at hx ⊢; omega) hq
  have hInv1 : v2HeapInv H' (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) := by
    have hEq : bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr lh')
        (bagAdd (v2BagOfOptPtr ngPfx) Rmk)) =
        bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh')
          (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest)))) := by
      funext q; simp only [Rmk, bagAdd]; omega
    exact hEq ▸ hInv'
  have hEnv1 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hPre.2.2.2.1
    (lkDecodePreservesOn_of_heapLeOn (hleAll.anti fun q hq => heapReach_mono_roots
      (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq) (fun _ _ _ h => h)) hInv1.1.1
  have hTc1 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hPre.2.2.2.2.1
    (lkDecodePreservesOn_of_heapLeOn (hleAll.anti fun q hq => heapReach_mono_roots
      (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq) (fun _ _ _ h => h))
  have hAr1 := v2_pos_envRecArityOk_mono (R := bagEmpty) hPre.2.2.2.1 hPre.2.2.2.2.2.1 hInv1.1.1
    (hleAll.anti fun q hq => heapReach_mono_roots
      (fun x hx => by simp only [rcSupp, bagAdd, bagEmpty] at hx ⊢; omega) hq)
  have hSpl1 : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' te
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta F)) :=
    v2Obs_extSplit_dom_eq hPre.2.2.2.2.2.2.2.2.2.1 fun q mx hmx h0 =>
      v2Obs_cell64_dom_eq (st + 168#64) lh lh'
        (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
          cell64 (st + 176#64) ln' ⋆ cell64 (st + 184#64) pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
          v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta F) mx
        (by unfold v2IndTcOuterMem sfLocalCtxMem at hmx
            rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
              show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
              show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hmx; fperm hmx) fun mA hmA =>
      v2Obs_cell64_dom_eq (st + 176#64) ln ln'
        (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
          cell64 (st + 168#64) lh ⋆ cell64 (st + 184#64) pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
          v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta F) mA
        (by fperm hmA) fun mB hmB =>
      v2Obs_cell64_dom_eq (st + 200#64) ng ng'
        (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
          sfLocalCtxMem (st + 168#64) lh ln pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
          cell64 (st + 104#64) indConst ⋆ cell64 (st + 192#64) ngPfx ⋆
          cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
          array64 (st + 2096#64) ta ⋆ F) mB
        (by unfold v2IndPosExtraMem sfNameGenMem at hmB
            unfold sfLocalCtxMem
            rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
              show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
              show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]
            rw [BitVec.add_assoc st 192#64 8#64,
              show (192#64 : BitVec 64) + 8#64 = 200#64 by decide] at hmB; fperm hmB)
        fun mC hmC => h0 mC (by
          unfold v2IndTcOuterMem v2IndPosExtraMem sfNameGenMem
          rw [BitVec.add_assoc st 192#64 8#64,
            show (192#64 : BitVec 64) + 8#64 = 200#64 by decide]; fperm hmC)
  have hPre' : v2IndTcPre st rt pool envRaw stRaw lh' ln' te H' ext ed td lctxN'
      (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta F) m' :=
    ⟨hPre.1, hPre.2.1, hPre.2.2.1, hEnv1, hTc1, hAr1, hPre.2.2.2.2.2.2.1, hLctx', hInv1,
     hSpl1, fun q c hq mx hmx => v2ExtFramed_of_split (H := H') (rt := rt) (pool := pool)
       hSpl1 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
     by have h0 : (td.mem (H, ext) stRaw rt pool envRaw ⋆
          (ed.mem (H, ext) envRaw ⋆
           (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
            v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' te
              (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta F))))
                m' := by
          dsimp only [Frest] at hm'; unfold v2IndTcOuterMem v2IndPosExtraMem; fperm hm'
        have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H) (HB := H')) h0
        have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H) (HB := H'))
          (by fperm h1 : (ed.mem (H, ext) envRaw ⋆ _) m')
        unfold v2IndTcSliceMem; fperm h2⟩
  have hSlot' := v2Obs_envSlotsMatch_mono (R := bagAdd td.bag (bagAdd (v2BagOfOptPtr lh)
    (bagAdd (v2BagOfOptPtr ngPfx) rest))) hPre.2.2.2.1 hInv1.1.1
    (hleAll.anti fun q hq => heapReach_mono_roots
      (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq) hSlot
  have hLhR : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) lh := fun hne =>
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (wp_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 hne)
  have hAllCd' : v2ObsLctxAllCdecl H' lctxN' := by
    by_cases hfv0 : fv = 0#64
    · rw [(h0f hfv0).2]
      exact v2Obs_lctxAllCdecl_mono hleAll hPre.2.2.2.2.2.2.2.1 hLhR hAllCd
    · obtain ⟨_, _, hPush, _, hTy1, _⟩ := hne hfv0
      rw [hPush] at hTy1 ⊢
      exact v2Obs_lctxAllCdecl_of_fvarTy hTy1
        (fun ty' hOld =>
          have ⟨p, dp, np, ip, fp, up, tp, idx, un, bi, hp, hcP, hcD, hIdx, hFp, hUp, hTp⟩ := hOld
          have hFrOld := v2ObsLctxFreshAt_mono hleAll hInv1.1.1 hPre.2.2.2.2.2.2.2.1 hLhR
            (Nat.le_refl _) hFr
          Nat.lt_irrefl _ (hFrOld p hp dp np _ (.num pfxNm ng.toNat) hcP
            (Or.inl ⟨ip, fp, up, tp, idx, un, ty', bi, hcD, hIdx, hFp, hUp, hTp⟩) ng.toNat rfl))
        (v2Obs_lctxAllCdecl_mono hleAll hPre.2.2.2.2.2.2.2.1 hLhR hAllCd)
  have hRdy' := v2Obs_tcWhnfReady_mono hPre.2.2.2.2.1 hInv1.1.1 hleAll hRdy
  exact hK fv lh' ln' ng' H' lctxN' m' hleAll hng hSlot' hAllCd' hFr' hNd' hRdy' h0f hne hPre'

private theorem wp_posTail_inert_walk {Γc : Env}
    {st rt pool envRaw stRaw sh sn lh ln nparams indName indConst ngPfx ngBase ngIdx nindices
      cur steps : BitVec 64} {te rc : BitVec 32} {par ta lctxN lctxNSav : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {Rrest : Bag} {pfxNm : LkName} {lkenvTmp : LkEnv} {F : Mem 64 → Prop} {m : Mem 64} {P : Prop}
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hngGe : ngBase.toNat ≤ ngIdx.toNat)
    (hSav : LiveLctxChainMemSafe H lctxNSav sh) (hSub : ∀ p ∈ lctxNSav, p ∈ lctxN)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenvTmp) (hAllCd : v2ObsLctxAllCdecl H lctxN)
    (hFr : v2ObsLctxFreshAt pfxNm ngIdx H lctxN) (hNd : v2ObsLctxNoDup H lctxN)
    (hRdy : v2ObsTcWhnfReady H envRaw ed td)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rrest))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta F) m)
    (hOk : (steps.ult 256#64 = true ∧ rc = 0#32) → P) :
    v2IndPosTail Γc st rt sh sn
      (fun r m' => (r.1 = 0#32 → P) ∧
        wpPosEndOk rt pool st envRaw stRaw sh ngBase ed lctxNSav pfxNm lkenvTmp m')
      cur steps rc m := by
  let Fpos := v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta F
  let rc1 : BitVec 32 := if ¬ (steps.ult 256#64 = true) ∧ rc = 0#32 then 13#32 else rc
  have hRc1 : rc1 = 0#32 → P := fun h0 => by
    by_cases hc : ¬ (steps.ult 256#64 = true) ∧ rc = 0#32
    · simp only [rc1, hc] at h0; exact absurd h0 (by decide)
    · simp only [rc1, hc, ↓reduceIte] at h0
      exact hOk ⟨Classical.byContradiction fun hn => hc ⟨hn, h0⟩, h0⟩
  have hRestore : ∀ (H1 : LkHeapMap) (m1 : Mem 64),
      LiveLctxChainMemSafe H1 lctxNSav sh →
      v2ObsEnvSlotsMatch H1 ed lkenvTmp →
      v2ObsLctxAllCdecl H1 lctxNSav →
      v2ObsLctxFreshAt pfxNm ngIdx H1 lctxNSav →
      v2ObsLctxNoDup H1 lctxNSav →
      v2ObsTcWhnfReady H1 envRaw ed td →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H1 ext ed td lctxN
        (bagAdd (v2BagOfOptPtr sh) Rrest) Fpos m1 →
      v2Rd64 (st + 168#64) (fun oldH =>
        v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
          (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ())
            (fun _ m4 => (rc1 = 0#32 → P) ∧
              wpPosEndOk rt pool st envRaw stRaw sh ngBase ed lctxNSav pfxNm lkenvTmp
                m4)))) m1 := by
    intro H1 m1 hSav1 hSlot1 hCd1 hFr1 hNd1 hRdy1 hPre1
    obtain ⟨_, _, _, hEnv1, hTc1, _, _, hLc1, hInv1, hSp1, _, hm1⟩ := hPre1
    have hLhNe : lh ≠ 0#64 := (v2_pos_lctx_live_info hLc1).1
    have hm1Sp : (cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
         td.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H1, ext) envRaw ⋆
         cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
         cell64 (st + 184#64) pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ Fpos)) m1 := by
      unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm1
      rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
        show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
        show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm1
      fperm hm1
    refine ⟨lh, _, by fperm hm1Sp, ⟨lh, _, by fperm hm1Sp, fun m2 hm2 => ?_⟩⟩
    refine ⟨ln, _, by fperm hm2, fun m3 hm3 => ?_⟩
    have hInvD : v2HeapInv H1 (rcAdd1 (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr sh) Rrest))) lh) := by
      have hEq : rcAdd1 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh) Rrest))) lh =
          bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr sh) Rrest))) := by
        funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLhNe]
        simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv1
    have hDomLctx : ∀ q mx,
        v2IndTcOuterMem st rt pool envRaw stRaw sh sn te Fpos mx →
        (∀ m0, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te Fpos m0 → q ∈ m0) → q ∈ mx :=
      fun q mx hmx h0 =>
        v2Obs_cell64_dom_eq (st + 168#64) lh sh
          (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
            cell64 (st + 176#64) sn ⋆ cell64 (st + 184#64) pool ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ Fpos) mx
          (by unfold v2IndTcOuterMem sfLocalCtxMem at hmx
              rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hmx; fperm hmx)
          fun mA hmA =>
          v2Obs_cell64_dom_eq (st + 176#64) ln sn
            (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
              cell64 (st + 168#64) lh ⋆ cell64 (st + 184#64) pool ⋆
              sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ Fpos) mA
            (by fperm hmA) fun mB hmB => h0 mB (by
              unfold v2IndTcOuterMem sfLocalCtxMem
              rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]; fperm hmB)
    have hSp3 := v2Obs_extSplit_dom_eq hSp1 hDomLctx
    have hFr3 : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw sh sn te H1 ext ed
        td Fpos) := fun q c hq mx hmx =>
      v2ExtFramed_of_split (H := H1) (rt := rt) (pool := pool) hSp3 q c hq mx
        (by unfold v2IndTcSliceMem at hmx; fperm hmx)
    have hm3Tz : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw sh sn te H1 ext ed td Fpos) m3 := by
      unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem
      rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
        show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
        show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]; fperm hm3
    refine ⟨_, hDec (rt, lh, ()) m3 _ _ (v2HeapInv_dec hFr3 hInvD hm3Tz
      fun _ H4 m4 hle14 _ hInv4 hm4 => ?_), fun _ _ h => h⟩
    have hShR1 : sh ≠ 1#64 → HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr sh) Rrest)))) sh := fun hne =>
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (wp_lctx_lh_reach hSav1 hne)
    have hSav4 : LiveLctxChainMemSafe H4 lctxNSav sh := by
      cases hSav1 with
      | nil => exact .nil
      | cons hnin hc hent hrest =>
        exact liveLctxChainMemSafe_mono_on hle14 (heapClosed_reach H1 _)
          (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
            simp only [bagSingle, ↓reduceIte]; omega)) (.cons hnin hc hent hrest)
    have hEnv4 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv1
      (lkDecodePreservesOn_of_heapLeOn (hle14.anti fun q hq => heapReach_mono_roots
        (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq) (fun _ _ _ h => h))
      hInv4.1.1
    have hTc4 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc1
      (lkDecodePreservesOn_of_heapLeOn (hle14.anti fun q hq => heapReach_mono_roots
        (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq) (fun _ _ _ h => h))
    have hSlot4 := v2Obs_envSlotsMatch_mono (R := bagAdd td.bag (bagAdd (v2BagOfOptPtr sh) Rrest))
      hEnv1 hInv4.1.1 (hle14.anti fun q hq => heapReach_mono_roots
        (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq) hSlot1
    have hCd4 := v2Obs_lctxAllCdecl_mono hle14 hSav1 hShR1 hCd1
    have hFr4 := v2ObsLctxFreshAt_mono hle14 hInv4.1.1 hSav1 hShR1 (Nat.le_refl _) hFr1
    have hNd4 := v2ObsLctxNoDup_mono hle14 hInv4.1.1 hSav1 hShR1 hNd1
    have hRdy4 := v2Obs_tcWhnfReady_mono (R := bagAdd (v2BagOfOptPtr sh) Rrest) hTc1 hInv4.1.1
      hle14 hRdy1
    have hNgCell : ∃ R1, (cell64 (st + 200#64) ngIdx ⋆ R1) m4 := by
      unfold v2IndTcSliceMem v2IndTcOuterMem Fpos v2IndPosExtraMem sfNameGenMem at hm4
      rw [BitVec.add_assoc st 192#64 8#64, show (192#64 : BitVec 64) + 8#64 = 200#64 by decide]
        at hm4
      exact ⟨_, by fperm hm4⟩
    have hEdMem : ∃ R2, (ed.mem (H4, ext) envRaw ⋆ R2) m4 :=
      ⟨_, sep_mono (fun _ => v2_pos_env_mem_mono (HA := H1) (HB := H4))
        (by unfold v2IndTcSliceMem at hm4; fperm hm4)⟩
    have hTdMem : ∃ R3, (td.mem (H4, ext) stRaw rt pool envRaw ⋆ R3) m4 :=
      ⟨_, sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H1) (HB := H4))
        (by unfold v2IndTcSliceMem at hm4; fperm hm4)⟩
    obtain ⟨R1, hR1⟩ := hNgCell
    obtain ⟨R2, hR2⟩ := hEdMem
    obtain ⟨R3, hR3⟩ := hTdMem
    exact ⟨hRc1, ngIdx, H4, ext, td, R1, R2, R3, hngGe,
      lkTwoZoneExt_to_liveHeapInv (by fperm hm4) hInv4.1.2.2.2.2.2.1, hEnv4, hTc4, hSav4,
      hR1, hR2, hR3, hSlot4, hCd4, hFr4, hNd4, hRdy4⟩
  have hSubCd : v2ObsLctxAllCdecl H lctxNSav := fun p hp => hAllCd p (hSub p hp)
  have hSubFr : v2ObsLctxFreshAt pfxNm ngIdx H lctxNSav := fun p hp => hFr p (hSub p hp)
  have hSubNd : v2ObsLctxNoDup H lctxNSav :=
    fun p1 hp1 p2 hp2 => hNd p1 (hSub p1 hp1) p2 (hSub p2 hp2)
  unfold v2IndPosTail
  by_cases hc0 : cur ≠ 0#64
  · rw [ite_eq_left hc0]
    refine ⟨_, v2_pos_dec_extra_step hDec hc0 hPre fun _ H1 m1 hle hPre1 => ?_, fun _ _ h => h⟩
    have hShR : sh ≠ 1#64 → HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr sh) Rrest))))) sh := fun hne =>
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (wp_lctx_lh_reach hSav hne)
    have hSav1 : LiveLctxChainMemSafe H1 lctxNSav sh := by
      cases hSav with
      | nil => exact .nil
      | cons hnin hc hent hrest =>
        exact liveLctxChainMemSafe_mono_on hle (heapClosed_reach H _)
          (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
            simp only [bagSingle, ↓reduceIte]; omega)) (.cons hnin hc hent hrest)
    have hleSav : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr sh) Rrest))))) H H1 :=
      hle.anti fun q hq => heapReach_mono_roots
        (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq
    exact hRestore H1 m1 hSav1
      (v2Obs_envSlotsMatch_mono (R := bagAdd td.bag (bagAdd (v2BagOfOptPtr sh) Rrest))
        hPre.2.2.2.1 hPre1.2.2.2.2.2.2.2.2.1.1.1 (hleSav.anti fun q hq =>
          heapReach_mono_roots (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq) hSlot)
      (v2Obs_lctxAllCdecl_mono hle hSav hShR hSubCd)
      (v2ObsLctxFreshAt_mono hle hPre1.2.2.2.2.2.2.2.2.1.1.1 hSav hShR (Nat.le_refl _) hSubFr)
      (v2ObsLctxNoDup_mono hle hPre1.2.2.2.2.2.2.2.2.1.1.1 hSav hShR hSubNd)
      (v2Obs_tcWhnfReady_mono hPre.2.2.2.2.1 hPre1.2.2.2.2.2.2.2.2.1.1.1 hleSav hRdy)
      hPre1
  · rw [ite_eq_right hc0]
    have hcEq : cur = 0#64 := Classical.not_not.mp hc0; subst hcEq
    have hBagEq : bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr sh) Rrest) =
        bagAdd (v2BagOfOptPtr sh) Rrest := by
      funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
    exact hRestore H m hSav hSlot hSubCd hSubFr hSubNd hRdy (hBagEq ▸ hPre)

private theorem wp_posLoop_mono {Γc : Env} {st rt sh sn : BitVec 64} :
    ∀ (n : Nat) (Q1 Q2 : Post [i32]) (c0 s0 : BitVec 64) (r0 : BitVec 32) (mx : Mem 64),
      (∀ r my, Q1 r my → Q2 r my) →
      v2IndPosLoop Γc st rt (v2IndPosTail Γc st rt sh sn Q1) n c0 s0 r0 mx →
      v2IndPosLoop Γc st rt (v2IndPosTail Γc st rt sh sn Q2) n c0 s0 r0 mx := by
  have hTailMono : ∀ (Q1 Q2 : Post [i32]) (c0 s0 : BitVec 64) (r0 : BitVec 32) (mx : Mem 64),
      (∀ r my, Q1 r my → Q2 r my) →
      v2IndPosTail Γc st rt sh sn Q1 c0 s0 r0 mx →
      v2IndPosTail Γc st rt sh sn Q2 c0 s0 r0 mx := fun Q1 Q2 c0 s0 r0 mx imp ht => by
    unfold v2IndPosTail at ht ⊢; dsimp only at ht ⊢
    let rc1 : BitVec 32 := if ¬ (s0.ult 256#64 = true) ∧ r0 = 0#32 then 13#32 else r0
    have hR : ∀ my,
        v2Rd64 (st + 168#64) (fun oldH =>
          v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
            (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => Q1 (rc1, ()))))) my →
        v2Rd64 (st + 168#64) (fun oldH =>
          v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
            (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => Q2 (rc1, ()))))) my :=
      fun my h => v2Rd64_mono h fun _ _ h => v2Wr64_mono h fun _ h =>
        v2Wr64_mono h fun _ h => v2Call_mono h fun _ _ hq => imp _ _ hq
    exact v2Obs_if_mono ht (fun _ h => v2Call_mono h fun _ _ h => hR _ h) fun _ h => hR _ h
  intro n; induction n with
  | zero =>
    intro Q1 Q2 c0 s0 r0 mx imp ⟨h1, h2⟩
    exact ⟨h1, hTailMono Q1 Q2 c0 s0 r0 mx imp h2⟩
  | succ n ihn =>
    intro Q1 Q2 c0 s0 r0 mx imp hl
    unfold v2IndPosLoop at hl ⊢
    exact v2Obs_if_mono hl (fun _ h =>
      v2Call1_mono h fun _ _ h => v2Call_mono h fun _ _ h =>
      v2Obs_if_mono h (fun _ h => v2Rd32_mono h fun _ _ h =>
        hTailMono _ _ _ _ _ _ imp h) fun _ h =>
      v2Rd64_mono h fun _ _ h => v2Rd64_mono h fun _ _ h =>
      v2Call1_mono h fun _ _ h =>
      v2Obs_if_mono h (fun _ h => hTailMono _ _ _ _ _ _ imp h) fun _ h =>
      v2Obs_if_mono h (fun _ h => hTailMono _ _ _ _ _ _ imp h) fun _ h =>
      v2Call1_mono h fun _ _ h =>
      v2Obs_if_mono h (fun _ h =>
        v2Rd64_mono h fun _ _ h => v2Rd64_mono h fun _ _ h =>
        v2Call1_mono h fun _ _ h => v2Call1_mono h fun _ _ h =>
        v2Obs_if_mono h (fun _ h => hTailMono _ _ _ _ _ _ imp h) fun _ h =>
        v2Obs_if_mono h (fun _ h => hTailMono _ _ _ _ _ _ imp h) fun _ h =>
        v2Call1_mono h fun _ _ h =>
        v2Obs_if_mono h (fun _ h => hTailMono _ _ _ _ _ _ imp h) fun _ h =>
        v2Call1_mono h fun _ _ h => v2Call1_mono h fun _ _ h =>
        v2Call_mono h fun _ _ h => v2Call_mono h fun _ _ h =>
        v2Obs_if_mono h (fun _ h => hTailMono _ _ _ _ _ _ imp h) fun _ h =>
        ihn Q1 Q2 _ _ _ _ imp h)
      fun _ h => v2Call1_mono h fun _ _ h => hTailMono _ _ _ _ _ _ imp h)
      fun _ h => hTailMono Q1 Q2 c0 s0 r0 mx imp h

private theorem wp_posLoop_nonPi_inert
    {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envRaw stRaw sh sn lh ln nparams indName indConst ngPfx ngBase ngIdx nindices w
      steps : BitVec 64} {te1 : BitVec 32}
    {par ta lctxN lctxNSav : List (BitVec 64)} {H2 : LkHeapMap} {ext1 : AllocMap}
    {ed : LkDecodeEnvData} {td1 : LkDecodeTcStateData} {rest : Bag}
    {lps parFids : List LkName} {lkIt : LkInductiveType} {pfxNm : LkName}
    {params indices : List VExpr} {resLvl : VLevel} {isKB hasLEB : Bool}
    {Δ : VLCtx} {wE : LkExpr} {curV : VExpr} {curFi : Nat}
    {F : Mem 64 → Prop} {m3 : Mem 64} {Γc : Env}
    (hPosHelp : V2IndObsPosHelperCallees Γc)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hEqvH : Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec)
    (hNonLit : lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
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
    (hNd : lps.Nodup) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParLen : nparams.toNat = params.length) (hIdxLen : nindices.toNat = indices.length)
    (hparL : par.length = 16) (htaL : ta.length = 32) (hFidsL : parFids.length = nparams.toNat)
    (hAllLam : ∀ entry ∈ Δ.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False)
    (hParLu : ∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
      Δ.lookupFVar (parFids[j]'hjf) = some (.bvar (curFi + (nparams.toNat - 1 - j))))
    (hSav2 : LiveLctxChainMemSafe H2 lctxNSav sh) (hSub : ∀ p ∈ lctxNSav, p ∈ lctxN)
    (hSlot2 : v2ObsEnvSlotsMatch H2 ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩,
      false⟩)))
    (hCd2 : v2ObsLctxAllCdecl H2 lctxN)
    (hFr2 : v2ObsLctxFreshAt pfxNm ngIdx H2 lctxN) (hNd2 : v2ObsLctxNoDup H2 lctxN)
    (hRdy2 : v2ObsTcWhnfReady H2 envRaw ed td1)
    (hwL2 : LiveExprIn H2 w wE)
    (hwR2a : HeapReach H2 (rcSupp (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) w)
    (hIndNm2 : LiveNameIn H2 indName lkIt.name)
    (hIndNmR2a : HeapReach H2 (rcSupp (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) indName)
    (hIc2 : LiveExprIn H2 indConst (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR2 : HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indConst)
    (hParLive2 : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
      LiveExprIn H2 (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (par[j]'hjl))
    (hwTr :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps Δ wE curV)
    (hngGe : ngBase.toNat ≤ ngIdx.toNat)
    (hPre3 : v2IndTcPre st rt pool envRaw stRaw lh ln te1 H2 ext1 ed td1 lctxN
      (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta F) m3) :
    let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
    let vd0 : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt0], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
    v2Call1 Γc "lk_v2_ind_is_valid_app" [i64, i64, i64] i32 (st, w, 0#64, ())
      (fun vid => v2IndPosTail Γc st rt sh sn
        (fun r m' => (r.1 = 0#32 → vd0.IsPosField curFi curV) ∧
          wpPosEndOk rt pool st envRaw stRaw sh ngBase ed lctxNSav pfxNm lkenvTmp m')
        w steps (if vid = 2#32 then 15#32 else if vid = 0#32 then 13#32 else 0#32)) m3 := by
  dsimp only
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  let envInd := vd0.addIndTypes env
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, hInv2, b10, _, hm3⟩ := hPre3
  let Fva := td1.mem (H2, ext1) stRaw rt pool envRaw ⋆ ed.mem (H2, ext1) envRaw ⋆
    cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te1 ⋆
    sfLocalCtxMem (st + 168#64) lh ln pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F
  have hTaDomEq : ∀ (ta' : List (BitVec 64)), ta'.length = 32 →
      ∀ q mA, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te1
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta' F) mA →
      (∀ m0, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te1
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta F) m0 →
          q ∈ m0) → q ∈ mA := by
    intro ta' hta'L q mA hmA h0
    have hArrDom : ∀ (a : BitVec 64) (xs ys : List (BitVec 64)) (R : Mem 64 → Prop)
        (mx : Mem 64), xs.length = ys.length → (array64 a xs ⋆ R) mx →
        (∀ m0, (array64 a ys ⋆ R) m0 → q ∈ m0) → q ∈ mx := by
      intro a xs; induction xs generalizing a with
      | nil =>
        intro ys R mx hl hmx hy; cases ys with
        | nil => exact hy mx hmx
        | cons _ _ => simp at hl
      | cons x xs ihx =>
        intro ys R mx hl hmx hy; cases ys with
        | nil => simp at hl
        | cons y ys =>
          rw [array64_cons] at hmx
          exact v2Obs_cell64_dom_eq a y x (F := array64 (a + 8#64) xs ⋆ R) mx (by fperm hmx)
            fun m1 hm1 => ihx (a + 8#64) ys (cell64 a y ⋆ R) m1 (by simpa using hl)
              (by fperm hm1) fun m2 hm2 => hy m2 (by rw [array64_cons]; fperm hm2)
    exact hArrDom (st + 2096#64) ta' ta _ mA (by omega)
      (by unfold v2IndTcOuterMem v2IndPosExtraMem at hmA; fperm hmA)
      fun m0 hm0 => h0 m0 (by unfold v2IndTcOuterMem v2IndPosExtraMem; fperm hm0)
  have hFrVa : ∀ ta' : List (BitVec 64), ta'.length = 32 →
      LkExtFramed ext1 (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
        cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
        array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta' ⋆ Fva) :=
    fun ta' hta'L q c hq mx hmx =>
      v2ExtFramed_of_split (H := H2) (rt := rt) (pool := pool)
        (v2Obs_extSplit_dom_eq b10 (hTaDomEq ta' hta'L)) q c hq mx (by
          unfold v2IndTcOuterMem v2IndPosExtraMem; dsimp only [Fva] at hmx; fperm hmx)
  have hmVa : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1 ⋆ cell64 st rt ⋆
      cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
      cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
      cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
      array64 (st + 2096#64) ta ⋆ Fva) m3 := by
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm3; dsimp only [Fva]; fperm hm3
  refine v2Call1_mono (v2Obs_validApp_walk hPosHelp hEqvH hnpLe hniLe hparL htaL hFidsL
    hInv2 hwL2 hwR2a hIc2
    (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hIcR2)
    hIndNm2 hIndNmR2a
    (fun j hj hjl =>
      ⟨(hParLive2 j hj hjl (by omega)).1,
       heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
         (hParLive2 j hj hjl (by omega)).2⟩)
    hFrVa hmVa) fun vid m5 ⟨⟨ta5, hta5L, hm5⟩, hvidR, hvidOk⟩ => ?_
  have hPre5 : v2IndTcPre st rt pool envRaw stRaw lh ln te1 H2 ext1 ed td1 lctxN
      (bagAdd (v2BagOfOptPtr w) Rkeep)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta5 F) m5 :=
    ⟨b1, b2, b3, b4, b5, b6, b7, b8, hInv2, v2Obs_extSplit_dom_eq b10 (hTaDomEq ta5 hta5L),
     fun q c hq mx hmx => hFrVa ta5 hta5L q c hq mx (by
       unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hmx; dsimp only [Fva]; fperm hmx),
     by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; dsimp only [Fva] at hm5; fperm hm5⟩
  refine wp_posTail_inert_walk hDec hngGe hSav2 hSub hSlot2 hCd2 hFr2 hNd2 hRdy2 hPre5
    fun ⟨_, hrc0⟩ => ?_
  have hvid1 : vid = 1#32 := by
    rcases hvidR with rfl | rfl | rfl
    · simp at hrc0
    · rfl
    · simp at hrc0
  obtain ⟨idxEs, hIdxELen, hwEqApp, hIdxNoOcc⟩ := hvidOk hvid1
  have hwTrApp : TrExprS envInd lkenvTmp lps Δ
      (v2Obs_lkMkAppN (.const lkIt.name (lps.map LkLevel.param))
        (parFids.map LkExpr.fvar ++ idxEs)) curV := hwEqApp ▸ hwTr
  have ⟨idxVs, hIdxVLen, hwVEq, hIdxVTr⟩ :
      ∃ idxVs : List VExpr, idxVs.length = idxEs.length ∧
        curV = VExpr.apps (.const vIt0.name vd0.indLvls)
          (VExpr.bvars params.length curFi ++ idxVs) ∧
        ∀ j (h1 : j < idxEs.length) (h2 : j < idxVs.length),
          TrExprS envInd lkenvTmp lps Δ (idxEs[j]'h1) (idxVs[j]'h2) := by
    have hInv : ∀ (fn : LkExpr) (as : List LkExpr) (eV : VExpr),
        TrExprS envInd lkenvTmp lps Δ (v2Obs_lkMkAppN fn as) eV →
        ∃ fnV asV, asV.length = as.length ∧ eV = VExpr.apps fnV asV ∧
          TrExprS envInd lkenvTmp lps Δ fn fnV ∧
          ∀ j (h1 : j < as.length) (h2 : j < asV.length),
            TrExprS envInd lkenvTmp lps Δ (as[j]'h1) (asV[j]'h2) := by
      intro fn as; induction as generalizing fn with
      | nil => intro eV h; exact ⟨eV, [], rfl, rfl, h, fun _ h1 => nomatch h1⟩
      | cons a as iha =>
        intro eV h
        obtain ⟨faV, asV, hlen, heq, hfa, hall⟩ := iha (.app fn a) eV h
        cases hfa with
        | app hfn ha =>
          rename_i fnV aV
          refine ⟨fnV, aV :: asV, by simp [hlen], by simpa [VExpr.apps] using heq, hfn,
            fun j h1 h2 => ?_⟩
          cases j with
          | zero => exact ha
          | succ j' => exact hall j' (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
    obtain ⟨fnV, allVs, hAllL, heqV, hFnTr, hAllTr⟩ := hInv _ _ _ hwTrApp
    have hFnEq : fnV = .const vIt0.name vd0.indLvls := by
      cases hFnTr with
      | const hl =>
        rw [v2Obs_lkLevelsToVLevels_params hNd] at hl; injection hl with hlEq; rw [← hlEq]; rfl
    have hParLenAll : params.length ≤ allVs.length := by
      rw [hAllL, List.length_append, List.length_map, hFidsL, hParLen]; omega
    have hTakeEq : allVs.take params.length = VExpr.bvars params.length curFi := by
      apply List.ext_getElem (by rw [List.length_take, VExpr.bvars_length]; omega)
      intro j hj1 hj2
      have hjP : j < params.length := by rw [VExpr.bvars_length] at hj2; exact hj2
      have hTrJ := hAllTr j (by rw [List.length_append, List.length_map, hFidsL]; omega) (by omega)
      rw [List.getElem_append_left (by simp [hFidsL]; omega), List.getElem_map] at hTrJ
      cases hTrJ with
      | fvar hlu =>
        rw [hParLu j (by omega) (by omega)] at hlu; injection hlu with hbv
        rw [List.getElem_take, ← hbv]
        have hBvGet : ∀ (n off k : Nat) (hk : k < n),
            (VExpr.bvars n off)[k]'(by rw [VExpr.bvars_length]; exact hk) =
              .bvar (off + (n - 1 - k)) := by
          intro n; induction n with
          | zero => intro _ _ hk; exact absurd hk (Nat.not_lt_zero _)
          | succ n ihn =>
            intro off k hk; cases k with
            | zero => simp [VExpr.bvars]
            | succ k' =>
              simp only [VExpr.bvars, List.getElem_cons_succ,
                ihn off k' (Nat.lt_of_succ_lt_succ hk)]
              congr 1; omega
        rw [hBvGet params.length curFi j hjP, hParLen]
    refine ⟨allVs.drop params.length, by
      rw [List.length_drop, hAllL, List.length_append, List.length_map, hFidsL, hParLen]; omega,
      ?_, fun j h1 h2 => ?_⟩
    · rw [heqV, hFnEq, ← hTakeEq, List.take_append_drop]
    · have hTrJ := hAllTr (params.length + j)
        (by rw [List.length_append, List.length_map, hFidsL, hParLen]; omega)
        (by rw [hAllL, List.length_append, List.length_map, hFidsL, hParLen]; omega)
      rw [List.getElem_append_right (by rw [List.length_map, hFidsL, hParLen]; omega)] at hTrJ
      have hSub : params.length + j - (parFids.map LkExpr.fvar).length = j := by
        rw [List.length_map, hFidsL, hParLen]; omega
      simp only [hSub] at hTrJ; simpa [List.getElem_drop] using hTrJ
  have hIdxVNoOcc : ∀ idx ∈ idxVs, vd0.hasIndOcc idx = false := by
    intro idx hidx; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hidx
    have hjE : j < idxEs.length := by omega
    exact v2Obs_hasIndOcc_of_noOcc (decl := vd0) rfl hNonLit
      (fun htr hno hpr => hProjNoOcc htr hno hpr)
      (v2Obs_lctxNoIndOcc_of_allLam hAllLam) (hIdxVTr j hjE hj)
      (hIdxNoOcc (idxEs[j]'hjE) (List.getElem_mem hjE))
  rw [hwVEq]
  have hRec0 := v2Obs_isPosField_of_recTele (vd := vd0) (vIt := vIt0) (fi := curFi)
    (xs := []) (recIdxs := idxVs) rfl (fun _ h => nomatch h)
    (by dsimp only [vIt0]; omega) hIdxVNoOcc
  simpa [VExpr.foralls, VInductDecl.numParams, vd0] using hRec0

private theorem wp_posLoop_pi_inert {Γc : Env}
    {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envRaw stRaw sh sn lh ln nparams indName indConst ngPfx ngBase ngIdx nindices w
      steps : BitVec 64} {te1 : BitVec 32}
    {par ta lctxN lctxNSav : List (BitVec 64)} {H2 : LkHeapMap} {ext1 : AllocMap}
    {ed : LkDecodeEnvData} {td1 : LkDecodeTcStateData} {rest : Bag}
    {lps parFids : List LkName} {lkIt : LkInductiveType} {pfxNm un : LkName}
    {domW bdW : LkExpr} {bi : LkBinderInfo} {params indices : List VExpr}
    {resLvl : VLevel} {isKB hasLEB : Bool} {k curFi : Nat} {Δ : VLCtx} {domWV bdWV : VExpr}
    {F : Mem 64 → Prop} {m3 : Mem 64}
    (hPosHelp : V2IndObsPosHelperCallees Γc) (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForExactSpec)
    (hNonLit : lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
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
    (hst192 : st + 192#64 ≠ 0#64) (hSum : steps.toNat + (k + 1) = 256)
    (hngGe : ngBase.toNat ≤ ngIdx.toNat) (hngB : ngIdx.toNat + (k + 1) ≤ 0xFFFFFFFF)
    (htaL : ta.length = 32) (hw0b : w ≠ 0#64)
    (hwL2 : LiveExprIn H2 w (.forallE un domW bdW bi))
    (hwLc : (LkExpr.forallE un domW bdW bi).structLooseBVarRange = 0)
    (hwPi : v2ObsPiSpineInert (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩))
      (.forallE un domW bdW bi) = true)
    (hwR2a : HeapReach H2 (rcSupp (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) w)
    (hDomWTr :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps Δ domW domWV)
    (hBdWTr :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps
        (Δ.pushLam none domWV) bdW bdWV)
    (hAllLam : ∀ entry ∈ Δ.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False)
    (hParLu : ∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
      Δ.lookupFVar (parFids[j]'hjf) = some (.bvar (curFi + (nparams.toNat - 1 - j))))
    (hΔIn2 : ∀ entry ∈ Δ.entries, ∀ f, entry.1 = some f → ∃ tyE, v2ObsLctxFvarTy H2 lctxN f tyE)
    (hSav2 : LiveLctxChainMemSafe H2 lctxNSav sh) (hSub : ∀ p ∈ lctxNSav, p ∈ lctxN)
    (hSlot2 : v2ObsEnvSlotsMatch H2 ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩,
      false⟩)))
    (hCd2 : v2ObsLctxAllCdecl H2 lctxN)
    (hFr2 : v2ObsLctxFreshAt pfxNm ngIdx H2 lctxN) (hNd2 : v2ObsLctxNoDup H2 lctxN)
    (hRdy2 : v2ObsTcWhnfReady H2 envRaw ed td1)
    (hPfx2 : LiveNameIn H2 ngPfx pfxNm) (hIndNm2 : LiveNameIn H2 indName lkIt.name)
    (hIndNmR2 : HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indName)
    (hIndNmR2a : HeapReach H2 (rcSupp (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) indName)
    (hIc2 : LiveExprIn H2 indConst (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR2 : HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indConst)
    (hParLive2 : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
      LiveExprIn H2 (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (par[j]'hjl))
    (hPre3 : v2IndTcPre st rt pool envRaw stRaw lh ln te1 H2 ext1 ed td1 lctxN
      (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta F) m3)
    (ih : ∀ {lh' ln' ngIdx' cur' steps' : BitVec 64} {te' : BitVec 32}
      {ta' lctxN' : List (BitVec 64)} {H' : LkHeapMap} {ext' : AllocMap}
      {td' : LkDecodeTcStateData} {Δ' : VLCtx} {curE' : LkExpr} {curV' : VExpr}
      {curFi' : Nat} {m' : Mem 64},
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
      let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
      steps'.toNat + k = 256 → ngBase.toNat ≤ ngIdx'.toNat → ngIdx'.toNat + k ≤ 0xFFFFFFFF →
      ta'.length = 32 → cur' ≠ 0#64 →
      LiveExprIn H' cur' curE' → curE'.structLooseBVarRange = 0 →
      v2ObsPiSpineInert lkenvTmp curE' = true →
      TrExprS (vd0.addIndTypes env) lkenvTmp lps Δ' curE' curV' →
      (∀ entry ∈ Δ'.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False) →
      (∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
        Δ'.lookupFVar (parFids[j]'hjf) = some (.bvar (curFi' + (nparams.toNat - 1 - j)))) →
      (∀ entry ∈ Δ'.entries, ∀ f, entry.1 = some f → ∃ tyE, v2ObsLctxFvarTy H' lctxN' f tyE) →
      LiveLctxChainMemSafe H' lctxNSav sh → (∀ p ∈ lctxNSav, p ∈ lctxN') →
      v2ObsEnvSlotsMatch H' ed lkenvTmp → v2ObsLctxAllCdecl H' lctxN' →
      v2ObsLctxFreshAt pfxNm ngIdx' H' lctxN' → v2ObsLctxNoDup H' lctxN' →
      v2ObsTcWhnfReady H' envRaw ed td' →
      LiveNameIn H' ngPfx pfxNm → LiveNameIn H' indName lkIt.name →
      HeapReach H' (rcSupp Rkeep) indName →
      LiveExprIn H' indConst (.const lkIt.name (lps.map LkLevel.param)) →
      HeapReach H' (rcSupp Rkeep) indConst →
      (∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
        LiveExprIn H' (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
        HeapReach H' (rcSupp Rkeep) (par[j]'hjl)) →
      v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' ed td' lctxN'
        (bagAdd (v2BagOfOptPtr cur') Rkeep)
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx' nindices par ta' F) m' →
      v2IndPosLoop Γc st rt
        (v2IndPosTail Γc st rt sh sn
          (fun r m' => (r.1 = 0#32 → vd0.IsPosField curFi' curV') ∧
            wpPosEndOk rt pool st envRaw stRaw sh ngBase ed lctxNSav pfxNm lkenvTmp m'))
        k cur' steps' 0#32 m') :
    let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
    let vd0 : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt0], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
    let onDone := v2IndPosTail Γc st rt sh sn
      (fun r m' => (r.1 = 0#32 → vd0.IsPosField curFi (.forallE domWV bdWV)) ∧
        wpPosEndOk rt pool st envRaw stRaw sh ngBase ed lctxNSav pfxNm lkenvTmp m')
    v2Rd64 (st + 8#64) (fun pool2 =>
      v2Rd64 (st + 64#64) (fun inm2 =>
        v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (w, 1#32, ()) (fun dom m5 =>
          v2Call1 Γc "lk_v2_ind_has_occ" [i64, i64, i64, i64] i32 (rt, pool2, inm2, dom, ())
            (fun dho m6 =>
              if dho = 2#32 then onDone w steps 15#32 m6
              else if dho ≠ 0#32 then onDone w steps 13#32 m6
              else v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, w, ()) (fun loc m7 =>
                if loc = 0#64 then onDone w steps 15#32 m7
                else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (w, 2#32, ()) (fun bd m8 =>
                  v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, loc, ())
                    (fun nxt m9 =>
                      v2Call Γc "lk_dec" [i64, i64] [i32] (rt, loc, ()) (fun _ m10 =>
                        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, w, ()) (fun _ m11 =>
                          if nxt = 0#64 then onDone 0#64 steps 15#32 m11
                          else v2IndPosLoop Γc st rt onDone k nxt (steps + 1#64) 0#32 m11)
                        m10) m9) m8) m7) m6) m5))) m3 := by
  dsimp only
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let Rall2 := bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
    (bagAdd (v2BagOfOptPtr w) Rkeep)))
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, hInv2, b10, hFr2', hm3⟩ := hPre3
  have hLh3 := lkTwoZoneExt_to_liveHeapInv (by fperm hm3 :
    (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1 ⋆ _) m3) hInv2.1.2.2.2.2.2.1
  rcases hwL2 with ⟨unP, domP, bdP, hcPi, hUnL, hDomL2, hBdL2⟩
  have ⟨eDom, _, _, hGetDom⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi (k := 1) (by simp) (by simp)
  have ⟨eBd, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi (k := 2) (by simp) (by simp)
  refine ⟨pool, _,
    (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm3; fperm hm3),
    ⟨indName, _,
     (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm3; fperm hm3), ?_⟩⟩
  dsimp only
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun d mx => d = domP ∧ mx = m3) hGet
    (hGetDom (by decide) m3 hLh3 _ _ ⟨rfl, rfl⟩)) fun d mx ⟨hdEq, hmx⟩ => ?_
  cases hdEq; cases hmx
  have hDomR2a : HeapReach H2 (rcSupp Rall2) domP := TwoZoneReach.step hwR2a eDom
  refine v2Call1_mono (v2Obs_hasOcc_walk hPosHelp hInv2 hFr2' hIndNm2 hIndNmR2a hDomL2
    hDomR2a hm3) fun dho m6 ⟨hm6, _, hNoDom⟩ => ?_
  have hPre6 : v2IndTcPre st rt pool envRaw stRaw lh ln te1 H2 ext1 ed td1 lctxN
      (bagAdd (v2BagOfOptPtr w) Rkeep)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta F) m6 :=
    ⟨b1, b2, b3, b4, b5, b6, b7, b8, hInv2, b10, hFr2', hm6⟩
  by_cases hdho2 : dho = 2#32
  · rw [ite_eq_left hdho2]
    exact wp_posTail_inert_walk hDec hngGe hSav2 hSub hSlot2 hCd2 hFr2 hNd2 hRdy2 hPre6
      fun ⟨_, h0⟩ => absurd h0 (by decide)
  · rw [ite_eq_right hdho2]
    by_cases hdho0 : dho ≠ 0#32
    · rw [ite_eq_left hdho0]
      exact wp_posTail_inert_walk hDec hngGe hSav2 hSub hSlot2 hCd2 hFr2 hNd2 hRdy2 hPre6
        fun ⟨_, h0⟩ => absurd h0 (by decide)
    · rw [ite_eq_right hdho0]
      have hNoDomV : vd0.hasIndOcc domWV = false :=
        v2Obs_hasIndOcc_of_noOcc (decl := vd0) rfl hNonLit
          (fun htr hno hpr => hProjNoOcc htr hno hpr)
          (v2Obs_lctxNoIndOcc_of_allLam hAllLam) hDomWTr (hNoDom (Classical.not_not.mp hdho0))
      have hPre6Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ngPfx)
        (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr sh) rest)))
        (fun q => by simp only [Rkeep, bagAdd]; omega) hPre6
      have hwR6 : HeapReach H2 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
          (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr sh) rest))))) w :=
        TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, hw0b, ↓reduceIte, bagSingle]; omega)
      refine wp_mkLocalForExact_whnfReady_step hMkLoc hst192 (by omega) hPfx2 hSlot2 hCd2 hFr2 hNd2
        hRdy2 ⟨unP, domP, bdP, hcPi, hUnL, hDomL2, hBdL2⟩ hwR6 hPre6Sw
        fun loc lh7 ln7 ng7 H7 lctxN7 m7 hLe27 hng7 hSlot7 hCd7 hFr7 hNd7 hRdy7 hloc0f hlocNe
          hPre7 => ?_
      have hng7Ge : ngBase.toNat ≤ ng7.toNat := by
        rcases hng7 with rfl | rfl
        · exact hngGe
        · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
      have hLe27_k : LkHeapLeOn (HeapReach H2 (rcSupp Rkeep)) H2 H7 :=
        hLe27.anti fun q hq => heapReach_mono_roots
          (fun x hx => by simp only [Rkeep, rcSupp, bagAdd] at hx ⊢; omega) hq
      have hSav7 : LiveLctxChainMemSafe H7 lctxNSav sh := by
        cases hSav2 with
        | nil => exact .nil
        | cons hnin hc hent hrest =>
          exact liveLctxChainMemSafe_mono_on hLe27_k (heapClosed_reach H2 _)
            (TwoZoneReach.root (by
              simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
              simp only [bagSingle, ↓reduceIte]; omega)) (.cons hnin hc hent hrest)
      by_cases hloc0 : loc = 0#64
      · rw [ite_eq_left hloc0]
        have hPre7' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr w) Rkeep)
          (fun q => by
            subst hloc0; simp only [Rkeep, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega)
          hPre7
        exact wp_posTail_inert_walk hDec hng7Ge hSav7 (by rw [(hloc0f hloc0).2]; exact hSub)
          hSlot7 hCd7 hFr7 hNd7 hRdy7 hPre7' fun ⟨_, h0⟩ => absurd h0 (by decide)
      · rw [ite_eq_right hloc0]
        obtain ⟨hng7Eq, hLocL7, hPush7, _, hLocTy7, hFresh7⟩ := hlocNe hloc0
        let fidNew : LkName := .num pfxNm ngIdx.toNat
        have hSub7 : ∀ p ∈ lctxNSav, p ∈ lctxN7 := fun p hp =>
          hPush7 ▸ List.mem_cons_of_mem _ (hSub p hp)
        have hPre7Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr loc)
          (bagAdd (v2BagOfOptPtr w) Rkeep)) (fun q => by simp only [Rkeep, bagAdd]; omega) hPre7
        have hLh7 := lkTwoZoneExt_to_liveHeapInv (by fperm hPre7Sw.2.2.2.2.2.2.2.2.2.2.2)
          hPre7Sw.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
        have hcPi7 := lkTwoZoneCtor_monoOn hLe27.to_lkHeapMonoOn
          (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, hw0b, ↓reduceIte, bagSingle]; omega)) hcPi
        have ⟨eBd7, _, _, hGetBd7⟩ :=
          v2_ctor_obj_cell64 (rt := rt) hcPi7 (k := 2) (by simp) (by simp)
        refine v2Call1_mono (v2Obs_call1_of_has (k := fun b mx => b = bdP ∧ mx = m7) hGet
          (hGetBd7 (by decide) m7 hLh7 _ _ ⟨rfl, rfl⟩)) fun b mx ⟨hbEq, hmx⟩ => ?_
        cases hbEq; cases hmx
        have hBdL7 : LiveExprIn H7 bdP bdW :=
          liveExprIn_mono_on hLe27 (heapClosed_reach H2 _)
            (TwoZoneReach.step (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr, hw0b, ↓reduceIte, bagSingle]; omega)) eBd)
            hBdL2
        have hBdR7 : HeapReach H7 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
            (bagAdd (v2BagOfOptPtr lh7) (bagAdd (v2BagOfOptPtr loc)
              (bagAdd (v2BagOfOptPtr w) Rkeep)))))) bdP :=
          TwoZoneReach.step (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, hw0b, ↓reduceIte, bagSingle]; omega)) eBd7
        have hLocR7 : HeapReach H7 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
            (bagAdd (v2BagOfOptPtr lh7) (bagAdd (v2BagOfOptPtr loc)
              (bagAdd (v2BagOfOptPtr w) Rkeep)))))) loc :=
          TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, hloc0, ↓reduceIte, bagSingle]; omega)
        refine ⟨_, v2Obs_p5_inst1_step hInst hPre7Sw hBdL7 hBdR7 hLocL7 hLocR7
          (fun nxt H8 m8 hLe78 hNxtL8 hPre8 => ?_), fun _ _ h => h⟩
        have hPre8Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr loc)
          (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr nxt) Rkeep)))
          (fun q => by simp only [bagAdd]; omega) hPre8
        refine ⟨_, v2_pos_dec_extra_step hDec hloc0 hPre8Sw
          fun _ H9 m9 hLe89 hPre9 => ?_, fun _ _ h => h⟩
        refine ⟨_, v2_pos_dec_extra_step hDec hw0b hPre9
          fun _ H10 m10 hLe910 hPre10 => ?_, fun _ _ h => h⟩
        let R710 := bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh7) Rkeep))
        have hLe78' : LkHeapLeOn (HeapReach H7 (rcSupp R710)) H7 H8 :=
          hLe78.anti fun q hq => heapReach_mono_roots
            (fun x hx => by simp only [R710, rcSupp, bagAdd] at hx ⊢; omega) hq
        have hLe79' := LkHeapLeOn.trans hLe78' (hLe89.anti fun q hq =>
          heapReach_mono_roots (fun x hx => by simp only [R710, rcSupp, bagAdd] at hx ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H7 _) hLe78'
              (fun _ hx => TwoZoneReach.root hx) q hq))
        have hLe710' := LkHeapLeOn.trans hLe79' (hLe910.anti fun q hq =>
          heapReach_mono_roots (fun x hx => by simp only [R710, rcSupp, bagAdd] at hx ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H7 _) hLe79'
              (fun _ hx => TwoZoneReach.root hx) q hq))
        have hLe210_k : LkHeapLeOn (HeapReach H2 (rcSupp Rkeep)) H2 H10 :=
          LkHeapLeOn.trans hLe27_k (hLe710'.anti fun q hq =>
            heapReach_mono_roots (fun x hx => by
              simp only [R710, Rkeep, rcSupp, bagAdd] at hx ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe27_k
                (fun _ hx => TwoZoneReach.root hx) q hq))
        have hLh7R : lh7 ≠ 1#64 → HeapReach H7 (rcSupp R710) lh7 := fun hne =>
          heapReach_mono_roots (fun q hq => by simp only [R710, rcSupp, bagAdd] at hq ⊢; omega)
            (wp_lctx_lh_reach hPre7Sw.2.2.2.2.2.2.2.1 hne)
        have hSav10 : LiveLctxChainMemSafe H10 lctxNSav sh := by
          cases hSav7 with
          | nil => exact .nil
          | cons hnin hc hent hrest =>
            exact liveLctxChainMemSafe_mono_on hLe710' (heapClosed_reach H7 _)
              (TwoZoneReach.root (by
                simp only [R710, Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]
                rw [ite_eq_right hc.1]; simp only [bagSingle, ↓reduceIte]; omega))
              (.cons hnin hc hent hrest)
        have hSlot10 := v2Obs_envSlotsMatch_mono (R := bagAdd td1.bag
          (bagAdd (v2BagOfOptPtr lh7) Rkeep)) hPre7Sw.2.2.2.1 hPre10.2.2.2.2.2.2.2.2.1.1.1
          (hLe710'.anti fun q hq => heapReach_mono_roots (fun x hx => by
            simp only [R710, rcSupp, bagAdd] at hx ⊢; omega) hq) hSlot7
        have hCd10 := v2Obs_lctxAllCdecl_mono hLe710' hPre7Sw.2.2.2.2.2.2.2.1 hLh7R hCd7
        have hFr10 := v2ObsLctxFreshAt_mono hLe710' hPre10.2.2.2.2.2.2.2.2.1.1.1
          hPre7Sw.2.2.2.2.2.2.2.1 hLh7R (Nat.le_refl _) hFr7
        have hNd10 := v2ObsLctxNoDup_mono hLe710' hPre10.2.2.2.2.2.2.2.2.1.1.1
          hPre7Sw.2.2.2.2.2.2.2.1 hLh7R hNd7
        have hRdy10 := v2Obs_tcWhnfReady_mono hPre7Sw.2.2.2.2.1
          hPre10.2.2.2.2.2.2.2.2.1.1.1 hLe710' hRdy7
        by_cases hnxt0 : nxt = 0#64
        · rw [ite_eq_left hnxt0]
          exact wp_posTail_inert_walk hDec hng7Ge hSav10 hSub7 hSlot10 hCd10 hFr10 hNd10 hRdy10
            (hnxt0 ▸ hPre10) fun ⟨_, h0⟩ => absurd h0 (by decide)
        · rw [ite_eq_right hnxt0]
          have hNxtL9 : LiveExprIn H9 nxt (bdW.instantiatePure 0 [.fvar fidNew] false) :=
            liveExprIn_mono_on hLe89 (heapClosed_reach H8 _) (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr, hnxt0, ↓reduceIte, bagSingle]; omega))
              (hNxtL8 hnxt0)
          have hNxtL10 : LiveExprIn H10 nxt (bdW.instantiatePure 0 [.fvar fidNew] false) :=
            liveExprIn_mono_on hLe910 (heapClosed_reach H9 _) (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr, hnxt0, ↓reduceIte, bagSingle]
              omega)) hNxtL9
          have hFreshΔ : vLCtxFreshFVar Δ fidNew := by
            intro entry hent heq
            obtain ⟨tyE, hty⟩ := hΔIn2 entry hent fidNew heq
            exact hFresh7 fidNew tyE hty rfl
          have hBdBv : bdW.structLooseBVarRange ≤ 1 := by
            simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hwLc; omega
          have hSt1 : (steps + 1#64).toNat = steps.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hng7Nat : ng7.toNat = ngIdx.toNat + 1 := by
            rw [hng7Eq, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hSubLoop := ih (lh' := lh7) (ln' := ln7) (ngIdx' := ng7) (cur' := nxt)
            (steps' := steps + 1#64) (te' := te1) (ta' := ta) (lctxN' := lctxN7)
            (H' := H10) (ext' := ext1) (td' := td1) (Δ' := Δ.pushLam (some fidNew) domWV)
            (curE' := bdW.instantiatePure 0 [.fvar fidNew] false) (curV' := bdWV)
            (curFi' := curFi + 1) (m' := m10) (by omega) hng7Ge (by omega) htaL hnxt0 hNxtL10
            (Nat.le_zero.mp (lc_of_open_fvar (off := 0) hBdBv))
            (v2Obs_piSpineInert_inst1_fvar fidNew 0 hwPi)
            (trExprS_open_fvar hFreshΔ hBdBv hBdWTr)
            (fun entry he => by
              rcases List.mem_cons.mp he with rfl | he'
              · trivial
              · exact hAllLam entry he')
            (fun j hj hjf => by
              have hlu := hParLu j hj hjf
              have hne := v2Obs_fresh_ne_of_lookup hFreshΔ hlu
              have h1 := v2Obs_vLCtxLookupFVar_pushLam_ne (ty := domWV) hne hlu
              rwa [show curFi + (nparams.toNat - 1 - j) + 1 =
                curFi + 1 + (nparams.toNat - 1 - j) by omega] at h1)
            (fun entry hent f hf => by
              rcases List.mem_cons.mp hent with rfl | hent'
              · cases hf
                exact ⟨domW, v2ObsLctxFvarTy_mono hLe710' hPre7Sw.2.2.2.2.2.2.2.1 hLh7R hLocTy7⟩
              · obtain ⟨tyE, hty⟩ := hΔIn2 entry hent' f hf
                exact ⟨tyE, v2ObsLctxFvarTy_mono hLe710' hPre7Sw.2.2.2.2.2.2.2.1 hLh7R
                  (v2Obs_p5_lctxFvarTy_push hLe27 hPre6Sw.2.2.2.2.2.2.2.1
                    (fun hne => heapReach_mono_roots (fun q hq => by
                      simp only [rcSupp, bagAdd] at hq ⊢; omega)
                      (wp_lctx_lh_reach hPre6Sw.2.2.2.2.2.2.2.1 hne)) hPush7 hty)⟩)
            hSav10 hSub7 hSlot10 hCd10 hFr10 hNd10 hRdy10
            (liveNameIn_mono_on hLe210_k (heapClosed_reach H2 _) (TwoZoneReach.root (by
              have hne := v2_pos_liveName_ne_zero hPfx2
              simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr, hne, ↓reduceIte, bagSingle]
              omega)) hPfx2)
            (liveNameIn_mono_on hLe210_k (heapClosed_reach H2 _) hIndNmR2 hIndNm2)
            (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe210_k
              (fun _ hx => TwoZoneReach.root hx) indName hIndNmR2)
            (liveExprIn_mono_on hLe210_k (heapClosed_reach H2 _) hIcR2 hIc2)
            (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe210_k
              (fun _ hx => TwoZoneReach.root hx) indConst hIcR2)
            (fun j hj hjl hjf =>
              ⟨liveExprIn_mono_on hLe210_k (heapClosed_reach H2 _)
                 (hParLive2 j hj hjl hjf).2 (hParLive2 j hj hjl hjf).1,
               heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe210_k
                 (fun _ hx => TwoZoneReach.root hx) (par[j]'hjl) (hParLive2 j hj hjl hjf).2⟩)
            hPre10
          exact wp_posLoop_mono k _ _ nxt (steps + 1#64) 0#32 m10
            (fun r my ⟨hpos, hend⟩ =>
              ⟨fun h0 => v2Obs_isPosField_forallE hNoDomV (hpos h0), hend⟩) hSubLoop

private theorem wp_posLoop_inert_walk {Γc : Env}
    {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envRaw stRaw sh sn nparams indName indConst ngPfx ngBase nindices : BitVec 64}
    {par lctxNSav : List (BitVec 64)} {ed : LkDecodeEnvData} {rest : Bag}
    {lps parFids : List LkName} {lkIt : LkInductiveType} {pfxNm : LkName}
    {params indices : List VExpr} {resLvl : VLevel} {isKB hasLEB : Bool} {F : Mem 64 → Prop}
    (hPosHelp : V2IndObsPosHelperCallees Γc)
    (hTag : Γc.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hEqvH : Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec)
    (hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForExactSpec)
    (hWhnf : Γc.Has "lk_v2_ind_tc_whnf" (v2ObsWhnfInertC23Spec rt pool))
    (hNonLit : lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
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
    (hNd : lps.Nodup) (hst192 : st + 192#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParLen : nparams.toNat = params.length) (hIdxLen : nindices.toNat = indices.length)
    (hparL : par.length = 16) (hFidsL : parFids.length = nparams.toNat) :
    let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
    let vd0 : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt0], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    let envInd := vd0.addIndTypes env
    let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
    let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
    ∀ (k : Nat) {lh ln ngIdx cur steps : BitVec 64} {te : BitVec 32}
      {ta lctxN : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap} {td : LkDecodeTcStateData}
      {Δ : VLCtx} {curE : LkExpr} {curV : VExpr} {curFi : Nat} {m : Mem 64},
      steps.toNat + k = 256 → ngBase.toNat ≤ ngIdx.toNat → ngIdx.toNat + k ≤ 0xFFFFFFFF →
      ta.length = 32 → cur ≠ 0#64 →
      LiveExprIn H cur curE → curE.structLooseBVarRange = 0 →
      v2ObsPiSpineInert lkenvTmp curE = true →
      TrExprS envInd lkenvTmp lps Δ curE curV →
      (∀ entry ∈ Δ.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False) →
      (∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
        Δ.lookupFVar (parFids[j]'hjf) = some (.bvar (curFi + (nparams.toNat - 1 - j)))) →
      (∀ entry ∈ Δ.entries, ∀ f, entry.1 = some f → ∃ tyE, v2ObsLctxFvarTy H lctxN f tyE) →
      LiveLctxChainMemSafe H lctxNSav sh → (∀ p ∈ lctxNSav, p ∈ lctxN) →
      v2ObsEnvSlotsMatch H ed lkenvTmp → v2ObsLctxAllCdecl H lctxN →
      v2ObsLctxFreshAt pfxNm ngIdx H lctxN → v2ObsLctxNoDup H lctxN →
      v2ObsTcWhnfReady H envRaw ed td →
      LiveNameIn H ngPfx pfxNm → LiveNameIn H indName lkIt.name →
      HeapReach H (rcSupp Rkeep) indName →
      LiveExprIn H indConst (.const lkIt.name (lps.map LkLevel.param)) →
      HeapReach H (rcSupp Rkeep) indConst →
      (∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
        LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
        HeapReach H (rcSupp Rkeep) (par[j]'hjl)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
        (bagAdd (v2BagOfOptPtr cur) Rkeep)
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta F) m →
      v2IndPosLoop Γc st rt
        (v2IndPosTail Γc st rt sh sn
          (fun r m' => (r.1 = 0#32 → vd0.IsPosField curFi curV) ∧
            wpPosEndOk rt pool st envRaw stRaw sh ngBase ed lctxNSav pfxNm lkenvTmp m'))
        k cur steps 0#32 m := by
  dsimp only
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  let envInd := vd0.addIndTypes env
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  intro k; induction k with
  | zero =>
    intro lh ln ngIdx cur steps te ta lctxN H ext td Δ curE curV curFi m
      hSum hngGe _ _ _ _ _ _ _ _ _ _ hSav hSub hSlot hCd hFr hNdL hRdy _ _ _ _ _ _ hPre
    have hGe : ¬ (steps.ult 256#64 = true) := by simp [BitVec.ult]; omega
    exact ⟨hGe, wp_posTail_inert_walk hDec hngGe hSav hSub hSlot hCd hFr hNdL hRdy hPre
      fun ⟨hult, _⟩ => absurd hult hGe⟩
  | succ k ih =>
    intro lh ln ngIdx cur steps te ta lctxN H ext td Δ curE curV curFi m
      hSum hngGe hngB htaL hCurNe hCurL hCurLc hCurPi hCurTr hAllLam hParLu hΔInLctx
      hSav hSub hSlot hCd hFr hNdL hRdy hPfx hIndNm hIndNmR hIc hIcR hParLive hPre
    have hUlt : steps.ult 256#64 = true := by simp [BitVec.ult]; omega
    unfold v2IndPosLoop; rw [ite_eq_left hUlt]
    have hCurR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr cur) Rkeep)))) cur := TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
      simp only [bagSingle, ↓reduceIte]; omega)
    have hInert : v2ObsWhnfInert H ed curE := v2Obs_piSpineInert_to_whnfInert hSlot hCurPi hCurLc
    -- Step 1: `w := lk_v2_ind_tc_whnf(st, cur)` via `v2ObsWhnfInertC23Spec` (`0` `hNonEasy`!)
    refine v2Call1_mono (v2Obs_call1_of_has
      (k := fun w m1 => ∃ te1 H1 ext1 td1,
        v2IndTcPost st rt pool envRaw stRaw lh ln w te1 H H1 ext ext1 ed td1 lctxN
          (bagAdd (v2BagOfOptPtr cur) Rkeep)
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta F) m1 ∧
        v2ObsTcWhnfReady H1 envRaw ed td1 ∧
        (w = 0#64 → te1 ≠ 0#32) ∧
        (w ≠ 0#64 → te1 = 0#32 ∧ ∃ wE, LiveExprIn H1 w wE ∧ curE.eqv wE = true))
      hWhnf
      ⟨envRaw, stRaw, lh, ln, te, H, ext, ed, td, lctxN, bagAdd (v2BagOfOptPtr cur) Rkeep, curE,
       v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta F,
       hPre, hCurL, hInert, hCd, hRdy, hCurR,
       fun w te1 H1 ext1 td1 m1 hp hrdy1 h0 hne => ⟨te1, H1, ext1, td1, hp, hrdy1, h0, hne⟩⟩)
      fun w m1 ⟨te1, H1, ext1, td1, hPost1, hRdy1, hw0, hwNe⟩ => ?_
    have hPre1 := v2Obs_tcPost_to_tcPre hPre.1 hPre.2.1 hPre.2.2.1 hPost1
    have hLe01_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H1 :=
      hPost1.1.2.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
    -- Step 2: `lk_dec(rt, cur)`
    have hBag1 : bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr cur) Rkeep) =
        bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr w) Rkeep) := by
      funext q; simp only [bagAdd]; omega
    refine ⟨_, v2_pos_dec_extra_step hDec hCurNe (hBag1 ▸ hPre1)
      fun _ H2 m2 hLe12 hPre2 => ?_, fun _ _ h => h⟩
    have hLe02_eb : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        Rkeep)))) H H2 :=
      LkHeapLeOn.trans
        (hPost1.1.2.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
        (hLe12.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H _)
            (hPost1.1.2.anti fun p' hp' => heapReach_mono_roots
              (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp')
            (fun _ hq => TwoZoneReach.root hq) p hp))
    have hLe02_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H2 :=
      hLe02_eb.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
    have hLhR0 : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        Rkeep))) lh := fun hne =>
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (wp_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 hne)
    have hSav2 : LiveLctxChainMemSafe H2 lctxNSav sh := by
      cases hSav with
      | nil => exact .nil
      | cons hnin hc hent hrest =>
        exact liveLctxChainMemSafe_mono_on hLe02_k (heapClosed_reach H _)
          (TwoZoneReach.root (by
            simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
            simp only [bagSingle, ↓reduceIte]; omega)) (.cons hnin hc hent hrest)
    have hWf2 : LkHeapWf H2 := hPre2.2.2.2.2.2.2.2.2.1.1.1
    have hSlot2 := v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lh) Rkeep) hPre.2.2.2.1
      hWf2 hLe02_eb hSlot
    have hCd2 := v2Obs_lctxAllCdecl_mono hLe02_eb hPre.2.2.2.2.2.2.2.1 hLhR0 hCd
    have hFr2 := v2ObsLctxFreshAt_mono hLe02_eb hWf2 hPre.2.2.2.2.2.2.2.1
      hLhR0 (Nat.le_refl _) hFr
    have hNd2 := v2ObsLctxNoDup_mono hLe02_eb hWf2 hPre.2.2.2.2.2.2.2.1
      hLhR0 hNdL
    have hRdy2 := v2Obs_tcWhnfReady_mono
      (R := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr w) Rkeep))
      hPre1.2.2.2.2.1 hWf2
      (hLe12.anti fun q hq => heapReach_mono_roots
        (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq) hRdy1
    by_cases hw0b : w = 0#64
    · rw [ite_eq_left hw0b]
      have hteNe : te1 ≠ 0#32 := hw0 hw0b
      have hPre2_ := hPre2
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hm2⟩ := hPre2_
      refine ⟨te1, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm2; fperm hm2, ?_⟩
      exact wp_posTail_inert_walk hDec hngGe hSav2 hSub hSlot2 hCd2 hFr2 hNd2 hRdy2
        (hw0b ▸ hPre2) fun ⟨_, h0⟩ => absurd h0 hteNe
    · rw [ite_eq_right hw0b]
      obtain ⟨_, wE, hwL1, hEqv⟩ := hwNe hw0b
      have hwL2 : LiveExprIn H2 w wE :=
        liveExprIn_mono_on hLe12 (heapClosed_reach H1 _)
          (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hw0b]
            simp only [bagSingle, ↓reduceIte]; omega)) hwL1
      have hwTr : TrExprS envInd lkenvTmp lps Δ wE curV := v2Obs_eqv_trExprS hEqv hCurTr
      have hwLc : wE.structLooseBVarRange = 0 := (v2Obs_eqv_bvarRange hEqv).symm.trans hCurLc
      have hwPi : v2ObsPiSpineInert lkenvTmp wE = true := v2Obs_eqv_piSpineInert hEqv hCurPi
      have hIndNm2 : LiveNameIn H2 indName lkIt.name :=
        liveNameIn_mono_on hLe02_k (heapClosed_reach H _) hIndNmR hIndNm
      have hIndNmR2 : HeapReach H2 (rcSupp Rkeep) indName :=
        heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02_k
          (fun _ hq => TwoZoneReach.root hq) indName hIndNmR
      have hIc2 : LiveExprIn H2 indConst (.const lkIt.name (lps.map LkLevel.param)) :=
        liveExprIn_mono_on hLe02_k (heapClosed_reach H _) hIcR hIc
      have hIcR2 : HeapReach H2 (rcSupp Rkeep) indConst :=
        heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02_k
          (fun _ hq => TwoZoneReach.root hq) indConst hIcR
      have hPfx2 : LiveNameIn H2 ngPfx pfxNm :=
        liveNameIn_mono_on hLe02_k (heapClosed_reach H _) (TwoZoneReach.root (by
          have hne := v2_pos_liveName_ne_zero hPfx
          simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
          simp only [bagSingle, ↓reduceIte]; omega)) hPfx
      have hParLive2 : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length)
          (hjf : j < parFids.length),
          LiveExprIn H2 (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
          HeapReach H2 (rcSupp Rkeep) (par[j]'hjl) := fun j hj hjl hjf =>
        ⟨liveExprIn_mono_on hLe02_k (heapClosed_reach H _) (hParLive j hj hjl hjf).2
           (hParLive j hj hjl hjf).1,
         heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02_k
           (fun _ hq => TwoZoneReach.root hq) (par[j]'hjl) (hParLive j hj hjl hjf).2⟩
      have hΔIn2 : ∀ entry ∈ Δ.entries, ∀ f, entry.1 = some f →
          ∃ tyE, v2ObsLctxFvarTy H2 lctxN f tyE := fun entry hent f hf =>
        let ⟨tyE, hty⟩ := hΔInLctx entry hent f hf
        ⟨tyE, v2ObsLctxFvarTy_mono hLe02_eb hPre.2.2.2.2.2.2.2.1 hLhR0 hty⟩
      -- Step 3: `ho := lk_v2_ind_has_occ(rt, pool, indName, w)`
      have hPre2_ := hPre2
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, hInv2, b10, hFr2', hm2⟩ := hPre2_
      refine ⟨pool, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm2; fperm hm2,
        ⟨indName, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm2; fperm hm2,
         ?_⟩⟩
      dsimp only
      let Rall2 := bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr w) Rkeep)))
      have hIndNmR2a : HeapReach H2 (rcSupp Rall2) indName :=
        heapReach_mono_roots (fun q hq => by simp only [Rall2, rcSupp, bagAdd] at hq ⊢; omega)
          hIndNmR2
      have hwR2a : HeapReach H2 (rcSupp Rall2) w := TwoZoneReach.root (by
        simp only [Rall2, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hw0b]
        simp only [bagSingle, ↓reduceIte]; omega)
      refine v2Call1_mono (v2Obs_hasOcc_walk hPosHelp hInv2 hFr2' hIndNm2 hIndNmR2a hwL2 hwR2a hm2)
        fun ho m3 ⟨hm3, _, hNoW⟩ => ?_
      have hPre3 : v2IndTcPre st rt pool envRaw stRaw lh ln te1 H2 ext1 ed td1 lctxN
          (bagAdd (v2BagOfOptPtr w) Rkeep)
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta F) m3 :=
        ⟨b1, b2, b3, b4, b5, b6, b7, b8, hInv2, b10, hFr2', hm3⟩
      by_cases hho2 : ho = 2#32
      · rw [ite_eq_left hho2]
        exact wp_posTail_inert_walk hDec hngGe hSav2 hSub hSlot2 hCd2 hFr2 hNd2 hRdy2 hPre3
          fun ⟨_, h0⟩ => absurd h0 (by decide)
      · rw [ite_eq_right hho2]
        by_cases hho0 : ho = 0#32
        · rw [ite_eq_left hho0]
          have hNoOccW : vd0.hasIndOcc curV = false :=
            v2Obs_hasIndOcc_of_noOcc (decl := vd0) rfl hNonLit
              (fun htr hno hpr => hProjNoOcc htr hno hpr)
              (v2Obs_lctxNoIndOcc_of_allLam hAllLam) hwTr (hNoW hho0)
          exact wp_posTail_inert_walk hDec hngGe hSav2 hSub hSlot2 hCd2 hFr2 hNd2 hRdy2 hPre3
            fun _ => v2Obs_isPosField_of_noOcc hNoOccW
        · rw [ite_eq_right hho0]
          -- Step 4: `tag := lk_obj_tag(w)`
          obtain ⟨_, _, tg, _, _, hcW⟩ := v2Obs_liveExpr_ctor_s1 hwL2
          have hLh3 := lkTwoZoneExt_to_liveHeapInv (by fperm hm3 :
            (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1 ⋆ _) m3) hInv2.1.2.2.2.2.2.1
          obtain ⟨hdrW, _, htgW, _, _, hmHdrW⟩ := liveCtor_sep hLh3 hcW
          refine v2Call1_mono (v2Obs_call1_of_has
            (k := fun tag m4 => tag = BitVec.ofNat 32 tg ∧ m4 = m3) hTag
            (by dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcW.2.1]; decide)]
                refine ⟨hdrW, _, by fperm hmHdrW, ?_, rfl⟩
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htgW]))
            fun tag m4 ⟨htag, hm4⟩ => ?_
          cases htag; cases hm4
          by_cases htg7 : BitVec.ofNat 32 tg = 7#32
          · rw [ite_eq_left htg7]
            have htg7n : tg = 7 := by
              have hlt : tg < 256 := by rw [← htgW]; exact hdrW.tag.isLt
              have h1 := congrArg BitVec.toNat htg7
              simp [Nat.mod_eq_of_lt (by omega : tg < 2 ^ 32)] at h1; exact h1
            have ⟨un, domW, bdW, bi, hwEq⟩ : ∃ un domW bdW bi, wE = .forallE un domW bdW bi :=
              v2Obs_liveExprIn_tag7_s1 hwL2 (htg7n ▸ hcW)
            subst hwEq
            cases hwTr with
            | forallE hDomWTr hBdWTr =>
              exact wp_posLoop_pi_inert hPosHelp hGet hDec hInst hMkLoc hNonLit hProjNoOcc hst192
                hSum hngGe hngB htaL hw0b hwL2 hwLc hwPi hwR2a hDomWTr hBdWTr hAllLam hParLu
                hΔIn2 hSav2 hSub hSlot2 hCd2 hFr2 hNd2 hRdy2 hPfx2 hIndNm2 hIndNmR2 hIndNmR2a
                hIc2 hIcR2 hParLive2 hPre3 ih
          · rw [ite_eq_right htg7]
            exact wp_posLoop_nonPi_inert hPosHelp hDec hEqvH hNonLit hProjNoOcc hNd hnpLe hniLe
              hParLen hIdxLen hparL htaL hFidsL hAllLam hParLu hSav2 hSub hSlot2 hCd2 hFr2 hNd2
              hRdy2 hwL2 hwR2a hIndNm2 hIndNmR2a hIc2 hIcR2 hParLive2 hwTr hngGe hPre3

/-! ## 3. Master Stage-3 Positivity Closure on Real `sfV2IndCanonPreEnv` -/

public section

/-- **Stage-3 Compiled Positivity Closure (`v2ObsWire_checkPositivity_of_canon` — `0` `hNonEasy`,
`0` `hSync`, `0` `V2IndObsTcFamily`, `0` `HasTypeCastB`!):**
directly discharges compiled `lk_v2_ind_check_positivity` (`v2ObsWireCheckPositivitySpec`) on real
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` for ALL WHNF-normal inductives
(`v2ObsPiSpineInert lkenvTmp domE = true`), threading `v2ObsEnvSlotsMatch`, `v2ObsLctxAllCdecl`,
`v2ObsLctxFreshAt`, `v2ObsLctxNoDup`, and `c2`/`c3`-only `v2ObsTcWhnfReady` across all `k ≤ 256`
steps! -/
theorem v2ObsWire_checkPositivity_of_canon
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
    {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {isKB hasLEB : Bool} {rt pool : BitVec 64} :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_check_positivity"
      (v2ObsWireCheckPositivitySpec env lkenv lps lkIt params indices resLvl isKB hasLEB rt pool) :=
  by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hConj : v2ObsEnvConj Γc :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  have hPosHelp := v2Obs_posHelperCallees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hSafeAll := v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128
  have hSoundAll := v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro
  have hL12 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hPosSafe : Γc.Has "lk_v2_ind_check_positivity" (lkV2IndCheckPositivitySpec rt pool) :=
    hSafeAll.2.2.2.2.2.2.2.2.2.2.1
  have hPosSpec : Γc.Has "lk_v2_ind_check_positivity" (v2IndCheckPositivitySpec Γc) :=
    hSoundAll.2.2.2.2.1
  have hTag : Γc.Has "lk_obj_tag" lkObjTagSpec := hL12.1.2.2.2.1
  have hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec := hL12.1.2.2.2.2.1
  have hInc : Γc.Has "lk_inc" lkIncSpec := hL12.1.2.2.2.2.2.1
  have hDec : Γc.Has "lk_dec" lkDecExtCoreSpec := hL12.1.2.2.2.2.2.2.1
  have hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec :=
    hL12.2.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hEqvH : Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec :=
    v2Obs_canon_has_exprEqv deps api hL2Sub ro hL1Le hB128
  have hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForExactSpec :=
    v2Obs_mkLocalForExact_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  rintro ⟨st, dom, ⟨⟩⟩ m Q X
    ⟨envRaw, stRaw, lh, ln, nparams, indName, indConst, ngPfx, ngIdx, nindices, tmpErr, par, ta,
     lctxN, H, ext, ed, td, rest, parFids, pfxNm, domE, domV, Δ, fi, F,
     hNd, hParLen, hIdxLen, hFidsL, hNonLit, hProjNoOcc, hPosPre, hParFids, hIndNmRk, hIcRk,
     hDomL, hDomR, hDomLc, hDomPi, hDomTr, hAllLam, hParLu, _, hΔInLctx, hSlot, hCd, hFr, hNdL,
     hRdy, hQ⟩
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  have hWhnf : Γc.Has "lk_v2_ind_tc_whnf" (v2ObsWhnfInertC23Spec rt pool) :=
    v2Obs_whnfInert_whnfReady_of_canon deps api hL2Sub ro rt pool hL1Le hB128
  have hSafe : Γc "lk_v2_ind_check_positivity" [i64, i64] [i32] (st, dom, ()) m
      (fun r m' => ∃ te' ng' ta' H' ext' td',
        v2IndPosPost st rt pool envRaw stRaw lh ln te' nparams indName indConst ngPfx ngIdx ng'
          nindices par ta' H H' ext ext' ed td' lctxN rest F m')
      (fun _ _ _ _ => False) :=
    hPosSafe (st, dom, ()) m _ _
      ⟨envRaw, stRaw, lh, ln, tmpErr, nparams, indName, indConst, ngPfx, ngIdx, nindices,
       par, ta, H, ext, ed, td, lctxN, rest, pfxNm, lkIt.name,
       .const lkIt.name (lps.map LkLevel.param), domE, F, hPosPre, hDomL, hDomR,
       fun _ te' ng' ta' H' ext' td' m' hp => ⟨te', ng', ta', H', ext', td', hp⟩⟩
  have hSem : Γc "lk_v2_ind_check_positivity" [i64, i64] [i32] (st, dom, ()) m
      (fun r m' => (r.1 = 0#32 → vd0.IsPosField fi domV) ∧
        wpPosEndOk rt pool st envRaw stRaw lh ngIdx ed lctxN pfxNm lkenvTmp m')
      (fun _ _ _ _ => False) := by
    refine hPosSpec (st, dom, ()) m _ _ ?_
    obtain ⟨hst192, hngB, hnpLe, hniLe, hparL, htaL, hPfx, hIndNm, _, hIc, _, _, hPre⟩ := hPosPre
    have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
    have hLhInfo := v2_pos_lctx_live_info hPre.2.2.2.2.2.2.2.1
    have hDomNe : dom ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hDomL).1
    have hm0Ln : (cell64 (st + 176#64) ln ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
         ed.mem (H, ext) envRaw ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
         cell (t := i32) (st + 164#64) tmpErr ⋆ cell64 (st + 168#64) lh ⋆
         cell64 (st + 184#64) pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
         v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta F)) m := by
      unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm0
      rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
        show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
        show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm0
      fperm hm0
    dsimp only [v2IndCheckPositivitySpec]
    refine ⟨rt, _, by fperm hm0Ln, ⟨lh, _, by fperm hm0Ln, ⟨ln, _, hm0Ln, ?_⟩⟩⟩
    dsimp only
    refine ⟨_, v2_pos_inc_step hInc hLhInfo.1 hPre hLhInfo.2.1
      (Or.inr (Or.inr (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLhInfo.1]
        simp only [bagSingle, ↓reduceIte]; omega))))
      fun m1 hLe01 hPre1 => ?_, fun _ _ h => h⟩
    let H1 := H.incAtN lh 1
    have hDomL1 : LiveExprIn H1 dom domE :=
      liveExprIn_mono_on hLe01 (heapClosed_reach H _) hDomR hDomL
    have hDomR1 : HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) dom :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01
          (fun _ hq => TwoZoneReach.root hq) dom hDomR)
    refine ⟨_, v2_pos_inc_step hInc hDomNe hPre1 (liveExprIn_liveObjAtH hDomL1)
      (Or.inr (Or.inr hDomR1)) fun m2 hLe12 hPre2 => ?_, fun _ _ h => h⟩
    let H2 := H1.incAtN dom 1
    let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
    have hIncLe : ∀ (Hx : LkHeapMap) (px : BitVec 64), Hx ⊆_heap Hx.incAtN px 1 := by
      intro Hx px q o _ hq
      unfold LkHeapMap.incAtN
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
    have hSub02 : H ⊆_heap H2 := LkHeapLe.trans (hIncLe H lh) (hIncLe H1 dom)
    have hLe02 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag Rkeep)))) H H2 :=
      hSub02.to_on.anti fun _ _ => trivial
    have hLe02_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H2 :=
      hLe02.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
    have hLhR0 : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag Rkeep))) lh :=
      fun hne => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (wp_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 hne)
    have hSav2 : LiveLctxChainMemSafe H2 lctxN lh := by
      cases hPre.2.2.2.2.2.2.2.1 with
      | nil => exact .nil
      | cons hnin hc hent hrest =>
        exact liveLctxChainMemSafe_mono_on hLe02_k (heapClosed_reach H _)
          (TwoZoneReach.root (by
            simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
            simp only [bagSingle, ↓reduceIte]; omega)) (.cons hnin hc hent hrest)
    have hWf2 : LkHeapWf H2 := hPre2.2.2.2.2.2.2.2.2.1.1.1
    refine ⟨256, wp_posLoop_inert_walk hPosHelp hTag hGet hDec hInst hEqvH hMkLoc hWhnf hNonLit
      hProjNoOcc hNd hst192 hnpLe hniLe hParLen hIdxLen hparL hFidsL 256
      (lh := lh) (ln := ln) (ngIdx := ngIdx) (cur := dom) (steps := 0#64) (te := tmpErr)
      (ta := ta) (lctxN := lctxN) (H := H2) (ext := ext) (td := td) (Δ := Δ) (curE := domE)
      (curV := domV) (curFi := fi) (m := m2) (by decide) (Nat.le_refl _) hngB htaL hDomNe
      (liveExprIn_mono_on (hLe02.anti fun q hq => heapReach_mono_roots
        (fun x hx => by simp only [Rkeep, rcSupp, bagAdd] at hx ⊢; omega) hq)
        (heapClosed_reach H _) hDomR hDomL)
      hDomLc hDomPi hDomTr hAllLam hParLu
      (fun entry hent f hf => let ⟨tyE, hty⟩ := hΔInLctx entry hent f hf
        ⟨tyE, v2ObsLctxFvarTy_mono hLe02 hPre.2.2.2.2.2.2.2.1 hLhR0 hty⟩)
      hSav2 (fun _ h => h)
      (v2Obs_envSlotsMatch_mono (R := bagAdd td.bag Rkeep) hPre.2.2.2.1
        hWf2 (hLe02.anti fun q hq => heapReach_mono_roots
          (fun x hx => by simp only [Rkeep, rcSupp, bagAdd] at hx ⊢; omega) hq) hSlot)
      (v2Obs_lctxAllCdecl_mono hLe02 hPre.2.2.2.2.2.2.2.1 hLhR0 hCd)
      (v2ObsLctxFreshAt_mono hLe02 hWf2 hPre.2.2.2.2.2.2.2.1 hLhR0 (Nat.le_refl _) hFr)
      (v2ObsLctxNoDup_mono hLe02 hWf2 hPre.2.2.2.2.2.2.2.1 hLhR0 hNdL)
      (v2Obs_tcWhnfReady_mono hPre.2.2.2.2.1 hWf2 hLe02 hRdy)
      (liveNameIn_mono_on hLe02_k (heapClosed_reach H _) (TwoZoneReach.root (by
        have hne := v2_pos_liveName_ne_zero hPfx
        simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
        simp only [bagSingle, ↓reduceIte]; omega)) hPfx)
      (liveNameIn_mono_on hLe02_k (heapClosed_reach H _) hIndNmRk hIndNm)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02_k
        (fun _ hq => TwoZoneReach.root hq) indName hIndNmRk)
      (liveExprIn_mono_on hLe02_k (heapClosed_reach H _) hIcRk hIc)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02_k
        (fun _ hq => TwoZoneReach.root hq) indConst hIcRk)
      (fun j hj hjl hjf =>
        ⟨liveExprIn_mono_on hLe02_k (heapClosed_reach H _) (hParFids j hj hjl hjf).2
           (hParFids j hj hjl hjf).1,
         heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02_k
           (fun _ hq => TwoZoneReach.root hq) (par[j]'hjl) (hParFids j hj hjl hjf).2⟩) hPre2⟩
  have hComb := hConj hSafe hSem
  have hXFreeΓc : EnvXFree Γc := by
    unfold Γc sfV2IndCanonPreEnv sfV2IndPreEnv; exact foldFnEnv_xFree _ _ _ _
  refine sfV2IndCanonPreEnv_postMono L1Mod L2PlainMod semL2Plain ro hSemM _ _ _ _ _ _ _ X ?_
    (v2Obs_envXFree_to_xMono hXFreeΓc _ _ _ _ _ _ _ X (fun _ _ _ _ h => h.elim) hComb)
  rintro ⟨prc, ⟨⟩⟩ m' ⟨⟨te', ng', ta', H', ext', td', hp⟩, hpos,
    ⟨ngEnd, H_end, ext_end, td_end, R1, R2, R3, hngGe, hLhE, hEnvE, hTcE, hLcE, hNgCellE, hEdE,
     hTdE, hSlotE, hCdE, hFrE, hNdE, hRdyE⟩⟩
  have hp' := hp
  obtain ⟨_, _, hPresP, _, _, _, hEnv', hTc', _, _, hLc', hInv', _, _, hmPost⟩ := hp'
  have hNgCell : (cell64 (st + 200#64) ng' ⋆
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
        cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te' ⋆
        sfLocalCtxMem (st + 168#64) lh ln pool ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
        cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
        cell64 (st + 192#64) ngPfx ⋆ cell64 (st + 216#64) nindices ⋆
        array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta' ⋆ F ⋆
        td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed.mem (H', ext') envRaw)) m' := by
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem sfNameGenMem at hmPost
    rw [BitVec.add_assoc st 192#64 8#64, show (192#64 : BitVec 64) + 8#64 = 200#64 by decide]
      at hmPost
    fperm hmPost
  have hNgEq : ng' = ngEnd :=
    v2Obs_cell_eq_of_sep (t := i64) hNgCell hNgCellE (by decide) fun x y hxy => by
      have h := congrArg (scalarFromBytes i64) hxy
      rwa [scalarFromBytes_toBytes i64 rfl, scalarFromBytes_toBytes i64 rfl] at h
  subst hNgEq
  have hLh' : LkLiveHeapInv rt H' m' :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hmPost) hInv'.1.2.2.2.2.2.1
  have hEd' : (ed.mem (H', ext') envRaw ⋆
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
       td'.mem (H', ext') stRaw rt pool envRaw ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh ln te'
         (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta' F))) m' := by
    unfold v2IndTcSliceMem at hmPost; fperm hmPost
  have hTd' : (td'.mem (H', ext') stRaw rt pool envRaw ⋆
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
       ed.mem (H', ext') envRaw ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh ln te'
         (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta' F))) m' := by
    unfold v2IndTcSliceMem at hmPost; fperm hmPost
  have hSlot' := v2ObsWire_mem_envSlotsMatch_transfer hLhE hLh' hEnvE hEnv' hEdE hEd' hSlotE
  have ⟨_, hCd'⟩ := v2ObsWire_mem_lctxAllCdecl_transfer hLhE hLh' hLcE hLc' hCdE
  have hRdy' := v2ObsWire_mem_tcWhnfReady_transfer hLhE hLh' hEnvE hEnv' hTcE hTc'
    hEdE hEd' hTdE hTd' hRdyE
  have hLhR : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))) lh := fun hne =>
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (wp_lctx_lh_reach hPosPre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hne)
  have hFr' : v2ObsLctxFreshAt pfxNm ng' H' lctxN :=
    v2ObsLctxFreshAt_mono hPresP.2 hInv'.1.1
      hPosPre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hLhR hngGe hFr
  have hNd' : v2ObsLctxNoDup H' lctxN :=
    v2ObsLctxNoDup_mono hPresP.2 hInv'.1.1
      hPosPre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hLhR hNdL
  exact hQ prc te' ng' ta' H' ext' td' m' hp hngGe hSlot' hCd' hFr' hNd' hRdy' hpos

end

/-! ## 2. Constructive Stage-3 Local-Context Invariant (`v2ObsWireLctxOk`) & Stage-3 TC Soundness -/

private theorem wp_liveHeapInv_split_ro {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (h : LkLiveHeapInv rt H m) :
    ∃ mObj R, LkCoreObjsRo H mObj ∧ (Eq mObj ⋆ R) m := by
  obtain ⟨F, hm⟩ := h
  obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp hm
  obtain ⟨lv, hA'⟩ := lkLiveHeapInvCore_iff_at.mp hA
  obtain ⟨_, _, mObj, hRo, hmSp, _⟩ := lkLiveHeapInvCoreAt_split_mObj
    (sep_iff.mpr ⟨mA, mB, hu, hd, hA', hB⟩)
  exact ⟨mObj, _, hRo, by fperm hmSp⟩

private theorem wp_mem_lctxFvarTy_transfer {rt lh : BitVec 64} {H1 H2 : LkHeapMap}
    {lctxN1 lctxN2 : List (BitVec 64)} {fid : LkName} {tyE : LkExpr} {m : Mem 64}
    (hLh1 : LkLiveHeapInv rt H1 m) (hLh2 : LkLiveHeapInv rt H2 m)
    (hLc1 : LiveLctxChainMemSafe H1 lctxN1 lh) (hLc2 : LiveLctxChainMemSafe H2 lctxN2 lh)
    (hTy1 : v2ObsLctxFvarTy H1 lctxN1 fid tyE) :
    lctxN1 = lctxN2 ∧ v2ObsLctxFvarTy H2 lctxN2 fid tyE := by
  obtain ⟨mObj1, _, hRo1, hm1⟩ := wp_liveHeapInv_split_ro hLh1
  obtain ⟨mObj2, _, hRo2, hm2⟩ := wp_liveHeapInv_split_ro hLh2
  have hGo : ∀ {p : BitVec 64} {ns1 ns2 : List (BitVec 64)},
      LiveLctxChainMemSafe H1 ns1 p → LiveLctxChainMemSafe H2 ns2 p →
      ns1 = ns2 ∧ ∀ q ∈ ns1, ∀ dp1 np1 ip1 fp1 up1 tp1 idx1 un1 (bi1 : LkBinderInfo),
        LkTwoZoneCtor H1 LkPersistMap.empty q 0 [dp1, np1] (scalarToBytes i64 fid.hash) →
        LkTwoZoneCtor H1 LkPersistMap.empty dp1 0 [ip1, fp1, up1, tp1] [bi1.toU8.toNat.toUInt8] →
        LiveNatIn H1 ip1 idx1 → LiveNameIn H1 fp1 fid → LiveNameIn H1 up1 un1 →
        LiveExprIn H1 tp1 tyE →
        v2ObsLctxFvarTy H2 ns2 fid tyE := by
    intro p ns1 ns2 h1; induction h1 generalizing ns2 with
    | nil =>
      intro h2; cases h2 with
      | nil => exact ⟨rfl, fun _ hq => nomatch hq⟩
      | cons _ hc2 _ _ => exact absurd hc2.2.1 (by decide)
    | @cons p dp1 np1 rest1 fid1 _ hc1 _ hrest1 ih =>
      intro h2; cases h2 with
      | nil => exact absurd hc1.2.1 (by decide)
      | @cons _ dp2 np2 rest2 fid2 _ hc2 hent2 hrest2 =>
        obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
        injection hOs with hdp htl; injection htl with hnp _; cases hdp; cases hnp
        obtain ⟨hTailEq, hTailTy⟩ := ih hrest2
        refine ⟨congrArg (p :: ·) hTailEq, fun q hq dpA npA ipA fpA upA tpA idxA unA biA hcA hcDA
            hIdxA hFpA hUpA hTpA => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hqr
        · obtain ⟨_, hOsA, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcA hc2
          injection hOsA with hdpA _; subst hdpA
          rcases hent2 with ⟨ip2, fp2, up2, tp2, idx2, un2, ty2, bi2, hcD2, hIdx2, hFp2, hUp2,
              hTp2⟩ | ⟨_, _, _, _, _, _, _, _, _, hcD2, _, _, _, _, _⟩
          · obtain ⟨_, hOsD, hScD⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcDA hcD2
            injection hOsD with hip h1; injection h1 with hfp h2; injection h2 with hup h3
            injection h3 with htp _; subst hip hfp hup htp
            have hFidEq := sameMem_name_det hRo1 hRo2 hm1 hm2 hFpA hFp2
            have hTyEq := sameMem_expr_det hRo1 hRo2 hm1 hm2 hTpA hTp2
            subst hFidEq hTyEq
            exact ⟨q, dpA, np1, ipA, fpA, upA, tpA, idx2, un2, bi2, List.mem_cons_self,
              hc2, hcD2, hIdx2, hFp2, hUp2, hTp2⟩
          · exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcDA hcD2).1 (by decide)
        · obtain ⟨p', dp', np', ip', fp', up', tp', idx', un', bi', hp', h1, h2, h3, h4, h5, h6⟩ :=
            hTailTy q hqr dpA npA ipA fpA upA tpA idxA unA biA hcA hcDA hIdxA hFpA hUpA hTpA
          exact ⟨p', dp', np', ip', fp', up', tp', idx', un', bi', List.mem_cons_of_mem p hp',
            h1, h2, h3, h4, h5, h6⟩
  obtain ⟨hEq, hAll⟩ := hGo hLc1 hLc2
  obtain ⟨q, dp, np, ip, fp, up, tp, idx, un, bi, hq, hc, hcd, h1, h2, h3, h4⟩ := hTy1
  exact ⟨hEq, hAll q hq dp np ip fp up tp idx un bi hc hcd h1 h2 h3 h4⟩

public section

/-- Constructive Stage-3 local-context soundness invariant (`v2ObsWireLctxOk`):
every entry in `Δ.entries` is `.vlam` (never `.vlet`) with distinct fvars (`VLCtx.FVarsNodup`),
every suffix `(some fid, .vlam A) :: tl` has a live `cdecl` in `lctxN` whose type `tyE` translates
to `A` in `⟨tl⟩`, and `Δ.toVCtx` is well-formed (`CtxWfCastB`) at every valid valuation `us`! -/
@[expose] def v2ObsWireLctxOk (InBound : Nat → Prop) (budInd : VBudget) (envInd : Spec.VEnv)
    (lkenvTmp : LkEnv) (lps : List LkName) (okInd : List Nat → Prop)
    (H : LkHeapMap) (lctxN : List (BitVec 64)) (lh : BitVec 64) (Δ : VLCtx) : Prop :=
  LiveLctxChainMemSafe H lctxN lh ∧
  VLCtx.FVarsNodup Δ.entries ∧
  (∀ entry ∈ Δ.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False) ∧
  (∀ pfx fid A tl, Δ.entries = pfx ++ (some fid, .vlam A) :: tl →
    ∃ tyE, v2ObsLctxFvarTy H lctxN fid tyE ∧ TrExprS envInd lkenvTmp lps ⟨tl⟩ tyE A) ∧
  (∀ us, us.length = lps.length → okInd us →
    CtxWfCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lps.length
      (fun i => us.getD i 0) Δ.toVCtx)

theorem v2ObsWire_lctxOk_nil {InBound : Nat → Prop} {budInd : VBudget} {envInd : Spec.VEnv}
    {lkenvTmp : LkEnv} {lps : List LkName} {okInd : List Nat → Prop} (H : LkHeapMap) :
    v2ObsWireLctxOk InBound budInd envInd lkenvTmp lps okInd H [] 1#64 .empty :=
  ⟨.nil, trivial, fun _ h => by simp [VLCtx.empty] at h,
    fun pfx _ _ _ h => by cases pfx <;> simp [VLCtx.empty] at h, fun _ _ _ => .nil⟩

theorem v2ObsWire_lctxOk_empty {InBound : Nat → Prop} {budInd : VBudget} {envInd : Spec.VEnv}
    {lkenvTmp : LkEnv} {lps : List LkName} {okInd : List Nat → Prop}
    {H : LkHeapMap} {lctxN : List (BitVec 64)} {lh : BitVec 64}
    (hLc : LiveLctxChainMemSafe H lctxN lh) :
    v2ObsWireLctxOk InBound budInd envInd lkenvTmp lps okInd H lctxN lh .empty :=
  ⟨hLc, trivial, fun _ h => by simp [VLCtx.empty] at h,
    fun pfx _ _ _ h => by cases pfx <;> simp [VLCtx.empty] at h, fun _ _ _ => .nil⟩

theorem v2ObsWire_lctxOk_fvar {InBound : Nat → Prop} {budInd : VBudget} {envInd : Spec.VEnv}
    {lkenvTmp : LkEnv} {lps : List LkName} {okInd : List Nat → Prop}
    {H : LkHeapMap} {lctxN : List (BitVec 64)} {lh : BitVec 64} {Δ : VLCtx}
    (hOk : v2ObsWireLctxOk InBound budInd envInd lkenvTmp lps okInd H lctxN lh Δ) :
    ∀ entry ∈ Δ.entries, ∀ f, entry.1 = some f → v2FvarInLctx H lctxN f := by
  intro entry hMem f hf
  have hLam := hOk.2.2.1 entry hMem
  rcases entry with ⟨onm, decl⟩; dsimp only at hf hLam; subst hf
  cases decl with
  | vlet _ _ => exact False.elim hLam
  | vlam A =>
    obtain ⟨pfx, tl, hEq⟩ := List.append_of_mem hMem
    obtain ⟨tyE, ⟨p, dp, np, ip, fp, up, tp, idx, un, bi, hp, hc, hcd, h1, h2, h3, h4⟩, _⟩ :=
      hOk.2.2.2.1 pfx f A tl hEq
    exact ⟨p, dp, np, hp, hc, Or.inl ⟨ip, fp, up, tp, idx, un, tyE, bi, hcd, h1, h2, h3, h4⟩⟩

theorem v2ObsWire_lctxOk_mono {InBound : Nat → Prop} {budInd : VBudget} {envInd : Spec.VEnv}
    {lkenvTmp : LkEnv} {lps : List LkName} {okInd : List Nat → Prop}
    {S : BitVec 64 → Prop} {H H' : LkHeapMap} {lctxN : List (BitVec 64)} {lh : BitVec 64}
    {Δ : VLCtx}
    (hLe : LkHeapLeOn S H H') (hcl : HeapClosed H S) (hSlh : S lh)
    (hOk : v2ObsWireLctxOk InBound budInd envInd lkenvTmp lps okInd H lctxN lh Δ) :
    v2ObsWireLctxOk InBound budInd envInd lkenvTmp lps okInd H' lctxN lh Δ := by
  have hMemS : ∀ {p : BitVec 64} {ns : List (BitVec 64)},
      LiveLctxChainMemSafe H ns p → S p → ∀ q ∈ ns, S q := by
    intro p ns hLc; induction hLc with
    | nil => intro _ _ hq; nomatch hq
    | @cons p dp np rest fid _ hc _ hrest ih =>
      intro hSp q hq
      rcases List.mem_cons.mp hq with rfl | hqr
      · exact hSp
      · have ⟨eNp, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 1) (by simp) (by simp)
        exact ih (hcl p np hSp eNp) q hqr
  refine ⟨liveLctxChainMemSafe_mono_on hLe hcl hSlh hOk.1, hOk.2.1, hOk.2.2.1,
    fun pfx fid A tl hSpl => ?_, hOk.2.2.2.2⟩
  obtain ⟨tyE, ⟨p, dp, np, ip, fp, up, tp, idx, un, bi, hp, hc, hcd, h1, h2, h3, h4⟩, hTr⟩ :=
    hOk.2.2.2.1 pfx fid A tl hSpl
  have hSp := hMemS hOk.1 hSlh p hp
  have ⟨eDp, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 0) (by simp) (by simp)
  have hSdp := hcl p dp hSp eDp
  have ⟨e0, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hcd (k := 0) (by simp) (by simp)
  have ⟨e1, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hcd (k := 1) (by simp) (by simp)
  have ⟨e2, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hcd (k := 2) (by simp) (by simp)
  have ⟨e3, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hcd (k := 3) (by simp) (by simp)
  exact ⟨tyE, ⟨p, dp, np, ip, fp, up, tp, idx, un, bi, hp,
    lkTwoZoneCtor_monoOn hLe.to_lkHeapMonoOn hSp hc,
    lkTwoZoneCtor_monoOn hLe.to_lkHeapMonoOn hSdp hcd,
    liveNatIn_mono_on hLe (hcl dp ip hSdp e0) h1,
    liveNameIn_mono_on hLe hcl (hcl dp fp hSdp e1) h2,
    liveNameIn_mono_on hLe hcl (hcl dp up hSdp e2) h3,
    liveExprIn_mono_on hLe hcl (hcl dp tp hSdp e3) h4⟩, hTr⟩

theorem v2ObsWire_lctxOk_par {InBound : Nat → Prop} {budInd : VBudget} {envInd : Spec.VEnv}
    {lkenvTmp : LkEnv} {lps : List LkName} {okInd : List Nat → Prop}
    {H : LkHeapMap} {lctxN : List (BitVec 64)} {lh : BitVec 64} {Δpar : VLCtx}
    (hLc : LiveLctxChainMemSafe H lctxN lh) (hNd : VLCtx.FVarsNodup Δpar.entries)
    (hLam : ∀ entry ∈ Δpar.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False)
    (hTr : ∀ pfx fid A tl, Δpar.entries = pfx ++ (some fid, .vlam A) :: tl →
      ∃ tyE, v2ObsLctxFvarTy H lctxN fid tyE ∧ TrExprS envInd lkenvTmp lps ⟨tl⟩ tyE A)
    (hWf : ∀ us, us.length = lps.length → okInd us →
      CtxWfCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lps.length
        (fun i => us.getD i 0) Δpar.toVCtx) :
    v2ObsWireLctxOk InBound budInd envInd lkenvTmp lps okInd H lctxN lh Δpar :=
  ⟨hLc, hNd, hLam, hTr, hWf⟩

/-- **Constructive `lk_v2_ind_mk_local_for` Discharge for `v2ObsWireLctxOk` (`0` `hMkLoc`!):**
discharges `vLCtxFreshFVar Δ fid ∧ v2ObsWireLctxOk ... (Δ.pushLam (some fid) A)` directly from
compiled `v2Obs_mkLocalForExact_of_canon` under `TrExprS envInd lkenvTmp lps Δ domE A` +
`HasTypeCastB ... A (.sort u)` + `v2ObsLctxFreshAt` + `v2ObsLctxNoDup`! -/
theorem v2ObsWire_lctxOk_mkLoc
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
    {InBound : Nat → Prop} {budInd : VBudget} {envInd : Spec.VEnv} {lkenvTmp : LkEnv}
    {lps : List LkName} {okInd : List Nat → Prop}
    {rt pool st piExpr lh ln ngPfx ngIdx : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R : Bag} {lctxN : List (BitVec 64)} {pfxNm un : LkName} {domE bdE : LkExpr}
    {bi : LkBinderInfo} {Δ : VLCtx} {A : VExpr} {F : Mem 64 → Prop} {m : Mem 64}
    (hst168 : st + 168#64 ≠ 0#64) (hst192 : st + 192#64 ≠ 0#64)
    (hngLt : ngIdx.toNat < 0xFFFFFFFF)
    (hOk : v2ObsWireLctxOk InBound budInd envInd lkenvTmp lps okInd H lctxN lh Δ)
    (hFrAt : v2ObsLctxFreshAt pfxNm ngIdx H lctxN) (hNoDup : v2ObsLctxNoDup H lctxN)
    (hPfx : LiveNameIn H ngPfx pfxNm) (hPi : LiveExprIn H piExpr (.forallE un domE bdE bi))
    (hDomTr : TrExprS envInd lkenvTmp lps Δ domE A)
    (hATy : ∀ us, us.length = lps.length → okInd us →
      ∃ u, InBound (u.eval (fun i => us.getD i 0)) ∧
        HasTypeCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lps.length
          (fun i => us.getD i 0) Δ.toVCtx A (.sort u))
    (hPiR : HeapReach H (rcSupp R) piExpr)
    (hInv : v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R)))
    (hFr : LkExtFramed ext (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
      sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
      sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) m) :
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, piExpr, ())
      (fun fv m' => fv ≠ 0#64 →
        ∀ H' lh' lctxN' fid, LiveExprIn H' fv (.fvar fid) →
          LiveLctxChainMemSafe H' lctxN' lh' → LkLiveHeapInv rt H' m' →
          (∃ R', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
            cell64 (st + 168#64) lh' ⋆ R') m') →
          vLCtxFreshFVar Δ fid ∧
          v2ObsWireLctxOk InBound budInd envInd lkenvTmp lps okInd H' lctxN' lh'
            (Δ.pushLam (some fid) A)) m := by
  have hMk := v2Obs_mkLocalForExact_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  refine v2Obs_call1_of_has hMk ⟨rt, lh, ln, pool, ngPfx, ngIdx, H, ext, R, lctxN, pfxNm, un,
    domE, bdE, bi, F, hst168, hst192, hngLt, hOk.1, hPfx, hFrAt, hNoDup, hPi, hPiR, hInv,
    hFr, hm, fun fv lh1 ln1 ng1 H1 lctxN1 m' hle _ hLc1 _ _ hInv1 _ hne hm' hfv => ?_⟩
  obtain ⟨_, hFv1, hPush1, _, hFidTy1, hFreshOld⟩ := hne hfv
  have hLh1 : LkLiveHeapInv rt H1 m' :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm') hInv1.1.2.2.2.2.2.1
  intro H2 lh2 lctxN2 fid hFv2 hLc2 hLh2 ⟨R2, hm2⟩
  have hEqLh : lh2 = lh1 :=
    Option.some.inj ((loadVal_cell64 (by fperm hm2)).symm.trans
      (loadVal_cell64 (by unfold sfLocalCtxMem at hm'; fperm hm')))
  subst hEqLh
  have hEqFid : fid = .num pfxNm ngIdx.toNat :=
    LkExpr.fvar.inj (v2Obs_liveHeapInv_expr_det hLh2 hLh1 hFv2 hFv1)
  subst hEqFid
  have hFreshΔ : vLCtxFreshFVar Δ (.num pfxNm ngIdx.toNat) := by
    intro entry hMem hEq
    have hLam := hOk.2.2.1 entry hMem
    rcases entry with ⟨onm, decl⟩; dsimp only at hEq hLam; subst hEq
    cases decl with
    | vlet _ _ => exact False.elim hLam
    | vlam B =>
      obtain ⟨pfx, tl, hSpl⟩ := List.append_of_mem hMem
      obtain ⟨tyE, hTyOld, _⟩ := hOk.2.2.2.1 pfx (.num pfxNm ngIdx.toNat) B tl hSpl
      exact hFreshOld _ tyE hTyOld rfl
  refine ⟨hFreshΔ, hLc2, ⟨hFreshΔ, hOk.2.1⟩, fun entry hMem => ?_, fun pfx f B tl hSpl => ?_,
    fun us hlen hok => ?_⟩
  · rcases List.mem_cons.mp hMem with rfl | htl
    · trivial
    · exact hOk.2.2.1 entry htl
  · cases pfx with
    | nil =>
      injection hSpl with hHd hTl; injection hHd with hF hB
      cases Option.some.inj hF; cases VLocalDecl.vlam.inj hB
      have hΔEq : ({ entries := tl } : VLCtx) = Δ := by cases Δ; simpa using hTl.symm
      exact ⟨domE, (wp_mem_lctxFvarTy_transfer hLh1 hLh2 hLc1 hLc2 hFidTy1).2, hΔEq ▸ hDomTr⟩
    | cons _ pfx' =>
      injection hSpl with _ hTl
      obtain ⟨ty0, hTy0, hTr0⟩ := hOk.2.2.2.1 pfx' f B tl hTl
      have hLhR : lh ≠ 1#64 →
          HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R))) lh :=
        fun hne1 => by
          cases hOk.1 with
          | nil => exact absurd rfl hne1
          | cons _ hc _ _ =>
            exact TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1, bagSingle, ↓reduceIte]
              omega)
      obtain ⟨p, dp, np, ip, fp, up, tp, idx, un0, bi0, hp, h1, h2, h3, h4, h5, h6⟩ :=
        v2ObsLctxFvarTy_mono hle hOk.1 hLhR hTy0
      have hTy1 : v2ObsLctxFvarTy H1 lctxN1 f ty0 :=
        ⟨p, dp, np, ip, fp, up, tp, idx, un0, bi0, hPush1 ▸ List.mem_cons_of_mem _ hp,
          h1, h2, h3, h4, h5, h6⟩
      exact ⟨ty0, (wp_mem_lctxFvarTy_transfer hLh1 hLh2 hLc1 hLc2 hTy1).2, hTr0⟩
  · obtain ⟨u, hBu, hTyA⟩ := hATy us hlen hok
    exact .cons (hOk.2.2.2.2 us hlen hok) hBu hTyA

/-- Combined Stage-3 cache readiness + `LkTcState.ngen` disjointness: `v2ObsTdNgenFresh` ALWAYS
holds (even when `td.envVer` is stale!), AND either `td.envVer` is stale (so `lk_sf_v2_alloc_tc`
clears all 7 caches `c0..c4, s0, s1` automatically!) OR both `v2ObsTcWhnfNoLetOk` and `tdCicOk`
hold. -/
@[expose] def v2ObsWireS3CacheReady
    (tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop)
    (pfxNm : LkName) (ngIdx : BitVec 64) (H : LkHeapMap) (envRaw : BitVec 64)
    (ed : LkDecodeEnvData) (lctxN : List (BitVec 64)) (td : LkDecodeTcStateData) : Prop :=
  v2ObsTdNgenFresh pfxNm H lctxN td ∧
  (td.envVer ≠ lkTcEnvVerTag envRaw ed.ver ∨
    (v2ObsTcWhnfNoLetOk H ed td ∧ tdCicOk pfxNm ngIdx H ed lctxN td))

/-- Structural invariants of a Stage-3 CIC cache-soundness predicate `tdCicOk` (all-7 cleared
caches, heap+`ngIdx` monotonicity, WHNF-inert `v2ObsWhnfTdPres` + `ed`/`lctx` heap preservation,
fresh `cdecl` push, `lctx` suffix restoration, and same-memory transfer). -/
@[expose] def v2ObsWireS3TdOkProps (rt pool : BitVec 64)
    (tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop) : Prop :=
  (∀ pfxNm ngIdx H1 ed1 lctxN1 td1,
    (∀ s ∈ td1.c0.slots, s.st = 0#32) → (∀ s ∈ td1.c1.slots, s.st = 0#32) →
    (∀ s ∈ td1.c2.slots, s.st = 0#32) → (∀ s ∈ td1.c3.slots, s.st = 0#32) →
    (∀ s ∈ td1.c4.slots, s.st = 0#32) → (∀ s ∈ td1.s0.slots, s.st = 0#64) →
    (∀ s ∈ td1.s1.slots, s.st = 0#64) → tdCicOk pfxNm ngIdx H1 ed1 lctxN1 td1) ∧
  (∀ {pfxNm ng1 ng2 H1 H2 ext1 stRaw envRaw lh lctxN ed1 td1 R1},
    sfSafeTcInv (H1, ext1) stRaw envRaw td1 → LiveLctxChainMemSafe H1 lctxN lh → LkHeapWf H2 →
    ng1.toNat ≤ ng2.toNat →
    LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed1.bag
      (bagAdd (v2BagOfOptPtr lh) R1))))) H1 H2 →
    tdCicOk pfxNm ng1 H1 ed1 lctxN td1 → tdCicOk pfxNm ng2 H2 ed1 lctxN td1) ∧
  (∀ {pfxNm ngIdx H1 H2 ext1 stRaw envRaw lh lctxN ed1 td1 td2 eE R1},
    sfSafeTcInv (H1, ext1) stRaw envRaw td1 → LiveLctxChainMemSafe H1 lctxN lh → LkHeapWf H2 →
    LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed1.bag (bagAdd (v2BagOfOptPtr lh) R1)))) H1 H2 →
    lkExprLC eE → v2ObsWhnfTdPres eE H1 H2 td1 td2 →
    tdCicOk pfxNm ngIdx H1 ed1 lctxN td1 → tdCicOk pfxNm ngIdx H2 ed1 lctxN td2) ∧
  (∀ {pfxNm ngIdx H1 H2 ext1 stRaw envRaw lh lh2 lctxN lctxN2 ed1 td1 domE R1},
    sfSafeTcInv (H1, ext1) stRaw envRaw td1 → LiveLctxChainMemSafe H1 lctxN lh →
    LiveLctxChainMemSafe H2 lctxN2 lh2 → LkHeapWf H2 → ngIdx.toNat < 0xFFFFFFFF →
    v2ObsLctxFreshAt pfxNm ngIdx H1 lctxN → v2ObsLctxNoDup H1 lctxN →
    lctxN2 = lh2 :: lctxN → v2ObsLctxFvarTy H2 lctxN2 (.num pfxNm ngIdx.toNat) domE →
    LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed1.bag
      (bagAdd (v2BagOfOptPtr lh) R1))))) H1 H2 →
    tdCicOk pfxNm ngIdx H1 ed1 lctxN td1 →
    tdCicOk pfxNm (ngIdx + 1#64) H2 ed1 lctxN2 td1) ∧
  (∀ {pfxNm ngIdx H1 ed1 extL lctxSav td1},
    tdCicOk pfxNm ngIdx H1 ed1 (extL ++ lctxSav) td1 →
    tdCicOk pfxNm ngIdx H1 ed1 lctxSav td1) ∧
  (∀ {pfxNm ngIdx H1 H2 ext1 ext2 envRaw stRaw lh lctxN1 lctxN2 ed1 ed2 td1 td2 R1 R2 R3 R4 m},
    LkLiveHeapInv rt H1 m → LkLiveHeapInv rt H2 m →
    sfSafeEnvInv (H1, ext1) envRaw ed1 → sfSafeEnvInv (H2, ext2) envRaw ed2 →
    sfSafeTcInv (H1, ext1) stRaw envRaw td1 → sfSafeTcInv (H2, ext2) stRaw envRaw td2 →
    LiveLctxChainMemSafe H1 lctxN1 lh → LiveLctxChainMemSafe H2 lctxN2 lh →
    (ed1.mem (H1, ext1) envRaw ⋆ R1) m → (ed2.mem (H2, ext2) envRaw ⋆ R2) m →
    (td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ R3) m →
    (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ R4) m →
    tdCicOk pfxNm ngIdx H1 ed1 lctxN1 td1 → tdCicOk pfxNm ngIdx H2 ed2 lctxN2 td2)

theorem v2ObsWire_s3CacheReady_to_whnfNoLetReady
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    {pfxNm : LkName} {ngIdx : BitVec 64} {H : LkHeapMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {lctxN : List (BitVec 64)} {td : LkDecodeTcStateData}
    (h : v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H envRaw ed lctxN td) :
    v2ObsTcWhnfNoLetReady H envRaw ed td :=
  h.2.imp_right And.left

theorem v2ObsWire_s3CacheReady_mono {rt pool : BitVec 64}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    {pfxNm : LkName} {ng1 ng2 : BitVec 64} {H1 H2 : LkHeapMap} {ext1 : AllocMap}
    {stRaw envRaw lh : BitVec 64} {lctxN : List (BitVec 64)} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {R1 : Bag}
    (hProps : v2ObsWireS3TdOkProps rt pool tdCicOk)
    (hTc : sfSafeTcInv (H1, ext1) stRaw envRaw td) (hLc : LiveLctxChainMemSafe H1 lctxN lh)
    (hWf2 : LkHeapWf H2) (hng : ng1.toNat ≤ ng2.toNat)
    (hLe : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) R1))))) H1 H2)
    (hRdy : v2ObsWireS3CacheReady tdCicOk pfxNm ng1 H1 envRaw ed lctxN td) :
    v2ObsWireS3CacheReady tdCicOk pfxNm ng2 H2 envRaw ed lctxN td :=
  ⟨v2ObsWire_tdNgenFresh_mono (R := bagAdd ed.bag R1) hLc
     (hLe.anti fun _ => heapReach_mono_roots fun q hq => by
       simp only [rcSupp, bagAdd] at hq ⊢; omega) hRdy.1,
   hRdy.2.imp_right fun ⟨hW, hC⟩ =>
     ⟨v2Obs_tcWhnfNoLetOk_mono hTc hWf2 hLe hW, hProps.2.1 hTc hLc hWf2 hng hLe hC⟩⟩

theorem v2ObsWire_s3CacheReady_restore {rt pool : BitVec 64}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    {pfxNm : LkName} {ngIdx : BitVec 64} {H : LkHeapMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {extL lctxSav : List (BitVec 64)} {td : LkDecodeTcStateData}
    (hProps : v2ObsWireS3TdOkProps rt pool tdCicOk)
    (hRdy : v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H envRaw ed (extL ++ lctxSav) td) :
    v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H envRaw ed lctxSav td :=
  ⟨v2ObsWire_tdNgenFresh_suffix hRdy.1,
   hRdy.2.imp_right fun ⟨hW, hC⟩ => ⟨hW, hProps.2.2.2.2.1 hC⟩⟩

theorem v2ObsWire_mem_s3CacheReady_transfer {rt pool envRaw stRaw lh : BitVec 64}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    {pfxNm : LkName} {ngIdx : BitVec 64}
    {H1 H2 : LkHeapMap} {ext1 ext2 : AllocMap} {ed1 ed2 : LkDecodeEnvData}
    {td1 td2 : LkDecodeTcStateData} {lctxN1 lctxN2 : List (BitVec 64)}
    {R1 R2 R3 R4 : Mem 64 → Prop} {m : Mem 64}
    (hProps : v2ObsWireS3TdOkProps rt pool tdCicOk)
    (hLh1 : LkLiveHeapInv rt H1 m) (hLh2 : LkLiveHeapInv rt H2 m)
    (hEnv1 : sfSafeEnvInv (H1, ext1) envRaw ed1) (hEnv2 : sfSafeEnvInv (H2, ext2) envRaw ed2)
    (hTc1 : sfSafeTcInv (H1, ext1) stRaw envRaw td1)
    (hTc2 : sfSafeTcInv (H2, ext2) stRaw envRaw td2)
    (hLc1 : LiveLctxChainMemSafe H1 lctxN1 lh) (hLc2 : LiveLctxChainMemSafe H2 lctxN2 lh)
    (hEd1 : (ed1.mem (H1, ext1) envRaw ⋆ R1) m) (hEd2 : (ed2.mem (H2, ext2) envRaw ⋆ R2) m)
    (hTd1 : (td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ R3) m)
    (hTd2 : (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ R4) m)
    (hRdy1 : v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H1 envRaw ed1 lctxN1 td1) :
    v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H2 envRaw ed2 lctxN2 td2 := by
  have hNg2 := v2ObsWire_mem_tdNgenFresh_transfer hLh1 hLh2 hTc2 hLc1 hLc2 hTd1 hTd2 hRdy1.1
  have hEdEq := v2ObsWire_mem_envData_eq hEnv1 hEnv2 hEd1 hEd2
  have hTdEq := v2ObsWire_mem_tdEnvVer_eq hTd1 hTd2
  refine ⟨hNg2, ?_⟩
  rcases hRdy1.2 with hNe | ⟨hWn1, hC1⟩
  · exact Or.inl (by rw [← hTdEq, ← hEdEq.2.2.1]; exact hNe)
  · have hWn2 := v2ObsWire_mem_tcWhnfNoLetReady_transfer hLh1 hLh2 hEnv1 hEnv2 hTc1 hTc2
      hEd1 hEd2 hTd1 hTd2 (Or.inr hWn1)
    rcases hWn2 with hNe | hWn2'
    · exact Or.inl hNe
    · exact Or.inr ⟨hWn2', hProps.2.2.2.2.2 hLh1 hLh2 hEnv1 hEnv2 hTc1 hTc2 hLc1 hLc2 hEd1 hEd2
        hTd1 hTd2 hC1⟩

/-- Preserves `v2ObsWireS3CacheReady` across a fresh `cdecl` push of `.num pfxNm ngIdx.toNat`. -/
theorem v2ObsWire_s3CacheReady_push {rt pool : BitVec 64}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    {pfxNm : LkName} {ngIdx : BitVec 64} {H1 H2 : LkHeapMap} {ext1 : AllocMap}
    {stRaw envRaw lh lh2 : BitVec 64} {lctxN lctxN2 : List (BitVec 64)} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {domE : LkExpr} {R1 : Bag}
    (hProps : v2ObsWireS3TdOkProps rt pool tdCicOk)
    (hTc : sfSafeTcInv (H1, ext1) stRaw envRaw td) (hLc1 : LiveLctxChainMemSafe H1 lctxN lh)
    (hLc2 : LiveLctxChainMemSafe H2 lctxN2 lh2) (hWf2 : LkHeapWf H2)
    (hNgLt : ngIdx.toNat < 0xFFFFFFFF) (hFr1 : v2ObsLctxFreshAt pfxNm ngIdx H1 lctxN)
    (hNd1 : v2ObsLctxNoDup H1 lctxN) (hPush : lctxN2 = lh2 :: lctxN)
    (hFv : v2ObsLctxFvarTy H2 lctxN2 (.num pfxNm ngIdx.toNat) domE)
    (hLe : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) R1))))) H1 H2)
    (hRdy : v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H1 envRaw ed lctxN td) :
    v2ObsWireS3CacheReady tdCicOk pfxNm (ngIdx + 1#64) H2 envRaw ed lctxN2 td :=
  ⟨v2ObsWire_tdNgenFresh_push (R := bagAdd ed.bag R1) hLc1 hWf2 hFr1 hPush hFv
     (hLe.anti fun _ => heapReach_mono_roots fun q hq => by
       simp only [rcSupp, bagAdd] at hq ⊢; omega) hRdy.1,
   hRdy.2.imp_right fun ⟨hW, hC⟩ =>
     ⟨v2Obs_tcWhnfNoLetOk_mono hTc hWf2 hLe hW,
      hProps.2.2.2.1 hTc hLc1 hLc2 hWf2 hNgLt hFr1 hNd1 hPush hFv hLe hC⟩⟩

/-- Pure-data + cache-soundness precondition guard supplied at `"lk_v2_ind_tc_{check,infer,
ensure_sort}"` call sites inside Stage 3 (`chkClosed = true` for `tc_check` additionally enforces
`lkExprLC eE` and no fvars/mvars!). -/
@[expose] def ws3TcPreGuard
    (tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop)
    (lkenvTmp : LkEnv) (rt pool st st' e : BitVec 64) (pfxNm : LkName) (ngIdx : BitVec 64)
    (chkClosed chkNoLit : Bool) (m : Mem 64) : Prop :=
  st' = st ∧
  ∃ (envRaw stRaw lh : BitVec 64) (H : LkHeapMap) (ext : AllocMap)
    (ed : LkDecodeEnvData) (td : LkDecodeTcStateData) (lctxN : List (BitVec 64))
    (eE : LkExpr) (R1 R2 R3 : Mem 64 → Prop),
    (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 168#64) lh ⋆
     cell64 (st + 4912#64) stRaw ⋆ R1) m ∧
    LkLiveHeapInv rt H m ∧ sfSafeEnvInv (H, ext) envRaw ed ∧
    sfSafeTcInv (H, ext) stRaw envRaw td ∧
    LiveLctxChainMemSafe H lctxN lh ∧ LiveExprIn H e eE ∧
    (ed.mem (H, ext) envRaw ⋆ R2) m ∧
    (td.mem (H, ext) stRaw rt pool envRaw ⋆ R3) m ∧
    v2ObsEnvSlotsMatch H ed lkenvTmp ∧
    v2ObsEnvMetaMatch ed lkenvTmp ∧
    v2ObsLctxAllCdeclNoLet H lctxN ∧
    v2ObsLctxFreshAt pfxNm ngIdx H lctxN ∧
    v2ObsLctxNoDup H lctxN ∧
    v2ObsExprNoLet eE = true ∧
    (chkClosed = true → lkExprLC eE ∧ eE.structHasFVar = false ∧
      eE.structHasExprMVar = false ∧ eE.structHasLevelMVar = false) ∧
    (chkNoLit = true → v2ObsExprNoLit eE = true) ∧
    v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H envRaw ed lctxN td

/-- Cache-soundness postcondition returned out of `ws3_posEnv` for `"lk_v2_ind_tc_{check,infer,
ensure_sort}"` when `r.1 ≠ 0#64`! -/
@[expose] def ws3TcPostGuard
    (tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop)
    (rt pool st : BitVec 64) (pfxNm : LkName) (ngIdx : BitVec 64)
    (r : Tup Val [i64]) (m' : Mem 64) : Prop :=
  r.1 ≠ 0#64 →
    ∀ (envRaw stRaw lh : BitVec 64) (H : LkHeapMap) (ext : AllocMap)
      (ed : LkDecodeEnvData) (td : LkDecodeTcStateData) (lctxN : List (BitVec 64))
      (R1 R2 R3 : Mem 64 → Prop),
      (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 168#64) lh ⋆
       cell64 (st + 4912#64) stRaw ⋆ R1) m' →
      LkLiveHeapInv rt H m' → sfSafeEnvInv (H, ext) envRaw ed →
      sfSafeTcInv (H, ext) stRaw envRaw td →
      LiveLctxChainMemSafe H lctxN lh →
      (ed.mem (H, ext) envRaw ⋆ R2) m' →
      (td.mem (H, ext) stRaw rt pool envRaw ⋆ R3) m' →
      v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H envRaw ed lctxN td

/-- `.letE`-free result postcondition returned out of `ws3_posEnv` for `"lk_v2_ind_tc_infer"`. -/
@[expose] def ws3TcPostNoLet (rt : BitVec 64) (r : Tup Val [i64]) (m' : Mem 64) : Prop :=
  r.1 ≠ 0#64 → ∀ H rE, LkLiveHeapInv rt H m' → LiveExprIn H r.1 rE → v2ObsExprNoLet rE = true

/-- Pure-data + cache-soundness precondition guard for `"lk_v2_ind_tc_is_def_eq"` in Stage 3. -/
@[expose] def ws3DefEqPreGuard
    (tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop)
    (lkenvTmp : LkEnv) (itTy : LkExpr) (rt pool st st' a b : BitVec 64) (pfxNm : LkName)
    (ngIdx : BitVec 64) (m : Mem 64) : Prop :=
  st' = st ∧
  ∃ (envRaw stRaw lh : BitVec 64) (H : LkHeapMap) (ext : AllocMap)
    (ed : LkDecodeEnvData) (td : LkDecodeTcStateData) (lctxN : List (BitVec 64))
    (aE bE : LkExpr) (R1 R2 R3 : Mem 64 → Prop),
    (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 168#64) lh ⋆
     cell64 (st + 4912#64) stRaw ⋆ R1) m ∧
    LkLiveHeapInv rt H m ∧ sfSafeEnvInv (H, ext) envRaw ed ∧
    sfSafeTcInv (H, ext) stRaw envRaw td ∧
    LiveLctxChainMemSafe H lctxN lh ∧ LiveExprIn H a aE ∧ LiveExprIn H b bE ∧
    (ed.mem (H, ext) envRaw ⋆ R2) m ∧
    (td.mem (H, ext) stRaw rt pool envRaw ⋆ R3) m ∧
    v2ObsEnvSlotsMatch H ed lkenvTmp ∧ v2ObsEnvMetaMatch ed lkenvTmp ∧
    v2ObsLctxAllCdeclNoLet H lctxN ∧ v2ObsLctxFreshAt pfxNm ngIdx H lctxN ∧
    v2ObsLctxNoDup H lctxN ∧
    v2ObsExprNoLet aE = true ∧ v2ObsExprNoLit aE = true ∧
    v2ObsExprNoLet bE = true ∧ bE.structLooseBVarRange = 0 ∧ v2ObsExprNoLit bE = true ∧
    (∃ fids, v2ObsIsForallDomAt fids itTy bE) ∧
    v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H envRaw ed lctxN td

/-- Cache-soundness postcondition returned out of `ws3_posEnv` for `"lk_v2_ind_tc_is_def_eq"`. -/
@[expose] def ws3DefEqPostGuard
    (tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop)
    (rt pool st : BitVec 64) (pfxNm : LkName) (ngIdx : BitVec 64)
    (r : Tup Val [i32]) (m' : Mem 64) : Prop :=
  r.1 = 1#32 →
    ∀ (envRaw stRaw lh : BitVec 64) (H : LkHeapMap) (ext : AllocMap)
      (ed : LkDecodeEnvData) (td : LkDecodeTcStateData) (lctxN : List (BitVec 64))
      (R1 R2 R3 : Mem 64 → Prop),
      (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 168#64) lh ⋆
       cell64 (st + 4912#64) stRaw ⋆ R1) m' →
      LkLiveHeapInv rt H m' → sfSafeEnvInv (H, ext) envRaw ed →
      sfSafeTcInv (H, ext) stRaw envRaw td →
      LiveLctxChainMemSafe H lctxN lh →
      (ed.mem (H, ext) envRaw ⋆ R2) m' →
      (td.mem (H, ext) stRaw rt pool envRaw ⋆ R3) m' →
      v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H envRaw ed lctxN td

/-- **Sound, Inhabitable Stage-3 Compiled TC Wrapper Package (`v2ObsWireS3TcSound`):**
direct guarded specs for the 4 Stage-3 TC wrappers (`lk_v2_ind_tc_{check,is_def_eq,infer,
ensure_sort}`) on `sfV2IndCanonPreEnv` matching `UnivTcCtxWfTop` (`CtxWfCastB` +
`VLCtx.FVarsNodup` + `LkExprLevelsBound` + `v2ObsExprNoLit` + `TrExprCohSub` + `HasTypeCastB` +
`v2ObsWireS3CacheReady tdCicOk`). -/
@[expose] def v2ObsWireS3TcSound (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (ro : RoState) (rt pool : BitVec 64) (InBound : Nat → Prop) (budInd : VBudget)
    (envInd : Spec.VEnv) (lkenvTmp : LkEnv) (lps : List LkName) (okInd : List Nat → Prop)
    (tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop) : Prop :=
  v2ObsWireS3TdOkProps rt pool tdCicOk ∧
  -- 7. Compiled `lk_v2_ind_tc_check` soundness + cache readiness preservation:
  (∀ {st envRaw stRaw lh ln origTy lparams : BitVec 64} {tmpErr : BitVec 32}
      {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
      {lctxN : List (BitVec 64)} {rest : Bag} {pfxNm : LkName} {ngIdx : BitVec 64}
      {origTyE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64},
    v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m →
    V2IndObsEnvTableAligned m ed lkenvTmp →
    v2ObsEnvSlotsMatch H ed lkenvTmp → v2ObsEnvMetaMatch ed lkenvTmp →
    v2ObsEnvNoLet lkenvTmp → v2ObsLctxAllCdeclNoLet H lctxN →
    v2ObsLctxFreshAt pfxNm ngIdx H lctxN → v2ObsLctxNoDup H lctxN →
    v2ObsWireLctxOk InBound budInd envInd lkenvTmp lps okInd H lctxN lh .empty →
    v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H envRaw ed lctxN td →
    (∃ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm ∧ v2ObsLctxFreshAt tdPfxNm td.ngIdx H lctxN) →
    LiveExprIn H origTy origTyE → v2ObsExprNoLet origTyE = true →
    v2ObsExprNoLit origTyE = true →
    lkExprLC origTyE → origTyE.structHasFVar = false →
    origTyE.structHasExprMVar = false → origTyE.structHasLevelMVar = false →
    HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) origTy →
    LiveLpsIn H lparams lps →
    HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) lparams →
    (∀ us, us.length = lps.length → okInd us →
      TrExprCohSub InBound budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp lps
        (fun i => us.getD i 0) .empty origTyE ∧
      LkExprLevelsBound InBound budInd envInd lps (fun i => us.getD i 0) origTyE) →
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_tc_check" [i64, i64, i64] i64 (st, origTy, lparams, ())
      (fun chk m' =>
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw lh ln chk tmpErr' H H' ext ext' ed td'
            lctxN rest F m' ∧
          (chk = 0#64 → tmpErr' ≠ 0#32) ∧
          (chk ≠ 0#64 → tmpErr' = 0#32 ∧
            v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H' envRaw ed lctxN td' ∧
            (∃ rE, LiveExprIn H' chk rE) ∧
            ∃ origTyV : VExpr,
              TrExprS envInd lkenvTmp lps .empty origTyE origTyV ∧
              ∀ us, us.length = lps.length → okInd us →
                let v := fun i => us.getD i 0
                ∃ ty0, HasTypeCastB InBound budInd envInd (fun _ _ _ _ _ _ => False)
                  lps.length v [] origTyV ty0)) m) ∧
  -- 8. Compiled `lk_v2_ind_tc_is_def_eq` cache readiness preservation:
  (∀ {st envRaw stRaw lh ln a b : BitVec 64} {tmpErr : BitVec 32}
      {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
      {lctxN : List (BitVec 64)} {rest : Bag} {pfxNm : LkName} {ngIdx : BitVec 64}
      {Δ : VLCtx} {aE bE : LkExpr} {aV bV : VExpr} {F : Mem 64 → Prop} {m : Mem 64},
    v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m →
    V2IndObsEnvTableAligned m ed lkenvTmp →
    v2ObsEnvSlotsMatch H ed lkenvTmp → v2ObsEnvMetaMatch ed lkenvTmp →
    v2ObsEnvNoLet lkenvTmp → v2ObsLctxAllCdeclNoLet H lctxN →
    v2ObsLctxFreshAt pfxNm ngIdx H lctxN → v2ObsLctxNoDup H lctxN →
    v2ObsWireLctxOk InBound budInd envInd lkenvTmp lps okInd H lctxN lh Δ →
    v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H envRaw ed lctxN td →
    (∃ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm ∧ v2ObsLctxFreshAt tdPfxNm td.ngIdx H lctxN) →
    LiveExprIn H a aE → v2ObsExprNoLet aE = true → v2ObsExprNoLit aE = true →
    HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) a →
    lkExprLC aE → TrExprS envInd lkenvTmp lps Δ aE aV →
    LiveExprIn H b bE → v2ObsExprNoLet bE = true → v2ObsExprNoLit bE = true →
    HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) b →
    lkExprLC bE → TrExprS envInd lkenvTmp lps Δ bE bV →
    (∀ us, us.length = lps.length → okInd us →
      let v := fun i => us.getD i 0
      TrExprCohSub InBound budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp lps v Δ aE ∧
      TrExprCohSub InBound budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp lps v Δ bE ∧
      LkExprLevelsBound InBound budInd envInd lps v aE ∧
      LkExprLevelsBound InBound budInd envInd lps v bE ∧
      ∃ u1 u2, InBound (u1.eval v) ∧ InBound (u2.eval v) ∧
        HasTypeCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx aV (.sort u1) ∧
        HasTypeCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx bV (.sort u2)) →
    sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_tc_is_def_eq" [i64, i64, i64]
      [i32] (st, a, b, ()) m
      (fun r m1 => r.1 = 1#32 → ∀ te1 H1 ext1 td1,
        v2IndTcPost st rt pool envRaw stRaw lh ln 0#64 te1 H H1 ext ext1 ed td1 lctxN rest F m1 →
        v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H1 envRaw ed lctxN td1)
      (fun _ _ _ _ => False)) ∧
  -- 9. Compiled `lk_v2_ind_tc_infer` soundness + cache readiness + NoLet output preservation:
  (∀ {st envRaw stRaw lh ln e : BitVec 64} {tmpErr : BitVec 32}
      {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
      {lctxN : List (BitVec 64)} {rest : Bag} {pfxNm : LkName} {ngIdx : BitVec 64}
      {Δ : VLCtx} {eE : LkExpr} {eV : VExpr} {F : Mem 64 → Prop} {m : Mem 64},
    v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m →
    V2IndObsEnvTableAligned m ed lkenvTmp →
    v2ObsEnvSlotsMatch H ed lkenvTmp → v2ObsEnvMetaMatch ed lkenvTmp →
    v2ObsEnvNoLet lkenvTmp → v2ObsLctxAllCdeclNoLet H lctxN →
    v2ObsLctxFreshAt pfxNm ngIdx H lctxN → v2ObsLctxNoDup H lctxN →
    v2ObsWireLctxOk InBound budInd envInd lkenvTmp lps okInd H lctxN lh Δ →
    v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H envRaw ed lctxN td →
    (∃ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm ∧ v2ObsLctxFreshAt tdPfxNm td.ngIdx H lctxN) →
    LiveExprIn H e eE → v2ObsExprNoLet eE = true → v2ObsExprNoLit eE = true →
    HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e →
    lkExprLC eE → TrExprS envInd lkenvTmp lps Δ eE eV →
    (∀ us, us.length = lps.length → okInd us →
      let v := fun i => us.getD i 0
      TrExprCohSub InBound budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp lps v Δ eE ∧
      LkExprLevelsBound InBound budInd envInd lps v eE ∧
      TcInferPreCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp lps v Δ true eE) →
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_tc_infer" [i64, i64] i64 (st, e, ())
      (fun r m' =>
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td'
            lctxN rest F m' ∧
          (r = 0#64 → tmpErr' ≠ 0#32) ∧
          (r ≠ 0#64 → tmpErr' = 0#32 ∧
            v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H' envRaw ed lctxN td' ∧
            ∃ (rE : LkExpr) (rV : VExpr),
              LiveExprIn H' r rE ∧ v2ObsExprNoLet rE = true ∧ lkExprLC rE ∧
              TrExprS envInd lkenvTmp lps Δ rE rV ∧
              ∀ us, us.length = lps.length → okInd us →
                let v := fun i => us.getD i 0
                HasTypeCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
                  Δ.toVCtx eV rV ∧
                ∃ u, InBound (u.eval v) ∧
                  HasTypeCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
                    Δ.toVCtx rV (.sort u))) m) ∧
  -- 10. Compiled `lk_v2_ind_tc_ensure_sort` soundness + cache readiness preservation:
  (∀ {st envRaw stRaw lh ln dty : BitVec 64} {tmpErr : BitVec 32}
      {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
      {lctxN : List (BitVec 64)} {rest : Bag} {pfxNm : LkName} {ngIdx : BitVec 64}
      {Δ : VLCtx} {dtyE : LkExpr} {xV dtyV : VExpr} {F : Mem 64 → Prop} {m : Mem 64},
    v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m →
    V2IndObsEnvTableAligned m ed lkenvTmp →
    v2ObsEnvSlotsMatch H ed lkenvTmp → v2ObsEnvMetaMatch ed lkenvTmp →
    v2ObsEnvNoLet lkenvTmp → v2ObsLctxAllCdeclNoLet H lctxN →
    v2ObsLctxFreshAt pfxNm ngIdx H lctxN → v2ObsLctxNoDup H lctxN →
    v2ObsWireLctxOk InBound budInd envInd lkenvTmp lps okInd H lctxN lh Δ →
    v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H envRaw ed lctxN td →
    (∃ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm ∧ v2ObsLctxFreshAt tdPfxNm td.ngIdx H lctxN) →
    LiveExprIn H dty dtyE → v2ObsExprNoLet dtyE = true →
    HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) dty →
    lkExprLC dtyE → TrExprS envInd lkenvTmp lps Δ dtyE dtyV →
    (∀ us, us.length = lps.length → okInd us →
      let v := fun i => us.getD i 0
      TrExprCohSub InBound budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp lps v Δ dtyE ∧
      HasTypeCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx xV dtyV ∧
      ∃ w, InBound (w.eval v) ∧
        HasTypeCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx dtyV (.sort w)) →
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, dty, ())
      (fun se m' =>
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw lh ln se tmpErr' H H' ext ext' ed td'
            lctxN rest F m' ∧
          (se = 0#64 → tmpErr' ≠ 0#32) ∧
          (se ≠ 0#64 → tmpErr' = 0#32 ∧
            v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H' envRaw ed lctxN td' ∧
            ∃ (uE : LkLevel) (uF : VLevel),
              LiveExprIn H' se (.sort uE) ∧ lkLevelToVLevel lps uE = some uF ∧
              uF.WF lps.length ∧
              ∀ us, us.length = lps.length → okInd us →
                let v := fun i => us.getD i 0
                InBound (uF.eval v) ∧
                HasTypeCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
                  Δ.toVCtx xV (.sort uF))) m)

end

#assert_std3 v2ObsWireCheckPositivitySpec
#assert_std3 v2ObsWire_checkPositivity_of_canon
#assert_std3 v2ObsWireLctxOk
#assert_std3 v2ObsWire_lctxOk_nil
#assert_std3 v2ObsWire_lctxOk_empty
#assert_std3 v2ObsWire_lctxOk_fvar
#assert_std3 v2ObsWire_lctxOk_mono
#assert_std3 v2ObsWire_lctxOk_par
#assert_std3 v2ObsWire_lctxOk_mkLoc
#assert_std3 v2ObsWireS3CacheReady
#assert_std3 v2ObsWireS3TdOkProps
#assert_std3 v2ObsWire_s3CacheReady_to_whnfNoLetReady
#assert_std3 v2ObsWire_s3CacheReady_mono
#assert_std3 v2ObsWire_s3CacheReady_restore
#assert_std3 v2ObsWire_mem_s3CacheReady_transfer
#assert_std3 v2ObsWire_s3CacheReady_push
#assert_std3 ws3TcPreGuard
#assert_std3 ws3TcPostGuard
#assert_std3 ws3TcPostNoLet
#assert_std3 ws3DefEqPreGuard
#assert_std3 ws3DefEqPostGuard
#assert_std3 v2ObsWireS3TcSound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWirePos
