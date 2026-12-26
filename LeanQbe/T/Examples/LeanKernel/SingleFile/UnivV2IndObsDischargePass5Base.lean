/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargePos
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargePass5Tr
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeBuildMinorBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Compiled `SimpleInductV2` Observation Discharge — Stage-5 Passes 5b–5c
(`SingleFile/UnivV2IndObsDischargePass5Base`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`,
`0` `maxHeartbeats`, `0` new `structure`/`inductive`/`class`/`abbrev .*Hyp`) callee specs,
bag/lctx reachability helpers, and constructive walkers for **Pass 5b**
(`v2Obs_pass5b_minorsLoop_walk`) and **Pass 5c** (`v2Obs_pass5c_recTy_walk`) of
`lk_v2_ind_declare_rec` (`v2IndDeclareRecSpec`).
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
    throwError "architecture-specific import leaked into UnivV2IndObsDischargePass5Base: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargePass5Base

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.FC LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone Core.ProofsCoreAlgImplicit
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open SingleFile.Kernel SingleFile.SimpleInductV2
open FullWpL1Env2 FullWpL2Plain FullWpL3Plain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpCtors (lkExprMkAppExtSpec)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn liveLevelsIn_mono_on liveExprIn_liveObjAtH)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundBuild UnivV2SimpleIndSoundRec
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeStOps UnivV2SimpleIndSafePos
open UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeChecks1
open UnivV2SimpleIndSafeCheckCtorsBase UnivV2SimpleIndSafeRecBase
open UnivV2SimpleIndSafeBuildMinorBase
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage1Loop
open UnivV2IndObsStage3Base UnivV2IndObsStage3Walk UnivV2IndObsStage3TeleBase
open UnivV2IndObsStage4 UnivV2IndObsStage5Base
open UnivV2IndObsDischargeL1 UnivV2IndObsDischargePass5Tr
open scoped LeanQbe.T.FC

public section

/-! ## 1. Value-Preserving Pass-5a–5c Callee Specs & Pure-`Prop` Bundle -/

/-- Value-tracking `lk_v2_ind_mk_app_n` spec (pure C0: returns `v2Obs_lkMkAppN fnE argEs`). -/
@[expose] def v2ObsMkAppNValSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, fn, n, argsPtr, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (argPtrs : List (BitVec 64))
      (fnE : LkExpr) (argEs : List LkExpr) (F : Mem 64 → Prop),
      fn ≠ 0#64 ∧ n.toNat ≤ argPtrs.length ∧ argEs.length = n.toNat ∧
      argPtrs.length * 8 < 2 ^ 64 ∧
      LiveExprIn H fn fnE ∧
      (∀ k (_hk : k < n.toNat) (hkl : k < argPtrs.length) (hka : k < argEs.length),
        LiveExprIn H (argPtrs[k]'hkl) (argEs[k]'hka) ∧
        HeapReach H (rcSupp R) (argPtrs[k]'hkl)) ∧
      v2HeapInv H (bagAdd (v2BagOfOptPtr fn) R) ∧
      LkExtFramed ext (array64 argsPtr argPtrs ⋆ F) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 argsPtr argPtrs ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (bagAdd (v2BagOfOptPtr r) R) →
        (r ≠ 0#64 → LiveExprIn H' r (v2Obs_lkMkAppN fnE argEs)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ array64 argsPtr argPtrs ⋆ F) m' →
        Q (r, ()) m'

/-- Value-tracking `lk_lctx_mk_pi` spec (pure C0: returns `v2ObsMkPiReal fids decls bodyE`
matching real compiled `lk_lctx_mk_pi(..., remDead = 0)` on `v2ObsLctxNoDup` chains!). -/
@[expose] def v2ObsLctxMkPiValSpec : Spec [i64, i64, i64, i64, i64, i32] [i64] :=
  fun (rt, lctx, n, fvsPtr, body, _, ()) m Q _ =>
    ∃ (lh ln lp : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag)
      (lctxNodes fvPtrs : List (BitVec 64)) (fids : List LkName) (domEs : List LkExpr)
      (bodyE : LkExpr) (F : Mem 64 → Prop),
      lctx ≠ 0#64 ∧ n.toNat ≤ fvPtrs.length ∧ fids.length = n.toNat ∧ domEs.length = n.toNat ∧
      fvPtrs.length * 8 < 2 ^ 64 ∧
      LiveLctxChainMemSafe H lctxNodes lh ∧ v2ObsLctxNoDup H lctxNodes ∧
      LiveExprIn H body bodyE ∧ HeapReach H (rcSupp R) body ∧
      (∀ k (_hk : k < n.toNat) (hkl : k < fvPtrs.length) (hkf : k < fids.length)
          (hkd : k < domEs.length),
        LiveExprIn H (fvPtrs[k]'hkl) (.fvar (fids[k]'hkf)) ∧
        v2ObsLctxFvarTy H lctxNodes (fids[k]'hkf) (domEs[k]'hkd) ∧
        HeapReach H (rcSupp R) (fvPtrs[k]'hkl)) ∧
      v2HeapInv H (bagAdd (v2BagOfOptPtr lh) R) ∧
      LkExtFramed ext (sfLocalCtxMem lctx lh ln lp ⋆ array64 fvsPtr fvPtrs ⋆ F) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       sfLocalCtxMem lctx lh ln lp ⋆ array64 fvsPtr fvPtrs ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R))) H H' →
        v2HeapInv H' (if r = 0#64 then bagAdd (v2BagOfOptPtr lh) R
          else rcAdd1 (bagAdd (v2BagOfOptPtr lh) R) r) →
        (r ≠ 0#64 → ∃ decls : List (LkName × LkExpr × LkBinderInfo),
          decls.length = n.toNat ∧
          (∀ k (hk : k < decls.length) (hkd : k < domEs.length), (decls[k]'hk).2.1 = domEs[k]'hkd) ∧
          LiveExprIn H' r (v2ObsMkPiReal fids decls bodyE)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
         sfLocalCtxMem lctx lh ln lp ⋆ array64 fvsPtr fvPtrs ⋆ F) m' → Q (r, ()) m'

/-- Value-tracking `lk_lctx_mk_cdecl_fresh` spec (pure C0: records exact `v2ObsLctxFvarTy`,
freshness `v2ObsLctxFreshAt`, and uniqueness `v2ObsLctxNoDup` — 100% discharged from real compiled
`sfCanonΓL1`!). -/
@[expose] def v2ObsLctxMkCdeclValSpec : Spec [i64, i64, i64, i64, i64, i32] [i64] :=
  fun (rt, lctx, ng, userName, typeP, _, ()) m Q _ =>
    ∃ (lh ln lp ngPfx ngIdx : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag)
      (lctxNodes : List (BitVec 64)) (pfxNm uNm : LkName) (tyE : LkExpr) (F : Mem 64 → Prop),
      lctx ≠ 0#64 ∧ ng ≠ 0#64 ∧ ngIdx.toNat < 0xFFFFFFFF ∧
      LiveLctxChainMemSafe H lctxNodes lh ∧
      LiveNameIn H ngPfx pfxNm ∧
      v2ObsLctxFreshAt pfxNm ngIdx H lctxNodes ∧ v2ObsLctxNoDup H lctxNodes ∧
      LiveNameIn H userName uNm ∧ HeapReach H (rcSupp R) userName ∧
      LiveExprIn H typeP tyE ∧ HeapReach H (rcSupp R) typeP ∧
      v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R)) ∧
      LkExtFramed ext (sfLocalCtxMem lctx lh ln lp ⋆ sfNameGenMem ng ngPfx ngIdx ⋆ F) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       sfLocalCtxMem lctx lh ln lp ⋆ sfNameGenMem ng ngPfx ngIdx ⋆ F) m ∧
      ∀ (fv lh' ln' ng' : BitVec 64) (H' : LkHeapMap) (lctxN' : List (BitVec 64)) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) R)))) H H' →
        (ng' = ngIdx ∨ ng' = ngIdx + 1#64) →
        LiveLctxChainMemSafe H' lctxN' lh' →
        v2ObsLctxFreshAt pfxNm ng' H' lctxN' →
        v2ObsLctxNoDup H' lctxN' →
        v2HeapInv H' (bagAdd (v2BagOfOptPtr fv)
          (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) R))) →
        (fv = 0#64 → lh' = lh ∧ lctxN' = lctxNodes) →
        (fv ≠ 0#64 → ∃ fid, LiveExprIn H' fv (.fvar fid) ∧ lctxN' = lh' :: lctxNodes ∧
          v2FvarInLctx H' lctxN' fid ∧ v2ObsLctxFvarTy H' lctxN' fid tyE ∧
          (∀ fid' ty', v2ObsLctxFvarTy H lctxNodes fid' ty' → fid' ≠ fid)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
         sfLocalCtxMem lctx lh' ln' lp ⋆ sfNameGenMem ng ngPfx ng' ⋆ F) m' →
        Q (fv, ()) m'

/-- Honest Pass-5a `lk_v2_ind_tc_whnf` spec on syntactic Pi-sort spines (`v2ObsIsPiSort eE = true`,
hitting real compiled `lean__tc_whnf`'s instant easy-tag fast path — 100% discharged from real
compiled `sfV2IndCanonPreEnv` with `0` semantic hypotheses!). -/
@[expose] def v2ObsPass5WhnfSpec (env : Spec.VEnv) (lps : List LkName) (lkIt : LkInductiveType)
    (params indices : List VExpr) (resLvl : VLevel) (vCtors : List VInductCtor)
    (isKB hasLEB : Bool) (rt pool : BitVec 64) : Spec [i64, i64] [i64] :=
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  fun (st, e, ()) m Q _ =>
    ∃ (envRaw stRaw lh ln : BitVec 64) (tmpErr : BitVec 32)
      (H : LkHeapMap) (ext : AllocMap) (ed : LkDecodeEnvData) (td : LkDecodeTcStateData)
      (lctxN : List (BitVec 64)) (rest : Bag) (lkenv4 : LkEnv) (lpsRec : List LkName)
      (Δ : VLCtx) (eE : LkExpr) (eV : VExpr) (F : Mem 64 → Prop),
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m ∧
      LiveExprIn H e eE ∧ v2ObsIsPiSort eE = true ∧ eE.structLooseBVarRange = 0 ∧
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e ∧
      TrExprS (vd.addIndTypes env) lkenv4 lpsRec Δ eE eV ∧
      ∀ (r : BitVec 64) (tmpErr' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
        v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td' lctxN rest F m' →
        (r = 0#64 → tmpErr' ≠ 0#32) →
        (r ≠ 0#64 → tmpErr' = 0#32 ∧ ∃ rE, LiveExprIn H' r rE ∧
          v2ObsIsPiSort rE = true ∧ rE.structLooseBVarRange = 0 ∧
          TrExprS (vd.addIndTypes env) lkenv4 lpsRec Δ rE eV) →
        Q (r, ()) m'

/-- Value-tracking `lk_v2_ind_build_minor` spec extending `lkV2IndBuildMinorSpec` with read-only
`ed0.bag` preservation, `v2ObsLctxFreshAt`/`v2ObsLctxNoDup`, AND exact minor-type
`v2ObsLctxFvarTy` + `TrExprS` against `vd.minorTele[j]`! -/
@[expose] def v2ObsBuildMinorSpec (env : Spec.VEnv) (lps : List LkName) (lkIt : LkInductiveType)
    (params indices : List VExpr) (resLvl : VLevel) (vCtors : List VInductCtor)
    (isKB hasLEB : Bool) (rt pool : BitVec 64) : Spec [i64, i64, i64] [i64] :=
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  fun (st, cnstr, ihStr, ()) m Q _ =>
    ∃ (envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices levels recNm mC nMin
        tmpFv : BitVec 64) (tmpErr0 : BitVec 32)
      (par ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 lctxNodes : List (BitVec 64))
      (H0 : LkHeapMap) (ext0 : AllocMap) (ed0 : LkDecodeEnvData) (td0 : LkDecodeTcStateData)
      (rest : Bag) (indNm pfxNm mCFid : LkName) (indConstE : LkExpr) (lvlUs : List LkLevel)
      (c0 : LkConstructor) (vC : VInductCtor) (ihBs : List UInt8) (lkenv4 : LkEnv)
      (lpsRec parFids minFids : List LkName)
      (Δcur : VLCtx) (j : Nat) (hjm : j < vd.minorTele.length) (F : Mem 64 → Prop),
      let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
      let paramsRec := params.map vd.shiftRec
      st + 192#64 ≠ 0#64 ∧ st + 2352#64 ≠ 0#64 ∧ st + 2480#64 ≠ 0#64 ∧
      nparams.toNat ≤ 16 ∧ nindices.toNat ≤ 16 ∧
      nparams.toNat = params.length ∧ nindices.toNat = indices.length ∧
      par.length = 16 ∧ ta0.length = 32 ∧ minors.length = 64 ∧
      ti0.length = 16 ∧ ui0.length = 16 ∧ bu0.length = 64 ∧ uv0.length = 64 ∧
      vv0.length = 64 ∧ xs0.length = 32 ∧
      ngIdx0.toNat + 20000 ≤ 0xFFFFFFFF ∧
      nparams.toNat ≤ v2ForallArity c0.type ∧ v2ForallArity c0.type ≤ nparams.toNat + 64 ∧
      lkIt.ctors[j]? = some c0 ∧ vCtors[j]? = some vC ∧
      lkNameToVName c0.name = vC.name ∧ lps.Nodup ∧ (vd.addIndTypes env).Closed ∧
      TrExprS (vd.addIndTypes env) lkenv4 lps .empty c0.type (vd.ctorTypeExpr vIt vC) ∧
      ((hasLEB = false ∧ lpsRec = lps) ∨
       (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps)) ∧
      indNm = lkIt.name ∧ indConstE = .const lkIt.name (lps.map LkLevel.param) ∧
      lvlUs = lps.map LkLevel.param ∧
      parFids.length = params.length ∧ minFids.length = j ∧
      (parFids ++ [mCFid] ++ minFids).Nodup ∧
      (∀ f ∈ parFids ++ [mCFid] ++ minFids, ∃ tyE, v2ObsLctxFvarTy H0 lctxNodes f tyE) ∧
      Δcur = v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
        (vd.motiveBase vIt)) minFids (vd.minorTele.take j) ∧
      LkConstructor.Realizes H0 LkPersistMap.empty c0 cnstr ∧ HeapReach H0 (rcSupp Rkeep) cnstr ∧
      LiveStrIn H0 ihStr ihBs ∧ HeapReach H0 (rcSupp Rkeep) ihStr ∧
      LiveNameIn H0 indName indNm ∧ HeapReach H0 (rcSupp Rkeep) indName ∧
      LiveExprIn H0 indConst indConstE ∧ HeapReach H0 (rcSupp Rkeep) indConst ∧
      LiveLevelsIn H0 levels lvlUs ∧ (∀ u ∈ lvlUs, u.DepthBounded) ∧
      HeapReach H0 (rcSupp Rkeep) levels ∧
      LiveExprIn H0 mC (.fvar mCFid) ∧ HeapReach H0 (rcSupp Rkeep) mC ∧
      LiveNameIn H0 ngPfx pfxNm ∧
      v2ObsLctxFreshAt pfxNm ngIdx0 H0 lctxNodes ∧ v2ObsLctxNoDup H0 lctxNodes ∧
      (∀ k (_hk : k < nparams.toNat) (hkl : k < par.length) (hkf : k < parFids.length),
        LiveExprIn H0 (par[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
        HeapReach H0 (rcSupp Rkeep) (par[k]'hkl)) ∧
      V2IndObsEnvTableAligned m ed0 lkenv4 ∧
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr0 H0 ext0 ed0 td0 lctxNodes
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices par ta0
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F)) m ∧
      ∀ (mfv lh' ln' ng' : BitVec 64) (te' : BitVec 32)
        (ta' ti' ui' bu' uv' vv' xs' lctxN' : List (BitVec 64))
        (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
        ta'.length = 32 → ti'.length = 16 → ui'.length = 16 → bu'.length = 64 →
        uv'.length = 64 → vv'.length = 64 → xs'.length = 32 →
        ng'.toNat ≤ ngIdx0.toNat + 20000 →
        LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag Rkeep))) H0 H' →
        v2ObsLctxFreshAt pfxNm ng' H' lctxN' →
        v2ObsLctxNoDup H' lctxN' →
        (mfv = 0#64 → te' ≠ 0#32 ∧ lh' = lh ∧ lctxN' = lctxNodes) →
        (mfv ≠ 0#64 → ∃ fid domE, LiveExprIn H' mfv (.fvar fid) ∧ lctxN' = lh' :: lctxNodes ∧
          v2FvarInLctx H' lctxN' fid ∧ v2ObsLctxFvarTy H' lctxN' fid domE ∧
          (∀ fid' ty', v2ObsLctxFvarTy H0 lctxNodes fid' ty' → fid' ≠ fid) ∧
          TrExprS (vd.addIndTypes env) lkenv4 lpsRec Δcur domE (vd.minorTele[j]'hjm)) →
        v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' ed0 td' lctxN'
          (bagAdd (v2BagOfOptPtr mfv) (bagAdd (v2BagOfOptPtr ngPfx) rest))
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta'
            (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti' ui' bu' uv' vv' xs' F))
          m' →
        Q (mfv, ()) m'

/-- `lk_expr_infer_implicit(rt, e, strict)` over `v2HeapInv` + `LkTwoZoneExtInv`, tracking
`v2ObsBiEq` (so `v2Obs_trExprS_biEq` applies directly — 100% discharged from real compiled
`sfCanonΓL1_has_v2_expr_infer_implicit_biEq`!). -/
@[expose] def v2ObsInferImplicitSpec : Spec [i64, i64, i32] [i64] :=
  fun (rt, e, _, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (eE : LkExpr) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧
      LiveExprIn H e eE ∧ HeapReach H (rcSupp R) e ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧ v2ObsBiEq eE rE) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

/-- Pure-`Prop` Stage-5 Passes 5a–5c callee bundle (NO `hPass5ac`, NO vacuous `rt5E` catch-all,
NO new `structure`/`inductive`/`class`/`abbrev .*Hyp`, ZERO `hSpecTriv`!). -/
@[expose] def V2IndObsPass5Callees (env : Spec.VEnv) (_lkenv : LkEnv) (rt pool : BitVec 64)
    (lps : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
    (resLvl : VLevel) (vCtors : List VInductCtor) (isKB hasLEB : Bool) (Γc : Env) : Prop :=
  V2IndObsStage4Callees rt pool Γc ∧
  Γc.Has "lk_v2_ind_declare_rec" (v2IndDeclareRecSpec Γc) ∧
  Γc.Has "lk_list_cons" (v2ListConsSpec (fun H p u => LiveLevelIn H p u)) ∧
  Γc.Has "lk_list_cons"
    (v2ListConsSpec (fun H p r => LkRecursorRule.Realizes H LkPersistMap.empty r p)) ∧
  Γc.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec ∧
  Γc.Has "lk_v2_ind_build_rule" (v2ObsBuildRuleSpec rt pool) ∧
  Γc.Has "lk_rec_val_mk" v2RecValMkSpec ∧
  Γc.Has "lk_rec_val_finish" v2ObsRecValFinishSpec ∧
  Γc.Has "lk_cinfo_mk_rec"
    (v2CinfoMkSpec (fun H v p => LkRecursorVal.Realizes H LkPersistMap.empty v p)
      LkConstInfo.recInfo) ∧
  Γc.Has "lk_v2_ind_tc_whnf"
    (v2ObsPass5WhnfSpec env lps lkIt params indices resLvl vCtors isKB hasLEB rt pool) ∧
  Γc.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForValSpec ∧
  Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec ∧
  Γc.Has "lk_v2_ind_mk_app_n" v2ObsMkAppNValSpec ∧
  Γc.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameSpec ∧
  Γc.Has "lk_v2_ind_mk_short_str" lkV2IndMkShortStrSpec ∧
  Γc.Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclValSpec ∧
  Γc.Has "lk_expr_mk_sort" v2ExprMkSortSpec ∧
  Γc.Has "lk_expr_mk_app" lkExprMkAppExtSpec ∧
  Γc.Has "lk_lctx_mk_pi" v2ObsLctxMkPiValSpec ∧
  Γc.Has "lk_v2_ind_build_minor"
    (v2ObsBuildMinorSpec env lps lkIt params indices resLvl vCtors isKB hasLEB rt pool) ∧
  Γc.Has "lk_expr_infer_implicit" v2ObsInferImplicitSpec

/-! ## 2. Shared Pass-5 Helpers (`lctx` Push Reachability, `decOpt`, `inferImp`, `mkLocalFor`) -/

/-- When a fresh `lctx` node `lh'` is pushed onto `lctxN` (with head `lh`), `lh` itself is
reachable from `lh'` in `H'`! -/
theorem v2Obs_p5_lctx_push_reach {H H' : LkHeapMap} {lh lh' : BitVec 64}
    {lctxN lctxN' : List (BitVec 64)} {R : Bag}
    (hLc : LiveLctxChainMemSafe H lctxN lh)
    (hPush : lctxN' = lh' :: lctxN)
    (hLc' : LiveLctxChainMemSafe H' lctxN' lh') :
    HeapReach H' (rcSupp (bagAdd (v2BagOfOptPtr lh') R)) lh := by
  subst hPush
  cases hLc' with
  | @cons _ dp np _ _ _ hc' _ hRest =>
    have hEq : np = lh := by
      cases hLc with
      | nil => cases hRest; rfl
      | cons _ _ _ _ => cases hRest; rfl
    have ⟨eN, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc' (k := 1) (by simp) (by simp)
    rw [← hEq]
    exact TwoZoneReach.step (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc'.1]
      simp only [bagSingle, ↓reduceIte]; omega)) eN

/-- Lift `HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R1)) p` across a single `lctx` push
`lctxN' = lh' :: lctxN` and heap extension `H ⊑ H'`. -/
theorem v2Obs_p5_lift_lctx_push {H H' : LkHeapMap} {lh lh' : BitVec 64}
    {lctxN lctxN' : List (BitVec 64)} {R1 R2 : Bag}
    (hSub : ∀ q, rcSupp R1 q → rcSupp R2 q)
    (hLc : LiveLctxChainMemSafe H lctxN lh)
    (hPush : lctxN' = lh' :: lctxN)
    (hLc' : LiveLctxChainMemSafe H' lctxN' lh')
    (hLe : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R1))) H H') :
    ∀ p, HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R1)) p →
      HeapReach H' (rcSupp (bagAdd (v2BagOfOptPtr lh') R2)) p := by
  intro p hp
  induction hp with
  | root hq =>
    rename_i q
    by_cases hql : q = lh
    · subst hql; exact v2Obs_p5_lctx_push_reach hLc hPush hLc'
    · refine TwoZoneReach.root ?_
      have hqR1 : rcSupp R1 q := by
        show 0 < R1 q
        simp only [rcSupp, bagAdd, v2BagOfOptPtr] at hq
        by_cases h0 : lh = 0#64
        · rw [ite_eq_left h0] at hq; simp only [bagEmpty] at hq; omega
        · rw [ite_eq_right h0] at hq; simp only [bagSingle, ite_eq_right hql] at hq; omega
      have hqR2 := hSub q hqR1
      simp only [rcSupp, bagAdd] at hqR2 ⊢; omega
  | @step x y hrx hxy ih =>
    rcases hxy with ⟨tag, objs, sc, hc, hmem⟩ |
      ⟨elems, ⟨hx0, hns, ⟨o, ac, ho, ht, hpay⟩ | ⟨_, _, _, hpe, _⟩⟩, hmem⟩
    · exact TwoZoneReach.step ih (Or.inl ⟨tag, objs, sc,
        lkTwoZoneCtor_monoOn hLe.to_lkHeapMonoOn hrx hc, hmem⟩)
    · obtain ⟨o', ho', hpay', ht', _, _⟩ := hLe x o hrx ho
      exact TwoZoneReach.step ih (Or.inr ⟨elems,
        ⟨hx0, hns, Or.inl ⟨o', ac, ho', (congrArg BitVec.toNat ht').trans ht,
          hpay'.trans hpay⟩⟩, hmem⟩)
    · cases hpe

/-- Drop a zero pointer from the left of `bagAdd`. -/
theorem v2Obs_p5_bagAdd_zero_left (R : Bag) :
    bagAdd (v2BagOfOptPtr 0#64) R = R := by
  funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega

/-- Append one element to `v2BagOfArrPrefix` after `List.set`. -/
theorem v2Obs_p5_bagArr_set_append {arr : List (BitVec 64)} {n : Nat} {x : BitVec 64}
    (hlt : n < arr.length) :
    v2BagOfArrPrefix (n + 1) (arr.set n x) =
      bagAdd (v2BagOfOptPtr x) (v2BagOfArrPrefix n arr) := by
  funext q; exact v2_bagOfArrPrefix_set_append hlt q

/-- Step `v2IndDecOpt` over `v2IndTcPre`. -/
theorem v2Obs_p5_decOpt_step {Γc : Env}
    {st rt pool envRaw stRaw lh ln p : BitVec 64} {te : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    {k : Mem 64 → Prop}
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr p) rest) F m)
    (hK : ∀ H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H H' →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN rest F m' → k m') :
    v2IndDecOpt Γc rt p k m := by
  unfold v2IndDecOpt
  by_cases hp0 : p ≠ 0#64
  · rw [ite_eq_left hp0]
    exact ⟨_, v2_pos_dec_extra_step hDec hp0 hPre fun _ H' m' hle hPre' => hK H' m' hle hPre',
      fun _ _ h => h⟩
  · rw [ite_eq_right hp0]
    have hpEq : p = 0#64 := Classical.not_not.mp hp0
    subst hpEq
    exact hK H m (LkHeapLeOn.refl _ H) (v2Obs_p5_bagAdd_zero_left rest ▸ hPre)

/-- Step `lk_expr_infer_implicit` with exact `v2ObsBiEq` tracking over `v2IndTcPre`. -/
theorem v2Obs_p5_inferImp_step {Γc : Env}
    {st rt pool envRaw stRaw lh ln e : BitVec 64} {te flag : BitVec 32} {eE : LkExpr}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hInfImp : Γc.Has "lk_expr_infer_implicit" v2ObsInferImplicitSpec)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m)
    (he : LiveExprIn H e eE)
    (heR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) e)
    (hQ : ∀ r H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H H' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧ v2ObsBiEq eE rE) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN
        (bagAdd (v2BagOfOptPtr r) rest) F m' → Q (r, ()) m') :
    Γc "lk_expr_infer_implicit" [i64, i64, i32] [i64] (rt, e, flag, ()) m Q
      (fun _ _ _ _ => False) := by
  apply hInfImp
  let Rbase := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
  refine ⟨H, ext, Rbase, eE, v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td F,
    hPre.2.2.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.2.2.2.1, he, heR, hPre.2.2.2.2.2.2.2.2.2.2.2,
    fun r H' m' hle hInv' hrE hm' => ?_⟩
  have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr r) rest)))) := by
    by_cases hr0 : r = 0#64
    · subst hr0; rw [ite_eq_left rfl] at hInv'
      have hEq : Rbase = bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr 0#64) rest))) := by
        funext q; simp only [Rbase, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
      exact hEq ▸ hInv'
    · rw [ite_eq_right hr0] at hInv'
      have hEq : rcAdd1 Rbase r = bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr r) rest))) := by
        funext q; simp only [Rbase, rcAdd1, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hr0]; simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv'
  exact hQ r H' m' hle hrE (v2_cc_tcPre_of_baseStep hPre hle hInv'' hm')

/-- Lift `v2ObsLctxFvarTy H lctxN fid tyE` across a single `lctx` push `lctxN' = lh' :: lctxN`
and heap extension `H ⊑ H'`! -/
theorem v2Obs_p5_lctxFvarTy_push {H H' : LkHeapMap} {R : BitVec 64 → Prop}
    {lh lh' : BitVec 64} {lctxN lctxN' : List (BitVec 64)} {fid : LkName} {tyE : LkExpr}
    (hle : LkHeapLeOn (HeapReach H R) H H')
    (hLctx : LiveLctxChainMemSafe H lctxN lh)
    (hLhR : lh ≠ 1#64 → HeapReach H R lh)
    (hPush : lctxN' = lh' :: lctxN)
    (hTy : v2ObsLctxFvarTy H lctxN fid tyE) :
    v2ObsLctxFvarTy H' lctxN' fid tyE := by
  obtain ⟨p, dp, np, idxp, fidp, unp, typ, idx, un, bi, hp, hcP, hcD, h1, h2, h3, h4⟩ :=
    v2ObsLctxFvarTy_mono hle hLctx hLhR hTy
  exact ⟨p, dp, np, idxp, fidp, unp, typ, idx, un, bi,
    hPush ▸ List.mem_cons_of_mem _ hp, hcP, hcD, h1, h2, h3, h4⟩

/-- Step `lk_v2_ind_mk_app_n` with exact `v2Obs_lkMkAppN` value tracking over `v2IndTcPre`. -/
theorem v2Obs_p5_mkAppN_val_step {Γc : Env}
    {st rt pool envRaw stRaw lh ln fn argsPtr n : BitVec 64} {te : BitVec 32}
    {argPtrs lctxN : List (BitVec 64)} {fnE : LkExpr} {argEs : List LkExpr}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {F Frest : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hMkAppN : Γc.Has "lk_v2_ind_mk_app_n" v2ObsMkAppNValSpec)
    (hFnNe : fn ≠ 0#64) (hLeN : n.toNat ≤ argPtrs.length) (hArgELen : argEs.length = n.toNat)
    (hFit : argPtrs.length * 8 < 2 ^ 64)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr fn) rest) F m)
    (hFnL : LiveExprIn H fn fnE)
    (hArgs : ∀ k (_hk : k < n.toNat) (hkl : k < argPtrs.length) (hka : k < argEs.length),
      LiveExprIn H (argPtrs[k]'hkl) (argEs[k]'hka) ∧
      HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))))
        (argPtrs[k]'hkl))
    (hSplit : ∀ mx, v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td F mx ↔
      (array64 argsPtr argPtrs ⋆ Frest) mx)
    (hQ : ∀ r H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H H' →
      (r ≠ 0#64 → LiveExprIn H' r (v2Obs_lkMkAppN fnE argEs)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN
        (bagAdd (v2BagOfOptPtr r) rest) F m' → Q (r, ()) m') :
    Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] [i64] (rt, fn, n, argsPtr, ()) m Q
      (fun _ _ _ _ => False) := by
  apply hMkAppN
  let Rkeep := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
  have hInvS : v2HeapInv H (bagAdd (v2BagOfOptPtr fn) Rkeep) := by
    have hEq : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr fn) rest))) = bagAdd (v2BagOfOptPtr fn) Rkeep := by
      funext q; simp only [Rkeep, bagAdd]; omega
    exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
  refine ⟨H, ext, Rkeep, argPtrs, fnE, argEs, Frest, hFnNe, hLeN, hArgELen, hFit, hFnL, hArgs,
    hInvS, fun q c hq mx hmx => hPre.2.2.2.2.2.2.2.2.2.2.1 q c hq mx ((hSplit mx).mpr hmx),
    (by fperm (sep_mono (fun mx => (hSplit mx).mp) (by fperm hPre.2.2.2.2.2.2.2.2.2.2.2))),
    fun r H' m' hle hInv' hrL hm' => ?_⟩
  have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr r) rest)))) := by
    have hEq : bagAdd (v2BagOfOptPtr r) Rkeep = bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr r) rest))) := by
      funext q; simp only [Rkeep, bagAdd]; omega
    exact hEq ▸ hInv'
  have hm'' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td F) m' := by
    fperm (sep_mono (fun mx => (hSplit mx).mpr) (by fperm hm'))
  exact hQ r H' m' hle hrL (v2_cc_tcPre_of_baseStep hPre hle hInv'' hm'')

/-- Step `lk_lctx_mk_pi` with exact `v2ObsMkPiReal` value tracking over `v2IndTcPre`. -/
theorem v2Obs_p5_mkPi_val_step {Γc : Env}
    {st rt pool envRaw stRaw lh ln n fvsPtr body : BitVec 64} {te : BitVec 32}
    {fvPtrs lctxN : List (BitVec 64)} {fids : List LkName} {domEs : List LkExpr} {bodyE : LkExpr}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {F Frest : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hMkPi : Γc.Has "lk_lctx_mk_pi" v2ObsLctxMkPiValSpec)
    (hLeN : n.toNat ≤ fvPtrs.length) (hFidL : fids.length = n.toNat)
    (hDomL : domEs.length = n.toNat) (hFit : fvPtrs.length * 8 < 2 ^ 64)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m)
    (hNdL : v2ObsLctxNoDup H lctxN)
    (hBdL : LiveExprIn H body bodyE)
    (hBdR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag rest))) body)
    (hFvs : ∀ k (_hk : k < n.toNat) (hkl : k < fvPtrs.length) (hkf : k < fids.length)
        (hkd : k < domEs.length),
      LiveExprIn H (fvPtrs[k]'hkl) (.fvar (fids[k]'hkf)) ∧
      v2ObsLctxFvarTy H lctxN (fids[k]'hkf) (domEs[k]'hkd) ∧
      HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag rest))) (fvPtrs[k]'hkl))
    (hSplit : ∀ mx, v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td F mx ↔
      (sfLocalCtxMem (st + 168#64) lh ln pool ⋆ array64 fvsPtr fvPtrs ⋆ Frest) mx)
    (hQ : ∀ r H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H H' →
      (r ≠ 0#64 → ∃ decls : List (LkName × LkExpr × LkBinderInfo),
        decls.length = n.toNat ∧
        (∀ k (hk : k < decls.length) (hkd : k < domEs.length), (decls[k]'hk).2.1 = domEs[k]'hkd) ∧
        LiveExprIn H' r (v2ObsMkPiReal fids decls bodyE)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN
        (bagAdd (v2BagOfOptPtr r) rest) F m' → Q (r, ()) m') :
    Γc "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] [i64]
      (rt, st + 168#64, n, fvsPtr, body, 0#32, ()) m Q (fun _ _ _ _ => False) := by
  apply hMkPi
  let Rnon := bagAdd td.bag (bagAdd ed.bag rest)
  have hInvS : v2HeapInv H (bagAdd (v2BagOfOptPtr lh) Rnon) := by
    have hEq : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)) =
        bagAdd (v2BagOfOptPtr lh) Rnon := by
      funext q; simp only [Rnon, bagAdd]; omega
    exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
  refine ⟨lh, ln, pool, H, ext, Rnon, lctxN, fvPtrs, fids, domEs, bodyE, Frest,
    hPre.2.2.1, hLeN, hFidL, hDomL, hFit, hPre.2.2.2.2.2.2.2.1, hNdL, hBdL, hBdR, hFvs, hInvS,
    fun q c hq mx hmx => hPre.2.2.2.2.2.2.2.2.2.2.1 q c hq mx ((hSplit mx).mpr hmx),
    (by fperm (sep_mono (fun mx => (hSplit mx).mp) (by fperm hPre.2.2.2.2.2.2.2.2.2.2.2))),
    fun r H' m' hle hInv' hrL hm' => ?_⟩
  have hle' : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) rest))))) H H' :=
    hle.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rnon, rcSupp, bagAdd] at hq ⊢; omega) hp
  have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr r) rest)))) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0] at hInv'
      have hEq : bagAdd (v2BagOfOptPtr lh) Rnon = bagAdd td.bag (bagAdd ed.bag
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr r) rest))) := by
        funext q; subst hr0; simp only [Rnon, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
      exact hEq ▸ hInv'
    · rw [ite_eq_right hr0] at hInv'
      have hEq : rcAdd1 (bagAdd (v2BagOfOptPtr lh) Rnon) r = bagAdd td.bag (bagAdd ed.bag
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr r) rest))) := by
        funext q; simp only [Rnon, rcAdd1, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hr0]; simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv'
  have hm'' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td F) m' := by
    fperm (sep_mono (fun mx => (hSplit mx).mpr) (by fperm hm'))
  exact hQ r H' m' hle' hrL (v2_cc_tcPre_of_baseStep hPre hle' hInv'' hm'')

/-- Step `lk_lctx_mk_cdecl_fresh` with exact `v2ObsLctxFvarTy` + freshness tracking over
`v2IndTcPre` + `v2IndPosExtraMem`. -/
theorem v2Obs_p5_mkCdecl_val_step {Γc : Env}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx nindices
      userName typeP : BitVec 64} {te : BitVec 32} {par ta : List (BitVec 64)}
    {pfxNm uNm : LkName} {tyE : LkExpr}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hMkCd : Γc.Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclValSpec)
    (hNgNe : st + 192#64 ≠ 0#64) (hNgLt : ngIdx.toNat < 0xFFFFFFFF)
    (hPfx : LiveNameIn H ngPfx pfxNm)
    (hFrL : v2ObsLctxFreshAt pfxNm ngIdx H lctxN) (hNdL : v2ObsLctxNoDup H lctxN)
    (hUn : LiveNameIn H userName uNm)
    (hUnR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag rest))) userName)
    (hTy : LiveExprIn H typeP tyE)
    (hTyR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag rest))) typeP)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) rest)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta F) m)
    (hQ : ∀ fv H' lh' ln' ng' lctxN' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H H' →
      (ng' = ngIdx ∨ ng' = ngIdx + 1#64) →
      v2ObsLctxFreshAt pfxNm ng' H' lctxN' →
      v2ObsLctxNoDup H' lctxN' →
      (fv = 0#64 → lh' = lh ∧ lctxN' = lctxN) →
      (fv ≠ 0#64 → ∃ fid, LiveExprIn H' fv (.fvar fid) ∧ lctxN' = lh' :: lctxN ∧
        v2FvarInLctx H' lctxN' fid ∧ v2ObsLctxFvarTy H' lctxN' fid tyE ∧
        (∀ fid' ty', v2ObsLctxFvarTy H lctxN fid' ty' → fid' ≠ fid)) →
      v2IndTcPre st rt pool envRaw stRaw lh' ln' te H' ext ed td lctxN'
        (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta F) m' →
      Q (fv, ()) m') :
    Γc "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] [i64]
      (rt, st + 168#64, st + 192#64, userName, typeP, 0#32, ()) m Q (fun _ _ _ _ => False) := by
  apply hMkCd
  obtain ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, hLctx, hInv, hSp, hFr, hm⟩ := hPre
  let Rnon := bagAdd td.bag (bagAdd ed.bag rest)
  let Frest := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
    cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
    cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆ F ⋆
    td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw
  have hInvS : v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rnon)) := by
    have hEq : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) =
        bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rnon) := by
      funext q; simp only [Rnon, bagAdd]; omega
    exact hEq ▸ hInv
  refine ⟨lh, ln, pool, ngPfx, ngIdx, H, ext, Rnon, lctxN, pfxNm, uNm, tyE, Frest,
    hLctxNe, hNgNe, hNgLt, hLctx, hPfx, hFrL, hNdL, hUn, hUnR, hTy, hTyR, hInvS,
    fun q c hq mx hmx => hFr q c hq mx (by
      dsimp only [Frest] at hmx; unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
      fperm hmx),
    by dsimp only [Frest]; unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm,
    fun fv lh' ln' ng' H' lctxN' m' hle hng hLctx' hFrL' hNdL' hInv' hFv0 hFvNe hm' => ?_⟩
  have hle' : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H H' :=
    hle.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, Rnon, bagAdd] at hq ⊢; omega) hp
  have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) := by
    have hEq : bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr lh')
        (bagAdd (v2BagOfOptPtr ngPfx) Rnon)) =
        bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh')
          (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest)))) := by
      funext q; simp only [Rnon, bagAdd]; omega
    exact hEq ▸ hInv'
  have hEnv' := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
    (lkDecodePreservesOn_of_heapLeOn (hle'.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) (fun _ _ _ h => h)) hInv''.1.1
  have hTc' := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc
    (lkDecodePreservesOn_of_heapLeOn (hle'.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) (fun _ _ _ h => h))
  have hAr' := v2_pos_envRecArityOk_mono (R := bagEmpty) hEnv hAr hInv''.1.1
    (hle'.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega) hp)
  have hSp' : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' te
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta F)) :=
    v2Obs_extSplit_dom_eq hSp fun q mx hmx h0 =>
      v2Obs_cell64_dom_eq (st + 168#64) lh lh'
        (F := cell64 (st + 176#64) ln' ⋆ cell64 (st + 200#64) ng' ⋆
          cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
          cell64 (st + 184#64) pool ⋆ sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
          cell64 (st + 104#64) indConst ⋆ cell64 (st + 192#64) ngPfx ⋆
          cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
          array64 (st + 2096#64) ta ⋆ F) mx
        (by unfold v2IndTcOuterMem v2IndPosExtraMem sfLocalCtxMem sfNameGenMem at hmx
            rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
              BitVec.add_assoc st 192#64 8#64,
              show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
              show (168#64 : BitVec 64) + 16#64 = 184#64 by decide,
              show (192#64 : BitVec 64) + 8#64 = 200#64 by decide] at hmx; fperm hmx)
        fun mA hmA =>
        v2Obs_cell64_dom_eq (st + 176#64) ln ln'
          (F := cell64 (st + 168#64) lh ⋆ cell64 (st + 200#64) ng' ⋆
            cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
            cell64 (st + 184#64) pool ⋆ sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
            cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
            cell64 (st + 104#64) indConst ⋆ cell64 (st + 192#64) ngPfx ⋆
            cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
            array64 (st + 2096#64) ta ⋆ F) mA (by fperm hmA) fun mB hmB =>
          v2Obs_cell64_dom_eq (st + 200#64) ngIdx ng'
            (F := cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆
              cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
              cell64 (st + 184#64) pool ⋆
              sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
              cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
              cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
              cell64 (st + 192#64) ngPfx ⋆ cell64 (st + 216#64) nindices ⋆
              array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆ F) mB (by fperm hmB)
            fun mC hmC => h0 mC (by
              unfold v2IndTcOuterMem v2IndPosExtraMem sfLocalCtxMem sfNameGenMem
              rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                BitVec.add_assoc st 192#64 8#64,
                show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                show (168#64 : BitVec 64) + 16#64 = 184#64 by decide,
                show (192#64 : BitVec 64) + 8#64 = 200#64 by decide]; fperm hmC)
  have hFr' : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' te H' ext ed td
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta F)) :=
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H') (rt := rt) (pool := pool) hSp' q c hq mx
      (by unfold v2IndTcSliceMem at hmx; fperm hmx)
  have hm'' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' te H' ext ed td
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta F)) m' := by
    have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H) (HB := H'))
      (by dsimp only [Frest] at hm'; fperm hm')
    have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H) (HB := H')) (by fperm h1)
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm h2
  exact hQ fv H' lh' ln' ng' lctxN' m' hle' hng hFrL' hNdL' hFv0 hFvNe
    ⟨hrtNe, hCtxNe, hLctxNe, hEnv', hTc', hAr', hNg, hLctx', hInv'', hSp', hFr', hm''⟩

/-- Step `lk_v2_ind_mk_local_for` over `v2IndTcPre` + `v2IndPosExtraMem` with exact
`v2ObsLctxFvarTy`, `v2ObsLctxFreshAt`, and `v2ObsLctxNoDup` tracking! -/
theorem v2Obs_p5_mkLocalFor_step {Γc : Env}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx nindices piP : BitVec 64}
    {te : BitVec 32} {par ta : List (BitVec 64)} {pfxNm un : LkName}
    {dom body : LkExpr} {bi : LkBinderInfo}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hMkL : Γc.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForValSpec)
    (hNgNe : st + 192#64 ≠ 0#64) (hNgLe : ngIdx.toNat < 0xFFFFFFFF)
    (hPfx : LiveNameIn H ngPfx pfxNm)
    (hFrL : v2ObsLctxFreshAt pfxNm ngIdx H lctxN) (hNdL : v2ObsLctxNoDup H lctxN)
    (hPi : LiveExprIn H piP (.forallE un dom body bi))
    (hPiR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag rest))) piP)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) rest)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta F) m)
    (hQ : ∀ fv H' lh' ln' ng' lctxN' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H H' →
      (ng' = ngIdx ∨ ng' = ngIdx + 1#64) →
      v2ObsLctxFreshAt pfxNm ng' H' lctxN' →
      v2ObsLctxNoDup H' lctxN' →
      (fv = 0#64 → lh' = lh ∧ lctxN' = lctxN) →
      (fv ≠ 0#64 → ∃ fid, LiveExprIn H' fv (.fvar fid) ∧ lctxN' = lh' :: lctxN ∧
        v2FvarInLctx H' lctxN' fid ∧ v2ObsLctxFvarTy H' lctxN' fid dom ∧
        (∀ fid' ty', v2ObsLctxFvarTy H lctxN fid' ty' → fid' ≠ fid)) →
      v2IndTcPre st rt pool envRaw stRaw lh' ln' te H' ext ed td lctxN'
        (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta F) m' →
      Q (fv, ()) m') :
    Γc "lk_v2_ind_mk_local_for" [i64, i64] [i64] (st, piP, ()) m Q (fun _ _ _ _ => False) := by
  apply hMkL
  obtain ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, hLctx, hInv, hSp, hFr, hm⟩ := hPre
  let Rnon := bagAdd td.bag (bagAdd ed.bag rest)
  let Frest := cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
    cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
    cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆ F ⋆
    td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw
  have hInvS : v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rnon)) := by
    have hEq : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) =
        bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rnon) := by
      funext q; simp only [Rnon, bagAdd]; omega
    exact hEq ▸ hInv
  refine ⟨rt, lh, ln, pool, ngPfx, ngIdx, H, ext, Rnon, lctxN, pfxNm, un, dom, body, bi, Frest,
    hLctxNe, hNgNe, hNgLe, hLctx, hPfx, hFrL, hNdL, hPi, hPiR, hInvS,
    fun q c hq mx hmx => hFr q c hq mx (by
      dsimp only [Frest] at hmx; unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
      fperm hmx),
    by dsimp only [Frest]; unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm,
    fun fv lh' ln' ng' H' lctxN' m' hle hng hLctx' hFrL' hNdL' hInv' hFv0 hFvNe hm' => ?_⟩
  have hle' : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H H' :=
    hle.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, Rnon, bagAdd] at hq ⊢; omega) hp
  have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) := by
    have hEq : bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr lh')
        (bagAdd (v2BagOfOptPtr ngPfx) Rnon)) =
        bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh')
          (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest)))) := by
      funext q; simp only [Rnon, bagAdd]; omega
    exact hEq ▸ hInv'
  have hEnv' := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
    (lkDecodePreservesOn_of_heapLeOn (hle'.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) (fun _ _ _ h => h)) hInv''.1.1
  have hTc' := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc
    (lkDecodePreservesOn_of_heapLeOn (hle'.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) (fun _ _ _ h => h))
  have hAr' := v2_pos_envRecArityOk_mono (R := bagEmpty) hEnv hAr hInv''.1.1
    (hle'.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega) hp)
  have hSp' : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' te
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta F)) :=
    v2Obs_extSplit_dom_eq hSp fun q mx hmx h0 =>
      v2Obs_cell64_dom_eq (st + 168#64) lh lh'
        (F := cell64 (st + 176#64) ln' ⋆ cell64 (st + 200#64) ng' ⋆
          cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
          cell64 (st + 184#64) pool ⋆ sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
          cell64 (st + 104#64) indConst ⋆ cell64 (st + 192#64) ngPfx ⋆
          cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
          array64 (st + 2096#64) ta ⋆ F) mx
        (by unfold v2IndTcOuterMem v2IndPosExtraMem sfLocalCtxMem sfNameGenMem at hmx
            rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
              BitVec.add_assoc st 192#64 8#64,
              show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
              show (168#64 : BitVec 64) + 16#64 = 184#64 by decide,
              show (192#64 : BitVec 64) + 8#64 = 200#64 by decide] at hmx; fperm hmx)
        fun mA hmA =>
        v2Obs_cell64_dom_eq (st + 176#64) ln ln'
          (F := cell64 (st + 168#64) lh ⋆ cell64 (st + 200#64) ng' ⋆
            cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
            cell64 (st + 184#64) pool ⋆ sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
            cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
            cell64 (st + 104#64) indConst ⋆ cell64 (st + 192#64) ngPfx ⋆
            cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
            array64 (st + 2096#64) ta ⋆ F) mA (by fperm hmA) fun mB hmB =>
          v2Obs_cell64_dom_eq (st + 200#64) ngIdx ng'
            (F := cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆
              cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
              cell64 (st + 184#64) pool ⋆
              sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
              cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
              cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
              cell64 (st + 192#64) ngPfx ⋆ cell64 (st + 216#64) nindices ⋆
              array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆ F) mB (by fperm hmB)
            fun mC hmC => h0 mC (by
              unfold v2IndTcOuterMem v2IndPosExtraMem sfLocalCtxMem sfNameGenMem
              rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                BitVec.add_assoc st 192#64 8#64,
                show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                show (168#64 : BitVec 64) + 16#64 = 184#64 by decide,
                show (192#64 : BitVec 64) + 8#64 = 200#64 by decide]; fperm hmC)
  have hFr' : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' te H' ext ed td
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta F)) :=
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H') (rt := rt) (pool := pool) hSp' q c hq mx
      (by unfold v2IndTcSliceMem at hmx; fperm hmx)
  have hm'' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' te H' ext ed td
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta F)) m' := by
    have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H) (HB := H'))
      (by dsimp only [Frest] at hm'; fperm hm')
    have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H) (HB := H')) (by fperm h1)
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm h2
  exact hQ fv H' lh' ln' ng' lctxN' m' hle' hng hFrL' hNdL' hFv0 hFvNe
    ⟨hrtNe, hCtxNe, hLctxNe, hEnv', hTc', hAr', hNg, hLctx', hInv'', hSp', hFr', hm''⟩

/-- Step `lk_expr_instantiate1` over `v2IndTcPre`. -/
theorem v2Obs_p5_inst1_step {Γc : Env}
    {st rt pool envRaw stRaw lh ln bdP fvP : BitVec 64} {te : BitVec 32}
    {bdE fvE : LkExpr}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m)
    (hBd : LiveExprIn H bdP bdE)
    (hBdR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))))
      bdP)
    (hFv : LiveExprIn H fvP fvE)
    (hFvR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))))
      fvP)
    (hQ : ∀ r H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H H' →
      (r ≠ 0#64 → LiveExprIn H' r (bdE.instantiatePure 0 [fvE] false)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN
        (bagAdd (v2BagOfOptPtr r) rest) F m' → Q (r, ()) m') :
    Γc "lk_expr_instantiate1" [i64, i64, i64] [i64] (rt, bdP, fvP, ()) m Q
      (fun _ _ _ _ => False) := by
  apply hInst
  let Rbase := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
  refine ⟨H, ext, Rbase, bdE, fvE, v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td F,
    hPre.2.2.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.2.2.2.1, hBd, hBdR, hFv, hFvR,
    hPre.2.2.2.2.2.2.2.2.2.2.2, fun r H' m' hsub hInv' hrL hm' => ?_⟩
  have hle : LkHeapLeOn (HeapReach H (rcSupp Rbase)) H H' := hsub.anti fun _ _ => trivial
  have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr r) rest)))) := by
    by_cases hr0 : r = 0#64
    · subst hr0; rw [ite_eq_left rfl] at hInv'
      have hEq : Rbase = bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr 0#64) rest))) := by
        funext q; simp only [Rbase, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
      exact hEq ▸ hInv'
    · rw [ite_eq_right hr0] at hInv'
      have hEq : rcAdd1 Rbase r = bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr r) rest))) := by
        funext q; simp only [Rbase, rcAdd1, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hr0]; simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv'
  exact hQ r H' m' hle hrL (v2_cc_tcPre_of_baseStep hPre hle hInv'' hm')

/-! ## 3. Pass 5c `rec_ty` Pi-Telescope Walk (`v2Obs_pass5c_recTy_walk`) -/

private theorem v2Obs_pass5c_zeroCascades {Γc : Env}
    {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx ngC nindices lv rn mC nMin
      lparams origTy ctors elimLvl mMaj nAdd : BitVec 64}
    {teC isK' hasLE' : BitVec 32}
    {par ta minors ti ui bu uv vv xs idxArr added rulesArr lctxN : List (BitVec 64)}
    {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {Rbase : Bag} {F : Mem 64 → Prop} {Q : Post [i32]}
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m') :
    let Ex := fun tf =>
      v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
        (v2RecBuildExtraMem st lv rn mC nMin tf minors ti ui bu uv vv xs
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices mMaj nAdd
            idxArr added rulesArr F))
    (∀ (r4 tf : BitVec 64) (Hx : LkHeapMap) (mx : Mem 64),
      v2IndTcPre st rt pool envRaw stRaw lh ln teC Hx ext ed td lctxN
        (bagAdd (v2BagOfOptPtr r4) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)) (Ex tf) mx →
      v2IndDeclRecOnRt5 Γc st rt Q r4 0#64 mx) ∧
    (∀ (r3 tf : BitVec 64) (Hx : LkHeapMap) (mx : Mem 64),
      v2IndTcPre st rt pool envRaw stRaw lh ln teC Hx ext ed td lctxN
        (bagAdd (v2BagOfOptPtr r3) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)) (Ex tf) mx →
      v2IndDeclRecOnRt4 Γc st rt Q r3 0#64 mx) ∧
    (∀ (r2 tf : BitVec 64) (Hx : LkHeapMap) (mx : Mem 64),
      v2IndTcPre st rt pool envRaw stRaw lh ln teC Hx ext ed td lctxN
        (bagAdd (v2BagOfOptPtr r2) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)) (Ex tf) mx →
      v2IndDeclRecOnRt3 Γc st rt Q r2 0#64 mx) ∧
    (∀ (r1 tf : BitVec 64) (Hx : LkHeapMap) (mx : Mem 64),
      v2IndTcPre st rt pool envRaw stRaw lh ln teC Hx ext ed td lctxN
        (bagAdd (v2BagOfOptPtr r1) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)) (Ex tf) mx →
      v2IndDeclRecOnRt2 Γc st rt Q r1 0#64 mx) := by
  dsimp only
  let Ex := fun tf =>
    v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
      (v2RecBuildExtraMem st lv rn mC nMin tf minors ti ui bu uv vv xs
        (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices mMaj nAdd
          idxArr added rulesArr F))
  have h15 : (15#32 : BitVec 32) ≠ 0#32 := by decide
  have h5 : ∀ (r4 tf : BitVec 64) (Hx : LkHeapMap) (mx : Mem 64),
      v2IndTcPre st rt pool envRaw stRaw lh ln teC Hx ext ed td lctxN
        (bagAdd (v2BagOfOptPtr r4) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)) (Ex tf) mx →
      v2IndDeclRecOnRt5 Γc st rt Q r4 0#64 mx := fun r4 tf Hx mx hPx =>
    v2Obs_p5_decOpt_step hDec hPx fun _ mA _ _ => by
      rw [ite_eq_right (by decide)]; unfold v2IndDeclRecOnRecTy v2IndDecOpt
      rw [ite_eq_right (by decide)]; dsimp only; rw [ite_eq_left rfl]; exact hErrQ 15#32 mA h15
  have h4 : ∀ (r3 tf : BitVec 64) (Hx : LkHeapMap) (mx : Mem 64),
      v2IndTcPre st rt pool envRaw stRaw lh ln teC Hx ext ed td lctxN
        (bagAdd (v2BagOfOptPtr r3) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)) (Ex tf) mx →
      v2IndDeclRecOnRt4 Γc st rt Q r3 0#64 mx := fun r3 tf Hx mx hPx =>
    v2Obs_p5_decOpt_step hDec hPx fun _ mA _ hPA => by
      rw [ite_eq_right (by decide)]
      exact h5 0#64 tf _ mA
        ((v2Obs_p5_bagAdd_zero_left (bagAdd (v2BagOfOptPtr ngPfx) Rbase)).symm ▸ hPA)
  have h3 : ∀ (r2 tf : BitVec 64) (Hx : LkHeapMap) (mx : Mem 64),
      v2IndTcPre st rt pool envRaw stRaw lh ln teC Hx ext ed td lctxN
        (bagAdd (v2BagOfOptPtr r2) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)) (Ex tf) mx →
      v2IndDeclRecOnRt3 Γc st rt Q r2 0#64 mx := fun r2 tf Hx mx hPx =>
    v2Obs_p5_decOpt_step hDec hPx fun HxA mA _ hPA => by
      have hmA := hPA.2.2.2.2.2.2.2.2.2.2.2
      refine ⟨mC, _, (by
          unfold Ex v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
            v2RecBuildExtraMem v2RecFullExtraMem at hmA; fperm hmA),
        ⟨tf, _, (by
          unfold Ex v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
            v2RecBuildExtraMem v2RecFullExtraMem at hmA; fperm hmA), fun mB hmB => ?_⟩⟩
      dsimp only; rw [ite_eq_right (by decide)]
      have hPB := v2_rec_full_tcPre_upd (tf2 := mC) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hPA hPA.2.2.2.2.2.2.2.1 hPA.2.2.2.2.2.2.2.2.1
        (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
              v2RecFullExtraMem; fperm hmB)
      exact h4 0#64 mC HxA mB
        ((v2Obs_p5_bagAdd_zero_left (bagAdd (v2BagOfOptPtr ngPfx) Rbase)).symm ▸ hPB)
  refine ⟨h5, h4, h3, fun r1 tf Hx mx hPx =>
    v2Obs_p5_decOpt_step hDec hPx fun HxA mA _ hPA => by
      rw [ite_eq_right (by decide)]
      exact h3 0#64 tf HxA mA
        ((v2Obs_p5_bagAdd_zero_left (bagAdd (v2BagOfOptPtr ngPfx) Rbase)).symm ▸ hPA)⟩

private theorem v2Obs_pass5c_onRt4_walk {Γc : Env}
    {env : Spec.VEnv} {lkenv4 : LkEnv}
    {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx ngC nindices lv rn mC nMin
      lparams origTy ctors elimLvl mMaj nAdd rt3 rt4 : BitVec 64}
    {teC isK' hasLE' : BitVec 32}
    {par ta minors ti ui bu uv vv xs idxArr added rulesArr lctxN : List (BitVec 64)}
    {H H11 : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {Rbase : Bag} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {parFids : List LkName} {parDomEs : List LkExpr} {rt4E : LkExpr}
    {F : Mem 64 → Prop} {m13 : Mem 64} {Q : Post [i32]}
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hMkPi : Γc.Has "lk_lctx_mk_pi" v2ObsLctxMkPiValSpec)
    (hInfImp : Γc.Has "lk_expr_infer_implicit" v2ObsInferImplicitSpec)
    (hnpLe : nparams.toNat ≤ 16) (hparL : par.length = 16)
    (hParFL : parFids.length = nparams.toNat) (hParDL : parDomEs.length = nparams.toNat)
    (hPar : ∀ k (hk : k < nparams.toNat) (hkl : k < par.length),
      LiveExprIn H (par[k]'hkl) (.fvar (parFids[k]'(by omega))) ∧
      v2ObsLctxFvarTy H lctxN (parFids[k]'(by omega)) (parDomEs[k]'(by omega)) ∧
      HeapReach H (rcSupp Rbase) (par[k]'hkl))
    (hLctx0 : LiveLctxChainMemSafe H lctxN lh)
    (hNdL0 : v2ObsLctxNoDup H lctxN)
    (hRt5Tr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ (dRt5 : List (LkName × LkExpr × LkBinderInfo)),
        dRt5.length = parDomEs.length →
        (∀ k (hk : k < dRt5.length) (hkp : k < parDomEs.length),
          (dRt5[k]'hk).2.1 = parDomEs[k]'hkp) →
        let rt5E := v2ObsMkPiReal parFids dRt5 rt4E
        (hasLEB = false ∧ elimLvl = 1#64 ∧ LiveLevelIn H elimLvl .zero ∧
          TrExprS (vd.addIndTypes env) lkenv4 lps .empty rt5E (vd.recTypeExpr 0 vIt)) ∨
        (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ LiveLevelIn H elimLvl (.param uNm) ∧
          HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) elimLvl ∧
          TrExprS (vd.addIndTypes env) lkenv4 (uNm :: lps) .empty rt5E (vd.recTypeExpr 0 vIt)))
    (hLe011 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (v2ObsRecRkeep lh ngPfx Rbase))))
      H H11)
    (hRt4L : rt4 ≠ 0#64 → LiveExprIn H11 rt4 rt4E)
    (hPre13 : v2IndTcPre st rt pool envRaw stRaw lh ln teC H11 ext ed td lctxN
      (bagAdd (v2BagOfOptPtr rt3) (bagAdd (v2BagOfOptPtr rt4) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
        (v2RecBuildExtraMem st lv rn mC nMin mC minors ti ui bu uv vv xs
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices mMaj nAdd
            idxArr added rulesArr F))) m13)
    (hAl13 : V2IndObsEnvTableAligned m13 ed lkenv4)
    (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m')
    (hAfter : ∀ (tmpFv' recTy : BitVec 64) (H' : LkHeapMap) (recTyE : LkExpr) (m' : Mem 64),
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (v2ObsRecRkeep lh ngPfx Rbase)))) H H' →
      recTy ≠ 0#64 → LiveExprIn H' recTy recTyE →
      ((hasLEB = false ∧ elimLvl = 1#64 ∧ LiveLevelIn H' elimLvl .zero ∧
        TrExprS (vd.addIndTypes env) lkenv4 lps .empty recTyE (vd.recTypeExpr 0 vIt)) ∨
       (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ LiveLevelIn H' elimLvl (.param uNm) ∧
        HeapReach H' (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) elimLvl ∧
        TrExprS (vd.addIndTypes env) lkenv4 (uNm :: lps) .empty recTyE (vd.recTypeExpr 0 vIt))) →
      v2IndTcPre st rt pool envRaw stRaw lh ln teC H' ext ed td lctxN
        (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
          (v2RecBuildExtraMem st lv rn mC nMin tmpFv' minors ti ui bu uv vv xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices mMaj nAdd
              idxArr added rulesArr F))) m' →
      V2IndObsEnvTableAligned m' ed lkenv4 →
      v2IndDeclRecAfterRecTy Γc st rt Q recTy m') :
    v2IndDeclRecOnRt4 Γc st rt Q rt3 rt4 m13 := by
  have h15 : (15#32 : BitVec 32) ≠ 0#32 := by decide
  let Rkeep := v2ObsRecRkeep lh ngPfx Rbase
  let RkeepE := bagAdd ed.bag Rkeep
  have hLhR0 : lh ≠ 1#64 → HeapReach H (rcSupp RkeepE) lh := fun hne => by
    cases hLctx0 with
    | nil => exact absurd rfl hne
    | cons _ hc _ _ =>
      exact TwoZoneReach.root (by
        simp only [RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hc.1]; simp only [bagSingle, ↓reduceIte]; omega)
  have hLeTrans : ∀ {HA HB HC : LkHeapMap} {Ra Rb : Bag},
      (∀ q, rcSupp Ra q → rcSupp Rb q) →
      LkHeapLeOn (HeapReach HA (rcSupp Ra)) HA HB →
      LkHeapLeOn (HeapReach HB (rcSupp Rb)) HB HC →
      LkHeapLeOn (HeapReach HA (rcSupp Ra)) HA HC := fun {HA _ _ _ _} hsub h1 h2 =>
    LkHeapLeOn.trans h1 (h2.anti fun p hp => heapReach_mono_roots hsub
      (heapReach_mono_leOn_sub (heapClosed_reach HA _) h1 (fun _ hq => TwoZoneReach.root hq) p hp))
  unfold v2IndDeclRecOnRt4
  refine v2Obs_p5_decOpt_step hDec hPre13 fun H12 m14 hLe1112 hPre14 => ?_
  have hLe012 : LkHeapLeOn (HeapReach H (rcSupp RkeepE)) H H12 :=
    hLeTrans (fun q hq => by
      simp only [RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hLe011 hLe1112
  by_cases hrt4 : rt4 = 0#64
  · rw [ite_eq_right (by simp [hrt4])]
    exact (v2Obs_pass5c_zeroCascades (st := st) (rt := rt) (pool := pool) (envRaw := envRaw)
      (stRaw := stRaw) (lh := lh) (ln := ln) (nparams := nparams) (indName := indName) (ic := ic)
      (ngPfx := ngPfx) (ngC := ngC) (nindices := nindices) (lv := lv) (rn := rn) (mC := mC)
      (nMin := nMin) (lparams := lparams) (origTy := origTy) (ctors := ctors) (elimLvl := elimLvl)
      (mMaj := mMaj) (nAdd := nAdd) (teC := teC) (isK' := isK') (hasLE' := hasLE') (par := par)
      (ta := ta) (minors := minors) (ti := ti) (ui := ui) (bu := bu) (uv := uv) (vv := vv)
      (xs := xs) (idxArr := idxArr) (added := added) (rulesArr := rulesArr) (lctxN := lctxN)
      (ext := ext) (ed := ed) (td := td) (Rbase := Rbase) (F := F) (Q := Q) hDec hErrQ).1
      rt4 mC H12 m14 hPre14
  · rw [ite_eq_left hrt4]
    have hm14 := hPre14.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨nparams, _, (by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
          v2RecBuildExtraMem v2RecFullExtraMem at hm14; fperm hm14), ?_⟩
    dsimp only
    have hRt4E12 : LiveExprIn H12 rt4 rt4E :=
      liveExprIn_mono_on hLe1112 (heapClosed_reach H11 _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hrt4]
        simp only [bagSingle, ↓reduceIte]; omega)) (hRt4L hrt4)
    refine ⟨_, v2Obs_p5_mkPi_val_step hMkPi (fvPtrs := par) (fids := parFids) (domEs := parDomEs)
      (by omega) hParFL hParDL (by omega) hPre14
      (v2ObsLctxNoDup_mono hLe012 hPre14.2.2.2.2.2.2.2.2.1.1.1 hLctx0 hLhR0 hNdL0) hRt4E12
      (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hrt4]
        simp only [bagSingle, ↓reduceIte]; omega))
      (fun j hj hjl _ _ => let ⟨hL, hTy, hR⟩ := hPar j hj hjl
        ⟨liveExprIn_mono_on hLe012 (heapClosed_reach H _)
          (heapReach_mono_roots (fun q hq => by
            simp only [RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR) hL,
         v2ObsLctxFvarTy_mono hLe012 hLctx0 hLhR0 hTy,
         heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H _)
            (hLe012.anti fun p hp => heapReach_mono_roots (fun q hq => by
              simp only [RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
            (fun _ hq => TwoZoneReach.root hq) _ hR)⟩)
      (fun mx => by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem
        exact ⟨fun h => by fperm h, fun h => by fperm h⟩)
      fun rt5 H13 m15 hLe1213 hRt5L hPre15 => ?_, fun _ _ h => h⟩
    have hLe013 : LkHeapLeOn (HeapReach H (rcSupp RkeepE)) H H13 :=
      hLeTrans (fun q hq => by
        simp only [RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hLe012 hLe1213
    unfold v2IndDeclRecOnRt5
    have hPre15Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr rt4)
      (bagAdd (v2BagOfOptPtr rt5) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))
      (fun q => by simp only [bagAdd]; omega) hPre15
    refine v2Obs_p5_decOpt_step hDec hPre15Sw fun H14 m16 hLe1314 hPre16 => ?_
    have hLe014 : LkHeapLeOn (HeapReach H (rcSupp RkeepE)) H H14 :=
      hLeTrans (fun q hq => by
        simp only [RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hLe013 hLe1314
    by_cases hrt5 : rt5 = 0#64
    · rw [ite_eq_right (by simp [hrt5])]
      unfold v2IndDeclRecOnRecTy
      refine v2Obs_p5_decOpt_step hDec hPre16 fun _ m17 _ _ => ?_
      rw [ite_eq_left rfl]; exact hErrQ 15#32 m17 h15
    · rw [ite_eq_left hrt5]
      obtain ⟨dRt5, hDR5L, hDR5Dom, hRt5L13⟩ := hRt5L hrt5
      have hRt5E14 : LiveExprIn H14 rt5 (v2ObsMkPiReal parFids dRt5 rt4E) :=
        liveExprIn_mono_on hLe1314 (heapClosed_reach H13 _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hrt5]
          simp only [bagSingle, ↓reduceIte]; omega)) hRt5L13
      refine ⟨_, v2Obs_p5_inferImp_step hInfImp hPre16 hRt5E14
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hrt5]
          simp only [bagSingle, ↓reduceIte]; omega))
        fun recTy H15 m17 hLe1415 hRecTyL hPre17 => ?_, fun _ _ h => h⟩
      have hLe015 : LkHeapLeOn (HeapReach H (rcSupp RkeepE)) H H15 :=
        hLeTrans (fun q hq => by
          simp only [RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hLe014 hLe1415
      unfold v2IndDeclRecOnRecTy
      have hPre17Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr rt5)
        (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))
        (fun q => by simp only [bagAdd]; omega) hPre17
      refine v2Obs_p5_decOpt_step hDec hPre17Sw fun H16 m18 hLe1516 hPre18 => ?_
      have hLe016 : LkHeapLeOn (HeapReach H (rcSupp RkeepE)) H H16 :=
        hLeTrans (fun q hq => by
          simp only [RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hLe015 hLe1516
      have hLe1116 : LkHeapLeOn (HeapReach H11 (rcSupp ed.bag)) H11 H16 := by
        have h1 : LkHeapLeOn (HeapReach H11 (rcSupp ed.bag)) H11 H12 :=
          hLe1112.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
        have h2 := hLeTrans (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) h1 hLe1213
        have h3 := hLeTrans (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) h2 hLe1314
        have h4 := hLeTrans (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) h3 hLe1415
        exact hLeTrans (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) h4 hLe1516
      by_cases hrec0 : recTy = 0#64
      · rw [ite_eq_left hrec0]; exact hErrQ 15#32 m18 h15
      · rw [ite_eq_right hrec0]
        obtain ⟨recTyE, hRecTyE15, hBiEq⟩ := hRecTyL hrec0
        have hRecTyE16 : LiveExprIn H16 recTy recTyE :=
          liveExprIn_mono_on hLe1516 (heapClosed_reach H15 _) (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hrec0]
            simp only [bagSingle, ↓reduceIte]; omega)) hRecTyE15
        have hAl18 := v2Obs_al_of_tcPre hPre13 hPre18 hLe1116 hAl13
        refine hAfter mC recTy H16 recTyE m18 hLe016 hrec0 hRecTyE16 ?_ hPre18 hAl18
        rcases hRt5Tr dRt5 (by omega) hDR5Dom with
          ⟨hLEf, hEl1, hElZ, hTr⟩ | ⟨hLEt, uNm, huNin, hElP, hElR, hTr⟩
        · exact Or.inl ⟨hLEf, hEl1, hElZ, v2Obs_trExprS_biEq hBiEq hTr⟩
        · exact Or.inr ⟨hLEt, uNm, huNin,
            liveLevelIn_mono_on hLe016 (heapClosed_reach H _) (heapReach_mono_roots (fun q hq => by
              simp only [RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hElR) hElP,
            heapReach_mono_leOn_sub (heapClosed_reach H _)
              (hLe016.anti fun p hp => heapReach_mono_roots (fun q hq => by
                simp only [RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
              (fun _ hq => TwoZoneReach.root hq) elimLvl hElR,
            v2Obs_trExprS_biEq hBiEq hTr⟩

private theorem v2Obs_p5c_arr1_split {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx ngC
    nindices lv rn mC nMin lparams origTy ctors elimLvl mMaj nAdd : BitVec 64}
    {teC isK' hasLE' : BitVec 32}
    {par ta minors ti ui bu uv vv xs idxArr added rulesArr : List (BitVec 64)}
    {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {F : Mem 64 → Prop}
    (v : BitVec 64) (Hx : LkHeapMap) (mx : Mem 64) :
    v2IndTcSliceMem st rt pool envRaw stRaw lh ln teC Hx ext ed td
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
        (v2RecBuildExtraMem st lv rn mC nMin v minors ti ui bu uv vv xs
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices mMaj nAdd
            idxArr added rulesArr F))) mx ↔
    (sfLocalCtxMem (st + 168#64) lh ln pool ⋆ array64 (st + 264#64) [v] ⋆
      (td.mem (Hx, ext) stRaw rt pool envRaw ⋆ ed.mem (Hx, ext) envRaw ⋆
       cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) teC ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
       cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
       cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) ic ⋆
       sfNameGenMem (st + 192#64) ngPfx ngC ⋆ cell64 (st + 216#64) nindices ⋆
       array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
       cell64 (st + 96#64) lv ⋆ cell64 (st + 128#64) rn ⋆
       cell64 (st + 240#64) mC ⋆ cell64 (st + 248#64) nMin ⋆
       array64 (st + 528#64) minors ⋆ array64 (st + 2352#64) ti ⋆
       array64 (st + 2480#64) ui ⋆ array64 (st + 2608#64) bu ⋆
       array64 (st + 3120#64) uv ⋆ array64 (st + 3632#64) vv ⋆
       array64 (st + 4144#64) xs ⋆
       v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices mMaj nAdd
         idxArr added rulesArr F)) mx := by
  rw [array64_cons, array64_nil]
  unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
  exact ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem v2Obs_p5c_leTrans {HA HB HC : LkHeapMap} {Ra Rb : Bag}
    (hsub : ∀ q, rcSupp Ra q → rcSupp Rb q)
    (h1 : LkHeapLeOn (HeapReach HA (rcSupp Ra)) HA HB)
    (h2 : LkHeapLeOn (HeapReach HB (rcSupp Rb)) HB HC) :
    LkHeapLeOn (HeapReach HA (rcSupp Ra)) HA HC :=
  LkHeapLeOn.trans h1 (h2.anti fun p hp => heapReach_mono_roots hsub
    (heapReach_mono_leOn_sub (heapClosed_reach HA _) h1 (fun _ hq => TwoZoneReach.root hq) p hp))

private theorem v2Obs_p5c_lh_reach {H : LkHeapMap} {lh ngPfx : BitVec 64}
    {lctxN : List (BitVec 64)} {ed : LkDecodeEnvData} {Rbase : Bag}
    (hLctx : LiveLctxChainMemSafe H lctxN lh) :
    lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd ed.bag (v2ObsRecRkeep lh ngPfx Rbase))) lh :=
  fun hne => by
    cases hLctx with
    | nil => exact absurd rfl hne
    | cons _ hc _ _ =>
      exact TwoZoneReach.root (by
        simp only [v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hc.1]; simp only [bagSingle, ↓reduceIte]; omega)

private theorem v2Obs_p5c_lift_fvar {H Hk : LkHeapMap} {lh ngPfx p : BitVec 64}
    {lctxN : List (BitVec 64)} {edBag Rbase Rext : Bag} {fid : LkName} {domE : LkExpr}
    (hLe : LkHeapLeOn (HeapReach H (rcSupp (bagAdd edBag (v2ObsRecRkeep lh ngPfx Rbase)))) H Hk)
    (hLctx0 : LiveLctxChainMemSafe H lctxN lh)
    (hLhR0 : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd edBag (v2ObsRecRkeep lh ngPfx Rbase))) lh)
    (hL : LiveExprIn H p (.fvar fid)) (hTy : v2ObsLctxFvarTy H lctxN fid domE)
    (hR : HeapReach H (rcSupp Rbase) p) :
    LiveExprIn Hk p (.fvar fid) ∧ v2ObsLctxFvarTy Hk lctxN fid domE ∧
      HeapReach Hk (rcSupp (bagAdd Rext Rbase)) p := by
  have hSubR : ∀ q, rcSupp Rbase q →
      rcSupp (bagAdd edBag (v2ObsRecRkeep lh ngPfx Rbase)) q := fun q hq => by
    simp only [v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega
  exact ⟨liveExprIn_mono_on hLe (heapClosed_reach H _) (heapReach_mono_roots hSubR hR) hL,
    v2ObsLctxFvarTy_mono hLe hLctx0 hLhR0 hTy,
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _)
        (hLe.anti fun _ hp => heapReach_mono_roots hSubR hp)
        (fun _ hq => TwoZoneReach.root hq) p hR)⟩

/-- Constructively walks `v2IndDeclRecPass5c` → `OnCapp` → `OnRt2` → `OnRt3` → `OnRt4` → `OnRt5`
→ `OnRecTy` (proving `TrExprS ... rt5E (vd.recTypeExpr 0 vIt)` constructively via
`v2Obs_recTypeExpr_tr_real` and lifting across `lk_expr_infer_implicit`!), handing off directly
into `v2IndDeclRecAfterRecTy`! -/
theorem v2Obs_pass5c_recTy_walk {Γc : Env}
    {env : Spec.VEnv} {lkenv lkenv4 : LkEnv}
    {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx ngC nindices lv rn mC nMin tmpFv
      lparams origTy ctors elimLvl mMaj nAdd : BitVec 64}
    {teC isK' hasLE' : BitVec 32}
    {par ta minors ti ui bu uv vv xs idxArr added rulesArr lctxN : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {Rbase : Bag} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool}
    {parFids idxFids minFids : List LkName} {mCFid majFid : LkName}
    {parDomEs idxDomEs minDomEs : List LkExpr} {elimU : LkLevel}
    {dCty1 dCty2 : List (LkName × LkExpr × LkBinderInfo)}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hCal : V2IndObsPass5Callees env lkenv rt pool lps lkIt params indices resLvl vCtors
      isKB hasLEB Γc)
    (hSem4 : V2IndObsSt4Sem env lkenv lkenv4 lps lkIt params indices resLvl vCtors isKB hasLEB)
    (hEnvIndCl :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      (vd.addIndTypes env).Closed)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16) (hnMinLe : nMin.toNat ≤ 64)
    (hParEq : nparams.toNat = params.length) (hIdxEq : nindices.toNat = indices.length)
    (hMinEq : nMin.toNat = vCtors.length)
    (hparL : par.length = 16) (hminL : minors.length = 64) (hidxL : idxArr.length = 16)
    (hParFL : parFids.length = params.length) (hParDL : parDomEs.length = params.length)
    (hIdxFL : idxFids.length = indices.length) (hIdxDL : idxDomEs.length = indices.length)
    (hMinFL : minFids.length = vCtors.length) (hMinDL : minDomEs.length = vCtors.length)
    (hAllNd : (parFids ++ [mCFid] ++ minFids ++ idxFids ++ [majFid]).Nodup)
    (hNdL : v2ObsLctxNoDup H lctxN)
    (hDC1 : dCty1.length = 1 ∧ ∀ (h0 : 0 < dCty1.length),
      (dCty1[0]'h0).2.1 = v2Obs_lkMkAppN (.const lkIt.name (lps.map LkLevel.param))
        ((parFids ++ idxFids).map LkExpr.fvar))
    (hDC2 : dCty2.length = idxDomEs.length ∧
      ∀ k (hkd : k < dCty2.length) (hki : k < idxDomEs.length),
      (dCty2[k]'hkd).2.1 = idxDomEs[k]'hki)
    (hMc : LiveExprIn H mC (.fvar mCFid))
    (hMcTy : v2ObsLctxFvarTy H lctxN mCFid
      (v2ObsMkPiReal idxFids dCty2 (v2ObsMkPiReal [majFid] dCty1 (.sort elimU))))
    (hMcR : HeapReach H (rcSupp Rbase) mC)
    (hMaj : LiveExprIn H mMaj (.fvar majFid))
    (hMajTy : v2ObsLctxFvarTy H lctxN majFid
      (v2Obs_lkMkAppN (.const lkIt.name (lps.map LkLevel.param))
        ((parFids ++ idxFids).map LkExpr.fvar)))
    (hMajR : HeapReach H (rcSupp Rbase) mMaj)
    (hPar : ∀ k (hk : k < nparams.toNat) (hkl : k < par.length),
      LiveExprIn H (par[k]'hkl) (.fvar (parFids[k]'(by omega))) ∧
      v2ObsLctxFvarTy H lctxN (parFids[k]'(by omega)) (parDomEs[k]'(by omega)) ∧
      HeapReach H (rcSupp Rbase) (par[k]'hkl))
    (hIdx : ∀ k (hk : k < nindices.toNat) (hkl : k < idxArr.length),
      LiveExprIn H (idxArr[k]'hkl) (.fvar (idxFids[k]'(by omega))) ∧
      v2ObsLctxFvarTy H lctxN (idxFids[k]'(by omega)) (idxDomEs[k]'(by omega)) ∧
      HeapReach H (rcSupp Rbase) (idxArr[k]'hkl))
    (hMin : ∀ k (hk : k < nMin.toNat) (hkl : k < minors.length),
      LiveExprIn H (minors[k]'hkl) (.fvar (minFids[k]'(by omega))) ∧
      v2ObsLctxFvarTy H lctxN (minFids[k]'(by omega)) (minDomEs[k]'(by omega)) ∧
      HeapReach H (rcSupp Rbase) (minors[k]'hkl))
    (hElim : (hasLEB = false ∧ lpsRec = lps ∧ elimU = .zero ∧ elimLvl = 1#64 ∧
        LiveLevelIn H elimLvl .zero) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps ∧ elimU = .param uNm ∧
        LiveLevelIn H elimLvl (.param uNm) ∧
        HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) elimLvl))
    (hParTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      ∀ k (_hkf : k < parFids.length) (hkd : k < parDomEs.length) (hkp : k < paramsRec.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams .empty (parFids.take k) (paramsRec.take k))
          (parDomEs[k]'hkd) (paramsRec[k]'hkp))
    (hIdxTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let idxsRec := indices.map vd.shiftRec
      ∀ j (_hjf : j < idxFids.length) (hjd : j < idxDomEs.length) (hji : j < idxsRec.length),
        (idxDomEs[j]'hjd).structLooseBVarRange = 0 ∧
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams (v2ObsPushLams .empty parFids paramsRec)
            (idxFids.take j) (idxsRec.take j))
          (idxDomEs[j]'hjd) (idxsRec[j]'hji))
    (hMinTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let Δ2 := (v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid) (vd.motiveBase vIt)
      ∀ j (_hjf : j < minFids.length) (hjd : j < minDomEs.length) (hjm : j < vd.minorTele.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams Δ2 (minFids.take j) (vd.minorTele.take j))
          (minDomEs[j]'hjd) (vd.minorTele[j]'hjm))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln teC H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) Rbase)
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
        (v2RecBuildExtraMem st lv rn mC nMin tmpFv minors ti ui bu uv vv xs
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices mMaj nAdd
            idxArr added rulesArr F))) m)
    (hAl : V2IndObsEnvTableAligned m ed lkenv4)
    (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m')
    (hAfter : ∀ (tmpFv' recTy : BitVec 64) (H' : LkHeapMap) (recTyE : LkExpr) (m' : Mem 64),
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (v2ObsRecRkeep lh ngPfx Rbase)))) H H' →
      recTy ≠ 0#64 → LiveExprIn H' recTy recTyE →
      ((hasLEB = false ∧ elimLvl = 1#64 ∧ LiveLevelIn H' elimLvl .zero ∧
        TrExprS (vd.addIndTypes env) lkenv4 lps .empty recTyE (vd.recTypeExpr 0 vIt)) ∨
       (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ LiveLevelIn H' elimLvl (.param uNm) ∧
        HeapReach H' (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) elimLvl ∧
        TrExprS (vd.addIndTypes env) lkenv4 (uNm :: lps) .empty recTyE (vd.recTypeExpr 0 vIt))) →
      v2IndTcPre st rt pool envRaw stRaw lh ln teC H' ext ed td lctxN
        (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
          (v2RecBuildExtraMem st lv rn mC nMin tmpFv' minors ti ui bu uv vv xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices mMaj nAdd
              idxArr added rulesArr F))) m' →
      V2IndObsEnvTableAligned m' ed lkenv4 →
      v2IndDeclRecAfterRecTy Γc st rt Q recTy m') :
    v2IndDeclRecPass5c Γc st rt Q m := by
  have hCal' := hCal
  rcases hCal' with ⟨hCal4, _, _, _, _, _, _, _, _, _, _, _, hMkAppN, _, _, _, _, hMkApp, hMkPi,
    _, hInfImp⟩
  rcases hCal4 with ⟨_, _, _, _, hInc, hDec, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  let Rkeep := v2ObsRecRkeep lh ngPfx Rbase
  let RkeepE := bagAdd ed.bag Rkeep
  let Rall0 := bagAdd td.bag RkeepE
  let Ex (tf : BitVec 64) :=
    v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
      (v2RecBuildExtraMem st lv rn mC nMin tf minors ti ui bu uv vv xs
        (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices mMaj nAdd
          idxArr added rulesArr F))
  let mtyE := v2Obs_lkMkAppN (.const lkIt.name (lps.map LkLevel.param))
    ((parFids ++ idxFids).map LkExpr.fvar)
  let cty2E := v2ObsMkPiReal idxFids dCty2 (v2ObsMkPiReal [majFid] dCty1 (.sort elimU))
  let ca0E := v2Obs_lkMkAppN (.fvar mCFid) (idxFids.map LkExpr.fvar)
  let cappE := LkExpr.app ca0E (.fvar majFid)
  have hLctx0 := hPre.2.2.2.2.2.2.2.1
  have hLhR0 := v2Obs_p5c_lh_reach (ed := ed) (ngPfx := ngPfx) (Rbase := Rbase) hLctx0
  have hMcNe : mC ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hMc).1
  have hMajNe : mMaj ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hMaj).1
  have h15 : (15#32 : BitVec 32) ≠ 0#32 := by decide
  let hLeTrans := @v2Obs_p5c_leTrans
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
  unfold v2IndDeclRecPass5c
  refine ⟨mC, _, (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
        v2RecFullExtraMem at hm0; fperm hm0), ?_⟩
  dsimp only
  have hMcR0 : HeapReach H (rcSupp Rall0) mC :=
    heapReach_mono_roots (fun q hq => by
      simp only [Rall0, RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hMcR
  refine ⟨_, v2_pos_inc_step hInc hMcNe hPre (liveExprIn_liveObjAtH hMc) (Or.inr (Or.inr hMcR0))
    fun m1 hLe01 hPre1 => ?_, fun _ _ h => h⟩
  let H1 := H.incAtN mC 1
  have hm1 := hPre1.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨mC, _, (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
        v2RecFullExtraMem at hm1; fperm hm1),
    ⟨nindices, _, (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
        v2RecFullExtraMem at hm1; fperm hm1), ?_⟩⟩
  dsimp only
  have hMc1 : LiveExprIn H1 mC (.fvar mCFid) :=
    liveExprIn_mono_on hLe01 (heapClosed_reach H _)
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hMcR) hMc
  refine ⟨_, v2Obs_p5_mkAppN_val_step hMkAppN (argPtrs := idxArr)
    (argEs := idxFids.map LkExpr.fvar) hMcNe (by omega) (by simp [hIdxFL, hIdxEq]) (by omega)
    hPre1 hMc1
    (fun j hj hjl _ => let ⟨hL, _, hR⟩ := hIdx j hj hjl
      ⟨by rw [List.getElem_map]
          exact liveExprIn_mono_on hLe01 (heapClosed_reach H _)
            (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hR)
            hL,
       heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01 (fun _ hq => TwoZoneReach.root hq) _
          (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hR))⟩)
    (fun mx => by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem v2RecFullExtraMem
      exact ⟨fun h => by fperm h, fun h => by fperm h⟩)
    fun ca0 H2 m2 hLe12 hCa0L hPre2 => ?_, fun _ _ h => h⟩
  have hLe02 : LkHeapLeOn (HeapReach H (rcSupp RkeepE)) H H2 :=
    hLeTrans (fun q hq => by
      simp only [RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
      (hLe01.anti fun p hp => heapReach_mono_roots (fun q hq => by
        simp only [RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp) hLe12
  have hm2 := hPre2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨mMaj, _, (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
        v2RecFullExtraMem at hm2; fperm hm2), ?_⟩
  dsimp only
  have hMaj2 : LiveExprIn H2 mMaj (.fvar majFid) :=
    liveExprIn_mono_on hLe02 (heapClosed_reach H _)
      (heapReach_mono_roots (fun q hq => by
        simp only [RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hMajR) hMaj
  have hMajR2 : HeapReach H2 (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ca0) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))))) mMaj :=
    heapReach_mono_roots (fun q hq => by
      simp only [RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02 (fun _ hq => TwoZoneReach.root hq)
        mMaj (heapReach_mono_roots (fun q hq => by
          simp only [RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hMajR))
  refine ⟨_, v2_pos_inc_step hInc hMajNe hPre2 (liveExprIn_liveObjAtH hMaj2)
    (Or.inr (Or.inr hMajR2)) fun m3 hLe23 hPre3 => ?_, fun _ _ h => h⟩
  let H3 := H2.incAtN mMaj 1
  have hLe03 : LkHeapLeOn (HeapReach H (rcSupp RkeepE)) H H3 :=
    hLeTrans (fun q hq => by
      simp only [RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hLe02 hLe23
  by_cases hca0 : ca0 = 0#64
  · rw [ite_eq_right (by simp [hca0])]
    unfold v2IndDeclRecOnCapp; rw [ite_eq_left rfl, ite_eq_left hca0]
    have hm3 := hPre3.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨mMaj, _, (by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm3; fperm hm3), ?_⟩
    dsimp only
    exact ⟨_, v2_pos_dec_extra_step hDec hMajNe hPre3 fun _ _ m4 _ _ => hErrQ 15#32 m4 h15,
      fun _ _ h => h⟩
  · rw [ite_eq_left hca0]
    have hm3 := hPre3.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨mMaj, _, (by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm3; fperm hm3), ?_⟩
    dsimp only
    have hCa0E3 : LiveExprIn H3 ca0 ca0E :=
      liveExprIn_mono_on hLe23 (heapClosed_reach H2 _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hca0]
        simp only [bagSingle, ↓reduceIte]; omega)) (hCa0L hca0)
    have hMaj3 : LiveExprIn H3 mMaj (.fvar majFid) :=
      liveExprIn_mono_on hLe03 (heapClosed_reach H _)
        (heapReach_mono_roots (fun q hq => by
          simp only [RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hMajR) hMaj
    have hPre3Swap := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ca0)
      (bagAdd (v2BagOfOptPtr mMaj) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))
      (fun q => by simp only [bagAdd]; omega) hPre3
    refine ⟨_, v2_rec_expr_mk_app_step hMkApp hca0 hMajNe hPre3Swap hCa0E3 hMaj3
      fun capp H4 m4 hLe34 hCappL hPre4 => ?_, fun _ _ h => h⟩
    have hLe04 : LkHeapLeOn (HeapReach H (rcSupp RkeepE)) H H4 :=
      hLeTrans (fun q hq => by simp only [RkeepE, Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hLe03 hLe34
    unfold v2IndDeclRecOnCapp
    by_cases hcapp0 : capp = 0#64
    · rw [ite_eq_left hcapp0, ite_eq_right hca0]; exact hErrQ 15#32 m4 h15
    · rw [ite_eq_right hcapp0]
      have hm4 := hPre4.2.2.2.2.2.2.2.2.2.2.2
      refine ⟨mMaj, _, (by
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
            v2RecFullExtraMem at hm4; fperm hm4),
        ⟨tmpFv, _, (by
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
            v2RecFullExtraMem at hm4; fperm hm4), fun m5 hm5 => ?_⟩⟩
      have hPre5 : v2IndTcPre st rt pool envRaw stRaw lh ln teC H4 ext ed td lctxN
          (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)) (Ex mMaj) m5 :=
        v2_rec_full_tcPre_upd (tf2 := mMaj) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hPre4
          hPre4.2.2.2.2.2.2.2.1 hPre4.2.2.2.2.2.2.2.2.1
          (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                v2RecFullExtraMem; fperm hm5)
      have hArr1Split := @v2Obs_p5c_arr1_split st rt pool envRaw stRaw lh ln nparams indName ic
        ngPfx ngC nindices lv rn mC nMin lparams origTy ctors elimLvl mMaj nAdd teC isK' hasLE'
        par ta minors ti ui bu uv vv xs idxArr added rulesArr ext ed td F
      have hMaj4 := v2Obs_p5c_lift_fvar (Rext := bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr capp) (v2BagOfOptPtr ngPfx)))) hLe04 hLctx0 hLhR0 hMaj hMajTy hMajR
      refine ⟨_, v2Obs_p5_mkPi_val_step hMkPi (fvPtrs := [mMaj]) (fids := [majFid])
        (domEs := [mtyE]) (by simp) rfl rfl (by simp) hPre5
        (v2ObsLctxNoDup_mono hLe04 hPre5.2.2.2.2.2.2.2.2.1.1.1 hLctx0 hLhR0 hNdL) (hCappL hcapp0)
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcapp0]
          simp only [bagSingle, ↓reduceIte]; omega))
        (fun j hj _ _ _ => by
          have hj0 : j = 0 := by simp at hj; omega
          subst hj0
          exact ⟨hMaj4.1, hMaj4.2.1, heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hMaj4.2.2⟩)
        (hArr1Split mMaj H4) fun rt1 H5 m6 hLe45 hRt1L hPre6 => ?_, fun _ _ h => h⟩
      have hLe05 : LkHeapLeOn (HeapReach H (rcSupp RkeepE)) H H5 :=
        hLeTrans (fun q hq => by simp only [RkeepE, Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
          hLe04 hLe45
      have hPre6Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr capp)
        (bagAdd (v2BagOfOptPtr rt1) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))
        (fun q => by simp only [bagAdd]; omega) hPre6
      refine ⟨_, v2_pos_dec_extra_step hDec hcapp0 hPre6Sw fun _ H6 m7 hLe56 hPre7 => ?_,
        fun _ _ h => h⟩
      have hLe06 : LkHeapLeOn (HeapReach H (rcSupp RkeepE)) H H6 :=
        hLeTrans (fun q hq => by simp only [RkeepE, Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
          hLe05 hLe56
      obtain ⟨_, hZeroCascade4, hZeroCascade3, hZeroCascade2⟩ :=
        v2Obs_pass5c_zeroCascades (st := st) (rt := rt) (pool := pool) (envRaw := envRaw)
          (stRaw := stRaw) (lh := lh) (ln := ln) (nparams := nparams) (indName := indName)
          (ic := ic) (ngPfx := ngPfx) (ngC := ngC) (nindices := nindices) (lv := lv) (rn := rn)
          (mC := mC) (nMin := nMin) (lparams := lparams) (origTy := origTy) (ctors := ctors)
          (elimLvl := elimLvl) (mMaj := mMaj) (nAdd := nAdd) (teC := teC) (isK' := isK')
          (hasLE' := hasLE') (par := par) (ta := ta) (minors := minors) (ti := ti) (ui := ui)
          (bu := bu) (uv := uv) (vv := vv) (xs := xs) (idxArr := idxArr) (added := added)
          (rulesArr := rulesArr) (lctxN := lctxN) (ext := ext) (ed := ed) (td := td)
          (Rbase := Rbase) (F := F) (Q := Q) hDec hErrQ
      by_cases hrt1 : rt1 = 0#64
      · rw [ite_eq_right (by simp [hrt1])]
        exact hZeroCascade2 rt1 mMaj H6 m7 hPre7
      · rw [ite_eq_left hrt1]
        have hm7 := hPre7.2.2.2.2.2.2.2.2.2.2.2
        refine ⟨nindices, _, (by
            unfold Ex v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
              v2RecBuildExtraMem v2RecFullExtraMem at hm7; fperm hm7), ?_⟩
        dsimp only
        obtain ⟨dRt1, hDR1L, hDR1Dom, hRt1L5⟩ := hRt1L hrt1
        have hRt1E6 : LiveExprIn H6 rt1 (v2ObsMkPiReal [majFid] dRt1 cappE) :=
          liveExprIn_mono_on hLe56 (heapClosed_reach H5 _) (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hrt1]
            simp only [bagSingle, ↓reduceIte]; omega)) hRt1L5
        refine ⟨_, v2Obs_p5_mkPi_val_step hMkPi (fvPtrs := idxArr) (fids := idxFids)
          (domEs := idxDomEs) (by omega) (by omega) (by omega) (by omega) hPre7
          (v2ObsLctxNoDup_mono hLe06 hPre7.2.2.2.2.2.2.2.2.1.1.1 hLctx0 hLhR0 hNdL) hRt1E6
          (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hrt1]
            simp only [bagSingle, ↓reduceIte]; omega))
          (fun j hj hjl _ _ => let ⟨hL, hTy, hR⟩ := hIdx j hj hjl
            let h := v2Obs_p5c_lift_fvar (Rext := bagAdd td.bag (bagAdd ed.bag
              (bagAdd (v2BagOfOptPtr rt1) (v2BagOfOptPtr ngPfx)))) hLe06 hLctx0 hLhR0 hL hTy hR
            ⟨h.1, h.2.1, heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) h.2.2⟩)
          (fun mx => by
            unfold Ex v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
              v2RecFullExtraMem
            exact ⟨fun h => by fperm h, fun h => by fperm h⟩)
          fun rt2 H7 m8 hLe67 hRt2L hPre8 => ?_, fun _ _ h => h⟩
        have hLe07 : LkHeapLeOn (HeapReach H (rcSupp RkeepE)) H H7 :=
          hLeTrans (fun q hq => by simp only [RkeepE, Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
            hLe06 hLe67
        unfold v2IndDeclRecOnRt2
        have hPre8Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr rt1)
          (bagAdd (v2BagOfOptPtr rt2) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))
          (fun q => by simp only [bagAdd]; omega) hPre8
        refine v2Obs_p5_decOpt_step hDec hPre8Sw fun H8 m9 hLe78 hPre9 => ?_
        have hLe08 : LkHeapLeOn (HeapReach H (rcSupp RkeepE)) H H8 :=
          hLeTrans (fun q hq => by simp only [RkeepE, Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
            hLe07 hLe78
        by_cases hrt2 : rt2 = 0#64
        · rw [ite_eq_right (by simp [hrt2])]
          exact hZeroCascade3 rt2 mMaj H8 m9 hPre9
        · rw [ite_eq_left hrt2]
          have hm9 := hPre9.2.2.2.2.2.2.2.2.2.2.2
          refine ⟨nMin, _, (by
              unfold Ex v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                v2RecBuildExtraMem v2RecFullExtraMem at hm9; fperm hm9), ?_⟩
          dsimp only
          obtain ⟨dRt2, hDR2L, hDR2Dom, hRt2L7⟩ := hRt2L hrt2
          have hRt2E8 : LiveExprIn H8 rt2
              (v2ObsMkPiReal idxFids dRt2 (v2ObsMkPiReal [majFid] dRt1 cappE)) :=
            liveExprIn_mono_on hLe78 (heapClosed_reach H7 _) (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hrt2]
              simp only [bagSingle, ↓reduceIte]; omega)) hRt2L7
          refine ⟨_, v2Obs_p5_mkPi_val_step hMkPi (fvPtrs := minors) (fids := minFids)
            (domEs := minDomEs) (by omega) (by omega) (by omega) (by omega) hPre9
            (v2ObsLctxNoDup_mono hLe08 hPre9.2.2.2.2.2.2.2.2.1.1.1 hLctx0 hLhR0 hNdL) hRt2E8
            (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hrt2]
              simp only [bagSingle, ↓reduceIte]; omega))
            (fun j hj hjl _ _ => let ⟨hL, hTy, hR⟩ := hMin j hj hjl
              let h := v2Obs_p5c_lift_fvar (Rext := bagAdd td.bag (bagAdd ed.bag
                (bagAdd (v2BagOfOptPtr rt2) (v2BagOfOptPtr ngPfx)))) hLe08 hLctx0 hLhR0 hL hTy hR
              ⟨h.1, h.2.1, heapReach_mono_roots
                (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) h.2.2⟩)
            (fun mx => by
              unfold Ex v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                v2RecFullExtraMem
              exact ⟨fun h => by fperm h, fun h => by fperm h⟩)
            fun rt3 H9 m10 hLe89 hRt3L hPre10 => ?_, fun _ _ h => h⟩
          have hLe09 : LkHeapLeOn (HeapReach H (rcSupp RkeepE)) H H9 :=
            hLeTrans (fun q hq => by simp only [RkeepE, Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
              hLe08 hLe89
          unfold v2IndDeclRecOnRt3
          have hPre10Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr rt2)
            (bagAdd (v2BagOfOptPtr rt3) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))
            (fun q => by simp only [bagAdd]; omega) hPre10
          refine v2Obs_p5_decOpt_step hDec hPre10Sw fun H10 m11 hLe910 hPre11 => ?_
          have hLe010 : LkHeapLeOn (HeapReach H (rcSupp RkeepE)) H H10 :=
            hLeTrans (fun q hq => by simp only [RkeepE, Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
              hLe09 hLe910
          have hm11 := hPre11.2.2.2.2.2.2.2.2.2.2.2
          refine ⟨mC, _, (by
              unfold Ex v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                v2RecBuildExtraMem v2RecFullExtraMem at hm11; fperm hm11),
            ⟨mMaj, _, (by
              unfold Ex v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                v2RecBuildExtraMem v2RecFullExtraMem at hm11; fperm hm11), fun m12 hm12 => ?_⟩⟩
          have hPre12 : v2IndTcPre st rt pool envRaw stRaw lh ln teC H10 ext ed td lctxN
              (bagAdd (v2BagOfOptPtr rt3) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)) (Ex mC) m12 :=
            v2_rec_full_tcPre_upd (tf2 := mC) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hPre11
              hPre11.2.2.2.2.2.2.2.1 hPre11.2.2.2.2.2.2.2.2.1
              (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                    v2RecFullExtraMem; fperm hm12)
          dsimp only
          by_cases hrt3 : rt3 = 0#64
          · rw [ite_eq_right (by simp [hrt3])]
            exact hZeroCascade4 rt3 mC H10 m12 hPre12
          · rw [ite_eq_left hrt3]
            obtain ⟨dRt3, hDR3L, hDR3Dom, hRt3L9⟩ := hRt3L hrt3
            have hRt3E10 : LiveExprIn H10 rt3
                (v2ObsMkPiReal minFids dRt3
                  (v2ObsMkPiReal idxFids dRt2 (v2ObsMkPiReal [majFid] dRt1 cappE))) :=
              liveExprIn_mono_on hLe910 (heapClosed_reach H9 _) (TwoZoneReach.root (by
                simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hrt3]
                simp only [bagSingle, ↓reduceIte]; omega)) hRt3L9
            have hMc10 := v2Obs_p5c_lift_fvar (Rext := bagAdd td.bag (bagAdd ed.bag
              (bagAdd (v2BagOfOptPtr rt3) (v2BagOfOptPtr ngPfx))))
              hLe010 hLctx0 hLhR0 hMc hMcTy hMcR
            refine ⟨_, v2Obs_p5_mkPi_val_step hMkPi (fvPtrs := [mC]) (fids := [mCFid])
              (domEs := [cty2E]) (by simp) rfl rfl (by simp) hPre12
              (v2ObsLctxNoDup_mono hLe010 hPre12.2.2.2.2.2.2.2.2.1.1.1 hLctx0 hLhR0 hNdL) hRt3E10
              (TwoZoneReach.root (by
                simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hrt3]
                simp only [bagSingle, ↓reduceIte]; omega))
              (fun j hj _ _ _ => by
                have hj0 : j = 0 := by simp at hj; omega
                subst hj0
                exact ⟨hMc10.1, hMc10.2.1, heapReach_mono_roots
                  (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hMc10.2.2⟩)
              (hArr1Split mC H10) fun rt4 H11 m13 hLe1011 hRt4L hPre13 => ?_, fun _ _ h => h⟩
            have hLe011 : LkHeapLeOn (HeapReach H (rcSupp RkeepE)) H H11 :=
              hLeTrans (fun q hq => by simp only [RkeepE, Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
                hLe010 hLe1011
            have hPre13Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr rt3)
              (bagAdd (v2BagOfOptPtr rt4) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))
              (fun q => by simp only [bagAdd]; omega) hPre13
            have hAl13 := v2Obs_al_of_tcPre hPre hPre13Sw
              (hLe011.anti fun p hp => heapReach_mono_roots (fun q hq => by
                simp only [RkeepE, rcSupp, bagAdd] at hq ⊢; omega) hp) hAl
            by_cases hrt4 : rt4 = 0#64
            · subst hrt4
              exact hZeroCascade4 rt3 mC H11 m13
                (by have hEq : bagAdd (v2BagOfOptPtr rt3) (bagAdd (v2BagOfOptPtr 0#64)
                      (bagAdd (v2BagOfOptPtr ngPfx) Rbase)) =
                      bagAdd (v2BagOfOptPtr rt3) (bagAdd (v2BagOfOptPtr ngPfx) Rbase) := by
                      funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
                    exact hEq ▸ hPre13Sw)
            · obtain ⟨dRt4, hDR4L, hDR4Dom, hRt4L11⟩ := hRt4L hrt4
              exact v2Obs_pass5c_onRt4_walk hDec hMkPi hInfImp hnpLe hparL (by omega) (by omega)
                hPar hLctx0 hNdL
                (fun dRt5 hDR5L hDR5Dom => by
                  have hRt5Tr := v2Obs_recTypeExpr_tr_real hSem4.1.1 hEnvIndCl
                    (hElim.imp (fun h => ⟨h.1, h.2.1, h.2.2.1⟩)
                      (fun ⟨hT, uNm, hnin, h1, h2, _⟩ => ⟨hT, uNm, hnin, h1, h2⟩))
                    hParFL hParDL hIdxFL hIdxDL hMinFL hMinDL hAllNd hParTr hIdxTr hMinTr
                    hDC1 hDC2
                    ⟨by simpa using hDR1L, fun h0 => hDR1Dom 0 h0 (by simp)⟩
                    ⟨by omega, hDR2Dom⟩ ⟨by omega, hDR3Dom⟩
                    ⟨by simpa using hDR4L, fun h0 => hDR4Dom 0 h0 (by simp)⟩
                    ⟨by omega, hDR5Dom⟩
                  rcases hElim with ⟨hF, rfl, rfl, h1, hZ⟩ | ⟨hT, uNm, hnin, rfl, rfl, hP, hR⟩
                  · exact Or.inl ⟨hF, h1, hZ, hRt5Tr⟩
                  · exact Or.inr ⟨hT, uNm, hnin, hP, hR, hRt5Tr⟩)
                hLe011 (fun _ => hRt4L11) hPre13Sw hAl13 hErrQ hAfter

/-! ## 4. Pass 5b Minors Loop Walk (`v2Obs_pass5b_minorsLoop_walk`) -/

/-- Constructively walks `v2IndDeclRecMinorsLoop` across all `lkIt.ctors`, populating
`minors[0..nMin)` with fresh minor-premise fvars, exact `v2ObsLctxFvarTy`, `Nodup` freshness, and
`TrExprS ... vd.minorTele[j]`! -/
theorem v2Obs_pass5b_minorsLoop_walk {Γc : Env}
    {env : Spec.VEnv} {lkenv lkenv4 : LkEnv}
    {st rt pool envRaw stRaw nparams indName ic ngPfx nindices lv rn mC tmpFv
      lparams origTy ctors elimLvl mMaj nAdd ihStr : BitVec 64}
    {isK' hasLE' : BitVec 32}
    {par idxArr added rulesArr : List (BitVec 64)}
    {ed : LkDecodeEnvData} {Rbase : Bag}
    {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {pfxNm mCFid majFid : LkName}
    {parFids idxFids : List LkName} {ihBs : List UInt8}
    {F : Mem 64 → Prop} {Q : Post [i32]}
    (hCal : V2IndObsPass5Callees env lkenv rt pool lps lkIt params indices resLvl vCtors
      isKB hasLEB Γc)
    (hSem4 : V2IndObsSt4Sem env lkenv lkenv4 lps lkIt params indices resLvl vCtors isKB hasLEB)
    (hEnvIndCl :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      (vd.addIndTypes env).Closed)
    (hVCLen : vCtors.length = lkIt.ctors.length) (hst192 : st + 192#64 ≠ 0#64)
    (hst2352 : st + 2352#64 ≠ 0#64) (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParEq : nparams.toNat = params.length) (hIdxEq : nindices.toNat = indices.length)
    (hParFL : parFids.length = params.length)
    (hElim : (hasLEB = false ∧ lpsRec = lps) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps))
    (hctLe : lkIt.ctors.length ≤ 64) (hparL : par.length = 16)
    (hArOk : ∀ c ∈ lkIt.ctors, nparams.toNat ≤ v2ForallArity c.type ∧
      v2ForallArity c.type ≤ nparams.toNat + 64)
    (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m') :
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
    let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
    let paramsRec := params.map vd.shiftRec
    let Δ2 := (v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid) (vd.motiveBase vIt)
    ∀ (k : Nat) (csP nMin ngC lh ln : BitVec 64) (teC : BitVec 32)
      (ta minors ti ui bu uv vv xs lctxN : List (BitVec 64))
      (H : LkHeapMap) (ext : AllocMap) (td : LkDecodeTcStateData)
      (remCs : List LkConstructor) (minFids : List LkName) (minDomEs : List LkExpr)
      (m : Mem 64) (onDone : Mem 64 → Prop),
      k = remCs.length →
      remCs = lkIt.ctors.drop nMin.toNat →
      nMin.toNat + remCs.length = lkIt.ctors.length →
      minFids.length = nMin.toNat → minDomEs.length = nMin.toNat →
      (∀ f ∈ parFids ++ [mCFid] ++ minFids ++ idxFids ++ [majFid],
        ∃ tyE, v2ObsLctxFvarTy H lctxN f tyE) →
      (parFids ++ [mCFid] ++ minFids ++ idxFids ++ [majFid]).Nodup →
      (∀ j (_hjf : j < minFids.length) (hjd : j < minDomEs.length) (hjm : j < vd.minorTele.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams Δ2 (minFids.take j) (vd.minorTele.take j))
          (minDomEs[j]'hjd) (vd.minorTele[j]'hjm)) →
      ta.length = 32 → minors.length = 64 → ti.length = 16 → ui.length = 16 →
      bu.length = 64 → uv.length = 64 → vv.length = 64 → xs.length = 32 →
      ngC.toNat + remCs.length * 20000 + lkIt.ctors.length * 20000 ≤ 0xFFFFFFFF →
      LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty) remCs csP →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfOptPtr ihStr)
        (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase)))) csP →
      LiveStrIn H ihStr ihBs →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfOptPtr ihStr)
        (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase)))) ihStr →
      LiveNameIn H indName lkIt.name →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfOptPtr ihStr)
        (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase)))) indName →
      LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)) →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfOptPtr ihStr)
        (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase)))) ic →
      LiveLevelsIn H lv (lps.map LkLevel.param) →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfOptPtr ihStr)
        (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase)))) lv →
      LiveExprIn H mC (.fvar mCFid) →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfOptPtr ihStr)
        (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase)))) mC →
      LiveNameIn H ngPfx pfxNm →
      v2ObsLctxFreshAt pfxNm ngC H lctxN → v2ObsLctxNoDup H lctxN →
      (∀ j (hj : j < nparams.toNat) (hjl : j < par.length),
        LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'(by omega))) ∧
        HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfOptPtr ihStr)
          (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase)))) (par[j]'hjl)) →
      (∀ j (_hj : j < nMin.toNat) (hjl : j < minors.length) (hjf : j < minFids.length)
          (hjd : j < minDomEs.length),
        LiveExprIn H (minors[j]'hjl) (.fvar (minFids[j]'hjf)) ∧
        v2ObsLctxFvarTy H lctxN (minFids[j]'hjf) (minDomEs[j]'hjd) ∧
        HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfOptPtr ihStr)
          (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase)))) (minors[j]'hjl)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln teC H ext ed td lctxN
        (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr ihStr)
          (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase)))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
          (v2RecBuildExtraMem st lv rn mC nMin tmpFv minors ti ui bu uv vv xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices mMaj nAdd
              idxArr added rulesArr F))) m →
      V2IndObsEnvTableAligned m ed lkenv4 →
      (∀ (nMin' ng' lh' ln' : BitVec 64) (te' : BitVec 32)
        (ta' minors' ti' ui' bu' uv' vv' xs' lctxN' : List (BitVec 64))
        (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData)
        (minFids' : List LkName) (minDomEs' : List LkExpr) (m' : Mem 64),
        let Rfin := bagAdd (v2BagOfArrPrefix nMin'.toNat minors') Rbase
        let Rkeep' := v2ObsRecRkeep lh' ngPfx Rfin
        nMin'.toNat = lkIt.ctors.length →
        minFids'.length = vCtors.length → minDomEs'.length = vCtors.length →
        (parFids ++ [mCFid] ++ minFids' ++ idxFids ++ [majFid]).Nodup →
        v2ObsLctxFreshAt pfxNm ng' H' lctxN' → v2ObsLctxNoDup H' lctxN' →
        (∀ f tyE, v2ObsLctxFvarTy H lctxN f tyE → v2ObsLctxFvarTy H' lctxN' f tyE) →
        (∀ j (_hjf : j < minFids'.length) (hjd : j < minDomEs'.length)
            (hjm : j < vd.minorTele.length),
          TrExprS (vd.addIndTypes env) lkenv4 lpsRec
            (v2ObsPushLams Δ2 (minFids'.take j) (vd.minorTele.take j))
            (minDomEs'[j]'hjd) (vd.minorTele[j]'hjm)) →
        ta'.length = 32 → minors'.length = 64 → ti'.length = 16 → ui'.length = 16 →
        bu'.length = 64 → uv'.length = 64 → vv'.length = 64 → xs'.length = 32 →
        ng'.toNat + lkIt.ctors.length * 20000 ≤ 0xFFFFFFFF →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (v2ObsRecRkeep lh ngPfx Rbase)))) H H' →
        (∀ p, HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) p →
          HeapReach H' (rcSupp Rkeep') p) →
        (∀ j (_hj : j < nMin'.toNat) (hjl : j < minors'.length) (hjf : j < minFids'.length)
            (hjd : j < minDomEs'.length),
          LiveExprIn H' (minors'[j]'hjl) (.fvar (minFids'[j]'hjf)) ∧
          v2ObsLctxFvarTy H' lctxN' (minFids'[j]'hjf) (minDomEs'[j]'hjd) ∧
          HeapReach H' (rcSupp Rkeep') (minors'[j]'hjl)) →
        v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' ed td' lctxN'
          (bagAdd (v2BagOfOptPtr ihStr) (bagAdd (v2BagOfOptPtr ngPfx) Rfin))
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
            (v2RecBuildExtraMem st lv rn mC nMin' tmpFv minors' ti' ui' bu' uv' vv' xs'
              (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices mMaj nAdd
                idxArr added rulesArr F))) m' →
        V2IndObsEnvTableAligned m' ed lkenv4 →
        onDone m') →
      v2IndDeclRecMinorsLoop Γc st rt ihStr onDone Q k csP m := by
  dsimp only
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  let paramsRec := params.map vd.shiftRec
  let Δ2 := (v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid) (vd.motiveBase vIt)
  have hMinTeleLen : vd.minorTele.length = vCtors.length := by
    simp [VInductDecl.minorTele, VInductDecl.allCtors, VInductDecl.allCtors.go, vd,
      v2Obs_singleVd, vIt]
  have hCal' := hCal
  rcases hCal' with ⟨hCal4, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hBuildM, _⟩
  rcases hCal4 with ⟨_, _, _, _, _, hDec, hIsSc, _, hGet, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hLvDb : ∀ u ∈ lps.map LkLevel.param, u.DepthBounded := fun u hu => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu; exact Nat.zero_le _
  intro k; induction k with
  | zero =>
    intro csP nMin ngC lh ln teC ta minors ti ui bu uv vv xs lctxN H ext td remCs minFids
      minDomEs m onDone hk _ hSum hMfL hMdL _ hAllNd hMinTr htaL hminL htiL huiL hbuL huvL hvvL
      hxsL hngB hCs _ _ _ _ _ _ _ _ _ _ _ _ hFrL hNdL _ hMin hPre hAl hDone
    cases remCs with
    | cons _ _ => simp at hk
    | nil =>
      rw [hCs]
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc m1 => sc = 1#32 ∧ m1 = m) hIsSc
        (by dsimp only [lkIsScalarSpec, show isTaggedScalar 1#64 = true by decide, ↓reduceIte]
            exact ⟨rfl, rfl⟩)) fun sc m1 ⟨hsc, hm1⟩ => ?_
      cases hsc; cases hm1
      have hPre' := v2_pos_tcPre_rebag
        (R2 := bagAdd (v2BagOfOptPtr ihStr) (bagAdd (v2BagOfOptPtr ngPfx)
          (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase)))
        (fun q => by simp only [bagAdd]; omega) hPre
      refine ⟨by decide, hDone nMin ngC lh ln teC ta minors ti ui bu uv vv xs lctxN H ext td
        minFids minDomEs m (by omega) (by omega) (by omega) hAllNd hFrL hNdL (fun _ _ h => h) hMinTr
        htaL hminL htiL huiL hbuL huvL hvvL hxsL (by omega) (LkHeapLeOn.refl _ H)
        (fun p hp => heapReach_mono_roots (fun q hq => by
          simp only [v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
        (fun j hj hjl hjf hjd => let ⟨hL, hTy, _⟩ := hMin j hj hjl hjf hjd
          ⟨hL, hTy, TwoZoneReach.root (by
            have hne : minors[j]'hjl ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hL).1
            have hpos := v2Obs_bagOfArrPrefix_pos hj hjl hne
            simp only [v2ObsRecRkeep, rcSupp, bagAdd]; omega)⟩) hPre' hAl⟩
  | succ k ih =>
    intro csP nMin ngC lh ln teC ta minors ti ui bu uv vv xs lctxN H ext td remCs minFids
      minDomEs m onDone hk hRemDrop hSum hMfL hMdL hAllInLctx hAllNd hMinTr htaL hminL htiL huiL
      hbuL huvL hvvL hxsL hngB hCs hCsR hIh hIhR hIndNm hIndNmR hIc hIcR hLv hLvR hMc hMcR hPfx
      hFrL hNdL hPar hMin hPre hAl hDone
    cases remCs with
    | nil => simp at hk
    | cons c0 csTl =>
      rcases hCs with ⟨c0P, tlP, hcCs, hc0, hTl⟩
      have hLh : LkLiveHeapInv rt H m :=
        lkTwoZoneExt_to_liveHeapInv (by fperm hPre.2.2.2.2.2.2.2.2.2.2.2)
          hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc m1 => sc = 0#32 ∧ m1 = m) hIsSc
        (by dsimp only [lkIsScalarSpec]; rw [hcCs.2.1]; exact ⟨rfl, rfl⟩))
        fun sc m1 ⟨hsc, hm1⟩ => ?_
      cases hsc; cases hm1; rw [ite_eq_right (by decide)]
      have ⟨eC0, _, _, hGetC0⟩ := v2_ctor_obj_cell64 (rt := rt) hcCs (k := 0) (by simp) (by simp)
      have ⟨eTl, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCs (k := 1) (by simp) (by simp)
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun c mx => c = c0P ∧ mx = m) hGet
        (hGetC0 (by decide) m hLh _ _ ⟨rfl, rfl⟩)) fun c mx ⟨hcEq, hmx⟩ => ?_
      cases hcEq; cases hmx
      have hc0Get : lkIt.ctors[nMin.toNat]? = some c0 := by
        have h1 := congrArg List.head? hRemDrop
        simp only [List.head?_cons, List.head?_drop] at h1; exact h1.symm
      have hc0Mem : c0 ∈ lkIt.ctors := List.mem_of_getElem? hc0Get
      have hjm : nMin.toNat < vd.minorTele.length := by simp at hSum; omega
      have hvcLt : nMin.toNat < vCtors.length := by omega
      have hvcGet : vCtors[nMin.toNat]? = some (vCtors[nMin.toNat]'hvcLt) :=
        List.getElem?_eq_getElem hvcLt
      have hCtorTr0 := hSem4.1.2.2.2.2.2.2.2 nMin.toNat c0 (vCtors[nMin.toNat]'hvcLt) hc0Get hvcGet
      have hCtorTr4 : TrExprS (vd.addIndTypes env) lkenv4 lps .empty c0.type
          (vd.ctorTypeExpr vIt (vCtors[nMin.toNat]'hvcLt)) :=
        Env.QuotProofs.trExprS_mono_env ⟨fun _ _ h => h, fun _ h => h⟩ hSem4.2.2.1 hCtorTr0.2
      have hSubNd : (parFids ++ [mCFid] ++ minFids).Nodup := by
        have h1 : parFids ++ [mCFid] ++ minFids ++ idxFids ++ [majFid] =
            (parFids ++ [mCFid] ++ minFids) ++ (idxFids ++ [majFid]) := by simp [List.append_assoc]
        rw [h1, List.nodup_append] at hAllNd; exact hAllNd.1
      have hSubInLctx : ∀ f ∈ parFids ++ [mCFid] ++ minFids,
          ∃ tyE, v2ObsLctxFvarTy H lctxN f tyE :=
        fun f hf => hAllInLctx f (by simp only [List.mem_append] at hf ⊢; exact Or.inl (Or.inl hf))
      refine v2Call1_mono (v2Obs_call1_of_has
        (k := fun mfv m3 => ∃ lh' ln' ng' te' ta' ti' ui' bu' uv' vv' xs' lctxN' H' ext' td',
          ta'.length = 32 ∧ ti'.length = 16 ∧ ui'.length = 16 ∧ bu'.length = 64 ∧
          uv'.length = 64 ∧ vv'.length = 64 ∧ xs'.length = 32 ∧
          ng'.toNat ≤ ngC.toNat + 20000 ∧
          LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (v2ObsRecRkeep lh ngPfx
            (bagAdd (v2BagOfOptPtr ihStr) (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase))))))
            H H' ∧
          v2ObsLctxFreshAt pfxNm ng' H' lctxN' ∧ v2ObsLctxNoDup H' lctxN' ∧
          (mfv = 0#64 → te' ≠ 0#32 ∧ lh' = lh ∧ lctxN' = lctxN) ∧
          (mfv ≠ 0#64 → ∃ fid domE, LiveExprIn H' mfv (.fvar fid) ∧ lctxN' = lh' :: lctxN ∧
            v2FvarInLctx H' lctxN' fid ∧ v2ObsLctxFvarTy H' lctxN' fid domE ∧
            (∀ fid' ty', v2ObsLctxFvarTy H lctxN fid' ty' → fid' ≠ fid) ∧
            TrExprS (vd.addIndTypes env) lkenv4 lpsRec
              (v2ObsPushLams Δ2 minFids (vd.minorTele.take nMin.toNat)) domE
              (vd.minorTele[nMin.toNat]'hjm)) ∧
          v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' ed td' lctxN'
            (bagAdd (v2BagOfOptPtr mfv) (bagAdd (v2BagOfOptPtr ngPfx)
              (bagAdd (v2BagOfOptPtr ihStr) (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase))))
            (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
              (v2RecBuildExtraMem st lv rn mC nMin tmpFv minors ti' ui' bu' uv' vv' xs'
                (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices mMaj nAdd
                  idxArr added rulesArr F))) m3)
        hBuildM ⟨envRaw, stRaw, lh, ln, nparams, indName, ic, ngPfx, ngC, nindices, lv, rn, mC,
          nMin, tmpFv, teC, par, ta, minors, ti, ui, bu, uv, vv, xs, lctxN, H, ext, ed, td,
          bagAdd (v2BagOfOptPtr ihStr) (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase),
          lkIt.name, pfxNm, mCFid, .const lkIt.name (lps.map LkLevel.param),
          lps.map LkLevel.param, c0, vCtors[nMin.toNat]'hvcLt, ihBs, lkenv4, lpsRec,
          parFids, minFids,
          v2ObsPushLams Δ2 minFids (vd.minorTele.take nMin.toNat), nMin.toNat, hjm,
          v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices mMaj nAdd
            idxArr added rulesArr F,
          hst192, hst2352, hst2480, hnpLe, hniLe, hParEq, hIdxEq, hparL, htaL, hminL, htiL, huiL,
          hbuL, huvL, hvvL, hxsL, (by simp at hngB; omega), (hArOk c0 hc0Mem).1,
          (hArOk c0 hc0Mem).2, hc0Get, hvcGet, hCtorTr0.1, hSem4.1.1, hEnvIndCl, hCtorTr4, hElim,
          rfl, rfl, rfl, hParFL, hMfL, hSubNd, hSubInLctx, rfl,
          hc0, TwoZoneReach.step hCsR eC0, hIh, hIhR, hIndNm, hIndNmR, hIc, hIcR,
          hLv, hLvDb, hLvR, hMc, hMcR, hPfx, hFrL, hNdL,
          fun k hk hkl _ => hPar k hk hkl, hAl, hPre,
          fun mfv lh' ln' ng' te' ta' ti' ui' bu' uv' vv' xs' lctxN' H' ext' td' m3
            h1 h2 h3 h4 h5 h6 h7 h8 h9 hfr' hnd' h10 h11 h12 =>
            ⟨lh', ln', ng', te', ta', ti', ui', bu', uv', vv', xs', lctxN', H', ext', td',
             h1, h2, h3, h4, h5, h6, h7, h8, h9, hfr', hnd', h10, h11, h12⟩⟩)
        fun mfv m3 ⟨lh', ln', ng', te', ta', ti', ui', bu', uv', vv', xs', lctxN', H', ext', td',
          hta', hti', hui', hbu', huv', hvv', hxs', hng', hLe, hFrL', hNdL', hmfv0, hmfvNe,
          hPre3⟩ => ?_
      by_cases hm0 : mfv = 0#64
      · rw [ite_eq_left hm0]
        have hIhNe : ihStr ≠ 0#64 := hIh.1
        have hPre3' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ihStr)
          (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase)))
          (fun q => by subst hm0; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega)
          hPre3
        refine ⟨_, v2_pos_dec_extra_step hDec hIhNe hPre3' fun _ _ m4 _ hPre4 => ?_, fun _ _ h => h⟩
        exact ⟨te', _, (by
            have hm4 := hPre4.2.2.2.2.2.2.2.2.2.2.2
            unfold v2IndTcSliceMem v2IndTcOuterMem at hm4; fperm hm4), hErrQ te' m4 (hmfv0 hm0).1⟩
      · rw [ite_eq_right hm0]
        have hm3 := hPre3.2.2.2.2.2.2.2.2.2.2.2
        have hMinLt : nMin.toNat < minors.length := by simp at hSum; omega
        have hOffMin : BitVec.ofNat 64 (nMin.toNat * 8) = nMin * 8#64 := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega : nMin.toNat * 8 < 2 ^ 64)]
        obtain ⟨Rs, hS1, hS2⟩ := v2Obs_array64_split_idx minors (st + 528#64) nMin.toNat hMinLt mfv
        have hm3u := hm3
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
          v2RecBuildExtraMem v2RecFullExtraMem at hm3u
        rw [hS1, hOffMin] at hm3u
        refine ⟨nMin, _, by fperm hm3u,
          ⟨minors[nMin.toNat]'hMinLt, _, by fperm hm3u, fun m4 hm4 => ?_⟩⟩
        refine ⟨nMin, _, by fperm hm4, ⟨nMin, _, by fperm hm4, fun m5 hm5 => ?_⟩⟩
        have hNmin1 : (nMin + 1#64).toNat = nMin.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        let minors' := minors.set nMin.toNat mfv
        have hBagEq : bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr ihStr)
            (bagAdd (v2BagOfArrPrefix (nMin + 1#64).toNat minors') Rbase)) =
            bagAdd (v2BagOfOptPtr mfv) (bagAdd (v2BagOfOptPtr ngPfx)
              (bagAdd (v2BagOfOptPtr ihStr)
                (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase))) := by
          rw [hNmin1, v2Obs_p5_bagArr_set_append hMinLt]
          funext q; simp only [bagAdd]; omega
        have hPre3Reb := v2_pos_tcPre_rebag
          (R2 := bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr ihStr)
            (bagAdd (v2BagOfArrPrefix (nMin + 1#64).toNat minors') Rbase)))
          (fun q => (congrFun hBagEq q).symm) hPre3
        have hPre5 : v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' ed td' lctxN'
            (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr ihStr)
              (bagAdd (v2BagOfArrPrefix (nMin + 1#64).toNat minors') Rbase)))
            (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
              (v2RecBuildExtraMem st lv rn mC (nMin + 1#64) tmpFv minors' ti' ui' bu' uv' vv' xs'
                (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices mMaj nAdd
                  idxArr added rulesArr F))) m5 :=
          v2_rec_full_tcPre_upd (nMin2 := nMin + 1#64) (min2 := minors')
            rfl (by simp [minors']) rfl rfl rfl rfl rfl rfl rfl rfl rfl
            hPre3Reb hPre3Reb.2.2.2.2.2.2.2.1 hPre3Reb.2.2.2.2.2.2.2.2.1
            (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                  v2RecFullExtraMem; dsimp only [minors']; rw [hS2, hOffMin]; fperm hm5)
        have hAl5 := v2Obs_al_of_tcPre hPre hPre5
          (hLe.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hAl
        have hLh5 : LkLiveHeapInv rt H' m5 :=
          lkTwoZoneExt_to_liveHeapInv (by fperm hPre5.2.2.2.2.2.2.2.2.2.2.2)
            hPre5.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
        have hLeK : LkHeapLeOn (HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx
            (bagAdd (v2BagOfOptPtr ihStr) (bagAdd (v2BagOfArrPrefix nMin.toNat minors) Rbase)))))
            H H' :=
          hLe.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
        have hcCs' := lkTwoZoneCtor_monoOn hLeK.to_lkHeapMonoOn hCsR hcCs
        have ⟨_, _, _, hGetTl'⟩ :=
          v2_ctor_obj_cell64 (rt := rt) hcCs' (k := 1) (by simp) (by simp)
        refine v2Call1_mono (v2Obs_call1_of_has (k := fun tl mx => tl = tlP ∧ mx = m5) hGet
          (hGetTl' (by decide) m5 hLh5 _ _ ⟨rfl, rfl⟩)) fun tl mx ⟨htlEq, hmx⟩ => ?_
        cases htlEq; cases hmx
        let Rmin' := bagAdd (v2BagOfOptPtr ihStr)
          (bagAdd (v2BagOfArrPrefix (nMin + 1#64).toNat minors') Rbase)
        let Rkeep' := v2ObsRecRkeep lh' ngPfx Rmin'
        obtain ⟨fidNew, domNew, hMfvL, hPush', _, hMfvTy, hFreshNew, hMfvTr⟩ := hmfvNe hm0
        have hLiftLctxTy : ∀ f tyE, v2ObsLctxFvarTy H lctxN f tyE →
            v2ObsLctxFvarTy H' lctxN' f tyE := fun f tyE hty =>
          v2Obs_p5_lctxFvarTy_push hLeK hPre.2.2.2.2.2.2.2.1 (fun hne => by
            cases hPre.2.2.2.2.2.2.2.1 with
            | nil => exact absurd rfl hne
            | cons _ hc _ _ =>
              exact TwoZoneReach.root (by
                simp only [v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
                rw [ite_eq_right hc.1]; simp only [bagSingle, ↓reduceIte]; omega))
            hPush' hty
        have hFidNotOld : fidNew ∉ parFids ++ [mCFid] ++ minFids ++ idxFids ++ [majFid] :=
          fun hmem => let ⟨tyE, hty⟩ := hAllInLctx fidNew hmem; hFreshNew fidNew tyE hty rfl
        have hAllNd' :
            (parFids ++ [mCFid] ++ (minFids ++ [fidNew]) ++ idxFids ++ [majFid]).Nodup := by
          have hPerm : (parFids ++ [mCFid] ++ (minFids ++ [fidNew]) ++ idxFids ++ [majFid]).Perm
              (fidNew :: (parFids ++ [mCFid] ++ minFids ++ idxFids ++ [majFid])) := by
            have h1 : parFids ++ [mCFid] ++ (minFids ++ [fidNew]) ++ idxFids ++ [majFid] =
                (parFids ++ [mCFid] ++ minFids) ++ fidNew :: (idxFids ++ [majFid]) := by
              simp [List.append_assoc]
            have h2 : parFids ++ [mCFid] ++ minFids ++ idxFids ++ [majFid] =
                (parFids ++ [mCFid] ++ minFids) ++ (idxFids ++ [majFid]) := by
              simp [List.append_assoc]
            rw [h1, h2]; exact List.perm_middle
          exact hPerm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hFidNotOld, hAllNd⟩)
        have hDropNext : csTl = lkIt.ctors.drop (nMin + 1#64).toNat := by
          rw [hNmin1, ← List.tail_drop, ← hRemDrop]; rfl
        have hLiftR := v2Obs_p5_lift_lctx_push (R2 := bagAdd (v2BagOfOptPtr ngPfx) Rmin')
          (fun q hq => by
            have hBagSub : v2BagOfArrPrefix nMin.toNat minors q ≤
                v2BagOfArrPrefix (nMin + 1#64).toNat minors' q := by
              rw [hNmin1, v2Obs_p5_bagArr_set_append hMinLt]; simp only [bagAdd]; omega
            simp only [Rmin', rcSupp, bagAdd] at hq ⊢; omega)
          hPre.2.2.2.2.2.2.2.1 hPush' hPre5.2.2.2.2.2.2.2.1 hLeK
        have hLiftBase := v2Obs_p5_lift_lctx_push (R2 := bagAdd (v2BagOfOptPtr ngPfx) Rbase)
          (fun _ hq => hq) hPre.2.2.2.2.2.2.2.1 hPush' hPre5.2.2.2.2.2.2.2.1
          (hLeK.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
        have hLiftBaseE :
            ∀ p, HeapReach H (rcSupp (bagAdd ed.bag (v2ObsRecRkeep lh ngPfx Rbase))) p →
              HeapReach H' (rcSupp (bagAdd ed.bag (v2ObsRecRkeep lh' ngPfx Rbase))) p := by
          intro p hp
          have hSw : ∀ (x : BitVec 64), bagAdd ed.bag (v2ObsRecRkeep x ngPfx Rbase) =
              bagAdd (v2BagOfOptPtr x) (bagAdd ed.bag (bagAdd (v2BagOfOptPtr ngPfx) Rbase)) :=
            fun x => by funext q; simp only [v2ObsRecRkeep, bagAdd]; omega
          rw [hSw lh']
          exact v2Obs_p5_lift_lctx_push (fun _ hq => hq) hPre.2.2.2.2.2.2.2.1 hPush'
            hPre5.2.2.2.2.2.2.2.1 (hSw lh ▸ hLe.anti fun p' hp' => heapReach_mono_roots
              (fun q hq => by simp only [v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp')
            p (hSw lh ▸ hp)
        refine ih tlP (nMin + 1#64) ng' lh' ln' te' ta' minors' ti' ui' bu' uv' vv' xs' lctxN'
          H' ext' td' csTl (minFids ++ [fidNew]) (minDomEs ++ [domNew]) m5 onDone
          (by simp at hk; omega) hDropNext (by simp at hSum; omega)
          (by simp [hMfL, hNmin1]) (by simp [hMdL, hNmin1])
          (fun f hf => by
            by_cases hfn : f = fidNew
            · exact ⟨domNew, hfn ▸ hMfvTy⟩
            · have hfOld : f ∈ parFids ++ [mCFid] ++ minFids ++ idxFids ++ [majFid] := by
                simp only [List.mem_append, List.mem_singleton] at hf ⊢
                rcases hf with ((((h1 | h2) | (h3 | h4)) | h5) | h6)
                · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
                · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
                · exact Or.inl (Or.inl (Or.inr h3))
                · exact absurd h4 hfn
                · exact Or.inl (Or.inr h5)
                · exact Or.inr h6
              let ⟨tyE, hty⟩ := hAllInLctx f hfOld; exact ⟨tyE, hLiftLctxTy f tyE hty⟩)
          hAllNd'
          (fun j hjf hjd hjm' => by
            by_cases hjlt : j < nMin.toNat
            · rw [List.take_append_of_le_length (by omega), List.getElem_append_left (by omega)]
              exact hMinTr j (by omega) (by omega) hjm'
            · have hjeq : j = nMin.toNat := by simp [hMfL] at hjf; omega
              subst hjeq
              rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
                List.getElem_append_right (by omega)]
              simpa [hMdL] using hMfvTr)
          hta' (by simp [minors', hminL]) hti' hui' hbu' huv' hvv' hxs'
          (by simp only [List.length_cons] at hngB; omega)
          (v2Obs_listRealizes_monoOn_s1 (P := fun H => LkConstructor.Realizes H LkPersistMap.empty)
            hLeK (heapClosed_reach H _)
            (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLeK (heapClosed_reach H _) hq)
            (TwoZoneReach.step hCsR eTl) hTl)
          (hLiftR tlP (TwoZoneReach.step hCsR eTl))
          (liveStrIn_mono_on hLeK hIhR hIh) (hLiftR ihStr hIhR)
          (liveNameIn_mono_on hLeK (heapClosed_reach H _) hIndNmR hIndNm) (hLiftR indName hIndNmR)
          (liveExprIn_mono_on hLeK (heapClosed_reach H _) hIcR hIc) (hLiftR ic hIcR)
          (liveLevelsIn_mono_on hLeK (heapClosed_reach H _) hLvR hLv) (hLiftR lv hLvR)
          (liveExprIn_mono_on hLeK (heapClosed_reach H _) hMcR hMc) (hLiftR mC hMcR)
          (liveNameIn_mono_on hLeK (heapClosed_reach H _) (TwoZoneReach.root (by
            have hne := v2_pos_liveName_ne_zero hPfx
            simp only [v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
            simp only [bagSingle, ↓reduceIte]; omega)) hPfx)
          hFrL' hNdL'
          (fun j hj hjl => let ⟨hL, hR⟩ := hPar j hj hjl
            ⟨liveExprIn_mono_on hLeK (heapClosed_reach H _) hR hL, hLiftR _ hR⟩)
          (fun j hj hjl hjf hjd => by
            by_cases hjlt : j < nMin.toNat
            · have hget : minors'[j]'hjl = minors[j]'(by simp [minors'] at hjl; exact hjl) :=
                List.getElem_set_ne (by omega) hjl
              obtain ⟨hL, hTy, hR⟩ :=
                hMin j hjlt (by simp [minors'] at hjl; exact hjl) (by omega) (by omega)
              rw [hget, List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
              exact ⟨liveExprIn_mono_on hLeK (heapClosed_reach H _) hR hL,
                hLiftLctxTy _ _ hTy, hLiftR _ hR⟩
            · have hjeq : j = nMin.toNat := by omega
              subst hjeq; have hget : minors'[nMin.toNat]'hjl = mfv := List.getElem_set_self hjl
              rw [hget, List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              simp only [hMfL, hMdL, Nat.sub_self, List.getElem_cons_zero]
              exact ⟨hMfvL, hMfvTy, TwoZoneReach.root (by
                have hpos := v2Obs_bagOfArrPrefix_pos (n := (nMin + 1#64).toNat)
                  (by omega) hjl (by rw [hget]; exact hm0)
                rw [hget] at hpos; simp only [v2ObsRecRkeep, rcSupp, bagAdd]; omega)⟩)
          hPre5 hAl5
          (fun nMinF ngF lhF lnF teF taF minorsF tiF uiF buF uvF vvF xsF lctxNF HF extF tdF
            minFidsF minDomEsF mF hnF hMfFL hMdFL hNdF hFrLF hNdLF hLiftTyF hMinTrF htaF hminF
            htiF huiF hbuF huvF hvvF hxsF hngF hLe' hLift' hMinF hPreF hAlF =>
            hDone nMinF ngF lhF lnF teF taF minorsF tiF uiF buF uvF vvF xsF lctxNF HF extF tdF
              minFidsF minDomEsF mF hnF hMfFL hMdFL hNdF hFrLF hNdLF
              (fun f tyE hty => hLiftTyF f tyE (hLiftLctxTy f tyE hty)) hMinTrF
              htaF hminF htiF huiF hbuF huvF hvvF hxsF hngF
              (LkHeapLeOn.trans (hLe.anti fun p hp => heapReach_mono_roots
                (fun q hq => by simp only [v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
                (hLe'.anti fun p hp => hLiftBaseE p hp))
              (fun p hp => hLift' p (hLiftBase p hp)) hMinF hPreF hAlF)

end

#assert_std3 v2ObsMkAppNValSpec
#assert_std3 v2ObsLctxMkPiValSpec
#assert_std3 v2ObsLctxMkCdeclValSpec
#assert_std3 v2ObsPass5WhnfSpec
#assert_std3 v2ObsBuildMinorSpec
#assert_std3 v2ObsInferImplicitSpec
#assert_std3 V2IndObsPass5Callees
#assert_std3 v2Obs_p5_lctx_push_reach
#assert_std3 v2Obs_p5_lift_lctx_push
#assert_std3 v2Obs_p5_bagAdd_zero_left
#assert_std3 v2Obs_p5_bagArr_set_append
#assert_std3 v2Obs_p5_decOpt_step
#assert_std3 v2Obs_p5_inferImp_step
#assert_std3 v2Obs_p5_lctxFvarTy_push
#assert_std3 v2Obs_p5_mkAppN_val_step
#assert_std3 v2Obs_p5_mkPi_val_step
#assert_std3 v2Obs_p5_mkCdecl_val_step
#assert_std3 v2Obs_p5_mkLocalFor_step
#assert_std3 v2Obs_p5_inst1_step
#assert_std3 v2Obs_pass5c_recTy_walk
#assert_std3 v2Obs_pass5b_minorsLoop_walk

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargePass5Base
