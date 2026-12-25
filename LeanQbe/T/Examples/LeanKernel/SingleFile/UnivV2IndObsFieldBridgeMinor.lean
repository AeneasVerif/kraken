/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeMinorB
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeChecksBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsHeader
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseStages
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseInd
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFullyClosedTcEasy
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeL1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2AlgNameBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Field Bridge — Compiled `v2ObsBuildMinorInertSpec` Discharge (`0` `hFieldBr`!)
  (`SingleFile/UnivV2IndObsFieldBridgeMinor`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`v2ObsBuildMinorInertSpec`:** cache-ready compiled `lk_v2_ind_build_minor` spec extending
   `v2ObsBuildMinorSpec` ONLY with pure-data invariants (`v2ObsCtorFieldsClean lkenv4 lkIt = true`,
   `lkNameToVName lkIt.name ≠ vNameNatZero/Succ/StringOfList`, `∀ k hk, vd.IsPosField k
   (vC.fields[k]'hk)`, `v2ObsEnvSlotsMatch`, `v2ObsLctxAllCdecl`, `v2ObsTcCachesReadyAt`).
2. **`v2Obs_buildMinorInert_of_canon`:** constructively walks ALL 4 stages of compiled
   `lk_v2_ind_build_minor` (`v2IndBuildTeleLoop` + `v2Obs_isRecArgInert_of_canon` →
   `v2Obs_bm_afterTele_inert_walk` → `v2Obs_bm_ihLoop_inert_walk` → `v2Obs_bm_tail_inert_walk`)
   directly on real compiled `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` for EVERY
   WHNF-normal inductive (`False`, `True`, `Bool`, `Nat`, `Option`, `Prod`, `List`, `Vec`, `Eq`,
   `W`, `Tree`, etc.), with **ZERO `hFieldBr` and ZERO semantic TC hypotheses**!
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
    throwError "SingleFile.UnivV2IndObsFieldBridgeMinor leaked arch: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeMinor

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open TypeChecker.LocalCtxProofs
open Spec
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpCtors (lkExprMkAppExtSpec)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcCicUnifiedWpExprEq (lkExprEqvHeapSpec)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn liveLevelsIn_mono_on liveExprIn_liveObjAtH)
open UnivTcDefEqStructWpBase (vLCtxFreshFVar trExprS_open_fvar)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcSupp)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundBuild
open UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeStOps UnivV2SimpleIndSafePos
open UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeCheckCtorsBase
open UnivV2SimpleIndSafeRecArg UnivV2SimpleIndSafeRecBase
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1
open UnivV2IndObsStage3Base UnivV2IndObsStage3Pos
open UnivV2IndObsDischargeL1 UnivV2IndObsDischargePass5Tr UnivV2IndObsDischargePass5Base
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe UnivV2IndObsCalleesCloseStages
open UnivV2SoundStepLeafCloseInd UnivV2IndObsFullyClosedTcEasy
open UnivV2IndObsFinalCloseBuildMinorTr UnivV2IndObsFinalCloseBuildMinorHelpers
open UnivV2IndObsFinalCloseBuildMinorTail UnivV2IndObsFinalCloseBuildMinorStage
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnf2 UnivV2IndObsFieldBridgeC1
open UnivV2IndObsFieldBridgeClean UnivV2IndObsFieldBridgeRecArg UnivV2IndObsFieldBridgeMinorIh
open UnivV2IndObsFieldBridgeMinorIh2 UnivV2IndObsFieldBridgeMinorB
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 0. Pure `recFieldsOf` Prefix Helpers & `v2ObsBuildMinorInertSpec` -/

private theorem bm_bv64_mul8 (x : BitVec 64) : x * 8#64 = BitVec.ofNat 64 (x.toNat * 8) :=
  BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_mul, BitVec.toNat_ofNat])

private theorem bm_recFieldsOf_go_append (vd : VInductDecl) :
    ∀ (fi : Nat) (xs ys : List VExpr),
      VInductDecl.recFieldsOf.go vd fi (xs ++ ys) =
        VInductDecl.recFieldsOf.go vd fi xs ++
          VInductDecl.recFieldsOf.go vd (fi + xs.length) ys := by
  intro fi xs; induction xs generalizing fi with
  | nil => intro ys; simp [VInductDecl.recFieldsOf.go]
  | cons x xs ih =>
    intro ys; simp only [List.cons_append, VInductDecl.recFieldsOf.go, List.length_cons]
    have h1 := ih (fi + 1) ys
    rw [show fi + 1 + xs.length = fi + (xs.length + 1) by omega] at h1
    by_cases ho : vd.hasIndOcc x = true
    · simp only [ho, ↓reduceIte]; cases vd.parseRecField fi x <;> simp [h1]
    · simp only [ho, Bool.false_eq_true, ↓reduceIte, h1]

private theorem bm_recFieldsOf_take_succ (vd : VInductDecl) (fs : List VExpr) (n : Nat)
    (hn : n < fs.length) :
    VInductDecl.recFieldsOf.go vd 0 (fs.take (n + 1)) =
      VInductDecl.recFieldsOf.go vd 0 (fs.take n) ++
        (if vd.hasIndOcc (fs[n]'hn) = true then
          match vd.parseRecField n (fs[n]'hn) with
          | some (rA, tJ, rI) => [(n, rA, tJ, rI)]
          | none => []
        else []) := by
  rw [List.take_succ_eq_append_getElem hn, bm_recFieldsOf_go_append, Nat.zero_add,
    List.length_take_of_le (Nat.le_of_lt hn)]
  simp only [VInductDecl.recFieldsOf.go]
  by_cases ho : vd.hasIndOcc (fs[n]'hn) = true
  · simp only [ho, ↓reduceIte]; cases vd.parseRecField n (fs[n]'hn) <;> rfl
  · simp only [ho, Bool.false_eq_true, ↓reduceIte]

private theorem bm_recFieldsOf_go_lt (vd : VInductDecl) :
    ∀ (fi : Nat) (xs : List VExpr) (e : Nat × List VExpr × Nat × List VExpr),
      e ∈ VInductDecl.recFieldsOf.go vd fi xs → e.1 < fi + xs.length := by
  intro fi xs; induction xs generalizing fi with
  | nil => intro _ h; cases h
  | cons x xs ih =>
    intro e h; simp only [VInductDecl.recFieldsOf.go] at h
    by_cases ho : vd.hasIndOcc x = true
    · rw [ite_eq_left ho] at h
      cases hp : vd.parseRecField fi x with
      | none => rw [hp] at h; have := ih (fi + 1) e h; simp; omega
      | some p =>
        rcases p with ⟨rA, tJ, rI⟩; rw [hp] at h
        rcases List.mem_cons.mp h with rfl | htl
        · simp
        · have := ih (fi + 1) e htl; simp; omega
    · rw [ite_eq_right ho] at h; have := ih (fi + 1) e h; simp; omega

private theorem bm_recFieldsOf_go_len_le (vd : VInductDecl) :
    ∀ (fi : Nat) (xs : List VExpr), (VInductDecl.recFieldsOf.go vd fi xs).length ≤ xs.length := by
  intro fi xs; induction xs generalizing fi with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [VInductDecl.recFieldsOf.go, List.length_cons]
    by_cases ho : vd.hasIndOcc x = true
    · simp only [ho, ↓reduceIte]
      cases vd.parseRecField fi x with
      | none => dsimp only; have := ih (fi + 1); omega
      | some _ => dsimp only; have := ih (fi + 1); simp only [List.length_cons]; omega
    · simp only [ho, Bool.false_eq_true, ↓reduceIte]; have := ih (fi + 1); omega

private theorem bm_isPi_of_clean_tr {env : Spec.VEnv} {lkenv4 : LkEnv} {lpsRec : List LkName}
    {Δ : VLCtx} {e : LkExpr} {dV bV : VExpr}
    (hAllLam : ∀ entry ∈ Δ.entries, ∃ f? ty, entry = (f?, .vlam ty))
    (hLc : e.structLooseBVarRange = 0) (hCl : v2ObsExprClean e = true)
    (hTr : TrExprS env lkenv4 lpsRec Δ e (.forallE dV bV)) :
    ∃ un d b bi, e = .forallE un d b bi := by
  cases e with
  | forallE un d b bi => exact ⟨un, d, b, bi, rfl⟩
  | bvar _ => simp [LkExpr.structLooseBVarRange] at hLc
  | fvar fid =>
    exfalso
    have go : ∀ (es : List (Option LkName × VLocalDecl)) (v : VExpr),
        (∀ entry ∈ es, ∃ f? ty, entry = (f?, .vlam ty)) →
        vLCtxLookupFVar es fid = some v → ∃ k, v = .bvar k := by
      intro es; induction es with
      | nil => intro _ _ h; cases h
      | cons e es ihe =>
        intro v hA h; obtain ⟨f?, ty, rfl⟩ := hA e List.mem_cons_self
        cases f? with
        | none =>
          simp only [vLCtxLookupFVar] at h
          cases hR : vLCtxLookupFVar es fid with
          | none => rw [hR] at h; cases h
          | some ev =>
            rw [hR] at h; simp only [Option.map_some, Option.some.injEq] at h
            obtain ⟨k, rfl⟩ := ihe ev (fun x hx => hA x (List.mem_cons_of_mem _ hx)) hR
            exact ⟨k + 1, by simpa [VExpr.liftN] using h.symm⟩
        | some f =>
          simp only [vLCtxLookupFVar] at h
          by_cases hEq : (f == fid) = true
          · rw [ite_eq_left hEq] at h; cases h; exact ⟨0, rfl⟩
          · rw [ite_eq_right hEq] at h
            cases hR : vLCtxLookupFVar es fid with
            | none => rw [hR] at h; cases h
            | some ev =>
              rw [hR] at h; simp only [Option.map_some, Option.some.injEq] at h
              obtain ⟨k, rfl⟩ := ihe ev (fun x hx => hA x (List.mem_cons_of_mem _ hx)) hR
              exact ⟨k + 1, by simpa [VExpr.liftN] using h.symm⟩
    cases hTr with
    | fvar hLu => obtain ⟨k, hk⟩ := go _ _ hAllLam hLu; cases hk
  | lit l =>
    exfalso
    have hEqL : trLit l = .forallE dV bV :=
      ((show ∀ {v}, TrExprS env lkenv4 lpsRec Δ (.lit l) v → v = trLit l from fun h => by
        cases h; rfl) hTr).symm
    cases l with
    | natVal n => cases n <;> simp [trLit, trNatLit, vNatZero, vNatSucc] at hEqL
    | strVal s => simp [trLit, trStrLit] at hEqL
  | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ => cases hTr
  | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ => cases hCl

private theorem bm_ctorTypeClean_to_exprClean {lkenv4 : LkEnv} :
    ∀ {e : LkExpr}, v2ObsCtorTypeClean lkenv4 e = true → v2ObsExprClean e = true := by
  intro e; induction e with
  | forallE _ dom bd _ _ ihb =>
    intro h; simp only [v2ObsCtorTypeClean, Bool.and_eq_true] at h
    simp only [v2ObsExprClean, Bool.and_eq_true]; exact ⟨h.1.1.2, ihb h.2⟩
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | lit _ =>
    intro h; simp only [v2ObsCtorTypeClean, Bool.and_eq_true] at h; exact h.2
  | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ => intro h; simp [v2ObsCtorTypeClean,
      v2ObsExprClean] at h

public section

/-- Cache-ready compiled `lk_v2_ind_build_minor` spec extending `v2ObsBuildMinorSpec` ONLY with
pure-data invariants (`v2ObsCtorFieldsClean lkenv4 lkIt = true`, `lkNameToVName lkIt.name ≠
vNameNatZero/Succ/StringOfList`, `∀ k hk, vd.IsPosField k (vC.fields[k]'hk)`,
`v2ObsEnvSlotsMatch`, `v2ObsLctxAllCdecl`, `v2ObsTcCachesReadyAt`). -/
@[expose] def v2ObsBuildMinorInertSpec (env : Spec.VEnv) (lps : List LkName)
    (lkIt : LkInductiveType) (params indices : List VExpr) (resLvl : VLevel)
    (vCtors : List VInductCtor) (isKB hasLEB : Bool) (rt pool : BitVec 64) :
    Spec [i64, i64, i64] [i64] :=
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
      v2ObsCtorFieldsClean lkenv4 lkIt = true ∧
      lkNameToVName lkIt.name ≠ vNameNatZero ∧
      lkNameToVName lkIt.name ≠ vNameNatSucc ∧
      lkNameToVName lkIt.name ≠ vNameStringOfList ∧
      (∀ k (hk : k < vC.fields.length), vd.IsPosField k (vC.fields[k]'hk)) ∧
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
      v2ObsEnvSlotsMatch H0 ed0 lkenv4 ∧ v2ObsLctxAllCdecl H0 lctxNodes ∧
      v2ObsLctxFreshAt pfxNm ngIdx0 H0 lctxNodes ∧ v2ObsLctxNoDup H0 lctxNodes ∧
      v2ObsTcCachesReadyAt pfxNm ngIdx0 H0 envRaw ed0 lctxNodes td0 ∧
      (∀ k (_hk : k < nparams.toNat) (hkl : k < par.length) (hkf : k < parFids.length),
        LiveExprIn H0 (par[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
        HeapReach H0 (rcSupp Rkeep) (par[k]'hkl)) ∧
      V2IndObsEnvTableAligned m ed0 lkenv4 ∧
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr0 H0 ext0 ed0 td0 lctxNodes
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices par ta0
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F)) m ∧
      v2Obs_bmMinorInertQ env lps lpsRec lkIt params indices resLvl vCtors isKB hasLEB lkenv4
        parFids minFids mCFid pfxNm j hjm st rt pool envRaw stRaw lh nparams indName indConst
        ngPfx ngIdx0 nindices levels recNm mC nMin tmpFv par minors lctxNodes H0 ed0 rest F Q

end

/-! ## 1. Stage A — Field Loop & Parameter Loop Walkers (`v2IndBuildTeleLoop`) -/

private def bmTeleFieldsInertInv (Γc : Env)
    (env : Spec.VEnv) (lps lpsRec : List LkName) (lkIt : LkInductiveType)
    (params indices : List VExpr) (resLvl : VLevel) (vCtors : List VInductCtor)
    (isKB hasLEB : Bool) (lkenv4 : LkEnv) (vC : VInductCtor)
    (parFids minFids : List LkName) (mCFid pfxNm : LkName) (j : Nat)
    (st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ng0 nindices
      levels recNm mC nMin tmpFv ihStr cnm : BitVec 64)
    (par minors lctx0 : List (BitVec 64)) (H0 : LkHeapMap) (ed0 : LkDecodeEnvData)
    (rest : Bag) (F : Mem 64 → Prop) (Q : Post [i64]) (rem : Nat) : Prop :=
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  let paramsRec := params.map vd.shiftRec
  let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
    (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
  let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
  let retV := VExpr.apps (.const vIt.name vd.indLvlsInRec)
    (VExpr.bvars params.length (vC.fields.length + 1 + j) ++
      vC.indices.map (fun idx =>
        ((vd.shiftRec idx).liftN 1 vC.fields.length).liftN j vC.fields.length))
  ∀ (cur nbu nu i lh ln ng : BitVec 64) (te : BitVec 32)
    (ta ti ui bu uv vv xs lctxN : List (BitVec 64))
    (H : LkHeapMap) (ext : AllocMap) (td : LkDecodeTcStateData)
    (curE : LkExpr) (bFids : List LkName) (bDomEs : List LkExpr) (m : Mem 64),
    rem = vC.fields.length - nbu.toNat → nbu.toNat ≤ vC.fields.length →
    nbu.toNat + v2ForallArity curE ≤ 64 → i.toNat = nparams.toNat + nbu.toNat →
    bFids.length = nbu.toNat → bDomEs.length = nbu.toNat →
    nu.toNat = (VInductDecl.recFieldsOf.go vd 0 (vC.fields.take nbu.toNat)).length →
    ta.length = 32 → ti.length = 16 → ui.length = 16 → bu.length = 64 →
    uv.length = 64 → vv.length = 64 → xs.length = 32 →
    ng0.toNat ≤ ng.toNat → ng.toNat + (64 - nbu.toNat) * 257 + 2113 ≤ ng0.toNat + 20000 →
    (parFids ++ [mCFid] ++ minFids ++ bFids).Nodup →
    (∀ f ∈ parFids ++ [mCFid] ++ minFids ++ bFids, ∃ tyE, v2ObsLctxFvarTy H lctxN f tyE) →
    LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H →
    (∀ p ∈ lctx0, p ∈ lctxN) →
    v2ObsEnvSlotsMatch H ed0 lkenv4 → v2ObsLctxAllCdecl H lctxN →
    v2ObsLctxFreshAt pfxNm ng H lctxN → v2ObsLctxNoDup H lctxN →
    v2ObsTcCachesReadyAt pfxNm ng H envRaw ed0 lctxN td →
    cur ≠ 0#64 → LiveExprIn H cur curE → curE.structLooseBVarRange = 0 →
    v2ObsCtorTypeClean lkenv4 curE = true →
    TrExprS (vd.addIndTypes env) lkenv4 lpsRec
      (v2ObsPushLams Δcur bFids (shiftedFieldsL.take nbu.toNat)) curE
      (VExpr.foralls (shiftedFieldsL.drop nbu.toNat) retV) →
    (∀ k (_hk : k < nbu.toNat) (hkl : k < bu.length) (hkf : k < bFids.length)
        (hkd : k < bDomEs.length),
      LiveExprIn H (bu[k]'hkl) (.fvar (bFids[k]'hkf)) ∧
      v2ObsLctxFvarTy H lctxN (bFids[k]'hkf) (bDomEs[k]'hkd)) →
    (∀ u (hu : u < (VInductDecl.recFieldsOf.go vd 0 (vC.fields.take nbu.toNat)).length)
        (hul : u < uv.length),
      let entry := (VInductDecl.recFieldsOf.go vd 0 (vC.fields.take nbu.toNat))[u]'hu
      ∃ hlt : entry.1 < bu.length, uv[u]'hul = bu[entry.1]'hlt) →
    (∀ k (hk : k < bDomEs.length),
      v2ObsPiSpineInert lkenv4 (bDomEs[k]'hk) = true ∧
      v2ObsExprClean (bDomEs[k]'hk) = true ∧ (bDomEs[k]'hk).structLooseBVarRange = 0) →
    (∀ k (_h1 : k < bFids.length) (h2 : k < bDomEs.length) (h3 : k < shiftedFieldsL.length),
      TrExprS (vd.addIndTypes env) lkenv4 lpsRec
        (v2ObsPushLams Δcur (bFids.take k) (shiftedFieldsL.take k))
        (bDomEs[k]'h2) (shiftedFieldsL[k]'h3)) →
    v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed0 td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
        (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m →
    v2IndBuildTeleLoop Γc st rt
      (v2IndBuildMinorAfterTele Γc st rt cnm ihStr lh0 ln0 Q) rem cur nbu nu i m

private theorem bm_teleFields_afterRec_inert {Γc : Env}
    {env : Spec.VEnv} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {lkenv4 : LkEnv} {c0 : LkConstructor} {vC : VInductCtor}
    {parFids minFids : List LkName} {mCFid pfxNm : LkName} {ihBs : List UInt8} {j : Nat}
    {hjm : j < (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      resLvl hasLEB isKB).minorTele.length}
    {st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ng0 nindices
      levels recNm mC nMin tmpFv ihStr cnm : BitVec 64}
    {par minors lctx0 : List (BitVec 64)} {H0 : LkHeapMap} {ed0 : LkDecodeEnvData}
    {rest : Bag} {F : Mem 64 → Prop} {Q : Post [i64]}
    {rem : Nat} {cur nbu i lh ng lh1 ln1 ng1 ng3 loc nu' : BitVec 64} {te3 : BitVec 32}
    {ta3 ti ui bu uv' vv xs lctxN lctxN1 : List (BitVec 64)}
    {H H1 H3 : LkHeapMap} {ext3 : AllocMap} {td td3 : LkDecodeTcStateData}
    {un : LkName} {dom bd : LkExpr} {bi : LkBinderInfo}
    {unP domP bdP : BitVec 64} {sc : List UInt8}
    {bFids : List LkName} {bDomEs : List LkExpr} {m4 : Mem 64}
    (hPosHelp : V2IndObsPosHelperCallees Γc)
    (hEqvH : Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec)
    (hTag : Γc.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γc.Has "lk_inc" lkIncSpec) (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γc.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hAnon : Γc.Has "lk_name_anon" lkNameAnonSpec)
    (hRepPfx : Γc.Has "lk_name_replace_prefix" v2NameReplacePfxSpec)
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hMkAppN : Γc.Has "lk_v2_ind_mk_app_n" v2ObsMkAppNValSpec)
    (hMkC : Γc.Has "lk_expr_mk_const" v2ExprMkConstSpec)
    (hMkApp : Γc.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMkPi : Γc.Has "lk_lctx_mk_pi" v2ObsLctxMkPiValSpec)
    (hFindD : Γc.Has "lk_lctx_find_decl" lkLctxFindDeclSpec)
    (hUserNm : Γc.Has "lk_ldecl_user_name" (lkLdeclFieldSpec 2#32))
    (hAppAft : Γc.Has "lk_name_append_after" v2NameAppendAfterSpec)
    (hMkCd : Γc.Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclExactSpec)
    (hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForExactSpec)
    (hWhnf : ∀ ngC, Γc.Has "lk_v2_ind_tc_whnf" (v2ObsWhnfInertAtSpec pfxNm ngC rt pool))
    (hInfer : ∀ ngC, Γc.Has "lk_v2_ind_tc_infer" (v2ObsInferFvarAtSpec pfxNm ngC rt pool))
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64) (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParEq : nparams.toNat = params.length) (hIdxEq : nindices.toNat = indices.length)
    (hparL : par.length = 16) (hngB : ng0.toNat + 20000 ≤ 0xFFFFFFFF)
    (hParFL : parFids.length = params.length)
    (hLctx0 : LiveLctxChainMemSafe H0 lctx0 lh0) (hSub0 : ∀ p ∈ lctx0, p ∈ lctxN)
    (hAllCd0 : v2ObsLctxAllCdecl H0 lctx0)
    (hFr0 : v2ObsLctxFreshAt pfxNm ng0 H0 lctx0) (hNd0 : v2ObsLctxNoDup H0 lctx0)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm) (hIndNm0 : LiveNameIn H0 indName lkIt.name)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indName)
    (hIc0 : LiveExprIn H0 indConst (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indConst)
    (hCnm0 : LiveNameIn H0 cnm c0.name)
    (hCnmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) cnm)
    (hLv0 : LiveLevelsIn H0 levels (lps.map LkLevel.param))
    (hLvDb : ∀ u ∈ lps.map LkLevel.param, u.DepthBounded)
    (hLvR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) levels)
    (hMc0 : LiveExprIn H0 mC (.fvar mCFid))
    (hMcR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) mC)
    (hIh0 : LiveStrIn H0 ihStr ihBs)
    (hIhR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) ihStr)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < par.length) (hkf : k < parFids.length),
      LiveExprIn H0 (par[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
      HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) (par[k]'hkl))
    (hQ : v2Obs_bmMinorInertQ env lps lpsRec lkIt params indices resLvl vCtors isKB hasLEB lkenv4
      parFids minFids mCFid pfxNm j hjm st rt pool envRaw stRaw lh0 nparams indName indConst
      ngPfx ng0 nindices levels recNm mC nMin tmpFv par minors lctx0 H0 ed0 rest F Q)
    (ih : bmTeleFieldsInertInv Γc env lps lpsRec lkIt params indices resLvl vCtors isKB hasLEB
      lkenv4 vC parFids minFids mCFid pfxNm j st rt pool envRaw stRaw lh0 ln0 nparams indName
      indConst ngPfx ng0 nindices levels recNm mC nMin tmpFv ihStr cnm par minors lctx0 H0 ed0
      rest F Q rem)
    (hrem : rem + 1 = vC.fields.length - nbu.toNat) (hkLt : nbu.toNat < vC.fields.length)
    (hArPi : nbu.toNat + (1 + v2ForallArity bd) ≤ 64)
    (hiEq : i.toNat = nparams.toNat + nbu.toNat)
    (hbfL : bFids.length = nbu.toNat) (hbdL : bDomEs.length = nbu.toNat)
    (hta3L : ta3.length = 32) (htiL : ti.length = 16) (huiL : ui.length = 16)
    (hbuL : bu.length = 64) (huv'L : uv'.length = 64) (hvvL : vv.length = 64)
    (hxsL : xs.length = 32)
    (hngLe : ng.toNat + (64 - nbu.toNat) * 257 + 2113 ≤ ng0.toNat + 20000)
    (hng1Ge : ng0.toNat ≤ ng1.toNat) (hng1Le : ng1.toNat ≤ ng.toNat + 1)
    (hng3Ge : ng1.toNat ≤ ng3.toNat) (hng3Le : ng3.toNat ≤ ng1.toNat + 256)
    (hAllNd : (parFids ++ [mCFid] ++ minFids ++ bFids).Nodup)
    (hInLctx : ∀ f ∈ parFids ++ [mCFid] ++ minFids ++ bFids, ∃ tyE, v2ObsLctxFvarTy H lctxN f tyE)
    (hCurNe : cur ≠ 0#64) (hloc0 : loc ≠ 0#64)
    (hnbu1 : (nbu + 1#64).toNat = nbu.toNat + 1)
    (hCurLc : (LkExpr.forallE un dom bd bi).structLooseBVarRange = 0)
    (hCurCl : v2ObsCtorTypeClean lkenv4 (.forallE un dom bd bi) = true)
    (hCurTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids (params.map vd.shiftRec)).pushLam
        (some mCFid) (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
      let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
      let retV := VExpr.apps (.const vIt.name vd.indLvlsInRec)
        (VExpr.bvars params.length (vC.fields.length + 1 + j) ++
          vC.indices.map (fun idx =>
            ((vd.shiftRec idx).liftN 1 vC.fields.length).liftN j vC.fields.length))
      TrExprS (vd.addIndTypes env) lkenv4 lpsRec
        (v2ObsPushLams Δcur bFids (shiftedFieldsL.take nbu.toNat)) (.forallE un dom bd bi)
        (.forallE (shiftedFieldsL[nbu.toNat]'(by simp [shiftedFieldsL]; exact hkLt))
          (VExpr.foralls (shiftedFieldsL.drop (nbu.toNat + 1)) retV)))
    (hBuLive : ∀ k (_hk : k < nbu.toNat) (hkl : k < bu.length) (hkf : k < bFids.length)
        (hkd : k < bDomEs.length),
      LiveExprIn H (bu[k]'hkl) (.fvar (bFids[k]'hkf)) ∧
      v2ObsLctxFvarTy H lctxN (bFids[k]'hkf) (bDomEs[k]'hkd))
    (hBDomCl : ∀ k (hk : k < bDomEs.length),
      v2ObsPiSpineInert lkenv4 (bDomEs[k]'hk) = true ∧
      v2ObsExprClean (bDomEs[k]'hk) = true ∧ (bDomEs[k]'hk).structLooseBVarRange = 0)
    (hBDomTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids (params.map vd.shiftRec)).pushLam
        (some mCFid) (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
      let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
      ∀ k (_h1 : k < bFids.length) (h2 : k < bDomEs.length) (h3 : k < shiftedFieldsL.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams Δcur (bFids.take k) (shiftedFieldsL.take k))
          (bDomEs[k]'h2) (shiftedFieldsL[k]'h3))
    (hcPi : LkTwoZoneCtor H LkPersistMap.empty cur 7 [unP, domP, bdP] sc)
    (hBdL : LiveExprIn H bdP bd)
    (hCurR0 : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix nbu.toNat bu) (bagAdd (v2BagOfOptPtr lh0) rest)))))))) cur)
    (hLe1 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix nbu.toNat bu) (bagAdd (v2BagOfOptPtr lh0) rest))))))))) H H1)
    (hcPi1 : LkTwoZoneCtor H1 LkPersistMap.empty cur 7 [unP, domP, bdP] sc)
    (eBd1 : TwoZoneEdge H1 LkPersistMap.empty cur bdP)
    (hLocL1 : LiveExprIn H1 loc (.fvar (.num pfxNm ng.toNat)))
    (hPush1 : lctxN1 = lh1 :: lctxN)
    (hLocTy1 : v2ObsLctxFvarTy H1 lctxN1 (.num pfxNm ng.toNat) dom)
    (hFresh1 : ∀ fid' ty', v2ObsLctxFvarTy H lctxN fid' ty' → fid' ≠ .num pfxNm ng.toNat)
    (hLe13 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
      (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat (bu.set nbu.toNat loc))
          (bagAdd (v2BagOfOptPtr lh0) rest)))))))) H1 H3)
    (hLe03 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H3)
    (hLctxH : LiveLctxChainMemSafe H lctxN lh) (hLctx1 : LiveLctxChainMemSafe H1 lctxN1 lh1)
    (hLctx3 : LiveLctxChainMemSafe H3 lctxN1 lh1)
    (hLh1R : lh1 ≠ 1#64 → HeapReach H1 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
      (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat (bu.set nbu.toNat loc))
          (bagAdd (v2BagOfOptPtr lh0) rest))))))) lh1)
    (hSlot3 : v2ObsEnvSlotsMatch H3 ed0 lkenv4) (hAllCd3 : v2ObsLctxAllCdecl H3 lctxN1)
    (hFr3 : v2ObsLctxFreshAt pfxNm ng3 H3 lctxN1) (hNd3 : v2ObsLctxNoDup H3 lctxN1)
    (hRdy3 : v2ObsTcCachesReadyAt pfxNm ng3 H3 envRaw ed0 lctxN1 td3)
    (hnu'Eq :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      nu'.toNat = (VInductDecl.recFieldsOf.go vd 0 (vC.fields.take (nbu + 1#64).toNat)).length)
    (hUvMap' :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      ∀ u (hu : u < (VInductDecl.recFieldsOf.go vd 0 (vC.fields.take (nbu + 1#64).toNat)).length)
          (hul : u < uv'.length),
        let entry :=
          (VInductDecl.recFieldsOf.go vd 0 (vC.fields.take (nbu + 1#64).toNat))[u]'hu
        ∃ hlt : entry.1 < (bu.set nbu.toNat loc).length,
          uv'[u]'hul = (bu.set nbu.toNat loc)[entry.1]'hlt)
    (hPre4 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te3 H3 ext3 ed0 td3 lctxN1
      (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat (bu.set nbu.toNat loc))
          (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng3 nindices par ta3
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui (bu.set nbu.toNat loc)
          uv' vv xs F)) m4) :
    v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bdP0 m9 =>
      v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bdP0, loc, ()) (fun nxt m10 =>
        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m11 =>
          if nxt = 0#64 then v2IndBuildMinorAfterTele Γc st rt cnm ihStr lh0 ln0 Q 0#64
            (nbu + 1#64) nu' 15#32 m11
          else v2IndBuildTeleLoop Γc st rt
            (v2IndBuildMinorAfterTele Γc st rt cnm ihStr lh0 ln0 Q) rem nxt (nbu + 1#64)
            nu' (i + 1#64) m11) m10) m9) m4 := by
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids (params.map vd.shiftRec)).pushLam
    (some mCFid) (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
  let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
  let Rkeep0 := bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let RkeepE0 := bagAdd ed0.bag Rkeep0
  let bu1 := bu.set nbu.toNat loc
  let fidNew : LkName := .num pfxNm ng.toNat
  have hSub01 : ∀ p ∈ lctx0, p ∈ lctxN1 := fun p hp => by
    rw [hPush1]; exact List.mem_cons_of_mem _ (hSub0 p hp)
  have hLh4 := lkTwoZoneExt_to_liveHeapInv (by fperm hPre4.2.2.2.2.2.2.2.2.2.2.2)
    hPre4.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  have hcPi3 := lkTwoZoneCtor_monoOn hLe13.to_lkHeapMonoOn (TwoZoneReach.root (by
    simp only [rcSupp, bagAdd, v2BagOfOptPtr, hCurNe, ↓reduceIte, bagSingle]; omega)) hcPi1
  have ⟨eBd3, _, _, hGetBd3⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi3 (k := 2) (by simp) (by simp)
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun b mx => b = bdP ∧ mx = m4) hGet
    (hGetBd3 (by decide) m4 hLh4 _ _ ⟨rfl, rfl⟩)) fun b mx ⟨hbEq, hmx⟩ => ?_
  cases hbEq; cases hmx
  have hBdL3 : LiveExprIn H3 bdP bd :=
    liveExprIn_mono_on hLe13 (heapClosed_reach H1 _)
      (TwoZoneReach.step (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, hCurNe, ↓reduceIte, bagSingle]; omega)) eBd1)
      (liveExprIn_mono_on hLe1 (heapClosed_reach H _)
        (TwoZoneReach.step hCurR0 (v2_ctor_obj_cell64 (rt := rt) hcPi (k :=
          2) (by simp) (by simp)).1)
        hBdL)
  have hLocR1 : HeapReach H1 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
      (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat bu1) (bagAdd (v2BagOfOptPtr lh0) rest)))))))
      loc := TwoZoneReach.root (by
    have hlt1 : nbu.toNat < bu1.length := by simp [bu1, hbuL]; omega
    have hgetL : bu1[nbu.toNat]'hlt1 = loc := List.getElem_set_self hlt1
    have hpos := v2Obs_bagOfArrPrefix_pos (n := (nbu + 1#64).toNat) (by omega) hlt1
      (by rw [hgetL]; exact hloc0)
    rw [hgetL] at hpos; simp only [rcSupp, bagAdd]; omega)
  have hLocL3 := liveExprIn_mono_on hLe13 (heapClosed_reach H1 _) hLocR1 hLocL1
  refine ⟨_, v2Obs_p5_inst1_step hInst hPre4 hBdL3
    (TwoZoneReach.step (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, hCurNe, ↓reduceIte, bagSingle]; omega)) eBd3)
    hLocL3 (TwoZoneReach.root (by
      have hlt1 : nbu.toNat < bu1.length := by simp [bu1, hbuL]; omega
      have hgetL : bu1[nbu.toNat]'hlt1 = loc := List.getElem_set_self hlt1
      have hpos := v2Obs_bagOfArrPrefix_pos (n := (nbu + 1#64).toNat) (by omega) hlt1
        (by rw [hgetL]; exact hloc0)
      rw [hgetL] at hpos; simp only [bu1] at hpos; simp only [rcSupp, bagAdd]; omega))
    (fun nxt H5 m5 hLe5 hNxtL hPre5 => ?_), fun _ _ h => h⟩
  dsimp only
  have hPre5Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr nxt)
    (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat bu1) Rkeep0)))
    (fun q => by simp only [Rkeep0, bu1, bagAdd]; omega) hPre5
  refine ⟨_, v2_pos_dec_extra_step hDec hCurNe hPre5Sw fun _ H6 m6 hLe6 hPre6 => ?_,
    fun _ _ h => h⟩
  let R36 := bagAdd td3.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
    (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat bu1) Rkeep0)))
  have hLe35 : LkHeapLeOn (HeapReach H3 (rcSupp R36)) H3 H5 := hLe5.anti fun p hp =>
    heapReach_mono_roots (fun q hq => by
      simp only [R36, Rkeep0, bu1, rcSupp, bagAdd] at hq ⊢; omega) hp
  have hLe36 : LkHeapLeOn (HeapReach H3 (rcSupp R36)) H3 H6 :=
    LkHeapLeOn.trans hLe35 (hLe6.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [R36, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H3 _) hLe35 (fun _ hx =>
        TwoZoneReach.root hx) p hp))
  have hLe06 := LkHeapLeOn.trans hLe03 (hLe36.anti fun p hp => heapReach_mono_roots
    (fun q hq => by simp only [R36, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
    (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe03 (fun _ hx => TwoZoneReach.root hx) p
      hp))
  have hLh3R : lh1 ≠ 1#64 → HeapReach H3 (rcSupp R36) lh1 := fun hne => heapReach_mono_roots
    (fun q hq => by
      simp only [R36, rcSupp, bagAdd] at hq ⊢; omega) (v2Obs_bm_lctx_lh_reach hLctx3 hne)
  have hSlot6 := v2Obs_envSlotsMatch_mono (R := bagAdd td3.bag (bagAdd (v2BagOfOptPtr lh1)
    (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat bu1) Rkeep0))) hPre4.2.2.2.1
    hPre6.2.2.2.2.2.2.2.2.1.1.1 (hLe36.anti fun q hq => heapReach_mono_roots
      (fun x hx => by simp only [R36, rcSupp, bagAdd] at hx ⊢; omega) hq) hSlot3
  have hAllCd6 := v2Obs_lctxAllCdecl_mono hLe36 hLctx3 hLh3R hAllCd3
  have hFr6 := v2ObsLctxFreshAt_mono hLe36 hPre6.2.2.2.2.2.2.2.2.1.1.1 hLctx3 hLh3R (Nat.le_refl _)
    hFr3
  have hNd6 := v2ObsLctxNoDup_mono hLe36 hPre6.2.2.2.2.2.2.2.2.1.1.1 hLctx3 hLh3R hNd3
  have hRdy6 := v2Obs_tcCachesReadyAt_mono (R := bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat bu1)
    Rkeep0) hPre4.2.2.2.2.1 hLctx3 hPre6.2.2.2.2.2.2.2.2.1.1.1 hLe36 (Nat.le_refl _) hRdy3
  by_cases hnxt0 : nxt = 0#64
  · rw [ite_eq_left hnxt0]
    exact v2Obs_bm_afterTele_inert_walk (c0 := c0) (vC := vC) (parFids := parFids)
      (minFids := minFids) (bFids := bFids) (bDomEs := bDomEs) (ihBs := ihBs) (curE := .bvar 0)
      hPosHelp hEqvH hTag hGet hInc hDec hDecArr hAnon hRepPfx hInst hMkAppN hMkC hMkApp hMkPi
      hFindD hUserNm hAppAft hMkCd hMkLoc hWhnf hInfer hst192 hst2352 hst2480 hnpLe hniLe hParEq
      hIdxEq hparL hta3L htiL huiL (by simp [bu1, hbuL]) huv'L hvvL hxsL (by omega) (by omega)
      hngB (by omega) hLe06 hLctx0 hSub01 hSlot6 hAllCd0 hAllCd6 hFr0 hNd0 hFr6 hNd6 hRdy6 hPfx0
      hIndNm0 hIndNmR0 hIc0 hIcR0 hCnm0 hCnmR0 hLv0 hLvDb hLvR0 hMc0 hMcR0 hIh0 hIhR0 hPar0 hParFL
      (fun h => absurd h (by decide)) (hnxt0 ▸ hPre6) hQ
  · rw [ite_eq_right hnxt0]
    have hLiftTy06 : ∀ f tyE, v2ObsLctxFvarTy H lctxN f tyE →
        v2ObsLctxFvarTy H6 lctxN1 f tyE := fun f tyE hty =>
      v2ObsLctxFvarTy_mono hLe36 hLctx3 hLh3R (v2ObsLctxFvarTy_mono hLe13 hLctx1 hLh1R
        (v2Obs_p5_lctxFvarTy_push hLe1 hLctxH (fun hne =>
          heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (v2Obs_bm_lctx_lh_reach hLctxH hne)) hPush1 hty))
    have hFidNotOld : fidNew ∉ parFids ++ [mCFid] ++ minFids ++ bFids := by
      intro hmem; obtain ⟨tyE, hty⟩ := hInLctx fidNew hmem; exact hFresh1 fidNew tyE hty rfl
    have hAllNd' : (parFids ++ [mCFid] ++ minFids ++ (bFids ++ [fidNew])).Nodup := by
      have hPerm : (parFids ++ [mCFid] ++ minFids ++ (bFids ++ [fidNew])).Perm
          (fidNew :: (parFids ++ [mCFid] ++ minFids ++ bFids)) := by
        have h1 : parFids ++ [mCFid] ++ minFids ++ (bFids ++ [fidNew]) =
            (parFids ++ [mCFid] ++ minFids ++ bFids) ++ [fidNew] := by simp [List.append_assoc]
        rw [h1]; exact List.perm_append_singleton fidNew _
      exact hPerm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hFidNotOld, hAllNd⟩)
    have hFreshΔ : vLCtxFreshFVar (v2ObsPushLams Δcur bFids (shiftedFieldsL.take nbu.toNat))
        fidNew := by
      have hNotP : fidNew ∉ parFids := fun h => hFidNotOld (by simp [h])
      have hNeMc : mCFid ≠ fidNew := fun h => hFidNotOld (by simp [h])
      have hNotM : fidNew ∉ minFids := fun h => hFidNotOld (by simp [h])
      have hNotB : fidNew ∉ bFids := fun h => hFidNotOld (by simp [h])
      refine v2Obs_bm_pushLams_fresh_of_notin (v2Obs_bm_pushLams_fresh_of_notin ?_ hNotM) hNotB
      intro entry hent
      rcases List.mem_cons.mp hent with rfl | hrest
      · intro h; exact hNeMc (Option.some.inj h)
      · exact v2Obs_bm_pushLams_fresh_of_notin (fun _ h => by cases h) hNotP entry hrest
    simp only [v2ObsCtorTypeClean, Bool.and_eq_true] at hCurCl
    simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hCurLc
    cases hCurTr with
    | forallE hDomTr hBdTr =>
      have hNxtTr0 := trExprS_open_fvar hFreshΔ (by omega) hBdTr
      have hPushEq : (v2ObsPushLams Δcur bFids (shiftedFieldsL.take nbu.toNat)).pushLam
          (some fidNew) (shiftedFieldsL[nbu.toNat]'(by simp [shiftedFieldsL]; exact hkLt)) =
          v2ObsPushLams Δcur (bFids ++ [fidNew]) (shiftedFieldsL.take (nbu + 1#64).toNat) := by
        rw [hnbu1, List.take_succ_eq_append_getElem (by simp [shiftedFieldsL]; exact hkLt),
          v2ObsPushLams_append Δcur (by rw [hbfL, List.length_take_of_le (by
            simp [shiftedFieldsL]; omega)])]; rfl
      rw [hPushEq] at hNxtTr0
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      refine ih nxt (nbu + 1#64) nu' (i + 1#64) lh1 ln1 ng3 te3 ta3 ti ui bu1 uv' vv xs lctxN1 H6
        ext3 td3 (bd.instantiatePure 0 [.fvar fidNew] false) (bFids ++ [fidNew]) (bDomEs ++ [dom])
        m6 (by omega) (by omega) (by rw [v2Obs_bm_forallArity_inst1]; omega) (by omega)
        (by simp [hbfL, hnbu1]) (by simp [hbdL, hnbu1]) hnu'Eq hta3L htiL huiL (by simp [bu1, hbuL])
        huv'L hvvL hxsL (by omega) (by omega) hAllNd'
        (fun f hf => by
          by_cases hfn : f = fidNew
          · subst hfn
            exact ⟨dom, v2ObsLctxFvarTy_mono hLe36 hLctx3 hLh3R
              (v2ObsLctxFvarTy_mono hLe13 hLctx1 hLh1R hLocTy1)⟩
          · have hfOld : f ∈ parFids ++ [mCFid] ++ minFids ++ bFids := by
              simp only [List.mem_append, List.mem_singleton] at hf ⊢
              rcases hf with (((h1 | h2) | h3) | (h4 | h5))
              · exact Or.inl (Or.inl (Or.inl h1))
              · exact Or.inl (Or.inl (Or.inr h2))
              · exact Or.inl (Or.inr h3)
              · exact Or.inr h4
              · exact absurd h5 hfn
            obtain ⟨tyE, hty⟩ := hInLctx f hfOld; exact ⟨tyE, hLiftTy06 f tyE hty⟩)
        hLe06 hSub01 hSlot6 hAllCd6 hFr6 hNd6 hRdy6 hnxt0
        (liveExprIn_mono_on hLe6 (heapClosed_reach H5 _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, hnxt0, ↓reduceIte, bagSingle]; omega))
          (hNxtL hnxt0))
        (Nat.le_zero.mp (v2Obs_bm_inst1_fvar_bvarRange fidNew bd 0 (by omega)))
        (v2Obs_ctorTypeClean_inst1_fvar fidNew 0 hCurCl.2)
        (by rw [← hnbu1] at hNxtTr0; exact hNxtTr0)
        (fun k hk hkl hkf hkd => by
          by_cases hklt : k < nbu.toNat
          · have hget : bu1[k]'hkl = bu[k]'(by simp [bu1] at hkl; exact hkl) :=
              List.getElem_set_ne (by omega) hkl
            obtain ⟨hL, hTy⟩ := hBuLive k hklt (by
              simp [bu1] at hkl; exact hkl) (by omega) (by omega)
            have hne := (v2Obs_liveExpr_ctor_s1 hL).1
            have hR0 : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
                (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
                  (bagAdd (v2BagOfArrPrefix nbu.toNat bu) (bagAdd (v2BagOfOptPtr lh0) rest))))))))
                (bu[k]'(by simp [bu1] at hkl; exact hkl)) := TwoZoneReach.root (by
              have hpos := v2Obs_bagOfArrPrefix_pos hklt (by simp [bu1] at hkl; exact hkl) hne
              simp only [rcSupp, bagAdd]; omega)
            have hR1 : HeapReach H1 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
                (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
                  (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat bu1)
                    (bagAdd (v2BagOfOptPtr lh0) rest)))))))
                (bu[k]'(by simp [bu1] at hkl; exact hkl)) := TwoZoneReach.root (by
              have hpos := v2Obs_bagOfArrPrefix_pos (n := (nbu + 1#64).toNat) (by omega) hkl
                (by rw [hget]; exact hne)
              rw [hget] at hpos; simp only [rcSupp, bagAdd]; omega)
            have hR3 : HeapReach H3 (rcSupp (bagAdd td3.bag (bagAdd ed0.bag
                (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat bu1)
                  Rkeep0))))) (bu[k]'(by simp [bu1] at hkl; exact hkl)) := TwoZoneReach.root (by
              have hpos := v2Obs_bagOfArrPrefix_pos (n := (nbu + 1#64).toNat) (by omega) hkl
                (by rw [hget]; exact hne)
              rw [hget] at hpos; simp only [rcSupp, bagAdd]; omega)
            rw [hget, List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
            exact ⟨liveExprIn_mono_on hLe36 (heapClosed_reach H3 _) hR3
              (liveExprIn_mono_on hLe13 (heapClosed_reach H1 _) hR1
                (liveExprIn_mono_on hLe1 (heapClosed_reach H _) hR0 hL)),
              hLiftTy06 _ _ hTy⟩
          · have hke : k = nbu.toNat := by omega
            subst hke
            have hget : bu1[nbu.toNat]'hkl = loc := List.getElem_set_self hkl
            rw [hget, List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            simp only [hbfL, hbdL, Nat.sub_self, List.getElem_cons_zero]
            exact ⟨liveExprIn_mono_on hLe36 (heapClosed_reach H3 _) (TwoZoneReach.root (by
                have hpos := v2Obs_bagOfArrPrefix_pos (n := (nbu + 1#64).toNat) (by omega) hkl
                  (by rw [hget]; exact hloc0)
                rw [hget] at hpos; simp only [R36, rcSupp, bagAdd]; omega)) hLocL3,
              v2ObsLctxFvarTy_mono hLe36 hLctx3 hLh3R
                (v2ObsLctxFvarTy_mono hLe13 hLctx1 hLh1R hLocTy1)⟩)
        hUvMap'
        (fun k hk => by
          by_cases hklt : k < nbu.toNat
          · rw [List.getElem_append_left (by omega)]; exact hBDomCl k (by omega)
          · have hke : k = nbu.toNat := by simp [hbdL] at hk; omega
            subst hke; rw [List.getElem_append_right (by omega)]; simp only [hbdL, Nat.sub_self,
              List.getElem_cons_zero]
            exact ⟨hCurCl.1.1.1, hCurCl.1.1.2, hCurLc.1⟩)
        (fun k h1 h2 h3 => by
          by_cases hklt : k < nbu.toNat
          · rw [List.take_append_of_le_length (by omega), List.getElem_append_left (by omega)]
            exact hBDomTr k (by omega) (by omega) h3
          · have hke : k = nbu.toNat := by
              simp only [List.length_append, List.length_singleton, hbfL] at h1; omega
            subst hke
            have hTkB : (bFids ++ [fidNew]).take nbu.toNat = bFids := by
              rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
            have hGetD : (bDomEs ++ [dom])[nbu.toNat]'h2 = dom := by
              rw [List.getElem_append_right (by omega)]; simp [hbdL]
            rw [hTkB, hGetD]; exact hDomTr)
        hPre6

private theorem bm_write_bu_pre
    {st rt pool envRaw stRaw lh1 ln1 nparams indName indConst ngPfx ng1 nindices
      levels recNm mC nMin tmpFv nbu loc cur lh0 : BitVec 64} {te : BitVec 32}
    {par ta minors ti ui bu uv vv xs lctxN1 : List (BitVec 64)}
    {H1 : LkHeapMap} {ext : AllocMap} {ed0 : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {F : Mem 64 → Prop} {m2 : Mem 64} {kCont : Mem 64 → Prop}
    (hbuLt : nbu.toNat < bu.length)
    (hnbu1 : (nbu + 1#64).toNat = nbu.toNat + 1)
    (hPre1 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te H1 ext ed0 td lctxN1
      (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix nbu.toNat bu) (bagAdd (v2BagOfOptPtr lh0) rest)))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices par ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m2)
    (hk : ∀ m3, v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te H1 ext ed0 td lctxN1
      (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat (bu.set nbu.toNat loc))
          (bagAdd (v2BagOfOptPtr lh0) rest))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices par ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui (bu.set nbu.toNat loc)
          uv vv xs F)) m3 → kCont m3) :
    v2Wr64 (st + 2608#64 + nbu * 8#64) loc kCont m2 := by
  have hAddrBu : st + 2608#64 + nbu * 8#64 = st + 2608#64 + BitVec.ofNat 64 (nbu.toNat * 8) :=
    congrArg (st + 2608#64 + ·) (bm_bv64_mul8 nbu)
  obtain ⟨Rbu, hBu1, hBu2⟩ := v2Obs_array64_split_idx bu (st + 2608#64) nbu.toNat hbuLt loc
  have hm2 := hPre1.2.2.2.2.2.2.2.2.2.2.2
  let RwrBu : Mem 64 → Prop :=
    Rbu ⋆ LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
    td.mem (H1, ext) stRaw rt pool envRaw ⋆ ed0.mem (H1, ext) envRaw ⋆
    cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
    sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng1 ⋆
    cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
    cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
    cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆ array64 (st + 528#64) minors ⋆
    array64 (st + 2352#64) ti ⋆ array64 (st + 2480#64) ui ⋆
    array64 (st + 3120#64) uv ⋆ array64 (st + 3632#64) vv ⋆ array64 (st + 4144#64) xs ⋆ F
  refine ⟨bu[nbu.toNat]'hbuLt, RwrBu, ?_, fun m3 hm3 => ?_⟩
  · unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm2
    rw [hBu1] at hm2; rw [hAddrBu]; dsimp only [RwrBu]; fperm hm2
  rw [hAddrBu] at hm3
  let bu1 := bu.set nbu.toNat loc
  have hBagBu1 : bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
        (bagAdd (v2BagOfOptPtr lh0) rest)))) =
      bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat bu1) (bagAdd (v2BagOfOptPtr lh0) rest))) := by
    funext q; rw [hnbu1]
    have hSet := v2_bagOfArrPrefix_set_append (arr := bu) (n := nbu.toNat) (x := loc) hbuLt q
    simp only [bu1, bagAdd] at hSet ⊢; omega
  have hDomBu : ∀ q mx, v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 te
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices par ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu1 uv vv xs F)) mx →
      (∀ m0, v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 te
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices par ta
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m0 →
        q ∈ m0) → q ∈ mx := fun q mx hmx h0 =>
    v2Obs_cell64_dom_eq (st + 2608#64 + BitVec.ofNat 64 (nbu.toNat * 8)) (bu[nbu.toNat]'hbuLt)
      loc (F := Rbu ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
        cell (t := i32) (st + 164#64) te ⋆ sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng1 ⋆
        cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
        array64 (st + 2096#64) ta ⋆ cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆
        cell64 (st + 240#64) mC ⋆ cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆
        array64 (st + 528#64) minors ⋆ array64 (st + 2352#64) ti ⋆ array64 (st + 2480#64) ui ⋆
        array64 (st + 3120#64) uv ⋆ array64 (st + 3632#64) vv ⋆ array64 (st + 4144#64) xs ⋆
        F) mx
      (by unfold v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hmx
          dsimp only [bu1] at hmx; rw [hBu2] at hmx; fperm hmx)
      fun mA hmA => h0 mA (by
        unfold v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem; rw [hBu1]; fperm hmA)
  have hSpl3 := v2Obs_extSplit_dom_eq hPre1.2.2.2.2.2.2.2.2.2.1 hDomBu
  exact hk m3 ⟨hPre1.1, hPre1.2.1, hPre1.2.2.1, hPre1.2.2.2.1, hPre1.2.2.2.2.1, hPre1.2.2.2.2.2.1,
    hPre1.2.2.2.2.2.2.1, hPre1.2.2.2.2.2.2.2.1, hBagBu1 ▸ hPre1.2.2.2.2.2.2.2.2.1, hSpl3,
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H1) (rt := rt) (pool := pool)
      hSpl3 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
    by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
       rw [hBu2]; dsimp only [RwrBu] at hm3; fperm hm3⟩

private theorem bm_write_uv_pre
    {st rt pool envRaw stRaw lh1 ln1 nparams indName indConst ngPfx ng3 nindices
      levels recNm mC nMin tmpFv nu loc : BitVec 64} {te3 : BitVec 32}
    {par ta3 minors ti ui bu1 uv vv xs lctxN1 : List (BitVec 64)}
    {H3 : LkHeapMap} {ext3 : AllocMap} {ed0 : LkDecodeEnvData} {td3 : LkDecodeTcStateData}
    {R : Bag} {F : Mem 64 → Prop} {m4 : Mem 64} {kCont : Mem 64 → Prop}
    (huvLt : nu.toNat < uv.length)
    (hPre4 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te3 H3 ext3 ed0 td3 lctxN1 R
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng3 nindices par ta3
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu1 uv vv xs F)) m4)
    (hk : ∀ m5, v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te3 H3 ext3 ed0 td3 lctxN1 R
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng3 nindices par ta3
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu1 (uv.set nu.toNat loc)
          vv xs F)) m5 → kCont m5) :
    v2Wr64 (st + 3120#64 + nu * 8#64) loc kCont m4 := by
  have hAddrUv : st + 3120#64 + nu * 8#64 = st + 3120#64 + BitVec.ofNat 64 (nu.toNat * 8) :=
    congrArg (st + 3120#64 + ·) (bm_bv64_mul8 nu)
  obtain ⟨Ruv, hUv1, hUv2⟩ := v2Obs_array64_split_idx uv (st + 3120#64) nu.toNat huvLt loc
  have hm4 := hPre4.2.2.2.2.2.2.2.2.2.2.2
  let RwrUv : Mem 64 → Prop :=
    Ruv ⋆ LkTwoZoneExtInv rt H3 LkPersistMap.empty ext3 ⋆
    td3.mem (H3, ext3) stRaw rt pool envRaw ⋆ ed0.mem (H3, ext3) envRaw ⋆
    cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te3 ⋆
    sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng3 ⋆
    cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta3 ⋆
    cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
    cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆ array64 (st + 528#64) minors ⋆
    array64 (st + 2352#64) ti ⋆ array64 (st + 2480#64) ui ⋆ array64 (st + 2608#64) bu1 ⋆
    array64 (st + 3632#64) vv ⋆ array64 (st + 4144#64) xs ⋆ F
  refine ⟨uv[nu.toNat]'huvLt, RwrUv, ?_, fun m5 hm5 => ?_⟩
  · unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm4
    rw [hUv1] at hm4; rw [hAddrUv]; dsimp only [RwrUv]; fperm hm4
  rw [hAddrUv] at hm5
  let uv1 := uv.set nu.toNat loc
  have hDomUv : ∀ q mx, v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 te3
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng3 nindices par ta3
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu1 uv1 vv xs F)) mx →
      (∀ m0, v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 te3
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng3 nindices par ta3
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu1 uv vv xs F)) m0 →
        q ∈ m0) → q ∈ mx := fun q mx hmx h0 =>
    v2Obs_cell64_dom_eq (st + 3120#64 + BitVec.ofNat 64 (nu.toNat * 8)) (uv[nu.toNat]'huvLt)
      loc (F := Ruv ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
        cell (t := i32) (st + 164#64) te3 ⋆ sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng3 ⋆
        cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
        array64 (st + 2096#64) ta3 ⋆ cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆
        cell64 (st + 240#64) mC ⋆ cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆
        array64 (st + 528#64) minors ⋆ array64 (st + 2352#64) ti ⋆ array64 (st + 2480#64) ui ⋆
        array64 (st + 2608#64) bu1 ⋆ array64 (st + 3632#64) vv ⋆ array64 (st + 4144#64) xs ⋆
        F) mx
      (by unfold v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hmx
          dsimp only [uv1] at hmx; rw [hUv2] at hmx; fperm hmx)
      fun mA hmA => h0 mA (by
        unfold v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem; rw [hUv1]; fperm hmA)
  have hSpl5 := v2Obs_extSplit_dom_eq hPre4.2.2.2.2.2.2.2.2.2.1 hDomUv
  exact hk m5 ⟨hPre4.1, hPre4.2.1, hPre4.2.2.1, hPre4.2.2.2.1, hPre4.2.2.2.2.1, hPre4.2.2.2.2.2.1,
    hPre4.2.2.2.2.2.2.1, hPre4.2.2.2.2.2.2.2.1, hPre4.2.2.2.2.2.2.2.2.1, hSpl5,
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H3) (rt := rt) (pool := pool)
      hSpl5 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
    by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
       rw [hUv2]; dsimp only [RwrUv] at hm5; fperm hm5⟩

private theorem bm_uvMap_append {vd : VInductDecl} {fields : List VExpr}
    {bu uv : List (BitVec 64)} {nbu nu loc : BitVec 64} {rA rI : List VExpr} {tJ : Nat}
    (hkLt : nbu.toNat < fields.length) (hbuLt : nbu.toNat < bu.length)
    (hnuEq : nu.toNat = (VInductDecl.recFieldsOf.go vd 0 (fields.take nbu.toNat)).length)
    (hAppRec : VInductDecl.recFieldsOf.go vd 0 (fields.take (nbu + 1#64).toNat) =
      VInductDecl.recFieldsOf.go vd 0 (fields.take nbu.toNat) ++ [(nbu.toNat, rA, tJ, rI)])
    (hUvMap : ∀ u (hu : u < (VInductDecl.recFieldsOf.go vd 0 (fields.take nbu.toNat)).length)
        (hul : u < uv.length),
      let r := ((VInductDecl.recFieldsOf.go vd 0 (fields.take nbu.toNat))[u]'hu).1
      ∃ hr : r < bu.length, uv[u]'hul = bu[r]'hr) :
    ∀ u (hu : u < (VInductDecl.recFieldsOf.go vd 0 (fields.take (nbu + 1#64).toNat)).length)
        (hul : u < (uv.set nu.toNat loc).length),
      let r := ((VInductDecl.recFieldsOf.go vd 0 (fields.take (nbu + 1#64).toNat))[u]'hu).1
      ∃ hr : r < (bu.set nbu.toNat loc).length,
        (uv.set nu.toNat loc)[u]'hul = (bu.set nbu.toNat loc)[r]'hr := by
  intro u hu hul; revert hu; rw [hAppRec]; intro hu
  by_cases hult : u < nu.toNat
  · have hultG : u < (VInductDecl.recFieldsOf.go vd 0 (fields.take nbu.toNat)).length := by omega
    rw [List.getElem_append_left hultG]
    obtain ⟨hlt, hEq⟩ := hUvMap u hultG (by simp at hul; exact hul)
    have hLtN : ((VInductDecl.recFieldsOf.go vd 0 (fields.take nbu.toNat))[u]'hultG).1 <
        nbu.toNat := by
      have h1 := bm_recFieldsOf_go_lt vd 0 (fields.take nbu.toNat) _ (List.getElem_mem hultG)
      rw [Nat.zero_add, List.length_take_of_le (Nat.le_of_lt hkLt)] at h1; exact h1
    exact ⟨by simp [hlt], by
      simp only [List.getElem_set_ne (by omega : nu.toNat ≠ u),
        List.getElem_set_ne (Nat.ne_of_gt hLtN), hEq]⟩
  · have hue : u = nu.toNat := by
      simp only [List.length_append, List.length_singleton] at hu; omega
    subst hue; rw [List.getElem_append_right (by omega)]
    have hSub : nu.toNat - (VInductDecl.recFieldsOf.go vd 0 (fields.take nbu.toNat)).length = 0 :=
      by omega
    simp only [hSub, List.getElem_cons_zero]
    exact ⟨by simp [hbuLt], by simp⟩

private theorem bm_uvMap_keep {vd : VInductDecl} {fields : List VExpr}
    {bu uv : List (BitVec 64)} {nbu loc : BitVec 64}
    (hkLt : nbu.toNat < fields.length)
    (hSameRec : VInductDecl.recFieldsOf.go vd 0 (fields.take (nbu + 1#64).toNat) =
      VInductDecl.recFieldsOf.go vd 0 (fields.take nbu.toNat))
    (hUvMap : ∀ u (hu : u < (VInductDecl.recFieldsOf.go vd 0 (fields.take nbu.toNat)).length)
        (hul : u < uv.length),
      let r := ((VInductDecl.recFieldsOf.go vd 0 (fields.take nbu.toNat))[u]'hu).1
      ∃ hr : r < bu.length, uv[u]'hul = bu[r]'hr) :
    ∀ u (hu : u < (VInductDecl.recFieldsOf.go vd 0 (fields.take (nbu + 1#64).toNat)).length)
        (hul : u < uv.length),
      let r := ((VInductDecl.recFieldsOf.go vd 0 (fields.take (nbu + 1#64).toNat))[u]'hu).1
      ∃ hr : r < (bu.set nbu.toNat loc).length, uv[u]'hul = (bu.set nbu.toNat loc)[r]'hr := by
  intro u hu hul; revert hu; rw [hSameRec]; intro hu
  obtain ⟨hlt, hEq⟩ := hUvMap u hu hul
  have hLtN : ((VInductDecl.recFieldsOf.go vd 0 (fields.take nbu.toNat))[u]'hu).1 < nbu.toNat := by
    have h1 := bm_recFieldsOf_go_lt vd 0 (fields.take nbu.toNat) _ (List.getElem_mem hu)
    rw [Nat.zero_add, List.length_take_of_le (Nat.le_of_lt hkLt)] at h1; exact h1
  exact ⟨by simp [hlt], by simp only [List.getElem_set_ne (Nat.ne_of_gt hLtN), hEq]⟩

private theorem bm_teleFields_inert_walk {Γc : Env}
    {env : Spec.VEnv} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {lkenv4 : LkEnv} {c0 : LkConstructor} {vC : VInductCtor}
    {parFids minFids : List LkName} {mCFid pfxNm : LkName} {ihBs : List UInt8} {j : Nat}
    {hjm : j < (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      resLvl hasLEB isKB).minorTele.length}
    {st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ng0 nindices
      levels recNm mC nMin tmpFv ihStr cnm : BitVec 64}
    {par minors lctx0 : List (BitVec 64)} {H0 : LkHeapMap} {ed0 : LkDecodeEnvData}
    {rest : Bag} {F : Mem 64 → Prop} {Q : Post [i64]}
    (hPosHelp : V2IndObsPosHelperCallees Γc)
    (hEqvH : Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec)
    (hTag : Γc.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γc.Has "lk_inc" lkIncSpec) (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γc.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hAnon : Γc.Has "lk_name_anon" lkNameAnonSpec)
    (hRepPfx : Γc.Has "lk_name_replace_prefix" v2NameReplacePfxSpec)
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hMkAppN : Γc.Has "lk_v2_ind_mk_app_n" v2ObsMkAppNValSpec)
    (hMkC : Γc.Has "lk_expr_mk_const" v2ExprMkConstSpec)
    (hMkApp : Γc.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMkPi : Γc.Has "lk_lctx_mk_pi" v2ObsLctxMkPiValSpec)
    (hFindD : Γc.Has "lk_lctx_find_decl" lkLctxFindDeclSpec)
    (hUserNm : Γc.Has "lk_ldecl_user_name" (lkLdeclFieldSpec 2#32))
    (hAppAft : Γc.Has "lk_name_append_after" v2NameAppendAfterSpec)
    (hMkCd : Γc.Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclExactSpec)
    (hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForExactSpec)
    (hWhnf : ∀ ngC, Γc.Has "lk_v2_ind_tc_whnf" (v2ObsWhnfInertAtSpec pfxNm ngC rt pool))
    (hInfer : ∀ ngC, Γc.Has "lk_v2_ind_tc_infer" (v2ObsInferFvarAtSpec pfxNm ngC rt pool))
    (hIsRec : Γc.Has "lk_v2_ind_is_rec_arg"
      (v2ObsIsRecArgInertSpec env lps lkIt params indices resLvl vCtors isKB hasLEB rt pool))
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64) (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParEq : nparams.toNat = params.length) (hIdxEq : nindices.toNat = indices.length)
    (hparL : par.length = 16) (hngB : ng0.toNat + 20000 ≤ 0xFFFFFFFF)
    (hVCGet : vCtors[j]? = some vC) (hCnmV : lkNameToVName c0.name = vC.name)
    (hLpsNd : lps.Nodup)
    (hEnvCl : (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      resLvl hasLEB isKB |>.addIndTypes env).Closed)
    (hNonLit : lkNameToVName lkIt.name ≠ vNameNatZero ∧
      lkNameToVName lkIt.name ≠ vNameNatSucc ∧ lkNameToVName lkIt.name ≠ vNameStringOfList)
    (hPosFields : ∀ k (hk : k < vC.fields.length),
      (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
        resLvl hasLEB isKB).IsPosField k (vC.fields[k]'hk))
    (hElim : (hasLEB = false ∧ lpsRec = lps) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps))
    (hParFL : parFids.length = params.length) (hMinFL : minFids.length = j)
    (hLctx0 : LiveLctxChainMemSafe H0 lctx0 lh0) (hAllCd0 : v2ObsLctxAllCdecl H0 lctx0)
    (hFr0 : v2ObsLctxFreshAt pfxNm ng0 H0 lctx0) (hNd0 : v2ObsLctxNoDup H0 lctx0)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm) (hIndNm0 : LiveNameIn H0 indName lkIt.name)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indName)
    (hIc0 : LiveExprIn H0 indConst (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indConst)
    (hCnm0 : LiveNameIn H0 cnm c0.name)
    (hCnmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) cnm)
    (hLv0 : LiveLevelsIn H0 levels (lps.map LkLevel.param))
    (hLvDb : ∀ u ∈ lps.map LkLevel.param, u.DepthBounded)
    (hLvR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) levels)
    (hMc0 : LiveExprIn H0 mC (.fvar mCFid))
    (hMcR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) mC)
    (hIh0 : LiveStrIn H0 ihStr ihBs)
    (hIhR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) ihStr)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < par.length) (hkf : k < parFids.length),
      LiveExprIn H0 (par[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
      HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) (par[k]'hkl))
    (hQ : v2Obs_bmMinorInertQ env lps lpsRec lkIt params indices resLvl vCtors isKB hasLEB lkenv4
      parFids minFids mCFid pfxNm j hjm st rt pool envRaw stRaw lh0 nparams indName indConst
      ngPfx ng0 nindices levels recNm mC nMin tmpFv par minors lctx0 H0 ed0 rest F Q) :
    ∀ rem, bmTeleFieldsInertInv Γc env lps lpsRec lkIt params indices resLvl vCtors isKB hasLEB
      lkenv4 vC parFids minFids mCFid pfxNm j st rt pool envRaw stRaw lh0 ln0 nparams indName
      indConst ngPfx ng0 nindices levels recNm mC nMin tmpFv ihStr cnm par minors lctx0 H0 ed0
      rest F Q rem := by
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids (params.map vd.shiftRec)).pushLam
    (some mCFid) (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
  let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
  let Rkeep0 := bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let RkeepE0 := bagAdd ed0.bag Rkeep0
  intro rem; induction rem with
  | zero =>
    intro cur nbu nu i lh ln ng te ta ti ui bu uv vv xs lctxN H ext td curE bFids bDomEs m
      hrem hnbuLe hArB _ hbfL hbdL hnuEq htaL htiL huiL hbuL huvL hvvL hxsL hngGe hngLe
      hAllNd hInLctx hLe0 hSub0 hSlot hAllCd hFr hNd hRdy hCurNe hCurL hCurLc _ hCurTr
      hBuLive hUvMap hBDomCl hBDomTr hPre
    have hnbuEq : nbu.toNat = vC.fields.length := by omega
    have hDrop : shiftedFieldsL.drop nbu.toNat = [] :=
      List.drop_eq_nil_of_le (by simp [shiftedFieldsL, hnbuEq])
    have hTake : shiftedFieldsL.take nbu.toNat = shiftedFieldsL :=
      List.take_of_length_le (by simp [shiftedFieldsL, hnbuEq])
    rw [hDrop, hTake] at hCurTr
    have hNotPi : ∀ un d b bi, curE ≠ .forallE un d b bi := by
      intro un d b bi hEq; rw [hEq] at hCurTr
      generalize hTgt : VExpr.apps (.const vIt.name vd.indLvlsInRec) _ = tgt at hCurTr
      cases hCurTr
      have hNe : ∀ ys d b, VExpr.apps (.const vIt.name vd.indLvlsInRec) ys ≠ .forallE d b := by
        intro ys d b; cases hR : ys.reverse with
        | nil => have hN := List.reverse_eq_nil_iff.mp hR; subst hN; simp [VExpr.apps]
        | cons y yt =>
          have hS : ys = yt.reverse ++ [y] := by
            rw [← List.reverse_reverse ys, hR, List.reverse_cons]
          rw [hS, VExpr.apps_append]; simp [VExpr.apps]
      exact hNe _ _ _ hTgt
    have hLh := lkTwoZoneExt_to_liveHeapInv (by fperm hPre.2.2.2.2.2.2.2.2.2.2.2)
      hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    obtain ⟨tg, htgNe7, hTagS⟩ := v2Obs_bm_liveExpr_ne_forallE_tag hLh hCurL hNotPi
    dsimp only [v2IndBuildTeleLoop]
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun r m1 => r = tg ∧ m1 = m) hTag hTagS)
      fun r m1 ⟨hr, hm1⟩ => ?_
    subst hr; subst hm1
    have hRecFull : VInductDecl.recFieldsOf.go vd 0 (vC.fields.take nbu.toNat) = vd.recFieldsOf
      vC := by
      rw [hnbuEq, List.take_length]; rfl
    have hnuFull : nu.toNat = (vd.recFieldsOf vC).length := by rw [← hRecFull]; exact hnuEq
    have hnuLe : nu.toNat ≤ 64 := by
      have hle := bm_recFieldsOf_go_len_le vd 0 vC.fields
      have h1 : (vd.recFieldsOf vC).length ≤ vC.fields.length := hle
      omega
    exact ⟨htgNe7, v2Obs_bm_afterTele_inert_walk (c0 := c0) (vC := vC) (parFids := parFids)
      (minFids := minFids) (bFids := bFids) (bDomEs := bDomEs) (ihBs := ihBs) (curE := curE)
      hPosHelp hEqvH hTag hGet hInc hDec hDecArr hAnon hRepPfx hInst hMkAppN hMkC hMkApp hMkPi
      hFindD hUserNm hAppAft hMkCd hMkLoc hWhnf hInfer hst192 hst2352 hst2480 hnpLe hniLe hParEq
      hIdxEq hparL htaL htiL huiL hbuL huvL hvvL hxsL (by omega) (by omega) hngB hngGe hLe0 hLctx0
      hSub0 hSlot hAllCd0 hAllCd hFr0 hNd0 hFr hNd hRdy hPfx0 hIndNm0 hIndNmR0 hIc0 hIcR0 hCnm0
      hCnmR0 hLv0 hLvDb hLvR0 hMc0 hMcR0 hIh0 hIhR0 hPar0 hParFL
      (fun _ => ⟨hVCGet, hCnmV, hLpsNd, hEnvCl, hElim, hMinFL, hnbuEq, by omega, by omega,
        hnuFull, hnuLe, hAllNd, hInLctx, hCurNe, hCurL, hCurLc, hCurTr, hBuLive,
        fun u hu hul => by
          dsimp only [vd, vIt] at hRecFull
          revert hu; rw [← hRecFull]; intro hu; exact hUvMap u hu hul,
        hBDomCl, hBDomTr⟩) hPre hQ⟩
  | succ rem ih =>
    intro cur nbu nu i lh ln ng te ta ti ui bu uv vv xs lctxN H ext td curE bFids bDomEs m
      hrem hnbuLe hArB hiEq hbfL hbdL hnuEq htaL htiL huiL hbuL huvL hvvL hxsL hngGe hngLe
      hAllNd hInLctx hLe0 hSub0 hSlot hAllCd hFr hNd hRdy hCurNe hCurL hCurLc hCurCl hCurTr
      hBuLive hUvMap hBDomCl hBDomTr hPre
    have hkLt : nbu.toNat < vC.fields.length := by omega
    have hShLt : nbu.toNat < shiftedFieldsL.length := by simp [shiftedFieldsL]; exact hkLt
    rw [List.drop_eq_getElem_cons hShLt] at hCurTr
    change TrExprS (vd.addIndTypes env) lkenv4 lpsRec
      (v2ObsPushLams Δcur bFids (shiftedFieldsL.take nbu.toNat)) curE
      (.forallE (shiftedFieldsL[nbu.toNat]'hShLt) _) at hCurTr
    have hAllLam : ∀ entry ∈ (v2ObsPushLams Δcur bFids (shiftedFieldsL.take nbu.toNat)).entries,
        ∃ f? ty, entry = (f?, .vlam ty) := by
      intro entry hent
      simp only [v2ObsPushLams_entries, Δcur, VLCtx.pushLam, VLCtx.empty, List.append_nil,
        List.mem_append, List.mem_cons, List.mem_map] at hent
      rcases hent with ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩ | rfl | ⟨p, _, rfl⟩ <;> exact ⟨_, _, rfl⟩
    obtain ⟨un, dom, bd, bi, rfl⟩ :=
      bm_isPi_of_clean_tr hAllLam hCurLc (bm_ctorTypeClean_to_exprClean hCurCl) hCurTr
    have hCurCl' := hCurCl
    simp only [v2ObsCtorTypeClean, Bool.and_eq_true, decide_eq_true_eq] at hCurCl'
    have hCurLc' := hCurLc
    simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hCurLc'
    have hArPi : nbu.toNat + (1 + v2ForallArity bd) ≤ 64 := by simpa [v2ForallArity] using hArB
    rcases hCurL with ⟨unP, domP, bdP, hcPi, hUnL, hDomL, hBdL⟩
    have hLh := lkTwoZoneExt_to_liveHeapInv (by fperm hPre.2.2.2.2.2.2.2.2.2.2.2)
      hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    obtain ⟨hdr, _, htgEq, _, _, hmHdr⟩ := liveCtor_sep hLh hcPi
    dsimp only [v2IndBuildTeleLoop]
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun tg m1 => tg = 7#32 ∧ m1 = m) hTag
      (by dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcPi.2.1]; decide)]
          refine ⟨hdr, _, by fperm hmHdr, ?_, rfl⟩
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htgEq]))
      fun tg m1 ⟨htg, hm1⟩ => ?_
    cases htg; cases hm1; rw [ite_eq_right (by decide)]
    have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨nparams, _, by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0,
      ?_⟩
    have hNotLt : ¬ (i.ult nparams = true) := by simp [BitVec.ult]; omega
    dsimp only; rw [ite_eq_right hNotLt]
    have hPfxH := liveNameIn_mono_on hLe0 (heapClosed_reach H0 _) (TwoZoneReach.root (by
      have hne := v2_pos_liveName_ne_zero hPfx0
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, hne, ↓reduceIte, bagSingle]; omega))
      hPfx0
    have hPreMk := v2_pos_tcPre_rebag (R2 :=
      bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
      (bagAdd (v2BagOfArrPrefix nbu.toNat bu) (bagAdd (v2BagOfOptPtr lh0) rest))))
      (fun q => by simp only [bagAdd]; omega) hPre
    refine v2Obs_bm_mkLocalForExact_step hMkLoc hst192 (by omega) hPfxH hSlot hAllCd hFr hNd hRdy
      ⟨unP, domP, bdP, hcPi, hUnL, hDomL, hBdL⟩
      (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, hCurNe, ↓reduceIte, bagSingle]; omega))
      hPreMk fun loc lh1 ln1 ng1 H1 lctxN1 m2 hle1 hng1 hSlot1 hAllCd1 hFr1 hNd1 hRdy1
        h0f hne1 hPre1 => ?_
    have hLe01 := LkHeapLeOn.trans hLe0 (hle1.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0 (fun _ hx => TwoZoneReach.root hx) p
        hp))
    have hng1Ge : ng0.toNat ≤ ng1.toNat := by
      rcases hng1 with rfl | rfl
      · exact hngGe
      · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
    have hng1Le : ng1.toNat ≤ ng.toNat + 1 := by
      rcases hng1 with rfl | rfl
      · omega
      · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
    by_cases hloc0 : loc = 0#64
    · subst hloc0; rw [ite_eq_left rfl]
      obtain ⟨_, hlctxEq⟩ := h0f rfl
      have hPre1' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix nbu.toNat bu) Rkeep0)) (fun q => by
          simp only [Rkeep0, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre1
      exact v2Obs_bm_afterTele_inert_walk (c0 := c0) (vC := vC) (parFids := parFids)
        (minFids := minFids) (bFids := bFids) (bDomEs := bDomEs) (ihBs := ihBs) (curE := .bvar 0)
        hPosHelp hEqvH hTag hGet hInc hDec hDecArr hAnon hRepPfx hInst hMkAppN hMkC hMkApp hMkPi
        hFindD hUserNm hAppAft hMkCd hMkLoc hWhnf hInfer hst192 hst2352 hst2480 hnpLe hniLe hParEq
        hIdxEq hparL htaL htiL huiL hbuL huvL hvvL hxsL (by omega) (by omega) hngB hng1Ge hLe01
        hLctx0 (hlctxEq ▸ hSub0) hSlot1 hAllCd0 hAllCd1 hFr0 hNd0 hFr1 hNd1 hRdy1 hPfx0 hIndNm0
        hIndNmR0 hIc0 hIcR0 hCnm0 hCnmR0 hLv0 hLvDb hLvR0 hMc0 hMcR0 hIh0 hIhR0 hPar0 hParFL
        (fun h => absurd h (by decide)) hPre1' hQ
    · rw [ite_eq_right hloc0]
      obtain ⟨_, hLocL1, hPush1, _, hLocTy1, hFresh1⟩ := hne1 hloc0
      have hSub01 : ∀ p ∈ lctx0, p ∈ lctxN1 := fun p hp => by
        rw [hPush1]; exact List.mem_cons_of_mem _ (hSub0 p hp)
      have hbuLt : nbu.toNat < bu.length := by omega
      have hnbu1 : (nbu + 1#64).toNat = nbu.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      let bu1 := bu.set nbu.toNat loc
      refine bm_write_bu_pre hbuLt hnbu1 hPre1 fun m3 hPre3 => ?_
      have hCurR0 : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
            (bagAdd (v2BagOfArrPrefix nbu.toNat bu) (bagAdd (v2BagOfOptPtr lh0) rest)))))))) cur :=
        TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, hCurNe, ↓reduceIte, bagSingle]; omega)
      have hcPi1 := lkTwoZoneCtor_monoOn hle1.to_lkHeapMonoOn hCurR0 hcPi
      have ⟨eDom1, _, _, hGetDom1⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi1 (k :=
        1) (by simp) (by simp)
      have ⟨eBd1, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi1 (k := 2) (by simp) (by simp)
      have hLh3 := lkTwoZoneExt_to_liveHeapInv (by fperm hPre3.2.2.2.2.2.2.2.2.2.2.2)
        hPre3.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun d mx => d = domP ∧ mx = m3) hGet
        (hGetDom1 (by decide) m3 hLh3 _ _ ⟨rfl, rfl⟩)) fun d mx ⟨hdEq, hmx⟩ => ?_
      cases hdEq; cases hmx
      -- Call `v2ObsIsRecArgInertSpec`!
      let restRec := bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat bu1)
        (bagAdd (v2BagOfOptPtr lh0) rest))
      let RkeepRec := bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr ngPfx)
        restRec))
      have hLift01 : ∀ p, HeapReach H0 (rcSupp Rkeep0) p → HeapReach H1 (rcSupp RkeepRec) p :=
        fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [RkeepRec, restRec, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H0 _)
            (hLe01.anti fun q hq => heapReach_mono_roots
              (fun x hx => by simp only [Rkeep0, rcSupp, bagAdd] at hx ⊢; omega) hq)
            (fun _ hx => TwoZoneReach.root hx) p hp)
      have hDomL1 : LiveExprIn H1 domP dom :=
        liveExprIn_mono_on hle1 (heapClosed_reach H _)
          (TwoZoneReach.step hCurR0 (v2_ctor_obj_cell64 (rt := rt) hcPi (k :=
            1) (by simp) (by simp)).1)
          hDomL
      have hDomR1 : HeapReach H1 (rcSupp RkeepRec) domP :=
        TwoZoneReach.step (TwoZoneReach.root (by
          simp only [RkeepRec, restRec, rcSupp, bagAdd, v2BagOfOptPtr, hCurNe, ↓reduceIte,
            bagSingle]; omega)) eDom1
      have hDomTr : TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams Δcur bFids (shiftedFieldsL.take nbu.toNat)) dom
          (((vd.shiftRec (vC.fields[nbu.toNat]'hkLt)).liftN 1 nbu.toNat).liftN j nbu.toNat) := by
        cases hCurTr with
        | forallE hD _ => simpa [shiftedFieldsL] using hD
      let allFids := parFids ++ [mCFid] ++ minFids ++ bFids
      let allTys := params.map vd.shiftRec ++ [vd.motiveBase vIt] ++ vd.minorTele.take j ++
        shiftedFieldsL.take nbu.toNat
      have hΔEq : v2ObsPushLams Δcur bFids (shiftedFieldsL.take nbu.toNat) =
          v2ObsPushLams .empty allFids allTys := by
        have h1 : (v2ObsPushLams .empty parFids (params.map vd.shiftRec)).pushLam (some mCFid)
            (vd.motiveBase vIt) =
            v2ObsPushLams .empty (parFids ++ [mCFid])
              (params.map vd.shiftRec ++ [vd.motiveBase vIt]) := by
          rw [v2ObsPushLams_append .empty (by simp [hParFL])]; rfl
        have h2 : Δcur = v2ObsPushLams .empty (parFids ++ [mCFid] ++ minFids)
            (params.map vd.shiftRec ++ [vd.motiveBase vIt] ++ vd.minorTele.take j) := by
          dsimp only [Δcur]; rw [v2ObsPushLams_append .empty (by simp [hParFL]), ← h1]
        dsimp only [allFids, allTys]
        rw [v2ObsPushLams_append .empty (by
          simp only [List.length_append, List.length_singleton, List.length_map, List.length_take,
            hParFL, hMinFL, vd, vIt]; omega), ← h2]
      have hPos1 : v2IndPosPre st rt pool envRaw stRaw lh1 ln1 te nparams indName indConst ngPfx
          ng1 nindices par ta H1 ext ed0 td lctxN1 restRec pfxNm lkIt.name
          (.const lkIt.name (lps.map LkLevel.param))
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu1 uv vv xs F) m3 :=
        ⟨hst192, by omega, hnpLe, hniLe, hparL, htaL,
         liveNameIn_mono_on hLe01 (heapClosed_reach H0 _) (TwoZoneReach.root (by
           have hne := v2_pos_liveName_ne_zero hPfx0
           simp only [rcSupp, bagAdd, v2BagOfOptPtr, hne, ↓reduceIte, bagSingle]
           omega)) hPfx0,
         liveNameIn_mono_on hLe01 (heapClosed_reach H0 _)
           (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
             hIndNmR0) hIndNm0, hLift01 _ hIndNmR0,
         liveExprIn_mono_on hLe01 (heapClosed_reach H0 _)
           (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
             hIcR0) hIc0, hLift01 _ hIcR0,
         fun p hp hpl =>
           ⟨.fvar (parFids[p]'(by omega)),
            liveExprIn_mono_on hLe01 (heapClosed_reach H0 _)
              (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                (hPar0 p hp hpl (by omega)).2) (hPar0 p hp hpl (by omega)).1,
            hLift01 _ (hPar0 p hp hpl (by omega)).2⟩, hPre3⟩
      refine v2Call1_mono (v2Obs_call1_of_has
        (k := fun isr m4 => ∃ te3 ng3 ta3 H3 ext3 td3,
          (isr = 0#32 ∨ isr = 1#32) ∧ ng1.toNat ≤ ng3.toNat ∧
          v2ObsEnvSlotsMatch H3 ed0 lkenv4 ∧ v2ObsLctxAllCdecl H3 lctxN1 ∧
          v2ObsLctxFreshAt pfxNm ng3 H3 lctxN1 ∧ v2ObsLctxNoDup H3 lctxN1 ∧
          v2ObsTcCachesReadyAt pfxNm ng3 H3 envRaw ed0 lctxN1 td3 ∧
          (te3 = 0#32 → (isr ≠ 0#32 ↔
            (vd.hasIndOcc (vC.fields[nbu.toNat]'hkLt) = true ∧
             (vd.parseRecField nbu.toNat (vC.fields[nbu.toNat]'hkLt)).isSome = true))) ∧
          v2IndPosPost st rt pool envRaw stRaw lh1 ln1 te3 nparams indName indConst ngPfx ng1 ng3
            nindices par ta3 H1 H3 ext ext3 ed0 td3 lctxN1 restRec
            (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu1 uv vv xs F) m4)
        hIsRec
        ⟨envRaw, stRaw, lh1, ln1, te, nparams, indName, indConst, ngPfx, ng1, nindices, par, ta,
         lctxN1, H1, ext, ed0, td, restRec, pfxNm, dom, lkenv4, lpsRec, allFids, parFids, allTys,
         j, nbu.toNat, vC, hkLt,
         v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu1 uv vv xs F,
         hPos1, hParEq, hIdxEq, by omega, hNonLit.1, hNonLit.2.1, hNonLit.2.2, hLpsNd, hElim,
         by dsimp only [allFids, allTys, shiftedFieldsL]
            simp only [List.length_append, List.length_singleton, List.length_map, List.length_take,
              List.length_mapIdx, hParFL, hMinFL, hbfL]
            have hjLe : j ≤ vd.minorTele.length := Nat.le_of_lt hjm
            omega,
         hAllNd, hParFL,
         by simp only [allFids, List.length_append, List.length_singleton, hParFL, hMinFL, hbfL],
         by dsimp only [allFids]
            rw [List.append_assoc, List.append_assoc,
              List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)],
         fun p hp hpl hpf =>
           ⟨liveExprIn_mono_on hLe01 (heapClosed_reach H0 _)
              (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                (hPar0 p hp hpl hpf).2) (hPar0 p hp hpl hpf).1,
            hLift01 _ (hPar0 p hp hpl hpf).2⟩,
         fun f hf => by
           obtain ⟨ty0, hty0⟩ := hInLctx f hf
           exact ⟨ty0, v2Obs_p5_lctxFvarTy_push hle1 hPre.2.2.2.2.2.2.2.1 (fun hne =>
             heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
               (v2Obs_bm_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 hne)) hPush1 hty0⟩,
         hSlot1, hAllCd1, hFr1, hNd1, hRdy1, hDomL1, hDomR1, hCurLc'.1, hCurCl'.1.1.1,
         hCurCl'.1.1.2, hCurCl'.1.2, hPosFields nbu.toNat hkLt, hΔEq ▸ hDomTr,
         fun isr te3 ng3 ta3 H3 ext3 td3 m4 hIsr hng3Ge hSlot3 hAllCd3 hFr3 hNd3 hRdy3 hIff
           hPost3 => ⟨te3, ng3, ta3, H3, ext3, td3, hIsr, hng3Ge, hSlot3, hAllCd3, hFr3, hNd3,
             hRdy3, hIff, hPost3⟩⟩)
        fun isr m4 ⟨te3, ng3, ta3, H3, ext3, td3, hIsr, hng3Ge, hSlot3, hAllCd3, hFr3, hNd3,
          hRdy3, hIff, hPost3⟩ => ?_
      obtain ⟨hta3L, hng3Le, hPres13, hPre4_raw⟩ := hPost3
      have hPre4 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te3 H3 ext3 ed0 td3 lctxN1
          (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat bu1) Rkeep0))
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng3 nindices par ta3
            (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu1 uv vv xs F)) m4 :=
        v2_pos_tcPre_rebag (fun q => by simp only [restRec, Rkeep0, bagAdd]; omega) hPre4_raw
      have hLe13 : LkHeapLeOn (HeapReach H1 (rcSupp RkeepRec)) H1 H3 := hPres13.2
      have hLe03 := LkHeapLeOn.trans hLe01 (hLe13.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [RkeepRec, restRec, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe01 (fun _ hx => TwoZoneReach.root hx)
          p hp))
      have hm4 := hPre4.2.2.2.2.2.2.2.2.2.2.2
      refine ⟨te3, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm4; fperm hm4, ?_⟩
      dsimp only
      by_cases hte3 : te3 ≠ 0#32
      · rw [ite_eq_left hte3]
        exact v2Obs_bm_afterTele_inert_walk (c0 := c0) (vC := vC) (parFids := parFids)
          (minFids := minFids) (bFids := bFids) (bDomEs := bDomEs) (ihBs := ihBs) (curE := .bvar 0)
          hPosHelp hEqvH hTag hGet hInc hDec hDecArr hAnon hRepPfx hInst hMkAppN hMkC hMkApp hMkPi
          hFindD hUserNm hAppAft hMkCd hMkLoc hWhnf hInfer hst192 hst2352 hst2480 hnpLe hniLe
          hParEq hIdxEq hparL hta3L htiL huiL (by simp [bu1, hbuL]) huvL hvvL hxsL (by omega)
          (by omega) hngB (by omega) hLe03 hLctx0 hSub01 hSlot3 hAllCd0 hAllCd3 hFr0 hNd0 hFr3 hNd3
          hRdy3 hPfx0 hIndNm0 hIndNmR0 hIc0 hIcR0 hCnm0 hCnmR0 hLv0 hLvDb hLvR0 hMc0 hMcR0 hIh0
          hIhR0 hPar0 hParFL (fun h => absurd h hte3) hPre4 hQ
      · rw [ite_eq_right hte3]
        have hte30 : te3 = 0#32 := Classical.not_not.mp hte3
        have hIff0 := hIff hte30
        have hStepRec := bm_recFieldsOf_take_succ vd vC.fields nbu.toNat hkLt
        have hLh1R : lh1 ≠ 1#64 → HeapReach H1 (rcSupp RkeepRec) lh1 := fun hne =>
          heapReach_mono_roots (fun q hq => by simp only [RkeepRec, rcSupp, bagAdd] at hq ⊢; omega)
            (v2Obs_bm_lctx_lh_reach hPre1.2.2.2.2.2.2.2.1 hne)
        have hnuLeNbu : nu.toNat ≤ nbu.toNat := by
          have h1 := bm_recFieldsOf_go_len_le vd 0 (vC.fields.take nbu.toNat)
          rw [List.length_take_of_le (Nat.le_of_lt hkLt)] at h1
          dsimp only [vd, vIt] at h1; omega
        by_cases hisr : isr ≠ 0#32
        · rw [ite_eq_left hisr]
          obtain ⟨hOccT, hParS⟩ := hIff0.mp hisr
          obtain ⟨⟨rA, tJ, rI⟩, hParseEq⟩ := Option.isSome_iff_exists.mp hParS
          have hAppRec : VInductDecl.recFieldsOf.go vd 0 (vC.fields.take (nbu + 1#64).toNat) =
              VInductDecl.recFieldsOf.go vd 0 (vC.fields.take nbu.toNat) ++ [(nbu.toNat, rA, tJ,
                rI)] := by
            rw [hnbu1, hStepRec, ite_eq_left hOccT, hParseEq]
          have huvLt : nu.toNat < uv.length := by omega
          let uv1 := uv.set nu.toNat loc
          refine bm_write_uv_pre huvLt hPre4 fun m5 hPre5 => ?_
          have hnu1 : (nu + 1#64).toNat = nu.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          exact bm_teleFields_afterRec_inert hPosHelp hEqvH hTag hGet hInc hDec hDecArr hAnon
            hRepPfx hInst hMkAppN hMkC hMkApp hMkPi hFindD hUserNm hAppAft hMkCd hMkLoc hWhnf
            hInfer hst192 hst2352 hst2480 hnpLe hniLe hParEq hIdxEq hparL hngB hParFL hLctx0 hSub0
            hAllCd0 hFr0 hNd0 hPfx0 hIndNm0 hIndNmR0 hIc0 hIcR0 hCnm0 hCnmR0 hLv0 hLvDb hLvR0 hMc0
            hMcR0 hIh0 hIhR0 hPar0 hQ ih hrem hkLt hArPi hiEq hbfL hbdL hta3L htiL huiL hbuL
            (by simp [huvL]) hvvL hxsL hngLe hng1Ge hng1Le hng3Ge hng3Le hAllNd hInLctx hCurNe
            hloc0 hnbu1 hCurLc hCurCl hCurTr hBuLive hBDomCl hBDomTr hcPi hBdL hCurR0 hle1 hcPi1
            eBd1 hLocL1 hPush1 hLocTy1 hFresh1
            (hLe13.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [RkeepRec, restRec, rcSupp, bagAdd] at hq ⊢; omega) hp)
            hLe03 hPre.2.2.2.2.2.2.2.1 hPre1.2.2.2.2.2.2.2.1 hPre4.2.2.2.2.2.2.2.1
            (fun hne => heapReach_mono_roots
              (fun q hq => by simp only [RkeepRec, restRec, rcSupp, bagAdd] at hq ⊢; omega)
              (hLh1R hne)) hSlot3 hAllCd3 hFr3 hNd3 hRdy3
            (by dsimp only; dsimp only [vd, vIt] at hAppRec; rw [hAppRec]; simp [hnu1, hnuEq])
            (bm_uvMap_append hkLt hbuLt hnuEq hAppRec hUvMap) hPre5
        · rw [ite_eq_right hisr]
          have hNotBoth : ¬ (vd.hasIndOcc (vC.fields[nbu.toNat]'hkLt) = true ∧
              (vd.parseRecField nbu.toNat (vC.fields[nbu.toNat]'hkLt)).isSome = true) :=
            fun h => hisr (hIff0.mpr h)
          have hSameRec : VInductDecl.recFieldsOf.go vd 0 (vC.fields.take (nbu + 1#64).toNat) =
              VInductDecl.recFieldsOf.go vd 0 (vC.fields.take nbu.toNat) := by
            rw [hnbu1, hStepRec]
            by_cases ho : vd.hasIndOcc (vC.fields[nbu.toNat]'hkLt) = true
            · rw [ite_eq_left ho]
              cases hp : vd.parseRecField nbu.toNat (vC.fields[nbu.toNat]'hkLt) with
              | none => simp
              | some _ => exact False.elim (hNotBoth ⟨ho, by simp [hp]⟩)
            · rw [ite_eq_right ho, List.append_nil]
          exact bm_teleFields_afterRec_inert hPosHelp hEqvH hTag hGet hInc hDec hDecArr hAnon
            hRepPfx hInst hMkAppN hMkC hMkApp hMkPi hFindD hUserNm hAppAft hMkCd hMkLoc hWhnf
            hInfer hst192 hst2352 hst2480 hnpLe hniLe hParEq hIdxEq hparL hngB hParFL hLctx0 hSub0
            hAllCd0 hFr0 hNd0 hPfx0 hIndNm0 hIndNmR0 hIc0 hIcR0 hCnm0 hCnmR0 hLv0 hLvDb hLvR0 hMc0
            hMcR0 hIh0 hIhR0 hPar0 hQ ih hrem hkLt hArPi hiEq hbfL hbdL hta3L htiL huiL hbuL huvL
            hvvL hxsL hngLe hng1Ge hng1Le hng3Ge hng3Le hAllNd hInLctx hCurNe hloc0 hnbu1 hCurLc
            hCurCl hCurTr hBuLive hBDomCl hBDomTr hcPi hBdL hCurR0 hle1 hcPi1 eBd1 hLocL1 hPush1
            hLocTy1 hFresh1
            (hLe13.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [RkeepRec, restRec, rcSupp, bagAdd] at hq ⊢; omega) hp)
            hLe03 hPre.2.2.2.2.2.2.2.1 hPre1.2.2.2.2.2.2.2.1 hPre4.2.2.2.2.2.2.2.1
            (fun hne => heapReach_mono_roots
              (fun q hq => by simp only [RkeepRec, restRec, rcSupp, bagAdd] at hq ⊢; omega)
              (hLh1R hne)) hSlot3 hAllCd3 hFr3 hNd3 hRdy3
            (by dsimp only; dsimp only [vd, vIt] at hSameRec; rw [hSameRec]; exact hnuEq)
            (bm_uvMap_keep hkLt hSameRec hUvMap) hPre4

private theorem bm_teleParams_inert_walk {Γc : Env}
    {env : Spec.VEnv} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {lkenv4 : LkEnv} {c0 : LkConstructor} {vC : VInductCtor}
    {parFids minFids : List LkName} {mCFid pfxNm : LkName} {ihBs : List UInt8} {j : Nat}
    {hjm : j < (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      resLvl hasLEB isKB).minorTele.length}
    {st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ng0 nindices
      levels recNm mC nMin tmpFv ihStr cnm : BitVec 64}
    {par ta0 minors ti0 ui0 bu0 uv0 vv0 xs0 lctx0 : List (BitVec 64)}
    {H0 : LkHeapMap} {ext0 : AllocMap} {ed0 : LkDecodeEnvData} {td0 : LkDecodeTcStateData}
    {rest : Bag} {F : Mem 64 → Prop} {Q : Post [i64]}
    (hPosHelp : V2IndObsPosHelperCallees Γc)
    (hEqvH : Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec)
    (hTag : Γc.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γc.Has "lk_inc" lkIncSpec) (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γc.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hAnon : Γc.Has "lk_name_anon" lkNameAnonSpec)
    (hRepPfx : Γc.Has "lk_name_replace_prefix" v2NameReplacePfxSpec)
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hMkAppN : Γc.Has "lk_v2_ind_mk_app_n" v2ObsMkAppNValSpec)
    (hMkC : Γc.Has "lk_expr_mk_const" v2ExprMkConstSpec)
    (hMkApp : Γc.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMkPi : Γc.Has "lk_lctx_mk_pi" v2ObsLctxMkPiValSpec)
    (hFindD : Γc.Has "lk_lctx_find_decl" lkLctxFindDeclSpec)
    (hUserNm : Γc.Has "lk_ldecl_user_name" (lkLdeclFieldSpec 2#32))
    (hAppAft : Γc.Has "lk_name_append_after" v2NameAppendAfterSpec)
    (hMkCd : Γc.Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclExactSpec)
    (hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForExactSpec)
    (hWhnf : ∀ ngC, Γc.Has "lk_v2_ind_tc_whnf" (v2ObsWhnfInertAtSpec pfxNm ngC rt pool))
    (hInfer : ∀ ngC, Γc.Has "lk_v2_ind_tc_infer" (v2ObsInferFvarAtSpec pfxNm ngC rt pool))
    (hIsRec : Γc.Has "lk_v2_ind_is_rec_arg"
      (v2ObsIsRecArgInertSpec env lps lkIt params indices resLvl vCtors isKB hasLEB rt pool))
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64) (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParEq : nparams.toNat = params.length) (hIdxEq : nindices.toNat = indices.length)
    (hparL : par.length = 16) (hta0L : ta0.length = 32) (hti0L : ti0.length = 16)
    (hui0L : ui0.length = 16) (hbu0L : bu0.length = 64) (huv0L : uv0.length = 64)
    (hvv0L : vv0.length = 64) (hxs0L : xs0.length = 32)
    (hngB : ng0.toNat + 20000 ≤ 0xFFFFFFFF)
    (hVCGet : vCtors[j]? = some vC) (hCnmV : lkNameToVName c0.name = vC.name)
    (hLpsNd : lps.Nodup)
    (hEnvCl : (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      resLvl hasLEB isKB |>.addIndTypes env).Closed)
    (hNonLit : lkNameToVName lkIt.name ≠ vNameNatZero ∧
      lkNameToVName lkIt.name ≠ vNameNatSucc ∧ lkNameToVName lkIt.name ≠ vNameStringOfList)
    (hPosFields : ∀ k (hk : k < vC.fields.length),
      (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
        resLvl hasLEB isKB).IsPosField k (vC.fields[k]'hk))
    (hElim : (hasLEB = false ∧ lpsRec = lps) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps))
    (hParFL : parFids.length = params.length) (hMinFL : minFids.length = j)
    (hAllNd0 : (parFids ++ [mCFid] ++ minFids).Nodup)
    (hInLctx0 : ∀ f ∈ parFids ++ [mCFid] ++ minFids, ∃ tyE, v2ObsLctxFvarTy H0 lctx0 f tyE)
    (hLctx0 : LiveLctxChainMemSafe H0 lctx0 lh0)
    (hAllCd0 : v2ObsLctxAllCdecl H0 lctx0) (hFr0 : v2ObsLctxFreshAt pfxNm ng0 H0 lctx0)
    (hNd0 : v2ObsLctxNoDup H0 lctx0)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm) (hIndNm0 : LiveNameIn H0 indName lkIt.name)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indName)
    (hIc0 : LiveExprIn H0 indConst (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indConst)
    (hCnm0 : LiveNameIn H0 cnm c0.name)
    (hCnmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) cnm)
    (hLv0 : LiveLevelsIn H0 levels (lps.map LkLevel.param))
    (hLvDb : ∀ u ∈ lps.map LkLevel.param, u.DepthBounded)
    (hLvR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) levels)
    (hMc0 : LiveExprIn H0 mC (.fvar mCFid))
    (hMcR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) mC)
    (hIh0 : LiveStrIn H0 ihStr ihBs)
    (hIhR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) ihStr)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < par.length) (hkf : k < parFids.length),
      LiveExprIn H0 (par[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
      HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) (par[k]'hkl))
    (hQ : v2Obs_bmMinorInertQ env lps lpsRec lkIt params indices resLvl vCtors isKB hasLEB lkenv4
      parFids minFids mCFid pfxNm j hjm st rt pool envRaw stRaw lh0 nparams indName indConst
      ngPfx ng0 nindices levels recNm mC nMin tmpFv par minors lctx0 H0 ed0 rest F Q) :
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
    let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
    let paramsRec := params.map vd.shiftRec
    let fieldsRec := vC.fields.map vd.shiftRec
    let retBase := VExpr.apps (.const vIt.name vd.indLvlsInRec)
      (VExpr.bvars params.length vC.fields.length ++ vC.indices.map vd.shiftRec)
    ∀ (remP : Nat) (cur i : BitVec 64) (H : LkHeapMap) (curE : LkExpr) (m : Mem 64),
      remP = nparams.toNat - i.toNat → i.toNat ≤ nparams.toNat →
      i.toNat + v2ForallArity curE ≤ nparams.toNat + 64 →
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H →
      v2ObsEnvSlotsMatch H ed0 lkenv4 → v2ObsLctxAllCdecl H lctx0 →
      v2ObsTcCachesReadyAt pfxNm ng0 H envRaw ed0 lctx0 td0 →
      cur ≠ 0#64 → LiveExprIn H cur curE → curE.structLooseBVarRange = 0 →
      v2ObsCtorTypeClean lkenv4 curE = true →
      TrExprS (vd.addIndTypes env) lkenv4 lpsRec
        (v2ObsPushLams .empty (parFids.take i.toNat) (paramsRec.take i.toNat)) curE
        (VExpr.foralls (paramsRec.drop i.toNat ++ fieldsRec) retBase) →
      v2IndTcPre st rt pool envRaw stRaw lh0 ln0 0#32 H ext0 ed0 td0 lctx0
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx)
          rest)))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng0 nindices par ta0
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F)) m →
      v2IndBuildTeleLoop Γc st rt
        (v2IndBuildMinorAfterTele Γc st rt cnm ihStr lh0 ln0 Q) (remP + vC.fields.length)
        cur 0#64 0#64 i m := by
  dsimp only
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  let paramsRec := params.map vd.shiftRec
  let fieldsRec := vC.fields.map vd.shiftRec
  let retBase := VExpr.apps (.const vIt.name vd.indLvlsInRec)
    (VExpr.bvars params.length vC.fields.length ++ vC.indices.map vd.shiftRec)
  let Rkeep0 := bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let RkeepE0 := bagAdd ed0.bag Rkeep0
  have hLh0R0 : lh0 ≠ 1#64 → HeapReach H0 (rcSupp RkeepE0) lh0 := fun hne =>
    heapReach_mono_roots (fun q hq => by simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (v2Obs_bm_lctx_lh_reach hLctx0 hne)
  intro remP; induction remP with
  | zero =>
    intro cur i H curE m hremP hiLe hArB hLe0 hSlot hAllCd hRdy hCurNe hCurL hCurLc hCurCl hCurTr
      hPre
    have hiEq : i.toNat = nparams.toNat := by omega
    have hDropP : paramsRec.drop i.toNat = [] :=
      List.drop_eq_nil_of_le (by simp [paramsRec, hiEq, hParEq])
    have hTakePF : parFids.take i.toNat = parFids := List.take_of_length_le (by omega)
    have hTakePV : paramsRec.take i.toNat = paramsRec :=
      List.take_of_length_le (by simp [paramsRec, hiEq, hParEq])
    rw [hDropP, List.nil_append, hTakePF, hTakePV] at hCurTr
    have hMcNotPar : mCFid ∉ parFids := fun h => by
      have h1 : (parFids ++ [mCFid] ++ minFids) = parFids ++ (mCFid :: minFids) := by
        simp [List.append_assoc]
      rw [h1, List.nodup_append] at hAllNd0
      exact hAllNd0.2.2 mCFid h mCFid List.mem_cons_self rfl
    have hWk1 := v2Obs_trExprS_weakMid (Δbase := v2ObsPushLams .empty parFids paramsRec)
      (midFids := [mCFid]) (topFids := []) (midVs := [vd.motiveBase vIt]) (topVs := [])
      hEnvCl rfl rfl (fun f hf entry hent => by
        simp only [List.mem_singleton] at hf; subst hf
        exact v2Obs_bm_pushLams_fresh_of_notin (fun _ h => by cases h) hMcNotPar entry hent)
      (fun _ _ h => by cases h) (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩) hCurLc hCurTr
    have hMinNd : minFids.Nodup := (List.nodup_append.mp hAllNd0).2.1
    have hMinDisj : ∀ f ∈ minFids, f ∉ parFids ++ [mCFid] := fun f hf hmem =>
      (List.nodup_append.mp hAllNd0).2.2 f hmem f hf rfl
    have hWk2 := v2Obs_trExprS_weakMid
      (Δbase := (v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid) (vd.motiveBase vIt))
      (midFids := minFids) (topFids := []) (midVs := vd.minorTele.take j) (topVs := [])
      hEnvCl (by rw [hMinFL, List.length_take_of_le (Nat.le_of_lt hjm)]) rfl
      (fun f hf entry hent => by
        simp only [VLCtx.pushLam, List.mem_cons] at hent
        rcases hent with rfl | hrest
        · intro hc; cases hc; exact hMinDisj mCFid hf (by simp)
        · exact v2Obs_bm_pushLams_fresh_of_notin (fun _ h => by cases h)
            (fun h => hMinDisj f hf (by simp [h])) entry hrest)
      (fun _ _ h => by cases h) hMinNd hCurLc hWk1
    simp only [v2ObsPushLams, List.length_singleton, List.length_nil] at hWk2
    rw [List.length_take_of_le (Nat.le_of_lt hjm), v2Obs_liftN_foralls, v2Obs_liftN_foralls] at hWk2
    have hFieldsEq : ((fieldsRec.mapIdx (fun k x => x.liftN 1 (0 + k))).mapIdx
        (fun k x => x.liftN j (0 + k))) =
        vC.fields.mapIdx (fun k fi => ((vd.shiftRec fi).liftN 1 k).liftN j k) := by
      apply List.ext_getElem (by simp [fieldsRec]); intro k _ _; simp [fieldsRec]
    have hRetEq : (retBase.liftN 1 (0 + fieldsRec.length)).liftN j
        (0 + (fieldsRec.mapIdx (fun k x => x.liftN 1 (0 + k))).length) =
        VExpr.apps (.const vIt.name vd.indLvlsInRec)
          (VExpr.bvars params.length (vC.fields.length + 1 + j) ++
            vC.indices.map (fun idx =>
              ((vd.shiftRec idx).liftN 1 vC.fields.length).liftN j vC.fields.length)) := by
      simp only [retBase, fieldsRec, List.length_mapIdx, List.length_map, Nat.zero_add]
      rw [v2Obs_bm_liftN_apps, v2Obs_bm_liftN_apps, List.map_append, List.map_append,
        v2Obs_bm_bvars_liftN_ge params.length vC.fields.length 1 vC.fields.length (Nat.le_refl _),
        v2Obs_bm_bvars_liftN_ge params.length (vC.fields.length + 1) j vC.fields.length (by omega)]
      simp only [VExpr.liftN, List.map_map, Function.comp_def]
    rw [hFieldsEq, hRetEq] at hWk2
    have hPre0 := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
      (bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat bu0) Rkeep0)) (fun q => by
        have h0n : (0#64 : BitVec 64).toNat = 0 := rfl
        simp only [Rkeep0, h0n, v2BagOfArrPrefix, bagEmpty, bagAdd]; omega) hPre
    rw [Nat.zero_add]
    exact bm_teleFields_inert_walk hPosHelp hEqvH hTag hGet hInc hDec hDecArr hAnon hRepPfx hInst
      hMkAppN hMkC hMkApp hMkPi hFindD hUserNm hAppAft hMkCd hMkLoc hWhnf hInfer hIsRec hst192
      hst2352 hst2480 hnpLe hniLe hParEq hIdxEq hparL hngB hVCGet hCnmV hLpsNd hEnvCl hNonLit
      hPosFields hElim hParFL hMinFL hLctx0 hAllCd0 hFr0 hNd0 hPfx0 hIndNm0 hIndNmR0 hIc0 hIcR0
      hCnm0 hCnmR0 hLv0 hLvDb hLvR0 hMc0 hMcR0 hIh0 hIhR0 hPar0 hQ vC.fields.length cur 0#64 0#64
      i lh0 ln0 ng0 0#32 ta0 ti0 ui0 bu0 uv0 vv0 xs0 lctx0 H ext0 td0 curE [] [] m (by simp)
      (by simp) (by simp; omega) (by simp [hiEq]) rfl rfl
      (by rw [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero]; rfl)
      hta0L hti0L hui0L hbu0L huv0L hvv0L hxs0L (Nat.le_refl _)
      (by rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega)
      (by simpa using hAllNd0) (fun f hf => by
        simp only [List.append_nil] at hf
        obtain ⟨ty0, hty0⟩ := hInLctx0 f hf
        exact ⟨ty0, v2ObsLctxFvarTy_mono hLe0 hLctx0 hLh0R0 hty0⟩)
      hLe0 (fun _ h => h) hSlot hAllCd
      (v2ObsLctxFreshAt_mono hLe0 hPre.2.2.2.2.2.2.2.2.1.1.1 hLctx0 hLh0R0 (Nat.le_refl _) hFr0)
      (v2ObsLctxNoDup_mono hLe0 hPre.2.2.2.2.2.2.2.2.1.1.1 hLctx0 hLh0R0 hNd0) hRdy hCurNe hCurL
      hCurLc hCurCl (by simpa [v2ObsPushLams] using hWk2)
      (fun _ hk => by simp at hk)
      (fun _ hu => by
        rw [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero] at hu
        simp [VInductDecl.recFieldsOf.go] at hu) (fun _ hk => by cases hk)
      (fun _ h1 => by cases h1) hPre0
  | succ remP ih =>
    intro cur i H curE m hremP hiLe hArB hLe0 hSlot hAllCd hRdy hCurNe hCurL hCurLc hCurCl hCurTr
      hPre
    have hiLt : i.toNat < nparams.toNat := by omega
    have hiLtP : i.toNat < paramsRec.length := by simp [paramsRec]; omega
    rw [List.drop_eq_getElem_cons hiLtP, List.cons_append] at hCurTr
    change TrExprS (vd.addIndTypes env) lkenv4 lpsRec
      (v2ObsPushLams .empty (parFids.take i.toNat) (paramsRec.take i.toNat)) curE
      (.forallE (paramsRec[i.toNat]'hiLtP) _) at hCurTr
    have hAllLam : ∀ entry ∈ (v2ObsPushLams .empty (parFids.take i.toNat)
        (paramsRec.take i.toNat)).entries, ∃ f? ty, entry = (f?, .vlam ty) := by
      intro entry hent; rw [v2ObsPushLams_entries] at hent
      simp only [VLCtx.empty, List.append_nil, List.mem_map] at hent
      obtain ⟨p, _, rfl⟩ := hent; exact ⟨some p.1, p.2, rfl⟩
    obtain ⟨un, dom, bd, bi, rfl⟩ :=
      bm_isPi_of_clean_tr hAllLam hCurLc (bm_ctorTypeClean_to_exprClean hCurCl) hCurTr
    rcases hCurL with ⟨unP, domP, bdP, hcPi, hUnL, hDomL, hBdL⟩
    have hLh := lkTwoZoneExt_to_liveHeapInv (by fperm hPre.2.2.2.2.2.2.2.2.2.2.2)
      hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    obtain ⟨hdr, _, htgEq, _, _, hmHdr⟩ := liveCtor_sep hLh hcPi
    rw [show remP + 1 + vC.fields.length = (remP + vC.fields.length) + 1 by omega]
    dsimp only [v2IndBuildTeleLoop]
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun tg m1 => tg = 7#32 ∧ m1 = m) hTag
      (by dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcPi.2.1]; decide)]
          refine ⟨hdr, _, by fperm hmHdr, ?_, rfl⟩
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htgEq]))
      fun tg m1 ⟨htg, hm1⟩ => ?_
    cases htg; cases hm1; rw [ite_eq_right (by decide)]
    have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨nparams, _, by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0,
      ?_⟩
    have hLtNp : i.ult nparams = true := by simp [BitVec.ult]; exact hiLt
    dsimp only; rw [ite_eq_left hLtNp]
    have ⟨eBd, _, _, hGetBd⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi (k := 2) (by simp) (by simp)
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun b mx => b = bdP ∧ mx = m) hGet
      (hGetBd (by decide) m hLh _ _ ⟨rfl, rfl⟩)) fun b mx ⟨hbEq, hmx⟩ => ?_
    cases hbEq; cases hmx
    have hpiLt : i.toNat < par.length := by omega
    have hAddrP : st + 272#64 + i * 8#64 = st + 272#64 + BitVec.ofNat 64 (i.toNat * 8) :=
      congrArg (st + 272#64 + ·) (bm_bv64_mul8 i)
    obtain ⟨Rp, hP1, _⟩ := v2Obs_array64_split_idx par (st + 272#64) i.toNat hpiLt 0#64
    let RrdP : Mem 64 → Prop :=
      Rp ⋆ LkTwoZoneExtInv rt H LkPersistMap.empty ext0 ⋆
      td0.mem (H, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H, ext0) envRaw ⋆
      cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) 0#32 ⋆
      sfLocalCtxMem (st + 168#64) lh0 ln0 pool ⋆
      sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
      cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
      cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng0 ⋆
      cell64 (st + 216#64) nindices ⋆ array64 (st + 2096#64) ta0 ⋆
      v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F
    refine ⟨par[i.toNat]'hpiLt, RrdP, ?_, ?_⟩
    · unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0
      rw [hP1] at hm0; rw [hAddrP]; dsimp only [RrdP]; fperm hm0
    obtain ⟨hParL0, hParR0⟩ := hPar0 i.toNat hiLt hpiLt (by omega)
    have hParLH := liveExprIn_mono_on hLe0 (heapClosed_reach H0 _)
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        hParR0) hParL0
    have hParRH : HeapReach H (rcSupp (bagAdd td0.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr cur) Rkeep0))))) (par[i.toNat]'hpiLt) :=
      heapReach_mono_roots (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _)
          (hLe0.anti fun q hq => heapReach_mono_roots
            (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq)
          (fun _ hx => TwoZoneReach.root hx) _ hParR0)
    refine ⟨_, v2Obs_p5_inst1_step hInst hPre hBdL
      (TwoZoneReach.step (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, hCurNe, ↓reduceIte, bagSingle]; omega)) eBd)
      hParLH hParRH (fun nxt H1 m1 hLe1 hNxtL hPre1 => ?_), fun _ _ h => h⟩
    dsimp only
    have hPre1Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
      (bagAdd (v2BagOfOptPtr nxt) Rkeep0)) (fun q => by simp only [Rkeep0, bagAdd]; omega) hPre1
    refine ⟨_, v2_pos_dec_extra_step hDec hCurNe hPre1Sw fun _ H2 m2 hLe2 hPre2 => ?_,
      fun _ _ h => h⟩
    have hLeH2 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td0.bag (bagAdd ed0.bag
        (bagAdd (v2BagOfOptPtr lh0) Rkeep0))))) H H2 :=
      LkHeapLeOn.trans (hLe1.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) hp)
        (hLe2.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H _)
            (hLe1.anti fun p' hp' => heapReach_mono_roots
              (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) hp')
            (fun _ hx => TwoZoneReach.root hx) p hp))
    have hLe02 := LkHeapLeOn.trans hLe0 (hLeH2.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0 (fun _ hx => TwoZoneReach.root hx) p
        hp))
    have hLh0RH : lh0 ≠ 1#64 → HeapReach H (rcSupp (bagAdd td0.bag (bagAdd ed0.bag
        (bagAdd (v2BagOfOptPtr lh0) Rkeep0)))) lh0 := fun hne =>
      heapReach_mono_roots (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (v2Obs_bm_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 hne)
    have hSlot2 := v2Obs_envSlotsMatch_mono (R :=
      bagAdd td0.bag (bagAdd (v2BagOfOptPtr lh0) Rkeep0))
      hPre.2.2.2.1 hPre2.2.2.2.2.2.2.2.2.1.1.1 (hLeH2.anti fun q hq => heapReach_mono_roots
        (fun x hx => by simp only [Rkeep0, rcSupp, bagAdd] at hx ⊢; omega) hq) hSlot
    have hAllCd2 := v2Obs_lctxAllCdecl_mono hLeH2 hPre.2.2.2.2.2.2.2.1 hLh0RH hAllCd
    have hRdy2 := v2Obs_tcCachesReadyAt_mono (R := Rkeep0) hPre.2.2.2.2.1 hPre.2.2.2.2.2.2.2.1
      hPre2.2.2.2.2.2.2.2.2.1.1.1 hLeH2 (Nat.le_refl _) hRdy
    by_cases hnxt0 : nxt = 0#64
    · rw [ite_eq_left hnxt0]
      have hPre2' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr 0#64)
        (bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat bu0) Rkeep0)) (fun q => by
          subst hnxt0; have h0n : (0#64 : BitVec 64).toNat = 0 := rfl
          simp only [Rkeep0, h0n, v2BagOfArrPrefix, bagEmpty, bagAdd, v2BagOfOptPtr, ↓reduceIte]
          omega) hPre2
      exact v2Obs_bm_afterTele_inert_walk (c0 := c0) (vC := vC) (parFids := parFids)
        (minFids := minFids) (bFids := []) (bDomEs := []) (ihBs := ihBs) (curE := .bvar 0)
        hPosHelp hEqvH hTag hGet hInc hDec hDecArr hAnon hRepPfx hInst hMkAppN hMkC hMkApp hMkPi
        hFindD hUserNm hAppAft hMkCd hMkLoc hWhnf hInfer hst192 hst2352 hst2480 hnpLe hniLe hParEq
        hIdxEq hparL hta0L hti0L hui0L hbu0L huv0L hvv0L hxs0L (by decide) (by omega) hngB
        (Nat.le_refl _) hLe02 hLctx0 (fun _ h => h) hSlot2 hAllCd0 hAllCd2 hFr0 hNd0
        (v2ObsLctxFreshAt_mono hLe02 hPre2.2.2.2.2.2.2.2.2.1.1.1 hLctx0 hLh0R0 (Nat.le_refl _) hFr0)
        (v2ObsLctxNoDup_mono hLe02 hPre2.2.2.2.2.2.2.2.2.1.1.1 hLctx0 hLh0R0 hNd0) hRdy2 hPfx0
        hIndNm0 hIndNmR0 hIc0 hIcR0 hCnm0 hCnmR0 hLv0 hLvDb hLvR0 hMc0 hMcR0 hIh0 hIhR0 hPar0 hParFL
        (fun h => absurd h (by decide)) hPre2' hQ
    · rw [ite_eq_right hnxt0]
      have hParNd : parFids.Nodup :=
        (List.nodup_append.mp (List.nodup_append.mp hAllNd0).1).1
      have hNotTk : parFids[i.toNat]'(by omega) ∉ parFids.take i.toNat :=
        v2Obs_bm_nodup_not_mem_take hParNd (by omega)
      have hFreshΔ : vLCtxFreshFVar
          (v2ObsPushLams .empty (parFids.take i.toNat) (paramsRec.take i.toNat))
          (parFids[i.toNat]'(by omega)) :=
        v2Obs_bm_pushLams_fresh_of_notin (fun _ h => nomatch h) hNotTk
      simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hCurLc
      simp only [v2ObsCtorTypeClean, Bool.and_eq_true] at hCurCl
      cases hCurTr with
      | forallE _ hBdTr =>
        have hNxtTr := trExprS_open_fvar hFreshΔ (by omega) hBdTr
        have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hPushEq : (v2ObsPushLams .empty (parFids.take i.toNat)
            (paramsRec.take i.toNat)).pushLam (some (parFids[i.toNat]'(by omega)))
            (paramsRec[i.toNat]'hiLtP) =
            v2ObsPushLams .empty (parFids.take (i + 1#64).toNat)
              (paramsRec.take (i + 1#64).toNat) := by
          rw [hi1, List.take_succ_eq_append_getElem (by omega),
            List.take_succ_eq_append_getElem hiLtP,
            v2ObsPushLams_append _ (by simp [hParFL, paramsRec])]; rfl
        rw [hPushEq] at hNxtTr
        exact ih nxt (i + 1#64) H2 (bd.instantiatePure 0 [.fvar (parFids[i.toNat]'(by omega))]
          false)
          m2 (by omega) (by omega) (by
            simp only [v2ForallArity] at hArB; rw [v2Obs_bm_forallArity_inst1]; omega)
          hLe02 hSlot2 hAllCd2 hRdy2 hnxt0
          (liveExprIn_mono_on hLe2 (heapClosed_reach H1 _) (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, hnxt0, ↓reduceIte, bagSingle]; omega))
            (hNxtL hnxt0))
          (Nat.le_zero.mp (v2Obs_bm_inst1_fvar_bvarRange _ bd 0 (by omega)))
          (v2Obs_ctorTypeClean_inst1_fvar _ 0 hCurCl.2)
          (by rw [← hi1] at hNxtTr; exact hNxtTr) hPre2

/-! ## 2. Master Compiled `v2ObsBuildMinorInertSpec` Discharge (`0` `hFieldBr`!) -/

public section

/-- **Compiled `v2ObsBuildMinorInertSpec` Discharge (`v2Obs_buildMinorInert_of_canon`,
`0` `hFieldBr`, `0` semantic TC hyps!):**
constructively walks ALL 4 stages of compiled `lk_v2_ind_build_minor` directly on real compiled
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` for EVERY WHNF-normal inductive (`False`,
`True`, `Bool`, `Nat`, `Option`, `Prod`, `List`, `Vec`, `Eq`, `W`, `Tree`, etc.)! -/
theorem v2Obs_buildMinorInert_of_canon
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
    {env : Spec.VEnv} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {rt pool : BitVec 64} :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_build_minor"
      (v2ObsBuildMinorInertSpec env lps lkIt params indices resLvl vCtors isKB hasLEB rt pool) := by
  have hBmSound := v2Obs_canon_has_buildMinor_sound L1Mod L2PlainMod semL2Plain ro
  have hPosHelp := v2Obs_posHelperCallees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hS3Eqv := v2Obs_canon_has_exprEqv deps api hL2Sub ro hL1Le hB128
  obtain ⟨hRt, hEL, hDC, _⟩ := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  obtain ⟨hDecArr, _⟩ := v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128
  have hMkLoc := v2Obs_mkLocalForExact_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hMkAppN := v2Obs_mkAppNVal_of_canon deps api hL2Sub ro hL1Le hB128
  have hMkCd := v2Obs_lctxMkCdeclExact_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hMkPi := v2Obs_lctxMkPiVal_of_canon deps api hL2Sub ro hL1Le hB128
  have hIsRec := v2Obs_isRecArgInert_of_canon (env := env) (lps := lps) (lkIt := lkIt)
    (params := params) (indices := indices) (resLvl := resLvl) (vCtors := vCtors) (isKB := isKB)
    (hasLEB := hasLEB) (rt := rt) (pool := pool) deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  rcases hRt with ⟨_, _, _, hTag, hGet, hInc, hDec, _, _, hAnon, _, _, _, _, hRepPfx, _⟩
  rcases hEL with ⟨_, _, _, _, _, _, _, _, _, _, _, hInst, _, _, _, hMkC, hMkApp, _⟩
  rcases hDC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hCnm, hCty, _⟩
  have liftL1 : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S →
      (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has nm S := by
    intro nm as bs S hL1 xs m Q X hs
    have h0 := hL1 xs m Q X hs
    have hBoth : nm ∈ lkSfRtLiveMod.fns.map Fn.name ∧
        sfCanonΓL1 lkSfRtLiveMod ro nm as bs xs m Q (fun _ _ _ _ => False) := by
      unfold sfCanonΓL1 at h0 ⊢; generalize lkSfRtLiveMod.fns = fns at h0 ⊢
      have h1 := foldFnEnv_xFree ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) fns _ _ _ xs m Q X
        (fun _ _ _ _ => False) h0
      have hDom : EnvDomSub (foldFnEnv ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) fns)
          (fns.map Fn.name) := by
        simpa only [List.append_nil] using
          envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := fns) envDomSub_bot
      exact ⟨hDom _ _ _ xs m Q _ h1, h1⟩
    exact sfV2IndPreEnv_l1l2_le_canon deps api hL2Sub ro hL1Le hB128 _ _ _ xs m Q X
      (sfV2IndL1L2Base_le_preEnv ro sfBotCodeSpec _ _ _ xs m Q X (Or.inl hBoth))
  have hnd := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hAppAft := liftL1
    (UnivV2CapstoneWireInd2AlgNameBase.sfCanonΓL1_has_v2_name_append_after ro hnd)
  have hUserNm := liftL1
    (UnivV2SimpleIndSafeL1.sfCanonΓL1_has_v2_getters ro hnd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hFindD := liftL1
    (UnivV2SimpleIndSafeL1.sfCanonΓL1_has_v2_rec_lctx_lvl ro hnd).2.2.2.2.2.2.2.2.2.2.1
  rintro ⟨st, cnstr, ihStr, ⟨⟩⟩ m Q X
    ⟨envRaw, stRaw, lh0, ln0, nparams, indName, indConst, ngPfx, ng0, nindices, levels, recNm, mC,
     nMin, tmpFv, te0, par, ta0, minors, ti0, ui0, bu0, uv0, vv0, xs0, lctx0, H0, ext0, ed0, td0,
     rest, indNm, pfxNm, mCFid, indConstE, lvlUs, c0, vC, ihBs, lkenv4, lpsRec, parFids, minFids,
     Δcur, j, hjm, F,
     hst192, hst2352, hst2480, hnpLe, hniLe, hParEq, hIdxEq, hparL, hta0L, _, hti0L, hui0L, hbu0L,
     huv0L, hvv0L, hxs0L, hngB, hArGe, hArLe, hC0Get, hVCGet, hCnmV, hLpsNd, hEnvCl, hCleanAll,
     hNonZ, hNonS, hNonStr, hPosFields, hCtorTr0, hElim, hIndNmEq, hIcEq, hLvEq, hParFL, hMinFL,
     hAllNd0, hInLctx0, hΔcurEq, hCnstrR, hCnstrReach, hIh0, hIhR0, hIndNm0, hIndNmR0, hIc0, hIcR0,
     hLv0, hLvDb, hLvR0, hMc0, hMcR0, hPfx0, hSlot0, hAllCd0, hFr0, hNd0, hRdy0, hPar0, _, hPre0,
     hQ⟩
  subst hIndNmEq; subst hIcEq; subst hLvEq; subst hΔcurEq
  have hC0Clean : v2ObsCtorTypeClean lkenv4 c0.type = true :=
    List.all_eq_true.mp hCleanAll c0 (List.mem_of_getElem? hC0Get)
  refine hBmSound (st, cnstr, ihStr, ()) m Q X ?_
  dsimp only [v2IndBuildMinorSpec]
  have hm0 := hPre0.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨rt, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0, ?_⟩
  refine v2Obs_bm_wr_te_tcPre (te' := 0#32) hPre0 fun m1 hPre1 => ?_
  rcases hCnstrR with ⟨cnmP, ctyP, hcCnstr, hCnm0, hCty0⟩
  have hLh1 := lkTwoZoneExt_to_liveHeapInv (by fperm hPre1.2.2.2.2.2.2.2.2.2.2.2)
    hPre1.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  have ⟨eCnm, _, hGetCnm, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCnstr (k := 0) (by simp) (by simp)
  have ⟨eCty, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCnstr (k := 1) (by simp) (by simp)
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun c mx => c = cnmP ∧ mx = m1) hCnm
    (hGetCnm m1 hLh1 _ _ ⟨rfl, rfl⟩)) fun c mx ⟨hcEq, hmx⟩ => ?_
  cases hcEq; cases hmx
  have hm1 := hPre1.2.2.2.2.2.2.2.2.2.2.2
  have hm1L : ∃ R, (cell64 (st + 168#64) lh0 ⋆ cell64 (st + 176#64) ln0 ⋆ R) m1 := by
    unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm1
    rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
      show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
      show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm1
    exact ⟨_, by fperm hm1⟩
  obtain ⟨_, hm1L'⟩ := hm1L
  refine ⟨lh0, _, by fperm hm1L', ⟨ln0, _, by fperm hm1L', ?_⟩⟩
  have hLh0Info := v2_pos_lctx_live_info hPre1.2.2.2.2.2.2.2.1
  have hLh0R : HeapReach H0 (rcSupp (bagAdd td0.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) lh0 := TwoZoneReach.root (by
    simp only [rcSupp, bagAdd, v2BagOfOptPtr, hLh0Info.1, ↓reduceIte, bagSingle]; omega)
  refine v2Obs_bm_inc_opt_step hInc hLh0Info.1 hLh0Info.2.1 hLh0R hPre1 fun H2 m2 hLe02 hPre2 => ?_
  have hLh2 := lkTwoZoneExt_to_liveHeapInv (by fperm hPre2.2.2.2.2.2.2.2.2.2.2.2)
    hPre2.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  have hcCnstr2 := lkTwoZoneCtor_monoOn hLe02.to_lkHeapMonoOn
    (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hCnstrReach)
    hcCnstr
  have ⟨eCty2, _, hGetCty2, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCnstr2 (k :=
    1) (by simp) (by simp)
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun t mx => t = ctyP ∧ mx = m2) hCty
    (hGetCty2 m2 hLh2 _ _ ⟨rfl, rfl⟩)) fun t mx ⟨htEq, hmx⟩ => ?_
  cases htEq; cases hmx
  have hCtyNe : ctyP ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hCty0).1
  have hCtyL2 := liveExprIn_mono_on hLe02 (heapClosed_reach H0 _)
    (TwoZoneReach.step (heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hCnstrReach) eCty) hCty0
  have hCtyR2 : HeapReach H2 (rcSupp (bagAdd td0.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) ctyP :=
    TwoZoneReach.step (heapReach_mono_roots (fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe02 (fun _ hx =>
        TwoZoneReach.root hx) cnstr
        (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          hCnstrReach))) eCty2
  refine v2Obs_bm_inc_opt_step hInc hCtyNe (liveExprIn_liveObjAtH hCtyL2) hCtyR2 hPre2
    fun H3 m3 hLe23 hPre3 => ?_
  have hLe03All : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd td0.bag (bagAdd ed0.bag
      (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H0 H3 :=
    LkHeapLeOn.trans hLe02 (hLe23.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe02 (fun _ hx => TwoZoneReach.root hx) p
        hp))
  have hLe03 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H3 :=
    hLe03All.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
  have hSlot3 := v2Obs_envSlotsMatch_mono (R := bagAdd td0.bag (bagAdd (v2BagOfOptPtr lh0)
    (bagAdd (v2BagOfOptPtr ngPfx) rest))) hPre0.2.2.2.1 hPre3.2.2.2.2.2.2.2.2.1.1.1
    (hLe03All.anti fun q hq => heapReach_mono_roots
      (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq) hSlot0
  have hAllCd3 := v2Obs_lctxAllCdecl_mono hLe03All hPre0.2.2.2.2.2.2.2.1 (fun _ => hLh0R) hAllCd0
  have hRdy3 := v2Obs_tcCachesReadyAt_mono (R := bagAdd (v2BagOfOptPtr ngPfx) rest) hPre0.2.2.2.2.1
    hPre0.2.2.2.2.2.2.2.1 hPre3.2.2.2.2.2.2.2.2.1.1.1 hLe03All (Nat.le_refl _) hRdy0
  have hCtorSh := v2Obs_bm_ctorType_shiftRec hEnvCl hElim hCtorTr0
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  have hCtorEq : vd.shiftRec (vd.ctorTypeExpr vIt vC) =
      VExpr.foralls (params.map vd.shiftRec ++ vC.fields.map vd.shiftRec)
        (VExpr.apps (.const vIt.name vd.indLvlsInRec)
          (VExpr.bvars params.length vC.fields.length ++ vC.indices.map vd.shiftRec)) := by
    unfold VInductDecl.ctorTypeExpr
    rw [v2Obs_bm_foralls_shiftRec, List.map_append, v2Obs_bm_apps_shiftRec, List.map_append,
      v2Obs_bm_bvars_shiftRec, v2Obs_bm_ctor_const_shiftRec]; rfl
  dsimp only at hCtorSh; rw [hCtorEq] at hCtorSh
  refine ⟨nparams.toNat + vC.fields.length, ?_⟩
  exact bm_teleParams_inert_walk hPosHelp hS3Eqv hTag hGet hInc hDec hDecArr hAnon hRepPfx hInst
    hMkAppN hMkC hMkApp hMkPi hFindD hUserNm hAppAft hMkCd hMkLoc
    (fun ngC => v2Obs_whnfInertAt_of_canon deps api hL2Sub ro pfxNm ngC rt pool hL1Le hB128)
    (fun ngC => v2Obs_inferFvarAt_of_canon deps api hL2Sub ro pfxNm ngC rt pool hL1Le hB128)
    hIsRec hst192 hst2352 hst2480 hnpLe hniLe hParEq hIdxEq hparL hta0L hti0L hui0L hbu0L huv0L
    hvv0L hxs0L hngB hVCGet hCnmV hLpsNd hEnvCl ⟨hNonZ, hNonS, hNonStr⟩ hPosFields hElim hParFL
    hMinFL hAllNd0 hInLctx0 hPre0.2.2.2.2.2.2.2.1 hAllCd0 hFr0 hNd0 hPfx0 hIndNm0
    hIndNmR0 hIc0 hIcR0 hCnm0 (TwoZoneReach.step hCnstrReach eCnm) hLv0 hLvDb hLvR0 hMc0 hMcR0
    hIh0 hIhR0 hPar0 hQ nparams.toNat ctyP 0#64 H3 c0.type m3 (by simp) (by simp)
    (by simp; exact hArLe) hLe03 hSlot3 hAllCd3 hRdy3 hCtyNe
    (liveExprIn_mono_on hLe03 (heapClosed_reach H0 _)
      (TwoZoneReach.step (heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hCnstrReach) eCty) hCty0)
    (Nat.le_zero.mp (v2Obs_bm_trExprS_bvarRange hCtorSh)) hC0Clean
    (by simpa [v2ObsPushLams] using hCtorSh) hPre3

end

#assert_std3 v2ObsBuildMinorInertSpec
#assert_std3 v2Obs_buildMinorInert_of_canon

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeMinor
