/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngStage1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsSemCloseTdOk
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeWhnf2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseDet
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2BindCastB
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs TC Engine Closure — Shard 4a: Stage-3 `v2IndTcEngTdOk`, `5/6` Verbatim + Law 3',
  `s3ExtendFvSt`, & Gap-2 Obstruction (`SingleFile/UnivV2IndObsTcEngStage3TdOk`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `set_option framecalc.check true`, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Concrete Stage-3 7-Cache Invariants (`v2IndTcEngTdOk`, `v2IndTcEngTdOkFresh`,
   `v2IndTcEngS3CacheReady`, `v2IndTcEngS3LctxOk`):**
   - `v2IndTcEngTdOk`: 19-rule `CastB` 7-cache invariant synced to `v2TcSemCachesValidB` and
     `v2IndTcEngNgenOk` — preserved unconditionally by ALL 4 compiled Stage-3 TC wrappers
     (`lk_v2_ind_tc_check`, `lk_v2_ind_tc_is_def_eq`, `lk_v2_ind_tc_infer`,
     `lk_v2_ind_tc_ensure_sort`).
   - `v2IndTcEngTdOkFresh`: adds `k < ngIdx.toNat ∨ k = 2 ^ 32` freshness on `fvSt`, proving ALL
     `5/6` verbatim laws of `v2ObsWireS3TdOkProps` (Laws 1, 2, 4, 5, 6) PLUS strengthened Law 3'
     (`tcNoLitProjMData eE = true ∧ v2IndSemExprFVarFreshAt pfxNm ngIdx eE ∧
     ∀ fid, v2IndSemHasFVar fid eE → ∃ k, fid = .num pfxNm k`) with **ZERO hypotheses**!
2. **Gap-2 Obstruction Certificate (`v2IndTcEng_gap2_law3_lit_obstruction`, `0` hyps!):**
   machine-verified proof that `.lit (.natVal 0)` satisfies `lkExprLC` (frozen
   `v2ObsWireS3TdOkProps` Law 3's sole condition on `eE`) yet violates
   `tcNoLitProjMData (.lit (.natVal 0)) = true` required by `v2TcSemWhnfMapValidB`.
3. **Open-`Δ` FVar-Store Extension (`v2IndTcEngS3ExtendFvSt`, `v2IndTcEng_s3_fvSt_enter_ok`):**
   extends `fvSt` from `v2IndTcEngTdOk` with all live fvars in `lctxN` PLUS the sentinel
   `.num pfxNm (2 ^ 32) ↦ .cdecl (.sort .zero)` (making `v2IndTcEngNgenOk` 100% self-preserving
   across every `v2SemCutAt` call via `v2IndTcEngNgenOk_of_exit`!).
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
    throwError "SingleFile.UnivV2IndObsTcEngStage3TdOk leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngStage3TdOk

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv
open TypeChecker.EngineWpState
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase (sfSafeTcInv sfSafeEnvInv)
open UnivDeclStepTotalSafeDec (heapReach_mono_roots)
open UnivTcCicEnvWpBase (SfFVarStore SfFVarDecl VLCtx.FVarsNodup)
open UnivTcCicUnifiedWpBase (LiveVLCtxChainWfCastB SfCtxCompatCastB)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe)
open UnivTcFullCicBase (lkExprLC)
open UnivTcInferCastBWpBase (TrExprCastB)
open UnivSafeSnapTcTotalBase (lkDecodeTcToSfCaches)
open UnivV2SimpleIndSafeState (v2BagOfOptPtr)
open UnivV2SimpleIndSafeChecksBase (v2_ctor_obj_cell64)
open UnivV2IndObsBase (v2ObsLctxFvarTy v2ObsLctxFreshAt v2ObsLctxNoDup)
open UnivV2IndObsWireBase (v2ObsLctxAllFvarPfx)
open UnivV2SoundStepLeafCloseDet (LkCoreObjsRo lkLiveHeapInvCore_iff_at
  lkLiveHeapInvCoreAt_split_mObj sameMem_ctor_eq sameMem_name_det sameMem_expr_det)
open UnivV2IndObsFieldBridgeWhnfCore (v2ObsExprNoLet)
open UnivV2IndObsFieldBridgeWhnf2 (v2ObsWhnfTdPres)
open UnivV2IndObsStage13SemProps (v2Obs_okInd1 v2Obs_noStructProj)
open UnivV2IndObsWirePos (v2ObsWireLctxOk)
open UnivV2IndObsSemCloseTdOk (v2IndSemHasFVar v2IndSemExprFVarFreshAt)
open UnivV2TcTriadCloseInv (lkExprNoFVar lkExprNoMData lkNameGenFresh lkExprFVarsGenFresh
  v2TcLkEnvNonIndBound8)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData)
open UnivV2Tc4DischargeInv (v2TcFVarStoreWf)
open UnivV2Tc4Part2Meta (v2TcSemCachesValidB v2TcSemCachesValidB_of_empty
  v2TcSemCachesValidB_mono v2TcSemCachesValidB_transfer
  v2FvStSort7 v2CtxCompatCastB v2CtxCompatCastB_empty v2LiveVLCtxMatchesStore v2Sort7Type
  v2Sort6Bound v2LkExprHasFVar)
open UnivV2Tc4Part2BindCastB (v2CtxCompatCastB_pushLam_cdecl)
open UnivV2IndObsTcEngCore
open UnivV2IndObsTcEngEnv (v2IndTcEng_trExprS_to_trExprCastB_noLet)
open UnivV2IndObsTcEngStage1 (v2IndTcEng_cachesValidB_monoOn)
open scoped LeanQbe.T.FC

/-! ## 1. Private `LkExpr.eqv`, Lctx Reach, & Same-Memory Transfer Helpers -/

private theorem td_eqv_symm_clean :
    ∀ {a b : LkExpr}, tcNoLitProjMData b = true → a.eqv b = true → b.eqv a = true := by
  intro a; induction a with
  | bvar i => intro b _ h; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h ⊢; exact h.symm
  | fvar n => intro b _ h; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h ⊢; exact h.symm
  | sort u => intro b _ h; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h ⊢; exact h.symm
  | const n us =>
    intro b _ h; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h ⊢; exact ⟨h.1.symm, h.2.symm⟩
  | app f a ihf iha =>
    intro b hc h; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h ⊢
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hc
    exact ⟨ihf hc.1 h.1, iha hc.2 h.2⟩
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    intro x hc h; cases x <;> simp [LkExpr.eqv, LkExpr.eqWith] at h ⊢
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hc
    exact ⟨iht hc.1 h.1, ihb hc.2 h.2⟩
  | letE _ t v b _ iht ihv ihb =>
    intro x hc h; cases x <;> simp [LkExpr.eqv, LkExpr.eqWith] at h ⊢
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hc
    exact ⟨⟨⟨h.1.1.1.symm, iht hc.1.1 h.1.1.2⟩, ihv hc.1.2 h.1.2⟩, ihb hc.2 h.2⟩
  | mvar _ | lit _ | mdata _ _ | proj _ _ _ =>
    intro b hc h; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h <;> cases hc

private theorem td_eqv_trans_clean :
    ∀ {a b c : LkExpr}, tcNoLitProjMData a = true → a.eqv b = true → b.eqv c = true →
      a.eqv c = true := by
  intro a; induction a with
  | bvar i =>
    intro b c _ h1 h2; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h1
    cases c <;> simp [LkExpr.eqv, LkExpr.eqWith] at h2 ⊢; exact h1.trans h2
  | fvar n =>
    intro b c _ h1 h2; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h1
    cases c <;> simp [LkExpr.eqv, LkExpr.eqWith] at h2 ⊢; exact h1.trans h2
  | sort u =>
    intro b c _ h1 h2; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h1
    cases c <;> simp [LkExpr.eqv, LkExpr.eqWith] at h2 ⊢; exact h1.trans h2
  | const n us =>
    intro b c _ h1 h2; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h1
    cases c <;> simp [LkExpr.eqv, LkExpr.eqWith] at h2 ⊢
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  | app f a ihf iha =>
    intro b c hc h1 h2; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h1
    cases c <;> simp [LkExpr.eqv, LkExpr.eqWith] at h2 ⊢
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hc
    exact ⟨ihf hc.1 h1.1 h2.1, iha hc.2 h1.2 h2.2⟩
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    intro x y hc h1 h2; cases x <;> simp [LkExpr.eqv, LkExpr.eqWith] at h1
    cases y <;> simp [LkExpr.eqv, LkExpr.eqWith] at h2 ⊢
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hc
    exact ⟨iht hc.1 h1.1 h2.1, ihb hc.2 h1.2 h2.2⟩
  | letE _ t v b _ iht ihv ihb =>
    intro x y hc h1 h2; cases x <;> simp [LkExpr.eqv, LkExpr.eqWith] at h1
    cases y <;> simp [LkExpr.eqv, LkExpr.eqWith] at h2 ⊢
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hc
    exact ⟨⟨⟨h1.1.1.1.trans h2.1.1.1, iht hc.1.1 h1.1.1.2 h2.1.1.2⟩,
      ihv hc.1.2 h1.1.2 h2.1.2⟩, ihb hc.2 h1.2 h2.2⟩
  | mvar _ | lit _ | mdata _ _ | proj _ _ _ => intro _ _ hc; cases hc

private theorem td_eqv_noLitProjMData :
    ∀ {a b : LkExpr}, a.eqv b = true → tcNoLitProjMData a = true → tcNoLitProjMData b = true := by
  intro a; induction a with
  | bvar _ | fvar _ | sort _ | const _ _ =>
    intro b h _; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h <;> rfl
  | app f a ihf iha =>
    intro b h hn; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hn ⊢
    exact ⟨ihf h.1 hn.1, iha h.2 hn.2⟩
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    intro x h hn; cases x <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hn ⊢
    exact ⟨iht h.1 hn.1, ihb h.2 hn.2⟩
  | letE _ t v b _ iht ihv ihb =>
    intro x h hn; cases x <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hn ⊢
    exact ⟨⟨iht h.1.1.2 hn.1.1, ihv h.1.2 hn.1.2⟩, ihb h.2 hn.2⟩
  | mvar _ | lit _ | mdata _ _ | proj _ _ _ => intro _ _ hn; cases hn

private theorem td_noLitProjMData_noMData :
    ∀ {a : LkExpr}, tcNoLitProjMData a = true → lkExprNoMData a = true
  | .bvar _, _ | .fvar _, _ | .mvar _, _ | .sort _, _ | .const _ _, _ => rfl
  | .app f a, h => by
    simp only [tcNoLitProjMData, lkExprNoMData, Bool.and_eq_true] at h ⊢
    exact ⟨td_noLitProjMData_noMData h.1, td_noLitProjMData_noMData h.2⟩
  | .lam _ d b _, h | .forallE _ d b _, h => by
    simp only [tcNoLitProjMData, lkExprNoMData, Bool.and_eq_true] at h ⊢
    exact ⟨td_noLitProjMData_noMData h.1, td_noLitProjMData_noMData h.2⟩
  | .letE _ t v b _, h => by
    simp only [tcNoLitProjMData, lkExprNoMData, Bool.and_eq_true] at h ⊢
    exact ⟨⟨td_noLitProjMData_noMData h.1.1, td_noLitProjMData_noMData h.1.2⟩,
      td_noLitProjMData_noMData h.2⟩
  | .lit _, h | .mdata _ _, h | .proj _ _ _, h => by cases h

private theorem td_eqv_noFVar :
    ∀ {a b : LkExpr}, a.eqv b = true → lkExprNoFVar a = lkExprNoFVar b := by
  intro a; induction a with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro b h; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h <;> rfl
  | app f a ihf iha =>
    intro b h; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
    simp [lkExprNoFVar, ihf h.1, iha h.2]
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    intro x h; cases x <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
    simp [lkExprNoFVar, iht h.1, ihb h.2]
  | letE _ t v b _ iht ihv ihb =>
    intro x h; cases x <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
    simp [lkExprNoFVar, iht h.1.1.2, ihv h.1.2, ihb h.2]
  | mdata _ e ih =>
    intro b h; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
    simp [lkExprNoFVar, ih h.2]
  | proj _ _ e ih =>
    intro b h; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
    simp [lkExprNoFVar, ih h.2]

private theorem td_eqv_loose :
    ∀ {a b : LkExpr}, a.eqv b = true → a.structLooseBVarRange = b.structLooseBVarRange := by
  intro a; induction a with
  | bvar i => intro b h; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h; subst h; rfl
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro b h; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h <;> rfl
  | app f a ihf iha =>
    intro b h; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
    simp [LkExpr.structLooseBVarRange, ihf h.1, iha h.2]
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    intro x h; cases x <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
    simp [LkExpr.structLooseBVarRange, iht h.1, ihb h.2]
  | letE _ t v b _ iht ihv ihb =>
    intro x h; cases x <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
    simp [LkExpr.structLooseBVarRange, iht h.1.1.2, ihv h.1.2, ihb h.2]
  | mdata _ e ih =>
    intro b h; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
    simp [LkExpr.structLooseBVarRange, ih h.2]
  | proj _ _ e ih =>
    intro b h; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
    simp [LkExpr.structLooseBVarRange, ih h.2]

private theorem td_eqv_genFresh {pfx : LkName} {idx : Nat} :
    ∀ {a b : LkExpr}, a.eqv b = true →
      lkExprFVarsGenFresh pfx idx a → lkExprFVarsGenFresh pfx idx b := by
  intro a; induction a with
  | fvar n =>
    intro b h hf; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h; subst h; exact hf
  | bvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro b h _; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h <;> trivial
  | app f a ihf iha =>
    intro b h hf; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
    exact ⟨ihf h.1 hf.1, iha h.2 hf.2⟩
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    intro x h hf; cases x <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
    exact ⟨iht h.1 hf.1, ihb h.2 hf.2⟩
  | letE _ t v b _ iht ihv ihb =>
    intro x h hf; cases x <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
    exact ⟨iht h.1.1.2 hf.1, ihv h.1.2 hf.2.1, ihb h.2 hf.2.2⟩
  | mdata _ e ih =>
    intro b h hf; cases b with
    | mdata _ e2 =>
      simp [LkExpr.eqv, LkExpr.eqWith] at h; exact ih (b := e2) h.2 hf
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at h
  | proj _ _ e ih =>
    intro b h hf; cases b with
    | proj _ _ e2 =>
      simp [LkExpr.eqv, LkExpr.eqWith] at h; exact ih (b := e2) h.2 hf
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at h

private theorem td_eqv_hasFVar {id : LkName} :
    ∀ {a b : LkExpr}, a.eqv b = true → v2LkExprHasFVar id a → v2LkExprHasFVar id b := by
  intro a; induction a with
  | fvar n =>
    intro b h hf; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h; subst h; exact hf
  | bvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro _ _ hf; exact False.elim hf
  | app f a ihf iha =>
    intro b h hf; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
    exact hf.imp (ihf h.1) (iha h.2)
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    intro x h hf; cases x <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
    exact hf.imp (iht h.1) (ihb h.2)
  | letE _ t v b _ iht ihv ihb =>
    intro x h hf; cases x <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
    rcases hf with ht | hv | hb
    · exact Or.inl (iht h.1.1.2 ht)
    · exact Or.inr (Or.inl (ihv h.1.2 hv))
    · exact Or.inr (Or.inr (ihb h.2 hb))
  | mdata _ e ih =>
    intro b h hf; cases b with
    | mdata _ e2 => simp [LkExpr.eqv, LkExpr.eqWith] at h; exact ih (b := e2) h.2 hf
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at h
  | proj _ _ e ih =>
    intro b h hf; cases b with
    | proj _ _ e2 => simp [LkExpr.eqv, LkExpr.eqWith] at h; exact ih (b := e2) h.2 hf
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at h

private theorem td_eqv_sort6 {lps : List LkName} {v : Nat → Nat} :
    ∀ {a b : LkExpr}, a.eqv b = true → v2Sort6Bound lps v a → v2Sort6Bound lps v b := by
  intro a; induction a with
  | sort u =>
    intro b h hs; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h; subst h; exact hs
  | const n us =>
    intro b h hs; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
    rcases h with ⟨rfl, rfl⟩; exact hs
  | bvar _ | fvar _ | mvar _ | lit _ =>
    intro b h _; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h <;> trivial
  | app f a ihf iha =>
    intro b h hs; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
    exact ⟨ihf h.1 hs.1, iha h.2 hs.2⟩
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    intro x h hs; cases x <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
    exact ⟨iht h.1 hs.1, ihb h.2 hs.2⟩
  | letE _ t v b _ iht ihv ihb =>
    intro x h hs; cases x <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
    exact ⟨iht h.1.1.2 hs.1, ihv h.1.2 hs.2.1, ihb h.2 hs.2.2⟩
  | mdata _ e ih =>
    intro b h hs; cases b with
    | mdata _ e2 => simp [LkExpr.eqv, LkExpr.eqWith] at h; exact ih (b := e2) h.2 hs
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at h
  | proj _ _ e ih =>
    intro b h hs; cases b with
    | proj _ _ e2 => simp [LkExpr.eqv, LkExpr.eqWith] at h; exact ih (b := e2) h.2 hs
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at h

private theorem td_eqv_sort7 {lps : List LkName} {v : Nat → Nat} :
    ∀ {a b : LkExpr}, a.eqv b = true → v2Sort7Type lps v a → v2Sort7Type lps v b := by
  intro a; induction a with
  | sort u =>
    intro b h hs; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h; subst h; exact hs
  | const n us =>
    intro b h hs; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
    rcases h with ⟨rfl, rfl⟩; exact hs
  | bvar _ | fvar _ | mvar _ | lit _ =>
    intro b h _; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h <;> trivial
  | app f a ihf _ =>
    intro b h hs; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
    exact ⟨ihf h.1 hs.1, td_eqv_sort6 h.2 hs.2⟩
  | lam _ t b _ _ _ =>
    intro x h hs; cases x <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
    exact ⟨td_eqv_sort6 h.1 hs.1, td_eqv_sort6 h.2 hs.2⟩
  | forallE _ t b _ iht ihb =>
    intro x h hs; cases x <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
    exact ⟨iht h.1 hs.1, ihb h.2 hs.2⟩
  | letE _ t v b _ iht _ ihb =>
    intro x h hs; cases x <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
    exact ⟨iht h.1.1.2 hs.1, td_eqv_sort6 h.1.2 hs.2.1, ihb h.2 hs.2.2⟩
  | mdata _ e ih =>
    intro b h hs; cases b with
    | mdata _ e2 => simp [LkExpr.eqv, LkExpr.eqWith] at h; exact ih (b := e2) h.2 hs
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at h
  | proj _ _ e ih =>
    intro b h hs; cases b with
    | proj _ _ e2 => simp [LkExpr.eqv, LkExpr.eqWith] at h; exact ih (b := e2) h.2 hs
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at h

private theorem td_eqv_trExprCastB {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} :
    ∀ {Δ : VLCtx} {a b : LkExpr} {e' : VExpr},
      a.eqv b = true →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ a e' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ b e' := by
  intro Δ a b e' heqv htr; induction htr generalizing b with
  | bvar h1 => cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv; subst heqv; exact .bvar h1
  | fvar h1 => cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv; subst heqv; exact .fvar h1
  | sort h1 => cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv; subst heqv; exact .sort h1
  | const h1 =>
    cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
    rcases heqv with ⟨rfl, rfl⟩; exact .const h1
  | lit => cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv; subst heqv; exact .lit
  | app _ _ ihf iha =>
    cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
    exact .app (ihf heqv.1) (iha heqv.2)
  | lam _ _ ihd ihb =>
    cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
    exact .lam (ihd heqv.1) (ihb heqv.2)
  | forallE _ _ ihd ihb =>
    cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
    exact .forallE (ihd heqv.1) (ihb heqv.2)
  | letE _ _ h1 h2 h3 _ iht ihv ihb =>
    cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
    exact .letE (iht heqv.1.1.2) (ihv heqv.1.2) h1 h2 h3 (ihb heqv.2)
  | mdata _ ih =>
    cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv; exact .mdata (ih heqv.2)
  | proj _ hty hp ih =>
    cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
    rcases heqv with ⟨⟨rfl, rfl⟩, he⟩; exact .proj (ih he) hty hp

private theorem td_genFresh_of_pfx {pfxNm tdPfxNm : LkName} {tdNgIdx : Nat}
    (hNg : v2IndTcEngNgenOk pfxNm tdPfxNm tdNgIdx) :
    ∀ {e : LkExpr}, (∀ fid, v2IndSemHasFVar fid e → ∃ k, fid = .num pfxNm k) →
      lkExprFVarsGenFresh tdPfxNm tdNgIdx e := by
  intro e; induction e with
  | fvar nm =>
    intro h; obtain ⟨k, rfl⟩ := h nm rfl; exact hNg.2.2 k
  | bvar _ | mvar _ | sort _ | const _ _ | lit _ => intro _; trivial
  | app f a ihf iha =>
    intro h; exact ⟨ihf (fun id hi => h id (Or.inl hi)), iha (fun id hi => h id (Or.inr hi))⟩
  | lam _ d b _ ihd ihb | forallE _ d b _ ihd ihb =>
    intro h; exact ⟨ihd (fun id hi => h id (Or.inl hi)), ihb (fun id hi => h id (Or.inr hi))⟩
  | letE _ t v b _ iht ihv ihb =>
    intro h
    exact ⟨iht (fun id hi => h id (Or.inl hi)),
      ihv (fun id hi => h id (Or.inr (Or.inl hi))),
      ihb (fun id hi => h id (Or.inr (Or.inr hi)))⟩
  | mdata _ e ih | proj _ _ e ih => intro h; exact ih h

private theorem td_lctx_lh_reach {H : LkHeapMap} {lh : BitVec 64} {lctxN : List (BitVec 64)}
    {R : Bag} (hLc : LiveLctxChainMemSafe H lctxN lh)
    (hSub : ∀ q, 0 < v2BagOfOptPtr lh q → 0 < R q) :
    lh ≠ 1#64 → HeapReach H (rcSupp R) lh := fun hne => by
  cases hLc with
  | nil => exact absurd rfl hne
  | cons _ hc _ _ =>
    exact TwoZoneReach.root (hSub lh (by unfold v2BagOfOptPtr bagSingle; simp [hc.1]))

private theorem td_ctor_mono_on {H1 H2 : LkHeapMap} {S : BitVec 64 → Prop} {p : BitVec 64}
    {tg : Nat} {os : List (BitVec 64)} {sc : List UInt8}
    (hle : LkHeapLeOn S H1 H2) (hp : S p)
    (hc : LkTwoZoneCtor H1 LkPersistMap.empty p tg os sc) :
    LkTwoZoneCtor H2 LkPersistMap.empty p tg os sc := by
  rcases hc with ⟨h1, h2, ⟨o, ho, htg, hsz, hpay⟩ | ⟨po, hpo, _⟩⟩
  · obtain ⟨o', ho', hpay', htg', hoth', _⟩ := hle p o hp ho
    exact ⟨h1, h2, Or.inl ⟨o', ho', by rw [htg']; exact htg, by rw [hoth']; exact hsz,
      hpay'.trans hpay⟩⟩
  · cases hpo

private theorem td_lctxFvarTy_back {H1 H2 : LkHeapMap} {lctxN : List (BitVec 64)} {lh : BitVec 64}
    {R : Bag} {id : LkName} {tyE : LkExpr}
    (hLc1 : LiveLctxChainMemSafe H1 lctxN lh) (hwf2 : LkHeapWf H2)
    (hLhR : lh ≠ 1#64 → HeapReach H1 (rcSupp R) lh)
    (hle : LkHeapLeOn (HeapReach H1 (rcSupp R)) H1 H2)
    (hTy2 : v2ObsLctxFvarTy H2 lctxN id tyE) :
    v2ObsLctxFvarTy H1 lctxN id tyE := by
  have go : ∀ {ns : List (BitVec 64)} {p : BitVec 64},
      LiveLctxChainMemSafe H1 ns p → (p ≠ 1#64 → HeapReach H1 (rcSupp R) p) →
      ∀ q ∈ ns, ∀ dp np ip fp up tp idx un (bi : LkBinderInfo),
        LkTwoZoneCtor H2 LkPersistMap.empty q 0 [dp, np] (scalarToBytes i64 id.hash) →
        LkTwoZoneCtor H2 LkPersistMap.empty dp 0 [ip, fp, up, tp] [bi.toU8.toNat.toUInt8] →
        LiveNatIn H2 ip idx → LiveNameIn H2 fp id → LiveNameIn H2 up un → LiveExprIn H2 tp tyE →
        v2ObsLctxFvarTy H1 ns id tyE := by
    intro ns p hLc; induction hLc with
    | nil => intro _ _ h; cases h
    | @cons p dp1 np1 rest1 fid1 _ hc1 hent1 hrest1 ih =>
      intro hRp q hq dp2 np2 ip2 fp2 up2 tp2 idx2 un2 bi2 hc2 hcD2 hi2 hf2 hu2 ht2
      have hRp0 : HeapReach H1 (rcSupp R) p :=
        hRp fun h1 => by rw [h1] at hc1; exact absurd hc1.2.1 (by decide)
      rcases List.mem_cons.mp hq with rfl | htl
      · have hc1' := td_ctor_mono_on hle hRp0 hc1
        obtain ⟨_, hOs, _⟩ := lkTwoZoneCtor_det (fun _ => Or.inr rfl) hc1' hc2
        injection hOs with hdp h1; injection h1 with hnp _; subst hdp hnp
        have hRdp : HeapReach H1 (rcSupp R) dp1 :=
          TwoZoneReach.step hRp0 (v2_ctor_obj_cell64 (rt := 0#64) hc1 (k := 0) (by simp)
            (by simp)).1
        rcases hent1 with ⟨ip1, fp1, up1, tp1, idx1, un1, ty1, bi1, hcD1, hi1, hf1, hu1, ht1⟩ |
          ⟨_, _, _, _, _, _, _, _, _, hcD1, _, _, _, _, _⟩
        · have hcD1' := td_ctor_mono_on hle hRdp hcD1
          obtain ⟨_, hOsD, _⟩ := lkTwoZoneCtor_det (fun _ => Or.inr rfl) hcD1' hcD2
          injection hOsD with hip h2; injection h2 with hfp h3; injection h3 with hup h4
          injection h4 with htp _; subst hip hfp hup htp
          have hRfp : HeapReach H1 (rcSupp R) fp1 :=
            TwoZoneReach.step hRdp (v2_ctor_obj_cell64 (rt := 0#64) hcD1 (k := 1) (by simp)
              (by simp)).1
          have hRtp : HeapReach H1 (rcSupp R) tp1 :=
            TwoZoneReach.step hRdp (v2_ctor_obj_cell64 (rt := 0#64) hcD1 (k := 3) (by simp)
              (by simp)).1
          have hfEq : fid1 = id :=
            liveNameIn_func hwf2 (liveNameIn_mono_on hle (heapClosed_reach H1 _) hRfp hf1) hf2
          have htEq : ty1 = tyE :=
            liveExprIn_func hwf2 (liveExprIn_mono_on hle (heapClosed_reach H1 _) hRtp ht1) ht2
          subst hfEq htEq
          exact ⟨q, dp1, np1, ip1, fp1, up1, tp1, idx1, un1, bi1, List.mem_cons_self,
            hc1, hcD1, hi1, hf1, hu1, ht1⟩
        · have hcD1' := td_ctor_mono_on hle hRdp hcD1
          exact absurd (lkTwoZoneCtor_det (fun _ => Or.inr rfl) hcD1' hcD2).1 (by decide)
      · have hRnp : HeapReach H1 (rcSupp R) np1 :=
          TwoZoneReach.step hRp0 (v2_ctor_obj_cell64 (rt := 0#64) hc1 (k := 1) (by simp)
            (by simp)).1
        obtain ⟨q', dp', np', ip', fp', up', tp', idx', un', bi', hq', a1, a2, a3, a4, a5, a6⟩ :=
          ih (fun _ => hRnp) q htl dp2 np2 ip2 fp2 up2 tp2 idx2 un2 bi2 hc2 hcD2 hi2 hf2 hu2 ht2
        exact ⟨q', dp', np', ip', fp', up', tp', idx', un', bi', List.mem_cons_of_mem _ hq',
          a1, a2, a3, a4, a5, a6⟩
  obtain ⟨q, dp, np, ip, fp, up, tp, idx, un, bi, hq, hc, hcd, hi, hf, hu, ht⟩ := hTy2
  exact go hLc1 hLhR q hq dp np ip fp up tp idx un bi hc hcd hi hf hu ht

private theorem td_liveHeap_ro {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (h : LkLiveHeapInv rt H m) :
    ∃ mObj R, LkCoreObjsRo H mObj ∧ (Eq mObj ⋆ R) m := by
  obtain ⟨F, hm⟩ := h
  obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp hm
  obtain ⟨lv, hA'⟩ := lkLiveHeapInvCore_iff_at.mp hA
  obtain ⟨_, _, mObj, hRo, hmSp, _⟩ := lkLiveHeapInvCoreAt_split_mObj
    (sep_iff.mpr ⟨mA, mB, hu, hd, hA', hB⟩)
  exact ⟨mObj, _, hRo, by fperm hmSp⟩

private theorem td_sameMem_lctx_transfer {rt lh : BitVec 64} {H1 H2 : LkHeapMap}
    {lctxN1 lctxN2 : List (BitVec 64)} {m : Mem 64}
    (hLh1 : LkLiveHeapInv rt H1 m) (hLh2 : LkLiveHeapInv rt H2 m)
    (hLc1 : LiveLctxChainMemSafe H1 lctxN1 lh) (hLc2 : LiveLctxChainMemSafe H2 lctxN2 lh) :
    ∀ id tyE, v2ObsLctxFvarTy H2 lctxN2 id tyE → v2ObsLctxFvarTy H1 lctxN1 id tyE := by
  intro id tyE h2
  obtain ⟨mObj1, _, hRo1, hm1⟩ := td_liveHeap_ro hLh1
  obtain ⟨mObj2, _, hRo2, hm2⟩ := td_liveHeap_ro hLh2
  have go : ∀ {p : BitVec 64} {ns1 ns2 : List (BitVec 64)},
      LiveLctxChainMemSafe H2 ns2 p → LiveLctxChainMemSafe H1 ns1 p →
      ∀ q ∈ ns2, ∀ dp np ip fp up tp idx un (bi : LkBinderInfo),
        LkTwoZoneCtor H2 LkPersistMap.empty q 0 [dp, np] (scalarToBytes i64 id.hash) →
        LkTwoZoneCtor H2 LkPersistMap.empty dp 0 [ip, fp, up, tp] [bi.toU8.toNat.toUInt8] →
        LiveNatIn H2 ip idx → LiveNameIn H2 fp id → LiveNameIn H2 up un → LiveExprIn H2 tp tyE →
        v2ObsLctxFvarTy H1 ns1 id tyE := by
    intro p ns1 ns2 h2c; induction h2c generalizing ns1 with
    | nil => intro _ _ h; cases h
    | @cons p dp2 np2 rest2 fid2 _ hc2 _ hrest2 ih =>
      intro h1c; cases h1c with
      | nil => exact absurd hc2.2.1 (by decide)
      | @cons _ dp1 np1 rest1 fid1 _ hc1 hent1 hrest1 =>
        obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo2 hRo1 hm2 hm1 hc2 hc1
        injection hOs with hdp h1; injection h1 with hnp _; subst hdp hnp
        intro q hq dpA npA ipA fpA upA tpA idxA unA biA hcA hcDA hiA hfA huA htA
        rcases List.mem_cons.mp hq with rfl | htl
        · obtain ⟨_, hOsA, _⟩ := sameMem_ctor_eq hRo2 hRo1 hm2 hm1 hcA hc1
          injection hOsA with hdpA _; subst hdpA
          rcases hent1 with ⟨ip1, fp1, up1, tp1, idx1, un1, ty1, bi1, hcD1, hi1, hf1, hu1, ht1⟩ |
            ⟨_, _, _, _, _, _, _, _, _, hcD1, _, _, _, _, _⟩
          · obtain ⟨_, hOsD, _⟩ := sameMem_ctor_eq hRo2 hRo1 hm2 hm1 hcDA hcD1
            injection hOsD with hip h2; injection h2 with hfp h3; injection h3 with hup h4
            injection h4 with htp _; subst hip hfp hup htp
            have hfEq := sameMem_name_det hRo2 hRo1 hm2 hm1 hfA hf1
            have htEq := sameMem_expr_det hRo2 hRo1 hm2 hm1 htA ht1
            subst hfEq htEq
            exact ⟨q, dpA, np2, ipA, fpA, upA, tpA, idx1, un1, bi1, List.mem_cons_self,
              hc1, hcD1, hi1, hf1, hu1, ht1⟩
          · exact absurd (sameMem_ctor_eq hRo2 hRo1 hm2 hm1 hcDA hcD1).1 (by decide)
        · obtain ⟨q', dp', np', ip', fp', up', tp', idx', un', bi', hq', a1, a2, a3, a4, a5, a6⟩ :=
            ih hrest1 q htl dpA npA ipA fpA upA tpA idxA unA biA hcA hcDA hiA hfA huA htA
          exact ⟨q', dp', np', ip', fp', up', tp', idx', un', bi', List.mem_cons_of_mem _ hq',
            a1, a2, a3, a4, a5, a6⟩
  obtain ⟨q, dp, np, ip, fp, up, tp, idx, un, bi, hq, hc, hcd, hi, hf, hu, ht⟩ := h2
  exact go hLc2 hLc1 q hq dp np ip fp up tp idx un bi hc hcd hi hf hu ht

private theorem td_sameMem_td_eq {rt pool envRaw stRaw : BitVec 64}
    {H1 H2 : LkHeapMap} {ext1 ext2 : AllocMap} {td1 td2 : LkDecodeTcStateData}
    {R3 R4 : Mem 64 → Prop} {m : Mem 64}
    (hTc1 : sfSafeTcInv (H1, ext1) stRaw envRaw td1)
    (hTc2 : sfSafeTcInv (H2, ext2) stRaw envRaw td2)
    (hm1 : (td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ R3) m)
    (hm2 : (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ R4) m) :
    td1.ngPfx = td2.ngPfx ∧ td1.ngIdx = td2.ngIdx ∧
    td1.c0.slots = td2.c0.slots ∧ td1.c1.slots = td2.c1.slots ∧
    td1.c2.slots = td2.c2.slots ∧ td1.c3.slots = td2.c3.slots ∧
    td1.c4.slots = td2.c4.slots ∧ td1.s0.slots = td2.s0.slots ∧
    td1.s1.slots = td2.s1.slots := by
  have hC64 : ∀ {a v1 v2 : BitVec 64} {P1 P2 : Mem 64 → Prop},
      (cell64 a v1 ⋆ P1) m → (cell64 a v2 ⋆ P2) m → v1 = v2 := fun h1 h2 =>
    Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))
  have hC32 : ∀ {a : BitVec 64} {v1 v2 : BitVec 32} {P1 P2 : Mem 64 → Prop},
      (cell (t := i32) a v1 ⋆ P1) m → (cell (t := i32) a v2 ⋆ P2) m → v1 = v2 := fun h1 h2 =>
    Option.some.inj ((loadVal_cell (t := i32) (by decide) h1).symm.trans
      (loadVal_cell (t := i32) (by decide) h2))
  have hMapEq : ∀ {base : BitVec 64} {d1 d2 : LkDecodeExprMapData} {P1 P2 : Mem 64 → Prop},
      UnivDeclStepTotalSafeBase.sfSafeExprMapInv (H1, ext1) d1 →
      UnivDeclStepTotalSafeBase.sfSafeExprMapInv (H2, ext2) d2 →
      (d1.mem (H1, ext1) base ⋆ P1) m → (d2.mem (H2, ext2) base ⋆ P2) m → d1.slots = d2.slots := by
    intro base d1 d2 P1 P2 h1 h2 hd1 hd2
    obtain ⟨m1, r1, hu1, hdj1, hm1, hr1⟩ := sep_iff.mp hd1
    obtain ⟨m2, r2, hu2, hdj2, hm2, hr2⟩ := sep_iff.mp hd2
    unfold LkDecodeExprMapData.mem at hm1 hm2
    by_cases hes1 : d1.es = 0#64
    · rw [ite_eq_left hes1] at hm1
      have hM1 : (lkExprMapMem base 0#64 d1.cap d1.len ⋆ P1) m :=
        sep_iff.mpr ⟨m1, r1, hu1, hdj1, hm1.2.2, hr1⟩
      have hes2 : d2.es = 0#64 := by
        by_cases h0 : d2.es = 0#64
        · exact h0
        · rw [ite_eq_right h0, (h2.2 h0).2.2.2.2.2.1] at hm2
          have hM2 : ((lkExprMapMem base d2.es d2.cap d2.len ⋆ lkExprMapSlotsMem d2.es d2.slots ⋆
              lkDecodeModel.rawSlack d2.es (d2.cap.toNat * 24)
                (allocCap (d2.cap.toNat * 24))) ⋆ P2) m :=
            sep_iff.mpr ⟨m2, r2, hu2, hdj2, hm2.2.2.2, hr2⟩
          have hEq : 0#64 = d2.es := hC64 (by unfold lkExprMapMem at hM1; fperm hM1)
            (by unfold lkExprMapMem at hM2; fperm hM2)
          exact absurd hEq.symm h0
      rw [(h1.1 hes1).2.2.1, (h2.1 hes2).2.2.1]
    · rw [ite_eq_right hes1, (h1.2 hes1).2.2.2.2.2.1] at hm1
      have hM1 : ((lkExprMapMem base d1.es d1.cap d1.len ⋆ lkExprMapSlotsMem d1.es d1.slots ⋆
          lkDecodeModel.rawSlack d1.es (d1.cap.toNat * 24)
            (allocCap (d1.cap.toNat * 24))) ⋆ P1) m :=
        sep_iff.mpr ⟨m1, r1, hu1, hdj1, hm1.2.2.2, hr1⟩
      have hes2 : d2.es ≠ 0#64 := fun h0 => by
        rw [ite_eq_left h0] at hm2
        have hM2 : (lkExprMapMem base 0#64 d2.cap d2.len ⋆ P2) m :=
          sep_iff.mpr ⟨m2, r2, hu2, hdj2, hm2.2.2, hr2⟩
        exact hes1 (hC64 (by unfold lkExprMapMem at hM1; fperm hM1)
          (by unfold lkExprMapMem at hM2; fperm hM2))
      rw [ite_eq_right hes2, (h2.2 hes2).2.2.2.2.2.1] at hm2
      have hM2 : ((lkExprMapMem base d2.es d2.cap d2.len ⋆ lkExprMapSlotsMem d2.es d2.slots ⋆
          lkDecodeModel.rawSlack d2.es (d2.cap.toNat * 24)
            (allocCap (d2.cap.toNat * 24))) ⋆ P2) m :=
        sep_iff.mpr ⟨m2, r2, hu2, hdj2, hm2.2.2.2, hr2⟩
      have hEsEq : d1.es = d2.es := hC64 (by unfold lkExprMapMem at hM1; fperm hM1)
        (by unfold lkExprMapMem at hM2; fperm hM2)
      have hCapEq : d1.cap = d2.cap := hC64 (by unfold lkExprMapMem at hM1; fperm hM1)
        (by unfold lkExprMapMem at hM2; fperm hM2)
      have hLenEq : d1.slots.length = d2.slots.length := by
        rw [hm1.1, hm2.1, hCapEq]
      rw [← hEsEq] at hM2
      have go : ∀ {p : BitVec 64} {xs ys : List LkExprMapSlot} {Q1 Q2 : Mem 64 → Prop},
          xs.length = ys.length → (lkExprMapSlotsMem p xs ⋆ Q1) m →
          (lkExprMapSlotsMem p ys ⋆ Q2) m → xs = ys := by
        intro p xs; induction xs generalizing p with
        | nil => intro ys _ _ hl _ _; cases ys <;> simp at hl; rfl
        | cons x xs ih =>
          intro ys Q1 Q2 hl hx hy; cases ys with
          | nil => simp at hl
          | cons y ys =>
            unfold lkExprMapSlotsMem LkExprMapSlot.atPtr at hx hy
            have hk : x.key = y.key := hC64 (by fperm hx) (by fperm hy)
            have hv : x.val = y.val := hC64 (by fperm hx) (by fperm hy)
            have hkh : x.kh = y.kh := hC32 (by fperm hx) (by fperm hy)
            have hst : x.st = y.st := hC32 (by fperm hx) (by fperm hy)
            have hxy : x = y := by cases x; cases y; simp at hk hv hkh hst; simp [*]
            subst hxy; exact congrArg (x :: ·) (ih (by simpa using hl) (by fperm hx) (by fperm hy))
      exact go hLenEq (by fperm hM1) (by fperm hM2)
  have hPsetEq : ∀ {base : BitVec 64} {d1 d2 : LkDecodeExprPsetData} {P1 P2 : Mem 64 → Prop},
      UnivDeclStepTotalSafeBase.sfSafeExprPsetInv (H1, ext1) d1 →
      UnivDeclStepTotalSafeBase.sfSafeExprPsetInv (H2, ext2) d2 →
      (d1.mem (H1, ext1) base ⋆ P1) m → (d2.mem (H2, ext2) base ⋆ P2) m → d1.slots = d2.slots := by
    intro base d1 d2 P1 P2 h1 h2 hd1 hd2
    obtain ⟨m1, r1, hu1, hdj1, hm1, hr1⟩ := sep_iff.mp hd1
    obtain ⟨m2, r2, hu2, hdj2, hm2, hr2⟩ := sep_iff.mp hd2
    unfold LkDecodeExprPsetData.mem at hm1 hm2
    by_cases hes1 : d1.es = 0#64
    · rw [ite_eq_left hes1] at hm1
      have hM1 : (lkExprPsetMem base 0#64 d1.cap d1.len ⋆ P1) m :=
        sep_iff.mpr ⟨m1, r1, hu1, hdj1, hm1.2.2, hr1⟩
      have hes2 : d2.es = 0#64 := by
        by_cases h0 : d2.es = 0#64
        · exact h0
        · rw [ite_eq_right h0, (h2.2 h0).2.2.2.2.2.1] at hm2
          have hM2 : ((lkExprPsetMem base d2.es d2.cap d2.len ⋆ lkExprPsetSlotsMem d2.es d2.slots ⋆
              lkDecodeModel.rawSlack d2.es (d2.cap.toNat * 32)
                (allocCap (d2.cap.toNat * 32))) ⋆ P2) m :=
            sep_iff.mpr ⟨m2, r2, hu2, hdj2, hm2.2.2.2, hr2⟩
          have hEq : 0#64 = d2.es := hC64 (by unfold lkExprPsetMem at hM1; fperm hM1)
            (by unfold lkExprPsetMem at hM2; fperm hM2)
          exact absurd hEq.symm h0
      rw [(h1.1 hes1).2.2.1, (h2.1 hes2).2.2.1]
    · rw [ite_eq_right hes1, (h1.2 hes1).2.2.2.2.2.1] at hm1
      have hM1 : ((lkExprPsetMem base d1.es d1.cap d1.len ⋆ lkExprPsetSlotsMem d1.es d1.slots ⋆
          lkDecodeModel.rawSlack d1.es (d1.cap.toNat * 32)
            (allocCap (d1.cap.toNat * 32))) ⋆ P1) m :=
        sep_iff.mpr ⟨m1, r1, hu1, hdj1, hm1.2.2.2, hr1⟩
      have hes2 : d2.es ≠ 0#64 := fun h0 => by
        rw [ite_eq_left h0] at hm2
        have hM2 : (lkExprPsetMem base 0#64 d2.cap d2.len ⋆ P2) m :=
          sep_iff.mpr ⟨m2, r2, hu2, hdj2, hm2.2.2, hr2⟩
        exact hes1 (hC64 (by unfold lkExprPsetMem at hM1; fperm hM1)
          (by unfold lkExprPsetMem at hM2; fperm hM2))
      rw [ite_eq_right hes2, (h2.2 hes2).2.2.2.2.2.1] at hm2
      have hM2 : ((lkExprPsetMem base d2.es d2.cap d2.len ⋆ lkExprPsetSlotsMem d2.es d2.slots ⋆
          lkDecodeModel.rawSlack d2.es (d2.cap.toNat * 32)
            (allocCap (d2.cap.toNat * 32))) ⋆ P2) m :=
        sep_iff.mpr ⟨m2, r2, hu2, hdj2, hm2.2.2.2, hr2⟩
      have hEsEq : d1.es = d2.es := hC64 (by unfold lkExprPsetMem at hM1; fperm hM1)
        (by unfold lkExprPsetMem at hM2; fperm hM2)
      have hCapEq : d1.cap = d2.cap := hC64 (by unfold lkExprPsetMem at hM1; fperm hM1)
        (by unfold lkExprPsetMem at hM2; fperm hM2)
      have hLenEq : d1.slots.length = d2.slots.length := by
        rw [hm1.1, hm2.1, hCapEq]
      rw [← hEsEq] at hM2
      have go : ∀ {p : BitVec 64} {xs ys : List LkExprPsetSlot} {Q1 Q2 : Mem 64 → Prop},
          xs.length = ys.length → (lkExprPsetSlotsMem p xs ⋆ Q1) m →
          (lkExprPsetSlotsMem p ys ⋆ Q2) m → xs = ys := by
        intro p xs; induction xs generalizing p with
        | nil => intro ys _ _ hl _ _; cases ys <;> simp at hl; rfl
        | cons x xs ih =>
          intro ys Q1 Q2 hl hx hy; cases ys with
          | nil => simp at hl
          | cons y ys =>
            unfold lkExprPsetSlotsMem LkExprPsetSlot.atPtr at hx hy
            have ha : x.a = y.a := hC64 (by fperm hx) (by fperm hy)
            have hb : x.b = y.b := hC64 (by fperm hx) (by fperm hy)
            have hha : x.ha = y.ha := hC32 (by fperm hx) (by fperm hy)
            have hhb : x.hb = y.hb := hC32 (by fperm hx) (by fperm hy)
            have hst : x.st = y.st := hC64 (by fperm hx) (by fperm hy)
            have hxy : x = y := by cases x; cases y; simp at ha hb hha hhb hst; simp [*]
            subst hxy; exact congrArg (x :: ·) (ih (by simpa using hl) (by fperm hx) (by fperm hy))
      exact go hLenEq (by fperm hM1) (by fperm hM2)
  unfold LkDecodeTcStateData.mem TypeChecker.LocalCtxProofs.lkNameGenMem at hm1 hm2
  exact ⟨hC64 (by fperm hm1) (by fperm hm2), hC64 (by fperm hm1) (by fperm hm2),
    hMapEq hTc1.2.2.2.1 hTc2.2.2.2.1 (by fperm hm1) (by fperm hm2),
    hMapEq hTc1.2.2.2.2.1 hTc2.2.2.2.2.1 (by fperm hm1) (by fperm hm2),
    hMapEq hTc1.2.2.2.2.2.1 hTc2.2.2.2.2.2.1 (by fperm hm1) (by fperm hm2),
    hMapEq hTc1.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.1 (by fperm hm1) (by fperm hm2),
    hMapEq hTc1.2.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.2.1 (by fperm hm1) (by fperm hm2),
    hPsetEq hTc1.2.2.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.2.2.1 (by fperm hm1) (by fperm hm2),
    hPsetEq hTc1.2.2.2.2.2.2.2.2.2 hTc2.2.2.2.2.2.2.2.2.2 (by fperm hm1) (by fperm hm2)⟩

/-! ## 2. Public Stage-3 Cache & Lctx Invariants -/

public section

/-- Concrete Stage-3 19-rule `CastB` 7-cache invariant (`v2IndTcEngTdOk`), synced directly to
`v2TcSemCachesValidB` and `v2IndTcEngNgenOk` and preserved unconditionally across ALL 4 compiled
Stage-3 TC wrappers (`lk_v2_ind_tc_{check,is_def_eq,infer,ensure_sort}`)! -/
@[expose] def v2IndTcEngTdOk (budInd : VBudget) (envInd : Spec.VEnv) (lkenvTmp : LkEnv)
    (lps : List LkName) (pfxNm : LkName) (_ngIdx : BitVec 64) (H : LkHeapMap)
    (_ed : LkDecodeEnvData) (lctxN : List (BitVec 64)) (td : LkDecodeTcStateData) : Prop :=
  let v1 := fun i => (List.replicate lps.length 1).getD i 0
  ∀ tdPfxNm : LkName, LiveNameIn H td.ngPfx tdPfxNm →
    v2IndTcEngNgenOk pfxNm tdPfxNm td.ngIdx.toNat →
    ∃ fvSt : SfFVarStore,
      v2TcFVarStoreWf pfxNm tdPfxNm 0 td.ngIdx.toNat fvSt ∧
      v2FvStSort7 lps v1 fvSt ∧
      (∀ id tyE, v2ObsLctxFvarTy H lctxN id tyE → ∀ d, fvSt id = some d → d = .cdecl tyE) ∧
      v2TcSemCachesValidB budInd envInd lkenvTmp lps v1 pfxNm tdPfxNm 0 td.ngIdx.toNat
        fvSt H (lkDecodeTcToSfCaches td)

/-- Freshness-refined Stage-3 7-cache invariant (`v2IndTcEngTdOkFresh`): adds `k < ngIdx.toNat ∨
k = 2 ^ 32` freshness on `fvSt`, discharging ALL `5/6` verbatim laws of `v2ObsWireS3TdOkProps`
(Laws 1, 2, 4, 5, 6) PLUS strengthened Law 3'! -/
@[expose] def v2IndTcEngTdOkFresh (budInd : VBudget) (envInd : Spec.VEnv) (lkenvTmp : LkEnv)
    (lps : List LkName) (pfxNm : LkName) (ngIdx : BitVec 64) (H : LkHeapMap)
    (_ed : LkDecodeEnvData) (lctxN : List (BitVec 64)) (td : LkDecodeTcStateData) : Prop :=
  let v1 := fun i => (List.replicate lps.length 1).getD i 0
  ∀ tdPfxNm : LkName, LiveNameIn H td.ngPfx tdPfxNm →
    v2IndTcEngNgenOk pfxNm tdPfxNm td.ngIdx.toNat →
    ∃ fvSt : SfFVarStore,
      v2TcFVarStoreWf pfxNm tdPfxNm 0 td.ngIdx.toNat fvSt ∧
      v2FvStSort7 lps v1 fvSt ∧
      (∀ id d, fvSt id = some d → ∀ k, id = .num pfxNm k → k < ngIdx.toNat ∨ k = 2 ^ 32) ∧
      (∀ id tyE, v2ObsLctxFvarTy H lctxN id tyE → ∀ d, fvSt id = some d → d = .cdecl tyE) ∧
      v2TcSemCachesValidB budInd envInd lkenvTmp lps v1 pfxNm tdPfxNm 0 td.ngIdx.toNat
        fvSt H (lkDecodeTcToSfCaches td)

theorem v2IndTcEngTdOkFresh_to_tdOk {budInd envInd lkenvTmp lps pfxNm ngIdx H ed lctxN td}
    (h : v2IndTcEngTdOkFresh budInd envInd lkenvTmp lps pfxNm ngIdx H ed lctxN td) :
    v2IndTcEngTdOk budInd envInd lkenvTmp lps pfxNm ngIdx H ed lctxN td :=
  fun nm hnm hng => let ⟨fv, a, b, _, c, d⟩ := h nm hnm hng; ⟨fv, a, b, c, d⟩

/-- Version-aware Stage-3 cache readiness pairing `v2IndTcEngNgenOk` with `v2IndTcEngTdOk`. -/
@[expose] def v2IndTcEngS3CacheReady (budInd : VBudget) (envInd : Spec.VEnv) (lkenvTmp : LkEnv)
    (lps : List LkName) (pfxNm : LkName) (ngIdx : BitVec 64) (H : LkHeapMap) (envRaw : BitVec 64)
    (ed : LkDecodeEnvData) (lctxN : List (BitVec 64)) (td : LkDecodeTcStateData) : Prop :=
  (∃ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm ∧ v2IndTcEngNgenOk pfxNm tdPfxNm td.ngIdx.toNat) ∧
  (td.envVer ≠ lkTcEnvVerTag envRaw ed.ver ∨
    v2IndTcEngTdOk budInd envInd lkenvTmp lps pfxNm ngIdx H ed lctxN td)

/-- Stage-3 local-context invariant aligning `v2ObsWireLctxOk`, `LiveVLCtxChainWfCastB`,
`v2ObsLctxAllFvarPfx`, and `v2Sort7Type`/`tcNoLitProjMData` on live binder types! -/
@[expose] def v2IndTcEngS3LctxOk (budInd : VBudget) (envInd : Spec.VEnv) (lkenvTmp : LkEnv)
    (lps : List LkName) (pfxNm : LkName) (H : LkHeapMap) (lctxN : List (BitVec 64))
    (lh : BitVec 64) (Δ : VLCtx) : Prop :=
  let v1 := fun i => (List.replicate lps.length 1).getD i 0
  v2ObsWireLctxOk (fun k => k ≤ 8) budInd envInd lkenvTmp lps (v2Obs_okInd1 lps) H lctxN lh Δ ∧
  lctxN.length = Δ.entries.length ∧
  LiveVLCtxChainWfCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False)
    lkenvTmp lps v1 H lh Δ.entries ∧
  v2ObsLctxAllFvarPfx pfxNm H lctxN ∧
  (∀ id tyE, v2ObsLctxFvarTy H lctxN id tyE →
    v2Sort7Type lps v1 tyE ∧ tcNoLitProjMData tyE = true ∧ v2ObsExprNoLet tyE = true)

theorem v2IndTcEng_s3LctxOk_nil {budInd envInd lkenvTmp lps pfxNm} (H : LkHeapMap) :
    v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps pfxNm H [] 1#64 .empty :=
  ⟨UnivV2IndObsWirePos.v2ObsWire_lctxOk_nil H, rfl, rfl,
    (fun _ hp => nomatch hp),
    fun _ _ h => let ⟨_, _, _, _, _, _, _, _, _, _, hp, _⟩ := h; nomatch hp⟩

/-! ## 3. `5/6` Verbatim Laws + Strengthened Law 3' (`0` Hyps!) & Gap-2 Obstruction -/

/-- **Strengthened Law 3' + `5/6` Verbatim Laws of `v2ObsWireS3TdOkProps` on
`v2IndTcEngTdOkFresh` (`0` hypotheses!):**
proves verbatim Laws 1 (all-7 cleared caches), 2 (heap + `ngIdx` mono), 4 (fresh `cdecl` push),
5 (`lctx` suffix restoration), and 6 (same-memory transfer), PLUS strengthened Law 3'
(`tcNoLitProjMData eE = true ∧ v2IndSemExprFVarFreshAt pfxNm ngIdx eE ∧
∀ fid, v2IndSemHasFVar fid eE → ∃ k, fid = .num pfxNm k`)! -/
theorem v2IndTcEng_s3TdOkFresh_props {budInd : VBudget} {envInd : Spec.VEnv} {lkenvTmp : LkEnv}
    {lps : List LkName} (rt pool : BitVec 64) :
    let tdOk := v2IndTcEngTdOkFresh budInd envInd lkenvTmp lps
    -- Law 1 (verbatim): all 7 caches cleared
    (∀ pfxNm ngIdx H1 ed1 lctxN1 td1,
      (∀ s ∈ td1.c0.slots, s.st = 0#32) → (∀ s ∈ td1.c1.slots, s.st = 0#32) →
      (∀ s ∈ td1.c2.slots, s.st = 0#32) → (∀ s ∈ td1.c3.slots, s.st = 0#32) →
      (∀ s ∈ td1.c4.slots, s.st = 0#32) → (∀ s ∈ td1.s0.slots, s.st = 0#64) →
      (∀ s ∈ td1.s1.slots, s.st = 0#64) → tdOk pfxNm ngIdx H1 ed1 lctxN1 td1) ∧
    -- Law 2 (verbatim): heap + `ngIdx` monotonicity
    (∀ {pfxNm ng1 ng2 H1 H2 ext1 stRaw envRaw lh lctxN ed1 td1 R1},
      sfSafeTcInv (H1, ext1) stRaw envRaw td1 → LiveLctxChainMemSafe H1 lctxN lh → LkHeapWf H2 →
      ng1.toNat ≤ ng2.toNat →
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed1.bag
        (bagAdd (v2BagOfOptPtr lh) R1))))) H1 H2 →
      tdOk pfxNm ng1 H1 ed1 lctxN td1 → tdOk pfxNm ng2 H2 ed1 lctxN td1) ∧
    -- Law 3' (strengthened): WHNF-inert `v2ObsWhnfTdPres` with `tcNoLitProjMData` + fvar prefix
    (∀ {pfxNm ngIdx H1 H2 ext1 stRaw envRaw lh lctxN ed1 td1 td2 eE R1},
      sfSafeTcInv (H1, ext1) stRaw envRaw td1 → LiveLctxChainMemSafe H1 lctxN lh → LkHeapWf H2 →
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed1.bag (bagAdd (v2BagOfOptPtr lh) R1)))) H1 H2 →
      (∀ s ∈ td2.c3.slots, s.st = 0#32 ∨ s.st = 1#32) →
      lkExprLC eE → tcNoLitProjMData eE = true →
      v2IndSemExprFVarFreshAt pfxNm ngIdx eE →
      (∀ fid, v2IndSemHasFVar fid eE → ∃ k, fid = .num pfxNm k) →
      v2ObsWhnfTdPres eE H1 H2 td1 td2 →
      tdOk pfxNm ngIdx H1 ed1 lctxN td1 → tdOk pfxNm ngIdx H2 ed1 lctxN td2) ∧
    -- Law 4 (verbatim): fresh `cdecl` push of `.num pfxNm ngIdx.toNat`
    (∀ {pfxNm ngIdx H1 H2 ext1 stRaw envRaw lh lh2 lctxN lctxN2 ed1 td1 domE R1},
      sfSafeTcInv (H1, ext1) stRaw envRaw td1 → LiveLctxChainMemSafe H1 lctxN lh →
      LiveLctxChainMemSafe H2 lctxN2 lh2 → LkHeapWf H2 → ngIdx.toNat < 0xFFFFFFFF →
      v2ObsLctxFreshAt pfxNm ngIdx H1 lctxN → v2ObsLctxNoDup H1 lctxN →
      lctxN2 = lh2 :: lctxN → v2ObsLctxFvarTy H2 lctxN2 (.num pfxNm ngIdx.toNat) domE →
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed1.bag
        (bagAdd (v2BagOfOptPtr lh) R1))))) H1 H2 →
      tdOk pfxNm ngIdx H1 ed1 lctxN td1 →
      tdOk pfxNm (ngIdx + 1#64) H2 ed1 lctxN2 td1) ∧
    -- Law 5 (verbatim): `lctx` suffix restoration
    (∀ {pfxNm ngIdx H1 ed1 extL lctxSav td1},
      tdOk pfxNm ngIdx H1 ed1 (extL ++ lctxSav) td1 →
      tdOk pfxNm ngIdx H1 ed1 lctxSav td1) ∧
    -- Law 6 (verbatim): same-memory transfer
    (∀ {pfxNm ngIdx H1 H2 ext1 ext2 envRaw stRaw lh lctxN1 lctxN2 ed1 ed2 td1 td2 R1 R2 R3 R4 m},
      LkLiveHeapInv rt H1 m → LkLiveHeapInv rt H2 m →
      sfSafeEnvInv (H1, ext1) envRaw ed1 → sfSafeEnvInv (H2, ext2) envRaw ed2 →
      sfSafeTcInv (H1, ext1) stRaw envRaw td1 → sfSafeTcInv (H2, ext2) stRaw envRaw td2 →
      LiveLctxChainMemSafe H1 lctxN1 lh → LiveLctxChainMemSafe H2 lctxN2 lh →
      (ed1.mem (H1, ext1) envRaw ⋆ R1) m → (ed2.mem (H2, ext2) envRaw ⋆ R2) m →
      (td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ R3) m →
      (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ R4) m →
      tdOk pfxNm ngIdx H1 ed1 lctxN1 td1 → tdOk pfxNm ngIdx H2 ed2 lctxN2 td2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- Law 1: all 7 caches cleared
  · intro pfxNm ngIdx H1 ed1 lctxN1 td1 hc0 hc1 hc2 hc3 hc4 hs0 hs1 tdPfxNm _ _
    exact ⟨SfFVarStore.empty, (fun _ _ h => by cases h),
      ⟨(fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩,
      (fun _ _ h => by cases h), (fun _ _ _ _ h => by cases h),
      v2TcSemCachesValidB_of_empty
        (fun e he => let ⟨s, hs, hEq⟩ := List.mem_map.mp he; hEq ▸ hc0 s hs)
        (fun e he => let ⟨s, hs, hEq⟩ := List.mem_map.mp he; hEq ▸ hc1 s hs)
        (fun e he => let ⟨s, hs, hEq⟩ := List.mem_map.mp he; hEq ▸ hc2 s hs)
        (fun e he => let ⟨s, hs, hEq⟩ := List.mem_map.mp he; hEq ▸ hc3 s hs)
        (fun e he => let ⟨s, hs, hEq⟩ := List.mem_map.mp he; hEq ▸ hc4 s hs)
        (fun e he => let ⟨s, hs, hEq⟩ := List.mem_map.mp he; hEq ▸ hs0 s hs)
        (fun e he => let ⟨s, hs, hEq⟩ := List.mem_map.mp he; hEq ▸ hs1 s hs)⟩
  -- Law 2: heap + ngIdx mono
  · intro pfxNm ng1 ng2 H1 H2 ext1 stRaw envRaw lh lctxN ed1 td1 R1 hTc1 hLc1 hWf2 hng hle h1
      tdPfxNm hPfx2 hNg
    have hleTd : LkHeapLeOn (HeapReach H1 (rcSupp td1.bag)) H1 H2 :=
      hle.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega
    obtain ⟨pfx0, _, hPfx0⟩ := hTc1.2.2.1
    have hPfx0' := liveNameIn_mono_on hleTd (heapClosed_reach H1 _)
      (TwoZoneReach.root (by
        simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega)) hPfx0
    have hEqP : pfx0 = tdPfxNm := liveNameIn_func hWf2 hPfx0' hPfx2
    subst hEqP
    obtain ⟨fvSt, hWfFv, hFv7, hFrFv, hAg1, hC1⟩ := h1 pfx0 hPfx0 hNg
    refine ⟨fvSt, hWfFv, hFv7,
      fun id d hd k hk => (hFrFv id d hd k hk).imp (fun h => Nat.lt_of_lt_of_le h hng) (fun h => h),
      fun id tyE hTy2 d hd => hAg1 id tyE (td_lctxFvarTy_back hLc1 hWf2
        (td_lctx_lh_reach hLc1 fun q hq => by simp only [bagAdd]; omega) hle hTy2) d hd,
      v2IndTcEng_cachesValidB_monoOn hTc1 hWf2 hleTd hC1⟩
  -- Law 3': WHNF-inert `v2ObsWhnfTdPres`
  · intro pfxNm ngIdx H1 H2 ext1 stRaw envRaw lh lctxN ed1 td1 td2 eE R1 hTc1 hLc1 hWf2 hle
      hStC3 heLc heNoLit _ hePfx hPres h1 tdPfxNm hPfx2 hNg
    rcases hPres with ⟨hc0, hc1, hc2, hc4, hs0, hs1, hNgPfx, hNgIdx, hLeRest, hc3⟩
    obtain ⟨pfx0, _, hPfx0⟩ := hTc1.2.2.1
    have hPfx0' : LiveNameIn H2 td2.ngPfx pfx0 :=
      hNgPfx.symm ▸ liveNameIn_mono_on hLeRest (heapClosed_reach H1 _)
        (TwoZoneReach.root (by
          simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega)) hPfx0
    have hEqP : pfx0 = tdPfxNm := liveNameIn_func hWf2 hPfx0' hPfx2; subst hEqP
    have hNg1 : v2IndTcEngNgenOk pfxNm pfx0 td1.ngIdx.toNat := hNgIdx ▸ hNg
    obtain ⟨fvSt, hWfFv, hFv7, hFrFv, hAg1, hC1⟩ := h1 pfx0 hPfx0 hNg1
    have hMapKeep : ∀ {mp : LkDecodeExprMapData},
        UnivDeclStepTotalSafeBase.sfSafeExprMapInv (H1, ext1) mp →
        (∀ q, 0 < mp.bag q → 0 < { td1 with c3 := LkDecodeExprMapData.empty }.bag q) →
        ∀ e ∈ (UnivSafeSnapTcTotalBase.lkDecodeMapToSfMap mp).es, e.state ≠ 0#32 →
          (∀ kE, LiveExprIn H2 e.key kE → LiveExprIn H1 e.key kE) ∧
          (∀ vE, LiveExprIn H2 e.val vE → LiveExprIn H1 e.val vE) ∧
          (∀ vE, LiveExprIn H1 e.val vE → LiveExprIn H2 e.val vE) := by
      intro mp hM hSub e he hst
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
      have hes : mp.es ≠ 0#64 := fun h0 => by rw [(hM.1 h0).2.2.1] at hs; cases hs
      have hs1' : s.st = 1#32 := ((hM.2 hes).2.2.2.2.2.2.2.2.2.1 s hs).resolve_left hst
      obtain ⟨⟨k0, hk0⟩, ⟨v0, hv0⟩⟩ := (hM.2 hes).2.2.2.2.2.2.2.2.2.2 s hs hs1'
      have hpos : 0 < mp.bag s.key ∧ 0 < mp.bag s.val := by
        have aux : ∀ {ss : List LkExprMapSlot}, s ∈ ss →
            0 < bagOfExprMapSlots ss s.key ∧ 0 < bagOfExprMapSlots ss s.val := by
          intro ss; induction ss with
          | nil => intro h; cases h
          | cons x xs ih =>
            intro hm; dsimp only [bagOfExprMapSlots]
            rcases List.mem_cons.mp hm with rfl | htl
            · rw [ite_eq_left hs1']
              exact ⟨bagAdd_pos_left (bagSingle_pos _),
                bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))⟩
            · obtain ⟨a, b⟩ := ih htl
              by_cases hx : x.st = 1#32
              · rw [ite_eq_left hx]
                exact ⟨bagAdd_pos_right (bagAdd_pos_right a), bagAdd_pos_right (bagAdd_pos_right b)⟩
              · rw [ite_eq_right hx]; exact ⟨a, b⟩
        exact aux hs
      have hRk : HeapReach H1 (rcSupp { td1 with c3 := LkDecodeExprMapData.empty }.bag) s.key :=
        TwoZoneReach.root (hSub s.key hpos.1)
      have hRv : HeapReach H1 (rcSupp { td1 with c3 := LkDecodeExprMapData.empty }.bag) s.val :=
        TwoZoneReach.root (hSub s.val hpos.2)
      have hk0' := liveExprIn_mono_on hLeRest (heapClosed_reach H1 _) hRk hk0
      have hv0' := liveExprIn_mono_on hLeRest (heapClosed_reach H1 _) hRv hv0
      exact ⟨fun kE hk' => (liveExprIn_func hWf2 hk' hk0') ▸ hk0,
        fun vE hv' => (liveExprIn_func hWf2 hv' hv0') ▸ hv0,
        fun vE hv => liveExprIn_mono_on hLeRest (heapClosed_reach H1 _) hRv hv⟩
    have hPsetKeep : ∀ {sp : LkDecodeExprPsetData},
        UnivDeclStepTotalSafeBase.sfSafeExprPsetInv (H1, ext1) sp →
        (∀ q, 0 < sp.bag q → 0 < { td1 with c3 := LkDecodeExprMapData.empty }.bag q) →
        ∀ e ∈ (UnivSafeSnapTcTotalBase.lkDecodePsetToSfPset sp).es, e.state ≠ 0#64 →
          (∀ aE, LiveExprIn H2 e.a aE → LiveExprIn H1 e.a aE) ∧
          (∀ bE, LiveExprIn H2 e.b bE → LiveExprIn H1 e.b bE) := by
      intro sp hP hSub e he hst
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
      have hes : sp.es ≠ 0#64 := fun h0 => by rw [(hP.1 h0).2.2.1] at hs; cases hs
      have hs1' : s.st = 1#64 := ((hP.2 hes).2.2.2.2.2.2.2.2.2.1 s hs).resolve_left hst
      obtain ⟨⟨a0, ha0⟩, ⟨b0, hb0⟩⟩ := (hP.2 hes).2.2.2.2.2.2.2.2.2.2 s hs hs1'
      have hpos : 0 < sp.bag s.a ∧ 0 < sp.bag s.b := by
        have aux : ∀ {ss : List LkExprPsetSlot}, s ∈ ss →
            0 < bagOfExprPsetSlots ss s.a ∧ 0 < bagOfExprPsetSlots ss s.b := by
          intro ss; induction ss with
          | nil => intro h; cases h
          | cons x xs ih =>
            intro hm; dsimp only [bagOfExprPsetSlots]
            rcases List.mem_cons.mp hm with rfl | htl
            · rw [ite_eq_left hs1']
              exact ⟨bagAdd_pos_left (bagSingle_pos _),
                bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))⟩
            · obtain ⟨a, b⟩ := ih htl
              by_cases hx : x.st = 1#64
              · rw [ite_eq_left hx]
                exact ⟨bagAdd_pos_right (bagAdd_pos_right a), bagAdd_pos_right (bagAdd_pos_right b)⟩
              · rw [ite_eq_right hx]; exact ⟨a, b⟩
        exact aux hs
      have hRa : HeapReach H1 (rcSupp { td1 with c3 := LkDecodeExprMapData.empty }.bag) s.a :=
        TwoZoneReach.root (hSub s.a hpos.1)
      have hRb : HeapReach H1 (rcSupp { td1 with c3 := LkDecodeExprMapData.empty }.bag) s.b :=
        TwoZoneReach.root (hSub s.b hpos.2)
      have ha0' := liveExprIn_mono_on hLeRest (heapClosed_reach H1 _) hRa ha0
      have hb0' := liveExprIn_mono_on hLeRest (heapClosed_reach H1 _) hRb hb0
      exact ⟨fun aE ha' => (liveExprIn_func hWf2 ha' ha0') ▸ ha0,
        fun bE hb' => (liveExprIn_func hWf2 hb' hb0') ▸ hb0⟩
    have hC1NoC3 := v2TcSemCachesValidB_transfer (H1 := H1) (H2 := H2)
      (cs := lkDecodeTcToSfCaches { td1 with c3 := LkDecodeExprMapData.empty })
      (fun e he hst => by
        simp only [List.mem_append] at he
        rcases he with (((h0 | h1') | h2') | h3') | h4'
        · exact hMapKeep hTc1.2.2.2.1 (fun q hq => by
            simp only [LkDecodeTcStateData.bag, bagAdd]; omega) e h0 hst
        · exact hMapKeep hTc1.2.2.2.2.1 (fun q hq => by
            simp only [LkDecodeTcStateData.bag, bagAdd]; omega) e h1' hst
        · exact hMapKeep hTc1.2.2.2.2.2.1 (fun q hq => by
            simp only [LkDecodeTcStateData.bag, bagAdd]; omega) e h2' hst
        · simp [lkDecodeTcToSfCaches, UnivSafeSnapTcTotalBase.lkDecodeMapToSfMap,
            LkDecodeExprMapData.empty] at h3'
        · exact hMapKeep hTc1.2.2.2.2.2.2.2.1 (fun q hq => by
            simp only [LkDecodeTcStateData.bag, bagAdd]; omega) e h4' hst)
      (fun e he hst => by
        simp only [List.mem_append] at he
        rcases he with h0 | h1'
        · exact hPsetKeep hTc1.2.2.2.2.2.2.2.2.1 (fun q hq => by
            simp only [LkDecodeTcStateData.bag, bagAdd]; omega) e h0 hst
        · exact hPsetKeep hTc1.2.2.2.2.2.2.2.2.2 (fun q hq => by
            simp only [LkDecodeTcStateData.bag, bagAdd]; omega) e h1' hst)
      ⟨hC1.1, hC1.2.1, hC1.2.2.1, fun e he => by
          simp [lkDecodeTcToSfCaches, UnivSafeSnapTcTotalBase.lkDecodeMapToSfMap,
            LkDecodeExprMapData.empty] at he,
        hC1.2.2.2.2.1, hC1.2.2.2.2.2.1, hC1.2.2.2.2.2.2⟩
    refine ⟨fvSt, hNgIdx.symm ▸ hWfFv, hFv7, hFrFv,
      fun id tyE hTy2 d hd => hAg1 id tyE (td_lctxFvarTy_back hLc1 hWf2
        (td_lctx_lh_reach hLc1 fun q hq => by simp only [bagAdd]; omega) hle hTy2) d hd,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold lkDecodeTcToSfCaches; dsimp only; rw [hNgIdx, hc0]; exact hC1NoC3.1
    · unfold lkDecodeTcToSfCaches; dsimp only; rw [hNgIdx, hc1]; exact hC1NoC3.2.1
    · unfold lkDecodeTcToSfCaches; dsimp only; rw [hNgIdx, hc2]; exact hC1NoC3.2.2.1
    · intro e he hst kE vE hk hv
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
      have hs1' : s.st = 1#32 := (hStC3 s hs).resolve_left hst
      rcases hc3 s hs hs1' with ⟨s0, hs0M, hs01, hkey, hval, hLeS⟩ | ⟨kE', vE', hk', hv', hkv, hev⟩
      · have hM := hTc1.2.2.2.2.2.2.1
        have hes : td1.c3.es ≠ 0#64 := fun h0 => by rw [(hM.1 h0).2.2.1] at hs0M; cases hs0M
        obtain ⟨⟨k0, hk0⟩, ⟨v0, hv0⟩⟩ := (hM.2 hes).2.2.2.2.2.2.2.2.2.2 s0 hs0M hs01
        have hRk : HeapReach H1 (rcSupp (bagAdd (v2BagOfOptPtr s0.key) (v2BagOfOptPtr s0.val)))
            s0.key := TwoZoneReach.root (by
          have hne := UnivTcWhnfDeepWpBase.liveExprIn_ne_zero hk0
          unfold rcSupp bagAdd v2BagOfOptPtr bagSingle; simp only [hne, ↓reduceIte]; omega)
        have hRv : HeapReach H1 (rcSupp (bagAdd (v2BagOfOptPtr s0.key) (v2BagOfOptPtr s0.val)))
            s0.val := TwoZoneReach.root (by
          have hne := UnivTcWhnfDeepWpBase.liveExprIn_ne_zero hv0
          unfold rcSupp bagAdd v2BagOfOptPtr bagSingle; simp only [hne, ↓reduceIte]; omega)
        have hkEq : kE = k0 :=
          liveExprIn_func hWf2 (hkey ▸ hk) (liveExprIn_mono_on hLeS (heapClosed_reach H1 _) hRk hk0)
        have hvEq : vE = v0 :=
          liveExprIn_func hWf2 (hval ▸ hv) (liveExprIn_mono_on hLeS (heapClosed_reach H1 _) hRv hv0)
        subst hkEq; subst hvEq
        rw [hNgIdx]
        let e0 : Core.ProofsCoreAlgExprMap.LkExprMapEntryVal := ⟨s0.key, s0.val, s0.kh, s0.st⟩
        exact hC1.2.2.2.1 e0 (List.mem_map_of_mem hs0M) (by dsimp only [e0]; rw [hs01]; decide)
          kE vE hk0 hv0
      · have hkEq : kE = kE' := liveExprIn_func hWf2 hk hk'
        have hvEq : vE = vE' := liveExprIn_func hWf2 hv hv'
        subst hkEq; subst hvEq
        have hNoV := td_eqv_noLitProjMData hev heNoLit
        have hvk : vE.eqv kE = true := td_eqv_symm_clean hNoV hkv
        have hek : eE.eqv kE = true := td_eqv_trans_clean heNoLit hev hvk
        have hfrE := td_genFresh_of_pfx hNg hePfx
        have hNoK := td_eqv_noLitProjMData hek heNoLit
        have hLcV : lkExprLC vE := by
          unfold lkExprLC at heLc ⊢; rw [← td_eqv_loose hev]; exact heLc
        refine ⟨td_eqv_genFresh hek hfrE, td_eqv_genFresh hev hfrE,
          td_noLitProjMData_noMData hNoK, td_noLitProjMData_noMData hNoV,
          fun u hEq => by
            subst hEq; cases vE <;> simp [LkExpr.eqv, LkExpr.eqWith] at hkv; subst hkv; rfl,
          fun hnf => ⟨hNoV, (td_eqv_noFVar hkv).symm.trans hnf, hLcV,
            td_eqv_sort7 hkv, td_eqv_sort6 hkv,
            fun Δ k' T _ htr hcb hT =>
              ⟨k', UnivV2IndObsFieldBridgeBase.v2Obs_eqv_trExprS hkv htr,
               td_eqv_trExprCastB hkv hcb, hT⟩⟩,
          fun _ => Or.inr ⟨hNoV, hLcV,
            fun S _ hS id hi => hS id (td_eqv_hasFVar hvk hi),
            fun _ => td_eqv_sort7 hkv, fun _ => td_eqv_sort6 hkv,
            fun Δ k' T _ _ htr hcb hT =>
              ⟨k', UnivV2IndObsFieldBridgeBase.v2Obs_eqv_trExprS hkv htr,
               td_eqv_trExprCastB hkv hcb, hT⟩⟩⟩
    · unfold lkDecodeTcToSfCaches; dsimp only; rw [hNgIdx, hc4]; exact hC1NoC3.2.2.2.2.1
    · unfold lkDecodeTcToSfCaches; dsimp only; rw [hNgIdx, hs0]; exact hC1NoC3.2.2.2.2.2.1
    · unfold lkDecodeTcToSfCaches; dsimp only; rw [hNgIdx, hs1]; exact hC1NoC3.2.2.2.2.2.2
  -- Law 4 (verbatim): fresh cdecl push
  · intro pfxNm ngIdx H1 H2 ext1 stRaw envRaw lh lh2 lctxN lctxN2 ed1 td1 domE R1
      hTc1 hLc1 hLc2 hWf2 hNgLt hFr1 _ hPush hFvNew hle h1 tdPfxNm hPfx2 hNg
    subst hPush
    have hleTd : LkHeapLeOn (HeapReach H1 (rcSupp td1.bag)) H1 H2 :=
      hle.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega
    obtain ⟨pfx0, _, hPfx0⟩ := hTc1.2.2.1
    have hPfx0' := liveNameIn_mono_on hleTd (heapClosed_reach H1 _)
      (TwoZoneReach.root (by
        simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega)) hPfx0
    have hEqP : pfx0 = tdPfxNm := liveNameIn_func hWf2 hPfx0' hPfx2; subst hEqP
    obtain ⟨fvSt, hWfFv, hFv7, hFrFv, hAg1, hC1⟩ := h1 pfx0 hPfx0 hNg
    have hNgAdd : (ngIdx + 1#64).toNat = ngIdx.toNat + 1 := by
      have : ngIdx.toNat + 1 < 2 ^ 64 := by omega
      simp [BitVec.toNat_add, Nat.mod_eq_of_lt this]
    refine ⟨fvSt, hWfFv, hFv7,
      fun id d hd k hk => (hFrFv id d hd k hk).imp (fun h => by rw [hNgAdd]; omega) (fun h => h),
      fun id tyE hTy2 d hd => ?_,
      v2IndTcEng_cachesValidB_monoOn hTc1 hWf2 hleTd hC1⟩
    have hIdNe : id ≠ .num pfxNm ngIdx.toNat := by
      intro hEq; rcases hFrFv id d hd ngIdx.toNat hEq with hlt | h32 <;> omega
    -- Because `lh2` is the node carrying `.num pfxNm ngIdx.toNat`, `id ≠ .num pfxNm ngIdx.toNat`
    -- must come from the tail `lctxN`!
    obtain ⟨q, dp, np, ip, fp, up, tp, idx, un, bi, hq, hc, hcd, hi, hf, hu, ht⟩ := hTy2
    rcases List.mem_cons.mp hq with rfl | htl
    · obtain ⟨qN, dpN, npN, ipN, fpN, upN, tpN, idxN, unN, biN, hqN, hcN, hcdN, hiN, hfN, huN,
        htN⟩ := hFvNew
      rcases List.mem_cons.mp hqN with rfl | htlN
      · obtain ⟨_, hOs, _⟩ := lkTwoZoneCtor_det (fun _ => Or.inr rfl) hc hcN
        injection hOs with hdp _; subst hdp
        obtain ⟨_, hOsD, _⟩ := lkTwoZoneCtor_det (fun _ => Or.inr rfl) hcd hcdN
        injection hOsD with _ h1'; injection h1' with hfp _; subst hfp
        exact absurd (liveNameIn_func hWf2 hf hfN) hIdNe
      · have hTail1 := td_lctxFvarTy_back hLc1 hWf2
          (td_lctx_lh_reach hLc1 fun q' hq' => by simp only [bagAdd]; omega) hle
          ⟨qN, dpN, npN, ipN, fpN, upN, tpN, idxN, unN, biN, htlN, hcN, hcdN, hiN, hfN, huN, htN⟩
        obtain ⟨q1, dp1, np1, ip1, fp1, up1, tp1, idx1, un1, bi1, hq1, hc1, hcd1, hi1, hf1, hu1,
          ht1⟩ := hTail1
        have hlt := hFr1 q1 hq1 dp1 np1 _ (.num pfxNm ngIdx.toNat) hc1
          (Or.inl ⟨ip1, fp1, up1, tp1, idx1, un1, domE, bi1, hcd1, hi1, hf1, hu1, ht1⟩)
          ngIdx.toNat rfl
        omega
    · exact hAg1 id tyE (td_lctxFvarTy_back hLc1 hWf2
        (td_lctx_lh_reach hLc1 fun q' hq' => by simp only [bagAdd]; omega) hle
        ⟨q, dp, np, ip, fp, up, tp, idx, un, bi, htl, hc, hcd, hi, hf, hu, ht⟩) d hd
  -- Law 5 (verbatim): lctx suffix restoration
  · intro pfxNm ngIdx H1 ed1 extL lctxSav td1 h1 tdPfxNm hPfx hNg
    obtain ⟨fvSt, hWfFv, hFv7, hFrFv, hAg1, hC1⟩ := h1 tdPfxNm hPfx hNg
    refine ⟨fvSt, hWfFv, hFv7, hFrFv, fun id tyE hTy d hd => ?_, hC1⟩
    obtain ⟨q, dp, np, ip, fp, up, tp, idx, un, bi, hq, hc, hcd, hi, hf, hu, ht⟩ := hTy
    exact hAg1 id tyE ⟨q, dp, np, ip, fp, up, tp, idx, un, bi, List.mem_append_right extL hq,
      hc, hcd, hi, hf, hu, ht⟩ d hd
  -- Law 6 (verbatim): same-memory transfer
  · intro pfxNm ngIdx H1 H2 ext1 ext2 envRaw stRaw lh lctxN1 lctxN2 ed1 ed2 td1 td2
      R1 R2 R3 R4 m hLh1 hLh2 _ _ hTc1 hTc2 hLc1 hLc2 _ _ hmTd1 hmTd2 h1 tdPfxNm hPfx2 hNg2
    obtain ⟨hNgPfx, hNgIdx, hc0, hc1, hc2, hc3, hc4, hs0, hs1⟩ :=
      td_sameMem_td_eq hTc1 hTc2 hmTd1 hmTd2
    obtain ⟨mObj1, _, hRo1, hmO1⟩ := td_liveHeap_ro hLh1
    obtain ⟨mObj2, _, hRo2, hmO2⟩ := td_liveHeap_ro hLh2
    obtain ⟨pfx1, _, hPfx1⟩ := hTc1.2.2.1
    have hPfxEq : pfx1 = tdPfxNm := sameMem_name_det hRo1 hRo2 hmO1 hmO2 hPfx1 (hNgPfx ▸ hPfx2)
    subst hPfxEq
    obtain ⟨fvSt, hWfFv, hFv7, hFrFv, hAg1, hC1⟩ := h1 pfx1 hPfx1 (hNgIdx ▸ hNg2)
    have hMapTr : ∀ {mp1 mp2 : LkDecodeExprMapData},
        UnivDeclStepTotalSafeBase.sfSafeExprMapInv (H1, ext1) mp1 →
        UnivDeclStepTotalSafeBase.sfSafeExprMapInv (H2, ext2) mp2 →
        mp1.slots = mp2.slots →
        ∀ e ∈ (UnivSafeSnapTcTotalBase.lkDecodeMapToSfMap mp2).es, e.state ≠ 0#32 →
          (∀ kE, LiveExprIn H2 e.key kE → LiveExprIn H1 e.key kE) ∧
          (∀ vE, LiveExprIn H2 e.val vE → LiveExprIn H1 e.val vE) ∧
          (∀ vE, LiveExprIn H1 e.val vE → LiveExprIn H2 e.val vE) := by
      intro mp1 mp2 hM1 hM2 hEq e he hst
      obtain ⟨s, hs2, rfl⟩ := List.mem_map.mp he
      have hs1' : s ∈ mp1.slots := hEq.symm ▸ hs2
      have hes1 : mp1.es ≠ 0#64 := fun h0 => by rw [(hM1.1 h0).2.2.1] at hs1'; cases hs1'
      have hes2 : mp2.es ≠ 0#64 := fun h0 => by rw [(hM2.1 h0).2.2.1] at hs2; cases hs2
      have hsSt : s.st = 1#32 := ((hM1.2 hes1).2.2.2.2.2.2.2.2.2.1 s hs1').resolve_left hst
      obtain ⟨⟨k0, hk0⟩, ⟨v0, hv0⟩⟩ := (hM1.2 hes1).2.2.2.2.2.2.2.2.2.2 s hs1' hsSt
      obtain ⟨_, ⟨v2, hv2⟩⟩ := (hM2.2 hes2).2.2.2.2.2.2.2.2.2.2 s hs2 hsSt
      exact ⟨fun kE hk2 => (sameMem_expr_det hRo1 hRo2 hmO1 hmO2 hk0 hk2) ▸ hk0,
        fun vE hv2' => (sameMem_expr_det hRo1 hRo2 hmO1 hmO2 hv0 hv2') ▸ hv0,
        fun vE hv1' => (sameMem_expr_det hRo1 hRo2 hmO1 hmO2 hv1' hv2) ▸ hv2⟩
    have hPsetTr : ∀ {sp1 sp2 : LkDecodeExprPsetData},
        UnivDeclStepTotalSafeBase.sfSafeExprPsetInv (H1, ext1) sp1 →
        sp1.slots = sp2.slots →
        ∀ e ∈ (UnivSafeSnapTcTotalBase.lkDecodePsetToSfPset sp2).es, e.state ≠ 0#64 →
          (∀ aE, LiveExprIn H2 e.a aE → LiveExprIn H1 e.a aE) ∧
          (∀ bE, LiveExprIn H2 e.b bE → LiveExprIn H1 e.b bE) := by
      intro sp1 sp2 hP1 hEq e he hst
      obtain ⟨s, hs2, rfl⟩ := List.mem_map.mp he
      have hs1' : s ∈ sp1.slots := hEq.symm ▸ hs2
      have hes1 : sp1.es ≠ 0#64 := fun h0 => by rw [(hP1.1 h0).2.2.1] at hs1'; cases hs1'
      have hsSt : s.st = 1#64 := ((hP1.2 hes1).2.2.2.2.2.2.2.2.2.1 s hs1').resolve_left hst
      obtain ⟨⟨a0, ha0⟩, ⟨b0, hb0⟩⟩ := (hP1.2 hes1).2.2.2.2.2.2.2.2.2.2 s hs1' hsSt
      exact ⟨fun aE ha2 => (sameMem_expr_det hRo1 hRo2 hmO1 hmO2 ha0 ha2) ▸ ha0,
        fun bE hb2 => (sameMem_expr_det hRo1 hRo2 hmO1 hmO2 hb0 hb2) ▸ hb0⟩
    have hC1' : v2TcSemCachesValidB budInd envInd lkenvTmp lps
        (fun i => (List.replicate lps.length 1).getD i 0) pfxNm pfx1 0 td2.ngIdx.toNat fvSt H1
        (lkDecodeTcToSfCaches td2) := by
      unfold v2TcSemCachesValidB lkDecodeTcToSfCaches UnivSafeSnapTcTotalBase.lkDecodeMapToSfMap
        UnivSafeSnapTcTotalBase.lkDecodePsetToSfPset at hC1 ⊢
      rw [← hNgIdx, ← hc0, ← hc1, ← hc2, ← hc3, ← hc4, ← hs0, ← hs1]; exact hC1
    refine ⟨fvSt, hNgIdx ▸ hWfFv, hFv7, hFrFv,
      fun id tyE hTy2 d hd =>
        hAg1 id tyE (td_sameMem_lctx_transfer hLh1 hLh2 hLc1 hLc2 id tyE hTy2) d hd,
      v2TcSemCachesValidB_transfer ?_ ?_ hC1'⟩
    · intro e he hst; simp only [List.mem_append] at he
      rcases he with (((h0 | h1') | h2') | h3') | h4'
      · exact hMapTr hTc1.2.2.2.1 hTc2.2.2.2.1 hc0 e h0 hst
      · exact hMapTr hTc1.2.2.2.2.1 hTc2.2.2.2.2.1 hc1 e h1' hst
      · exact hMapTr hTc1.2.2.2.2.2.1 hTc2.2.2.2.2.2.1 hc2 e h2' hst
      · exact hMapTr hTc1.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.1 hc3 e h3' hst
      · exact hMapTr hTc1.2.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.2.1 hc4 e h4' hst
    · intro e he hst; simp only [List.mem_append] at he
      rcases he with h0 | h1'
      · exact hPsetTr hTc1.2.2.2.2.2.2.2.2.1 hs0 e h0 hst
      · exact hPsetTr hTc1.2.2.2.2.2.2.2.2.2 hs1 e h1' hst

/-- Laws 1, 2, and 5 on `v2IndTcEngTdOk` (`0` hypotheses!), derived cleanly alongside
`v2IndTcEng_s3TdOkFresh_props` (which proves all `5/6` verbatim laws 1, 2, 4, 5, 6 plus
strengthened Law 3' on `v2IndTcEngTdOkFresh`). -/
theorem v2IndTcEng_s3TdOk_props {budInd : VBudget} {envInd : Spec.VEnv} {lkenvTmp : LkEnv}
    {lps : List LkName} (rt pool : BitVec 64) :
    let tdOk := v2IndTcEngTdOk budInd envInd lkenvTmp lps
    (∀ pfxNm ngIdx H1 ed1 lctxN1 td1,
      (∀ s ∈ td1.c0.slots, s.st = 0#32) → (∀ s ∈ td1.c1.slots, s.st = 0#32) →
      (∀ s ∈ td1.c2.slots, s.st = 0#32) → (∀ s ∈ td1.c3.slots, s.st = 0#32) →
      (∀ s ∈ td1.c4.slots, s.st = 0#32) → (∀ s ∈ td1.s0.slots, s.st = 0#64) →
      (∀ s ∈ td1.s1.slots, s.st = 0#64) → tdOk pfxNm ngIdx H1 ed1 lctxN1 td1) ∧
    (∀ {pfxNm ng1 ng2 H1 H2 ext1 stRaw envRaw lh lctxN ed1 td1 R1},
      sfSafeTcInv (H1, ext1) stRaw envRaw td1 → LiveLctxChainMemSafe H1 lctxN lh → LkHeapWf H2 →
      ng1.toNat ≤ ng2.toNat →
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed1.bag
        (bagAdd (v2BagOfOptPtr lh) R1))))) H1 H2 →
      tdOk pfxNm ng1 H1 ed1 lctxN td1 → tdOk pfxNm ng2 H2 ed1 lctxN td1) ∧
    (∀ {pfxNm ngIdx H1 ed1 extL lctxSav td1},
      tdOk pfxNm ngIdx H1 ed1 (extL ++ lctxSav) td1 →
      tdOk pfxNm ngIdx H1 ed1 lctxSav td1) := by
  have hF := v2IndTcEng_s3TdOkFresh_props (budInd := budInd) (envInd := envInd)
    (lkenvTmp := lkenvTmp) (lps := lps) rt pool
  refine ⟨fun pfxNm ngIdx H1 ed1 lctxN1 td1 a b c d e f g =>
      v2IndTcEngTdOkFresh_to_tdOk (hF.1 pfxNm ngIdx H1 ed1 lctxN1 td1 a b c d e f g),
    fun {_ _ _ H1 H2 _ _ _ _ _ _ td1 _} hTc1 hLc1 hWf2 _ hle h1 tdPfxNm hPfx2 hNg => ?_,
    fun h1 tdPfxNm hPfx hNg => ?_⟩
  · have hleTd : LkHeapLeOn (HeapReach H1 (rcSupp td1.bag)) H1 H2 :=
      hle.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega
    obtain ⟨pfx0, _, hPfx0⟩ := hTc1.2.2.1
    have hPfx0' := liveNameIn_mono_on hleTd (heapClosed_reach _ _)
      (TwoZoneReach.root (by
        simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega)) hPfx0
    have hEqP : pfx0 = tdPfxNm := liveNameIn_func hWf2 hPfx0' hPfx2; subst hEqP
    obtain ⟨fvSt, hWfFv, hFv7, hAg1, hC1⟩ := h1 pfx0 hPfx0 hNg
    exact ⟨fvSt, hWfFv, hFv7,
      fun id tyE hTy2 d hd => hAg1 id tyE (td_lctxFvarTy_back hLc1 hWf2
        (td_lctx_lh_reach hLc1 fun q hq => by simp only [bagAdd]; omega) hle hTy2) d hd,
      v2IndTcEng_cachesValidB_monoOn hTc1 hWf2 hleTd hC1⟩
  · obtain ⟨fvSt, hWfFv, hFv7, hAg1, hC1⟩ := h1 tdPfxNm hPfx hNg
    exact ⟨fvSt, hWfFv, hFv7, fun id tyE hTy d hd =>
      let ⟨q, dp, np, ip, fp, up, tp, idx, un, bi, hq, hc, hcd, hi, hf, hu, ht⟩ := hTy
      hAg1 id tyE ⟨q, dp, np, ip, fp, up, tp, idx, un, bi, List.mem_append_right _ hq,
        hc, hcd, hi, hf, hu, ht⟩ d hd, hC1⟩

/-- **Gap-2 Obstruction Certificate (`v2IndTcEng_gap2_law3_lit_obstruction`, `0` hyps!):**
`.lit (.natVal 0)` satisfies `lkExprLC` (the ONLY syntactic condition on `eE` in frozen
`v2ObsWireS3TdOkProps` Law 3!), yet fails `tcNoLitProjMData (.lit (.natVal 0)) = true` required
by `v2TcSemWhnfMapValidB`! This establishes the exact mathematical necessity of strengthening
Law 3 with `tcNoLitProjMData eE = true`! -/
theorem v2IndTcEng_gap2_law3_lit_obstruction :
    let eLit : LkExpr := .lit (.natVal 0)
    lkExprLC eLit ∧ lkExprNoFVar eLit = true ∧ tcNoLitProjMData eLit = false :=
  ⟨rfl, rfl, rfl⟩

/-! ## 4. Open-`Δ` FVar-Store Extension (`v2IndTcEngS3ExtendFvSt`) & Enter Bridge -/

/-- Extends a Stage-3 `SfFVarStore` with:
1. every live fvar `(id, tyE)` in `lctxN` not already in `fvSt`, AND
2. the sentinel `.num pfxNm (2 ^ 32) ↦ .cdecl (.sort .zero)` (making `v2IndTcEngNgenOk`
   100% self-preserving across every `v2SemCutAt` call via `v2IndTcEngNgenOk_of_exit`!). -/
@[expose] noncomputable def v2IndTcEngS3ExtendFvSt (pfxNm : LkName) (H : LkHeapMap)
    (lctxN : List (BitVec 64)) (fvSt : SfFVarStore) : SfFVarStore :=
  fun id =>
    match fvSt id with
    | some d => some d
    | none =>
      if id = .num pfxNm (2 ^ 32) then some (.cdecl (.sort .zero))
      else by
        classical
        exact if h : ∃ tyE, v2ObsLctxFvarTy H lctxN id tyE then some (.cdecl (Classical.choose h))
          else none

/-- Unconditionally verifies every open-`Δ` `v2IndTcEng_tcSem_enter` precondition on
`v2IndTcEngS3ExtendFvSt` (`SfFVarStore.Le`, sentinel presence, `v2TcFVarStoreWf`, `v2FvStSort7`,
`v2LiveVLCtxMatchesStore`, `SfCtxCompatCastB`, `v2CtxCompatCastB`, and `v2TcSemCachesValidB`)! -/
theorem v2IndTcEng_s3_fvSt_enter_ok {budInd : VBudget} {envInd : Spec.VEnv} {lkenvTmp : LkEnv}
    {lps : List LkName} {pfxNm tdPfxNm : LkName} {ngIdx : BitVec 64}
    {H : LkHeapMap} {lctxN : List (BitVec 64)} {lh : BitVec 64} {td : LkDecodeTcStateData}
    {Δ : VLCtx} {fvSt : SfFVarStore}
    (hcl : envInd.Closed) (hLkNi : v2TcLkEnvNonIndBound8 lkenvTmp) (hWfH : LkHeapWf H)
    (hNgLe : ngIdx.toNat ≤ 0xFFFFFFFF)
    (hFrL : v2ObsLctxFreshAt pfxNm ngIdx H lctxN) (hNdL : v2ObsLctxNoDup H lctxN)
    (hLctxOk : v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps pfxNm H lctxN lh Δ)
    (hNgOk : v2IndTcEngNgenOk pfxNm tdPfxNm td.ngIdx.toNat)
    (hFvWf : v2TcFVarStoreWf pfxNm tdPfxNm 0 td.ngIdx.toNat fvSt)
    (hFv7 : v2FvStSort7 lps (fun i => (List.replicate lps.length 1).getD i 0) fvSt)
    (hAg : ∀ id tyE, v2ObsLctxFvarTy H lctxN id tyE → ∀ d, fvSt id = some d → d = .cdecl tyE)
    (hCaches : v2TcSemCachesValidB budInd envInd lkenvTmp lps
      (fun i => (List.replicate lps.length 1).getD i 0) pfxNm tdPfxNm 0 td.ngIdx.toNat fvSt H
      (lkDecodeTcToSfCaches td)) :
    let v1 := fun i => (List.replicate lps.length 1).getD i 0
    let fvSt1 := v2IndTcEngS3ExtendFvSt pfxNm H lctxN fvSt
    SfFVarStore.Le fvSt fvSt1 ∧
    (∃ d, fvSt1 (.num pfxNm (2 ^ 32)) = some d) ∧
    (∀ id tyE, v2ObsLctxFvarTy H lctxN id tyE → fvSt1 id = some (.cdecl tyE)) ∧
    v2TcFVarStoreWf pfxNm tdPfxNm 0 td.ngIdx.toNat fvSt1 ∧
    v2FvStSort7 lps v1 fvSt1 ∧
    v2LiveVLCtxMatchesStore fvSt1 H lh Δ.entries.length ∧
    SfCtxCompatCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp lps v1
      fvSt1 Δ ∧
    v2CtxCompatCastB budInd envInd lkenvTmp lps v1 fvSt1 Δ ∧
    v2TcSemCachesValidB budInd envInd lkenvTmp lps v1 pfxNm tdPfxNm 0 td.ngIdx.toNat fvSt1 H
      (lkDecodeTcToSfCaches td) := by
  intro v1 fvSt1
  have hLe : SfFVarStore.Le fvSt fvSt1 := fun id d hd => by
    dsimp only [fvSt1, v2IndTcEngS3ExtendFvSt]; rw [hd]
  have hSent : ∃ d, fvSt1 (.num pfxNm (2 ^ 32)) = some d := by
    dsimp only [fvSt1, v2IndTcEngS3ExtendFvSt]
    cases h0 : fvSt (.num pfxNm (2 ^ 32)) with
    | some d => exact ⟨d, rfl⟩
    | none => exact ⟨.cdecl (.sort .zero), by simp⟩
  have hAgree : ∀ id tyE, v2ObsLctxFvarTy H lctxN id tyE → fvSt1 id = some (.cdecl tyE) := by
    intro id tyE hTy
    dsimp only [fvSt1, v2IndTcEngS3ExtendFvSt]
    cases h0 : fvSt id with
    | some d => exact congrArg some (hAg id tyE hTy d h0)
    | none =>
      have hNe32 : id ≠ .num pfxNm (2 ^ 32) := by
        intro hEq; subst hEq
        obtain ⟨q, dp, np, ip, fp, up, tp, idx, un, bi, hq, hc, hcd, hi, hf, hu, ht⟩ := hTy
        have hlt := hFrL q hq dp np _ (.num pfxNm (2 ^ 32)) hc
          (Or.inl ⟨ip, fp, up, tp, idx, un, tyE, bi, hcd, hi, hf, hu, ht⟩) (2 ^ 32) rfl
        omega
      rw [ite_eq_right hNe32]
      have hEx : ∃ t, v2ObsLctxFvarTy H lctxN id t := ⟨tyE, hTy⟩
      rw [dite_eq_left hEx]
      have hDet : Classical.choose hEx = tyE := by
        obtain ⟨q1, dp1, np1, ip1, fp1, up1, tp1, idx1, un1, bi1, hq1, hc1, hcd1, hi1, hf1, hu1,
          ht1⟩ := Classical.choose_spec hEx
        obtain ⟨q2, dp2, np2, ip2, fp2, up2, tp2, idx2, un2, bi2, hq2, hc2, hcd2, hi2, hf2, hu2,
          ht2⟩ := hTy
        have hqEq : q1 = q2 := hNdL q1 hq1 q2 hq2 dp1 np1 _ dp2 np2 _ id hc1
          (Or.inl ⟨ip1, fp1, up1, tp1, idx1, un1, Classical.choose hEx, bi1, hcd1, hi1, hf1, hu1,
            ht1⟩) hc2 (Or.inl ⟨ip2, fp2, up2, tp2, idx2, un2, tyE, bi2, hcd2, hi2, hf2, hu2, ht2⟩)
        subst hqEq
        obtain ⟨_, hOs, _⟩ := lkTwoZoneCtor_det (fun _ => Or.inr rfl) hc1 hc2
        injection hOs with hdp _; subst hdp
        obtain ⟨_, hOsD, _⟩ := lkTwoZoneCtor_det (fun _ => Or.inr rfl) hcd1 hcd2
        injection hOsD with _ h1'; injection h1' with _ h2'
        injection h2' with _ h3'; injection h3' with htp _; subst htp
        exact liveExprIn_func hWfH ht1 ht2
      exact congrArg (fun t => some (SfFVarDecl.cdecl t)) hDet
  have hNotFrNum : ∀ k : Nat, ¬ lkNameGenFresh pfxNm 0 (.num pfxNm k) := fun k h => by
    have hlt := h.1 k rfl; omega
  have hWf1 : v2TcFVarStoreWf pfxNm tdPfxNm 0 td.ngIdx.toNat fvSt1 := by
    intro id d hd; dsimp only [fvSt1, v2IndTcEngS3ExtendFvSt] at hd
    cases h0 : fvSt id with
    | some d0 => rw [h0] at hd; injection hd with hEq; subst hEq; exact hFvWf id d0 h0
    | none =>
      rw [h0] at hd
      by_cases h32 : id = .num pfxNm (2 ^ 32)
      · subst h32; exact ⟨hNotFrNum (2 ^ 32), hNgOk.2.2 (2 ^ 32)⟩
      · rw [ite_eq_right h32] at hd
        by_cases hEx : ∃ tyE, v2ObsLctxFvarTy H lctxN id tyE
        · rw [dite_eq_left hEx] at hd
          obtain ⟨q, dp, np, ip, fp, up, tp, idx, un, bi, hq, hc, hcd, hi, hf, hu, ht⟩ :=
            Classical.choose_spec hEx
          obtain ⟨dp', np', _, hc', ip', fp', up', tp', _, k, hcd', hf'⟩ := hLctxOk.2.2.2.1 q hq
          obtain ⟨_, hOs, _⟩ := lkTwoZoneCtor_det (fun _ => Or.inr rfl) hc hc'
          injection hOs with hdp _; subst hdp
          obtain ⟨_, hOsD, _⟩ := lkTwoZoneCtor_det (fun _ => Or.inr rfl) hcd hcd'
          injection hOsD with _ h1'; injection h1' with hfp _; subst hfp
          have hIdEq : id = .num pfxNm k := liveNameIn_func hWfH hf hf'
          subst hIdEq; exact ⟨hNotFrNum k, hNgOk.2.2 k⟩
        · rw [dite_eq_right hEx] at hd; cases hd
  have hFv7_1 : v2FvStSort7 lps v1 fvSt1 := by
    refine ⟨fun id tyE hd => ?_, fun id tyE valE hd => ?_⟩
    · dsimp only [fvSt1, v2IndTcEngS3ExtendFvSt] at hd
      cases h0 : fvSt id with
      | some d0 => rw [h0] at hd; injection hd with hEq; subst hEq; exact hFv7.1 id tyE h0
      | none =>
        rw [h0] at hd
        by_cases h32 : id = .num pfxNm (2 ^ 32)
        · rw [ite_eq_left h32] at hd; injection hd with hEq; cases hEq
          simp [v2Sort7Type]
        · rw [ite_eq_right h32] at hd
          by_cases hEx : ∃ t, v2ObsLctxFvarTy H lctxN id t
          · rw [dite_eq_left hEx] at hd; injection hd with hEq; cases hEq
            exact (hLctxOk.2.2.2.2 id (Classical.choose hEx) (Classical.choose_spec hEx)).1
          · rw [dite_eq_right hEx] at hd; cases hd
    · dsimp only [fvSt1, v2IndTcEngS3ExtendFvSt] at hd
      cases h0 : fvSt id with
      | some d0 => rw [h0] at hd; injection hd with hEq; subst hEq; exact hFv7.2 id tyE valE h0
      | none =>
        rw [h0] at hd
        by_cases h32 : id = .num pfxNm (2 ^ 32)
        · rw [ite_eq_left h32] at hd; injection hd with hEq; cases hEq
        · rw [ite_eq_right h32] at hd
          by_cases hEx : ∃ t, v2ObsLctxFvarTy H lctxN id t
          · rw [dite_eq_left hEx] at hd; injection hd with hEq; cases hEq
          · rw [dite_eq_right hEx] at hd; cases hd
  have hMatches : v2LiveVLCtxMatchesStore fvSt1 H lh Δ.entries.length := by
    have go : ∀ {ns : List (BitVec 64)} {p : BitVec 64} {es : List (Option LkName × VLocalDecl)},
        (∀ q ∈ ns, q ∈ lctxN) →
        (∀ entry ∈ es, match entry.2 with | .vlam _ => True | .vlet _ _ => False) →
        LiveLctxChainMemSafe H ns p →
        LiveVLCtxChainWfCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False)
          lkenvTmp lps v1 H p es →
        v2LiveVLCtxMatchesStore fvSt1 H p es.length := by
      intro ns p es hSub hLam hLc hCh; induction es generalizing ns p with
      | nil => exact hCh
      | cons hd tl ih =>
        rcases hd with ⟨fv?, ld⟩
        have hLam0 := hLam (fv?, ld) List.mem_cons_self
        cases ld with
        | vlet _ _ => exact False.elim hLam0
        | vlam ty' =>
          cases hLc with
          | nil =>
            rcases hCh with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hc, _⟩
            exact absurd hc.2.1 (by decide)
          | @cons p dp0 np0 rest0 fid0 _ hc0 _ hrest0 =>
            rcases hCh with ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi, u,
              hc1, hc2, hi, hf, hu, ht, _, _, _, _, _, _, htl⟩
            obtain ⟨_, hOs, _⟩ := lkTwoZoneCtor_det (fun _ => Or.inr rfl) hc0 hc1
            injection hOs with hdp h1; injection h1 with hnp _; subst hdp hnp
            have hTy : v2ObsLctxFvarTy H lctxN fid tyE :=
              ⟨p, dp0, np0, idxp, fidp, unp, typ, idx, un, bi, hSub p List.mem_cons_self,
                hc1, hc2, hi, hf, hu, ht⟩
            exact ⟨dp0, np0, fidp, fid, typ, tyE, hc1, hf, ht,
              Or.inl ⟨idxp, unp, bi, hc2, hAgree fid tyE hTy⟩,
              ih (fun q hq => hSub q (List.mem_cons_of_mem _ hq))
                (fun e he => hLam e (List.mem_cons_of_mem _ he)) hrest0 htl⟩
    exact go (fun _ h => h) hLctxOk.1.2.2.1 hLctxOk.1.1 hLctxOk.2.2.1
  have hNoStruct : v2Obs_noStructProj lkenvTmp := fun nm iv hf =>
    False.elim (hLkNi nm (.inductInfo iv) hf)
  have hCompatB : v2CtxCompatCastB budInd envInd lkenvTmp lps v1 fvSt1 Δ := by
    have hFreshOfNd : ∀ {fid : LkName} {ld : VLocalDecl} {tl : List (Option LkName × VLocalDecl)},
        VLCtx.FVarsNodup ((some fid, ld) :: tl) →
        UnivTcDefEqStructWpBase.vLCtxFreshFVar ⟨tl⟩ fid := fun hnd => hnd.1
    have go : ∀ {ns : List (BitVec 64)} {p : BitVec 64} {es : List (Option LkName × VLocalDecl)},
        (∀ q ∈ ns, q ∈ lctxN) →
        VLCtx.FVarsNodup es →
        (∀ entry ∈ es, match entry.2 with | .vlam _ => True | .vlet _ _ => False) →
        LiveLctxChainMemSafe H ns p →
        LiveVLCtxChainWfCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False)
          lkenvTmp lps v1 H p es →
        v2CtxCompatCastB budInd envInd lkenvTmp lps v1 fvSt1 ⟨es⟩ := by
      intro ns p es hSub hNd hLam hLc hCh; induction es generalizing ns p with
      | nil => exact v2CtxCompatCastB_empty
      | cons hd tl ih =>
        rcases hd with ⟨fv?, ld⟩
        have hLam0 := hLam (fv?, ld) List.mem_cons_self
        cases ld with
        | vlet _ _ => exact False.elim hLam0
        | vlam ty' =>
          cases hLc with
          | nil =>
            rcases hCh with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hc, _⟩
            exact absurd hc.2.1 (by decide)
          | @cons p dp0 np0 rest0 fid0 _ hc0 _ hrest0 =>
            rcases hCh with ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi, u,
              hc1, hc2, hi, hf, hu, ht, hfvEq, hlcE, _, hTrE, hBu, hTySort, htl⟩
            subst hfvEq
            obtain ⟨_, hOs, _⟩ := lkTwoZoneCtor_det (fun _ => Or.inr rfl) hc0 hc1
            injection hOs with hdp h1; injection h1 with hnp _; subst hdp hnp
            have hTy : v2ObsLctxFvarTy H lctxN fid tyE :=
              ⟨p, dp0, np0, idxp, fidp, unp, typ, idx, un, bi, hSub p List.mem_cons_self,
                hc1, hc2, hi, hf, hu, ht⟩
            have hNlE : v2ObsExprNoLet tyE = true := (hLctxOk.2.2.2.2 fid tyE hTy).2.2
            have ih' := ih (fun q hq => hSub q (List.mem_cons_of_mem _ hq)) hNd.2
              (fun e he => hLam e (List.mem_cons_of_mem _ he)) hrest0 htl
            exact v2CtxCompatCastB_pushLam_cdecl hcl hLkNi ih' (hAgree fid tyE hTy) hlcE
              (hFreshOfNd hNd) hTrE
              (v2IndTcEng_trExprS_to_trExprCastB_noLet hNoStruct hNlE hTrE) hBu hTySort
    exact go (fun _ h => h) hLctxOk.1.2.1 hLctxOk.1.2.2.1 hLctxOk.1.1 hLctxOk.2.2.1
  have hCaches1 := v2TcSemCachesValidB_mono (fun _ h => h) hLe hCaches
  exact ⟨hLe, hSent, hAgree, hWf1, hFv7_1, hMatches, hCompatB.1, hCompatB, hCaches1⟩

end

#assert_std3 v2IndTcEngTdOk
#assert_std3 v2IndTcEngTdOkFresh
#assert_std3 v2IndTcEngTdOkFresh_to_tdOk
#assert_std3 v2IndTcEngS3CacheReady
#assert_std3 v2IndTcEngS3LctxOk
#assert_std3 v2IndTcEng_s3LctxOk_nil
#assert_std3 v2IndTcEng_s3TdOkFresh_props
#assert_std3 v2IndTcEng_s3TdOk_props
#assert_std3 v2IndTcEng_gap2_law3_lit_obstruction
#assert_std3 v2IndTcEngS3ExtendFvSt
#assert_std3 v2IndTcEng_s3_fvSt_enter_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngStage3TdOk
