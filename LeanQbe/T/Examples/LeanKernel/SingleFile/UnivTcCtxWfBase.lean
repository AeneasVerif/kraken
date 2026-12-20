/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStep
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeStruct
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `CtxWfCastB` Local-Context Foundation & `SfUnifiedCicMetaWf`
(`SingleFile/UnivTcCtxWfBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) foundation for Wave-E6
`SF-E6-TcBridgeCtxWf`, snapping `SF-E5-MetaInd`'s `CtxWfCastB`-guarded metatheory onto
`SF-E5-TcStrictBridge`'s exact-RC TypeChecker invariants:

1. **Automatic `CtxWfCastB` & `CtxWf13` from `LiveVLCtxChainWfCastB`:**
   - **`liveVLCtxChainWfCastB_to_ctxWfCastB`**: every `VLCtx` `Δ` satisfying
     `LiveVLCtxChainWfCastB` (starting from `.empty` and pushing well-typed binder domains)
     automatically satisfies **`CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx`**!
   - **`liveVLCtxChainWfCastB_to_ctxWf13`**: under `CrMetaBaseWf` (or `CastBTypeTo13Wf` +
     `DefEqsLamInv13`), every such `Δ.toVCtx` ALSO satisfies `CtxWf13 env lps.length Δ.toVCtx`!
   - Automatic `.to_ctxWf` projections from `SfStrictTcInvHAt`, `SfStrictTcInvH`,
     `SfStrictTcInvHLe`, `SfStrictTcOwned`, `SfStrictTcLctxInvH`, `SfAssemblyInvH`, and
     `SfAssemblyInvLp0`!
2. **`CtxWfCastB`-Carrying Strict Invariants (`SfStrictCtxWfInvH*`):**
   - `SfStrictCtxWfInvHAt`, `SfStrictCtxWfInvHAtLe`, `SfStrictCtxWfInvH`, `SfStrictCtxWfInvHLe`,
     `SfStrictCtxWfOwned`, and `SfStrictCtxWfLctxInvH` — carrying `CtxWfCastB` directly on
     `Δ.toVCtx` and proved equivalent (`↔`) to `SF-E5-TcStrictBridge`'s `SfStrictTcInvH*`!
3. **Zero-Unguarded-`Γ` `SfUnifiedCicMetaWf` & Core Projections:**
   - **`SfUnifiedCicMetaWf`**: `CtxWfCastB`-guarded counterpart of `SfUnifiedCicMeta` (replaces
     unguarded `nat_succ_arg_ty` with `CtxWfCastB`-guarded `nat_succ_arg_ty_wf`!), discharged
     directly from BOTH `SfMetaIndWfMetaBundle` AND `SfMetaIndState7` + `CrMetaBaseWf`!
   - Direct `SfUnifiedCicMetaWf` discharges of `lk_lit_type`, `lk_lctx_whnf_fvar` (exact-RC +
     `LkAllStuck`), and `lk_tc_is_bool_true` on `SfStrictCtxWfInvH*` inside `sfFullCompiledTcEnv Ψ`
     (`0` `Γrem`, `0` mocks)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.LinkRec
open LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Spec.Slab (allocCap)
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2 (lkMkStringHdr)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2 (sameRegionsGeom_refl)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors (bytes_get_cell)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
  (lkLitTypeBytes lkFreshAsciiStrObj)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
  (lkHeapTcWf_incAtN lkObjCsSzWf_incAtN)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
  (lkNameMkStrExtSpec lkExprMkConstExtSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps (lkLitTypeLiveSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
  (isTaggedScalar_false_and1 liveCtor_objTag liveCtor_ctorGet liveExpr_objTag_ctor)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
  (lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_inc_step lkTwoZoneExt_unpack_mh)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore (sfu_extFramed)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState
  (liveVLCtxChainWfCastB_to_chainAt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (LkRcInv rcAdd1 rcFull rcSupp)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (allocMapUnion LkHeapMpzBoundWf lkRcInv_inc)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
  (lkExprLC_instantiateLParamsPure lkExprNoProj_instantiateLParamsPure)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
  (lkExprInstantiateLParamsRaw lkLevelToVLevel_substParamsRaw
   lkLevelsToVLevels_map_substParamsRaw lkExpr_instantiateLParamsPure_levelEquiv_raw
   trExprS_levelsValid)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2 (trExprS_bvr_le_entries)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
  (lkExprNoLetProj lkExprNoLetProj_to_noProj)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase (TcDeltaCastMeta)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpBase (SfAssemblyInvLp0)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase (LkAlgRcState rcAddList)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpScope (LkAllStuck)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStep
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCtxWfBase leaked arch imports: {arch.toList}"

private abbrev t1 : List Ty := [i64]
private abbrev t2 : List Ty := [i64, i64]

private theorem headPin_preserve_cw {tc : BitVec 64} {Fr : SfAssemblyFrame} {m m' : Mem 64}
    (hp : ∀ h, Fr.headPin = some h → ∃ R0, (cell64 (tc + 8#64) h ⋆ R0) m)
    (hPres : ∀ h, (∃ R0, (cell64 (tc + 8#64) h ⋆ R0) m) →
      ∃ R0', (cell64 (tc + 8#64) h ⋆ R0') m') :
    ∀ h, Fr.headPin = some h → ∃ R0', (cell64 (tc + 8#64) h ⋆ R0') m' :=
  fun h hh => hPres h (hp h hh)

private theorem rcAdd1_eq_cw (R_loc R_env R : BitVec 64 → Nat) (p : BitVec 64) :
    (fun q => R_loc q + rcFull R_env (rcAdd1 R p) q) =
      rcAdd1 (fun q => R_loc q + rcFull R_env R q) p := by
  funext q; simp only [rcFull, rcAdd1]; by_cases h : q = p <;> simp [h] <;> omega

private theorem lkAlgRcState_incAtN_cw {M : Nat} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {o : BitVec 64} (hSt : LkAlgRcState M H R) (ho : LkLiveObjAtH H o) :
    LkAlgRcState M (H.incAtN o 1) (rcAdd1 R o) := by
  have hle := lkHeapLe_of_incAtN H o 1
  have hwf' : LkHeapWf (H.incAtN o 1) := fun p op hp => by
    unfold LkHeapMap.incAtN at hp; cases hx : H o with
    | none => rw [hx] at hp; exact hSt.1 p op hp
    | some ox =>
      rw [hx] at hp; by_cases hpo : p = o
      · subst hpo; exact hSt.1 p ox hx
      · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp; exact hSt.1 p op hp
  have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.incAtN o 1) q := fun q hq =>
    hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
      let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
  have hnd' : LkHeapNoDanglingH (H.incAtN o 1) := fun p op hp c hc => by
    unfold LkHeapMap.incAtN at hp; cases hx : H o with
    | none => rw [hx] at hp; exact hup c (hSt.2.1 p op hp c hc)
    | some ox =>
      rw [hx] at hp; by_cases hpo : p = o
      · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
        exact hup c (hSt.2.1 p ox hx c hc)
      · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp; exact hup c (hSt.2.1 p op hp c hc)
  have hmpz' : UnivTcWhnfDeepWpBase.LkHeapMpzWf (H.incAtN o 1) := fun p op a s d ls c hp hpay => by
    unfold LkHeapMap.incAtN at hp; cases hx : H o with
    | none => rw [hx] at hp; exact hSt.2.2.2.1 p op a s d ls c hp hpay
    | some ox =>
      rw [hx] at hp; by_cases hpo : p = o
      · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
        exact hSt.2.2.2.1 p ox a s d ls c hx hpay
      · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp
        exact hSt.2.2.2.1 p op a s d ls c hp hpay
  have hmpzB' : LkHeapMpzBoundWf (H.incAtN o 1) := fun p op a s d ls c hp hpay => by
    unfold LkHeapMap.incAtN at hp; cases hx : H o with
    | none => rw [hx] at hp; exact hSt.2.2.2.2.1 p op a s d ls c hp hpay
    | some ox =>
      rw [hx] at hp; by_cases hpo : p = o
      · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
        exact hSt.2.2.2.2.1 p ox a s d ls c hx hpay
      · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp
        exact hSt.2.2.2.2.1 p op a s d ls c hp hpay
  have hRlive' : ∀ p, rcSupp (rcAdd1 R o) p → LkLiveObjAtH (H.incAtN o 1) p := fun p hp => by
    by_cases hpo : p = o
    · subst hpo; exact hup p ho
    · apply hup p (hSt.2.2.2.2.2.2.2 p ?_)
      unfold rcSupp at hp ⊢; unfold rcAdd1 at hp; rw [ite_eq_right hpo] at hp; omega
  exact ⟨hwf', hnd', lkHeapTcWf_incAtN hSt.2.2.1 o 1, hmpz', hmpzB',
    lkObjCsSzWf_incAtN hSt.2.2.2.2.2.1 o 1, lkRcInv_inc hSt.2.2.2.2.2.2.1 o, hRlive'⟩

private theorem vLevel_params_inst_eq_cw {n : Nat} {ls : List VLevel} (hl : ls.length = n) :
    (VLevel.params n).map (VLevel.inst ls) = ls := by
  apply List.ext_getElem (by simp [VLevel.params, hl])
  intro i _ hi2
  simp [VLevel.params, VLevel.inst, List.getD, List.getElem?_eq_getElem hi2]

private theorem lkExprNoLetProj_instantiateLParamsRaw_cw (ps : List LkName) (us : List LkLevel)
    {e : LkExpr} (h : lkExprNoLetProj e) :
    lkExprNoLetProj (lkExprInstantiateLParamsRaw e ps us) := by
  induction e with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => trivial
  | app _ _ ih1 ih2 | lam _ _ _ _ ih1 ih2 | forallE _ _ _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | mdata _ _ ih => exact ih h
  | letE _ _ _ _ _ | proj _ _ _ => exact False.elim h

private theorem trExprS_instantiateLParamsRaw_noLetProj_cw {env : Spec.VEnv} {lkenv : LkEnv}
    {ps lps : List LkName} {us : List LkLevel} {us' : List VLevel}
    (hlen : us.length = ps.length) (hus : lkLevelsToVLevels lps us = some us') :
    ∀ {e : LkExpr} {e' : VExpr}, lkExprNoLetProj e →
      TrExprS env lkenv ps .empty e e' →
      TrExprS env lkenv lps .empty (lkExprInstantiateLParamsRaw e ps us) (e'.instL us') := by
  have haux : ∀ (Δ0 : VLCtx) (e : LkExpr) (e' : VExpr), lkExprNoLetProj e → Δ0.NoFVars →
      TrExprS env lkenv ps Δ0 e e' →
      TrExprS env lkenv lps
        ⟨Δ0.entries.map fun p =>
          match p.2 with
          | .vlam ty => (p.1, .vlam (ty.instL us'))
          | .vlet ty val => (p.1, .vlet (ty.instL us') (val.instL us'))⟩
        (lkExprInstantiateLParamsRaw e ps us) (e'.instL us') := by
    intro Δ0 e e' hnp hnf htr
    induction htr with
    | @bvar Δ1 i x' hlu =>
      apply TrExprS.bvar
      have hbv : ∀ (es : List (Option LkName × VLocalDecl)) (j : Nat) (r : VExpr),
          vLCtxLookupBVar es j = some r →
          vLCtxLookupBVar (es.map fun p =>
            match p.2 with
            | .vlam ty => (p.1, .vlam (ty.instL us'))
            | .vlet ty val => (p.1, .vlet (ty.instL us') (val.instL us'))) j =
            some (r.instL us') := fun es => by
        induction es with
        | nil => intro _ _ h; cases h
        | cons entry rest ih =>
          intro j r hv; rcases entry with ⟨_, d⟩; cases d with
          | vlam _ =>
            cases j with
            | zero => simp [vLCtxLookupBVar] at hv; subst hv; rfl
            | succ k =>
              simp only [vLCtxLookupBVar, Option.map_eq_some_iff] at hv
              obtain ⟨r0, hr0, rfl⟩ := hv
              simp [vLCtxLookupBVar, ih k r0 hr0, VExpr.instL_liftN]
          | vlet _ _ =>
            cases j with
            | zero => simp [vLCtxLookupBVar] at hv; subst hv; rfl
            | succ k => exact ih k r hv
      exact hbv Δ1.entries i x' hlu
    | @fvar Δ1 id _ hlu =>
      rw [VLCtx.lookupFVar, vLCtxLookupFVar_none_of_noFVars hnf] at hlu; cases hlu
    | sort hu => exact .sort (lkLevelToVLevel_substParamsRaw hlen hus hu)
    | const hlv => exact .const (lkLevelsToVLevels_map_substParamsRaw hlen hus hlv)
    | app _ _ ihf iha => exact .app (ihf hnp.1 hnf) (iha hnp.2 hnf)
    | lam _ _ iht ihb =>
      exact .lam (iht hnp.1 hnf)
        (ihb hnp.2 fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnf y))
    | forallE _ _ iht ihb =>
      exact .forallE (iht hnp.1 hnf)
        (ihb hnp.2 fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnf y))
    | lit =>
      rename_i l
      have hnl : ∀ m : Nat, (trNatLit m).instL us' = trNatLit m := fun m => by
        induction m with | zero => rfl | succ _ ih => simp [trNatLit, vNatSucc, VExpr.instL, ih]
      have hll : (trLit l).instL us' = trLit l := by
        cases l with
        | natVal m => exact hnl m
        | strVal bs =>
          unfold trLit trStrLit; simp only [VExpr.instL, List.map_nil]; congr 1
          generalize lkUtf8CodePoints bs = cps
          induction cps with
          | nil => rfl
          | cons _ _ ih => simp [VExpr.instL, VLevel.inst, hnl, ih]
      rw [hll]; exact .lit
    | mdata _ ih => exact .mdata (ih hnp hnf)
    | letE _ _ _ _ _ | proj _ _ _ => exact False.elim hnp
  intro e e' hnp htr
  simpa [VLCtx.empty] using haux .empty e e' hnp (fun _ h => nomatch h) htr

private theorem liveStr_eqU64Le_cw {rt : BitVec 64} {H : LkHeapMap} {s len w0 w1 : BitVec 64}
    {bs : List UInt8} {m : Mem 64} {Q : Post [i32]} (hinv : LkLiveHeapInv rt H m)
    (hs : LiveStrIn H s bs) (hlen : len.toNat + 1 < 2 ^ 64)
    (hQ : ∀ r : BitVec 32, (r ≠ 0#32 → lkBytesMatchU64Le bs len.toNat w0 w1) → Q (r, ()) m) :
    lkCps lkStrEqU64LeSpec (s, len, w0, w1, ()) Q m := by
  obtain ⟨hlt, F, hm⟩ := liveStrIn_to_lkStringMemAt hinv hs
  dsimp only [lkCps, lkStrEqU64LeSpec]
  refine ⟨BitVec.ofNat 64 (bs.length + 1), _, by fperm hm, ?_⟩; dsimp only
  by_cases hsz : BitVec.ofNat 64 (bs.length + 1) ≠ len + 1#64
  · rw [ite_eq_left hsz]; exact hQ 0#32 (fun h => absurd rfl h)
  · rw [ite_eq_right hsz]
    have hblen : bs.length = len.toNat := by
      have heq := Decidable.of_not_not hsz; have htn := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, BitVec.toNat_add,
        show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hlen] at htn; omega
    suffices ∀ (i rem : Nat) (hir : i + rem = len.toNat),
        (∀ j (hj : j < i),
          (bs[j]'(by omega)).toBitVec.setWidth 32 = lkU64LeWant (BitVec.ofNat 64 j) w0 w1) →
        lkStrEqU64LeLoop s len w0 w1 i rem Q m from
      this 0 len.toNat (Nat.zero_add _) (fun _ hj => absurd hj (Nat.not_lt_zero _))
    intro i rem; induction rem generalizing i with
    | zero =>
      intro hir hprev; exact hQ 1#32 (fun _ => ⟨hblen, fun j hj => hprev j (by omega)⟩)
    | succ r ih =>
      intro hir hprev; dsimp only [lkStrEqU64LeLoop]
      have hiB : i < bs.length := by omega
      obtain ⟨Rb, hbi⟩ := bytes_get_cell hiB (by omega) (by fperm hm : (bytes (s + 32#64) bs ⋆ _) m)
      refine ⟨(bs[i]'hiB).toBitVec, Rb, hbi, ?_⟩; dsimp only
      by_cases hb : (bs[i]'hiB).toBitVec.setWidth 32 ≠ lkU64LeWant (BitVec.ofNat 64 i) w0 w1
      · rw [ite_eq_left hb]; exact hQ 0#32 (fun h => absurd rfl h)
      · rw [ite_eq_right hb]
        refine ih (i + 1) (by omega) fun j hj => ?_
        by_cases hji : j < i
        · exact hprev j hji
        · have heq : j = i := by omega
          subst heq; exact Decidable.of_not_not hb

private theorem liveName_isStr1_cw {rt : BitVec 64} {H : LkHeapMap} {nm len w0 : BitVec 64}
    {n : LkName} {m : Mem 64} {Q : Post [i32]} (hinv : LkLiveHeapInv rt H m)
    (hn : LiveNameIn H nm n) (hlen : len.toNat + 1 < 2 ^ 64)
    (hQ : ∀ r : BitVec 32,
      (r ≠ 0#32 → ∃ bs, n = .str .anonymous bs ∧ lkBytesMatchU64Le bs len.toNat w0 0#64) →
      Q (r, ()) m) :
    lkCps lkNameIsStr1Spec (nm, len, w0, ()) Q m := by
  dsimp only [lkCps, lkNameIsStr1Spec]
  cases n with
  | anonymous => rw [hn, ite_eq_left (by decide)]; exact hQ 0#32 (fun h => absurd rfl h)
  | num _ _ =>
    rcases hn with ⟨_, _, hc, _, _⟩
    rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hc.2.1]; decide)]
    exact liveCtor_objTag hinv hc (by decide)
      (by dsimp only; rw [ite_eq_left (by decide)]; exact hQ 0#32 (fun h => absurd rfl h))
  | str pre bs =>
    rcases hn with ⟨pp, sp, hc, hpre, hs⟩
    rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hc.2.1]; decide)]
    refine liveCtor_objTag hinv hc (by decide) (by
      dsimp only; rw [ite_eq_right (by decide)]
      refine liveCtor_ctorGet hinv hc (i := 0) (v := pp) (by simp) (by decide) rfl ?_; dsimp only
      cases pre with
      | anonymous =>
        rw [hpre, ite_eq_right (by decide)]
        refine liveCtor_ctorGet hinv hc (i := 1) (v := sp) (by simp) (by decide) rfl ?_
        exact liveStr_eqU64Le_cw hinv hs hlen fun r hr =>
          hQ r fun hr0 => ⟨bs, rfl, hr hr0⟩
      | str _ _ =>
        rcases hpre with ⟨_, _, hpc, _, _⟩
        rw [ite_eq_left (isTaggedScalar_false_and1 hpc.2.1)]; exact hQ 0#32 (fun h => absurd rfl h)
      | num _ _ =>
        rcases hpre with ⟨_, _, hpc, _, _⟩
        rw [ite_eq_left (isTaggedScalar_false_and1 hpc.2.1)]; exact hQ 0#32 (fun h => absurd rfl h))

public section

/-! ## 1. Automatic `CtxWfCastB` & `CtxWf13` from `LiveVLCtxChainWfCastB` -/

/-- Structural list induction: every linked-list local-context chain satisfying
`LiveVLCtxChainWfCastB` automatically yields `CtxWfCastB` on `vLCtxToVCtx es`! -/
theorem liveVLCtxChainWfCastB_to_ctxWfCastB_aux {InBound bud env oc lkenv lps v H} :
    ∀ {p : BitVec 64} {es : List (Option LkName × VLocalDecl)},
      LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H p es →
      CtxWfCastB InBound bud env oc lps.length v (vLCtxToVCtx es) := by
  intro p es; induction es generalizing p with
  | nil => intro _; exact .nil
  | cons entry rest ih =>
    rcases entry with ⟨_, d⟩; cases d with
    | vlam ty =>
      intro h
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        hBu, htyS, hr⟩
      exact .cons (ih hr) hBu htyS
    | vlet ty val =>
      intro h
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, hr⟩
      exact ih hr

/-- **Core Bridge (`liveVLCtxChainWfCastB_to_ctxWfCastB`):** every `VLCtx` `Δ` satisfying
`LiveVLCtxChainWfCastB` (starting from `.empty` and pushing well-typed binder domains)
automatically satisfies `CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx`! -/
theorem liveVLCtxChainWfCastB_to_ctxWfCastB {InBound bud env oc lkenv lps v H p}
    {Δ : VLCtx} (hch : LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H p Δ.entries) :
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx :=
  liveVLCtxChainWfCastB_to_ctxWfCastB_aux hch

/-- Every `CtxWfCastB` context embeds directly into 13-rule `CtxWf13` under `CastBTypeTo13Wf`! -/
theorem ctxWfCastB_to_ctxWf13_of_castB {InBound bud env oc U v}
    (h13Wf : CastBTypeTo13Wf InBound bud env oc v) :
    ∀ {Γ : List VExpr}, CtxWfCastB InBound bud env oc U v Γ → CtxWf13 env U Γ
  | [], .nil => .nil
  | _ :: _, .cons hWf hBu hA => .cons (ctxWfCastB_to_ctxWf13_of_castB h13Wf hWf) (h13Wf hWf hBu hA)

/-- Every `VLCtx` `Δ` satisfying `LiveVLCtxChainWfCastB` also satisfies 13-rule `CtxWf13` under
`CastBTypeTo13Wf`! -/
theorem liveVLCtxChainWfCastB_to_ctxWf13 {InBound bud env oc lkenv lps v H p}
    {Δ : VLCtx} (h13Wf : CastBTypeTo13Wf InBound bud env oc v)
    (hch : LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H p Δ.entries) :
    CtxWf13 env lps.length Δ.toVCtx :=
  ctxWfCastB_to_ctxWf13_of_castB h13Wf (liveVLCtxChainWfCastB_to_ctxWfCastB hch)

/-- Every `VLCtx` `Δ` satisfying `LiveVLCtxChainWfCastB` (`oc := False`) satisfies 13-rule
`CtxWf13` directly from `CrMetaBaseWf`! -/
theorem liveVLCtxChainWfCastB_to_ctxWf13_cr {InBound bud env lkenv lps v H p}
    {Δ : VLCtx} (C : CrMetaBaseWf InBound bud env v)
    (hch : LiveVLCtxChainWfCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv lps v H p
      Δ.entries) :
    CtxWf13 env lps.length Δ.toVCtx :=
  C.ctxWfCastB_to_ctxWf13 (liveVLCtxChainWfCastB_to_ctxWfCastB hch)

theorem SfStrictTcBodyAt.to_ctxWf {InBound bud env oc lkenv v okV cfg Ψ fvSt H R A F Δ lps k m}
    (h : SfStrictTcBodyAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H R A F Δ lps k m) :
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hch, _, _, _, _⟩
  exact liveVLCtxChainWfCastB_to_ctxWfCastB hch

theorem SfStrictTcBodyAtLe.to_ctxWf {InBound bud env oc lkenv v okV cfg Ψ fvSt H R A F Δ lps k m}
    (h : SfStrictTcBodyAtLe (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H R A F Δ lps k m) :
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hch, _, _, _, _⟩
  exact liveVLCtxChainWfCastB_to_ctxWfCastB hch

theorem SfStrictTcInvHAt.to_ctxWf {InBound bud env oc lkenv v okV cfg Ψ fvSt H R Fr Δ lps k m}
    (h : SfStrictTcInvHAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H R Fr Δ lps k m) :
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx :=
  SfStrictTcBodyAt.to_ctxWf h.1

theorem SfStrictTcInvHAtLe.to_ctxWf {InBound bud env oc lkenv v okV cfg Ψ fvSt H R Fr Δ lps k m}
    (h : SfStrictTcInvHAtLe (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H R Fr Δ lps k m) :
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx :=
  SfStrictTcBodyAtLe.to_ctxWf h.1

theorem SfStrictTcInvH.to_ctxWf {InBound bud env oc lkenv v okV cfg Ψ H Fr Δ lps k m}
    (h : SfStrictTcInvH (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ H Fr Δ lps k m) :
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx :=
  let ⟨_, _, hat⟩ := h; SfStrictTcInvHAt.to_ctxWf hat

theorem SfStrictTcInvHLe.to_ctxWf {InBound bud env oc lkenv v okV cfg Ψ H Fr Δ lps k m}
    (h : SfStrictTcInvHLe (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ H Fr Δ lps k m) :
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx :=
  let ⟨_, _, hat⟩ := h; SfStrictTcInvHAtLe.to_ctxWf hat

theorem SfStrictTcOwned.to_ctxWf {InBound bud env oc lkenv v okV cfg Ψ H Fr Δ lps k owned m}
    (h : SfStrictTcOwned (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ H Fr Δ lps k owned m) :
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx :=
  let ⟨_, _, hat⟩ := h; SfStrictTcInvHAt.to_ctxWf hat

theorem SfStrictTcLctxInvH.to_ctxWf {InBound bud env oc lkenv v okV cfg Ψ fvSt ng H R Fr Δ lps k m}
    (h : SfStrictTcLctxInvH (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng H R Fr Δ lps k m) :
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx :=
  SfStrictTcInvHAt.to_ctxWf h.to_strictAt

theorem SfAssemblyInvH.to_ctxWf {InBound bud env oc lkenv v okV cfg Ψ H Fr Δ lps k m}
    (h : SfAssemblyInvH (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ H Fr Δ lps k m) :
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx := by
  rcases h with ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hch, _, _, _, _,
    _⟩, _, _⟩
  exact liveVLCtxChainWfCastB_to_ctxWfCastB hch

theorem SfAssemblyInvLp0.to_ctxWf {InBound bud env oc lkenv v okV cfg Ψ H Fr Δ lps k m}
    (h : SfAssemblyInvLp0 (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ H Fr Δ lps k m) :
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx := by
  rcases h with ⟨lp, R, hm0, hSwap⟩
  obtain ⟨mc0, mR, _, hd0, hc0, hR⟩ := sep_iff.mp hm0
  have hc0Eq : mc0 = (scalarToBytes i64 0#64).At (cfg.base.tc + 40#64) := hc0.symm
  have hd1 : ((scalarToBytes i64 lp).At (cfg.base.tc + 40#64)).inter mR = ∅ := by
    apply Std.ExtHashMap.ext_getElem?; intro q; rw [getElem?_empty]
    cases hq : (((scalarToBytes i64 lp).At (cfg.base.tc + 40#64)).inter mR)[q]? with
    | none => rfl
    | some _ =>
      have hmi : q ∈ ((scalarToBytes i64 lp).At (cfg.base.tc + 40#64)).inter mR :=
        Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hq]; rfl)
      rw [inter_eq, mem_inter_iff] at hmi
      have hq0 : q ∈ mc0 := by
        rw [hc0Eq, mem_At_iff, scalarToBytes_length i64 0#64]
        rw [mem_At_iff, scalarToBytes_length i64 lp] at hmi; exact hmi.1
      have hbad : q ∈ mc0.inter mR := by rw [inter_eq, mem_inter_iff]; exact ⟨hq0, hmi.2⟩
      rw [hd0] at hbad; exact absurd hbad (by simp)
  have hm1 : (cell64 (cfg.base.tc + 40#64) lp ⋆ R)
      (((scalarToBytes i64 lp).At (cfg.base.tc + 40#64)).union mR) :=
    sep_iff.mpr ⟨(scalarToBytes i64 lp).At (cfg.base.tc + 40#64), mR, rfl, hd1, rfl, hR⟩
  exact SfAssemblyInvH.to_ctxWf (hSwap _ hm1)

/-! ## 2. `CtxWfCastB`-Carrying Strict Invariants (`SfStrictCtxWfInvH*`) -/

/-- Exact `R`-indexed strict TypeChecker invariant carrying `CtxWfCastB` directly on `Δ.toVCtx`. -/
@[expose] def SfStrictCtxWfInvHAt {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (Fr : SfAssemblyFrame)
    (Δ : VLCtx) (lps : List LkName) (k : Nat) (m : Mem 64) : Prop :=
  SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m ∧
  CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx

/-- Inclusive-MPZ (`≤ lkMaxMpzLimbs`) `R`-indexed `CtxWfCastB` strict invariant. -/
@[expose] def SfStrictCtxWfInvHAtLe {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (Fr : SfAssemblyFrame)
    (Δ : VLCtx) (lps : List LkName) (k : Nat) (m : Mem 64) : Prop :=
  SfStrictTcInvHAtLe cfg Ψ fvSt H R Fr Δ lps k m ∧
  CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx

/-- **Wave-E6 `CtxWfCastB`-Carrying Strict TypeChecker Invariant (`SfStrictCtxWfInvH`):**
bundles `SF-E5-TcStrictBridge`'s exact-RC `SfStrictTcInvH` with `CtxWfCastB` directly on
`Δ.toVCtx` (automatic via `liveVLCtxChainWfCastB_to_ctxWfCastB`!). -/
@[expose] def SfStrictCtxWfInvH {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (H : LkHeapMap) (Fr : SfAssemblyFrame) (Δ : VLCtx) (lps : List LkName)
    (k : Nat) (m : Mem 64) : Prop :=
  SfStrictTcInvH cfg Ψ H Fr Δ lps k m ∧
  CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx

/-- Inclusive-MPZ (`≤ lkMaxMpzLimbs`) existential-`R` `CtxWfCastB` strict invariant. -/
@[expose] def SfStrictCtxWfInvHLe {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (H : LkHeapMap) (Fr : SfAssemblyFrame) (Δ : VLCtx) (lps : List LkName)
    (k : Nat) (m : Mem 64) : Prop :=
  SfStrictTcInvHLe cfg Ψ H Fr Δ lps k m ∧
  CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx

/-- Caller-owned-root `CtxWfCastB` strict invariant (`SfStrictCtxWfOwned`). -/
@[expose] def SfStrictCtxWfOwned {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (H : LkHeapMap) (Fr : SfAssemblyFrame) (Δ : VLCtx) (lps : List LkName)
    (k : Nat) (owned : List (BitVec 64)) (m : Mem 64) : Prop :=
  SfStrictTcOwned cfg Ψ H Fr Δ lps k owned m ∧
  CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx

/-- `LocalCtx`-enriched `CtxWfCastB` strict invariant (`SfStrictCtxWfLctxInvH`). -/
@[expose] def SfStrictCtxWfLctxInvH {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (fvSt : SfFVarStore) (ng : LkNameGenModel) (H : LkHeapMap) (R : BitVec 64 → Nat)
    (Fr : SfAssemblyFrame) (Δ : VLCtx) (lps : List LkName) (k : Nat) (m : Mem 64) : Prop :=
  SfStrictTcLctxInvH cfg Ψ fvSt ng H R Fr Δ lps k m ∧
  CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx

theorem SfStrictCtxWfInvHAt.of_strict {InBound bud env oc lkenv v okV cfg Ψ fvSt H R Fr Δ lps k m}
    (h : SfStrictTcInvHAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H R Fr Δ lps k m) :
    SfStrictCtxWfInvHAt cfg Ψ fvSt H R Fr Δ lps k m :=
  ⟨h, SfStrictTcInvHAt.to_ctxWf h⟩

theorem SfStrictCtxWfInvHAt.to_strict {InBound bud env oc lkenv v okV cfg Ψ fvSt H R Fr Δ lps k m}
    (h : SfStrictCtxWfInvHAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H R Fr Δ lps k m) :
    SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m := h.1

theorem SfStrictCtxWfInvHAt.to_ctxWf {InBound bud env oc lkenv v okV cfg Ψ fvSt H R Fr Δ lps k m}
    (h : SfStrictCtxWfInvHAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H R Fr Δ lps k m) :
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx := h.2

theorem SfStrictCtxWfInvHAt.to_invH {InBound bud env oc lkenv v okV cfg Ψ fvSt H R Fr Δ lps k m}
    (h : SfStrictCtxWfInvHAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H R Fr Δ lps k m) :
    SfStrictCtxWfInvH cfg Ψ H Fr Δ lps k m :=
  ⟨h.1.to_invH, h.2⟩

theorem SfStrictCtxWfInvH.of_strict {InBound bud env oc lkenv v okV cfg Ψ H Fr Δ lps k m}
    (h : SfStrictTcInvH (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ H Fr Δ lps k m) :
    SfStrictCtxWfInvH cfg Ψ H Fr Δ lps k m :=
  ⟨h, SfStrictTcInvH.to_ctxWf h⟩

theorem SfStrictCtxWfInvH.to_strict {InBound bud env oc lkenv v okV cfg Ψ H Fr Δ lps k m}
    (h : SfStrictCtxWfInvH (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ H Fr Δ lps k m) :
    SfStrictTcInvH cfg Ψ H Fr Δ lps k m := h.1

theorem SfStrictCtxWfInvH.to_ctxWf {InBound bud env oc lkenv v okV cfg Ψ H Fr Δ lps k m}
    (h : SfStrictCtxWfInvH (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ H Fr Δ lps k m) :
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx := h.2

theorem SfStrictCtxWfInvH.to_ctxWf13 {InBound bud env oc lkenv v okV cfg Ψ H Fr Δ lps k m}
    (h13Wf : CastBTypeTo13Wf InBound bud env oc v)
    (h : SfStrictCtxWfInvH (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ H Fr Δ lps k m) :
    CtxWf13 env lps.length Δ.toVCtx :=
  ctxWfCastB_to_ctxWf13_of_castB h13Wf h.2

theorem sfStrictCtxWfInvH_iff_strict {InBound bud env oc lkenv v okV cfg Ψ H Fr Δ lps k m} :
    SfStrictCtxWfInvH (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ H Fr Δ lps k m ↔
    SfStrictTcInvH cfg Ψ H Fr Δ lps k m :=
  ⟨fun h => h.1, fun h => ⟨h, SfStrictTcInvH.to_ctxWf h⟩⟩

theorem SfStrictCtxWfInvHLe.of_strict {InBound bud env oc lkenv v okV cfg Ψ H Fr Δ lps k m}
    (h : SfStrictTcInvHLe (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ H Fr Δ lps k m) :
    SfStrictCtxWfInvHLe cfg Ψ H Fr Δ lps k m :=
  ⟨h, SfStrictTcInvHLe.to_ctxWf h⟩

theorem SfStrictCtxWfOwned.of_strict {InBound bud env oc lkenv v okV cfg Ψ H Fr Δ lps k owned m}
    (h : SfStrictTcOwned (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ H Fr Δ lps k owned m) :
    SfStrictCtxWfOwned cfg Ψ H Fr Δ lps k owned m :=
  ⟨h, SfStrictTcOwned.to_ctxWf h⟩

theorem SfStrictCtxWfLctxInvH.of_strict {InBound bud env oc lkenv v okV cfg Ψ fvSt ng H R Fr Δ lps
    k m}
    (h : SfStrictTcLctxInvH (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng H R Fr Δ lps k m) :
    SfStrictCtxWfLctxInvH cfg Ψ fvSt ng H R Fr Δ lps k m :=
  ⟨h, SfStrictTcLctxInvH.to_ctxWf h⟩

theorem SfStrictCtxWfLctxInvH.to_ctxWfAt {InBound bud env oc lkenv v okV cfg Ψ fvSt ng H R Fr Δ lps
    k m}
    (h : SfStrictCtxWfLctxInvH (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng H R Fr Δ lps k m) :
    SfStrictCtxWfInvHAt cfg Ψ fvSt H R Fr Δ lps k m :=
  ⟨h.1.to_strictAt, h.2⟩

theorem SfStrictCtxWfLctxInvH.to_ctxWfInvH {InBound bud env oc lkenv v okV cfg Ψ fvSt ng H R Fr Δ
    lps k m}
    (h : SfStrictCtxWfLctxInvH (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng H R Fr Δ lps k m) :
    SfStrictCtxWfInvH cfg Ψ H Fr Δ lps k m :=
  ⟨h.1.to_strict, h.2⟩

/-! ## 3. `CtxWfCastB`-Guarded `SfUnifiedCicMetaWf` & `SfMetaIndCore`/`State7` Projections -/

/-- Direct `TcEnvMetaCastB` from `env.Closed`, `curIdx_lt`, and defeq inversions (works directly
for BOTH `WFStd3CastB` AND `WFStd3CastB7`!). -/
theorem tcEnvMetaCastB_of_closed_exact {InBound : Nat → Prop} {bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {denE : BitVec 64 → LkExpr → Prop}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hpi : DefEqsPiInvCastB InBound bud env oc)
    (happ : DefEqsAppInvCastB InBound bud env oc)
    (hconst : DefEqsConstInvB bud env) :
    TcEnvMetaCastB InBound bud env oc lkenv denE where
  closed := hcl
  embed_isDefEqB := fun h => isDefEqB_to_castB h
  defeq_cast := fun hd ht => .defeq_cast hd ht
  ctx_conv := fun hcc h => isDefEqCastB_ctxConv hcc h
  pi_inv := fun h => isDefEqCastB_pi_inv hcl hpi hcur h
  pi_inv_cod := fun h => isDefEqCastB_pi_inv_cod hcl hpi hcur h
  app_inv := fun h => isDefEqCastB_app_inv hcl happ hcur h
  tr_defeq_noProj := fun _ hnp h1 h2 ht => by rw [← trExprS_eq_of_noProj hnp h1 h2]; exact ht
  tr_defeq := fun _ hΔ h1 h2 hcoh ht =>
    trExprS_castB_coherent hcl hpi happ hconst hcur hΔ h1 h2 hcoh ht
  tr_proj_prop := fun h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 heTy ht1 ht2 h1 h2 =>
    .proj_coherence_prop h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 heTy ht1 ht2
      h1 h2
  tr_proj_sort := fun h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 hB1 hB2 heTy h1 h2 =>
    proj_coherence_sort_of_hasType hcl happ hconst hcur
      h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 hB1 hB2 heTy h1 h2
  tr_proj_eqTy := fun h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 hBs heTy hTy h1 h2 =>
    proj_coherence_of_hasType hcl happ hconst hcur
      h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 hBs heTy hTy h1 h2

/-- Direct `TcCastMeta` from ANY `SfMetaIndCore` + `curIdx_lt` (covers BOTH `SfMetaIndState`
AND `SfMetaIndState7`!). -/
theorem sfMetaIndCore_to_castMeta {InBound Hsem budSub bud env oc lkenv Msem}
    (S : SfMetaIndCore InBound Hsem budSub bud env oc lkenv Msem)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf) :
    TcCastMeta InBound bud env oc lkenv :=
  ⟨S.hIB, tcEnvMetaCastB_of_closed_exact S.hCl hcur S.hPi S.hApp S.hConst,
   hcur, fun h => isDefEqCastB_sort_inv S.hSort h⟩

/-- Direct `TcCastMeta InBound8` from ANY `SfMetaIndState7` (`0` Church-Rosser!). -/
theorem sfMetaIndState7_to_castMeta {budSub bud env oc lkenv Msem}
    (S : SfMetaIndState7 budSub bud env oc lkenv Msem) :
    TcCastMeta InBound8 bud env oc lkenv :=
  sfMetaIndCore_to_castMeta S.toSfMetaIndCore (@S.wf7.curIdx_lt)

/-- **`CtxWfCastB`-Guarded Unified CIC Metatheory (`SfUnifiedCicMetaWf`):**
Exact mirror of `SfUnifiedCicMeta` replacing unguarded `nat_succ_arg_ty` with `CtxWfCastB`-guarded
`nat_succ_arg_ty_wf` — **ZERO** unguarded-`Γ` dependencies! -/
structure SfUnifiedCicMetaWf (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) : Prop where
  castMeta : TcCastMeta InBound bud env oc lkenv
  trEnv : TrEnv' lkenv env
  defEqs_const_inv : DefEqsConstInvB bud env
  safe_defns : ∀ nm dv, lkenv.findDefn? nm = some dv → dv.safety = .safeDef
  nat_const_of_lit : ∀ {U v Γ n A},
    HasTypeCastB InBound bud env oc U v Γ (trNatLit n) A → env.constants vNameNat ≠ none
  nat_const_of_succ : ∀ {U v Γ a A},
    HasTypeCastB InBound bud env oc U v Γ (.app vNatSucc a) A → env.constants vNameNat ≠ none
  nat_lit_ty : env.constants vNameNat ≠ none →
    ∀ n v, HasTypeCastB InBound bud env oc 0 v [] (trNatLit n) (.const vNameNat [])
  str_lit_ty : env.constants vNameString ≠ none →
    ∀ bs v, HasTypeCastB InBound bud env oc 0 v [] (trStrLit bs) (.const vNameString [])
  nat_type : env.constants vNameNat ≠ none →
    ∀ v, ∃ u, InBound (u.eval v) ∧
      HasTypeCastB InBound bud env oc 0 v [] (.const vNameNat []) (.sort u)
  str_type : env.constants vNameString ≠ none →
    ∀ v, ∃ u, InBound (u.eval v) ∧
      HasTypeCastB InBound bud env oc 0 v [] (.const vNameString []) (.sort u)
  nat_succ_ty : env.constants vNameNat ≠ none →
    ∀ v, HasTypeCastB InBound bud env oc 0 v [] vNatSucc
      (.forallE (.const vNameNat []) (.const vNameNat []))
  nat_succ_arg_ty_wf : ∀ {U v Γ a A},
    CtxWfCastB InBound bud env oc U v Γ →
    HasTypeCastB InBound bud env oc U v Γ (.app vNatSucc a) A →
    HasTypeCastB InBound bud env oc U v Γ a (.const vNameNat [])
  bool_true_no_us : ∀ {U v Γ us' A},
    HasTypeCastB InBound bud env oc U v Γ (.const vNameBoolTrue us') A → us' = []
  delta_defn_castB : ∀ {lps v nm dv us us' A},
    lkenv.find? nm = some (.defnInfo dv) →
    us.length = dv.toConstantVal.levelParams.length →
    lkLevelsToVLevels lps us = some us' →
    HasTypeCastB InBound bud env oc lps.length v [] (.const (lkNameToVName nm) us') A →
    ∃ r', lkExprLC (dv.value.instantiateLParamsPure dv.toConstantVal.levelParams us) ∧
      (∀ Δ, TrExprCohSub InBound bud env oc lkenv lps v Δ
        (dv.value.instantiateLParamsPure dv.toConstantVal.levelParams us)) ∧
      TrExprS env lkenv lps .empty
        (dv.value.instantiateLParamsPure dv.toConstantVal.levelParams us) r' ∧
      IsDefEqCastB InBound bud env oc lps.length v [] (.const (lkNameToVName nm) us') r' A

/-- Direct `TcCastMeta` projection from `SfMetaIndWfMetaBundle`. -/
theorem SfMetaIndWfMetaBundle.to_castMeta {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundle InBound budSub bud env lkenv v Hsem Msem) :
    TcCastMeta InBound bud env (fun _ _ _ _ _ _ => False) lkenv :=
  ⟨B.hIB, tcEnvMetaCastB_of_wfStd3CastB_exact B.htrEnv.wf_cast B.hPi B.hApp B.hConst,
   @B.htrEnv.wf_cast.curIdx_lt, fun h => isDefEqCastB_sort_inv B.hSort h⟩

/-- Direct `TcDeltaCastMeta` projection from `SfMetaIndWfMetaBundle` (`0` Church-Rosser!). -/
theorem SfMetaIndWfMetaBundle.to_deltaMeta {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundle InBound budSub bud env lkenv v Hsem Msem) :
    TcDeltaCastMeta InBound bud env (fun _ _ _ _ _ _ => False) lkenv :=
  tcDeltaCastMeta_of_noMultiFieldStruct_exact B.hIB B.htrEnv.wf_cast B.hPi B.hApp B.hConst
    B.hSort B.hnm

/-- Direct `SfUnifiedCicMetaWf` projection from `SfMetaIndWfMetaBundle` (**ZERO** unguarded
`hSuccArg`!). -/
theorem SfMetaIndWfMetaBundle.to_cicMetaWf {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundle InBound budSub bud env lkenv v Hsem Msem) :
    SfUnifiedCicMetaWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv :=
  let hwf := B.htrEnv.wf_cast
  let hmE := SfMetaIndWfMetaBundle.to_castMeta B
  { castMeta := hmE
  , trEnv := B.hTrEnv'
  , defEqs_const_inv := B.hConst
  , safe_defns := B.hSafe
  , nat_const_of_lit := fun h =>
      nat_const_of_lit_of_stdNat hwf.closed B.hApp B.hConst (@hwf.curIdx_lt) B.hLit.1 h
  , nat_const_of_succ := fun h =>
      nat_const_of_succ_of_stdNat hwf.closed B.hApp B.hConst (@hwf.curIdx_lt) B.hLit.1 h
  , nat_lit_ty := fun hne n v0 => nat_lit_ty_of_stdNat B.hLit.1 hne n v0
  , str_lit_ty := fun hne bs v0 => str_lit_ty_of_stdString B.hLit.2.1 hne bs v0
  , nat_type := fun hne v0 => nat_type_of_stdNat B.hIB B.hLit.1 hne v0
  , str_type := fun hne v0 => str_type_of_stdString B.hIB B.hLit.2.1 hne v0
  , nat_succ_ty := fun hne v0 => nat_succ_ty_of_stdNat B.hLit.1 hne v0
  , nat_succ_arg_ty_wf := fun hWf h => B.hSuccArgWf hWf h
  , bool_true_no_us := fun h => bool_true_no_us_of_constInv B.hConst B.hLit.2.2 h
  , delta_defn_castB := fun hfind hlen hus hT =>
      delta_defn_castB_of_trEnvCastB hmE B.htrEnv B.hConst B.hLam B.hDefnBud B.hSafe B.hNoLP
        hfind hlen hus hT }

/-- Direct `SfUnifiedCicMetaWf` from `SfMetaIndState7` + `CrMetaBaseWf` (works directly at
headroom-7 `bud` without requiring a `defn`/`thm` upgrade step!). -/
theorem sfMetaIndState7_to_cicMetaWf {budSub bud env lkenv Msem}
    (S : SfMetaIndState7 budSub bud env (fun _ _ _ _ _ _ => False) lkenv Msem)
    (hCr : ∀ v0, CrMetaBaseWf InBound8 bud env v0) :
    SfUnifiedCicMetaWf InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv :=
  let hmE := sfMetaIndState7_to_castMeta S
  { castMeta := hmE
  , trEnv := S.hTrEnv'
  , defEqs_const_inv := S.hConst
  , safe_defns := S.hSafe
  , nat_const_of_lit := fun h =>
      nat_const_of_lit_of_stdNat S.hCl S.hApp S.hConst (@S.wf7.curIdx_lt) S.hLit.1 h
  , nat_const_of_succ := fun h =>
      nat_const_of_succ_of_stdNat S.hCl S.hApp S.hConst (@S.wf7.curIdx_lt) S.hLit.1 h
  , nat_lit_ty := fun hne n v0 => nat_lit_ty_of_stdNat S.hLit.1 hne n v0
  , str_lit_ty := fun hne bs v0 => str_lit_ty_of_stdString S.hLit.2.1 hne bs v0
  , nat_type := fun hne v0 => nat_type_of_stdNat S.hIB S.hLit.1 hne v0
  , str_type := fun hne v0 => str_type_of_stdString S.hIB S.hLit.2.1 hne v0
  , nat_succ_ty := fun hne v0 => nat_succ_ty_of_stdNat S.hLit.1 hne v0
  , nat_succ_arg_ty_wf := fun {_ v0 _ _ _} hWf h =>
      (hCr v0).to_succArgWf S.hCl S.hApp S.hConst S.hLit.1 hWf h
  , bool_true_no_us := fun h => bool_true_no_us_of_constInv S.hConst S.hLit.2.2 h
  , delta_defn_castB := fun {lps v0 nm dv us us' A} hfind hlen hus hT => by
      have hfd : lkenv.findDefn? nm = some dv := by unfold LkEnv.findDefn?; rw [hfind]
      obtain ⟨vc, val', hvc, htrVal, hdf⟩ := S.hDefnsTr nm dv hfd (S.hSafe nm dv hfd)
      obtain ⟨vc3, hvc3, hlen3, hokC⟩ := isDefEqCastB_const_inv S.hConst hT
      rw [hvc] at hvc3; injection hvc3 with hvceq; subst hvceq
      have hokDf := S.hDefnBud _ _ _ _ _ hdf hokC
      have hex := IsDefEqCastB.extra (InBound := InBound8) (bud := bud) (env := env)
        (oneCtor := fun _ _ _ _ _ _ => False) (U := lps.length) (v := v0) (Γ := [])
        hdf hlen3 (lkLevelsToVLevels_wf hus).2 hokDf
      simp only [VExpr.instL, vLevel_params_inst_eq_cw hlen3] at hex
      have hdef1 := hmE.metaCast.defeq_cast (Δ := .empty) hex hT
      have hlc0 : lkExprLC dv.value := Nat.le_zero.mp (trExprS_bvr_le_entries htrVal)
      have hlcInst := lkExprLC_instantiateLParamsPure dv.toConstantVal.levelParams us hlc0
      have hnpVal := S.hNoLP nm dv hfind
      have hnpInst := lkExprNoProj_instantiateLParamsPure dv.toConstantVal.levelParams us
        (lkExprNoLetProj_to_noProj hnpVal)
      have htrRaw : TrExprS env lkenv lps .empty
          (lkExprInstantiateLParamsRaw dv.value dv.toConstantVal.levelParams us)
          (val'.instL us') :=
        trExprS_instantiateLParamsRaw_noLetProj_cw hlen hus hnpVal htrVal
      have hleEq :=
        lkExpr_instantiateLParamsPure_levelEquiv_raw hlen hus (trExprS_levelsValid htrVal)
      have hnpRaw := lkExprNoLetProj_instantiateLParamsRaw_cw dv.toConstantVal.levelParams us hnpVal
      obtain ⟨r', hrTr, hrDef⟩ := trExprS_of_levelEquiv_noLetProj hmE S.hConst S.hLam hnpRaw
        (VLCtxDefEqCastB.refl .empty) hleEq htrRaw (IsDefEqCastB.refl_r hdef1)
      exact ⟨r', hlcInst, fun _ => trExprCohSub_of_noProj hnpInst, hrTr, .trans hdef1 hrDef⟩ }

/-- `SfUnifiedCicMetaWf`-based constant unfolding (`0` unguarded `nat_succ_arg_ty`). -/
theorem lkUnfoldConst_isDefEqCastB_wf {InBound bud env oc lkenv}
    (hm : SfUnifiedCicMetaWf InBound bud env oc lkenv)
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {nm : LkName} {us : List LkLevel}
    {dv : LkDefinitionVal} {e' A : VExpr}
    (hfind : lkenv.find? nm = some (.defnInfo dv))
    (hlen : us.length = dv.toConstantVal.levelParams.length)
    (htr : TrExprS env lkenv lps Δ (.const nm us) e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A) :
    ∃ r', lkExprLC (dv.value.instantiateLParamsPure dv.toConstantVal.levelParams us) ∧
      TrExprCohSub InBound bud env oc lkenv lps v Δ
        (dv.value.instantiateLParamsPure dv.toConstantVal.levelParams us) ∧
      TrExprS env lkenv lps Δ
        (dv.value.instantiateLParamsPure dv.toConstantVal.levelParams us) r' ∧
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A := by
  cases htr with
  | const hus =>
    rename_i us'
    have hcl := hm.castMeta.metaCast.closed
    have hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf :=
      hm.castMeta.curIdx_lt
    obtain ⟨vc, hvc, hlenV, hconstOk⟩ := isDefEqCastB_const_inv hm.defEqs_const_inv heT
    have hwfUs := lkLevelsToVLevels_wf hus
    have hT0 : HasTypeCastB InBound bud env oc lps.length v [] (.const (lkNameToVName nm) us')
        (vc.type.instL us') :=
      .constDF hvc hlenV hlenV hwfUs.2 hwfUs.2 (VLevel.listEquiv_refl _) hconstOk
    obtain ⟨r', hlc, hcoh, hrTr0, hdef0⟩ := hm.delta_defn_castB hfind hlen hus hT0
    have hclT : (vc.type.instL us').ClosedN 0 := VExpr.closedN_instL (hcl.1 _ _ hvc).2
    have hdef := isDefEqCastB_lift_closed0 hcl hcur (Γ := Δ.toVCtx) hdef0 hclT
    exact ⟨r', hlc, hcoh Δ, trExprS_weaken_empty hcl hrTr0 Δ,
      hm.castMeta.metaCast.defeq_cast hdef heT⟩

/-- `SfUnifiedCicMetaWf`-based application-spine unfolding (`0` unguarded `nat_succ_arg_ty`). -/
theorem lkUnfoldAppSpine_isDefEqCastB_wf {InBound bud env oc lkenv}
    (hm : SfUnifiedCicMetaWf InBound bud env oc lkenv)
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {fn0 fn1 : LkExpr}
    (hHead : ∀ fn0' B, TrExprS env lkenv lps Δ fn0 fn0' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx fn0' B →
      ∃ fn1', lkExprLC fn1 ∧ TrExprCohSub InBound bud env oc lkenv lps v Δ fn1 ∧
        TrExprS env lkenv lps Δ fn1 fn1' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx fn0' fn1' B) :
    ∀ (revArgs : List LkExpr) {e' A : VExpr},
      (∀ a ∈ revArgs, lkExprLC a ∧ TrExprCohSub InBound bud env oc lkenv lps v Δ a) →
      TrExprS env lkenv lps Δ (lkMkAppSpine fn0 revArgs.reverse) e' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
      ∃ r', lkExprLC (lkMkAppSpine fn1 revArgs.reverse) ∧
        TrExprCohSub InBound bud env oc lkenv lps v Δ (lkMkAppSpine fn1 revArgs.reverse) ∧
        TrExprS env lkenv lps Δ (lkMkAppSpine fn1 revArgs.reverse) r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A := by
  intro revArgs; induction revArgs with
  | nil => intro e' A _ htr heT; exact hHead e' A htr heT
  | cons a rest ih =>
    intro e' A hargs htr heT
    have hsp : ∀ g, lkMkAppSpine g (a :: rest).reverse = .app (lkMkAppSpine g rest.reverse) a :=
      fun g => by simp [lkMkAppSpine, List.reverse_cons, List.foldl_append]
    rw [hsp fn0] at htr; rw [hsp fn1]
    cases htr with
    | app hf ha =>
      rename_i f' a'
      obtain ⟨Dom, Cod, hfT, haT⟩ := hm.castMeta.metaCast.app_inv heT
      obtain ⟨f1', hlcF, hcohF, hf1Tr, hfeq⟩ :=
        ih (fun x hx => hargs x (List.mem_cons_of_mem _ hx)) hf hfT
      obtain ⟨hlcA, hcohA⟩ := hargs a List.mem_cons_self
      have hcohApp : TrExprCohSub InBound bud env oc lkenv lps v Δ
          (.app (lkMkAppSpine fn1 rest.reverse) a) := by
        refine ⟨fun e1 e2 h1 h2 => ?_, hcohF, hcohA⟩
        cases h1 with
        | app h1f h1a =>
          cases h2 with
          | app h2f h2a =>
            exact .app (hcohF.top _ _ h1f h2f) (hcohA.top _ _ h1a h2a)
      exact ⟨.app f1' a', (lkExprLC_app_iff _ _).mpr ⟨hlcF, hlcA⟩, hcohApp,
        .app hf1Tr ha, hm.castMeta.metaCast.defeq_cast (.appDF hfeq haT) heT⟩

/-! ## 4. Direct `SfUnifiedCicMetaWf` Strict Bridge Specs (`lit_type`, `whnf_fvar`, `is_bool_true`)
-/

/-- Real compiled `lk_lit_type` on `SfStrictCtxWfInvHAt` from `SfUnifiedCicMetaWf` (`0` `Γrem`,
`0` unguarded `nat_succ_arg_ty`!). -/
theorem sfCtxWf_litType_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt H R S Fr Δ lps k lit l m} {Q : Post [i64]}
    (hMeta : SfUnifiedCicMetaWf InBound bud env oc lkenv)
    (hm : SfStrictCtxWfInvHAt cfg Ψ fvSt H R Fr Δ lps k m)
    (hfp : LiveFootprint H S) (hl : LiveLitIn H lit l)
    (hHasNat : (∃ n, l = .natVal n) → env.constants vNameNat ≠ none)
    (hHasStr : (∃ bs, l = .strVal bs) → env.constants vNameString ≠ none)
    (hQ : ∀ ty H' m', BorrowStepH S H H' →
      SfStrictCtxWfInvHAt cfg Ψ fvSt H' (if ty = 0#64 then R else rcAdd1 R ty) Fr Δ lps k m' →
      (ty ≠ 0#64 → FreshOwnedH H H' S ty ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.lit l) ty) →
      Q (ty, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_lit_type" [i64, i64] [i64] (cfg.base.rt, lit, ()) m Q
      (fun _ _ _ _ => False) := by
  have hinv := hm.1.to_liveHeapInv
  have hcl := hMeta.castMeta.metaCast.closed
  have hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf :=
    hMeta.castMeta.curIdx_lt
  rcases hm.1 with ⟨⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat, hndV,
    hch, hlp, hrlp, hng, hmem⟩, hp⟩
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ Fr.tcFr.mem
  have hExtFr : LkExtFramed (allocMapUnion cs.bufLive Fr.tcFr.allocs) Frest := sfu_extFramed hFr hcs
  have hmExt0 : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
      (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆ Frest) m := by dsimp only [Frest]; fperm hmem
  have hFr0 : LkFreshRcOk H H [] := lkFreshRcOk_init hmExt0
  have hHeadM : ∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) → h = dyn.head :=
    fun h ⟨_, hR⟩ => by
      unfold lkTypeCheckerMem lkLocalCtxMem at hmem
      exact Option.some.inj ((loadVal_cell64 hR).symm.trans (loadVal_cell64 (by fperm hmem)))
  have hRepack0 : ∀ {H' : LkHeapMap} {m' : Mem 64}, LkFreshRcOk H H' [] →
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
        Frest) m' →
      LkHeapExt H H' ∧ SfStrictCtxWfInvHAt cfg Ψ fvSt H' R Fr Δ lps k m' := fun hFr' hm' => by
    obtain ⟨hext, hb', hPres⟩ := sfStrictTcBodyAt_repack_freshRc hFr hdisj hSt hcs hfl hcompat hndV
      hch hlp hrlp hng hHeadM hFr' (by dsimp only [Frest] at hm'; fperm hm')
    rw [show (fun p => R p + List.count p []) = R from by funext p; simp] at hb'
    exact ⟨hext, .of_strict ⟨hb', headPin_preserve_cw hp hPres⟩⟩
  have hRepack1 : ∀ {ty : BitVec 64} {H' : LkHeapMap} {m' : Mem 64}, LkFreshRcOk H H' [ty] →
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
        Frest) m' →
      LkHeapExt H H' ∧ SfStrictCtxWfInvHAt cfg Ψ fvSt H' (rcAdd1 R ty) Fr Δ lps k m' :=
    fun {ty} {H'} {m'} hFr' hm' => by
      obtain ⟨hext, hb', hPres⟩ := sfStrictTcBodyAt_repack_freshRc hFr hdisj hSt hcs hfl hcompat
        hndV hch hlp hrlp hng hHeadM hFr' (by dsimp only [Frest] at hm'; fperm hm')
      have hsing : (fun p => R p + List.count p [ty]) = rcAdd1 R ty := by
        funext p; unfold rcAdd1; by_cases h : p = ty
        · subst h; simp
        · rw [ite_eq_right h, List.count_eq_zero.mpr (by simp [h])]
      rw [hsing] at hb'
      exact ⟨hext, .of_strict ⟨hb', headPin_preserve_cw hp hPres⟩⟩
  have mkPost : ∀ (tag : BitVec 32),
      ((∃ n, l = .natVal n ∧ tag = 0#32) ∨ (∃ sbs, l = .strVal sbs ∧ tag = 1#32)) →
      let bs := lkLitTypeBytes tag; let total := 32 + (bs.length + 1)
      ∃ (regs0 : List RegionEntry) (live0 : AllocMap) (rm0 : LkRtMeta) (R0 : Mem 64 → Prop),
        (MultiHeapInv cfg.base.rt regs0 live0 ⋆ lkRtMetaMem cfg.base.rt rm0 ⋆ R0) m ∧
        (∀ m1, MultiMayOom regs0 total →
          (MultiHeapInv cfg.base.rt regs0 live0 ⋆ lkRtMetaMem cfg.base.rt rm0 ⋆ R0) m1 →
          Q (0#64, ()) m1) ∧
        (∀ s regs1 capS m2, SameRegionsGeom regs0 regs1 → s ≠ 0#64 → s.toNat % 16 = 0 →
          isTaggedScalar s = false → total ≤ capS → capS = allocCap total → 16 ≤ capS →
          capS % 16 = 0 → s.toNat + capS < 2 ^ 64 → live0 s = none →
          (MultiHeapInv cfg.base.rt regs1 (live0.insert s capS) ⋆
           lkRtMetaMem cfg.base.rt
             { rm0 with liveObjs := (BitVec.ofNat 64 rm0.liveObjs + 1#64).toNat } ⋆
           LkHeapObj.atPtr s (lkFreshAsciiStrObj bs capS) ⋆ R0) m2 →
          lkCps lkNameMkStrExtSpec (cfg.base.rt, 1#64, s, ()) (fun (nm, ()) m3 =>
            if nm = 0#64 then Q (0#64, ()) m3
            else lkCps lkExprMkConstExtSpec (cfg.base.rt, nm, 1#64, ()) Q m3) m2) := by
    intro tag hlt; dsimp only
    obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hmExt0
    refine ⟨regs, live, rm, R0, hmU, fun m1 _ hm1 => ?_,
      fun s regs1 capS m2 hgeom hsNe hsAl hsNs hleCap _ _ _ hfit hnone hm2 => ?_⟩
    · exact hQ 0#64 H m1 (borrowStepH_refl S H)
        (by rw [ite_eq_left rfl]; exact (hRepack0 hFr0 (hKeep regs m1 (sameRegionsGeom_refl regs)
          hm1)).2) fun h => absurd rfl h
    let bs := lkLitTypeBytes tag
    let strObj := lkFreshAsciiStrObj bs capS
    have hpayWf : strObj.pay.Wf strObj.hdr capS := by
      dsimp only [strObj, lkFreshAsciiStrObj, LkObjPayload.Wf, lkMkStringHdr]
      exact ⟨rfl, Nat.succ_pos _, Nat.le_refl _, by simp, hleCap, by omega⟩
    have hm2' : (MultiHeapInv cfg.base.rt regs1 (live.insert s capS) ⋆
        lkRtMetaMem cfg.base.rt
          { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr s strObj.hdr ⋆ strObj.pay.atPtr s capS ⋆ R0) m2 := by
      dsimp only [strObj, LkHeapObj.atPtr] at hm2 ⊢; fperm hm2
    obtain ⟨hHs, hm2Ext⟩ := hIns s capS regs1 m2 strObj.hdr strObj.pay hgeom hsNe hsAl hsNs
      (by dsimp only [strObj, lkFreshAsciiStrObj, lkMkStringHdr]; decide) hnone hpayWf rfl hm2'
    have hFrS : LkFreshRcOk H (H.insert s strObj) [s] :=
      lkFreshRcOk_alloc (eo := strObj)
        (by simpa [strObj, lkFreshAsciiStrObj, LkObjPayload.children] using hFr0)
        hHs hsNe hsNs rfl
        (by dsimp only [strObj, lkFreshAsciiStrObj, lkMkStringHdr]; decide)
        (fun _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
    have hStrLive : LiveStrIn (H.insert s strObj) s bs :=
      ⟨hsNe, hsNs, by rcases hlt with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide,
        Or.inl ⟨strObj, bs.length + 1, bs.length + 1, bs.length,
          by simp [LkHeapMap.insert], rfl, rfl, rfl⟩⟩
    have hFrS' : LkFreshRcOk H (H.insert s strObj) [1#64, s] :=
      lkFreshRcOk_add_scalar (Or.inr (by decide)) hFrS
    refine lkFresh_nameMkStr_step hExtFr hFrS' (pre := .anonymous) rfl hStrLive hm2Ext
      fun nm H1 m3 hres1 => ?_; dsimp only
    rcases hres1 with ⟨rfl, hFr1, hm3⟩ | ⟨hnm0, _, hFr1, hNm1, hm3⟩
    · rw [ite_eq_left rfl]
      obtain ⟨hext1, hm3Inv⟩ := hRepack0 hFr1 hm3
      exact hQ 0#64 H1 m3 (borrowStepH_of_heapExt hext1) (by rw [ite_eq_left rfl]; exact hm3Inv)
        fun h => absurd rfl h
    · rw [ite_eq_right hnm0]
      have hFr1' : LkFreshRcOk H H1 [nm, 1#64] :=
        lkFreshRcOk_perm (lkFreshRcOk_add_scalar (s := 1#64) (Or.inr (by decide)) hFr1)
          fun q => by simp only [List.count_cons]; omega
      refine lkFresh_exprMkConst_step hExtFr (lkFreshRcOk_to_csSzWf hSt.2.2.2.2.2.1 hFr1') hFr1'
        hNm1 (us := []) rfl (fun _ h => nomatch h) hm3 fun ty H2 m4 hres2 => ?_
      rcases hres2 with ⟨rfl, hFr2, hm4⟩ | ⟨hty0, _, hFr2, hTy2, _, hm4⟩
      · obtain ⟨hext2, hm4Inv⟩ := hRepack0 hFr2 hm4
        exact hQ 0#64 H2 m4 (borrowStepH_of_heapExt hext2) (by rw [ite_eq_left rfl]; exact hm4Inv)
          fun h => absurd rfl h
      · obtain ⟨_, hm4Inv⟩ := hRepack1 hFr2 hm4
        have hPayWf2 := sfStrictTcBodyAt_to_payWf hm4Inv.1.1
        have hwf2 := hm4Inv.1.to_invH.to_heapWf
        have hEmd2 : ∀ p e, LiveExprIn H2 p e → LkExprEmptyMData e := fun p e he => by
          rcases hm4Inv.1.1 with ⟨_, _, _, _, _, _, _, _, hSt2, _⟩
          exact (hSt2.2.2.1.2.2 p e he).2
        have hFreshOwned := freshOwnedH_of_lkFreshRcOk hSt.1 hSt.2.1 hfp hFr2 hPayWf2
          (fun q o _ hq hr c hc => liveExprIn_ctorOnly_reach hwf2 hEmd2 hTy2 q o hq hr c hc)
        refine hQ ty H2 m4 hFreshOwned.1 (by rw [ite_eq_right hty0]; exact hm4Inv) fun _ =>
          ⟨hFreshOwned.2, ?_⟩
        rcases hlt with ⟨n0, hlEq, rfl⟩ | ⟨bs0, hlEq, rfl⟩
        · have hNat := hHasNat ⟨n0, hlEq⟩
          obtain ⟨u, hBu, huT⟩ := hMeta.nat_type hNat v
          have hTy := hasTypeCastB_lift_closed0 hcl hcur (U := lps.length) (Γ := Δ.toVCtx)
            (hMeta.nat_lit_ty hNat n0 v) (by simp [VExpr.ClosedN])
          have hSort := hasTypeCastB_lift_closed0 hcl hcur (U := lps.length) (Γ := Δ.toVCtx)
            huT (by simp [VExpr.ClosedN])
          have hBsNat : lkLitTypeBytes 0#32 = "Nat".toUTF8.toList := by
            rw [byteArray_toList_eq_data_toList]; decide
          have hNmEq : lkNameToVName (.str .anonymous (lkLitTypeBytes 0#32)) = vNameNat := by
            rw [hBsNat]; rfl
          have hTrC : TrExprS env lkenv lps Δ
              (.const (.str .anonymous (lkLitTypeBytes 0#32)) []) (.const vNameNat []) := by
            rw [← hNmEq]; exact .const rfl
          rw [hlEq]
          exact ⟨.const (.str .anonymous (lkLitTypeBytes 0#32)) [], trNatLit n0, .const vNameNat [],
            u, hTy2, rfl, trExprCohSub_of_noProj trivial, .lit hTrC hTy, .lit, hTrC, hTy, hBu,
            hSort⟩
        · have hStr := hHasStr ⟨bs0, hlEq⟩
          obtain ⟨u, hBu, huT⟩ := hMeta.str_type hStr v
          have hTy := hasTypeCastB_lift_closed0 hcl hcur (U := lps.length) (Γ := Δ.toVCtx)
            (hMeta.str_lit_ty hStr bs0 v) (by simp [VExpr.ClosedN])
          have hSort := hasTypeCastB_lift_closed0 hcl hcur (U := lps.length) (Γ := Δ.toVCtx)
            huT (by simp [VExpr.ClosedN])
          have hBsStr : lkLitTypeBytes 1#32 = "String".toUTF8.toList := by
            rw [byteArray_toList_eq_data_toList]; decide
          have hNmEq : lkNameToVName (.str .anonymous (lkLitTypeBytes 1#32)) = vNameString := by
            rw [hBsStr]; rfl
          have hTrC : TrExprS env lkenv lps Δ
              (.const (.str .anonymous (lkLitTypeBytes 1#32)) []) (.const vNameString []) := by
            rw [← hNmEq]; exact .const rfl
          rw [hlEq]
          exact ⟨.const (.str .anonymous (lkLitTypeBytes 1#32)) [], trStrLit bs0,
            .const vNameString [], u, hTy2, rfl, trExprCohSub_of_noProj trivial, .lit hTrC hTy,
            .lit, hTrC, hTy, hBu, hSort⟩
  apply sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hLitTy
  dsimp only [lkLitTypeLiveSpec]
  cases l with
  | natVal n =>
    rcases hl with ⟨_, hc, _⟩
    exact liveCtor_objTag hinv hc (by decide) (mkPost 0#32 (Or.inl ⟨n, rfl, rfl⟩))
  | strVal bs =>
    rcases hl with ⟨_, hc, _⟩
    exact liveCtor_objTag hinv hc (by decide) (mkPost 1#32 (Or.inr ⟨bs, rfl, rfl⟩))

/-- Real compiled `lk_lctx_whnf_fvar` on `SfStrictCtxWfInvHAt` from `TcCastMeta` (`0` `Γrem`,
`0` unguarded `nat_succ_arg_ty`!). -/
theorem sfCtxWf_lctxWhnfFvar_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt H R S Fr Δ lps k e e' m} {Q : Post [i64]}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hm : SfStrictCtxWfInvHAt cfg Ψ fvSt H R Fr Δ lps k m)
    (_hfp : LiveFootprint H S)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (hQ : ∀ r H' m', LkHeapExt H H' → BorrowStepH S H H' →
      SfStrictCtxWfInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r) Fr Δ lps k m' →
      (r ≠ 0#64 → H' = H.incAtN r 1 ∧ LkLiveObjAtH H r ∧
        denVOfHC InBound bud env oc lkenv lps v H' Δ r e') → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_lctx_whnf_fvar" [i64, i64] [i64] (cfg.base.tc + 8#64, e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hinv := hm.1.to_liveHeapInv
  have hwfH := hm.1.to_invH.to_heapWf
  have hmOrig := hm
  obtain ⟨eE, he, _, _, htr⟩ := hd
  rcases hm.1 with ⟨⟨_, dyn, _, _, _, _, _, _, hSt, _, _, _, hndV, hch, _, _, _, hmem⟩, _⟩
  apply sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hWhnfFvar
  dsimp only [lkLctxWhnfFvarSpec, lkLctxGetLetValueSpec, lkLctxFindDeclFvarSpec, lkCps]
  have hRet0 : Q (0#64, ()) m :=
    hQ 0#64 H m (LkHeapExt.refl H) (borrowStepH_refl S H) (by rw [ite_eq_left rfl]; exact hmOrig)
      fun h => absurd rfl h
  by_cases hbad : cfg.base.tc + 8#64 = 0#64 ∨ e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left hbad]; rw [ite_eq_left rfl]; exact hRet0
  · rw [ite_eq_right hbad]
    have hHdr : ∃ hdr F0, (LeanObjHdr.bytesRep.atPtr e hdr ⋆ F0) m ∧
        (hdr.tag = 1#8 → ∃ id fidp F1, eE = .fvar id ∧ LiveNameIn H fidp id ∧
          (cell64 (e + 8#64) fidp ⋆ F1) m) := by
      cases eE with
      | fvar id =>
        rcases he with ⟨fidp, hc, hfid⟩
        obtain ⟨hdr, F0, htag, _, _, hmE0⟩ := liveCtor_sep hinv hc
        obtain ⟨F1, hfc⟩ := liveCtor_field_cell64 hinv hc (i := 0) (by simp)
        exact ⟨hdr, _, by fperm hmE0, fun _ => ⟨id, fidp, F1, rfl, hfid, hfc⟩⟩
      | bvar _ | mvar _ | sort _ | lit _ =>
        rcases he with ⟨_, hc, _⟩; obtain ⟨hdr, F0, htag, _, _, hmE0⟩ := liveCtor_sep hinv hc
        exact ⟨hdr, _, by fperm hmE0, fun h => by rw [h] at htag; cases htag⟩
      | const _ _ | app _ _ | mdata _ _ =>
        rcases he with ⟨_, _, hc, _⟩; obtain ⟨hdr, F0, htag, _, _, hmE0⟩ := liveCtor_sep hinv hc
        exact ⟨hdr, _, by fperm hmE0, fun h => by rw [h] at htag; cases htag⟩
      | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
        rcases he with ⟨_, _, _, hc, _⟩; obtain ⟨hdr, F0, htag, _, _, hmE0⟩ := liveCtor_sep hinv hc
        exact ⟨hdr, _, by fperm hmE0, fun h => by rw [h] at htag; cases htag⟩
      | letE _ _ _ _ _ =>
        rcases he with ⟨_, _, _, _, hc, _⟩
        obtain ⟨hdr, F0, htag, _, _, hmE0⟩ := liveCtor_sep hinv hc
        exact ⟨hdr, _, by fperm hmE0, fun h => by rw [h] at htag; cases htag⟩
    obtain ⟨hdr, F0, hmHdr, hIsFvar⟩ := hHdr
    refine ⟨hdr, F0, hmHdr, ?_⟩
    by_cases ht1 : hdr.tag ≠ 1#8
    · rw [ite_eq_left ht1]; rw [ite_eq_left rfl]; exact hRet0
    · rw [ite_eq_right ht1]
      obtain ⟨id, fidp, F1, rfl, hfid, hfidCell⟩ := hIsFvar (Decidable.of_not_not ht1)
      refine ⟨fidp, F1, hfidCell, ?_⟩
      have hfidNe : fidp ≠ 0#64 := by
        cases id with
        | anonymous => rw [hfid]; decide
        | str _ _ => rcases hfid with ⟨_, _, hnc, _, _⟩; exact hnc.1
        | num _ _ => rcases hfid with ⟨_, _, hnc, _, _⟩; exact hnc.1
      dsimp only [lkLctxFindDeclSpec]
      rw [ite_eq_right (fun h => h.elim cfg.base.tc8Ne hfidNe)]
      obtain ⟨nodes, hchainAt, _, hsem⟩ := liveVLCtxChainWfCastB_to_chainAt hinv
        hmE.metaCast.closed hmE.curIdx_lt hndV hch
      have hlcMem : ∃ Rctx,
          (lkLocalCtxMem (cfg.base.tc + 8#64) dyn.head dyn.numIdx cfg.base.pool ⋆ Rctx) m := by
        unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
      obtain ⟨Rctx, hRctx⟩ := hlcMem
      refine ⟨LiveNatIn H, id, dyn.head, dyn.numIdx, cfg.base.pool, nodes, Rctx,
        lkNatPairCompat_of_liveHeapInv hinv hSt.2.2.1.1, lkNameMemAt_det_of_wf hwfH,
        liveNameIn_to_lkNameMemAt hinv hfid, hRctx, hchainAt, ?_⟩
      generalize hdEq : lkLctxChainLookup id.hash id nodes = d
      by_cases hd0 : d = 0#64
      · rw [ite_eq_left hd0]; exact hRet0
      · rw [ite_eq_right hd0]
        obtain ⟨hdrD, _, _, _, _, _, hdNs, ⟨Rh, hmH⟩, _, _, _, _, hlu, _, _, _, _, hlet⟩ :=
          hsem id d hdEq hd0
        dsimp only [lkCps, lkObjTagSpec]; rw [ite_eq_right (by rw [hdNs]; decide)]
        refine ⟨hdrD, Rh, hmH, ?_⟩
        by_cases hdt1 : hdrD.tag.setWidth 32 ≠ 1#32
        · rw [ite_eq_left hdt1]; exact hRet0
        · rw [ite_eq_right hdt1]
          have htag1 : hdrD.tag = 1#8 := by
            have h := Decidable.of_not_not hdt1
            have htn := congrArg BitVec.toNat h
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : hdrD.tag.toNat < 2 ^ 32)] at htn
            exact BitVec.eq_of_toNat_eq htn
          obtain ⟨valp, valE, ⟨Rv, hmV⟩, hvalLive, hvalLC, hvalCoh, hvalTr⟩ := hlet htag1
          have hoff : d + 8#64 + ((4#32 : BitVec 32).setWidth 64 <<< 3) = d + 40#64 := by
            rw [BitVec.add_assoc]; rfl
          refine ⟨valp, Rv, by rw [hoff]; exact hmV, ?_⟩; dsimp only
          by_cases hv0 : valp = 0#64
          · rw [ite_eq_left hv0]; exact hRet0
          · rw [ite_eq_right hv0]
            obtain ⟨hbO, hpO⟩ := hmOrig.1
            obtain ⟨dynO, csO, R_pinO, ngPfxO, FrestO, _, hStO, hmTZO, hRepackO⟩ :=
              sfStrictBodyAt_unpack hbO
            let R_locO : BitVec 64 → Nat :=
              fun p => rcUnit dynO.head p + sfTcCachesMapRc csO p + R_pinO p + rcUnit ngPfxO p
            refine lkTwoZoneExt_inc_step hmTZO (liveExprIn_liveObjAtH hvalLive) fun m1 hm1 => ?_
            have hext1 := lkHeapExt_of_incAtN H valp
            have hSt1 : LkAlgRcState cfg.base.M (H.incAtN valp 1)
                (fun p => R_locO p + rcFull cfg.R_env (rcAdd1 R valp) p) :=
              rcAdd1_eq_cw R_locO cfg.R_env R valp ▸
                lkAlgRcState_incAtN_cw hStO (liveExprIn_liveObjAtH hvalLive)
            obtain ⟨hb1, hPres1⟩ := hRepackO (rcAdd1 R valp) (H.incAtN valp 1) m1 hext1.1.to_on
              hSt1 hm1
            refine hQ valp (H.incAtN valp 1) m1 hext1 (borrowStepH_of_heapExt hext1)
              (by rw [ite_eq_right hv0]; exact .of_strict ⟨hb1, headPin_preserve_cw hpO hPres1⟩)
              fun _ => ⟨rfl, liveExprIn_liveObjAtH hvalLive, ?_⟩
            cases htr with
            | fvar hlu' =>
              dsimp only [VLCtx.lookupFVar] at hlu'; rw [hlu] at hlu'; cases hlu'
              exact ⟨valE, liveExprIn_mono hext1.1 hvalLive, hvalLC, hvalCoh [] hndV, hvalTr⟩

/-- Real compiled `lk_lctx_whnf_fvar` (`LkAllStuck`) on `SfStrictCtxWfInvH` from `TcCastMeta`! -/
theorem sfCtxWf_lctxWhnfFvar_stuck_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ H S Fr Δ lps k e e' m} {Q : Post [i64]}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hm : SfStrictCtxWfInvH cfg Ψ H Fr Δ lps k m) (hStuck : LkAllStuck H)
    (hfp : LiveFootprint H S) (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (hQ : ∀ r H' m', BorrowStepH S H H' → SfStrictCtxWfInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧ denVOfHC InBound bud env oc lkenv lps v H' Δ r e') →
      Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_lctx_whnf_fvar" [i64, i64] [i64] (cfg.base.tc + 8#64, e, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨fvSt, R, hat⟩ := hm.1
  have hndH := hat.to_invH.to_noDangling
  refine sfCtxWf_lctxWhnfFvar_ok hmE (.of_strict hat) hfp hd fun r H' m' _ hbor hat' hres =>
    hQ r H' m' hbor hat'.to_invH fun hr0 => ?_
  obtain ⟨rfl, hrLive, hden'⟩ := hres hr0
  have hStuckSub : StuckSubgraphH H r := fun q hq => by
    have hqLive : LkLiveObjAtH H q := by
      induction hq with
      | root hrt => exact hrt ▸ hrLive
      | step _ he ih =>
        rcases he with ⟨_, objs, _, ⟨hp0, hpns, ⟨o0, ho0, _, _, hpay0⟩ | ⟨_, hp', _⟩⟩, hmem⟩ |
            ⟨elems, ⟨hp0, hpns, ⟨o0, _, ho0, _, hpay0⟩ | ⟨_, _, _, hp', _⟩⟩, hmem⟩
        · exact hndH _ o0 ho0 _ (by rw [hpay0]; exact hmem)
        · cases hp'
        · exact hndH _ o0 ho0 _ (by rw [hpay0]; exact hmem)
        · cases hp'
    rcases hqLive with rfl | hsc | ⟨oq, hoq⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · exact Or.inr (Or.inr ⟨oq, hoq, hStuck q oq trivial hoq⟩)
  exact ⟨freshOwnedH_of_incAtN_stuck hStuckSub, hden'⟩

/-- Real compiled `lk_tc_is_bool_true` on `SfStrictCtxWfInvH` directly from `SfUnifiedCicMetaWf`
(`0` `Γrem`, `0` unguarded `nat_succ_arg_ty`!). -/
theorem sfCtxWf_isBoolTrue_sound {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ H Fr Δ lps k e e' m} {Q : Post [i32]}
    (hMeta : SfUnifiedCicMetaWf InBound bud env oc lkenv)
    (hm : SfStrictCtxWfInvH cfg Ψ H Fr Δ lps k m)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (hQ : ∀ r m', SfStrictCtxWfInvH cfg Ψ H Fr Δ lps k m' →
      (r ≠ 0#32 → (∃ A, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A) →
        e' = vBoolCtor true) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_tc_is_bool_true" [i64] [i32] (e, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := hm.1.to_liveHeapInv
  obtain ⟨eE, he, _, _, htr⟩ := hd
  apply sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hBoolT
  dsimp only [lkTcIsBoolTrueSpec]
  refine liveExpr_objTag_ctor hinv he fun t _ _ h4 _ _ => ?_; dsimp only
  by_cases ht4 : t ≠ 4#32
  · rw [ite_eq_left ht4]; exact hQ 0#32 m hm fun h _ => absurd rfl h
  · rw [ite_eq_right ht4]; obtain ⟨nm, us, rfl⟩ := h4 (Decidable.of_not_not ht4)
    rcases he with ⟨nmp, usp, hc, hnm, hus, hdb⟩
    refine liveCtor_ctorGet hinv hc (i := 0) (v := nmp) (by simp) (by decide) rfl ?_; dsimp only
    cases nm with
    | anonymous => rw [hnm, ite_eq_left (by decide)]; exact hQ 0#32 m hm fun h _ => absurd rfl h
    | num _ _ =>
      rcases hnm with ⟨_, _, hnc, _, _⟩
      rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hnc.2.1]; decide)]
      exact liveCtor_objTag hinv hnc (by decide)
        (by dsimp only; rw [ite_eq_left (by decide)]; exact hQ 0#32 m hm fun h _ => absurd rfl h)
    | str pre bs =>
      rcases hnm with ⟨pp, sp, hnc, hpre, hs⟩
      rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hnc.2.1]; decide)]
      refine liveCtor_objTag hinv hnc (by decide) (by
        dsimp only; rw [ite_eq_right (by decide)]
        refine liveCtor_ctorGet hinv hnc (i := 0) (v := pp) (by simp) (by decide) rfl ?_
        refine liveName_isStr1_cw hinv hpre (by decide) fun isB hB => ?_; dsimp only
        by_cases hb0 : isB = 0#32
        · rw [ite_eq_left hb0]; exact hQ 0#32 m hm fun h _ => absurd rfl h
        · rw [ite_eq_right hb0]; obtain ⟨pbs, rfl, hpm⟩ := hB hb0
          refine liveCtor_ctorGet hinv hnc (i := 1) (v := sp) (by simp) (by decide) rfl ?_
          dsimp only
          refine liveStr_eqU64Le_cw hinv hs (by decide) fun r hr =>
            hQ r m hm fun hr0 ⟨A, heT⟩ => ?_
          cases htr with
          | const _ =>
            have h1 := lkBytesMatchU64Le_bool hpm; have h2 := lkBytesMatchU64Le_true (hr hr0)
            have hnmEq : lkNameToVName (.str (.str .anonymous pbs) bs) = vNameBoolTrue := by
              rw [h1, h2]; rfl
            rw [hnmEq] at heT ⊢; rw [hMeta.bool_true_no_us heT]; rfl)

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 liveVLCtxChainWfCastB_to_ctxWfCastB_aux
#assert_std3 liveVLCtxChainWfCastB_to_ctxWfCastB
#assert_std3 ctxWfCastB_to_ctxWf13_of_castB
#assert_std3 liveVLCtxChainWfCastB_to_ctxWf13
#assert_std3 liveVLCtxChainWfCastB_to_ctxWf13_cr
#assert_std3 SfStrictTcBodyAt.to_ctxWf
#assert_std3 SfStrictTcBodyAtLe.to_ctxWf
#assert_std3 SfStrictTcInvHAt.to_ctxWf
#assert_std3 SfStrictTcInvHAtLe.to_ctxWf
#assert_std3 SfStrictTcInvH.to_ctxWf
#assert_std3 SfStrictTcInvHLe.to_ctxWf
#assert_std3 SfStrictTcOwned.to_ctxWf
#assert_std3 SfStrictTcLctxInvH.to_ctxWf
#assert_std3 SfAssemblyInvH.to_ctxWf
#assert_std3 SfAssemblyInvLp0.to_ctxWf
#assert_std3 SfStrictCtxWfInvHAt
#assert_std3 SfStrictCtxWfInvHAtLe
#assert_std3 SfStrictCtxWfInvH
#assert_std3 SfStrictCtxWfInvHLe
#assert_std3 SfStrictCtxWfOwned
#assert_std3 SfStrictCtxWfLctxInvH
#assert_std3 SfStrictCtxWfInvHAt.of_strict
#assert_std3 SfStrictCtxWfInvHAt.to_strict
#assert_std3 SfStrictCtxWfInvHAt.to_ctxWf
#assert_std3 SfStrictCtxWfInvHAt.to_invH
#assert_std3 SfStrictCtxWfInvH.of_strict
#assert_std3 SfStrictCtxWfInvH.to_strict
#assert_std3 SfStrictCtxWfInvH.to_ctxWf
#assert_std3 SfStrictCtxWfInvH.to_ctxWf13
#assert_std3 sfStrictCtxWfInvH_iff_strict
#assert_std3 SfStrictCtxWfInvHLe.of_strict
#assert_std3 SfStrictCtxWfOwned.of_strict
#assert_std3 SfStrictCtxWfLctxInvH.of_strict
#assert_std3 SfStrictCtxWfLctxInvH.to_ctxWfAt
#assert_std3 SfStrictCtxWfLctxInvH.to_ctxWfInvH
#assert_std3 tcEnvMetaCastB_of_closed_exact
#assert_std3 sfMetaIndCore_to_castMeta
#assert_std3 sfMetaIndState7_to_castMeta
#assert_std3 SfUnifiedCicMetaWf
#assert_std3 SfMetaIndWfMetaBundle.to_castMeta
#assert_std3 SfMetaIndWfMetaBundle.to_deltaMeta
#assert_std3 SfMetaIndWfMetaBundle.to_cicMetaWf
#assert_std3 sfMetaIndState7_to_cicMetaWf
#assert_std3 lkUnfoldConst_isDefEqCastB_wf
#assert_std3 lkUnfoldAppSpine_isDefEqCastB_wf
#assert_std3 sfCtxWf_litType_ok
#assert_std3 sfCtxWf_lctxWhnfFvar_ok
#assert_std3 sfCtxWf_lctxWhnfFvar_stuck_ok
#assert_std3 sfCtxWf_isBoolTrue_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfBase
