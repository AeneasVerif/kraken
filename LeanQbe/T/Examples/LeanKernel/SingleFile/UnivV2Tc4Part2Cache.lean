/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lower1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart1Cache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 3: Semantic 7-Cache Operations on `v2TcSemInvB`
(`SingleFile/UnivV2Tc4Part2Cache`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **Per-Slot Semantic Cache Entry Predicates (`v2Sem_mapEntryValid`, `v2Sem_psetEntryValid`):**
   - `v2Sem_mapEntryValid_of_cachesValid`, `v2Sem_cachesValid_setMap`,
     `v2Sem_mapEntryValid_eqv_key` (for overwrite in `lk_expr_map_insert`!).
   - `v2Sem_psetEntryValid_of_cachesValid`, `v2Sem_cachesValid_setPset`.
2. **Exact-RC + Semantic Cache Read Operations (`sfMpzBoundLeCompiledEnv Ψ`):**
   - `v2Sem_mapFind_ok`: executes real compiled `lk_expr_map_find` on `v2TcSemInvB` preserving
     `(H, dyn, cs, fvSt, Δ)` identically and returning `v2Sem_mapEntryValid` on hit!
   - `v2Sem_psetContains_ok`: executes real compiled `lk_expr_pset_contains` on `v2TcSemInvB`
     preserving `(H, dyn, cs, fvSt, Δ)` identically and returning `v2Sem_psetEntryValid` on hit!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Cache

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Core.ProofsCoreAlgExprMap
open Core.ProofsCoreAlgExprMap2
open Env.Spec
open TypeChecker.Spec TypeChecker.EngineProofs TypeChecker.EngineWpState
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open UnivHeapDen hiding LkHeapDen
open UnivTcCicEnvWpBase (SfFVarStore trExprS_of_eqv)
open UnivTcCicEnvWpInv (SfTcCaches SfMapState SfPsetState SfCacheSlot SfPsetSlot)
open UnivTcCicEnvWpCacheBase (lkExpr_eqv_symm sfGetMap sfSetMap sfGetPset sfSetPset
  sfRestMapMem sfRestPsetMem sfTcCaches_map_focus sfTcCaches_map_unfocus
  sfTcCaches_pset_focus sfTcCaches_pset_unfocus)
open UnivTcCicUnifiedWpBase (sfMapSlotRc_pos_of_mem)
open UnivTcWhnfDeepWpBase (rcSupp rcFull heapReach_mono_root)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcTotalTermBase
open UnivTcTotalTermEnv (msLocRc)
open UnivTcFullCicBase
open UnivTcInferCastBWpBase (TrExprCastB)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivMpzBoundLeBase
open UnivMpzBoundLeMapRc (LkMapHeapRcWfLe lkExprMapFindRcLeSpec lkExprPsetContainsRcLeSpec)
open UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_extra sfMpzBoundLeExtraSpecs)
open UnivMpzBoundLePart1Cache (lkExprSubHeap lkExprSubHeap_sub lkExprSubHeap_liveExpr
  lkExprSubHeap_liveExpr_rev lkExprSubHeap_tcWf liveExprIn_of_strictSub)
open UnivV2TcTriadCloseInv
open UnivV2Tc4DischargeMeta
open UnivV2Tc4DischargeInv
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lower1
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2Cache leaked arch imports: {arch.toList}"

local macro "mem_extra_idx_c" n:num : tactic =>
  `(tactic| (unfold sfMpzBoundLeExtraSpecs
             iterate $n apply List.mem_cons_of_mem
             exact List.mem_cons_self))

public section

/-! ## 1. Per-Slot Semantic Cache Entry Predicates -/

/-- Unified per-entry validity predicate for the 5 `ExprMap` slots (`c0..c4`), matching
`v2TcSemCachesValidB` verbatim! -/
@[expose] def v2Sem_mapEntryValid (bud : VBudget) (env : Spec.VEnv) (lkenv : LkEnv)
    (lps : List LkName) (v : Nat → Nat) (pfx0 pfx : LkName) (idx0 idx : Nat)
    (fvSt : SfFVarStore) (_H : LkHeapMap) (slot : SfCacheSlot)
    (kE vE : LkExpr) (_vPtr : BitVec 64) : Prop :=
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  lkExprFVarsGenFresh pfx idx kE ∧ lkExprFVarsGenFresh pfx idx vE ∧
  lkExprNoMData kE = true ∧ lkExprNoMData vE = true ∧
  match slot with
  | .infer =>
    (lkExprNoFVar kE = true →
      tcNoLitProjMData vE = true ∧ lkExprNoFVar vE = true ∧ lkExprLC vE ∧
      v2Sort7Type lps v vE ∧
      (∃ e', TrExprS env lkenv lps .empty kE e' ∧
        TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v .empty kE e') ∧
      ∀ (Δ : VLCtx) (e' : VExpr),
        CtxWfCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx →
        TrExprS env lkenv lps Δ kE e' →
        TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ kE e' ∧
        ∃ r' u, TrExprS env lkenv lps Δ vE r' ∧
          TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ vE r' ∧
          u.WF lps.length ∧ u.eval v ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx r' (.sort u)) ∧
    (lkExprNoFVar kE = false →
      lkExprFVarsGenFresh pfx0 idx0 kE ∨
      (tcNoLitProjMData vE = true ∧ lkExprLC vE ∧ v2Sort7Type lps v vE ∧
        v2FVarSuppRel fvSt kE vE ∧
        (∀ (Δ : VLCtx),
          CtxWfCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx →
          v2CtxCompatCastB bud env lkenv lps v fvSt Δ →
          (∀ id, v2LkExprHasFVar id kE → Δ.lookupFVar id ≠ none) →
          ∃ e', TrExprS env lkenv lps Δ kE e' ∧
            TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ kE e') ∧
        ∀ (Δ : VLCtx) (e' : VExpr),
          CtxWfCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx →
          v2CtxCompatCastB bud env lkenv lps v fvSt Δ →
          TrExprS env lkenv lps Δ kE e' →
          TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ kE e' ∧
          ∃ r' u, TrExprS env lkenv lps Δ vE r' ∧
            TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ vE r' ∧
            u.WF lps.length ∧ u.eval v ≤ 8 ∧
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' ∧
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx r' (.sort u)))
  | .inferOnly =>
    (∀ uE, kE = .sort uE → vE = .sort (.succ uE)) ∧
    (lkExprNoFVar kE = true →
      tcNoLitProjMData vE = true ∧ lkExprNoFVar vE = true ∧ lkExprLC vE ∧
      v2Sort7OrBareSort lps v vE ∧ (v2Sort6Bound lps v kE → v2Sort7Type lps v vE) ∧
      ∀ (Δ : VLCtx) (k' T : VExpr),
        CtxWfCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx →
        TrExprS env lkenv lps Δ kE k' →
        TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ kE k' →
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx k' T →
        ∃ r' r2, TrExprS env lkenv lps Δ vE r' ∧
          TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ vE r' ∧
          vExprLevelEquiv r' r2 ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx k' r2 ∧
          ((∀ uE, vE ≠ .sort uE) →
            ∃ u : VLevel, u.eval v ≤ 8 ∧
              HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx r2 (.sort u))) ∧
    (lkExprNoFVar kE = false →
      lkExprFVarsGenFresh pfx0 idx0 kE ∨
      (tcNoLitProjMData vE = true ∧ lkExprLC vE ∧
        v2Sort7OrBareSort lps v vE ∧ (v2Sort6Bound lps v kE → v2Sort7Type lps v vE) ∧
        v2FVarSuppRel fvSt kE vE ∧
        ∀ (Δ : VLCtx) (k' T : VExpr),
          CtxWfCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx →
          v2CtxCompatCastB bud env lkenv lps v fvSt Δ →
          TrExprS env lkenv lps Δ kE k' →
          TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ kE k' →
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx k' T →
          ∃ r' r2, TrExprS env lkenv lps Δ vE r' ∧
            TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ vE r' ∧
            vExprLevelEquiv r' r2 ∧
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx k' r2 ∧
            ((∀ uE, vE ≠ .sort uE) →
              ∃ u : VLevel, u.eval v ≤ 8 ∧
                HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx r2 (.sort u))))
  | .whnf | .whnfCore | .unfold =>
    (∀ u, kE = .sort u → vE = .sort u) ∧
    (lkExprNoFVar kE = true →
      tcNoLitProjMData vE = true ∧ lkExprNoFVar vE = true ∧ lkExprLC vE ∧
      (v2Sort7Type lps v kE → v2Sort7Type lps v vE) ∧
      (v2Sort6Bound lps v kE → v2Sort6Bound lps v vE) ∧
      ∀ (Δ : VLCtx) (k' T : VExpr),
        CtxWfCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx →
        TrExprS env lkenv lps Δ kE k' →
        TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ kE k' →
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx k' T →
        ∃ v', TrExprS env lkenv lps Δ vE v' ∧
          TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ vE v' ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx k' v' T) ∧
    (lkExprNoFVar kE = false →
      lkExprFVarsGenFresh pfx0 idx0 kE ∨
      (tcNoLitProjMData vE = true ∧ lkExprLC vE ∧ v2FVarSuppRel fvSt kE vE ∧
        (v2FvStSort7 lps v fvSt → v2Sort7Type lps v kE → v2Sort7Type lps v vE) ∧
        (v2FvStSort7 lps v fvSt → v2Sort6Bound lps v kE → v2Sort6Bound lps v vE) ∧
        ∀ (Δ : VLCtx) (k' T : VExpr),
          CtxWfCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx →
          v2CtxCompatCastB bud env lkenv lps v fvSt Δ →
          TrExprS env lkenv lps Δ kE k' →
          TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ kE k' →
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx k' T →
          ∃ v', TrExprS env lkenv lps Δ vE v' ∧
            TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ vE v' ∧
            IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx k' v' T))

/-- Unified per-entry validity predicate for the 2 `ExprPSet` slots (`s0`, `s1`), matching
`v2TcSemCachesValidB` verbatim! -/
@[expose] def v2Sem_psetEntryValid (bud : VBudget) (env : Spec.VEnv) (lkenv : LkEnv)
    (lps : List LkName) (v : Nat → Nat) (pfx0 pfx : LkName) (idx0 idx : Nat)
    (fvSt : SfFVarStore) (slot : SfPsetSlot) (aE bE : LkExpr) : Prop :=
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  lkExprFVarsGenFresh pfx idx aE ∧ lkExprFVarsGenFresh pfx idx bE ∧
  lkExprNoMData aE = true ∧ lkExprNoMData bE = true ∧
  match slot with
  | .defEq =>
    (∀ u1 u2 v1 v2, aE = .sort u1 → bE = .sort u2 →
      lkLevelToVLevel lps u1 = some v1 → lkLevelToVLevel lps u2 = some v2 → v1.Equiv v2) ∧
    (lkExprNoFVar aE = true → lkExprNoFVar bE = true →
      ∀ (Δ : VLCtx) (a' b' : VExpr),
        CtxWfCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx →
        TrExprS env lkenv lps Δ aE a' → TrExprS env lkenv lps Δ bE b' →
        TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ aE a' →
        TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ bE b' →
        ∀ (Aa Ab : VExpr),
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx a' Aa →
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx b' Ab →
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx a' b' Aa ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx a' b' Ab) ∧
    ((lkExprNoFVar aE = false ∨ lkExprNoFVar bE = false) →
      (lkExprFVarsGenFresh pfx0 idx0 aE ∧ lkExprFVarsGenFresh pfx0 idx0 bE) ∨
      (∀ (Δ : VLCtx) (a' b' : VExpr),
        CtxWfCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx →
        v2CtxCompatCastB bud env lkenv lps v fvSt Δ →
        TrExprS env lkenv lps Δ aE a' → TrExprS env lkenv lps Δ bE b' →
        TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ aE a' →
        TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ bE b' →
        ∀ (Aa Ab : VExpr),
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx a' Aa →
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx b' Ab →
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx a' b' Aa ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx a' b' Ab))
  | .fail => True

theorem v2Sem_mapEntryValid_of_cachesValid {bud env lkenv lps v pfx0 pfx idx0 idx fvSt H cs}
    (slot : SfCacheSlot)
    (hV : v2TcSemCachesValidB bud env lkenv lps v pfx0 pfx idx0 idx fvSt H cs)
    {e : LkExprMapEntryVal} (he : e ∈ (sfGetMap cs slot).es) (hst : e.state ≠ 0#32)
    {kE vE : LkExpr} (hk : LiveExprIn H e.key kE) (hv : LiveExprIn H e.val vE) :
    v2Sem_mapEntryValid bud env lkenv lps v pfx0 pfx idx0 idx fvSt H slot kE vE e.val := by
  cases slot
  · exact hV.1 e he hst kE vE hk hv
  · exact hV.2.1 e he hst kE vE hk hv
  · exact hV.2.2.1 e he hst kE vE hk hv
  · exact hV.2.2.2.1 e he hst kE vE hk hv
  · exact hV.2.2.2.2.1 e he hst kE vE hk hv

theorem v2Sem_psetEntryValid_of_cachesValid {bud env lkenv lps v pfx0 pfx idx0 idx fvSt H cs}
    (slot : SfPsetSlot)
    (hV : v2TcSemCachesValidB bud env lkenv lps v pfx0 pfx idx0 idx fvSt H cs)
    {e : LkExprPairEntryVal} (he : e ∈ (sfGetPset cs slot).es) (hst : e.state ≠ 0#64)
    {aE bE : LkExpr} (ha : LiveExprIn H e.a aE) (hb : LiveExprIn H e.b bE) :
    v2Sem_psetEntryValid bud env lkenv lps v pfx0 pfx idx0 idx fvSt slot aE bE := by
  cases slot
  · exact hV.2.2.2.2.2.1 e he hst aE bE ha hb
  · obtain ⟨h1, h2, h3, h4⟩ := hV.2.2.2.2.2.2 e he hst aE bE ha hb
    exact ⟨h1, h2, h3, h4, trivial⟩

theorem v2Sem_cachesValid_setMap {bud env lkenv lps v pfx0 pfx idx0 idx fvSt H cs}
    (slot : SfCacheSlot) (ms : SfMapState)
    (hV : v2TcSemCachesValidB bud env lkenv lps v pfx0 pfx idx0 idx fvSt H cs)
    (hNew : ∀ e ∈ ms.es, e.state ≠ 0#32 → ∀ kE vE, LiveExprIn H e.key kE → LiveExprIn H e.val vE →
      v2Sem_mapEntryValid bud env lkenv lps v pfx0 pfx idx0 idx fvSt H slot kE vE e.val) :
    v2TcSemCachesValidB bud env lkenv lps v pfx0 pfx idx0 idx fvSt H (sfSetMap cs slot ms) := by
  cases slot
  · exact ⟨hNew, hV.2.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, hV.2.2.2.2.2.1, hV.2.2.2.2.2.2⟩
  · exact ⟨hV.1, hNew, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, hV.2.2.2.2.2.1, hV.2.2.2.2.2.2⟩
  · exact ⟨hV.1, hV.2.1, hNew, hV.2.2.2.1, hV.2.2.2.2.1, hV.2.2.2.2.2.1, hV.2.2.2.2.2.2⟩
  · exact ⟨hV.1, hV.2.1, hV.2.2.1, hNew, hV.2.2.2.2.1, hV.2.2.2.2.2.1, hV.2.2.2.2.2.2⟩
  · exact ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hNew, hV.2.2.2.2.2.1, hV.2.2.2.2.2.2⟩

theorem v2Sem_cachesValid_setPset {bud env lkenv lps v pfx0 pfx idx0 idx fvSt H cs}
    (slot : SfPsetSlot) (ps : SfPsetState)
    (hV : v2TcSemCachesValidB bud env lkenv lps v pfx0 pfx idx0 idx fvSt H cs)
    (hNew : ∀ e ∈ ps.es, e.state ≠ 0#64 → ∀ aE bE, LiveExprIn H e.a aE → LiveExprIn H e.b bE →
      v2Sem_psetEntryValid bud env lkenv lps v pfx0 pfx idx0 idx fvSt slot aE bE) :
    v2TcSemCachesValidB bud env lkenv lps v pfx0 pfx idx0 idx fvSt H (sfSetPset cs slot ps) := by
  cases slot
  · exact ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, hNew, hV.2.2.2.2.2.2⟩
  · exact ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, hV.2.2.2.2.2.1,
      fun e he hst aE bE ha hb =>
        let ⟨h1, h2, h3, h4, _⟩ := hNew e he hst aE bE ha hb; ⟨h1, h2, h3, h4⟩⟩

/-- Transfer `v2Sem_mapEntryValid` across `kE1.eqv kE2 = true` (needed for overwrite in
`lk_expr_map_insert`)! -/
theorem v2Sem_mapEntryValid_eqv_key {bud env lkenv lps v pfx0 pfx idx0 idx fvSt H slot
    kE1 kE2 vE vPtr}
    (hnm1 : lkExprNoMData kE1 = true) (heqv : kE1.eqv kE2 = true)
    (h : v2Sem_mapEntryValid bud env lkenv lps v pfx0 pfx idx0 idx fvSt H slot kE2 vE vPtr) :
    v2Sem_mapEntryValid bud env lkenv lps v pfx0 pfx idx0 idx fvSt H slot kE1 vE vPtr := by
  rcases h with ⟨hf2, hfv, hnm2, hnmv, hbody⟩
  have ⟨hnfEq, hfIff⟩ := lkExpr_eqv_fvar_props (pfx := pfx) (idx := idx) hnm1 hnm2 heqv
  have ⟨_, hf0Iff⟩ := lkExpr_eqv_fvar_props (pfx := pfx0) (idx := idx0) hnm1 hnm2 heqv
  refine ⟨hfIff.mpr hf2, hfv, hnm1, hnmv, ?_⟩
  cases slot with
  | infer =>
    refine ⟨fun hnf1 => ?_, fun hnf1 => ?_⟩
    · obtain ⟨hNo, hnfV, hlcV, hs7V, ⟨e0, he0, hcb0⟩, hall⟩ := hbody.1 (hnfEq ▸ hnf1)
      exact ⟨hNo, hnfV, hlcV, hs7V,
        ⟨e0, trExprS_of_eqv (lkExpr_eqv_symm _ _ heqv) he0,
          v2TrCastB_of_eqv (lkExpr_eqv_symm _ _ heqv) hcb0⟩,
        fun Δ e' hwf htr =>
          let ⟨hcb2, hrest⟩ := hall Δ e' hwf (trExprS_of_eqv heqv htr)
          ⟨v2TrCastB_of_eqv (lkExpr_eqv_symm _ _ heqv) hcb2, hrest⟩⟩
    · exact (hbody.2 (hnfEq ▸ hnf1)).imp hf0Iff.mpr fun ⟨hnop, hlc, hs7V, hsupp, htrEx, hop⟩ =>
        ⟨hnop, hlc, hs7V,
         v2FVarSuppRel_eqv_l hnm2 hnm1 (lkExpr_eqv_symm _ _ heqv) hsupp,
         fun Δ hwf hcompat hfvIn =>
           let ⟨e', he', hcb'⟩ := htrEx Δ hwf hcompat fun id hid =>
             hfvIn id ((v2LkExprHasFVar_eqv_iff hnm1 hnm2 heqv).mpr hid)
           ⟨e', trExprS_of_eqv (lkExpr_eqv_symm _ _ heqv) he',
             v2TrCastB_of_eqv (lkExpr_eqv_symm _ _ heqv) hcb'⟩,
         fun Δ e' hwf hcompat htr =>
           let ⟨hcb2, hrest⟩ := hop Δ e' hwf hcompat (trExprS_of_eqv heqv htr)
           ⟨v2TrCastB_of_eqv (lkExpr_eqv_symm _ _ heqv) hcb2, hrest⟩⟩
  | inferOnly =>
    refine ⟨fun uE hEq => ?_, fun hnf1 => ?_, fun hnf1 => ?_⟩
    · subst hEq; cases kE2 with
      | sort u2 =>
        simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at heqv
        subst heqv; exact hbody.1 uE rfl
      | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heqv
    · obtain ⟨hNo, hnfV, hlcV, hs7V, hs6V, hall⟩ := hbody.2.1 (hnfEq ▸ hnf1)
      exact ⟨hNo, hnfV, hlcV, hs7V,
        fun h6 => hs6V ((v2Sort6Bound_eqv_iff hnm1 hnm2 heqv).mp h6),
        fun Δ k' T hwf htr hcb hT =>
          hall Δ k' T hwf (trExprS_of_eqv heqv htr) (v2TrCastB_of_eqv heqv hcb) hT⟩
    · exact (hbody.2.2 (hnfEq ▸ hnf1)).imp hf0Iff.mpr fun ⟨hnop, hlc, hs7V, hs6V, hsupp, hop⟩ =>
        ⟨hnop, hlc, hs7V,
         fun h6 => hs6V ((v2Sort6Bound_eqv_iff hnm1 hnm2 heqv).mp h6),
         v2FVarSuppRel_eqv_l hnm2 hnm1 (lkExpr_eqv_symm _ _ heqv) hsupp,
         fun Δ k' T hwf hcompat htr hcb hkT =>
          hop Δ k' T hwf hcompat (trExprS_of_eqv heqv htr) (v2TrCastB_of_eqv heqv hcb) hkT⟩
  | whnf | whnfCore | unfold =>
    refine ⟨fun u hEq => ?_, fun hnf1 => ?_, fun hnf1 => ?_⟩
    · subst hEq; cases kE2 with
      | sort u2 =>
        simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at heqv
        subst heqv; exact hbody.1 u rfl
      | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heqv
    · obtain ⟨hNo, hnfV, hlcV, hs7, hs6, hall⟩ := hbody.2.1 (hnfEq ▸ hnf1)
      exact ⟨hNo, hnfV, hlcV,
        fun h7 => hs7 ((v2Sort7Type_eqv_iff hnm1 hnm2 heqv).mp h7),
        fun h6 => hs6 ((v2Sort6Bound_eqv_iff hnm1 hnm2 heqv).mp h6),
        fun Δ k' T hwf htr hcb hkT =>
          hall Δ k' T hwf (trExprS_of_eqv heqv htr) (v2TrCastB_of_eqv heqv hcb) hkT⟩
    · exact (hbody.2.2 (hnfEq ▸ hnf1)).imp hf0Iff.mpr fun ⟨hnop, hlc, hsupp, hs7, hs6, hop⟩ =>
        ⟨hnop, hlc, v2FVarSuppRel_eqv_l hnm2 hnm1 (lkExpr_eqv_symm _ _ heqv) hsupp,
         fun hfv h7 => hs7 hfv ((v2Sort7Type_eqv_iff hnm1 hnm2 heqv).mp h7),
         fun hfv h6 => hs6 hfv ((v2Sort6Bound_eqv_iff hnm1 hnm2 heqv).mp h6),
         fun Δ k' T hwf hcompat htr hcb hkT =>
           hop Δ k' T hwf hcompat (trExprS_of_eqv heqv htr) (v2TrCastB_of_eqv heqv hcb) hkT⟩

/-! ## 2. Exact-RC + Semantic Cache Read Ops (`v2Sem_mapFind_ok`, `v2Sem_psetContains_ok`) -/

private theorem l1c_cachesMapRc_ge_slot (cs : SfTcCaches) (slot : SfCacheSlot) (p : BitVec 64) :
    UnivTcCicUnifiedWpBase.sfMapSlotRc (sfGetMap cs slot).es p ≤
      UnivTcCicUnifiedWpBase.sfTcCachesMapRc cs p := by
  cases slot <;> unfold UnivTcCicUnifiedWpBase.sfTcCachesMapRc sfGetMap <;> dsimp only <;> omega

private theorem l1c_getMap_wf (slot : SfCacheSlot) {H : LkHeapMap} {R_pin : BitVec 64 → Nat}
    {cs : SfTcCaches} (hcs : SfMemSafeCachesWf H R_pin cs) :
    (sfGetMap cs slot).Wf ∧
    UnivTcCicUnifiedWpBase.SfMapState01 (sfGetMap cs slot).es ∧
    UnivTcCicEnvWpInv.SfMapSemOk (SfMemSafePairOk H) (sfGetMap cs slot).es := by
  rcases hcs with ⟨w0, z0, s0, w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, _⟩
  cases slot
  · exact ⟨w0, z0, s0⟩
  · exact ⟨w1, z1, s1⟩
  · exact ⟨w2, z2, s2⟩
  · exact ⟨w3, z3, s3⟩
  · exact ⟨w4, z4, s4⟩

private theorem l1c_getPset_wf (slot : SfPsetSlot) {H : LkHeapMap} {R_pin : BitVec 64 → Nat}
    {cs : SfTcCaches} (hcs : SfMemSafeCachesWf H R_pin cs) :
    (sfGetPset cs slot).Wf ∧
    UnivTcCicUnifiedWpBase.SfPsetState01 (sfGetPset cs slot).es ∧
    UnivTcCicEnvWpInv.SfPsetSemOk (SfMemSafePairOk H) (sfGetPset cs slot).es ∧
    (∀ e ∈ (sfGetPset cs slot).es, e.state ≠ 0#64 →
      HeapReach H (rcSupp R_pin) e.a ∧ HeapReach H (rcSupp R_pin) e.b) := by
  rcases hcs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    w0, z0, s0, r0, w1, z1, s1, r1, _⟩
  cases slot
  · exact ⟨w0, z0, s0, r0⟩
  · exact ⟨w1, z1, s1, r1⟩

/-- Exact-RC + semantic `lk_expr_map_find` on `v2TcSemInvB` (`sfMpzBoundLeCompiledEnv Ψ`):
preserves `(H, dyn, cs, fvSt, Δ)` identically and returns `v2Sem_mapEntryValid` on hit! -/
theorem v2Sem_mapFind_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k} {slot : SfCacheSlot} {e eE m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ hit m',
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m') →
      (hit ≠ 0#64 → hit ≠ 2#64 →
        ∃ kE rE pfx ngIdx, LiveExprIn H hit rE ∧ kE.eqv eE = true ∧
          (∀ id, lkNameGenFresh pfx0 ng0 id → lkNameGenFresh pfx ngIdx id) ∧
          v2TcFVarStoreWf pfx0 pfx ng0 ngIdx fvSt ∧
          v2Sem_mapEntryValid bud env cfg.lkenv lps v pfx0 pfx ng0 ngIdx fvSt H slot kE rE hit) →
      Q (hit, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_map_find" [i64, i64, i64, i64] [i64]
      (cfg.rt, cfg.pool, slot.addr cfg.st, e, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_extra (S := lkExprMapFindRcLeSpec) (by mem_extra_idx_c 32)
  rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem,
    hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  obtain ⟨hmsW, _, hmsS⟩ := l1c_getMap_wf slot hcsWf; let ms := sfGetMap cs slot
  let TcTail : Mem 64 → Prop :=
    msTcFixedMem cfg dyn ngPfx ngIdx ⋆ sfRestMapMem cs slot cfg.st ⋆
    Eq mEnv ⋆ Eq mExt ⋆ Eq mF
  have hmFocus : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
      (ms.mem (slot.addr cfg.st) ⋆ TcTail)) m := by
    have h1 := sfTcCaches_map_focus slot (by fperm hmem : (cs.mem cfg.st ⋆ _) m)
    dsimp only [TcTail, ms]; fperm h1
  rcases sep_pure_l.mp hmFocus with ⟨_, hmFocus1⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hmFocus1 :
    (LkZoneCoreInv cfg.rt H_real [] LkHeapMap.empty 0 (allocMapUnion A_base A) 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.st) ⋆ TcTail)) m)
  let Ftail : Mem 64 → Prop :=
    lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ TcTail
  obtain ⟨mMH, mR, hu, hd, hmMH, hmR⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW0; unfold SfMapState.mem at hmW0; dsimp only [Ftail]
    fperm hmW0 :
    (MultiHeapInv cfg.rt w0.regs w0.live ⋆
     (lkRtMetaMem cfg.rt w0.rm ⋆ lkHeapObjsMem H_real w0.addrs ⋆
      lkExprMapHdrMem (slot.addr cfg.st) ms.entries ms.cap ms.len ⋆
      lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆ Ftail)) m)
  have hpayWf : ∀ p o, H_real p = some o → o.pay.Wf o.hdr o.cap :=
    fun p o hp => (w0.objWf p o (Or.inl hp)).2.2.2.2.2.1
  have hwf0 : LkMapHeapRcWfLe cfg.M w0.live (lkExprSubHeap H_sub) H_real w0.addrs :=
    ⟨w0.nd, w0.domH, fun p o hp => hSub.1 p o (lkExprSubHeap_sub p o hp),
     lkExprSubHeap_tcWf hSub hwf hnd hpayWf hmd, fun p o hp =>
      let hw := w0.objWf p o (Or.inl hp)
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hcsSz p o hp,
       hw.2.2.2.2.2.2⟩⟩
  have hEntInH : ∀ ent ∈ ms.es, ent.state ≠ 0#32 →
      ∃ kE vE, LiveExprIn H_sub ent.key kE ∧ LiveExprIn H_sub ent.val vE := fun ent hmE hsE => by
    obtain ⟨kE, vE, hk, hv⟩ := hmsS ent hmE hsE
    obtain ⟨hkPos, hvPos⟩ := sfMapSlotRc_pos_of_mem hmE hsE
    have hkR : HeapReach H_real (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) +
        rcFull cfg.R_env R q)) ent.key :=
      TwoZoneReach.root (by
        have h2 := l1c_cachesMapRc_ge_slot cs slot ent.key
        unfold rcSupp msLocRc; dsimp only [ms] at hkPos ⊢; omega)
    have hvR : HeapReach H_real (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) +
        rcFull cfg.R_env R q)) ent.val :=
      TwoZoneReach.root (by
        have h2 := l1c_cachesMapRc_ge_slot cs slot ent.val
        unfold rcSupp msLocRc; dsimp only [ms] at hvPos ⊢; omega)
    exact ⟨kE, vE, liveExprIn_of_strictSub hSub hkR hk, liveExprIn_of_strictSub hSub hvR hv⟩
  let keyOf : BitVec 64 → LkExpr := open Classical in fun p =>
    if h : ∃ ke, LiveExprIn (lkExprSubHeap H_sub) p ke then Classical.choose h else .bvar 0
  have heRaw : LiveExprIn H_sub e eE := liveExprIn_mask_iff.mp (hH ▸ he)
  refine ⟨cfg.M, lkExprSubHeap H_sub, H_real, keyOf, eE, w0.regs, w0.live, w0.rm, w0.addrs,
    ms.entries, ms.cap, ms.len, ms.es, ms.allocCap, Ftail, mR, hwf0,
    sep_iff.mpr ⟨mMH, mR, hu, hd, hmMH, rfl⟩, hmR, lkExprSubHeap_liveExpr heRaw,
    fun _ hne => ⟨(hmsW.2.2.2 hne).1, (hmsW.2.2.2 hne).2.1, fun ent hmE hsE _ => by
      obtain ⟨kE, _, hk, _⟩ := hEntInH ent hmE hsE
      have hex : ∃ ke, LiveExprIn (lkExprSubHeap H_sub) ent.key ke :=
        ⟨kE, lkExprSubHeap_liveExpr hk⟩
      dsimp only [keyOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex⟩,
    fun ret regs' m' _ hm' hret => ?_⟩
  have hmInv' : m'.inter ro.mem = ∅ →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m' := by
    intro hD'
    have h1 := sep_mono_r (fun _ hx => by subst hx; exact hmR) hm'
    let w' : LkZoneCoreData cfg.rt H_real [] LkHeapMap.empty 0 (allocMapUnion A_base A) 0 :=
      { w0 with regs := regs' }
    have hcore' := lkZoneCore_pack w'
      (F := LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.st) ⋆ TcTail)
      (by dsimp only [LkZoneCoreData.mem, w', Ftail] at h1 ⊢; unfold SfMapState.mem; fperm h1)
    have hmExt' : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
        (ms.mem (slot.addr cfg.st) ⋆ TcTail)) m' :=
      sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore')⟩
    have h3 := sfTcCaches_map_unfocus slot (by dsimp only [TcTail] at hmExt'; fperm hmExt')
    have hsetEq : sfSetMap cs slot ms = cs := by cases slot <;> rfl
    rw [hsetEq] at h3
    exact ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
      hH, hD', hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
      hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch,
      hlp, hng, hngIdx, by fperm h3, hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  refine hQ ret m' hmInv' fun h0 h2 => ?_
  rcases hret with rfl | rfl | ⟨ent, hmE, hsE, _, hEqv, rfl⟩
  · exact absurd rfl h0
  · exact absurd rfl h2
  · obtain ⟨kE, vE, hk, hv⟩ := hEntInH ent hmE hsE
    have hEqK : keyOf ent.key = kE := by
      have hex : ∃ ke, LiveExprIn (lkExprSubHeap H_sub) ent.key ke :=
        ⟨kE, lkExprSubHeap_liveExpr hk⟩
      have hch : LiveExprIn (lkExprSubHeap H_sub) ent.key (keyOf ent.key) := by
        dsimp only [keyOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
      exact liveExprIn_func (lkHeapStrictSub_wf hSub hwf) (lkExprSubHeap_liveExpr_rev hch) hk
    rw [hEqK] at hEqv
    have hkM : LiveExprIn H ent.key kE := hH ▸ liveExprIn_mask_iff.mpr hk
    have hvM : LiveExprIn H ent.val vE := hH ▸ liveExprIn_mask_iff.mpr hv
    exact ⟨kE, vE, pfxNm, ngIdx.toNat, hvM, hEqv, hsem1, hsem2,
      hH ▸ v2Sem_mapEntryValid_of_cachesValid slot hsem8 hmE hsE (hH ▸ hkM) (hH ▸ hvM)⟩

/-- Exact-RC + semantic `lk_expr_pset_contains` on `v2TcSemInvB` (`sfMpzBoundLeCompiledEnv Ψ`):
preserves `(H, dyn, cs, fvSt, Δ)` identically and returns `v2Sem_psetEntryValid` on hit! -/
theorem v2Sem_psetContains_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k} {slot : SfPsetSlot} {a aE b bE m} {Q : Post [i32]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (ha : LiveExprIn H a aE) (hb : LiveExprIn H b bE)
    (hQ : ∀ res m',
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m') →
      (res = 1#32 →
        ∃ a0 b0 pfx ngIdx,
          ((a0.eqv aE = true ∧ b0.eqv bE = true) ∨ (a0.eqv bE = true ∧ b0.eqv aE = true)) ∧
          (∀ id, lkNameGenFresh pfx0 ng0 id → lkNameGenFresh pfx ngIdx id) ∧
          v2TcFVarStoreWf pfx0 pfx ng0 ngIdx fvSt ∧
          v2Sem_psetEntryValid bud env cfg.lkenv lps v pfx0 pfx ng0 ngIdx fvSt slot a0 b0) →
      Q (res, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_pset_contains" [i64, i64, i64, i64, i64] [i32]
      (cfg.rt, cfg.pool, slot.addr cfg.st, a, b, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_extra (S := lkExprPsetContainsRcLeSpec) (by mem_extra_idx_c 35)
  rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem,
    hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  obtain ⟨hpsW, _, hpsS, hpsR⟩ := l1c_getPset_wf slot hcsWf; let ps := sfGetPset cs slot
  let TcTail : Mem 64 → Prop :=
    msTcFixedMem cfg dyn ngPfx ngIdx ⋆ sfRestPsetMem cs slot cfg.st ⋆
    Eq mEnv ⋆ Eq mExt ⋆ Eq mF
  have hmFocus : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
      (ps.mem (slot.addr cfg.st) ⋆ TcTail)) m := by
    have h1 := sfTcCaches_pset_focus slot (by fperm hmem : (cs.mem cfg.st ⋆ _) m)
    dsimp only [TcTail, ps]; fperm h1
  rcases sep_pure_l.mp hmFocus with ⟨_, hmFocus1⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hmFocus1 :
    (LkZoneCoreInv cfg.rt H_real [] LkHeapMap.empty 0 (allocMapUnion A_base A) 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ ps.mem (slot.addr cfg.st) ⋆ TcTail)) m)
  let Ftail : Mem 64 → Prop :=
    lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ TcTail
  obtain ⟨mMH, mR, hu, hd, hmMH, hmR⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW0; unfold SfPsetState.mem at hmW0; dsimp only [Ftail]
    fperm hmW0 :
    (MultiHeapInv cfg.rt w0.regs w0.live ⋆
     (lkRtMetaMem cfg.rt w0.rm ⋆ lkHeapObjsMem H_real w0.addrs ⋆
      lkExprPsetHdrMem (slot.addr cfg.st) ps.entries ps.cap ps.len ⋆
      lkExprPsetBufFoot ps.entries ps.cap ps.es ps.allocCap ⋆ Ftail)) m)
  have hpayWf : ∀ p o, H_real p = some o → o.pay.Wf o.hdr o.cap :=
    fun p o hp => (w0.objWf p o (Or.inl hp)).2.2.2.2.2.1
  have hwf0 : LkMapHeapRcWfLe cfg.M w0.live (lkExprSubHeap H_sub) H_real w0.addrs :=
    ⟨w0.nd, w0.domH, fun p o hp => hSub.1 p o (lkExprSubHeap_sub p o hp),
     lkExprSubHeap_tcWf hSub hwf hnd hpayWf hmd, fun p o hp =>
      let hw := w0.objWf p o (Or.inl hp)
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hcsSz p o hp,
       hw.2.2.2.2.2.2⟩⟩
  let exprOf : BitVec 64 → LkExpr := open Classical in fun p =>
    if h : ∃ e, LiveExprIn (lkExprSubHeap H_sub) p e then Classical.choose h else .bvar 0
  have hPinToTot : ∀ p, HeapReach H_real (rcSupp R_pin) p →
      HeapReach H_real (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) +
        rcFull cfg.R_env R q)) p := fun p hp =>
    heapReach_mono_root (fun q hq => by unfold rcSupp at hq ⊢; unfold msLocRc; dsimp only; omega)
      p hp
  have haRaw : LiveExprIn H_sub a aE := liveExprIn_mask_iff.mp (hH ▸ ha)
  have hbRaw : LiveExprIn H_sub b bE := liveExprIn_mask_iff.mp (hH ▸ hb)
  refine ⟨cfg.M, lkExprSubHeap H_sub, H_real, exprOf, aE, bE, w0.regs, w0.live, w0.rm, w0.addrs,
    ps.entries, ps.cap, ps.len, ps.es, ps.allocCap, Ftail, mR, hwf0,
    sep_iff.mpr ⟨mMH, mR, hu, hd, hmMH, rfl⟩, hmR,
    lkExprSubHeap_liveExpr haRaw, lkExprSubHeap_liveExpr hbRaw,
    fun _ hne => ⟨(hpsW.2.2.2 hne).1, (hpsW.2.2.2 hne).2.1, fun ent hmE hsE _ _ => by
      obtain ⟨ea', eb', ha'R, hb'R⟩ := hpsS ent hmE hsE
      obtain ⟨hra, hrb⟩ := hpsR ent hmE hsE
      have ha' := lkExprSubHeap_liveExpr (liveExprIn_of_strictSub hSub (hPinToTot _ hra) ha'R)
      have hb' := lkExprSubHeap_liveExpr (liveExprIn_of_strictSub hSub (hPinToTot _ hrb) hb'R)
      have h1 : ∃ e, LiveExprIn (lkExprSubHeap H_sub) ent.a e := ⟨ea', ha'⟩
      have h2 : ∃ e, LiveExprIn (lkExprSubHeap H_sub) ent.b e := ⟨eb', hb'⟩
      dsimp only [exprOf]; rw [dite_eq_left h1, dite_eq_left h2]
      exact ⟨Classical.choose_spec h1, Classical.choose_spec h2⟩⟩,
    fun res regs' m' _ hm' hret => ?_⟩
  have hmInv' : m'.inter ro.mem = ∅ →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m' := by
    intro hD'
    have h1 := sep_mono_r (fun _ hx => by subst hx; exact hmR) hm'
    let w' : LkZoneCoreData cfg.rt H_real [] LkHeapMap.empty 0 (allocMapUnion A_base A) 0 :=
      { w0 with regs := regs' }
    have hcore' := lkZoneCore_pack w'
      (F := LkPersistMem LkPersistMap.empty ⋆ ps.mem (slot.addr cfg.st) ⋆ TcTail)
      (by dsimp only [LkZoneCoreData.mem, w', Ftail] at h1 ⊢; unfold SfPsetState.mem; fperm h1)
    have hmExt' : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
        (ps.mem (slot.addr cfg.st) ⋆ TcTail)) m' :=
      sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore')⟩
    have h3 := sfTcCaches_pset_unfocus slot (by dsimp only [TcTail] at hmExt'; fperm hmExt')
    have hsetEq : sfSetPset cs slot ps = cs := by cases slot <;> rfl
    rw [hsetEq] at h3
    exact ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
      hH, hD', hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
      hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch,
      hlp, hng, hngIdx, by fperm h3, hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  refine hQ res m' hmInv' fun h1 => ?_
  rcases hret with rfl | rfl | ⟨_, ent, hmE, hsE, hEqv⟩
  · cases h1
  · cases h1
  · obtain ⟨ea', eb', ha'R, hb'R⟩ := hpsS ent hmE hsE
    obtain ⟨hra, hrb⟩ := hpsR ent hmE hsE
    have haSub := liveExprIn_of_strictSub hSub (hPinToTot _ hra) ha'R
    have hbSub := liveExprIn_of_strictSub hSub (hPinToTot _ hrb) hb'R
    have hEqA : exprOf ent.a = ea' := by
      have hex : ∃ e, LiveExprIn (lkExprSubHeap H_sub) ent.a e :=
        ⟨ea', lkExprSubHeap_liveExpr haSub⟩
      have hch : LiveExprIn (lkExprSubHeap H_sub) ent.a (exprOf ent.a) := by
        dsimp only [exprOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
      exact liveExprIn_func (lkHeapStrictSub_wf hSub hwf) (lkExprSubHeap_liveExpr_rev hch) haSub
    have hEqB : exprOf ent.b = eb' := by
      have hex : ∃ e, LiveExprIn (lkExprSubHeap H_sub) ent.b e :=
        ⟨eb', lkExprSubHeap_liveExpr hbSub⟩
      have hch : LiveExprIn (lkExprSubHeap H_sub) ent.b (exprOf ent.b) := by
        dsimp only [exprOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
      exact liveExprIn_func (lkHeapStrictSub_wf hSub hwf) (lkExprSubHeap_liveExpr_rev hch) hbSub
    rw [hEqA, hEqB] at hEqv
    exact ⟨ea', eb', pfxNm, ngIdx.toNat, hEqv, hsem1, hsem2,
      v2Sem_psetEntryValid_of_cachesValid slot hsem8 hmE hsE
        (liveExprIn_mask_iff.mpr haSub) (liveExprIn_mask_iff.mpr hbSub)⟩

end

#assert_std3 v2Sem_mapEntryValid
#assert_std3 v2Sem_psetEntryValid
#assert_std3 v2Sem_mapEntryValid_of_cachesValid
#assert_std3 v2Sem_psetEntryValid_of_cachesValid
#assert_std3 v2Sem_cachesValid_setMap
#assert_std3 v2Sem_cachesValid_setPset
#assert_std3 v2Sem_mapEntryValid_eqv_key
#assert_std3 v2Sem_mapFind_ok
#assert_std3 v2Sem_psetContains_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Cache
