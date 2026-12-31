/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngStage3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWirePos
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2BindCastB
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeWhnfCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseDet
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Full `0`-TC-Hyp Closure — Shard 1: Deterministic Stage-3 Plan Store & Cache Readiness
  (`SingleFile/UnivV2IndObsFull0TcPlan`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `set_option framecalc.check true`, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Deterministic Stage-3 Pre-Seeded FVar Plan (`s3PlanPosBinders`, `s3PlanPeelParams`,
   `s3PlanFieldLoop`, `s3PlanCtors`, `s3PlanFull`):**
   computes every `(fid, tyE)` pair that Stage 3's `lk_v2_ind_check_ctors` +
   `lk_v2_ind_check_positivity` pushes via `lk_v2_ind_mk_local_for` across all constructors
   `lkIt.ctors`, plus the sentinel `.num lkKernelFreshName (2 ^ 32) ↦ .cdecl (.sort .zero)`.
   Because `SfFVarStore.Le plan fvSt` is preserved by `v2SemCallStep.1` across every compiled
   `v2Rank_*` call, Law 4 (fresh `cdecl` push) and Law 5 (`lctx` suffix restoration) become
   unconditional 1-line consequences with **ZERO** adversarial fvar-collision gap!
2. **Plan-Anchored Stage-3 Cache Readiness (`v2IndFull0TcTdOk`, `v2IndFull0TcS3CacheReady`):**
   proves `v2IndFull0Tc_tdOk_props`, heap monotonicity (`v2IndFull0Tc_s3CacheReady_mono`),
   same-memory transfer (`v2IndFull0Tc_mem_s3CacheReady_transfer`), and fvar-store entry readiness
   (`v2IndFull0Tc_fvSt_enter_ok`) with **0 hypotheses**.
   (The 5 compiled Stage-3 TC wrappers live in `UnivV2IndObsFull0TcWrappers`, and
   `v2IndFull0Tc_indApp_ne_forallE` lives in `UnivV2IndObsFull0TcPosBase`.)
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
    throwError "SingleFile.UnivV2IndObsFull0TcPlan leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcPlan

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open TypeChecker.EngineWpState
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase (sfSafeTcInv sfSafeEnvInv sfSafeExprMapInv sfSafeExprPsetInv)
open UnivDeclStepTotalSafeDec (heapReach_mono_roots)
open UnivTcCicEnvWpBase (SfFVarStore VLCtx.FVarsNodup)
open UnivTcCicUnifiedWpBase (LiveVLCtxChainWfCastB SfCtxCompatCastB)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe)
open UnivSafeSnapTcTotalBase (lkDecodeTcToSfCaches)
open UnivV2SimpleIndSafeState (v2BagOfOptPtr)
open UnivV2IndObsBase (v2ObsLctxFvarTy v2Obs_lkExprHasOcc)
open UnivV2IndObsFieldBridgeWhnfCore (v2ObsExprNoLet)
open UnivV2TcTriadCloseInv (lkNameGenFresh)
open UnivV2IndObsTcEngStage1 (v2IndTcEng_cachesValidB_monoOn)
open UnivV2IndObsStage13SemProps (v2Obs_okInd1 v2Obs_noStructProj)
open UnivV2IndObsWireBase (v2ObsTdNgenFresh v2ObsWire_tdNgenFresh_mono
  v2ObsWire_mem_tdNgenFresh_transfer v2ObsWire_lctxAllFvarPfx_mono v2ObsWire_mem_envData_eq
  v2ObsWire_mem_tdEnvVer_eq)
open UnivV2IndObsWirePos (v2ObsWireLctxOk v2ObsWire_lctxOk_mono)
open UnivV2SoundStepLeafCloseDet (LkCoreObjsRo lkLiveHeapInvCore_iff_at
  lkLiveHeapInvCoreAt_split_mObj sameMem_name_det sameMem_expr_det)
open UnivV2Tc4DischargeInv (v2TcFVarStoreWf)
open UnivV2Tc4Part2Meta (v2TcSemCachesValidB v2TcSemCachesValidB_of_empty
  v2TcSemCachesValidB_transfer v2FvStSort7 v2CtxCompatCastB v2CtxCompatCastB_empty
  v2LiveVLCtxMatchesStore v2Sort6Bound v2Sort7Type v2Sort6Bound_to_sort7Type
  v2Sort6Bound_instPure)
open UnivV2Tc4Part2BindCastB (v2CtxCompatCastB_pushLam_cdecl)
open UnivV2IndObsTcEngCore
open UnivV2IndObsTcEngBridge
open UnivV2IndObsTcEngEnv (v2IndTcEng_trExprS_to_trExprCastB_noLet)
open UnivV2IndObsTcEngStage3TdOk (v2IndTcEngS3LctxOk)
open scoped LeanQbe.T.FC


/-! ## 1. Deterministic Stage-3 Pre-Seeded FVar Plan (`s3Plan*`) -/

public section

/-- Deterministic list of `(fid, tyE)` pairs pushed by `lk_v2_ind_check_positivity` (up to `fuel`
steps, matching `v2IndPosLoop`'s `256` fuel) on `e` starting at `(pfxNm, ng)`. -/
@[expose] def s3PlanPosBinders (pfxNm indNm : LkName) :
    Nat → Nat → LkExpr → List (LkName × LkExpr) × Nat
  | 0, ng, _ => ([], ng)
  | fuel + 1, ng, e =>
      if v2Obs_lkExprHasOcc indNm e = false then ([], ng)
      else match e with
      | .forallE _ d b _ =>
          let fid := LkName.num pfxNm ng
          let (rest, ng') := s3PlanPosBinders pfxNm indNm fuel (ng + 1)
            (b.instantiatePure 0 [.fvar fid] false)
          ((fid, d) :: rest, ng')
      | _ => ([], ng)

/-- Peels `parFids.length` leading `.forallE` binders from a constructor type, instantiating each
with the corresponding `.fvar fid`. -/
@[expose] def s3PlanPeelParams : List LkName → LkExpr → LkExpr
  | [], e => e
  | fid :: rest, .forallE _ _ b _ => s3PlanPeelParams rest (b.instantiatePure 0 [.fvar fid] false)
  | _ :: _, e => e

/-- Deterministic list of `(fid, tyE)` pairs pushed by Stage 3's field loop (up to `fuel` fields)
on constructor body `cur` starting at `(pfxNm, ng)`. -/
@[expose] def s3PlanFieldLoop (pfxNm indNm : LkName) :
    Nat → Nat → LkExpr → List (LkName × LkExpr) × Nat
  | ng, 0, _ => ([], ng)
  | ng, fuel + 1, .forallE _ dom bd _ =>
      let (posEs, ng1) := s3PlanPosBinders pfxNm indNm 256 ng dom
      let fid := LkName.num pfxNm ng1
      let (rest, ng2) := s3PlanFieldLoop pfxNm indNm (ng1 + 1) fuel
        (bd.instantiatePure 0 [.fvar fid] false)
      (posEs ++ (fid, dom) :: rest, ng2)
  | ng, _ + 1, _ => ([], ng)

/-- Deterministic list of ALL `(fid, tyE)` pairs pushed across all constructors `cs` starting at
`(pfxNm, ng)`. -/
@[expose] def s3PlanCtors (pfxNm indNm : LkName) (parFids : List LkName) :
    Nat → List LkConstructor → List (LkName × LkExpr) × Nat
  | ng, [] => ([], ng)
  | ng, c :: cs =>
      let (es1, ng1) := s3PlanFieldLoop pfxNm indNm ng 64 (s3PlanPeelParams parFids c.type)
      let (es2, ng2) := s3PlanCtors pfxNm indNm parFids ng1 cs
      (es1 ++ es2, ng2)

/-- Converts a list of `(fid, tyE)` pairs + the `2^32` sentinel into a `SfFVarStore`. -/
@[expose] def s3PlanOfList (pfxNm : LkName) : List (LkName × LkExpr) → SfFVarStore
  | [] => fun id => if id = .num pfxNm (2 ^ 32) then some (.cdecl (.sort .zero)) else none
  | (fid, tyE) :: rest => fun id =>
      if id = fid then some (.cdecl tyE) else s3PlanOfList pfxNm rest id

/-- Complete Stage-3 pre-seeded `SfFVarStore` covering all `parPairs` + all planned positivity and
field binders across `ctors` + the `2^32` sentinel! -/
@[expose] def s3PlanFull (pfxNm indNm : LkName) (parPairs : List (LkName × LkExpr))
    (ngBase : Nat) (ctors : List LkConstructor) : SfFVarStore :=
  s3PlanOfList pfxNm (parPairs ++ (s3PlanCtors pfxNm indNm (parPairs.map Prod.fst) ngBase ctors).1)

end

/-! ## 2. Pure Structural Lemmas on `s3Plan*` -/

public theorem s3Plan_posBinders_spec (pfxNm indNm : LkName) {lps : List LkName} {v : Nat → Nat} :
    ∀ (fuel ng : Nat) (e : LkExpr),
      let r := s3PlanPosBinders pfxNm indNm fuel ng e
      ng ≤ r.2 ∧
      (∀ p ∈ r.1, ∃ k, p.1 = .num pfxNm k ∧ ng ≤ k ∧ k < r.2) ∧
      (r.1.map Prod.fst).Nodup ∧
      (v2Sort6Bound lps v e → ∀ p ∈ r.1, v2Sort6Bound lps v p.2) := by
  intro fuel; induction fuel with
  | zero =>
    intro ng _; exact ⟨Nat.le_refl _, (fun _ h => nomatch h), .nil, (fun _ _ h => nomatch h)⟩
  | succ fuel ih =>
    intro ng e
    dsimp only [s3PlanPosBinders]
    by_cases ho : v2Obs_lkExprHasOcc indNm e = false
    · rw [ite_eq_left ho]
      exact ⟨Nat.le_refl _, (fun _ h => nomatch h), .nil, (fun _ _ h => nomatch h)⟩
    · rw [ite_eq_right ho]
      cases e with
      | forallE _ d b _ =>
        dsimp only
        obtain ⟨hLe, hRng, hNd, hS6⟩ :=
          ih (ng + 1) (b.instantiatePure 0 [.fvar (.num pfxNm ng)] false)
        refine ⟨by omega, fun p hp => ?_, ?_, fun hS p hp => ?_⟩
        · rcases List.mem_cons.mp hp with rfl | htl
          · exact ⟨ng, rfl, Nat.le_refl _, by omega⟩
          · obtain ⟨k, hk, hlo, hhi⟩ := hRng p htl; exact ⟨k, hk, by omega, hhi⟩
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, hNd⟩
          obtain ⟨q, hq, hEq⟩ := List.mem_map.mp hm
          obtain ⟨k, hk, hlo, _⟩ := hRng q hq
          rw [hk] at hEq; injection hEq with _ hkn; omega
        · rcases List.mem_cons.mp hp with rfl | htl
          · exact hS.1
          · exact hS6 (v2Sort6Bound_instPure [.fvar (.num pfxNm ng)] false
              (fun _ hx => by simp at hx; subst hx; trivial) 0 hS.2) p htl
      | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
        | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
        exact ⟨Nat.le_refl _, (fun _ h => nomatch h), .nil, (fun _ _ h => nomatch h)⟩

public theorem s3Plan_peelParams_sort6 {lps : List LkName} {v : Nat → Nat} :
    ∀ (fs : List LkName) (e : LkExpr),
      v2Sort6Bound lps v e → v2Sort6Bound lps v (s3PlanPeelParams fs e)
  | [], _, h => h
  | fid :: rest, .forallE _ _ b _, h =>
      s3Plan_peelParams_sort6 rest _
        (v2Sort6Bound_instPure [.fvar fid] false
          (fun _ hx => by simp at hx; subst hx; trivial) 0 h.2)
  | _ :: _, .bvar _, h | _ :: _, .fvar _, h | _ :: _, .mvar _, h | _ :: _, .sort _, h
  | _ :: _, .const _ _, h | _ :: _, .app _ _, h | _ :: _, .lam _ _ _ _, h
  | _ :: _, .letE _ _ _ _ _, h | _ :: _, .lit _, h | _ :: _, .mdata _ _, h
  | _ :: _, .proj _ _ _, h => h

public theorem s3Plan_fieldLoop_spec (pfxNm indNm : LkName) {lps : List LkName} {v : Nat → Nat} :
    ∀ (fuel : Nat) (ng : Nat) (e : LkExpr),
      let r := s3PlanFieldLoop pfxNm indNm ng fuel e
      ng ≤ r.2 ∧
      (∀ p ∈ r.1, ∃ k, p.1 = .num pfxNm k ∧ ng ≤ k ∧ k < r.2) ∧
      (r.1.map Prod.fst).Nodup ∧
      (v2Sort6Bound lps v e → ∀ p ∈ r.1, v2Sort6Bound lps v p.2) := by
  intro fuel; induction fuel with
  | zero =>
    intro ng _; exact ⟨Nat.le_refl _, (fun _ h => nomatch h), .nil, (fun _ _ h => nomatch h)⟩
  | succ fuel ih =>
    intro ng e
    cases e with
    | forallE _ dom bd _ =>
      dsimp only [s3PlanFieldLoop]
      obtain ⟨hEnd1, hRng1, hNd1, hS6_1⟩ := s3Plan_posBinders_spec pfxNm indNm (lps := lps)
        (v := v) 256 ng dom
      obtain ⟨hLe2, hRng2, hNd2, hS6_2⟩ := ih ((s3PlanPosBinders pfxNm indNm 256 ng dom).2 + 1)
        (bd.instantiatePure 0
          [.fvar (.num pfxNm (s3PlanPosBinders pfxNm indNm 256 ng dom).2)] false)
      refine ⟨by omega, fun p hp => ?_, ?_, fun hS p hp => ?_⟩
      · rcases List.mem_append.mp hp with h1 | h2
        · obtain ⟨k, hk, hlo, hhi⟩ := hRng1 p h1; exact ⟨k, hk, hlo, by omega⟩
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact ⟨(s3PlanPosBinders pfxNm indNm 256 ng dom).2, rfl, by omega, by omega⟩
          · obtain ⟨k, hk, hlo, hhi⟩ := hRng2 p h3; exact ⟨k, hk, by omega, hhi⟩
      · rw [List.map_append, List.map_cons, List.nodup_append]
        refine ⟨hNd1, List.nodup_cons.mpr ⟨fun hm => ?_, hNd2⟩, fun a ha b hb hEq => ?_⟩
        · obtain ⟨q, hq, hEq⟩ := List.mem_map.mp hm
          obtain ⟨k, hk, hlo, _⟩ := hRng2 q hq
          rw [hk] at hEq; injection hEq with _ hkn; omega
        · subst hEq
          obtain ⟨q1, hq1, rfl⟩ := List.mem_map.mp ha
          obtain ⟨k1, hk1, _, hhi1⟩ := hRng1 q1 hq1
          rcases List.mem_cons.mp hb with hEq2 | hb2
          · rw [hk1] at hEq2; injection hEq2 with _ hkn; omega
          · obtain ⟨q2, hq2, hEq2⟩ := List.mem_map.mp hb2
            obtain ⟨k2, hk2, hlo2, _⟩ := hRng2 q2 hq2
            rw [hk1, hk2] at hEq2; injection hEq2 with _ hkn; omega
      · rcases List.mem_append.mp hp with h1 | h2
        · exact hS6_1 hS.1 p h1
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hS.1
          · exact hS6_2 (v2Sort6Bound_instPure
              [.fvar (.num pfxNm (s3PlanPosBinders pfxNm indNm 256 ng dom).2)] false
              (fun _ hx => by simp at hx; subst hx; trivial) 0 hS.2) p h3
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      exact ⟨Nat.le_refl _, (fun _ h => nomatch h), .nil, (fun _ _ h => nomatch h)⟩

public theorem s3Plan_ctors_spec (pfxNm indNm : LkName) (parFids : List LkName)
    {lps : List LkName} {v : Nat → Nat} :
    ∀ (cs : List LkConstructor) (ng : Nat),
      let r := s3PlanCtors pfxNm indNm parFids ng cs
      ng ≤ r.2 ∧
      (∀ p ∈ r.1, ∃ k, p.1 = .num pfxNm k ∧ ng ≤ k ∧ k < r.2) ∧
      (r.1.map Prod.fst).Nodup ∧
      ((∀ c ∈ cs, v2Sort6Bound lps v c.type) → ∀ p ∈ r.1, v2Sort6Bound lps v p.2) := by
  intro cs; induction cs with
  | nil =>
    intro ng; exact ⟨Nat.le_refl _, (fun _ h => nomatch h), .nil, (fun _ _ h => nomatch h)⟩
  | cons c cs ih =>
    intro ng
    dsimp only [s3PlanCtors]
    obtain ⟨hLe1, hRng1, hNd1, hS6_1⟩ := s3Plan_fieldLoop_spec pfxNm indNm (lps := lps) (v := v)
      64 ng (s3PlanPeelParams parFids c.type)
    obtain ⟨hLe2, hRng2, hNd2, hS6_2⟩ :=
      ih (s3PlanFieldLoop pfxNm indNm ng 64 (s3PlanPeelParams parFids c.type)).2
    refine ⟨by omega, fun p hp => ?_, ?_, fun hCs p hp => ?_⟩
    · rcases List.mem_append.mp hp with h1 | h2
      · obtain ⟨k, hk, hlo, hhi⟩ := hRng1 p h1; exact ⟨k, hk, hlo, by omega⟩
      · obtain ⟨k, hk, hlo, hhi⟩ := hRng2 p h2; exact ⟨k, hk, by omega, hhi⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨hNd1, hNd2, fun a ha b hb hEq => ?_⟩
      subst hEq
      obtain ⟨q1, hq1, rfl⟩ := List.mem_map.mp ha
      obtain ⟨q2, hq2, hEq2⟩ := List.mem_map.mp hb
      obtain ⟨k1, hk1, _, hhi1⟩ := hRng1 q1 hq1
      obtain ⟨k2, hk2, hlo2, _⟩ := hRng2 q2 hq2
      rw [hk1, hk2] at hEq2; injection hEq2 with _ hkn; omega
    · rcases List.mem_append.mp hp with h1 | h2
      · exact hS6_1 (s3Plan_peelParams_sort6 parFids c.type (hCs c List.mem_cons_self)) p h1
      · exact hS6_2 (fun c' hc' => hCs c' (List.mem_cons_of_mem _ hc')) p h2

public theorem s3Plan_ofList_lookup {pfxNm : LkName} :
    ∀ {es : List (LkName × LkExpr)} {id : LkName} {tyE : LkExpr},
      (es.map Prod.fst).Nodup → (id, tyE) ∈ es →
      s3PlanOfList pfxNm es id = some (.cdecl tyE)
  | [], _, _, _, h => nomatch h
  | (f0, t0) :: rest, id, tyE, hNd, hMem => by
    rw [List.map_cons, List.nodup_cons] at hNd
    dsimp only [s3PlanOfList]
    rcases List.mem_cons.mp hMem with hEq | htl
    · cases hEq; simp
    · have hNe : id ≠ f0 := fun h => by
        subst h; exact hNd.1 (List.mem_map.mpr ⟨(id, tyE), htl, rfl⟩)
      rw [ite_eq_right hNe]; exact s3Plan_ofList_lookup hNd.2 htl

public theorem s3Plan_ofList_sentinel {pfxNm : LkName} :
    ∀ {es : List (LkName × LkExpr)},
      (∀ p ∈ es, p.1 ≠ .num pfxNm (2 ^ 32)) →
      s3PlanOfList pfxNm es (.num pfxNm (2 ^ 32)) = some (.cdecl (.sort .zero))
  | [], _ => by simp [s3PlanOfList]
  | (f0, _) :: rest, hNe => by
    dsimp only [s3PlanOfList]
    rw [ite_eq_right (Ne.symm (hNe (f0, _) List.mem_cons_self))]
    exact s3Plan_ofList_sentinel fun p hp => hNe p (List.mem_cons_of_mem _ hp)

public theorem s3Plan_ofList_wf {pfxNm tdPfxNm : LkName} {tdNgIdx : Nat}
    {lps : List LkName} {v : Nat → Nat}
    (hNg : v2IndTcEngNgenOk pfxNm tdPfxNm tdNgIdx) :
    ∀ {es : List (LkName × LkExpr)},
      (∀ p ∈ es, ∃ k, p.1 = .num pfxNm k) →
      (∀ p ∈ es, v2Sort7Type lps v p.2) →
      v2TcFVarStoreWf pfxNm tdPfxNm 0 tdNgIdx (s3PlanOfList pfxNm es) ∧
      v2FvStSort7 lps v (s3PlanOfList pfxNm es) := by
  have hNotFr : ∀ k : Nat, ¬ lkNameGenFresh pfxNm 0 (.num pfxNm k) := fun k h => by
    have hlt := h.1 k rfl; omega
  intro es hPfx hS7; induction es with
  | nil =>
    refine ⟨fun id d hd => ?_, ⟨fun id tyE hd => ?_, fun id tyE valE hd => ?_⟩⟩
    · dsimp only [s3PlanOfList] at hd
      by_cases h32 : id = .num pfxNm (2 ^ 32)
      · subst h32; exact ⟨hNotFr (2 ^ 32), hNg.2.2 (2 ^ 32)⟩
      · rw [ite_eq_right h32] at hd; cases hd
    · dsimp only [s3PlanOfList] at hd
      by_cases h32 : id = .num pfxNm (2 ^ 32)
      · rw [ite_eq_left h32] at hd; injection hd with h1; cases h1; trivial
      · rw [ite_eq_right h32] at hd; cases hd
    · dsimp only [s3PlanOfList] at hd
      by_cases h32 : id = .num pfxNm (2 ^ 32)
      · rw [ite_eq_left h32] at hd; injection hd with h1; cases h1
      · rw [ite_eq_right h32] at hd; cases hd
  | cons p rest ih =>
    obtain ⟨hWfR, hS7R⟩ := ih (fun q hq => hPfx q (List.mem_cons_of_mem _ hq))
      (fun q hq => hS7 q (List.mem_cons_of_mem _ hq))
    refine ⟨fun id d hd => ?_, ⟨fun id tyE hd => ?_, fun id tyE valE hd => ?_⟩⟩
    · dsimp only [s3PlanOfList] at hd
      by_cases hEq : id = p.1
      · subst hEq; obtain ⟨k, hk⟩ := hPfx p List.mem_cons_self
        rw [hk]; exact ⟨hNotFr k, hNg.2.2 k⟩
      · rw [ite_eq_right hEq] at hd; exact hWfR id d hd
    · dsimp only [s3PlanOfList] at hd
      by_cases hEq : id = p.1
      · rw [ite_eq_left hEq] at hd; injection hd with h1; cases h1
        exact hS7 p List.mem_cons_self
      · rw [ite_eq_right hEq] at hd; exact hS7R.1 id tyE hd
    · dsimp only [s3PlanOfList] at hd
      by_cases hEq : id = p.1
      · rw [ite_eq_left hEq] at hd; injection hd with h1; cases h1
      · rw [ite_eq_right hEq] at hd; exact hS7R.2 id tyE valE hd

public theorem s3Plan_full_wf {pfxNm indNm : LkName} {parPairs : List (LkName × LkExpr)}
    {ngBase : Nat} {ctors : List LkConstructor} {lps : List LkName} {v : Nat → Nat}
    (hParRng : ∀ p ∈ parPairs, ∃ k, p.1 = .num pfxNm k ∧ k < ngBase)
    (hParNd : (parPairs.map Prod.fst).Nodup)
    (hParS7 : ∀ p ∈ parPairs, v2Sort7Type lps v p.2)
    (hCtorS6 : ∀ c ∈ ctors, v2Sort6Bound lps v c.type) :
    let allEs := parPairs ++ (s3PlanCtors pfxNm indNm (parPairs.map Prod.fst) ngBase ctors).1
    (allEs.map Prod.fst).Nodup ∧
    (∀ tdPfxNm tdNgIdx, v2IndTcEngNgenOk pfxNm tdPfxNm tdNgIdx →
      v2TcFVarStoreWf pfxNm tdPfxNm 0 tdNgIdx (s3PlanFull pfxNm indNm parPairs ngBase ctors)) ∧
    v2FvStSort7 lps v (s3PlanFull pfxNm indNm parPairs ngBase ctors) := by
  obtain ⟨_, hRngC, hNdC, hS6C⟩ := s3Plan_ctors_spec pfxNm indNm (parPairs.map Prod.fst)
    (lps := lps) (v := v) ctors ngBase
  have hAllNd : ((parPairs ++ (s3PlanCtors pfxNm indNm (parPairs.map Prod.fst)
      ngBase ctors).1).map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨hParNd, hNdC, fun a ha b hb hEq => ?_⟩
    subst hEq
    obtain ⟨q1, hq1, rfl⟩ := List.mem_map.mp ha
    obtain ⟨q2, hq2, hEq2⟩ := List.mem_map.mp hb
    obtain ⟨k1, hk1, hlt1⟩ := hParRng q1 hq1
    obtain ⟨k2, hk2, hge2, _⟩ := hRngC q2 hq2
    rw [hk1, hk2] at hEq2; injection hEq2 with _ hkn; omega
  have hAllPfx : ∀ p ∈ parPairs ++ (s3PlanCtors pfxNm indNm (parPairs.map Prod.fst)
      ngBase ctors).1, ∃ k, p.1 = .num pfxNm k := fun p hp => by
    rcases List.mem_append.mp hp with h1 | h2
    · obtain ⟨k, hk, _⟩ := hParRng p h1; exact ⟨k, hk⟩
    · obtain ⟨k, hk, _, _⟩ := hRngC p h2; exact ⟨k, hk⟩
  have hAllS7 : ∀ p ∈ parPairs ++ (s3PlanCtors pfxNm indNm (parPairs.map Prod.fst)
      ngBase ctors).1, v2Sort7Type lps v p.2 := fun p hp => by
    rcases List.mem_append.mp hp with h1 | h2
    · exact hParS7 p h1
    · exact v2Sort6Bound_to_sort7Type (hS6C hCtorS6 p h2)
  have hS7Direct : ∀ {es : List (LkName × LkExpr)},
      (∀ p ∈ es, v2Sort7Type lps v p.2) → v2FvStSort7 lps v (s3PlanOfList pfxNm es) := by
    intro es hS; induction es with
    | nil =>
      refine ⟨fun id tyE hd => ?_, fun id tyE valE hd => ?_⟩
      · dsimp only [s3PlanOfList] at hd
        by_cases h32 : id = .num pfxNm (2 ^ 32)
        · rw [ite_eq_left h32] at hd; injection hd with h1; cases h1; trivial
        · rw [ite_eq_right h32] at hd; cases hd
      · dsimp only [s3PlanOfList] at hd
        by_cases h32 : id = .num pfxNm (2 ^ 32)
        · rw [ite_eq_left h32] at hd; injection hd with h1; cases h1
        · rw [ite_eq_right h32] at hd; cases hd
    | cons p rest ih =>
      obtain ⟨h1, h2⟩ := ih fun q hq => hS q (List.mem_cons_of_mem _ hq)
      refine ⟨fun id tyE hd => ?_, fun id tyE valE hd => ?_⟩
      · dsimp only [s3PlanOfList] at hd
        by_cases hEq : id = p.1
        · rw [ite_eq_left hEq] at hd; injection hd with h0; cases h0; exact hS p List.mem_cons_self
        · rw [ite_eq_right hEq] at hd; exact h1 id tyE hd
      · dsimp only [s3PlanOfList] at hd
        by_cases hEq : id = p.1
        · rw [ite_eq_left hEq] at hd; injection hd with h0; cases h0
        · rw [ite_eq_right hEq] at hd; exact h2 id tyE valE hd
  exact ⟨hAllNd, fun tdPfxNm tdNgIdx hNg => (s3Plan_ofList_wf hNg hAllPfx hAllS7).1,
    hS7Direct hAllS7⟩

/-! ## 3. Plan-Anchored Stage-3 Cache Readiness (`v2IndFull0TcTdOk`, `v2IndFull0TcS3CacheReady`) -/

public section

/-- Plan-anchored Stage-3 19-rule `CastB` 7-cache invariant:
every cache-valid `fvSt` extends the fixed Stage-3 plan `plan : SfFVarStore`, making Law 4
(fresh `cdecl` push) and Law 5 (`lctx` suffix restoration) completely trivial! -/
@[expose] def v2IndFull0TcTdOk (plan : SfFVarStore) (budInd : VBudget) (envInd : Spec.VEnv)
    (lkenvTmp : LkEnv) (lps : List LkName) (pfxNm : LkName) (H : LkHeapMap)
    (td : LkDecodeTcStateData) : Prop :=
  let v1 := fun i => (List.replicate lps.length 1).getD i 0
  ∀ tdPfxNm : LkName, LiveNameIn H td.ngPfx tdPfxNm →
    v2IndTcEngNgenOk pfxNm tdPfxNm td.ngIdx.toNat →
    ∃ fvSt : SfFVarStore,
      SfFVarStore.Le plan fvSt ∧
      v2TcFVarStoreWf pfxNm tdPfxNm 0 td.ngIdx.toNat fvSt ∧
      v2FvStSort7 lps v1 fvSt ∧
      v2TcSemCachesValidB budInd envInd lkenvTmp lps v1 pfxNm tdPfxNm 0 td.ngIdx.toNat
        fvSt H (lkDecodeTcToSfCaches td)

/-- Version-aware Stage-3 cache readiness pairing `v2ObsTdNgenFresh` + `v2IndTcEngNgenOk` with
`v2IndFull0TcTdOk plan`! -/
@[expose] def v2IndFull0TcS3CacheReady (plan : SfFVarStore) (budInd : VBudget) (envInd : Spec.VEnv)
    (lkenvTmp : LkEnv) (lps : List LkName) (pfxNm : LkName) (H : LkHeapMap) (envRaw : BitVec 64)
    (ed : LkDecodeEnvData) (lctxN : List (BitVec 64)) (td : LkDecodeTcStateData) : Prop :=
  v2ObsTdNgenFresh pfxNm H lctxN td ∧
  (∃ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm ∧ v2IndTcEngNgenOk pfxNm tdPfxNm td.ngIdx.toNat) ∧
  (td.envVer ≠ lkTcEnvVerTag envRaw ed.ver ∨
    v2IndFull0TcTdOk plan budInd envInd lkenvTmp lps pfxNm H td)

/-- Live `lctxN` agreement with the pre-seeded Stage-3 plan `plan`. -/
@[expose] def v2ObsLctxMatchesPlan (plan : SfFVarStore) (H : LkHeapMap)
    (lctxN : List (BitVec 64)) : Prop :=
  ∀ id tyE, v2ObsLctxFvarTy H lctxN id tyE → plan id = some (.cdecl tyE)

end

public theorem pl_lctx_lh_reach {H : LkHeapMap} {lh : BitVec 64} {lctxN : List (BitVec 64)}
    {R : Bag} (hLc : LiveLctxChainMemSafe H lctxN lh)
    (hSub : ∀ q, 0 < v2BagOfOptPtr lh q → 0 < R q) :
    lh ≠ 1#64 → HeapReach H (rcSupp R) lh := fun hne => by
  cases hLc with
  | nil => exact absurd rfl hne
  | cons _ hc _ _ =>
    exact TwoZoneReach.root (hSub lh (by unfold v2BagOfOptPtr bagSingle; simp [hc.1]))

private theorem pl_ctor_mono_on {H1 H2 : LkHeapMap} {S : BitVec 64 → Prop} {p : BitVec 64}
    {tg : Nat} {os : List (BitVec 64)} {sc : List UInt8}
    (hle : LkHeapLeOn S H1 H2) (hp : S p)
    (hc : LkTwoZoneCtor H1 LkPersistMap.empty p tg os sc) :
    LkTwoZoneCtor H2 LkPersistMap.empty p tg os sc := by
  rcases hc with ⟨h1, h2, ⟨o, ho, htg, hsz, hpay⟩ | ⟨po, hpo, _⟩⟩
  · obtain ⟨o', ho', hpay', htg', hoth', _⟩ := hle p o hp ho
    exact ⟨h1, h2, Or.inl ⟨o', ho', by rw [htg']; exact htg, by rw [hoth']; exact hsz,
      hpay'.trans hpay⟩⟩
  · cases hpo

public theorem pl_lctxFvarTy_back {H1 H2 : LkHeapMap} {lctxN : List (BitVec 64)} {lh : BitVec 64}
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
      · have hc1' := pl_ctor_mono_on hle hRp0 hc1
        obtain ⟨_, hOs, _⟩ := lkTwoZoneCtor_det (fun _ => Or.inr rfl) hc1' hc2
        injection hOs with hdp h1; injection h1 with hnp _; subst hdp hnp
        have hRdp : HeapReach H1 (rcSupp R) dp1 :=
          TwoZoneReach.step hRp0 (UnivV2SimpleIndSafeChecksBase.v2_ctor_obj_cell64 (rt := 0#64)
            hc1 (k := 0) (by simp) (by simp)).1
        rcases hent1 with ⟨ip1, fp1, up1, tp1, idx1, un1, ty1, bi1, hcD1, hi1, hf1, hu1, ht1⟩ |
          ⟨_, _, _, _, _, _, _, _, _, hcD1, _, _, _, _, _⟩
        · have hcD1' := pl_ctor_mono_on hle hRdp hcD1
          obtain ⟨_, hOsD, _⟩ := lkTwoZoneCtor_det (fun _ => Or.inr rfl) hcD1' hcD2
          injection hOsD with hip h2; injection h2 with hfp h3; injection h3 with hup h4
          injection h4 with htp _; subst hip hfp hup htp
          have hRfp : HeapReach H1 (rcSupp R) fp1 :=
            TwoZoneReach.step hRdp (UnivV2SimpleIndSafeChecksBase.v2_ctor_obj_cell64 (rt := 0#64)
              hcD1 (k := 1) (by simp) (by simp)).1
          have hRtp : HeapReach H1 (rcSupp R) tp1 :=
            TwoZoneReach.step hRdp (UnivV2SimpleIndSafeChecksBase.v2_ctor_obj_cell64 (rt := 0#64)
              hcD1 (k := 3) (by simp) (by simp)).1
          have hfEq : fid1 = id :=
            liveNameIn_func hwf2 (liveNameIn_mono_on hle (heapClosed_reach H1 _) hRfp hf1) hf2
          have htEq : ty1 = tyE :=
            liveExprIn_func hwf2 (liveExprIn_mono_on hle (heapClosed_reach H1 _) hRtp ht1) ht2
          subst hfEq htEq
          exact ⟨q, dp1, np1, ip1, fp1, up1, tp1, idx1, un1, bi1, List.mem_cons_self,
            hc1, hcD1, hi1, hf1, hu1, ht1⟩
        · have hcD1' := pl_ctor_mono_on hle hRdp hcD1
          exact absurd (lkTwoZoneCtor_det (fun _ => Or.inr rfl) hcD1' hcD2).1 (by decide)
      · have hRnp : HeapReach H1 (rcSupp R) np1 :=
          TwoZoneReach.step hRp0 (UnivV2SimpleIndSafeChecksBase.v2_ctor_obj_cell64 (rt := 0#64)
            hc1 (k := 1) (by simp) (by simp)).1
        obtain ⟨q', dp', np', ip', fp', up', tp', idx', un', bi', hq', a1, a2, a3, a4, a5, a6⟩ :=
          ih (fun _ => hRnp) q htl dp2 np2 ip2 fp2 up2 tp2 idx2 un2 bi2 hc2 hcD2 hi2 hf2 hu2 ht2
        exact ⟨q', dp', np', ip', fp', up', tp', idx', un', bi', List.mem_cons_of_mem _ hq',
          a1, a2, a3, a4, a5, a6⟩
  obtain ⟨q, dp, np, ip, fp, up, tp, idx, un, bi, hq, hc, hcd, hi, hf, hu, ht⟩ := hTy2
  exact go hLc1 hLhR q hq dp np ip fp up tp idx un bi hc hcd hi hf hu ht

public theorem pl_s3LctxOk_mono {budInd : VBudget} {envInd : Spec.VEnv} {lkenvTmp : LkEnv}
    {lps : List LkName} {pfxNm : LkName} {H H' : LkHeapMap} {lctxN : List (BitVec 64)}
    {lh : BitVec 64} {R : Bag} {Δ : VLCtx}
    (hWf' : LkHeapWf H')
    (hle : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R))) H H')
    (h : v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps pfxNm H lctxN lh Δ) :
    v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps pfxNm H' lctxN lh Δ := by
  have hLhR := pl_lctx_lh_reach h.1.1 (R := bagAdd (v2BagOfOptPtr lh) R)
    (fun q hq => by simp only [bagAdd]; omega)
  have hLctxOk1 : v2ObsWireLctxOk (fun k => k ≤ 8) budInd envInd lkenvTmp lps
      (v2Obs_okInd1 lps) H' lctxN lh Δ := by
    cases hLc0 : h.1.1 with
    | nil =>
      refine ⟨.nil, h.1.2.1, h.1.2.2.1, fun pfx fid A tl hs => ?_, h.1.2.2.2.2⟩
      obtain ⟨tyE, ht, _⟩ := h.1.2.2.2.1 pfx fid A tl hs
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hp, _⟩ := ht; cases hp
    | cons _ hc _ _ =>
      exact v2ObsWire_lctxOk_mono hle (heapClosed_reach H _)
        (hLhR fun h1 => by rw [h1] at hc; exact absurd hc.2.1 (by decide)) h.1
  refine ⟨hLctxOk1, h.2.1, ?_, ?_, ?_⟩
  · have hCh := h.2.2.1; have hLen := h.2.1; have hLc := h.1.1
    generalize Δ.entries = es at hCh hLen ⊢
    cases es with
    | nil => exact hCh
    | cons hd tl =>
      have hne : lh ≠ 1#64 := by
        cases hLc with
        | nil => simp at hLen
        | cons _ hc _ _ => exact fun h1 => by rw [h1] at hc; exact absurd hc.2.1 (by decide)
      exact UnivTcCicUnifiedWpBase.liveVLCtxChainWfCastB_mono_on hle (heapClosed_reach H _)
        (hLhR hne) hCh
  · exact v2ObsWire_lctxAllFvarPfx_mono hle h.1.1 hLhR h.2.2.2.1
  · intro id tyE hTy'
    exact h.2.2.2.2 id tyE (pl_lctxFvarTy_back h.1.1 hWf' hLhR hle hTy')

public theorem pl_ngenOk_any_idx {tdPfx0 : LkName} {n m : Nat}
    (hNg0 : v2IndTcEngNgenOk lkKernelFreshName tdPfx0 n) :
    v2IndTcEngNgenOk lkKernelFreshName tdPfx0 m := by
  refine ⟨hNg0.1, fun id hId => ⟨fun j hj => ?_, (hNg0.2.1 id hId).2⟩,
    fun k => ⟨fun j hj => by injection hj with hp _; exact absurd hp.symm hNg0.1,
      (hNg0.2.2 k).2⟩⟩
  subst hj
  let kBig : Nat := max n (2 ^ 64)
  have hFrBig : lkNameGenFresh lkKernelFreshName 0 (.num tdPfx0 kBig) :=
    ⟨fun k hk => by injection hk with hp _; exact absurd hp hNg0.1, hId.2⟩
  have hlt := (hNg0.2.1 (.num tdPfx0 kBig) hFrBig).1 kBig rfl
  dsimp only [kBig] at hlt; omega

private theorem pl_liveHeap_ro {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (h : LkLiveHeapInv rt H m) :
    ∃ mObj R, LkCoreObjsRo H mObj ∧ (Eq mObj ⋆ R) m := by
  obtain ⟨F, hm⟩ := h
  obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp hm
  obtain ⟨_, hA'⟩ := lkLiveHeapInvCore_iff_at.mp hA
  obtain ⟨_, _, mObj, hRo, hmSp, _⟩ := lkLiveHeapInvCoreAt_split_mObj
    (sep_iff.mpr ⟨mA, mB, hu, hd, hA', hB⟩)
  exact ⟨mObj, _, hRo, by fperm hmSp⟩

private theorem pl_sameMem_td_eq {rt pool envRaw stRaw : BitVec 64}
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
      sfSafeExprMapInv (H1, ext1) d1 → sfSafeExprMapInv (H2, ext2) d2 →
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
              UnivDecodeBridgeWpBase.lkDecodeModel.rawSlack d2.es (d2.cap.toNat * 24)
                (Slab.allocCap (d2.cap.toNat * 24))) ⋆ P2) m :=
            sep_iff.mpr ⟨m2, r2, hu2, hdj2, hm2.2.2.2, hr2⟩
          have hEq : 0#64 = d2.es := hC64 (by unfold lkExprMapMem at hM1; fperm hM1)
            (by unfold lkExprMapMem at hM2; fperm hM2)
          exact absurd hEq.symm h0
      rw [(h1.1 hes1).2.2.1, (h2.1 hes2).2.2.1]
    · rw [ite_eq_right hes1, (h1.2 hes1).2.2.2.2.2.1] at hm1
      have hM1 : ((lkExprMapMem base d1.es d1.cap d1.len ⋆ lkExprMapSlotsMem d1.es d1.slots ⋆
          UnivDecodeBridgeWpBase.lkDecodeModel.rawSlack d1.es (d1.cap.toNat * 24)
            (Slab.allocCap (d1.cap.toNat * 24))) ⋆ P1) m :=
        sep_iff.mpr ⟨m1, r1, hu1, hdj1, hm1.2.2.2, hr1⟩
      have hes2 : d2.es ≠ 0#64 := fun h0 => by
        rw [ite_eq_left h0] at hm2
        have hM2 : (lkExprMapMem base 0#64 d2.cap d2.len ⋆ P2) m :=
          sep_iff.mpr ⟨m2, r2, hu2, hdj2, hm2.2.2, hr2⟩
        exact hes1 (hC64 (by unfold lkExprMapMem at hM1; fperm hM1)
          (by unfold lkExprMapMem at hM2; fperm hM2))
      rw [ite_eq_right hes2, (h2.2 hes2).2.2.2.2.2.1] at hm2
      have hM2 : ((lkExprMapMem base d2.es d2.cap d2.len ⋆ lkExprMapSlotsMem d2.es d2.slots ⋆
          UnivDecodeBridgeWpBase.lkDecodeModel.rawSlack d2.es (d2.cap.toNat * 24)
            (Slab.allocCap (d2.cap.toNat * 24))) ⋆ P2) m :=
        sep_iff.mpr ⟨m2, r2, hu2, hdj2, hm2.2.2.2, hr2⟩
      have hEsEq : d1.es = d2.es := hC64 (by unfold lkExprMapMem at hM1; fperm hM1)
        (by unfold lkExprMapMem at hM2; fperm hM2)
      have hCapEq : d1.cap = d2.cap := hC64 (by unfold lkExprMapMem at hM1; fperm hM1)
        (by unfold lkExprMapMem at hM2; fperm hM2)
      have hLenEq : d1.slots.length = d2.slots.length := by rw [hm1.1, hm2.1, hCapEq]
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
      sfSafeExprPsetInv (H1, ext1) d1 → sfSafeExprPsetInv (H2, ext2) d2 →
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
              UnivDecodeBridgeWpBase.lkDecodeModel.rawSlack d2.es (d2.cap.toNat * 32)
                (Slab.allocCap (d2.cap.toNat * 32))) ⋆ P2) m :=
            sep_iff.mpr ⟨m2, r2, hu2, hdj2, hm2.2.2.2, hr2⟩
          have hEq : 0#64 = d2.es := hC64 (by unfold lkExprPsetMem at hM1; fperm hM1)
            (by unfold lkExprPsetMem at hM2; fperm hM2)
          exact absurd hEq.symm h0
      rw [(h1.1 hes1).2.2.1, (h2.1 hes2).2.2.1]
    · rw [ite_eq_right hes1, (h1.2 hes1).2.2.2.2.2.1] at hm1
      have hM1 : ((lkExprPsetMem base d1.es d1.cap d1.len ⋆ lkExprPsetSlotsMem d1.es d1.slots ⋆
          UnivDecodeBridgeWpBase.lkDecodeModel.rawSlack d1.es (d1.cap.toNat * 32)
            (Slab.allocCap (d1.cap.toNat * 32))) ⋆ P1) m :=
        sep_iff.mpr ⟨m1, r1, hu1, hdj1, hm1.2.2.2, hr1⟩
      have hes2 : d2.es ≠ 0#64 := fun h0 => by
        rw [ite_eq_left h0] at hm2
        have hM2 : (lkExprPsetMem base 0#64 d2.cap d2.len ⋆ P2) m :=
          sep_iff.mpr ⟨m2, r2, hu2, hdj2, hm2.2.2, hr2⟩
        exact hes1 (hC64 (by unfold lkExprPsetMem at hM1; fperm hM1)
          (by unfold lkExprPsetMem at hM2; fperm hM2))
      rw [ite_eq_right hes2, (h2.2 hes2).2.2.2.2.2.1] at hm2
      have hM2 : ((lkExprPsetMem base d2.es d2.cap d2.len ⋆ lkExprPsetSlotsMem d2.es d2.slots ⋆
          UnivDecodeBridgeWpBase.lkDecodeModel.rawSlack d2.es (d2.cap.toNat * 32)
            (Slab.allocCap (d2.cap.toNat * 32))) ⋆ P2) m :=
        sep_iff.mpr ⟨m2, r2, hu2, hdj2, hm2.2.2.2, hr2⟩
      have hEsEq : d1.es = d2.es := hC64 (by unfold lkExprPsetMem at hM1; fperm hM1)
        (by unfold lkExprPsetMem at hM2; fperm hM2)
      have hCapEq : d1.cap = d2.cap := hC64 (by unfold lkExprPsetMem at hM1; fperm hM1)
        (by unfold lkExprPsetMem at hM2; fperm hM2)
      have hLenEq : d1.slots.length = d2.slots.length := by rw [hm1.1, hm2.1, hCapEq]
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

public section

/-- Empty-cache init + heap monotonicity + same-memory transfer for `v2IndFull0TcTdOk plan`! -/
theorem v2IndFull0Tc_tdOk_props {plan : SfFVarStore} {budInd : VBudget} {envInd : Spec.VEnv}
    {lkenvTmp : LkEnv} {lps : List LkName} (rt pool : BitVec 64)
    (hPlanWf : ∀ tdPfxNm tdNgIdx, v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdNgIdx →
      v2TcFVarStoreWf lkKernelFreshName tdPfxNm 0 tdNgIdx plan)
    (hPlanS7 : v2FvStSort7 lps (fun i => (List.replicate lps.length 1).getD i 0) plan) :
    let tdOk := v2IndFull0TcTdOk plan budInd envInd lkenvTmp lps lkKernelFreshName
    -- Law 1: all 7 caches cleared
    (∀ H1 td1,
      (∀ s ∈ td1.c0.slots, s.st = 0#32) → (∀ s ∈ td1.c1.slots, s.st = 0#32) →
      (∀ s ∈ td1.c2.slots, s.st = 0#32) → (∀ s ∈ td1.c3.slots, s.st = 0#32) →
      (∀ s ∈ td1.c4.slots, s.st = 0#32) → (∀ s ∈ td1.s0.slots, s.st = 0#64) →
      (∀ s ∈ td1.s1.slots, s.st = 0#64) → tdOk H1 td1) ∧
    -- Law 2: heap monotonicity
    (∀ {H1 H2 ext1 stRaw envRaw td1 R1},
      sfSafeTcInv (H1, ext1) stRaw envRaw td1 → LkHeapWf H2 →
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag R1))) H1 H2 →
      tdOk H1 td1 → tdOk H2 td1) ∧
    -- Law 6: same-memory transfer
    (∀ {H1 H2 ext1 ext2 envRaw stRaw td1 td2 R3 R4 m},
      LkLiveHeapInv rt H1 m → LkLiveHeapInv rt H2 m →
      sfSafeTcInv (H1, ext1) stRaw envRaw td1 → sfSafeTcInv (H2, ext2) stRaw envRaw td2 →
      (td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ R3) m →
      (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ R4) m →
      tdOk H1 td1 → tdOk H2 td2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro H1 td1 hc0 hc1 hc2 hc3 hc4 hs0 hs1 tdPfxNm _ hNg
    exact ⟨plan, (fun _ _ h => h), hPlanWf tdPfxNm td1.ngIdx.toNat hNg, hPlanS7,
      v2TcSemCachesValidB_of_empty
        (fun e he => let ⟨s, hs, hEq⟩ := List.mem_map.mp he; hEq ▸ hc0 s hs)
        (fun e he => let ⟨s, hs, hEq⟩ := List.mem_map.mp he; hEq ▸ hc1 s hs)
        (fun e he => let ⟨s, hs, hEq⟩ := List.mem_map.mp he; hEq ▸ hc2 s hs)
        (fun e he => let ⟨s, hs, hEq⟩ := List.mem_map.mp he; hEq ▸ hc3 s hs)
        (fun e he => let ⟨s, hs, hEq⟩ := List.mem_map.mp he; hEq ▸ hc4 s hs)
        (fun e he => let ⟨s, hs, hEq⟩ := List.mem_map.mp he; hEq ▸ hs0 s hs)
        (fun e he => let ⟨s, hs, hEq⟩ := List.mem_map.mp he; hEq ▸ hs1 s hs)⟩
  · intro H1 H2 ext1 stRaw envRaw td1 R1 hTc1 hWf2 hle h1 tdPfxNm hPfx2 hNg
    have hleTd : LkHeapLeOn (HeapReach H1 (rcSupp td1.bag)) H1 H2 :=
      hle.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega
    obtain ⟨pfx0, _, hPfx0⟩ := hTc1.2.2.1
    have hPfx0' := liveNameIn_mono_on hleTd (heapClosed_reach H1 _) (TwoZoneReach.root (by
      simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega)) hPfx0
    have hEqP : pfx0 = tdPfxNm := liveNameIn_func hWf2 hPfx0' hPfx2; subst hEqP
    obtain ⟨fvSt, hLeP, hWfFv, hFv7, hC1⟩ := h1 pfx0 hPfx0 hNg
    exact ⟨fvSt, hLeP, hWfFv, hFv7, v2IndTcEng_cachesValidB_monoOn hTc1 hWf2 hleTd hC1⟩
  · intro H1 H2 ext1 ext2 envRaw stRaw td1 td2 R3 R4 m hLh1 hLh2 hTc1 hTc2 hmTd1 hmTd2 h1
      tdPfxNm hPfx2 hNg2
    obtain ⟨hNgPfx, hNgIdx, hc0, hc1, hc2, hc3, hc4, hs0, hs1⟩ :=
      pl_sameMem_td_eq hTc1 hTc2 hmTd1 hmTd2
    obtain ⟨mObj1, _, hRo1, hmO1⟩ := pl_liveHeap_ro hLh1
    obtain ⟨mObj2, _, hRo2, hmO2⟩ := pl_liveHeap_ro hLh2
    obtain ⟨pfx1, _, hPfx1⟩ := hTc1.2.2.1
    have hPfxEq : pfx1 = tdPfxNm := sameMem_name_det hRo1 hRo2 hmO1 hmO2 hPfx1 (hNgPfx ▸ hPfx2)
    subst hPfxEq
    obtain ⟨fvSt, hLeP, hWfFv, hFv7, hC1⟩ := h1 pfx1 hPfx1 (hNgIdx ▸ hNg2)
    have hMapTr : ∀ {mp1 mp2 : LkDecodeExprMapData},
        sfSafeExprMapInv (H1, ext1) mp1 → sfSafeExprMapInv (H2, ext2) mp2 →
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
        sfSafeExprPsetInv (H1, ext1) sp1 → sp1.slots = sp2.slots →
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
        (fun i => (List.replicate lps.length 1).getD i 0) lkKernelFreshName pfx1 0 td2.ngIdx.toNat
        fvSt H1 (lkDecodeTcToSfCaches td2) := by
      unfold v2TcSemCachesValidB lkDecodeTcToSfCaches UnivSafeSnapTcTotalBase.lkDecodeMapToSfMap
        UnivSafeSnapTcTotalBase.lkDecodePsetToSfPset at hC1 ⊢
      rw [← hNgIdx, ← hc0, ← hc1, ← hc2, ← hc3, ← hc4, ← hs0, ← hs1]; exact hC1
    refine ⟨fvSt, hLeP, hNgIdx ▸ hWfFv, hFv7, v2TcSemCachesValidB_transfer ?_ ?_ hC1'⟩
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

theorem v2IndFull0Tc_s3CacheReady_mono {plan : SfFVarStore} {budInd : VBudget} {envInd : Spec.VEnv}
    {lkenvTmp : LkEnv} {lps : List LkName} {H1 H2 : LkHeapMap} {ext1 : AllocMap}
    {rt pool stRaw envRaw lh : BitVec 64} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {R1 : Bag}
    (hPlanWf : ∀ tdPfxNm tdNgIdx, v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdNgIdx →
      v2TcFVarStoreWf lkKernelFreshName tdPfxNm 0 tdNgIdx plan)
    (hPlanS7 : v2FvStSort7 lps (fun i => (List.replicate lps.length 1).getD i 0) plan)
    (hTc : sfSafeTcInv (H1, ext1) stRaw envRaw td) (hLc : LiveLctxChainMemSafe H1 lctxN lh)
    (hWf2 : LkHeapWf H2)
    (hLe : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) R1))))) H1 H2)
    (hRdy : v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H1 envRaw
      ed lctxN td) :
    v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H2 envRaw
      ed lctxN td := by
  have hProps := v2IndFull0Tc_tdOk_props (plan := plan) (budInd := budInd) (envInd := envInd)
    (lkenvTmp := lkenvTmp) (lps := lps) rt pool hPlanWf hPlanS7
  obtain ⟨hTdNg1, ⟨pfx, hPfx1, hNg1⟩, hOr1⟩ := hRdy
  have hPfx2 : LiveNameIn H2 td.ngPfx pfx :=
    liveNameIn_mono_on hLe (heapClosed_reach H1 _) (TwoZoneReach.root (by
      simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega)) hPfx1
  exact ⟨v2ObsWire_tdNgenFresh_mono (R := bagAdd ed.bag R1) hLc
      (hLe.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega) hTdNg1,
    ⟨pfx, hPfx2, hNg1⟩, hOr1.imp_right (hProps.2.1 hTc hWf2 hLe)⟩

theorem v2IndFull0Tc_mem_s3CacheReady_transfer {plan : SfFVarStore} {budInd : VBudget}
    {envInd : Spec.VEnv} {lkenvTmp : LkEnv} {lps : List LkName}
    {rt pool envRaw stRaw lh : BitVec 64} {H1 H2 : LkHeapMap} {ext1 ext2 : AllocMap}
    {ed1 ed2 : LkDecodeEnvData} {td1 td2 : LkDecodeTcStateData}
    {lctxN1 lctxN2 : List (BitVec 64)} {R1 R2 R3 R4 : Mem 64 → Prop} {m : Mem 64}
    (hPlanWf : ∀ tdPfxNm tdNgIdx, v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdNgIdx →
      v2TcFVarStoreWf lkKernelFreshName tdPfxNm 0 tdNgIdx plan)
    (hPlanS7 : v2FvStSort7 lps (fun i => (List.replicate lps.length 1).getD i 0) plan)
    (hLh1 : LkLiveHeapInv rt H1 m) (hLh2 : LkLiveHeapInv rt H2 m)
    (hEnv1 : sfSafeEnvInv (H1, ext1) envRaw ed1) (hEnv2 : sfSafeEnvInv (H2, ext2) envRaw ed2)
    (hTc1 : sfSafeTcInv (H1, ext1) stRaw envRaw td1)
    (hTc2 : sfSafeTcInv (H2, ext2) stRaw envRaw td2)
    (hLc1 : LiveLctxChainMemSafe H1 lctxN1 lh) (hLc2 : LiveLctxChainMemSafe H2 lctxN2 lh)
    (hEd1 : (ed1.mem (H1, ext1) envRaw ⋆ R1) m) (hEd2 : (ed2.mem (H2, ext2) envRaw ⋆ R2) m)
    (hTd1 : (td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ R3) m)
    (hTd2 : (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ R4) m)
    (hRdy1 : v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H1 envRaw
      ed1 lctxN1 td1) :
    v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H2 envRaw
      ed2 lctxN2 td2 := by
  have hProps := v2IndFull0Tc_tdOk_props (plan := plan) (budInd := budInd) (envInd := envInd)
    (lkenvTmp := lkenvTmp) (lps := lps) rt pool hPlanWf hPlanS7
  obtain ⟨hTdNg1, ⟨pfx1, hPfx1, hNg1⟩, hOr1⟩ := hRdy1
  have hNg2 := v2ObsWire_mem_tdNgenFresh_transfer hLh1 hLh2 hTc2 hLc1 hLc2 hTd1 hTd2 hTdNg1
  have hEdEq := v2ObsWire_mem_envData_eq hEnv1 hEnv2 hEd1 hEd2
  have hTdEq := v2ObsWire_mem_tdEnvVer_eq hTd1 hTd2
  obtain ⟨hNgPfx, hNgIdx, _⟩ := pl_sameMem_td_eq hTc1 hTc2 hTd1 hTd2
  obtain ⟨mObj1, _, hRo1, hmO1⟩ := pl_liveHeap_ro hLh1
  obtain ⟨mObj2, _, hRo2, hmO2⟩ := pl_liveHeap_ro hLh2
  obtain ⟨pfx2, _, hPfx2⟩ := hTc2.2.2.1
  have hPfxEq : pfx1 = pfx2 := sameMem_name_det hRo1 hRo2 hmO1 hmO2 hPfx1 (hNgPfx ▸ hPfx2)
  refine ⟨hNg2, ⟨pfx2, hPfx2, hPfxEq ▸ hNgIdx ▸ hNg1⟩, ?_⟩
  rcases hOr1 with hStale | hOk
  · exact Or.inl (by rw [← hTdEq, ← hEdEq.2.2.1]; exact hStale)
  · exact Or.inr (hProps.2.2 hLh1 hLh2 hTc1 hTc2 hTd1 hTd2 hOk)

/-- Direct open-`Δ` enter bridge on ANY `fvSt` extending `plan` (NO `v2IndTcEngS3ExtendFvSt`
needed because `plan` ALREADY contains every `lctxN` binder + the `2^32` sentinel!). -/
theorem v2IndFull0Tc_fvSt_enter_ok {plan fvSt : SfFVarStore} {budInd : VBudget} {envInd : Spec.VEnv}
    {lkenvTmp : LkEnv} {lps : List LkName} {H : LkHeapMap} {lctxN : List (BitVec 64)}
    {lh : BitVec 64} {Δ : VLCtx}
    (hcl : envInd.Closed) (hLkNi : UnivV2TcTriadCloseInv.v2TcLkEnvNonIndBound8 lkenvTmp)
    (hLeP : SfFVarStore.Le plan fvSt)
    (hMatchP : v2ObsLctxMatchesPlan plan H lctxN)
    (hLctxOk : v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps lkKernelFreshName H lctxN lh Δ) :
    let v1 := fun i => (List.replicate lps.length 1).getD i 0
    v2LiveVLCtxMatchesStore fvSt H lh Δ.entries.length ∧
    SfCtxCompatCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp lps v1
      fvSt Δ ∧
    v2CtxCompatCastB budInd envInd lkenvTmp lps v1 fvSt Δ := by
  intro v1
  have hAgree : ∀ id tyE, v2ObsLctxFvarTy H lctxN id tyE → fvSt id = some (.cdecl tyE) :=
    fun id tyE h => hLeP id _ (hMatchP id tyE h)
  have hMatches : v2LiveVLCtxMatchesStore fvSt H lh Δ.entries.length := by
    have go : ∀ {ns : List (BitVec 64)} {p : BitVec 64} {es : List (Option LkName × VLocalDecl)},
        (∀ q ∈ ns, q ∈ lctxN) →
        (∀ entry ∈ es, match entry.2 with | .vlam _ => True | .vlet _ _ => False) →
        LiveLctxChainMemSafe H ns p →
        LiveVLCtxChainWfCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False)
          lkenvTmp lps v1 H p es →
        v2LiveVLCtxMatchesStore fvSt H p es.length := by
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
  have hCompatB : v2CtxCompatCastB budInd envInd lkenvTmp lps v1 fvSt Δ := by
    have hFreshOfNd : ∀ {fid : LkName} {ld : VLocalDecl} {tl : List (Option LkName × VLocalDecl)},
        VLCtx.FVarsNodup ((some fid, ld) :: tl) →
        UnivTcDefEqStructWpBase.vLCtxFreshFVar ⟨tl⟩ fid := fun hnd => hnd.1
    have go : ∀ {ns : List (BitVec 64)} {p : BitVec 64} {es : List (Option LkName × VLocalDecl)},
        (∀ q ∈ ns, q ∈ lctxN) → VLCtx.FVarsNodup es →
        (∀ entry ∈ es, match entry.2 with | .vlam _ => True | .vlet _ _ => False) →
        LiveLctxChainMemSafe H ns p →
        LiveVLCtxChainWfCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False)
          lkenvTmp lps v1 H p es →
        v2CtxCompatCastB budInd envInd lkenvTmp lps v1 fvSt ⟨es⟩ := by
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
  exact ⟨hMatches, hCompatB.1, hCompatB⟩

end


#assert_std3 s3PlanPosBinders
#assert_std3 s3PlanPeelParams
#assert_std3 s3PlanFieldLoop
#assert_std3 s3PlanCtors
#assert_std3 s3PlanOfList
#assert_std3 s3PlanFull
#assert_std3 s3Plan_posBinders_spec
#assert_std3 s3Plan_peelParams_sort6
#assert_std3 s3Plan_fieldLoop_spec
#assert_std3 s3Plan_ctors_spec
#assert_std3 s3Plan_ofList_lookup
#assert_std3 s3Plan_ofList_sentinel
#assert_std3 s3Plan_ofList_wf
#assert_std3 s3Plan_full_wf
#assert_std3 v2IndFull0TcTdOk
#assert_std3 v2IndFull0TcS3CacheReady
#assert_std3 v2ObsLctxMatchesPlan
#assert_std3 pl_lctx_lh_reach
#assert_std3 pl_lctxFvarTy_back
#assert_std3 pl_s3LctxOk_mono
#assert_std3 pl_ngenOk_any_idx
#assert_std3 v2IndFull0Tc_tdOk_props
#assert_std3 v2IndFull0Tc_s3CacheReady_mono
#assert_std3 v2IndFull0Tc_mem_s3CacheReady_transfer
#assert_std3 v2IndFull0Tc_fvSt_enter_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcPlan
