/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferLeaf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferApp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferLam
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferPi
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferLet
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Cache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2CacheIns
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 18h: Cut Step #1 (`lean__tc_infer_type_core`)
(`SingleFile/UnivV2Tc4Part2InferCut`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Proves **`v2Cut_inferTypeCore`**: advances the 1st conjunct of `v2SemCutAt`
(`lean__tc_infer_type_core`) from fuel bound `fl` to `fl + 1` at `kBudget 0 (fl + 1) 0 0`,
combining `v2Sem_hasLooseBvars_ok`, `v2_scopedRecDepthEnter`/`Exit`, `v2Sem_syncEnv_ok`,
`c0`/`c1` cache lookup (`v2Sem_mapFind_ok` + `v2SemInferRel_of_mapFind`) & insert
(`v2Sem_mapInsert_ok` + `v2SemInferRel_to_mapEntryValid`), `.sort u` (`v2Sem_checkLevel_ne0_ok` +
`v2Sem_levelMkSucc_ok` + `v2Sem_exprMkSort_ok`), and all 6 tag ranks (`v2Rank_inferFvar`,
`v2Rank_inferConstant`, `v2Rank_inferApp`, `v2Rank_inferLambda`, `v2Rank_inferPi`,
`v2Rank_inferLet`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferCut

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open Runtime.LeanObj Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Name Core.Expr Core.Level Core.ProofsTwoZone
open UnivV2Tc4Part2PolyRel
open Env.Spec
open TypeChecker.Spec TypeChecker.Infer TypeChecker.EngineProofs
open TypeChecker.EngineWpCore TypeChecker.EngineWpCore2 TypeChecker.EngineWpInfer
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open UnivHeapDen hiding LkHeapDen
open UnivAlgLctxWpBind (LkBindingDecl lkLctxMkBindingFold)
open UnivTcFullCicBase (lkExprLC LkExprLevelsBound TcCastMeta)
open UnivTcInferCastBWpBase (TrExprCastB)
open UnivTcCicEnvWpInv (SfCacheSlot)
open UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp heapReach_mono_root LiveLvlsIn)
open UnivTcDefEqDeltaWpBase (LkHeapExt LkLiveObjAtH liveExprIn_liveObjAtH)
open UnivTcTotalTermBase (MsStep msStep_trans msStep_of_heapExt RcReachMs ObjVecTok)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivV2TcTriadCloseInv (lkExprNoFVar lkExprFVarsGenFresh v2TcLkEnvNonIndBound8
  v2TcEnvNoKernelHookShadow)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData vExprLevelEquiv_refl)
open UnivV2Tc4DischargeMetaCr (V2NonIndGEnvState)
open UnivV2Tc4DischargeInv (v2TcFVarStoreWf)
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lower1
open UnivV2Tc4Part2Cache
open UnivV2Tc4Part2CacheIns
open UnivV2Tc4Part2Lower2
open UnivV2Tc4Part2Lower3
open UnivV2Tc4Part2Core
open UnivV2Tc4Part2Comb
open UnivV2Tc4Part2InferMeta
open UnivV2Tc4Part2Infer1
open UnivV2Tc4Part2InferLeaf
open UnivV2Tc4Part2InferApp
open UnivV2Tc4Part2InferLamMeta (v2_hasTypeCastB_sort_le7)
open UnivV2Tc4Part2InferLam
open UnivV2Tc4Part2InferPiMeta (v2Ipi_liveLevel_liveObjAtH)
open UnivV2Tc4Part2InferPi
open UnivV2Tc4Part2InferLet
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2InferCut leaked arch imports: {arch.toList}"

local macro "mext" : tactic =>
  `(tactic| (dsimp only [lkTcFullRecMod, lkTcFullRecExterns]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

local macro "mfn" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem ic_supp_add1 {R_env R : BitVec 64 → Nat} {x q : BitVec 64}
    (h : rcSupp (rcFull R_env R) q) : rcSupp (rcFull R_env (rcAdd1 R x)) q := by
  unfold rcSupp rcFull at h ⊢; unfold rcAdd1; split <;> omega

private theorem msStep_drop_add1 {R_env R : BitVec 64 → Nat} {x : BitVec 64} {H0 H1 : LkHeapMap}
    (h : MsStep R_env (rcAdd1 R x) H0 H1) : MsStep R_env R H0 H1 :=
  h.anti (heapReach_mono_root fun _ hq => ic_supp_add1 hq)

private theorem reach_add1_root {R_env R : BitVec 64 → Nat} {H : LkHeapMap} {x : BitVec 64} :
    RcReachMs R_env (rcAdd1 R x) H x :=
  TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp; omega)

private theorem ic_live_full {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH H q := by
  rcases hm with ⟨H_sub, _, _, _, H_real, cs, R_pin, R_ext, _, ngPfx, _, _, _, hH, _,
    _, _, _, _, _, _, hSub, _, _, _, _, _, _, _, _, _, _, _, hLive, _⟩
  intro q hq
  have hqTot : rcSupp (fun p => (UnivTcTotalTermEnv.msLocRc dyn cs R_pin ngPfx p + R_ext p) +
      rcFull cfg.R_env R p) q := by unfold rcSupp at hq ⊢; dsimp only; omega
  rw [hH]; apply UnivMpzBoundLeReach.lkLiveObjAtH_mask_iff.mpr
  rcases hLive q hqTot with h0 | hsc | ⟨o, ho⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl hsc)
  · exact Or.inr (Or.inr ⟨o, hSub.2.2.2 q o (TwoZoneReach.root hqTot) ho⟩)

private theorem callStep_of_heapExt {cfg Δ fvSt dyn R H1 H2} (h : LkHeapExt H1 H2) :
    v2SemCallStep cfg Δ fvSt fvSt dyn dyn R H1 H2 :=
  ⟨fun _ _ h0 => h0, fun _ _ h0 _ => h0, msStep_of_heapExt h, rfl, rfl, rfl, rfl, rfl⟩

private theorem callStep_of_msStep {cfg Δ fvSt dyn R H1 H2} (h : MsStep cfg.R_env R H1 H2) :
    v2SemCallStep cfg Δ fvSt fvSt dyn dyn R H1 H2 :=
  ⟨fun _ _ h0 => h0, fun _ _ h0 _ => h0, h, rfl, rfl, rfl, rfl, rfl⟩

private theorem ic_fvarsFresh_of_inStore {pfx0 pfx ng0 ngIdx fvSt}
    (hWfFv : v2TcFVarStoreWf pfx0 pfx ng0 ngIdx fvSt) :
    ∀ {eE : LkExpr}, tcNoLitProjMData eE = true →
      (∀ id, v2LkExprHasFVar id eE → fvSt id ≠ none) →
      lkExprFVarsGenFresh pfx ngIdx eE ∧
        (lkExprNoFVar eE = false → ¬ lkExprFVarsGenFresh pfx0 ng0 eE) := by
  intro eE; induction eE with
  | bvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro _ _; exact ⟨trivial, fun h => by simp [lkExprNoFVar] at h⟩
  | fvar id =>
    intro _ hin
    have hne := hin id rfl
    cases hfv : fvSt id with
    | none => exact absurd hfv hne
    | some d => exact ⟨(hWfFv id d hfv).2, fun _ => (hWfFv id d hfv).1⟩
  | app f a ihf iha =>
    intro hNo hin; simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    have hf := ihf hNo.1 fun id h => hin id (Or.inl h)
    have ha := iha hNo.2 fun id h => hin id (Or.inr h)
    refine ⟨⟨hf.1, ha.1⟩, fun hnf hfr => ?_⟩
    simp only [lkExprNoFVar, Bool.and_eq_false_iff] at hnf
    rcases hnf with hf0 | ha0
    · exact hf.2 hf0 hfr.1
    · exact ha.2 ha0 hfr.2
  | lam _ d b _ ihd ihb | forallE _ d b _ ihd ihb =>
    intro hNo hin; simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    have hd := ihd hNo.1 fun id h => hin id (Or.inl h)
    have hb := ihb hNo.2 fun id h => hin id (Or.inr h)
    refine ⟨⟨hd.1, hb.1⟩, fun hnf hfr => ?_⟩
    simp only [lkExprNoFVar, Bool.and_eq_false_iff] at hnf
    rcases hnf with hd0 | hb0
    · exact hd.2 hd0 hfr.1
    · exact hb.2 hb0 hfr.2
  | letE _ t v b _ iht ihv ihb =>
    intro hNo hin; simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    have ht := iht hNo.1.1 fun id h => hin id (Or.inl h)
    have hv := ihv hNo.1.2 fun id h => hin id (Or.inr (Or.inl h))
    have hb := ihb hNo.2 fun id h => hin id (Or.inr (Or.inr h))
    refine ⟨⟨ht.1, hv.1, hb.1⟩, fun hnf hfr => ?_⟩
    simp only [lkExprNoFVar, Bool.and_eq_false_iff] at hnf
    rcases hnf with (ht0 | hv0) | hb0
    · exact ht.2 ht0 hfr.1
    · exact hv.2 hv0 hfr.2.1
    · exact hb.2 hb0 hfr.2.2
  | mdata _ _ _ | proj _ _ _ _ => intro hNo; simp [tcNoLitProjMData] at hNo

private theorem ic_sort_inferRel {bud env lkenv lps v fvSt io uE u'}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hvPos : ∀ i < lps.length, 1 ≤ v i)
    (hu' : lkLevelToVLevel lps uE = some u')
    (hIo0 : io = false → u'.eval v ≤ 6) :
    v2SemInferRel bud env lkenv lps v fvSt io (.sort uE) (.sort (.succ uE)) := by
  have huWf : u'.WF lps.length := Spec.lkLevelToVLevel_wf hu'
  have hsu : lkLevelToVLevel lps (.succ uE) = some (.succ u') := by
    simp only [lkLevelToVLevel, hu']; rfl
  refine ⟨rfl, rfl, ⟨Or.inr ⟨.succ uE, rfl⟩, fun _ => trivial⟩,
    v2FVarSuppRel_of_noFVar_r rfl,
    fun _ u1 hEq => by injection hEq with h; rw [h],
    fun hio0 => ?_, fun _ => ?_⟩
  · have hu6 : u'.eval v ≤ 6 := hIo0 hio0
    refine ⟨trivial, fun _ => ⟨.sort u', .sort hu', .sort hu'⟩,
      fun _ _ _ _ => ⟨.sort u', .sort hu', .sort hu'⟩, fun Δ e' _ _ htr => ?_⟩
    cases htr with
    | @sort _ _ u1 hu1 =>
      have hEq : u1 = u' := Option.some.inj (hu1.symm.trans hu'); subst u1
      refine ⟨.sort hu', .sort (.succ u'), .succ (.succ u'), .sort hsu, .sort hsu,
        huWf, by change u'.eval v + 1 + 1 ≤ 8; omega,
        .sortDF huWf huWf (fun _ => rfl) (by change u'.eval v + 1 ≤ 8; omega),
        .sortDF huWf huWf (fun _ => rfl) (by change u'.eval v + 1 + 1 ≤ 8; omega)⟩
  · intro Δ e' T hwf _ htr _ hT
    cases htr with
    | @sort _ _ u1 hu1 =>
      have hEq : u1 = u' := Option.some.inj (hu1.symm.trans hu'); subst u1
      have hu7 : u'.eval v ≤ 7 := v2_hasTypeCastB_sort_le7 G hvPos hwf hT
      exact ⟨.sort (.succ u'), .sort (.succ u'), .sort hsu, .sort hsu, vExprLevelEquiv_refl _,
        .sortDF huWf huWf (fun _ => rfl) (by change u'.eval v + 1 ≤ 8; omega),
        fun hns => absurd rfl (hns (.succ uE))⟩

private theorem ic_afterR {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext nStep}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 : LkHeapMap} {R0 : BitVec 64 → Nat}
      {A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {m0 : Mem 64},
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
      {A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {m0 : Mem 64},
      extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    {fvSt dyn0 H R A F Δ k1 e io eE m0} {Q : Post tExpE}
    (hm0 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn0 H R A F Δ k1 m0)
    (hCp : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hNo : tcNoLitProjMData eE = true)
    (hFvInE : ∀ id, v2LkExprHasFVar id eE → Δ.lookupFVar id ≠ none)
    (hIo1 : io = true → v2Sort7OrBareSort lps v eE ∧
      ((∃ e' T, TrExprS env cfg.lkenv lps Δ eE e' ∧
          TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
            Δ eE e' ∧
          HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            Δ.toVCtx e' T) ∨
        ∃ uE u', eE = .sort uE ∧ lkLevelToVLevel lps uE = some u'))
    (hExitFail : ∀ {fvSt' dyn' H' m'} ec,
      v2SemCallStep cfg Δ fvSt fvSt' dyn0 dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ k1 m' →
      scopedRecDepthExit cfg.tc (fun m'' => Q (false, 0#64, ec, ()) m'') m')
    (hExitOk : ∀ {fvSt' dyn' H' m'} r tyE,
      v2SemCallStep cfg Δ fvSt fvSt' dyn0 dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 R r) A F Δ k1 m' →
      LiveExprIn H' r tyE → v2SemInferRel bud env cfg.lkenv lps v fvSt' io eE tyE →
      scopedRecDepthExit cfg.tc (fun m'' => Q (true, r, 0#32, ()) m'') m')
    {fvSt' dyn' H' m'} (r : BitVec 64) (tyE : LkExpr)
    (hst' : v2SemCallStep cfg Δ fvSt fvSt' dyn0 dyn' R H H')
    (hFv' : v2FvStSort7 lps v fvSt')
    (hm' : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
      H' (rcAdd1 R r) A F Δ k1 m')
    (hrL : LiveExprIn H' r tyE)
    (hRel : v2SemInferRel bud env cfg.lkenv lps v fvSt' io eE tyE) :
    cCall1 (lkTcFullStepPrev Γext nStep) "lk_expr_map_insert" t5 i32
      (cfg.rt, cfg.pool, (if io = true then SfCacheSlot.inferOnly else .infer).addr cfg.st,
        e, r, ())
      (fun ins m5 =>
        if ins = 2#32 then
          mTcFailOom (lkTcFullStepPrev Γext nStep) cfg.tc
            (fun ec => cDec (lkTcFullStepPrev Γext nStep) cfg.rt r
              (scopedRecDepthExit cfg.tc (fun m'' => Q (false, 0#64, ec, ()) m''))) m5
        else scopedRecDepthExit cfg.tc (fun m'' => Q (true, r, 0#32, ()) m'') m5) m' := by
  have he' : LiveExprIn H' e eE :=
    liveExprIn_mono_on hst'.2.2.1 (heapClosed_reach H _) hRe he
  have hInE' : ∀ id, v2LkExprHasFVar id eE → fvSt' id ≠ none := fun id hid =>
    v2Tc4_lookupFVar_in_store hm' id (hFvInE id hid)
  have hwfC' : CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      lps.length v Δ.toVCtx := by
    rcases hm' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwfC, _⟩
    exact hwfC
  have hCp' := v2CtxCompatCastB_of_callStep hst' hCp
  have hTyFresh : ∀ {pfx ngIdx}, v2TcFVarStoreWf pfx0 pfx ng0 ngIdx fvSt' →
      lkExprFVarsGenFresh pfx ngIdx tyE := fun hwfSt => by
    cases io with
    | false =>
      obtain ⟨e', htrE, _⟩ := (hRel.2.2.2.2.2.1 rfl).2.2.1 Δ hwfC' (fun _ => hCp') hFvInE
      obtain ⟨_, r', _, htrR, _, _, _, _, _⟩ :=
        (hRel.2.2.2.2.2.1 rfl).2.2.2 Δ e' hwfC' (fun _ => hCp') htrE
      exact (v2Tc4_fvarsFresh_of_trExprS hwfSt
        (v2Tc4_lookupFVar_in_store hm') hRel.1 htrR).1
    | true =>
      rcases (hIo1 rfl).2 with ⟨e', T, htrE, hcbE, hTE⟩ | ⟨u0, _, hEqS, _⟩
      · obtain ⟨r', _, htrR, _, _, _, _⟩ :=
          hRel.2.2.2.2.2.2 rfl Δ e' T hwfC' (fun _ => hCp') htrE hcbE hTE
        exact (v2Tc4_fvarsFresh_of_trExprS hwfSt
          (v2Tc4_lookupFVar_in_store hm') hRel.1 htrR).1
      · rw [hRel.2.2.2.2.1 rfl u0 hEqS]; trivial
  dsimp only [cCall1]
  refine v2_cCall_clean (ex := Extern.mk "lk_expr_map_insert" t5 [i32])
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm')
    (v2Sem_mapInsert_ok (slot := if io = true then .inferOnly else .infer)
      hm' extMono extFramed he' hrL
      (fun {_ _} _ hwfSt =>
        v2SemInferRel_to_mapEntryValid hNo
          (ic_fvarsFresh_of_inStore hwfSt hNo hInE').1
          (hTyFresh hwfSt) hRel)
      fun ins H3 m3 hst3 hm3 hD3 => ?_)
  dsimp only; have hm3' := hm3 hD3
  have hst03 := v2SemCallStep_trans (v2Sem_to_noDangling hm0) (ic_live_full hm0) hst'
    (callStep_of_msStep (msStep_drop_add1 hst3))
  by_cases hi2 : ins = 2#32
  · rw [ite_eq_left hi2]
    refine v2_mTcFailOom (extInv := extInv) hClean extMono hm3'
      fun ec H4 m4 dyn4 hext4 hdy4 hm4 => ?_
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm4)
      (v2Sem_dec_ok (extInv := extInv) hm4 extMono extFramed
        fun _ H5 m5 hst5 hm5 hD5 => ?_)
    have hst35 := msStep_trans (v2Sem_to_noDangling hm3')
      (fun q hq => ic_live_full hm3' q (ic_supp_add1 hq))
      (msStep_of_heapExt hext4) hst5
    exact hExitFail ec
      ⟨hst03.1, hst03.2.1,
       msStep_trans (v2Sem_to_noDangling hm0) (ic_live_full hm0) hst03.2.2.1 hst35,
       hdy4.1.trans hst03.2.2.2.1, hdy4.2.1.trans hst03.2.2.2.2.1,
       hdy4.2.2.2.1.trans hst03.2.2.2.2.2.1, hdy4.2.2.2.2.1.trans hst03.2.2.2.2.2.2.1,
       hdy4.2.2.2.2.2.1.trans hst03.2.2.2.2.2.2.2⟩ hFv' (hm5 hD5)
  · rw [ite_eq_right hi2]
    exact hExitOk r tyE hst03 hFv' hm3'
      (liveExprIn_mono_on hst3 (heapClosed_reach H' _) reach_add1_root hrL) hRel

private theorem ic_mkSort {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext nStep}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hvPos : ∀ i < lps.length, 1 ≤ v i)
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 : LkHeapMap} {R0 : BitVec 64 → Nat}
      {A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {m0 : Mem 64},
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
      {A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {m0 : Mem 64},
      extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    {fvSt dyn0 H R A F Δ k1 e io uE uP m0} {Q : Post tExpE} {slot : SfCacheSlot}
    (hm0 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn0 H R A F Δ k1 m0)
    (hFv7 : v2FvStSort7 lps v fvSt) (hdbU : uE.DepthBounded)
    (hIo0 : io = false → v2Sort6Bound lps v (.sort uE) ∧ dyn0.lpP ≠ 0#64 ∧
      LkExprLevelsBound (fun u => u ≤ 8) bud env lps v (.sort uE) ∧
      ∀ id, v2LkExprHasFVar id (.sort uE) → Δ.lookupFVar id ≠ none)
    (hOnErrR : ∀ {fvSt' dyn' H' m'} ec,
      v2SemCallStep cfg Δ fvSt fvSt' dyn0 dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ k1 m' →
      cDec (lkTcFullStepPrev Γext nStep) cfg.rt 1#64
        (scopedRecDepthExit cfg.tc (fun m'' => Q (false, 0#64, ec, ()) m'')) m')
    (hAfterR : ∀ {fvSt' dyn' H' m'} r tyE,
      v2SemCallStep cfg Δ fvSt fvSt' dyn0 dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 R r) A F Δ k1 m' →
      LiveExprIn H' r tyE → v2SemInferRel bud env cfg.lkenv lps v fvSt' io (.sort uE) tyE →
      cCall1 (lkTcFullStepPrev Γext nStep) "lk_expr_map_insert" t5 i32
        (cfg.rt, cfg.pool, slot.addr cfg.st, e, r, ())
        (fun ins m5 =>
          if ins = 2#32 then
            mTcFailOom (lkTcFullStepPrev Γext nStep) cfg.tc
              (fun ec => cDec (lkTcFullStepPrev Γext nStep) cfg.rt r
                (scopedRecDepthExit cfg.tc (fun m'' => Q (false, 0#64, ec, ()) m''))) m5
          else scopedRecDepthExit cfg.tc (fun m'' => Q (true, r, 0#32, ()) m'') m5) m')
    {dyn3 H3 m3 u'}
    (hst03 : v2SemCallStep cfg Δ fvSt fvSt dyn0 dyn3 R H H3)
    (huL3 : LiveLevelIn H3 uP uE) (hu' : lkLevelToVLevel lps uE = some u')
    (hm3 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn3 H3 R A F Δ k1 m3) :
    cInc (lkTcFullStepPrev Γext nStep) uP
      (cCall1 (lkTcFullStepPrev Γext nStep) "lk_level_mk_succ" t2 i64 (cfg.rt, uP, ())
        (fun su => mAdoptExpr (lkTcFullStepPrev Γext nStep) cfg.tc su
          (fun ec => cDec (lkTcFullStepPrev Γext nStep) cfg.rt 1#64
            (scopedRecDepthExit cfg.tc (fun m'' => Q (false, 0#64, ec, ()) m'')))
          (fun suOk => cCall1 (lkTcFullStepPrev Γext nStep) "lk_expr_mk_sort" t2 i64
            (cfg.rt, suOk, ())
            (fun tRaw => mAdoptExpr (lkTcFullStepPrev Γext nStep) cfg.tc tRaw
              (fun ec => cDec (lkTcFullStepPrev Γext nStep) cfg.rt 1#64
                (cDec (lkTcFullStepPrev Γext nStep) cfg.rt 1#64
                  (scopedRecDepthExit cfg.tc (fun m'' => Q (false, 0#64, ec, ()) m''))))
              (fun tOk => cDec (lkTcFullStepPrev Γext nStep) cfg.rt 1#64
                (cDec (lkTcFullStepPrev Γext nStep) cfg.rt 1#64
                  (cCall1 (lkTcFullStepPrev Γext nStep) "lk_expr_map_insert" t5 i32
                    (cfg.rt, cfg.pool, slot.addr cfg.st, e, tOk, ())
                    (fun ins m5 =>
                      if ins = 2#32 then
                        mTcFailOom (lkTcFullStepPrev Γext nStep) cfg.tc
                          (fun ec => cDec (lkTcFullStepPrev Γext nStep) cfg.rt tOk
                            (scopedRecDepthExit cfg.tc
                              (fun m'' => Q (false, 0#64, ec, ()) m''))) m5
                      else scopedRecDepthExit cfg.tc
                        (fun m'' => Q (true, tOk, 0#32, ()) m'') m5)))))))) m3 := by
  dsimp only [cInc, cCall1]
  refine v2_cCall_clean (ex := Extern.mk "lk_inc" t1 [])
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm3)
    (v2Sem_inc_ok hm3 extMono (v2Ipi_liveLevel_liveObjAtH huL3)
      fun H4 m4 hext4 hm4 hD4 => ?_)
  have hm4' := hm4 hD4
  have hst04 := v2SemCallStep_trans (v2Sem_to_noDangling hm0) (ic_live_full hm0) hst03
    (callStep_of_heapExt hext4)
  refine v2_cCall_clean (ex := Extern.mk "lk_level_mk_succ" t2 [i64])
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm4')
    (v2Sem_levelMkSucc_ok hm4' extMono extFramed (liveLevelIn_mono hext4.1 huL3) hdbU
      fun su H5 m5 hst5 hm5 hsuL hD5 => ?_)
  dsimp only; have hm5' := hm5 hD5
  have hst05 := v2SemCallStep_trans (v2Sem_to_noDangling hm0) (ic_live_full hm0) hst04
    (callStep_of_msStep hst5)
  refine v2_mAdoptExpr (extInv := extInv) hClean extMono hm5'
    (fun ec H6 m6 dyn6 _ hext6 hdy6 hm6 =>
      hOnErrR ec
        ⟨hst05.1, hst05.2.1,
         msStep_trans (v2Sem_to_noDangling hm0) (ic_live_full hm0) hst05.2.2.1
           (msStep_of_heapExt hext6),
         hdy6.1.trans hst05.2.2.2.1, hdy6.2.1.trans hst05.2.2.2.2.1,
         hdy6.2.2.2.1.trans hst05.2.2.2.2.2.1, hdy6.2.2.2.2.1.trans hst05.2.2.2.2.2.2.1,
         hdy6.2.2.2.2.2.1.trans hst05.2.2.2.2.2.2.2⟩ hFv7 hm6)
    (fun hsuNe hm5Ok => ?_)
  obtain ⟨hsuL5, hdbSu⟩ := hsuL hsuNe
  refine v2_cCall_clean (ex := Extern.mk "lk_expr_mk_sort" t2 [i64])
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm5Ok)
    (v2Sem_exprMkSort_ok hm5Ok extMono extFramed hsuL5 hdbSu
      fun tRaw H6 m6 hst6 hm6 htL hD6 => ?_)
  dsimp only; have hm6' := hm6 hD6
  have hst06 := v2SemCallStep_trans (v2Sem_to_noDangling hm0) (ic_live_full hm0) hst05
    (callStep_of_msStep hst6)
  refine v2_mAdoptExpr (extInv := extInv) hClean extMono hm6'
    (fun ec H7 m7 dyn7 _ hext7 hdy7 hm7 => by
      dsimp only [cDec]
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm7)
        (v2Sem_dec_scalar_ok hm7 fun _ _ =>
          hOnErrR ec
            ⟨hst06.1, hst06.2.1,
             msStep_trans (v2Sem_to_noDangling hm0) (ic_live_full hm0) hst06.2.2.1
               (msStep_of_heapExt hext7),
             hdy7.1.trans hst06.2.2.2.1, hdy7.2.1.trans hst06.2.2.2.2.1,
             hdy7.2.2.2.1.trans hst06.2.2.2.2.2.1,
             hdy7.2.2.2.2.1.trans hst06.2.2.2.2.2.2.1,
             hdy7.2.2.2.2.2.1.trans hst06.2.2.2.2.2.2.2⟩ hFv7 hm7))
    (fun htNe hm6Ok => ?_)
  dsimp only [cDec]
  refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm6Ok)
    (v2Sem_dec_scalar_ok hm6Ok fun _ _ => ?_)
  refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm6Ok)
    (v2Sem_dec_scalar_ok hm6Ok fun _ _ =>
      hAfterR tRaw (.sort (.succ uE)) hst06 hFv7 hm6Ok (htL htNe)
        (ic_sort_inferRel G hvPos hu' fun hio0 => (hIo0 hio0).1 u' hu'))

private theorem ic_afterT {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext nStep}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    {fvSt dyn0 H R A F Δ k1 e io eE} {Q : Post tExpE} {slot : SfCacheSlot}
    (hOnErrR : ∀ {fvSt' dyn' H' m'} ec,
      v2SemCallStep cfg Δ fvSt fvSt' dyn0 dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ k1 m' →
      cDec (lkTcFullStepPrev Γext nStep) cfg.rt 1#64
        (scopedRecDepthExit cfg.tc (fun m'' => Q (false, 0#64, ec, ()) m'')) m')
    (hAfterR : ∀ {fvSt' dyn' H' m'} r tyE,
      v2SemCallStep cfg Δ fvSt fvSt' dyn0 dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 R r) A F Δ k1 m' →
      LiveExprIn H' r tyE → v2SemInferRel bud env cfg.lkenv lps v fvSt' io eE tyE →
      cCall1 (lkTcFullStepPrev Γext nStep) "lk_expr_map_insert" t5 i32
        (cfg.rt, cfg.pool, slot.addr cfg.st, e, r, ())
        (fun ins m5 =>
          if ins = 2#32 then
            mTcFailOom (lkTcFullStepPrev Γext nStep) cfg.tc
              (fun ec => cDec (lkTcFullStepPrev Γext nStep) cfg.rt r
                (scopedRecDepthExit cfg.tc (fun m'' => Q (false, 0#64, ec, ()) m''))) m5
          else scopedRecDepthExit cfg.tc (fun m'' => Q (true, r, 0#32, ()) m'') m5) m') :
    ∀ (ok : Bool) (t : BitVec 64) (err : BitVec 32) {fvSt' dyn' H' m'},
      v2SemCallStep cfg Δ fvSt fvSt' dyn0 dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if ok = true then rcAdd1 R t else R) A F Δ k1 m' →
      (ok = true → ∃ tyE, LiveExprIn H' t tyE ∧
        v2SemInferRel bud env cfg.lkenv lps v fvSt' io eE tyE) →
      (if ok = false then
        cDec (lkTcFullStepPrev Γext nStep) cfg.rt 1#64
          (scopedRecDepthExit cfg.tc (fun m'' => Q (false, 0#64, err, ()) m'')) m'
      else cDec (lkTcFullStepPrev Γext nStep) cfg.rt 1#64
        (cCall1 (lkTcFullStepPrev Γext nStep) "lk_expr_map_insert" t5 i32
          (cfg.rt, cfg.pool, slot.addr cfg.st, e, t, ())
          (fun ins m5 =>
            if ins = 2#32 then
              mTcFailOom (lkTcFullStepPrev Γext nStep) cfg.tc
                (fun ec => cDec (lkTcFullStepPrev Γext nStep) cfg.rt t
                  (scopedRecDepthExit cfg.tc (fun m'' => Q (false, 0#64, ec, ()) m''))) m5
            else scopedRecDepthExit cfg.tc (fun m'' => Q (true, t, 0#32, ()) m'') m5)) m') := by
  intro ok t err fvSt' dyn' H' m' hst' hFv' hm' hok
  cases ok
  · simp only [↓reduceIte]; simp only [Bool.false_eq_true, ↓reduceIte] at hm'
    exact hOnErrR err hst' hFv' hm'
  · simp only [Bool.true_eq_false, ↓reduceIte]; simp only [↓reduceIte] at hm'
    obtain ⟨tyE, htL, hRel⟩ := hok rfl
    dsimp only [cDec]
    refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm')
      (v2Sem_dec_scalar_ok hm' fun _ _ => hAfterR t tyE hst' hFv' hm' htL hRel)

private theorem ic_sort_case {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext nStep}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hvPos : ∀ i < lps.length, 1 ≤ v i)
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 : LkHeapMap} {R0 : BitVec 64 → Nat}
      {A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {m0 : Mem 64},
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
      {A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {m0 : Mem 64},
      extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    {fvSt dyn0 H R A F Δ k1 e io uE m0 m2} {Q : Post tExpE} {slot : SfCacheSlot}
    (hm0 : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn0 H R A F Δ k1 m0)
    (hm2' : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn0 H R A F Δ k1 m2)
    (hFv7 : v2FvStSort7 lps v fvSt)
    (he : LiveExprIn H e (.sort uE)) (hRe : RcReachMs cfg.R_env R H e)
    (hIo0 : io = false → v2Sort6Bound lps v (.sort uE) ∧ dyn0.lpP ≠ 0#64 ∧
      LkExprLevelsBound (fun u => u ≤ 8) bud env lps v (.sort uE) ∧
      ∀ id, v2LkExprHasFVar id (.sort uE) → Δ.lookupFVar id ≠ none)
    (hIo1 : io = true → v2Sort7OrBareSort lps v (.sort uE) ∧
      ((∃ e' T, TrExprS env cfg.lkenv lps Δ (.sort uE) e' ∧
          TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
            Δ (.sort uE) e' ∧
          HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            Δ.toVCtx e' T) ∨
        ∃ uE0 u', LkExpr.sort uE = .sort uE0 ∧ lkLevelToVLevel lps uE0 = some u'))
    (hOnErrR : ∀ {fvSt' dyn' H' m'} ec,
      v2SemCallStep cfg Δ fvSt fvSt' dyn0 dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ k1 m' →
      cDec (lkTcFullStepPrev Γext nStep) cfg.rt 1#64
        (scopedRecDepthExit cfg.tc (fun m'' => Q (false, 0#64, ec, ()) m'')) m')
    (hAfterR : ∀ {fvSt' dyn' H' m'} r tyE,
      v2SemCallStep cfg Δ fvSt fvSt' dyn0 dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (rcAdd1 R r) A F Δ k1 m' →
      LiveExprIn H' r tyE → v2SemInferRel bud env cfg.lkenv lps v fvSt' io (.sort uE) tyE →
      cCall1 (lkTcFullStepPrev Γext nStep) "lk_expr_map_insert" t5 i32
        (cfg.rt, cfg.pool, slot.addr cfg.st, e, r, ())
        (fun ins m5 =>
          if ins = 2#32 then
            mTcFailOom (lkTcFullStepPrev Γext nStep) cfg.tc
              (fun ec => cDec (lkTcFullStepPrev Γext nStep) cfg.rt r
                (scopedRecDepthExit cfg.tc (fun m'' => Q (false, 0#64, ec, ()) m''))) m5
          else scopedRecDepthExit cfg.tc (fun m'' => Q (true, r, 0#32, ()) m'') m5) m')
    (errC : BitVec 32) (hErrC : errC ≠ 0#32) :
    cGet (lkTcFullStepPrev Γext nStep) e 0#32 (fun uP m3 =>
      let mkSort := cInc (lkTcFullStepPrev Γext nStep) uP
        (cCall1 (lkTcFullStepPrev Γext nStep) "lk_level_mk_succ" t2 i64 (cfg.rt, uP, ())
          (fun su => mAdoptExpr (lkTcFullStepPrev Γext nStep) cfg.tc su
            (fun ec => cDec (lkTcFullStepPrev Γext nStep) cfg.rt 1#64
              (scopedRecDepthExit cfg.tc (fun m'' => Q (false, 0#64, ec, ()) m'')))
            (fun suOk => cCall1 (lkTcFullStepPrev Γext nStep) "lk_expr_mk_sort" t2 i64
              (cfg.rt, suOk, ())
              (fun tRaw => mAdoptExpr (lkTcFullStepPrev Γext nStep) cfg.tc tRaw
                (fun ec => cDec (lkTcFullStepPrev Γext nStep) cfg.rt 1#64
                  (cDec (lkTcFullStepPrev Γext nStep) cfg.rt 1#64
                    (scopedRecDepthExit cfg.tc (fun m'' => Q (false, 0#64, ec, ()) m''))))
                (fun tOk => cDec (lkTcFullStepPrev Γext nStep) cfg.rt 1#64
                  (cDec (lkTcFullStepPrev Γext nStep) cfg.rt 1#64
                    (cCall1 (lkTcFullStepPrev Γext nStep) "lk_expr_map_insert" t5 i32
                      (cfg.rt, cfg.pool, slot.addr cfg.st, e, tOk, ())
                      (fun ins m5 =>
                        if ins = 2#32 then
                          mTcFailOom (lkTcFullStepPrev Γext nStep) cfg.tc
                            (fun ec => cDec (lkTcFullStepPrev Γext nStep) cfg.rt tOk
                              (scopedRecDepthExit cfg.tc
                                (fun m'' => Q (false, 0#64, ec, ()) m''))) m5
                        else scopedRecDepthExit cfg.tc
                          (fun m'' => Q (true, tOk, 0#32, ()) m'') m5))))))))
      if io = false then
        cCall1 (lkTcFullStepPrev Γext nStep) "lk_tc_check_level" t2 i32 (cfg.tc, uP, ())
          (fun okL m4 =>
            if okL = 0#32 then
              mTcErrCode (lkTcFullStepPrev Γext nStep) cfg.tc errC
                (fun ec => cDec (lkTcFullStepPrev Γext nStep) cfg.rt 1#64
                  (scopedRecDepthExit cfg.tc (fun m'' => Q (false, 0#64, ec, ()) m''))) m4
            else mkSort m4) m3
      else mkSort m3) m2 := by
  dsimp only [cGet]
  refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm2')
    (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm2' he hRe
      (Or.inl ⟨rfl, uE, rfl⟩) fun uP _ hS0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
  dsimp only; intro _
  have huL := hS0 uE rfl rfl
  obtain ⟨_, _, _, hdbU⟩ := he
  cases io
  · simp only [↓reduceIte]
    refine v2_cCall_clean (ex := Extern.mk "lk_tc_check_level" t2 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm2')
      (v2Sem_checkLevel_ne0_ok hm2' extMono extFramed huL
        fun okL dyn3 H3 m3 hext3 hd1 hd2 hd3 hd4 hd5 hd6 hd7 hm3 hokL hD3 => ?_)
    dsimp only; have hm3' := hm3 hD3
    have hst03 : v2SemCallStep cfg Δ fvSt fvSt dyn0 dyn3 R H H3 :=
      ⟨fun _ _ h => h, fun _ _ h _ => h, msStep_of_heapExt hext3, hd1, hd2, hd7, hd4, hd5⟩
    by_cases hok0 : okL = 0#32
    · rw [ite_eq_left hok0]
      exact v2_mTcErrCode (extInv := extInv) hClean extMono hm3' hErrC
        fun ec H4 m4 dyn4 hext4 hdy4 hm4 =>
          hOnErrR ec
            ⟨hst03.1, hst03.2.1,
             msStep_trans (v2Sem_to_noDangling hm0) (ic_live_full hm0) hst03.2.2.1
               (msStep_of_heapExt hext4),
             hdy4.1.trans hst03.2.2.2.1, hdy4.2.1.trans hst03.2.2.2.2.1,
             hdy4.2.2.2.1.trans hst03.2.2.2.2.2.1,
             hdy4.2.2.2.2.1.trans hst03.2.2.2.2.2.2.1,
             hdy4.2.2.2.2.2.1.trans hst03.2.2.2.2.2.2.2⟩ hFv7 hm4
    · rw [ite_eq_right hok0]
      obtain ⟨u', hu'⟩ := hokL hok0 (hIo0 rfl).2.1
      exact ic_mkSort (extInv := extInv) (nStep := nStep) (slot := slot) G hvPos hClean extMono
        extFramed hm0 hFv7 hdbU hIo0 (fun {_ _ _ _} => hOnErrR) (fun {_ _ _ _} => hAfterR)
        hst03 (liveLevelIn_mono hext3.1 huL) hu' hm3'
  · simp only [Bool.true_eq_false, ↓reduceIte]
    have hu'Ex : ∃ u', lkLevelToVLevel lps uE = some u' := by
      rcases (hIo1 rfl).2 with ⟨_, _, htr, _, _⟩ | ⟨u1, u', hEq, hu'⟩
      · cases htr with | @sort _ _ u' hu' => exact ⟨u', hu'⟩
      · injection hEq with hEq'; exact ⟨u', hEq' ▸ hu'⟩
    obtain ⟨u', hu'⟩ := hu'Ex
    exact ic_mkSort (extInv := extInv) (nStep := nStep) (slot := slot) G hvPos hClean extMono
      extFramed hm0 hFv7 hdbU hIo0 (fun {_ _ _ _} => hOnErrR) (fun {_ _ _ _} => hAfterR)
      (callStep_of_heapExt (LkHeapExt.refl H)) huL hu' hm2'

public section

/-- Cut Step #1 (`v2Cut_inferTypeCore`): advances the 1st conjunct of `v2SemCutAt`
(`lean__tc_infer_type_core`) from fuel bound `fl` to `fl + 1`! -/
theorem v2Cut_inferTypeCore {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0} {Γext : Env} {fl : Nat}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hUses : EnvUsesOnlyDeclared env)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hv3 : ∀ i, v i ≤ 3) (hcl : env.Closed)
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv) (hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env)
    (hM0 : cfg.M = 0)
    (hConstInv : ∀ nm ci, cfg.lkenv.find? nm = some ci →
      ∃ vc : VConstant, env.constants (lkNameToVName nm) = some vc ∧
        vc.uvars = ci.levelParams.length ∧
        ∀ (us : List LkLevel) (us' : List VLevel),
          lkLevelsToVLevels lps us = some us' → us.length = vc.uvars →
          (∀ l ∈ us', l.WF lps.length) →
          bud.okConst (lkNameToVName nm) (us'.map (VLevel.eval v)) →
          ∀ (rE : LkExpr), v2ExprInstRel ci.levelParams us ci.type rE →
            ∃ (ty' : VExpr) (u : VLevel), u.WF lps.length ∧ u.eval v ≤ 8 ∧
              TrExprS env cfg.lkenv lps .empty rE ty' ∧
              TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
                .empty rE ty' ∧
              HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v []
                ty' (.sort u) ∧
              IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v []
                (vc.type.instL us') ty' (.sort u))
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hAccel : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
      cfg.hooks ≠ 0#64 →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE → tcNoLitProjMData xE = true →
      (∀ m' dyn',
        dyn'.head = dyn0.head → dyn'.numIdx = dyn0.numIdx → dyn'.er = dyn0.er →
        dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
        dyn'.fl = dyn0.fl → dyn'.pad = dyn0.pad →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn'
          H0 R0 A0 F0 Δ0 k0 m' → Q0 (0#64, ()) m') →
      Γext "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False))
    (hUnfold : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE → RcReachMs cfg.R_env R0 H0 x →
      lkExprLC xE → tcNoLitProjMData xE = true →
      (∀ r H' m' dyn', MsStep cfg.R_env R0 H0 H' →
        dyn'.head = dyn0.head ∧ dyn'.numIdx = dyn0.numIdx ∧ dyn'.er = dyn0.er ∧
        dyn'.lpP = dyn0.lpP ∧ dyn'.recD = dyn0.recD ∧ dyn'.maxRecD = dyn0.maxRecD ∧
        dyn'.fl = dyn0.fl ∧ dyn'.pad = dyn0.pad →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn'
          H' (if r = 0#64 then R0 else rcAdd1 R0 r) A0 F0 Δ0 k0 m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧
          (∀ id, v2LkExprHasFVar id rE → v2LkExprHasFVar id xE) ∧
          (∀ u, xE = .sort u → False) ∧
          (v2Sort7Type lps v xE → v2Sort7Type lps v rE) ∧
          (v2Sort6Bound lps v xE → v2Sort6Bound lps v rE) ∧
          ∀ (Δ1 : VLCtx) (e1' T1 : VExpr),
            CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ1.toVCtx →
            TrExprS env cfg.lkenv lps Δ1 xE e1' →
            TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
              Δ1 xE e1' →
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
              Δ1.toVCtx e1' T1 →
            ∃ r', lkExprLC rE ∧ tcNoLitProjMData rE = true ∧
              TrExprS env cfg.lkenv lps Δ1 rE r' ∧
              TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
                Δ1 rE r' ∧
              IsDefEqCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
                Δ1.toVCtx e1' r' T1) →
        Q0 (r, ()) m') →
      Γext "lk_tc_unfold_definition" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False))
    (hInstLp : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE ps psL vs vsL m0} {Q0 : Post [i64]},
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE →
      LiveLpsIn H0 ps psL → LiveLvlsIn H0 vs vsL → (∀ l ∈ vsL, l.DepthBounded) →
      (∀ r H' m', MsStep cfg.R_env R0 H0 H' →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0
          H' (if r = 0#64 then R0 else rcAdd1 R0 r) A0 F0 Δ0 k0 m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧ v2ExprInstRel psL vsL xE rE) → Q0 (r, ()) m') →
      Γext "lk_expr_instantiate_lparams" [i64, i64, i64, i64, i64] [i64]
        (cfg.rt, cfg.pool, x, ps, vs, ()) m0 Q0 (fun _ _ _ _ => False))
    (hMkPi : ∀ {fvSt1 dyn1 H1 R1 A_b F_b A1 F1 Δ1 k1 d1 s1 c1 cB1 ps1} {fids1 : List LkName}
      {bp1 bE1 remD m1} {Q1 : Post [i64]},
      ObjVecTok A_b F_b d1 s1 c1 cB1 ps1 A1 F1 →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt1 dyn1 H1 R1 A1 F1 Δ1 k1 m1 →
      LiveExprIn H1 bp1 bE1 → ∀ (hPlen : ps1.length = fids1.length),
      (∀ (i : Nat) (hi : i < ps1.length),
        LiveExprIn H1 ps1[i] (.fvar (fids1[i]'(hPlen ▸ hi))) ∧ RcReachMs cfg.R_env R1 H1 ps1[i]) →
      (∀ (i : Nat) (hi : i < fids1.length), ∃ vd, (some fids1[i], vd) ∈ Δ1.entries) →
      (∀ r H' m', MsStep cfg.R_env R1 H1 H' →
        ((r = 0#64 ∧
            v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt1 dyn1
              H' R1 A1 F1 Δ1 k1 m') ∨
         (r ≠ 0#64 ∧ ∃ (ds : List LkBindingDecl) (hds : ds.length = fids1.length),
           (∀ (i : Nat) (hi : i < fids1.length),
             match fvSt1 fids1[i], ds[i]'(hds.symm ▸ hi) with
             | some (.cdecl tyE), .cdecl _ ty' _ => ty' = tyE
             | some (.ldecl tyE valE), .ldecl _ ty' val' => ty' = tyE ∧ val' = valE
             | _, _ => False) ∧
           LiveExprIn H' r
             (lkLctxMkBindingFold false (decide (remD ≠ 0#32)) (fids1.map LkExpr.fvar) ds
               (bE1.abstractPure 0 (fids1.map LkExpr.fvar))) ∧
           v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt1 dyn1
             H' (rcAdd1 R1 r) A1 F1 Δ1 k1 m')) → Q1 (r, ()) m') →
      Γext "lk_lctx_mk_pi" inferT5i [i64]
        (cfg.rt, cfg.tc + 8#64, s1, d1, bp1, remD, ()) m1 Q1 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 : LkHeapMap} {R0 : BitVec 64 → Nat}
      {A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {m0 : Mem 64},
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
      {A0 : LeanQbe.T.Std.Alloc.Spec.AllocMap} {m0 : Mem 64},
      extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (ih : v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext fl)
    {fvSt dyn H R A F Δ k e io eE m} {Q : Post tExpE} (hk : k ≤ fl + 1)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hFv7 : v2FvStSort7 lps v fvSt) (hCp : v2CtxCompatCastB bud env cfg.lkenv lps v fvSt Δ)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hlc : lkExprLC eE) (hNo : tcNoLitProjMData eE = true)
    (hIo0 : io = false → v2Sort6Bound lps v eE ∧ dyn.lpP ≠ 0#64 ∧
      LkExprLevelsBound (fun u => u ≤ 8) bud env lps v eE ∧
      ∀ id, v2LkExprHasFVar id eE → Δ.lookupFVar id ≠ none)
    (hIo1 : io = true → v2Sort7OrBareSort lps v eE ∧
      ((∃ e' T, TrExprS env cfg.lkenv lps Δ eE e' ∧
          TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ eE e' ∧
          HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            Δ.toVCtx e' T) ∨
        ∃ uE u', eE = .sort uE ∧ lkLevelToVLevel lps uE = some u'))
    (hQ : ∀ ok r err fvSt' dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt' dyn dyn' R H H' →
      v2FvStSort7 lps v fvSt' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
        H' (if ok = true then rcAdd1 R r else R) A F Δ k m' →
      (ok = true → ∃ k' < k,
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
          H' (rcAdd1 R r) A F Δ k' m' ∧
        ∃ tyE, LiveExprIn H' r tyE ∧
          v2SemInferRel bud env cfg.lkenv lps v fvSt' io eE tyE) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 0 0) "lean__tc_infer_type_core" t3b tExpE
      (cfg.rt, cfg.tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  by_cases hkLe : k ≤ fl
  · exact ih.1 hkLe hm hFv7 hCp he hRe hlc hNo hIo0 hIo1 hQ
  · have hkEq : k = fl + 1 := by omega
    have hFn : lean__tc_infer_type_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
    have hPos : kBudget 0 k 0 0 > 0 := by simp [kBudget, hkEq]
    let nStep := kBudget 0 k 0 0 - 1
    have hStep : kBudget 0 k 0 0 = nStep + 1 := by omega
    rw [hStep]; refine lkTcFullRecEnv_core_intro hFn ?_
    dsimp only [lkTcCoreStepEnv, leanTcInferTypeCoreSpec, cCall1]
    refine v2_cCall_clean (ex := Extern.mk "lk_expr_has_loose_bvars" t1 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
      (v2Sem_hasLooseBvars_ok hm he fun hlb _ => ?_)
    dsimp only; intro _
    by_cases hlbNe : hlb ≠ 0#32
    · rw [ite_eq_left hlbNe]
      exact v2_mTcFail (extInv := extInv) hClean extMono hm (by decide)
        (liveExprIn_liveObjAtH he) (Or.inl rfl) (Or.inl rfl)
        fun ec H1 m1 dyn1 hext1 hdy1 hm1 =>
          hQ false 0#64 ec fvSt dyn1 H1 m1
            ⟨fun _ _ h => h, fun _ _ h _ => h, msStep_of_heapExt hext1,
             hdy1.1, hdy1.2.1, hdy1.2.2.2.1, hdy1.2.2.2.2.1, hdy1.2.2.2.2.2.1⟩ hFv7 hm1
            fun h => by cases h
    · rw [ite_eq_right hlbNe]
      refine v2_scopedRecDepthEnter (extInv := extInv) hClean extMono hm
        (fun H1 m1 dyn1 hext1 hdy1 hm1 =>
          v2_mTcErrCode (extInv := extInv) hClean extMono hm1 (by decide)
            fun ec H2 m2 dyn2 hext2 hdy2 hm2 =>
              hQ false 0#64 ec fvSt dyn2 H2 m2
                ⟨fun _ _ h => h, fun _ _ h _ => h,
                 msStep_trans (v2Sem_to_noDangling hm) (ic_live_full hm)
                   (msStep_of_heapExt hext1) (msStep_of_heapExt hext2),
                 hdy2.1.trans hdy1.1, hdy2.2.1.trans hdy1.2.1,
                 hdy2.2.2.2.1.trans hdy1.2.2.2.1, hdy2.2.2.2.2.1.trans hdy1.2.2.2.2.1,
                 hdy2.2.2.2.2.2.1.trans hdy1.2.2.2.2.2.1⟩ hFv7 hm2 fun h => by cases h)
        (fun m0 _ hk1Lt hm0 => ?_)
      let dyn0 := { dyn with recD := dyn.recD + 1#64, fl := dyn.fl - 1#64 }
      let k1 := dyn.fl.toNat - 1
      have hk1Le : k1 ≤ fl := by omega
      have hExitFail : ∀ {fvSt' dyn' H' m'} ec,
          v2SemCallStep cfg Δ fvSt fvSt' dyn0 dyn' R H H' →
          v2FvStSort7 lps v fvSt' →
          v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ k1 m' →
          scopedRecDepthExit cfg.tc (fun m'' => Q (false, 0#64, ec, ()) m'') m' := by
        intro fvSt' dyn' H' m' ec hst' hFv' hm'
        refine v2_scopedRecDepthExit hm' fun m'' hm'' => ?_
        have hRec : dyn'.recD - 1#64 = dyn.recD := by
          rw [hst'.2.2.2.2.2.2.1]; dsimp only [dyn0]; bv_omega
        exact hQ false 0#64 ec fvSt' { dyn' with recD := dyn'.recD - 1#64 } H' m''
          ⟨hst'.1, hst'.2.1, hst'.2.2.1, hst'.2.2.2.1, hst'.2.2.2.2.1,
           hst'.2.2.2.2.2.1, hRec, hst'.2.2.2.2.2.2.2⟩ hFv'
          (v2TcSemInvB_mono (by omega) hm'') fun h => by cases h
      have hExitOk : ∀ {fvSt' dyn' H' m'} r tyE,
          v2SemCallStep cfg Δ fvSt fvSt' dyn0 dyn' R H H' →
          v2FvStSort7 lps v fvSt' →
          v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
            H' (rcAdd1 R r) A F Δ k1 m' →
          LiveExprIn H' r tyE → v2SemInferRel bud env cfg.lkenv lps v fvSt' io eE tyE →
          scopedRecDepthExit cfg.tc (fun m'' => Q (true, r, 0#32, ()) m'') m' := by
        intro fvSt' dyn' H' m' r tyE hst' hFv' hm' hrL hRel
        refine v2_scopedRecDepthExit hm' fun m'' hm'' => ?_
        have hRec : dyn'.recD - 1#64 = dyn.recD := by
          rw [hst'.2.2.2.2.2.2.1]; dsimp only [dyn0]; bv_omega
        exact hQ true r 0#32 fvSt' { dyn' with recD := dyn'.recD - 1#64 } H' m''
          ⟨hst'.1, hst'.2.1, hst'.2.2.1, hst'.2.2.2.1, hst'.2.2.2.2.1,
           hst'.2.2.2.2.2.1, hRec, hst'.2.2.2.2.2.2.2⟩ hFv'
          (v2TcSemInvB_mono (by omega) hm'') fun _ => ⟨k1, hk1Lt, hm'', tyE, hrL, hRel⟩
      have hFvInE : ∀ id, v2LkExprHasFVar id eE → Δ.lookupFVar id ≠ none := by
        cases io
        · exact (hIo0 rfl).2.2.2
        · rcases (hIo1 rfl).2 with ⟨_, _, htr, _, _⟩ | ⟨_, _, rfl, _⟩
          · exact UnivV2Tc4Part2BindCastB.v2TrExprS_hasFVar_lookup hNo htr
          · intro _ h; cases h
      dsimp only [cCall0, mTcStPool]
      refine v2_cCall_clean (ex := Extern.mk "lk_tc_sync_env" t1 [])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm0)
        (v2Sem_syncEnv_ok hm0 fun _ => ?_)
      obtain ⟨⟨R1, h1p⟩, _, ⟨R3, h3p⟩, _⟩ := v2Sem_inv_ptrs hm0
      refine ⟨cfg.st, R1, h1p, cfg.pool, R3, h3p, ?_⟩
      dsimp only [leanTcInferCoreCache, cCall1]
      let slot : SfCacheSlot := if io = true then .inferOnly else .infer
      have hSlotAddr :
          (if io = true then cfg.st + 64#64 else cfg.st + 40#64) = slot.addr cfg.st := by
        cases io <;> rfl
      rw [hSlotAddr]
      refine v2_cCall_clean (ex := Extern.mk "lk_expr_map_find" t4 [i64])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm0)
        (v2Sem_mapFind_ok (slot := slot) hm0 he fun hit m2 hm2 hhit hD2 => ?_)
      dsimp only; have hm2' := hm2 hD2
      by_cases hh2 : hit = 2#64
      · rw [ite_eq_left hh2]
        exact v2_mTcFailOom (extInv := extInv) hClean extMono hm2'
          fun ec H3 m3 dyn3 hext3 hdy3 hm3 =>
          hExitFail ec
            ⟨fun _ _ h => h, fun _ _ h _ => h, msStep_of_heapExt hext3,
             hdy3.1, hdy3.2.1, hdy3.2.2.2.1, hdy3.2.2.2.2.1, hdy3.2.2.2.2.2.1⟩ hFv7 hm3
      · rw [ite_eq_right hh2]
        by_cases hh0 : hit ≠ 0#64
        · rw [ite_eq_left hh0]
          obtain ⟨kE, rE, pfx, ngIdx, hhitL, heqv, _, hwfSt, hValid⟩ := hhit hh0 hh2
          have hNotFr0 : lkExprNoFVar eE = false → ¬ lkExprFVarsGenFresh pfx0 ng0 eE :=
            (ic_fvarsFresh_of_inStore hwfSt hNo fun id hid =>
              v2Tc4_lookupFVar_in_store hm2' id (hFvInE id hid)).2
          have hRelHit := v2SemInferRel_of_mapFind G hvPos hcl hNo heqv hNotFr0 hValid
          dsimp only [cInc]
          refine v2_cCall_clean (ex := Extern.mk "lk_inc" t1 [])
            hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm2')
            (v2Sem_inc_ok hm2' extMono (liveExprIn_liveObjAtH hhitL) fun H3 m3 hext3 hm3 hD3 => ?_)
          exact hExitOk hit rE (callStep_of_heapExt hext3) hFv7 (hm3 hD3)
            (liveExprIn_mono hext3.1 hhitL) hRelHit
        · rw [ite_eq_right hh0]
          have hOnErrR : ∀ {fvSt' dyn' H' m'} ec,
              v2SemCallStep cfg Δ fvSt fvSt' dyn0 dyn' R H H' →
              v2FvStSort7 lps v fvSt' →
              v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R A F Δ k1 m' →
              cDec (lkTcFullStepPrev Γext nStep) cfg.rt 1#64
                (scopedRecDepthExit cfg.tc (fun m'' => Q (false, 0#64, ec, ()) m'')) m' := by
            intro fvSt' dyn' H' m' ec hst' hFv' hm'
            dsimp only [cDec]
            refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
              hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm')
              (v2Sem_dec_scalar_ok hm' fun _ _ => hExitFail ec hst' hFv' hm')
          have hAfterR : ∀ {fvSt' dyn' H' m'} r tyE,
              v2SemCallStep cfg Δ fvSt fvSt' dyn0 dyn' R H H' →
              v2FvStSort7 lps v fvSt' →
              v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
                H' (rcAdd1 R r) A F Δ k1 m' →
              LiveExprIn H' r tyE → v2SemInferRel bud env cfg.lkenv lps v fvSt' io eE tyE →
              cCall1 (lkTcFullStepPrev Γext nStep) "lk_expr_map_insert" t5 i32
                (cfg.rt, cfg.pool, slot.addr cfg.st, e, r, ())
                (fun ins m5 =>
                  if ins = 2#32 then
                    mTcFailOom (lkTcFullStepPrev Γext nStep) cfg.tc
                      (fun ec => cDec (lkTcFullStepPrev Γext nStep) cfg.rt r
                        (scopedRecDepthExit cfg.tc
                          (fun m'' => Q (false, 0#64, ec, ()) m''))) m5
                  else scopedRecDepthExit cfg.tc
                    (fun m'' => Q (true, r, 0#32, ()) m'') m5) m' :=
            fun r tyE hst' hFv' hm' hrL hRel =>
              ic_afterR (extInv := extInv) (nStep := nStep) hClean extMono extFramed hm0 hCp
                he hRe hNo hFvInE hIo1 (fun {_ _ _ _} => hExitFail) (fun {_ _ _ _} => hExitOk)
                r tyE hst' hFv' hm' hrL hRel
          have hAfterT :=
            ic_afterT (extInv := extInv) (nStep := nStep) (slot := slot) (Q := Q) hClean
              (fun {_ _ _ _} => hOnErrR) (fun {_ _ _ _} => hAfterR)
          dsimp only [cTag]
          refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
            hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm2')
            (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm2' he
              fun tag h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 _ => ?_)
          dsimp only; intro _
          by_cases ht9 : tag = 9#32
          · obtain ⟨_, rfl⟩ := h9 ht9; simp [tcNoLitProjMData] at hNo
          rw [ite_eq_right ht9]
          by_cases ht10 : tag = 10#32
          · obtain ⟨_, _, rfl⟩ := h10 ht10; simp [tcNoLitProjMData] at hNo
          rw [ite_eq_right ht10]
          by_cases ht11 : tag = 11#32
          · obtain ⟨_, _, _, rfl⟩ := h11 ht11; simp [tcNoLitProjMData] at hNo
          rw [ite_eq_right ht11]
          by_cases ht1 : tag = 1#32
          · rw [ite_eq_left ht1]; obtain ⟨id, rfl⟩ := h1 ht1
            have hCallee : lean__tc_infer_fvar ∈ lkTcFullRecMod.fns :=
              lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
            refine cCall_fullRec_fn (j := kBudget 0 k1 1 0)
              (by simp only [nStep, kBudget]; omega) hCallee
              (v2Rank_inferFvar (extInv := extInv) hM0 hUses hNoSh hLkNi hClean extMono hm2' hFv7 he
                fun ok t err dyn' H' m' hst' hm' hok => hAfterT ok t err hst' hFv7 hm' hok)
          rw [ite_eq_right ht1]
          by_cases ht20 : tag = 2#32 ∨ tag = 0#32
          · rw [ite_eq_left ht20]
            exact v2_mTcFail (extInv := extInv) hClean extMono hm2' (by decide)
              (liveExprIn_liveObjAtH he) (Or.inl rfl) (Or.inl rfl)
              fun ec H3 m3 dyn3 hext3 hdy3 hm3 =>
                hOnErrR ec
                  ⟨fun _ _ h => h, fun _ _ h _ => h, msStep_of_heapExt hext3,
                   hdy3.1, hdy3.2.1, hdy3.2.2.2.1, hdy3.2.2.2.2.1, hdy3.2.2.2.2.2.1⟩ hFv7 hm3
          rw [ite_eq_right ht20]
          by_cases ht3 : tag = 3#32
          · rw [ite_eq_left ht3]; obtain ⟨uE, rfl⟩ := h3 ht3
            exact ic_sort_case (extInv := extInv) (nStep := nStep) (slot := slot) G hvPos
              hClean extMono extFramed hm0 hm2' hFv7 he hRe hIo0 hIo1
              (fun {_ _ _ _} => hOnErrR) (fun {_ _ _ _} => hAfterR) _ (by decide)
          rw [ite_eq_right ht3]
          by_cases ht4 : tag = 4#32
          · rw [ite_eq_left ht4]; obtain ⟨nm, ls, rfl⟩ := h4 ht4
            have hS7C : v2Sort7Type lps v (.const nm ls) := by
              cases io
              · exact v2Sort6Bound_to_sort7Type (hIo0 rfl).1
              · exact (hIo1 rfl).1.resolve_right fun ⟨_, h⟩ => by cases h
            have hCallee : lean__tc_infer_constant ∈ lkTcFullRecMod.fns :=
              lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
            refine cCall_fullRec_fn (j := kBudget 0 k1 1 0)
              (by simp only [nStep, kBudget]; omega) hCallee
              (v2Rank_inferConstant (extInv := extInv) hM0 hcl hv3 hConst hUses hNoSh hLkNi
                hConstInv hClean hInstLp extMono extFramed hm2' hS7C he hRe
                (fun hio0 => ⟨(hIo0 hio0).2.1, (hIo0 hio0).2.2.1⟩)
                (fun hio1 => by
                  rcases (hIo1 hio1).2 with ⟨e', T, htr, _, hT⟩ | ⟨_, _, h, _⟩
                  · exact ⟨e', T, htr, hT⟩
                  · cases h)
                fun ok t err dyn' H' m' hst' hm' hok => hAfterT ok t err hst' hFv7 hm' hok)
          rw [ite_eq_right ht4]
          by_cases ht6 : tag = 6#32
          · rw [ite_eq_left ht6]; obtain ⟨nm, domE, bodyE, bi, rfl⟩ := h6 ht6
            have hS6L : v2Sort6Bound lps v (.lam nm domE bodyE bi) := by
              cases io
              · exact (hIo0 rfl).1
              · exact (hIo1 rfl).1.resolve_right fun ⟨_, h⟩ => by cases h
            have hCallee : lean__tc_infer_lambda ∈ lkTcFullRecMod.fns :=
              lkTcFullRecMod_mem_inferRem (by dsimp only [lkTcInferRemFns]; mfn)
            refine cCall_fullRec_fn (j := kBudget 0 k1 5 0)
              (by simp only [nStep, kBudget]; omega) hCallee
              (v2Rank_inferLambda (extInv := extInv) G hmE hConst hvPos hcl hLkNi hNoSh hM0
                hClean hAccel hUnfold hMkPi extMono extFramed ih hk1Le hm2' hFv7 hCp hS6L
                he hRe hlc hNo
                (fun hio0 => ⟨(hIo0 hio0).2.1, (hIo0 hio0).2.2.1, (hIo0 hio0).2.2.2⟩)
                (fun hio1 => by
                  rcases (hIo1 hio1).2 with h | ⟨_, _, h, _⟩
                  · exact h
                  · cases h)
                fun ok t err fvSt' dyn' H' m' hst' hFv' hm' hok =>
                  hAfterT ok t err hst' hFv' hm' hok)
          rw [ite_eq_right ht6]
          by_cases ht7 : tag = 7#32
          · rw [ite_eq_left ht7]; obtain ⟨nm, domE, bodyE, bi, rfl⟩ := h7 ht7
            have hS7P : v2Sort7Type lps v (.forallE nm domE bodyE bi) := by
              cases io
              · exact v2Sort6Bound_to_sort7Type (hIo0 rfl).1
              · exact (hIo1 rfl).1.resolve_right fun ⟨_, h⟩ => by cases h
            have hCallee : lean__tc_infer_pi ∈ lkTcFullRecMod.fns :=
              lkTcFullRecMod_mem_inferRem (by dsimp only [lkTcInferRemFns]; mfn)
            refine cCall_fullRec_fn (j := kBudget 0 k1 5 0)
              (by simp only [nStep, kBudget]; omega) hCallee
              (v2Rank_inferPi (extInv := extInv) G hmE hConst hvPos hcl hLkNi hNoSh hM0
                hClean hAccel hUnfold extMono extFramed ih hk1Le hm2' hFv7 hCp hS7P
                he hRe hlc hNo hIo0
                (fun hio1 => by
                  rcases (hIo1 hio1).2 with h | ⟨_, _, h, _⟩
                  · exact h
                  · cases h)
                fun ok t err fvSt' dyn' H' m' hst' hFv' hm' hok =>
                  hAfterT ok t err hst' hFv' hm' hok)
          rw [ite_eq_right ht7]
          by_cases ht5 : tag = 5#32
          · rw [ite_eq_left ht5]; obtain ⟨fE, aE, rfl⟩ := h5 ht5
            have hS7A : v2Sort7Type lps v (.app fE aE) := by
              cases io
              · exact v2Sort6Bound_to_sort7Type (hIo0 rfl).1
              · exact (hIo1 rfl).1.resolve_right fun ⟨_, h⟩ => by cases h
            have hCallee : lean__tc_infer_app ∈ lkTcFullRecMod.fns :=
              lkTcFullRecMod_mem_inferRem (by dsimp only [lkTcInferRemFns]; mfn)
            refine cCall_fullRec_fn (j := kBudget 0 k1 5 0)
              (by simp only [nStep, kBudget]; omega) hCallee
              (v2Rank_inferApp (extInv := extInv) G hmE hConst hUses hNoSh hLkNi hM0 hvPos hcl
                hClean hAccel hUnfold extMono extFramed ih hk1Le hm2' hFv7 hCp hS7A
                he hRe hlc hNo hIo0
                (fun hio1 => by
                  rcases (hIo1 hio1).2 with h | ⟨_, _, h, _⟩
                  · exact h
                  · cases h)
                fun ok t err fvSt' dyn' H' m' hst' hFv' hm' hok =>
                  hAfterT ok t err hst' hFv' hm' hok)
          rw [ite_eq_right ht5]
          by_cases ht8 : tag = 8#32
          · rw [ite_eq_left ht8]; obtain ⟨nm, tyE, valE, bodyE, nd, rfl⟩ := h8 ht8
            have hS7L : v2Sort7Type lps v (.letE nm tyE valE bodyE nd) := by
              cases io
              · exact v2Sort6Bound_to_sort7Type (hIo0 rfl).1
              · exact (hIo1 rfl).1.resolve_right fun ⟨_, h⟩ => by cases h
            have hCallee : lean__tc_infer_let ∈ lkTcFullRecMod.fns :=
              lkTcFullRecMod_mem_inferRem (by dsimp only [lkTcInferRemFns]; mfn)
            refine cCall_fullRec_fn (j := kBudget 0 k1 5 0)
              (by simp only [nStep, kBudget]; omega) hCallee
              (v2Rank_inferLet (extInv := extInv) G hmE hConst hvPos hcl hLkNi hNoSh hM0
                hClean hAccel hUnfold hMkPi extMono extFramed ih hk1Le hm2' hFv7 hCp hS7L
                he hRe hlc hNo hIo0
                (fun hio1 => by
                  rcases (hIo1 hio1).2 with h | ⟨_, _, h, _⟩
                  · exact h
                  · cases h)
                fun ok t err fvSt' dyn' H' m' hst' hFv' hm' hok =>
                  hAfterT ok t err hst' hFv' hm' hok)
          rw [ite_eq_right ht8]
          exact v2_mTcFail (extInv := extInv) hClean extMono hm2' (by decide)
            (liveExprIn_liveObjAtH he) (Or.inl rfl) (Or.inl rfl)
            fun ec H3 m3 dyn3 hext3 hdy3 hm3 =>
              hOnErrR ec
                ⟨fun _ _ h => h, fun _ _ h _ => h, msStep_of_heapExt hext3,
                 hdy3.1, hdy3.2.1, hdy3.2.2.2.1, hdy3.2.2.2.2.1, hdy3.2.2.2.2.2.1⟩ hFv7 hm3

end

#assert_std3 v2Cut_inferTypeCore

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferCut
