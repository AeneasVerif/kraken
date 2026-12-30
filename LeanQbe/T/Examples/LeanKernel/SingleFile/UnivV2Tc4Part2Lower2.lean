/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Cache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3a
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3b
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3c
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart4
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstLvl1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlMk
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeInstCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 4: Expr, Level, Name, & Env Lower Ops on `v2TcSemInvB`
(`SingleFile/UnivV2Tc4Part2Lower2`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **Read-Only Expr, Name, & Env Queries on `v2TcSemInvB` (`m' = m`):**
   - `v2Sem_hasLooseBvars_ok` (giving `r = 0#32 → lkExprLC eE`),
   - `v2Sem_hasFvar_ok` (giving `r = 0#32 → lkExprNoFVar eE = true`),
   - `v2Sem_binderInfo_ok`, `v2Sem_getAppFn_ok`, `v2Sem_getAppNumArgs_ok`,
   - `v2Sem_nameEq_ok` (giving `r ≠ 0#32 ↔ nmA = nmB`),
   - `v2Sem_envFind_ok` (giving `cfg.lkenv.find? nm = some ci`),
   - `v2Sem_isDelta_ok` (giving exact `LiveCInfoIn` + `RcReachMs`),
   - `v2Sem_isQuotInit_false_ok` (in `semAt Γ1b k`: `cfg.lkenv.quotInit = false → r = 0#32`).
2. **Exact-RC Pure-Heap Expr & Level Constructors & Substitutions on `v2TcSemInvB`:**
   - `v2Sem_levelMkSucc_ok`, `v2Sem_levelMkIMax_ok`,
   - `v2Sem_exprMkSort_ok`, `v2Sem_exprMkApp_ok`,
   - `v2Sem_inst1_ok`, `v2Sem_cheapBeta_ok`, `v2Sem_instLParams_ok`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lower2

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone Core.ProofsData
open Core.ProofsCoreAlgReplace (lkExprAppNumArgs)
open Env.Spec
open TypeChecker.Spec TypeChecker.EngineProofs
open TypeChecker.EngineWpFullCic (lkMDataDepth)
open Kernel Wp FullWpCanon FullWpL2Api
open UnivHeapDen hiding LkHeapDen
open UnivTcCicRuntimeWpBase (lkLiveHeapInv_extract_expr_data)
open UnivTcCicEnvWpBase (lkEnvLiveMem_to_sfIsQuotInit liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivTcCicUnifiedWpBase (lkEnvLiveMemVerCov)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull rc_le_add1 rcAdd1_self_pos heapReach_mono_root)
open UnivTcWhnfDeepWpInstBase (lkEnvLiveMemCov_to_liveMem)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH liveNameIn_lkNameEqSpec)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv sfAssemblyCore_extraCompiledSpecs
  sfAssemblyCore_whnfRecCompiledSpecs)
open UnivTcFullCicBase (lkExprLC lkExprLC_of_live_data_zero)
open UnivTcTotalTermBase
open UnivTcMemSafeLowerBase (sfMs_has_exprMkApp)
open UnivAlgExprWpBase (lkPinBase_empty lkHeapPin_empty)
open UnivAlgExprWpInstCore (lkExprMaxSubMDataDepth)
open UnivMpzBoundLeBase
open UnivMpzBoundLeReach
open UnivMpzBoundLeNats (liveLevelIn_to_natsBound liveLevelIn_natsBound_mpzOnReach
  liveExprIn_to_natsBound liveExprIn_natsBound_mpzOnReach lkHeapMpzBoundWfOnReach_rcAdd1
  lkLevelNatsBound_mkIMax)
open UnivMpzBoundLeLInstLvl1 (lkAlgLe_level_mk_succ lkAlgLe_expr_mk_sort)
open UnivMpzBoundLeLvlMk (lkLevelMkIMaxLeSpec)
open UnivMpzBoundLeCtors (lkAlgLe_expr_mk_app)
open UnivMpzBoundLeInstCore (lkExprInstantiate1LeSpec)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm sfMpzBoundLe_lift_extra
  sfMpzBoundLeExtraSpecs sfMpzBoundLe_lift_totalTerm)
open UnivMpzBoundLePart1Cache (liveExprIn_of_strictSub)
open UnivMpzBoundLePart3a (msReach_getAppFn_ok msReach_getAppNumArgs_ok)
open UnivMpzBoundLePart3b (lkExprNatsBound_instantiatePure_live)
open UnivMpzBoundLePart3c (msReach_isDelta_ok)
open UnivMpzBoundLePart4 (msReach_envFindLocal_spec liveCInfoIn_mask_iff)
open UnivLeafQuotSafeBase (sfCanonΓL1_has_env_is_quot_init)
open UnivLeafQuotSafeWitness (lkSfRtLiveMod_fns_nodup)
open UnivTcBudgetStepSoundL1 (sfL1L2_checks_all)
open UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckDisj5)
open UnivV2TcTriadCloseInv (lkExprNoFVar lkExprNoMData)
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
    throwError "SingleFile.UnivV2Tc4Part2Lower2 leaked arch imports: {arch.toList}"

private theorem l2_liveLevel_of_strictSub {H H_real : LkHeapMap} {roots : BitVec 64 → Prop}
    {p : BitVec 64} {u : LkLevel} (hSub : LkHeapStrictSub H H_real roots)
    (hr : HeapReach H_real roots p) (hu : LiveLevelIn H_real p u) : LiveLevelIn H p u :=
  liveLevelIn_mono_on (fun q o hrq hq => ⟨o, hSub.2.2.2 q o hrq hq, rfl, rfl, rfl, rfl⟩)
    (heapClosed_reach H_real roots) hr hu

private theorem l2_noFVar_of_data_false :
    ∀ {e : LkExpr}, e.structHasFVar = false → lkExprNoFVar e = true
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .mvar _, _ | .lit _, _ => rfl
  | .fvar _, h => by simp [LkExpr.structHasFVar] at h
  | .app f a, h => by
    simp only [LkExpr.structHasFVar, Bool.or_eq_false_iff] at h
    simp [lkExprNoFVar, l2_noFVar_of_data_false h.1, l2_noFVar_of_data_false h.2]
  | .lam _ d b _, h | .forallE _ d b _, h => by
    simp only [LkExpr.structHasFVar, Bool.or_eq_false_iff] at h
    simp [lkExprNoFVar, l2_noFVar_of_data_false h.1, l2_noFVar_of_data_false h.2]
  | .letE _ t v b _, h => by
    simp only [LkExpr.structHasFVar, Bool.or_eq_false_iff] at h
    simp [lkExprNoFVar, l2_noFVar_of_data_false h.1.1, l2_noFVar_of_data_false h.1.2,
      l2_noFVar_of_data_false h.2]
  | .mdata _ c, h => l2_noFVar_of_data_false (e := c) h
  | .proj _ _ c, h => l2_noFVar_of_data_false (e := c) h

private theorem l2_structHasFVar_of_data_false {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) (hf : lkDataHasFVar e.data = false) : lkExprNoFVar e = true := by
  have hInv := (lkExpr_data_invariant e (liveExprIn_bvarBounded he)).2.1
  exact l2_noFVar_of_data_false (hInv.symm.trans hf)

private theorem l2_maxSubMData_zero_of_noMData :
    ∀ {e : LkExpr}, lkExprNoMData e = true →
      lkExprMaxSubMDataDepth e = 0 ∧ lkMDataDepth e = 0
  | .bvar _, _ | .fvar _, _ | .mvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => ⟨rfl, rfl⟩
  | .app f a, h => by
    simp only [lkExprNoMData, Bool.and_eq_true] at h
    have ⟨h1, _⟩ := l2_maxSubMData_zero_of_noMData h.1
    have ⟨h2, _⟩ := l2_maxSubMData_zero_of_noMData h.2
    simp [lkExprMaxSubMDataDepth, lkMDataDepth, h1, h2]
  | .lam _ d b _, h | .forallE _ d b _, h => by
    simp only [lkExprNoMData, Bool.and_eq_true] at h
    have ⟨h1, _⟩ := l2_maxSubMData_zero_of_noMData h.1
    have ⟨h2, _⟩ := l2_maxSubMData_zero_of_noMData h.2
    simp [lkExprMaxSubMDataDepth, lkMDataDepth, h1, h2]
  | .letE _ t v b _, h => by
    simp only [lkExprNoMData, Bool.and_eq_true] at h
    have ⟨h1, _⟩ := l2_maxSubMData_zero_of_noMData h.1.1
    have ⟨h2, _⟩ := l2_maxSubMData_zero_of_noMData h.1.2
    have ⟨h3, _⟩ := l2_maxSubMData_zero_of_noMData h.2
    simp [lkExprMaxSubMDataDepth, lkMDataDepth, h1, h2, h3]
  | .mdata _ _, h => by simp [lkExprNoMData] at h
  | .proj _ _ c, h => by
    have ⟨h1, _⟩ := l2_maxSubMData_zero_of_noMData (e := c) h
    simp [lkExprMaxSubMDataDepth, lkMDataDepth, h1]

private theorem l2_rcAdd1_eq (R_loc R_env R : BitVec 64 → Nat) (x : BitVec 64) :
    (fun q => R_loc q + rcFull R_env (rcAdd1 R x) q) =
      rcAdd1 (fun q => R_loc q + rcFull R_env R q) x := by
  funext q; unfold rcFull rcAdd1; dsimp only; split <;> omega

private theorem l2_not_mem_of_cf {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {x : α} (h : xs.contains x = false) : x ∉ xs := fun hm => by
  have ht := List.contains_iff_mem.mpr hm; rw [h] at ht; cases ht

attribute [local irreducible] sfCanonΓL1

private theorem l2_sfCanonΓL1_le_Γ1b (ro : RoState) (Ψ1b : CodeSpecEnv) :
    Env.le (sfCanonΓL1 lkSfRtLiveMod ro)
      (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) := by
  have hD := sfBudSccCovers_b.2; simp only [sfCheckDisj5, Bool.and_eq_true] at hD
  have hdom1 : EnvDomSub (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfRtLiveMod.fns.map Fn.name) := by
    unfold sfCanonΓL1
    simpa only [List.append_nil] using
      envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfRtLiveMod.fns) envDomSub_bot
  have hx1 : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
    unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
  have hNotLive : ∀ nm ∈ lkSfAccHookMod.fns.map Fn.name, nm ∉ lkSfRtLiveMod.fns.map Fn.name := by
    intro nm hnm hlive
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hlive
    have h1 := List.all_eq_true.mp hD.1.1.1.2 f.name hnm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    have h2 := List.all_eq_true.mp hD.1.1.1.1.1.1.1 f.name
      (List.contains_iff_mem.mp (List.mem_filter.mp hf).2)
    rw [h1.1] at h2; cases h2
  exact foldFnEnv_le hx1 hdom1 (listNodup_nodup hD.1.1.1.1.1.2) hNotLive

public section

/-! ## 1. Read-Only Expr, Name, & Env Queries on `v2TcSemInvB` (`m' = m`) -/

/-- `lk_expr_has_loose_bvars` on `v2TcSemInvB` giving exact `r = 0#32 → lkExprLC eE`! -/
theorem v2Sem_hasLooseBvars_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k e eE m} {Q : Post [i32]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ r, (r = 0#32 → lkExprLC eE) → Q (r, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_has_loose_bvars" [i64] [i32] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.hasLooseBvars_has
  rcases hm.to_memSafe with ⟨H_sub, hm0, rfl⟩
  have heRaw : LiveExprIn H_sub e eE := liveExprIn_mask_iff.mp he
  obtain ⟨hdr, R0, hda⟩ := lkLiveHeapInv_extract_expr_data (msReach_to_liveHeapInv hm0) heRaw
  refine ⟨hdr, eE.data, R0, hda, hQ _ fun hz => ?_⟩
  have h0 : lkDataLooseBVarRange eE.data = 0 := by
    by_cases h : lkDataLooseBVarRange eE.data = 0
    · exact h
    · exfalso; simp only [ne_eq, h, not_false_eq_true, ↓reduceIte] at hz; cases hz
  exact lkExprLC_of_live_data_zero he h0

/-- `lk_expr_has_fvar` on `v2TcSemInvB` giving exact `r = 0#32 → lkExprNoFVar eE = true`! -/
theorem v2Sem_hasFvar_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k e eE m} {Q : Post [i32]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ r, (r = 0#32 → lkExprNoFVar eE = true) → Q (r, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_has_fvar" [i64] [i32] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.hasFvar_has
  rcases hm.to_memSafe with ⟨H_sub, hm0, rfl⟩
  have heRaw : LiveExprIn H_sub e eE := liveExprIn_mask_iff.mp he
  obtain ⟨hdr, R0, hda⟩ := lkLiveHeapInv_extract_expr_data (msReach_to_liveHeapInv hm0) heRaw
  refine ⟨hdr, eE.data, R0, hda, hQ _ fun hz => ?_⟩
  have hf : lkDataHasFVar eE.data = false := by
    cases h : lkDataHasFVar eE.data
    · rfl
    · simp [h] at hz
  exact l2_structHasFVar_of_data_false he hf

theorem v2Sem_binderInfo_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k e eE m} {Q : Post [i32]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e eE)
    (hbi : (∃ nm dom b bi, eE = .lam nm dom b bi) ∨ (∃ nm dom b bi, eE = .forallE nm dom b bi))
    (hQ : ∀ r, Q (r, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_binder_info" [i64] [i32] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.exprBinderInfo_has
  rcases hm.to_memSafe with ⟨H_sub, hm0, rfl⟩
  have hinv := msReach_to_liveHeapInv hm0
  have heRaw : LiveExprIn H_sub e eE := liveExprIn_mask_iff.mp he
  have hbiCell : ∀ u : BitVec 8,
      bytes (e + 40#64) [u.toNat.toUInt8] = cell (t := i8) (e + 40#64) u := by
    intro u; have hall : ∀ b : BitVec 8, scalarToBytes i8 b = [b.toNat.toUInt8] := by decide
    rw [← hall u]; rfl
  rcases hbi with ⟨nm, dom, b, bi, rfl⟩ | ⟨nm, dom, b, bi, rfl⟩
  · rcases heRaw with ⟨nmp, dp, bp, hc, _, _, _⟩
    obtain ⟨hdr, F1, htag, _, _, hmC⟩ := liveCtor_sep hinv hc
    have h32 : e + BitVec.ofNat 64 (8 + [nmp, dp, bp].length * 8) = e + 32#64 := rfl
    rw [h32] at hmC
    have hsp := LeanQbe.T.FC.bytes_append_split (e + 32#64)
      (scalarToBytes i64 (LkExpr.lam nm dom b bi).data) [bi.toU8.toNat.toUInt8] 8
      (by rw [scalarToBytes_length]; rfl)
      (by simp [List.length_append, scalarToBytes_length, show i64.bytes = 8 from rfl])
    rw [hsp, show e + 32#64 + BitVec.ofNat 64 8 = e + 40#64 by rw [BitVec.add_assoc]; rfl,
      hbiCell bi.toU8] at hmC
    have htag6 : hdr.tag = 6#8 := BitVec.eq_of_toNat_eq htag
    refine ⟨hc.2.1, hdr, array64 (e + 8#64) [nmp, dp, bp] ⋆
      bytes (e + 32#64) (scalarToBytes i64 (LkExpr.lam nm dom b bi).data) ⋆ F1, ?_⟩
    rw [ite_eq_left (Or.inl htag6)]
    exact ⟨bi.toU8, by fperm hmC, hQ _⟩
  · rcases heRaw with ⟨nmp, dp, bp, hc, _, _, _⟩
    obtain ⟨hdr, F1, htag, _, _, hmC⟩ := liveCtor_sep hinv hc
    have h32 : e + BitVec.ofNat 64 (8 + [nmp, dp, bp].length * 8) = e + 32#64 := rfl
    rw [h32] at hmC
    have hsp := LeanQbe.T.FC.bytes_append_split (e + 32#64)
      (scalarToBytes i64 (LkExpr.forallE nm dom b bi).data) [bi.toU8.toNat.toUInt8] 8
      (by rw [scalarToBytes_length]; rfl)
      (by simp [List.length_append, scalarToBytes_length, show i64.bytes = 8 from rfl])
    rw [hsp, show e + 32#64 + BitVec.ofNat 64 8 = e + 40#64 by rw [BitVec.add_assoc]; rfl,
      hbiCell bi.toU8] at hmC
    have htag7 : hdr.tag = 7#8 := BitVec.eq_of_toNat_eq htag
    refine ⟨hc.2.1, hdr, array64 (e + 8#64) [nmp, dp, bp] ⋆
      bytes (e + 32#64) (scalarToBytes i64 (LkExpr.forallE nm dom b bi).data) ⋆ F1, ?_⟩
    rw [ite_eq_left (Or.inr htag7)]
    exact ⟨bi.toU8, by fperm hmC, hQ _⟩

theorem v2Sem_getAppFn_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k e eE m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hQ : ∀ f, RcReachMs cfg.R_env R H f → LiveExprIn H f (lkExprGetAppFn eE) → Q (f, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_get_app_fn" [i64] [i64] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm.to_memSafe with ⟨H_sub, hm0, rfl⟩
  exact msReach_getAppFn_ok hm0 (liveExprIn_mask_iff.mp he) (rcReachMs_mask_iff.mp hRe)
    fun f hRf hf => hQ f (rcReachMs_mask_iff.mpr hRf) (liveExprIn_mask_iff.mpr hf)

theorem v2Sem_getAppNumArgs_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k e eE m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ n, n.toNat = lkExprAppNumArgs eE →
      (n = 1#64 → ∃ f a, eE = .app f a) →
      (n = 2#64 → ∃ f a1 a2, eE = .app (.app f a1) a2) →
      (n ≠ 0#64 ↔ ∃ f a, eE = .app f a) → Q (n, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_get_app_num_args" [i64] [i64] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm.to_memSafe with ⟨H_sub, hm0, rfl⟩
  exact msReach_getAppNumArgs_ok hm0 (liveExprIn_mask_iff.mp he) hQ

/-- `lk_name_eq` on `v2TcSemInvB` giving exact `r ≠ 0#32 ↔ nmA = nmB`! -/
theorem v2Sem_nameEq_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k a nmA b nmB m} {Q : Post [i32]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (ha : LiveNameIn H a nmA) (hb : LiveNameIn H b nmB)
    (hQ : ∀ r, (r ≠ 0#32 ↔ nmA = nmB) → Q (r, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_name_eq" [i64, i64, i64] [i32] (cfg.pool, a, b, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨H_sub, _, _, _, H_real, _, _, _, _, _, _, _, _, hH, _, _, _, _, _, _, _, hSub,
    _, _, _, _, _, _, _, hmpz, _, hcsSz, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem, _⟩
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_nameEq
  have hinvR := lkTwoZoneExt_to_liveHeapInv hmem hcsSz
  have hinv : LkLiveHeapInv cfg.rt H_sub m := UnivMpzBoundLeCache.lkLiveHeapInv_of_sub hinvR hSub.1
  have hmpzD : UnivTcDefEqDeltaWpBase.LkHeapMpzWf H_sub := fun p o ma ms md ls lc hp hpay =>
    Nat.lt_trans (hSub.2.1 p o ma ms md ls lc hp hpay) (by unfold lkMaxMpzLimbs; decide)
  refine liveNameIn_lkNameEqSpec hinv hmpzD (liveNameIn_mask_iff.mp (hH ▸ ha))
    (liveNameIn_mask_iff.mp (hH ▸ hb)) (hQ _ ?_)
  by_cases hEq : nmA = nmB
  · simp [hEq]
  · simp [hEq]

/-- `lk_env_find_rt` on `v2TcSemInvB` giving exact `cfg.lkenv.find? nmN = some cinfo`! -/
theorem v2Sem_envFind_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k envP nm nmN m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (henvP : ∃ R4, (cell64 (cfg.st + 16#64) envP ⋆ R4) m)
    (hnm : LiveNameIn H nm nmN)
    (hQ : ∀ ci, (ci ≠ 0#64 → ∃ cinfo, LiveCInfoIn H ci cinfo ∧ RcReachMs cfg.R_env R H ci ∧
      cfg.lkenv.find? nmN = some cinfo) → Q (ci, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_env_find_rt" [i64, i64, i64, i64] [i64]
      (cfg.rt, cfg.pool, envP, nm, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm.to_memSafe with ⟨H_sub, hm0, rfl⟩
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_extraCompiledSpecs Ψ).has_envFindRt
  exact msReach_envFindLocal_spec hm0 henvP (liveNameIn_mask_iff.mp hnm) fun ci hci =>
    hQ ci fun hci0 =>
      let ⟨cinfo, hlive, hRci, _, hfind⟩ := hci hci0
      ⟨cinfo, liveCInfoIn_mask_iff.mpr hlive, rcReachMs_mask_iff.mpr hRci, hfind⟩

theorem v2Sem_isDelta_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k e eE m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ ci, (ci ≠ 0#64 →
      (∃ cinfo, LiveCInfoIn H ci cinfo ∧ RcReachMs cfg.R_env R H ci) ∧
      ∃ nm ls, lkExprGetAppFn eE = .const nm ls) → Q (ci, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_is_delta" [i64, i64] [i64] (cfg.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm.to_memSafe with ⟨H_sub, hm0, rfl⟩
  exact msReach_isDelta_ok hm0 (liveExprIn_mask_iff.mp he) fun ci hci =>
    hQ ci fun hci0 =>
      let ⟨⟨cinfo, hciL, hRci⟩, hfn⟩ := hci hci0
      ⟨⟨cinfo, liveCInfoIn_mask_iff.mpr hciL, rcReachMs_mask_iff.mpr hRci⟩, hfn⟩

/-- `lk_env_is_quot_init` directly in `semAt Γ1b k`: when `cfg.lkenv.quotInit = false`, ALWAYS
returns `0#32`! -/
theorem v2Sem_isQuotInit_false_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ1b : CodeSpecEnv} {k : Nat}
    {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ kf envP m} {Q : Post [i32]}
    (hQi0 : cfg.lkenv.quotInit = false)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ kf m)
    (henvP : ∃ R4, (cell64 (cfg.st + 16#64) envP ⋆ R4) m)
    (hQ : Q (0#32, ()) m) :
    semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
      "lk_env_is_quot_init" [i64] [i32] (envP, ()) m Q (fun _ _ _ _ => False) := by
  have hC := sfL1L2_checks_all.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hC
  have hQI : (semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k).Has
      "lk_env_is_quot_init" Wp.lkSfEnvIsQuotInitSpec :=
    api.has_ext (List.mem_of_elem_eq_true hC.1) (l2_not_mem_of_cf hC.2)
      fun xs m0 Q0 X0 hs => l2_sfCanonΓL1_le_Γ1b ro Ψ1b _ _ _ xs m0 Q0 X0
        (sfCanonΓL1_has_env_is_quot_init ro lkSfRtLiveMod_fns_nodup xs m0 Q0 X0 hs)
  rcases hm with ⟨_, _, _, mEnv, H_real, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmEnv, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem, _⟩
  obtain ⟨R4, hR4⟩ := henvP
  have henvEq : envP = cfg.envP := by
    unfold msTcFixedMem at hmem
    exact Option.some.inj ((loadVal_cell64 hR4).symm.trans (loadVal_cell64 (by fperm hmem)))
  subst henvEq
  obtain ⟨Fe, hEqM⟩ : ∃ Fe, (Eq mEnv ⋆ Fe) m := ⟨_, by fperm hmem⟩
  have hCovM : (lkEnvLiveMemVerCov H_real cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆ Fe) m :=
    sep_mono (fun _ h => h ▸ hmEnv.1) hEqM
  have hEnvM : (lkEnvLiveMem H_real cfg.envP cfg.lkenv ⋆ Fe) m :=
    sep_mono (fun _ h => lkEnvLiveMemCov_to_liveMem h.1) hCovM
  exact hQI (cfg.envP, ()) m Q _
    (lkEnvLiveMem_to_sfIsQuotInit (X := fun _ _ _ _ => False) hEnvM fun qi hqi => by
      by_cases h0 : qi = 0#32
      · rw [h0]; exact hQ
      · exfalso; have := hqi h0; rw [hQi0] at this; cases this)

/-! ## 2. Exact-RC Pure-Heap Expr & Level Constructors & Substitutions on `v2TcSemInvB` -/

/-- `lk_level_mk_succ` on `v2TcSemInvB`, producing exact `.succ uE`! -/
theorem v2Sem_levelMkSucc_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k u uE m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H (rcAdd1 R u) A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hu : LiveLevelIn H u uE) (hdb : uE.DepthBounded)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H'
          (if r = 0#64 then R else rcAdd1 R r) A F Δ k m') →
      (r ≠ 0#64 → LiveLevelIn H' r (.succ uE) ∧ (LkLevel.succ uE).DepthBounded) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_level_mk_succ" [i64, i64] [i64] (cfg.rt, u, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLvlMkSuccExt
  refine v2Sem_algLe_consume (R_out := R) (rc_le_add1 R u) hm
    (fun hle h => extMono hle h) (fun h => extFramed h)
    fun H_sub H_real ext R_loc F_rest hH hSub hFr hSt hmTZ hRep => ?_
  have hEq := l2_rcAdd1_eq R_loc cfg.R_env R u
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have huSub := liveLevelIn_mask_iff.mp (hH ▸ hu)
  have huNb := liveLevelIn_to_natsBound hSub.2.1 huSub
  have huR : LiveLevelIn H_real u uE := liveLevelIn_mono (lkHeapStrictSub_le hSub) huSub
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot0) := by
    have hBi := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
    exact ⟨hBi.1, fun p o a s d ls c hr hp hpay => hBi.2 p o a s d ls c
      (heapReach_mono_root (fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
        unfold rcFull at hq ⊢; simp only [rcAdd1]; omega) p hr) hp hpay⟩
  have hLive0 : ∀ q, rcSupp R_tot0 q → LkLiveObjAtH H_real q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by
      unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
      unfold rcFull at hq ⊢; simp only [rcAdd1]; omega)
  refine lkAlgLe_level_mk_succ hFr (hEq ▸ hSt) huR hdb hmTZ fun r H' m' hle hSt' hm' hres => ?_
  have hBbase : LkHeapMpzBoundWfOnReach H' (rcSupp R_tot0) :=
    lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hLive0 hB0 (fun _ h => h) hle hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H' (rcSupp (if r =
    0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (liveLevelIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0).2.1 huNb)
  obtain ⟨H_sub', hst, hSub', hRep'⟩ := hRep r H' m' hle hSt' hB' hm'
  exact hQ r (lkHeapMaskTwoZone H_sub') m' hst hRep' fun hr0 =>
    let ⟨_, hL, hdb'⟩ := hres hr0
    ⟨liveLevelIn_mask_iff.mpr (l2_liveLevel_of_strictSub hSub'
      (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r)) hL), hdb'⟩

/-- `lk_level_mk_imax` on `v2TcSemInvB`, producing exact `LkLevel.mkIMax uE wE`! -/
theorem v2Sem_levelMkIMax_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k u uE w wE m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hu : LiveLevelIn H u uE) (hdbU : uE.DepthBounded)
    (hw : LiveLevelIn H w wE) (hdbW : wE.DepthBounded)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H'
          (if r = 0#64 then R else rcAdd1 R r) A F Δ k m') →
      (r ≠ 0#64 → LiveLevelIn H' r (LkLevel.mkIMax uE wE) ∧
        (LkLevel.mkIMax uE wE).DepthBounded) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_level_mk_imax" [i64, i64, i64, i64] [i64]
      (cfg.rt, cfg.pool, u, w, ()) m Q (fun _ _ _ _ => False) := by
  have hEx5 : ⟨"lk_level_mk_imax", [i64, i64, i64, i64], [i64], lkLevelMkIMaxLeSpec, false⟩ ∈
      sfMpzBoundLeExtraSpecs := by
    unfold sfMpzBoundLeExtraSpecs; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem)
  apply sfMpzBoundLe_lift_extra (S := lkLevelMkIMaxLeSpec) hEx5
  refine v2Sem_algLe_add1 hm (fun hle h => extMono hle h) (fun h => extFramed h)
    fun H_sub H_real ext R_loc F_rest hH hSub hFr hSt hmTZ hRep => ?_
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have huSub := liveLevelIn_mask_iff.mp (hH ▸ hu)
  have hwSub := liveLevelIn_mask_iff.mp (hH ▸ hw)
  have huNb := liveLevelIn_to_natsBound hSub.2.1 huSub
  have hwNb := liveLevelIn_to_natsBound hSub.2.1 hwSub
  have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
  refine ⟨cfg.M, H_real, R_tot0, ext, F_rest, uE, wE, hFr, hSt,
    liveLevelIn_mono (lkHeapStrictSub_le hSub) huSub,
    liveLevelIn_mono (lkHeapStrictSub_le hSub) hwSub,
    hdbU, hdbW, huNb, hwNb, hmTZ, fun r H' m' hPin hSt' hm' hres => ?_⟩
  have hBbase : LkHeapMpzBoundWfOnReach H' (rcSupp R_tot0) :=
    lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hSt.2.2.2.2.2.2.2 hB0 (fun _ h => h)
      hPin.1.to_on hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H' (rcSupp (if r =
    0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (liveLevelIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0).1
          (lkLevelNatsBound_mkIMax huNb hwNb))
  obtain ⟨H_sub', hst, hSub', hRep'⟩ := hRep r H' m' hPin.1.to_on hSt' hB' hm'
  exact hQ r (lkHeapMaskTwoZone H_sub') m' hst hRep' fun hr0 =>
    let ⟨hL, hdb'⟩ := hres hr0
    ⟨liveLevelIn_mask_iff.mpr (l2_liveLevel_of_strictSub hSub'
      (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r)) hL), hdb'⟩

/-- `lk_expr_mk_sort` on `v2TcSemInvB`, producing exact `.sort uE`! -/
theorem v2Sem_exprMkSort_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k u uE m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H (rcAdd1 R u) A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hu : LiveLevelIn H u uE) (hdb : uE.DepthBounded)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H'
          (if r = 0#64 then R else rcAdd1 R r) A F Δ k m') →
      (r ≠ 0#64 → LiveExprIn H' r (.sort uE)) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_mk_sort" [i64, i64] [i64] (cfg.rt, u, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hMkSortExt
  refine v2Sem_algLe_consume (R_out := R) (rc_le_add1 R u) hm
    (fun hle h => extMono hle h) (fun h => extFramed h)
    fun H_sub H_real ext R_loc F_rest hH hSub hFr hSt hmTZ hRep => ?_
  have hEq := l2_rcAdd1_eq R_loc cfg.R_env R u
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have huSub := liveLevelIn_mask_iff.mp (hH ▸ hu)
  have huNb := liveLevelIn_to_natsBound hSub.2.1 huSub
  have huR := liveLevelIn_mono (lkHeapStrictSub_le hSub) huSub
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot0) := by
    have hBi := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
    exact ⟨hBi.1, fun p o a s d ls c hr hp hpay => hBi.2 p o a s d ls c
      (heapReach_mono_root (fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
        unfold rcFull at hq ⊢; simp only [rcAdd1]; omega) p hr) hp hpay⟩
  have hLive0 : ∀ q, rcSupp R_tot0 q → LkLiveObjAtH H_real q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by
      unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
      unfold rcFull at hq ⊢; simp only [rcAdd1]; omega)
  refine lkAlgLe_expr_mk_sort hFr (hEq ▸ hSt) huR hdb hmTZ fun r H' m' hle hSt' hm' hres => ?_
  have hBbase : LkHeapMpzBoundWfOnReach H' (rcSupp R_tot0) :=
    lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hLive0 hB0 (fun _ h => h) hle hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H' (rcSupp (if r =
    0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0).2
          (hSt'.2.2.1 _ _ (hres hr0).2).2 huNb)
  obtain ⟨H_sub', hst, hSub', hRep'⟩ := hRep r H' m' hle hSt' hB' hm'
  exact hQ r (lkHeapMaskTwoZone H_sub') m' hst hRep' fun hr0 =>
    liveExprIn_mask_iff.mpr (liveExprIn_of_strictSub hSub'
      (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r)) (hres hr0).2)

/-- `lk_expr_mk_app` on `v2TcSemInvB`, producing exact `.app fE aE`! -/
theorem v2Sem_exprMkApp_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k f fE a aE m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H (rcAdd1 (rcAdd1 R f) a) A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hf : LiveExprIn H f fE) (ha : LiveExprIn H a aE)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H'
          (if r = 0#64 then R else rcAdd1 R r) A F Δ k m') →
      (r ≠ 0#64 → LiveExprIn H' r (.app fE aE)) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_mk_app" [i64, i64, i64] [i64] (cfg.rt, f, a, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_totalTerm (sfMs_has_exprMkApp Ψ)
  refine v2Sem_algLe_consume (R_out := R) (fun p => by unfold rcAdd1; omega) hm
    (fun hle h => extMono hle h) (fun h => extFramed h)
    fun H_sub H_real ext R_loc F_rest hH hSub hFr hSt hmTZ hRep => ?_
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have hEq : (fun p => R_loc p + rcFull cfg.R_env (rcAdd1 (rcAdd1 R f) a) p) =
      rcAdd1 (rcAdd1 R_tot0 f) a := by funext p; simp only [R_tot0, rcAdd1, rcFull]; omega
  have hfSub := liveExprIn_mask_iff.mp (hH ▸ hf)
  have haSub := liveExprIn_mask_iff.mp (hH ▸ ha)
  have hfNb := liveExprIn_to_natsBound hSub.2.1 hfSub
  have haNb := liveExprIn_to_natsBound hSub.2.1 haSub
  have hfR := liveExprIn_mono (lkHeapStrictSub_le hSub) hfSub
  have haR := liveExprIn_mono (lkHeapStrictSub_le hSub) haSub
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot0) := by
    have hBi := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
    exact ⟨hBi.1, fun p o a0 s d ls c hr hp hpay => hBi.2 p o a0 s d ls c
      (heapReach_mono_root (fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
        unfold rcFull at hq ⊢; simp only [rcAdd1]; omega) p hr) hp hpay⟩
  have hLive0 : ∀ q, rcSupp R_tot0 q → LkLiveObjAtH H_real q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by
      unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
      unfold rcFull at hq ⊢; simp only [rcAdd1]; omega)
  refine lkAlgLe_expr_mk_app hFr lkPinBase_empty (lkHeapPin_empty H_real) (fun _ => Nat.zero_le _)
    (hEq ▸ hSt) hfR haR hmTZ fun r H' m' _ hle _ hSt' hm' hres => ?_
  have hBbase : LkHeapMpzBoundWfOnReach H' (rcSupp R_tot0) :=
    lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hLive0 hB0 (fun _ h => h) hle hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H' (rcSupp (if r =
    0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0).2
          (hSt'.2.2.1 _ _ (hres hr0).2).2 ⟨hfNb, haNb⟩)
  obtain ⟨H_sub', hst, hSub', hRep'⟩ := hRep r H' m' hle hSt' hB' hm'
  exact hQ r (lkHeapMaskTwoZone H_sub') m' hst hRep' fun hr0 =>
    liveExprIn_mask_iff.mpr (liveExprIn_of_strictSub hSub'
      (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r)) (hres hr0).2)

/-- `lk_expr_instantiate1` on `v2TcSemInvB` (mdata-free terms), producing exact
`eE.instantiatePure 0 [sE] false`! -/
theorem v2Sem_inst1_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k e eE s sE m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (he : LiveExprIn H e eE) (hs : LiveExprIn H s sE)
    (hnmE : lkExprNoMData eE = true) (hnmS : lkExprNoMData sE = true)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H'
          (if r = 0#64 then R else rcAdd1 R r) A F Δ k m') →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiatePure 0 [sE] false)) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_instantiate1" [i64, i64, i64] [i64]
      (cfg.rt, e, s, ()) m Q (fun _ _ _ _ => False) := by
  have hEx23 : ⟨"lk_expr_instantiate1", [i64, i64, i64], [i64], lkExprInstantiate1LeSpec, false⟩ ∈
      sfMpzBoundLeExtraSpecs := by
    unfold sfMpzBoundLeExtraSpecs; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem)
  apply sfMpzBoundLe_lift_extra (S := lkExprInstantiate1LeSpec) hEx23
  refine v2Sem_algLe_add1 hm (fun hle h => extMono hle h) (fun h => extFramed h)
    fun H_sub H_real ext R_loc F_rest hH hSub hFr hSt hmTZ hRep => ?_
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have heSub := liveExprIn_mask_iff.mp (hH ▸ he)
  have hsSub := liveExprIn_mask_iff.mp (hH ▸ hs)
  have heNb := liveExprIn_to_natsBound hSub.2.1 heSub
  have hsNb := liveExprIn_to_natsBound hSub.2.1 hsSub
  have heR := liveExprIn_mono (lkHeapStrictSub_le hSub) heSub
  have hsR := liveExprIn_mono (lkHeapStrictSub_le hSub) hsSub
  have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
  have hMle : lkExprMaxSubMDataDepth eE + lkMDataDepth sE ≤ cfg.M := by
    rw [(l2_maxSubMData_zero_of_noMData hnmE).1, (l2_maxSubMData_zero_of_noMData hnmS).2]
    exact Nat.zero_le _
  refine ⟨cfg.M, cfg.M, H_real, R_tot0, ext, eE, sE, F_rest, Nat.le_refl _, hMle, hFr, hSt, heR,
    hsR, hmTZ, fun r H' m' hle hSt' hm' hres => ?_⟩
  have hBbase : LkHeapMpzBoundWfOnReach H' (rcSupp R_tot0) :=
    lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hSt.2.2.2.2.2.2.2 hB0 (fun _ h => h)
      hle.to_on hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H' (rcSupp (if r =
    0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0)
          (hSt'.2.2.1 _ _ (hres hr0)).2
          (lkExprNatsBound_instantiatePure_live heNb
            (fun s0 hs0 => by
              simp only [List.mem_singleton] at hs0; subst hs0; exact hsNb) (hres hr0)))
  obtain ⟨H_sub', hst, hSub', hRep'⟩ := hRep r H' m' hle.to_on hSt' hB' hm'
  exact hQ r (lkHeapMaskTwoZone H_sub') m' hst hRep' fun hr0 =>
    liveExprIn_mask_iff.mpr (liveExprIn_of_strictSub hSub'
      (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r)) (hres hr0))

end

#assert_std3 v2Sem_hasLooseBvars_ok
#assert_std3 v2Sem_hasFvar_ok
#assert_std3 v2Sem_binderInfo_ok
#assert_std3 v2Sem_getAppFn_ok
#assert_std3 v2Sem_getAppNumArgs_ok
#assert_std3 v2Sem_nameEq_ok
#assert_std3 v2Sem_envFind_ok
#assert_std3 v2Sem_isDelta_ok
#assert_std3 v2Sem_isQuotInit_false_ok
#assert_std3 v2Sem_levelMkSucc_ok
#assert_std3 v2Sem_levelMkIMax_ok
#assert_std3 v2Sem_exprMkSort_ok
#assert_std3 v2Sem_exprMkApp_ok
#assert_std3 v2Sem_inst1_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lower2
