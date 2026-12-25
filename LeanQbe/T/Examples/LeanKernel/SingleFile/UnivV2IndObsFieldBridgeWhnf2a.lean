/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeWhnf
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsHeader
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseTcBridge
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Field Bridge — Compiled WHNF-Inert & Stage-3 Positivity WHNF
  (`SingleFile/UnivV2IndObsFieldBridgeWhnf2a`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Shared Two-Zone/Cache Helpers (`v2Obs_fb2_*`):** exported for
   `UnivV2IndObsFieldBridgeInfer` (`fb2_mem_core_fns`, `fb2_td_mem_mono`, `fb2_env_mem_mono`,
   `fb2_map_es_in_mem`, `fb2_pset_es_in_mem`, `fb2_env_es_in_mem`, `fb2_env_base_in_mem`,
   `fb2_cacheBuf_ins`, `fb2_setErr_zero`, `fb2_syncEnv_noop`, `fb2_exprTail_step`,
   `fb2_lift_l2_to_canon`).
2. **Shared Helpers (`v2Obs_fb2_*`):** exported for `UnivV2IndObsFieldBridgeWhnf2` & `Infer`.
3. **`v2Obs_fb2_reduceNat_inert`, `v2Obs_fb2_unfoldDef_inert`, `v2Obs_fb2_cacheBuf_upd_c3`, &
   `v2Obs_fb2_whnfCore_inert`:** inner `semAt Γ1b k` WHNF-inert steppers for `Whnf2`!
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
    throwError "SingleFile.UnivV2IndObsFieldBridgeWhnf2 leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeWhnf2a

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
  Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Core.ProofsCoreAlgReplace (lkAppSpineMem lkExprGetAppFnSpec lkExprGetAppNumArgsSpec)
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge
open TypeChecker.State TypeChecker.LocalCtxProofs TypeChecker.Whnf TypeChecker.Infer
  TypeChecker.Recursor TypeChecker.Engine TypeChecker.EngineProofs
open TypeChecker.EngineWpState TypeChecker.EngineWpState2 TypeChecker.EngineWpCore
  TypeChecker.EngineWpCore2 TypeChecker.EngineWpWhnf TypeChecker.EngineWpRecursor
  TypeChecker.EngineWpFullRec
open Spec
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpBase (liveCtor_sep lkLctxIsLetFvarSpec lkSfEnvFindLocalSpec
  lkSfEnvFindRtLocalSpec lkEnvFindSlot_some_props)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv
  lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open UnivTcCicEnvWpMaps (lkTcUnfoldCoreLiveSpec)
open UnivTcCicEnvWpCacheBase (lkExpr_eqv_symm)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv sfAssemblyCore_extraCompiledSpecs
  sfAssemblyCore_whnfRecCompiledSpecs)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH lkExprTag liveExprIn_lkObjTagSpec liveExprIn_appSpine
  lkExprAppDecomp)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp liveExprIn_ne_zero liveExprIn_liveObjAtH)
open UnivTcTotalTermBase (LiveLctxChainMemSafe LiveLctxEntryMemSafe)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub lkHeapReachPart lkHeapReachPart_strictSub)
open UnivMpzBoundLeCache (lkLiveHeapInv_of_sub)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm sfMsUnfoldCoreLe2Spec)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcBudgetStepMemSafeBase (lkTcFullRecMod_fns_sub_lkSfTcEngineSccMod
  lk_sf_tc_unfold_app_spine_cCall_wp lk_sf_tc_unfold_definition_cCall_wp)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeState UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe
open UnivV2IndObsFinalCloseTcBridge (v2Obs_liveHeapInv_expr_det v2Obs_canon_has_alloc_free_err_dec)
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnfCore UnivV2IndObsFieldBridgeWhnf
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

/-! ## 0. Shared Building Blocks (Public for `UnivV2IndObsFieldBridgeInfer`) -/

public section

theorem v2Obs_fb2_cell64_mem_base {a v : BitVec 64} {m : Mem 64} (hm : cell64 a v m) : a ∈ m := by
  have h1 : m = (Int.toBytes 8 v.toInt).At a := hm.symm
  rw [h1, ExtHashMap.mem_iff_isSome_getElem?,
    get?_At _ _ _ (by rw [Int.toBytes_length]; decide)]
  simp [BitVec.sub_self, Int.toBytes_length]

theorem v2Obs_fb2_mem_core_fns {f : Fn} (hf : f ∈ lkTcCoreRecFns) : f ∈ lkSfTcEngineSccMod.fns :=
  lkTcFullRecMod_fns_sub_lkSfTcEngineSccMod f (by
    dsimp only [lkTcFullRecMod, lkTcFullRecFns]
    simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl hf))))

theorem v2Obs_fb2_bagOfMapSlots_pos {ss : List LkExprMapSlot} {s : LkExprMapSlot}
    (hs : s ∈ ss) (hst : s.st = 1#32) :
    0 < bagOfExprMapSlots ss s.key ∧ 0 < bagOfExprMapSlots ss s.val := by
  induction ss with
  | nil => cases hs
  | cons x xs ih =>
    dsimp only [bagOfExprMapSlots]
    rcases List.mem_cons.mp hs with rfl | htl
    · rw [ite_eq_left hst]; unfold bagAdd bagSingle; simp only [↓reduceIte]; omega
    · by_cases hx : x.st = 1#32
      · rw [ite_eq_left hx]; have ⟨h1, h2⟩ := ih htl; unfold bagAdd; omega
      · rw [ite_eq_right hx]; exact ih htl

theorem v2Obs_fb2_map_mem_mono {HA HB : LkHeapMap} {extA extB : AllocMap}
    {d : LkDecodeExprMapData} {mp : BitVec 64} {m : Mem 64}
    (hRaw : ∀ c, d.es ≠ 0#64 → extA d.es = some c → extB d.es = some c)
    (hm : d.mem (HA, extA) mp m) : d.mem (HB, extB) mp m := by
  unfold LkDecodeExprMapData.mem at hm ⊢
  by_cases h0 : d.es = 0#64
  · rw [ite_eq_left h0] at hm ⊢; exact hm
  · rw [ite_eq_right h0] at hm ⊢
    cases htk : d.tokEs with
    | none => simp only [htk] at hm ⊢
    | some c => simp only [htk] at hm ⊢; exact ⟨hm.1, hm.2.1, ⟨hRaw c h0 hm.2.2.1.1, hm.2.2.1.2⟩,
        hm.2.2.2⟩

theorem v2Obs_fb2_pset_mem_mono {HA HB : LkHeapMap} {extA extB : AllocMap}
    {d : LkDecodeExprPsetData} {mp : BitVec 64} {m : Mem 64}
    (hRaw : ∀ c, d.es ≠ 0#64 → extA d.es = some c → extB d.es = some c)
    (hm : d.mem (HA, extA) mp m) : d.mem (HB, extB) mp m := by
  unfold LkDecodeExprPsetData.mem at hm ⊢
  by_cases h0 : d.es = 0#64
  · rw [ite_eq_left h0] at hm ⊢; exact hm
  · rw [ite_eq_right h0] at hm ⊢
    cases htk : d.tokEs with
    | none => simp only [htk] at hm ⊢
    | some c => simp only [htk] at hm ⊢; exact ⟨hm.1, hm.2.1, ⟨hRaw c h0 hm.2.2.1.1, hm.2.2.1.2⟩,
        hm.2.2.2⟩

theorem v2Obs_fb2_td_mem_mono {HA HB : LkHeapMap} {extA extB : AllocMap}
    {td : LkDecodeTcStateData} {stRaw rt pool envRaw : BitVec 64} {m : Mem 64}
    (hRaw : ∀ q c,
      (q = td.c0.es ∨ q = td.c1.es ∨ q = td.c2.es ∨ q = td.c3.es ∨ q = td.c4.es ∨
       q = td.s0.es ∨ q = td.s1.es) → q ≠ 0#64 → extA q = some c → extB q = some c)
    (hm : td.mem (HA, extA) stRaw rt pool envRaw m) :
    td.mem (HB, extB) stRaw rt pool envRaw m := by
  unfold LkDecodeTcStateData.mem at hm ⊢
  have h0 := sep_mono (fun _ => v2Obs_fb2_map_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inl rfl) hne hp)) (by fperm hm)
  have h1 := sep_mono (fun _ => v2Obs_fb2_map_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inr (Or.inl rfl)) hne hp)) (by fperm h0)
  have h2 := sep_mono (fun _ => v2Obs_fb2_map_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inr (Or.inr (Or.inl rfl))) hne hp)) (by fperm h1)
  have h3 := sep_mono (fun _ => v2Obs_fb2_map_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hne hp)) (by fperm h2)
  have h4 := sep_mono (fun _ => v2Obs_fb2_map_mem_mono (HB := HB)
    (fun c hne hp =>
      hRaw _ c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hne hp)) (by fperm h3)
  have h5 := sep_mono (fun _ => v2Obs_fb2_pset_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hne hp))
    (by fperm h4)
  have h6 := sep_mono (fun _ => v2Obs_fb2_pset_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) hne hp))
    (by fperm h5)
  fperm h6

theorem v2Obs_fb2_env_mem_mono {HA HB : LkHeapMap} {extA extB : AllocMap}
    {ed : LkDecodeEnvData} {envRaw : BitVec 64} {m : Mem 64}
    (hRaw : ∀ c, ed.es ≠ 0#64 → extA ed.es = some c → extB ed.es = some c)
    (hm : ed.mem (HA, extA) envRaw m) : ed.mem (HB, extB) envRaw m := by
  unfold LkDecodeEnvData.mem at hm ⊢
  by_cases h0 : ed.es = 0#64
  · rw [ite_eq_left h0] at hm ⊢; exact hm
  · rw [ite_eq_right h0] at hm ⊢
    cases htk : ed.tokEs with
    | none => simp only [htk] at hm ⊢
    | some c => simp only [htk] at hm ⊢; exact ⟨hm.1, ⟨hRaw c h0 hm.2.1.1, hm.2.1.2⟩, hm.2.2⟩

theorem v2Obs_fb2_cacheBuf_ins {a : AllocMap} {es q : BitVec 64} {tok : Option Nat} {c : Nat} :
    (if es = 0#64 then a else match tok with | some k => AllocMap.insert a es k | none => a) q =
      some c ↔
    (es ≠ 0#64 ∧ q = es ∧ tok = some c) ∨
    ((es ≠ 0#64 → tok.isSome = true → q ≠ es) ∧ a q = some c) := by
  by_cases h0 : es = 0#64
  · rw [ite_eq_left h0]; simp [h0]
  · rw [ite_eq_right h0]
    cases tok with
    | none => simp [h0]
    | some k =>
      by_cases hqe : q = es
      · subst hqe; simp [h0, AllocMap.insert]
      · simp [h0, hqe, AllocMap.insert]

theorem v2Obs_fb2_map_es_in_mem {H : LkHeapMap} {ext : AllocMap} {d : LkDecodeExprMapData}
    {mp : BitVec 64} {m : Mem 64} (hMap : sfSafeExprMapInv (H, ext) d) (hne : d.es ≠ 0#64)
    (hm : d.mem (H, ext) mp m) : d.es ∈ m := by
  unfold LkDecodeExprMapData.mem at hm; rw [ite_eq_right hne] at hm
  obtain ⟨hcp, _, _, _, _, htok, hsl, _⟩ := hMap.2 hne
  rw [htok] at hm
  have hneSl : d.slots ≠ [] := fun hn => by rw [hn] at hsl; simp at hsl; omega
  exact sep_mem_of_left (by fperm hm.2.2.2 : (lkExprMapSlotsMem d.es d.slots ⋆ _) m) fun _ hS => by
    cases hsl' : d.slots with
    | nil => exact absurd hsl' hneSl
    | cons s0 _ =>
      rw [hsl'] at hS; unfold lkExprMapSlotsMem LkExprMapSlot.atPtr at hS
      exact sep_mem_of_left (by fperm hS : (cell64 d.es s0.key ⋆ _) _)
        fun _ => v2Obs_fb2_cell64_mem_base

theorem v2Obs_fb2_pset_es_in_mem {H : LkHeapMap} {ext : AllocMap} {d : LkDecodeExprPsetData}
    {mp : BitVec 64} {m : Mem 64} (hPset : sfSafeExprPsetInv (H, ext) d) (hne : d.es ≠ 0#64)
    (hm : d.mem (H, ext) mp m) : d.es ∈ m := by
  unfold LkDecodeExprPsetData.mem at hm; rw [ite_eq_right hne] at hm
  obtain ⟨hcp, _, _, _, _, htok, hsl, _⟩ := hPset.2 hne
  rw [htok] at hm
  have hneSl : d.slots ≠ [] := fun hn => by rw [hn] at hsl; simp at hsl; omega
  exact sep_mem_of_left (by fperm hm.2.2.2 : (lkExprPsetSlotsMem d.es d.slots ⋆ _) m) fun _ hS => by
    cases hsl' : d.slots with
    | nil => exact absurd hsl' hneSl
    | cons s0 _ =>
      rw [hsl'] at hS; unfold lkExprPsetSlotsMem LkExprPsetSlot.atPtr at hS
      exact sep_mem_of_left (by fperm hS : (cell64 d.es s0.a ⋆ _) _)
        fun _ => v2Obs_fb2_cell64_mem_base

theorem v2Obs_fb2_env_es_in_mem {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {envRaw : BitVec 64} {m : Mem 64} (hEnv : sfSafeEnvInv (H, ext) envRaw ed) (hne : ed.es ≠ 0#64)
    (hm : ed.mem (H, ext) envRaw m) : ed.es ∈ m := by
  unfold LkDecodeEnvData.mem at hm; rw [ite_eq_right hne] at hm
  obtain ⟨hcp, _, _, _, _, htok, hsl, _⟩ := hEnv.2.2 hne
  rw [htok] at hm
  have hneSl : ed.slots ≠ [] := fun hn => by rw [hn] at hsl; simp at hsl; omega
  exact sep_mem_of_left (by fperm hm.2.2 : (lkEnvSlots ed.es ed.slots ⋆ _) m) fun _ hS => by
    cases hsl' : ed.slots with
    | nil => exact absurd hsl' hneSl
    | cons s0 _ =>
      rw [hsl'] at hS; unfold lkEnvSlots LkEnvSlot.atPtr at hS
      exact sep_mem_of_left (by fperm hS : (cell64 ed.es s0.name ⋆ _) _)
        fun _ => v2Obs_fb2_cell64_mem_base

theorem v2Obs_fb2_env_base_in_mem {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {envRaw : BitVec 64} {m : Mem 64} (hEnv : sfSafeEnvInv (H, ext) envRaw ed)
    (hm : ed.mem (H, ext) envRaw m) : envRaw ∈ m := by
  unfold LkDecodeEnvData.mem at hm
  by_cases hes : ed.es = 0#64
  · rw [ite_eq_left hes] at hm; unfold lkEnvFullMem lkEnvStructMem at hm
    exact sep_mem_of_left (by fperm hm.2.2) fun _ => v2Obs_fb2_cell64_mem_base
  · obtain ⟨_, _, _, _, _, htok, _⟩ := hEnv.2.2 hes
    rw [ite_eq_right hes, htok] at hm; unfold lkEnvFullMem lkEnvStructMem at hm
    exact sep_mem_of_left (by fperm hm.2.2) fun _ => v2Obs_fb2_cell64_mem_base

theorem v2Obs_fb2_syncEnv_noop {tc stRaw envRaw rt pool : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lh ln lp lps rd mrd fuel de1 de2 dnm hooks nms : BitVec 64} {ds er err pad : BitVec 32}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed)
    (hVer : td.envVer = lkTcEnvVerTag envRaw ed.ver)
    (hm : (sfTcMem tc stRaw lh ln lp ds er lps rd mrd fuel err pad de1 de2 dnm hooks nms ⋆
      td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) m)
    (hQ : Q () m) :
    lkTcSyncEnvSpec (tc, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨mE, mR, hu, hdj, hmE, hmR⟩ := sep_iff.mp (by fperm hm :
    (ed.mem (H, ext) envRaw ⋆ (sfTcMem tc stRaw lh ln lp ds er lps rd mrd fuel err pad
      de1 de2 dnm hooks nms ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆ F)) m)
  have hVerE : ∃ Re, (cell64 (envRaw + 40#64) ed.ver ⋆ Re) mE := by
    unfold LkDecodeEnvData.mem at hmE
    by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hmE; unfold lkEnvFullMem at hmE; exact ⟨_, by fperm hmE.2.2⟩
    · obtain ⟨_, _, _, _, _, htok, _⟩ := hEnv.2.2 hes
      rw [ite_eq_right hes, htok] at hmE; unfold lkEnvFullMem at hmE; exact ⟨_, by fperm hmE.2.2⟩
  obtain ⟨Re, hVerE⟩ := hVerE
  have hAll := sep_iff.mpr ⟨mE, mR, hu, hdj, hVerE, hmR⟩
  unfold sfTcMem LkDecodeTcStateData.mem at hAll
  have ⟨R0, hR0⟩ : ∃ R0, (cell64 tc stRaw ⋆ cell64 (stRaw + 16#64) envRaw ⋆
      cell64 (envRaw + 40#64) ed.ver ⋆ cell64 (stRaw + 208#64) td.envVer ⋆ R0) m :=
    ⟨_, by fperm hAll⟩
  refine ⟨stRaw, envRaw, ed.ver, td.envVer, R0, ?_, ?_⟩
  · rw [ite_eq_right hEnv.1]; exact hR0
  · dsimp only; rw [ite_eq_left hVer.symm]; exact hQ

theorem v2Obs_fb2_setErr_zero {tc stRaw lh ln lp lps rd mrd fuel hooks nms : BitVec 64}
    {ds er pad code : BitVec 32} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hm : (sfTcMem tc stRaw lh ln lp ds er lps rd mrd fuel 0#32 pad 0#64 0#64 0#64 hooks nms ⋆ F) m)
    (hQ : ∀ m',
      (sfTcMem tc stRaw lh ln lp ds er lps rd mrd fuel code pad 0#64 0#64 0#64 hooks nms ⋆ F) m' →
      Q () m') :
    lkTcSetErrSpec (tc, code, 0#64, 0#64, 0#64, ()) m Q (fun _ _ _ _ => False) := by
  refine ⟨0#32, pad, 0#64, 0#64, 0#64, _,
    by unfold sfTcMem sfKernelDiagMem at hm; unfold lkKernelDiagMem; fperm hm, ?_⟩
  rw [ite_eq_right (fun h : (0#32 : BitVec 32) ≠ 0#32 => h rfl)]
  intro m1 hm1
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  exact hQ m1 (by unfold lkKernelDiagMem at hm1; unfold sfTcMem sfKernelDiagMem; fperm hm1)

theorem v2Obs_fb2_cell32_dom_eq (a : BitVec 64) (v1 v2 : BitVec 32) {F : Mem 64 →
  Prop} {q : BitVec 64}
    {m : Mem 64} (hm : (cell (t := i32) a v2 ⋆ F) m)
    (h0 : ∀ m0, (cell (t := i32) a v1 ⋆ F) m0 → q ∈ m0) : q ∈ m := by
  obtain ⟨m1, m2, hu, hdj, hc2, hF⟩ := sep_iff.mp hm
  have hdom : ∀ x, x ∈ (Int.toBytes 4 v1.toInt).At a ↔ x ∈ (Int.toBytes 4 v2.toInt).At a := fun x =>
    by
    simp only [ExtHashMap.mem_iff_isSome_getElem?]
    rw [get?_At _ _ _ (by rw [Int.toBytes_length]; decide),
      get?_At _ _ _ (by rw [Int.toBytes_length]; decide)]
    simp [Int.toBytes_length]
  have hdj1 : ((Int.toBytes 4 v1.toInt).At a).inter m2 = ∅ := by
    simp only [ExtHashMap.eq_empty_iff_forall_not_mem, ExtHashMap.inter_eq,
      ExtHashMap.mem_inter_iff] at hdj ⊢
    intro x ⟨hx1, hx2⟩
    exact hdj x ⟨hc2 ▸ (hdom x).mp hx1, hx2⟩
  have hm0 := h0 (((Int.toBytes 4 v1.toInt).At a).union m2)
    (sep_iff.mpr ⟨(Int.toBytes 4 v1.toInt).At a, m2, rfl, hdj1, rfl, hF⟩)
  rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
  rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hm0
  exact hm0.imp (fun h => hc2 ▸ (hdom q).mp h) id

theorem v2Obs_fb2_exprTail_step {Γ : Env} {st rt pool envRaw stRaw lh ln r : BitVec 64}
    {te errFb : BitVec 32} {H0 H' : LkHeapMap} {ext0 ext' : AllocMap}
    {ed : LkDecodeEnvData} {td' : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {rest : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hErrMap : Γ.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hPost : v2IndTcPost st rt pool envRaw stRaw lh ln r 0#32 H0 H' ext0 ext' ed td' lctxN rest F m)
    (hRdy : v2ObsTcCachesReady H' envRaw ed lctxN td')
    (hOkOrErr : (r ≠ 0#64 ∧ te = 0#32) ∨ (r = 0#64 ∧ te ≠ 0#32))
    (hQ : ∀ (rOut : BitVec 64) (teOut : BitVec 32) (m' : Mem 64),
      v2IndTcPost st rt pool envRaw stRaw lh ln rOut teOut H0 H' ext0 ext' ed td' lctxN rest F m' →
      v2ObsTcCachesReady H' envRaw ed lctxN td' →
      (rOut = 0#64 → teOut ≠ 0#32) →
      (rOut ≠ 0#64 → rOut = r ∧ teOut = 0#32) →
      Q (rOut, ()) m') :
    v2IndTcExprTail Γ st r te errFb Q m := by
  unfold v2IndTcExprTail
  rcases hOkOrErr with ⟨hrNe, rfl⟩ | ⟨rfl, hteNe⟩
  · rw [ite_eq_right (by intro h; rcases h with h | h; exact hrNe h; exact h rfl)]
    exact hQ r 0#32 m hPost hRdy (fun h => absurd h hrNe) (fun _ => ⟨rfl, rfl⟩)
  · rw [ite_eq_left (Or.inl rfl), ite_eq_left rfl]; dsimp only; rw [ite_eq_left hteNe]
    refine ⟨fun a m1 => a.1 = lkSfTcErrToAdErr te ∧ m1 = m,
      hErrMap (te, ()) m _ _ ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨ae, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
    have hmP := hPost.2.2.2.2.2.2.2.2.2
    refine ⟨0#32, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hmP; fperm hmP, fun m2 hm2 => ?_⟩
    have hAeNe : lkSfTcErrToAdErr te ≠ 0#32 := by
      unfold lkSfTcErrToAdErr
      by_cases h13 : te.ule 13#32 = true
      · rw [ite_eq_left h13]; exact hteNe
      · rw [ite_eq_right h13]
        by_cases h1 : te = 14#32
        · rw [ite_eq_left h1]; decide
        · rw [ite_eq_right h1]
          by_cases h2 : te = 15#32
          · rw [ite_eq_left h2]; decide
          · rw [ite_eq_right h2]
            by_cases h3 : te = 16#32
            · rw [ite_eq_left h3]; decide
            · rw [ite_eq_right h3]
              by_cases h4 : te = 17#32
              · rw [ite_eq_left h4]; decide
              · rw [ite_eq_right h4]; decide
    have hPost2 : v2IndTcPost st rt pool envRaw stRaw lh ln 0#64 (lkSfTcErrToAdErr te) H0 H' ext0
        ext' ed td' lctxN rest F m2 := by
      rcases hPost with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩
      have hDom : ∀ q mx, v2IndTcOuterMem st rt pool envRaw stRaw lh ln (lkSfTcErrToAdErr te) F mx →
          (∀ m0, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F m0 → q ∈ m0) → q ∈ mx :=
        fun q mx hmx h0 =>
          v2Obs_fb2_cell32_dom_eq (st + 164#64) 0#32 (lkSfTcErrToAdErr te)
            (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
              sfLocalCtxMem (st + 168#64) lh ln pool ⋆
              sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)
            (by unfold v2IndTcOuterMem at hmx; fperm hmx)
            (fun m0 hm0 => h0 m0 (by unfold v2IndTcOuterMem; fperm hm0))
      have h8' := v2Obs_extSplit_dom_eq h8 hDom
      have h1' : LkDecodePreservesReach (H0, ext0) (H', ext')
          (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
          (fun q => q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
            ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln (lkSfTcErrToAdErr te) F mF →
              q ∈ mF) :=
        ⟨⟨h1.1.1, fun q sz tok hK hr => h1.1.2 q sz tok
          (hK.imp id (fun h => h.imp id (fun h => h.imp id (fun hF mF hmF =>
            v2Obs_fb2_cell32_dom_eq (st + 164#64) (lkSfTcErrToAdErr te) 0#32
              (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
                sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)
              (by unfold v2IndTcOuterMem at hmF; fperm hmF)
              (fun m0 hm0 => hF m0 (by unfold v2IndTcOuterMem; fperm hm0)))))) hr⟩, h1.2⟩
      exact ⟨h1', h2, h3, h4, h5, h6, h7, h8',
        fun q c hq mx hmx => v2ExtFramed_of_split (H := H') (rt := rt) (pool := pool) h8' q c hq mx
          (by unfold v2IndTcSliceMem at hmx; fperm hmx),
        by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm2⟩
    exact hQ 0#64 (lkSfTcErrToAdErr te) m2 hPost2 hRdy (fun _ => hAeNe) (fun h => absurd rfl h)

theorem v2Obs_fb2_lift_l2_to_canon {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hInL2 : nm ∈ lkSfTcEngineSccMod.fns.map Fn.name)
    (hNotPre : nm ∉ sfV2IndPreFns.map Fn.name)
    (hXFree : ∀ xs m Q X, S xs m Q X → S xs m Q (fun _ _ _ _ => False))
    (hSem : (semL2Plain (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
      lkSfAccHookMod.fns)).Has nm S) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has nm S := by
  let Γ1b := foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let G0 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2Plain Γ1b
  have hG0 : G0.Has nm S := fun xs m Q X hs => by
    dsimp only [G0, extendSemEnv]; rw [ite_eq_left hInL2]
    exact hSem xs m Q (fun _ _ _ _ => False) (hXFree xs m Q X hs)
  have hPre : (sfV2IndPreEnv ro sfBotCodeSpec G0).Has nm S := fun xs m Q X hs => by
    unfold sfV2IndPreEnv
    generalize sfV2IndPreFns = pf at hNotPre ⊢
    rw [foldFnEnv_eq_of_not_mem hNotPre]; exact hG0 xs m Q X hs
  exact fun xs m Q X hs =>
    v2Obs_preEnv_wired86_le_canon deps hL2Sub ro hL1Le _ _ _ xs m Q X (hPre xs m Q X hs)

theorem v2Obs_fb2_lctxAllCdecl_isLet0 {rt lctx lh ln lp e : BitVec 64}
    {H : LkHeapMap} {R : Bag} {lctxN : List (BitVec 64)} {eE : LkExpr} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hlctxNe : lctx ≠ 0#64) (hinv : LkLiveHeapInv rt H m)
    (hV2 : v2HeapInv H (bagAdd (v2BagOfOptPtr lh) R))
    (hLctx : LiveLctxChainMemSafe H lctxN lh) (hAll : v2ObsLctxAllCdecl H lctxN)
    (hMemCtx : ∃ F, (sfLocalCtxMem lctx lh ln lp ⋆ F) m)
    (he : LiveExprIn H e eE) (heR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R)) e)
    (hQ : Q (0#32, ()) m) :
    lkLctxIsLetFvarSpec (lctx, e, ()) m Q X := by
  let Rall := bagAdd (v2BagOfOptPtr lh) R
  let Hsub := lkHeapReachPart H (rcSupp Rall)
  have hSub := lkHeapReachPart_strictSub (H_real := H) (roots := rcSupp Rall) hV2.2
  have hleOn : LkHeapLeOn (HeapReach H (rcSupp Rall)) H Hsub :=
    fun p o hr hp => ⟨o, hSub.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩
  have hWfSub : LkHeapWf Hsub := fun p o hp => hV2.1.1 p o (hSub.1 p o hp)
  have hMpzSub : UnivTcWhnfDeepWpInstBase.LkHeapMpzBoundWf Hsub := hSub.2.1
  have hLhR : lh ≠ 1#64 → HeapReach H (rcSupp Rall) lh := fun hne => by
    cases hLctx with
    | nil => exact absurd rfl hne
    | cons _ hc _ _ =>
      exact TwoZoneReach.root (by
        simp only [Rall, rcSupp, bagAdd, v2BagOfOptPtr, hc.1, ↓reduceIte, bagSingle]; omega)
  have hLctxSub : LiveLctxChainMemSafe Hsub lctxN lh := by
    cases hLctx with
    | nil => exact .nil
    | cons h1 hc he' hr' =>
      exact UnivTcTotalTermBase.liveLctxChainMemSafe_mono_on hleOn (heapClosed_reach H _)
        (hLhR (fun hEq => by subst hEq; exact absurd hc.2.1 (by decide))) (.cons h1 hc he' hr')
  exact v2Obs_lctxAllCdecl_isLet0 hlctxNe (lkLiveHeapInv_of_sub hinv hSub.1) hWfSub hMpzSub
    hLctxSub (v2Obs_lctxAllCdecl_mono hleOn hLctx hLhR hAll)
    hMemCtx (liveExprIn_mono_on hleOn (heapClosed_reach H _) heR he) hQ

theorem v2Obs_fb2_lctxFindDeclFvar_ty {rt lctx lh ln lp e : BitVec 64}
    {H : LkHeapMap} {R : Bag} {lctxN : List (BitVec 64)} {fid : LkName} {tyE : LkExpr}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hlctxNe : lctx ≠ 0#64) (hinv : LkLiveHeapInv rt H m)
    (hV2 : v2HeapInv H (bagAdd (v2BagOfOptPtr lh) R))
    (hLctx : LiveLctxChainMemSafe H lctxN lh) (hNd : v2ObsLctxNoDup H lctxN)
    (hTy : v2ObsLctxFvarTy H lctxN fid tyE)
    (hMemCtx : ∃ F, (sfLocalCtxMem lctx lh ln lp ⋆ F) m)
    (he : LiveExprIn H e (.fvar fid)) (heR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R)) e)
    (hQ : ∀ dp ip fp up tp scD, dp ≠ 0#64 →
      LkTwoZoneCtor H LkPersistMap.empty dp 0 [ip, fp, up, tp] scD →
      LiveExprIn H tp tyE → HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R)) tp →
      Q (dp, ()) m) :
    lkLctxFindDeclFvarSpec (lctx, e, ()) m Q X := by
  let Rall := bagAdd (v2BagOfOptPtr lh) R
  let Hsub := lkHeapReachPart H (rcSupp Rall)
  have hSub := lkHeapReachPart_strictSub (H_real := H) (roots := rcSupp Rall) hV2.2
  have hleOn : LkHeapLeOn (HeapReach H (rcSupp Rall)) H Hsub :=
    fun p o hr hp => ⟨o, hSub.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩
  have hleBack : LkHeapLeOn (fun _ => True) Hsub H :=
    fun p o _ hp => ⟨o, hSub.1 p o hp, rfl, rfl, rfl, rfl⟩
  have hWfSub : LkHeapWf Hsub := fun p o hp => hV2.1.1 p o (hSub.1 p o hp)
  have hMpzSub : UnivTcWhnfDeepWpInstBase.LkHeapMpzBoundWf Hsub := hSub.2.1
  have hLhR : lh ≠ 1#64 → HeapReach H (rcSupp Rall) lh := fun hne => by
    cases hLctx with
    | nil => exact absurd rfl hne
    | cons _ hc _ _ =>
      exact TwoZoneReach.root (by
        simp only [Rall, rcSupp, bagAdd, v2BagOfOptPtr, hc.1, ↓reduceIte, bagSingle]; omega)
  have hLctxSub : LiveLctxChainMemSafe Hsub lctxN lh := by
    cases hLctx with
    | nil => exact .nil
    | cons h1 hc he' hr' =>
      exact UnivTcTotalTermBase.liveLctxChainMemSafe_mono_on hleOn (heapClosed_reach H _)
        (hLhR (fun hEq => by subst hEq; exact absurd hc.2.1 (by decide))) (.cons h1 hc he' hr')
  exact v2Obs_lctxFindDeclFvar_ty hlctxNe (lkLiveHeapInv_of_sub hinv hSub.1) hWfSub hMpzSub
    hLctxSub (v2ObsLctxNoDup_mono hleOn hWfSub hLctx hLhR hNd)
    (v2ObsLctxFvarTy_mono hleOn hLctx hLhR hTy)
    hMemCtx (liveExprIn_mono_on hleOn (heapClosed_reach H _) heR he)
    fun dp ip fp up tp scD hdp0 hcD htyS =>
      have htpR : HeapReach H (rcSupp Rall) tp := by
        rcases liveExprIn_liveObjAtH htyS with h0 | hsc | ⟨o, ho⟩
        · exact absurd h0 (liveExprIn_ne_zero htyS)
        · exact absurd (v2Obs_liveExpr_ctor_s1 htyS).2.1 (by rw [hsc]; decide)
        · unfold lkHeapReachPart at ho
          split at ho
          · assumption
          · cases ho
      hQ dp ip fp up tp scD hdp0 (lkTwoZoneCtor_monoOn hleBack.to_lkHeapMonoOn trivial hcD)
        (liveExprIn_mono_on hleBack (fun _ _ _ _ => trivial) trivial htyS) htpR

theorem v2Obs_fb2_liveExpr_ne_two {rt p : BitVec 64} {H : LkHeapMap} {e : LkExpr} {m : Mem 64}
    (hLh : LkLiveHeapInv rt H m) (he : LiveExprIn H p e) : p ≠ 2#64 := fun h2 => by
  subst h2
  rcases liveExprIn_liveObjAtH he with h0 | hsc | ⟨o, ho⟩
  · cases h0
  · simp [isTaggedScalar] at hsc
  · rcases hLh with ⟨F, hsep⟩
    obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwfL, _⟩, _⟩ := sep_iff.mp hsep
    have h16 := (hwfL 2#64 o ho).2.2.1
    revert h16; decide

theorem v2Obs_fb2_envRecArityOk_mono {H1 H2 : LkHeapMap} {ext1 ext2 : AllocMap}
    {envRaw : BitVec 64} {ed : LkDecodeEnvData} {R : Bag}
    (hEnv : sfSafeEnvInv (H1, ext1) envRaw ed) (hAr : v2EnvRecArityOk (H1, ext1) ed)
    (hWf2 : LkHeapWf H2) (hle : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed.bag R))) H1 H2) :
    v2EnvRecArityOk (H2, ext2) ed := by
  intro s rv hs hst hrv
  have hneEd : ed.es ≠ 0#64 := fun h0 => by rw [(hEnv.2.1 h0).2.2.2.1] at hs; cases hs
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hsnd, _, _⟩ := hEnv.2.2 hneEd
  obtain ⟨nm0, ci0, _, _, hci0, _⟩ := hsnd s hs hst
  have hbc : 0 < bagOfEnvSlots ed.slots s.cinfo := by
    have go : ∀ ss : List LkEnvSlot, s ∈ ss → (s.state &&& 3#64) = 1#64 →
        0 < bagOfEnvSlots ss s.cinfo := by
      intro ss; induction ss with
      | nil => intro h; cases h
      | cons x xs ih =>
        intro hm hst'; dsimp only [bagOfEnvSlots]
        rcases List.mem_cons.mp hm with rfl | htl
        · rw [ite_eq_left hst']; unfold bagAdd bagSingle; simp only [↓reduceIte]; omega
        · by_cases hx : (x.state &&& 3#64) = 1#64
          · rw [ite_eq_left hx]; have := ih htl hst'; unfold bagAdd; omega
          · rw [ite_eq_right hx]; exact ih htl hst'
    exact go ed.slots hs hst
  have hRc : HeapReach H1 (rcSupp (bagAdd ed.bag R)) s.cinfo :=
    TwoZoneReach.root (by unfold rcSupp bagAdd LkDecodeEnvData.bag; omega)
  have hEqC := liveCInfoIn_func hWf2 (liveCInfoIn_mono_on hle (heapClosed_reach H1 _) hRc hci0) hrv
  exact hAr s rv hs hst (hEqC ▸ hci0)

end

/-! ## 1. Internal `semAt Γ1b k` Helpers (`CInfo`, `EnvFind`, `AppSpine`, `Nat`, `Rec`, `Unfold`) -/

private theorem fb2_mem_whnf_rem {f : Fn} (hf : f ∈ lkTcWhnfRemFns) :
    f ∈ lkSfTcEngineSccMod.fns :=
  lkTcFullRecMod_fns_sub_lkSfTcEngineSccMod f (by
    dsimp only [lkTcFullRecMod, lkTcFullRecFns]
    simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr hf)))

private theorem fb2_mem_rec_rem {f : Fn} (hf : f ∈ lkTcRecursorRemFns) :
    f ∈ lkSfTcEngineSccMod.fns :=
  lkTcFullRecMod_fns_sub_lkSfTcEngineSccMod f (by
    dsimp only [lkTcFullRecMod, lkTcFullRecFns]
    simp only [List.mem_append]; exact Or.inl (Or.inr hf))

private theorem fb2_cinfo_tag {rt p : BitVec 64} {H : LkHeapMap} {ci : LkConstInfo}
    {m : Mem 64} (hLh : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H p ci) :
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) m ∧
      hdr.tag.setWidth 32 = match ci with
        | .axInfo _ => 0#32 | .defnInfo _ => 1#32 | .thmInfo _ => 2#32
        | .opaqueInfo _ => 3#32 | .quotInfo _ => 4#32 | .inductInfo _ => 5#32
        | .ctorInfo _ => 6#32 | .recInfo _ => 7#32 := by
  cases ci with
  | axInfo v | defnInfo v | thmInfo v | opaqueInfo v | quotInfo v | inductInfo v | ctorInfo v
  | recInfo v =>
    obtain ⟨vp, hc, _⟩ := hci
    obtain ⟨hdr, _, htg, _, _, hmH⟩ := liveCtor_sep hLh hc
    exact ⟨hc.2.1, hdr, _, by fperm hmH, by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htg]⟩

private theorem fb2_cinfo_hasVal0 {rt p : BitVec 64} {H : LkHeapMap} {ci : LkConstInfo}
    {m : Mem 64} {Q : Post [i32]} (hLh : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H p ci)
    (hNoDef : ∀ dv, ci ≠ .defnInfo dv) (hQ : Q (0#32, ()) m) :
    lkCinfoHasValueSpec (p, 0#32, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨hns, hdr, R, hmH, htg⟩ := fb2_cinfo_tag hLh hci
  dsimp only [lkCinfoHasValueSpec, lkObjTagSpec]
  rw [ite_eq_right (by rw [hns]; decide)]
  refine ⟨hdr, R, hmH, ?_⟩
  rw [htg]
  cases ci with
  | defnInfo dv => exact absurd rfl (hNoDef dv)
  | axInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ | recInfo _ =>
    simpa using hQ

private theorem fb2_cinfo_isRec0 {rt p : BitVec 64} {H : LkHeapMap} {ci : LkConstInfo}
    {m : Mem 64} {Q : Post [i32]} (hLh : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H p ci)
    (hNoRec : ∀ rv, ci ≠ .recInfo rv) (hQ : Q (0#32, ()) m) :
    lkCinfoIsKindSpec 7#32 (p, ()) m Q (fun _ _ _ _ => False) := by
  cases ci with
  | recInfo rv => exact absurd rfl (hNoRec rv)
  | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ =>
    obtain ⟨hns, hdr, R, hmH, htg⟩ := fb2_cinfo_tag hLh hci
    dsimp only [lkCinfoIsKindSpec, lkRhIsTagSpec, lkObjTagSpec]
    rw [ite_eq_right (by rw [hns]; decide)]
    refine ⟨hdr, R, hmH, ?_⟩
    have hne : hdr.tag.setWidth 32 ≠ 7#32 := by rw [htg]; dsimp only; decide
    simpa [hne] using hQ

private theorem fb2_envFindRt_v2 {rt pool envRaw nmP : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {R : Bag} {ed : LkDecodeEnvData} {nm : LkName} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed)
    (hInv : v2HeapInv H (bagAdd ed.bag R))
    (hNm : LiveNameIn H nmP nm) (hNmR : HeapReach H (rcSupp (bagAdd ed.bag R)) nmP)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed.mem (H, ext) envRaw ⋆ F) m)
    (hQ : ∀ ci,
      (ci = 0#64 ∨ ∃ s ∈ ed.slots, (s.state &&& 3#64) = 1#64 ∧ s.cinfo = ci ∧
        LiveNameIn H s.name nm ∧ ∃ cV, LiveCInfoIn H s.cinfo cV) → Q (ci, ()) m) :
    lkSfEnvFindRtLocalSpec (rt, pool, envRaw, nmP, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkSfEnvFindRtLocalSpec, UnivTcCicEnvWpBase.lkSfEnvFindLocalSpec]
  have hUpQ : Env.ProofsUpstreamBase.UpNameAt m nmP nm :=
    v2Obs_upNameAt_of_twoZone hInv (by fperm hm) hNm hNmR
  rw [ite_eq_right (fun h => h.elim hEnv.1 hUpQ.ne_zero)]
  obtain ⟨mE, mR, huE, hdjE, hmE, hmR⟩ := sep_iff.mp (by fperm hm :
    (ed.mem (H, ext) envRaw ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m)
  by_cases hes : ed.es = 0#64
  · unfold LkDecodeEnvData.mem at hmE; rw [ite_eq_left hes] at hmE
    have hFull : (lkEnvFullMem envRaw 0#64 ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m :=
      sep_iff.mpr ⟨mE, mR, huE, hdjE, hmE.2.2, hmR⟩
    unfold lkEnvFullMem lkEnvStructMem at hFull
    refine ⟨0#64, ed.cap, _, by fperm hFull, ?_⟩
    rw [ite_eq_right (fun h => h.2 rfl)]
    exact hQ 0#64 (Or.inl rfl)
  · obtain ⟨hcapPos, hpow, hcapLt, _, _, htok, hslen, _, _, _, hsnd, _, _⟩ := hEnv.2.2 hes
    unfold LkDecodeEnvData.mem at hmE; rw [ite_eq_right hes, htok] at hmE
    have hFull : ((lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen
      ⋆
        lkEnvSlots ed.es ed.slots ⋆ lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32)
          (Slab.allocCap (ed.cap.toNat * 32))) ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m :=
      sep_iff.mpr ⟨mE, mR, huE, hdjE, hmE.2.2, hmR⟩
    unfold lkEnvFullMem lkEnvStructMem at hFull
    have hcapNe : ed.cap ≠ 0#64 := fun h0 => by rw [h0] at hcapPos; simp at hcapPos
    refine ⟨ed.es, ed.cap, _, by fperm hFull, ?_⟩
    rw [ite_eq_left ⟨hcapNe, hes⟩]
    let kns : Nat → Option LkName := open Classical in fun i =>
      if h : i < ed.slots.length then
        if hst : ((ed.slots[i]'h).state &&& 3#64) = 1#64 then
          some (hsnd (ed.slots[i]'h) (List.getElem_mem h) hst).choose
        else none
      else none
    have hMeta : LkEnvSlotsMeta m ed.slots kns := by
      intro i hi hst
      have hspec := (hsnd (ed.slots[i]'hi) (List.getElem_mem hi) hst).choose_spec
      obtain ⟨ci0, hnmI, _, _, _⟩ := hspec
      have hposI : 0 < bagOfEnvSlots ed.slots (ed.slots[i]'hi).name := by
        have go : ∀ (ss : List LkEnvSlot) (s : LkEnvSlot), s ∈ ss → (s.state &&& 3#64) = 1#64 →
            0 < bagOfEnvSlots ss s.name := by
          intro ss; induction ss with
          | nil => intro _ h; cases h
          | cons x xs ih =>
            intro s hm hst'; dsimp only [bagOfEnvSlots]
            rcases List.mem_cons.mp hm with rfl | htl
            · rw [ite_eq_left hst']; unfold bagAdd bagSingle; simp only [↓reduceIte]; omega
            · by_cases hx : (x.state &&& 3#64) = 1#64
              · rw [ite_eq_left hx]; have := ih s htl hst'; unfold bagAdd; omega
              · rw [ite_eq_right hx]; exact ih s htl hst'
        exact go ed.slots _ (List.getElem_mem hi) hst
      have hRI : HeapReach H (rcSupp (bagAdd ed.bag R)) (ed.slots[i]'hi).name :=
        TwoZoneReach.root (by unfold rcSupp bagAdd LkDecodeEnvData.bag; omega)
      have hUpI := v2Obs_upNameAt_of_twoZone hInv (by fperm hm) hnmI hRI
      exact ⟨(hsnd (ed.slots[i]'hi) (List.getElem_mem hi) hst).choose,
        by simp [kns, hi, hst], hUpI.ne_zero, hUpI⟩
    refine ⟨ed.slots, kns, nm, _, hpow, by omega, hslen, by fperm hFull, hUpQ, hMeta, ?_⟩
    cases hfs : lkEnvFindSlot ed.slots kns nm.hash nm (ed.cap - 1#64)
        (nm.hash &&& (ed.cap - 1#64)) ed.cap.toNat with
    | none => exact hQ 0#64 (Or.inl rfl)
    | some j =>
      obtain ⟨hj, hstJ, _, hkJ⟩ := lkEnvFindSlot_some_props ed.slots kns nm.hash nm _ _ _ j hfs
      have hkEq : (hsnd (ed.slots[j]'hj) (List.getElem_mem hj) hstJ).choose = nm := by
        simp only [kns, hj, hstJ, ↓reduceDIte, Option.some.injEq] at hkJ; exact hkJ
      obtain ⟨ci0, hnm0, _, hci0, _⟩ :=
        (hsnd (ed.slots[j]'hj) (List.getElem_mem hj) hstJ).choose_spec
      rw [hkEq] at hnm0
      have hElem : ed.slots[j]! = ed.slots[j]'hj := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
      dsimp only; rw [hElem]
      exact hQ (ed.slots[j]'hj).cinfo
        (Or.inr ⟨ed.slots[j]'hj, List.getElem_mem hj, hstJ, rfl, hnm0, ci0, hci0⟩)

private theorem fb2_appSpine_full {rt : BitVec 64} {H : LkHeapMap} {S : BitVec 64 → Prop}
    {m : Mem 64} (hLh : LkLiveHeapInv rt H m) (hWf : LkHeapWf H)
    {e : BitVec 64} {eE : LkExpr} (he : LiveExprIn H e eE) (hRe : HeapReach H S e) :
    ∃ (hd : BitVec 64) (revArgs : List (BitVec 64)),
      revArgs.length = (lkExprAppDecomp eE).2.length ∧
      revArgs.length < 2 ^ 64 ∧
      lkAppSpineMem m e hd revArgs.length ∧
      lkAppRevArgsMem m e hd revArgs ∧
      LiveExprIn H hd (lkExprAppDecomp eE).1 ∧
      HeapReach H S hd := by
  let rec go : ∀ (t : LkExpr) (p : BitVec 64), LiveExprIn H p t → HeapReach H S p →
      ∃ (hd : BitVec 64) (revArgs addrs : List (BitVec 64)),
        revArgs.length = (lkExprAppDecomp t).2.length ∧
        addrs.length = revArgs.length ∧
        addrs.Nodup ∧ (∀ a ∈ addrs, a ≠ 0#64) ∧
        lkAppSpineMem m p hd revArgs.length ∧
        lkAppRevArgsMem m p hd revArgs ∧
        LiveExprIn H hd (lkExprAppDecomp t).1 ∧
        HeapReach H S hd ∧
        (∀ a ∈ addrs, ∃ subE, LiveExprIn H a subE ∧ sizeOf subE ≤ sizeOf t)
    | .app fE aE, p, he', hRe' => by
      obtain ⟨fp, ap, hc, hf, ha⟩ := he'
      have hRf : HeapReach H S fp := TwoZoneReach.step hRe' (Or.inl ⟨5, [fp, ap], _, hc, by simp⟩)
      obtain ⟨hd, rest, addrs, hlen, hal, hnd, hne0, hsp, hrev, hhd, hRhd, hsz⟩ := go fE fp hf hRf
      obtain ⟨hdr, _, htg, _, _, hmC⟩ := liveCtor_sep hLh hc
      have h5 : hdr.tag = 5#8 := BitVec.eq_of_toNat_eq (by simpa using htg)
      rw [array64_cons, array64_cons, array64_nil,
        show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl] at hmC
      have hszLt : sizeOf fE < sizeOf (LkExpr.app fE aE) := by simp; omega
      have hpNotIn : p ∉ addrs := fun hmem => by
        obtain ⟨subE, hsub, hle⟩ := hsz p hmem
        have hEq := liveExprIn_func hWf (show LiveExprIn H p (.app fE aE) from ⟨fp, ap, hc, hf,
          ha⟩) hsub
        subst hEq; omega
      have hsp' : lkAppSpineMem m p hd (rest.length + 1) :=
        ⟨hc.2.1, hdr, fp, _, h5, by fperm hmC, hsp⟩
      exact ⟨hd, ap :: rest, p :: addrs, by simp [lkExprAppDecomp, hlen], by simp [hal],
        List.nodup_cons.mpr ⟨hpNotIn, hnd⟩,
        fun a haM => (List.mem_cons.mp haM).elim (fun h => h ▸ hc.1) (hne0 a),
        hsp', ⟨fp, _, _, by fperm hmC, by fperm hmC, hrev⟩, hhd, hRhd,
        fun a haM => (List.mem_cons.mp haM).elim
          (fun h => ⟨.app fE aE, h ▸ ⟨fp, ap, hc, hf, ha⟩, Nat.le_refl _⟩)
          (fun h => let ⟨s, hs, hl⟩ := hsz a h; ⟨s, hs, by omega⟩)⟩
    | .bvar _, p, he', hRe' | .fvar _, p, he', hRe' | .mvar _, p, he', hRe'
    | .sort _, p, he', hRe' | .const _ _, p, he', hRe' | .lam _ _ _ _, p, he', hRe'
    | .forallE _ _ _ _, p, he', hRe' | .letE _ _ _ _ _, p, he', hRe'
    | .lit _, p, he', hRe' | .mdata _ _, p, he', hRe' | .proj _ _ _, p, he', hRe' => by
      obtain ⟨hd0, hsp0, _⟩ := liveExprIn_appSpine hLh he'
      have hhdEq : hd0 = p := by
        dsimp only [lkExprAppDecomp, List.length_nil, lkAppSpineMem] at hsp0; exact hsp0.1.symm
      cases hhdEq
      exact ⟨p, [], [], rfl, rfl, List.nodup_nil, (fun _ h => nomatch h), hsp0, rfl, he', hRe',
        (fun _ h => nomatch h)⟩
  obtain ⟨hd, revArgs, addrs, hlen, hal, hnd, hne0, hsp, hrev, hhd, hRhd, _⟩ := go eE e he hRe
  have hlt : revArgs.length < 2 ^ 64 := by
    have hnd0 : (0#64 :: addrs).Nodup := List.nodup_cons.mpr ⟨fun h => hne0 0#64 h rfl, hnd⟩
    have hle := UnivTcTotalTermBase.bv64_nodup_len_le hnd0
    simp only [List.length_cons, hal] at hle; omega
  exact ⟨hd, revArgs, hlen, hlt, hsp, hrev, hhd, hRhd⟩

public section

theorem v2Obs_fb2_reduceNat_inert {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {k : Nat} (hk : minFloor + 4 * stepCost ≤ k) (hmb : k ≤ maxB)
    {rt tc e : BitVec 64} {H : LkHeapMap} {ed : LkDecodeEnvData} {eE : LkExpr}
    {m : Mem 64} {Q : Post tExpOE}
    (hLh : LkLiveHeapInv rt H m) (hWf : LkHeapWf H) (he : LiveExprIn H e eE)
    (hIn : v2ObsWhnfInert H ed eE) (hQ : Q (true, false, 0#64, 0#32, ()) m) :
    semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
      "lean__tc_reduce_nat" t3 tExpOE (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hMem : lean__tc_reduce_nat ∈ lkSfTcEngineSccMod.fns := fb2_mem_whnf_rem (by
    dsimp only [lkTcWhnfRemFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hC := sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec
  have hEx := sfAssemblyCore_extraCompiledSpecs sfBotCodeSpec
  let k0 := k - stepCost
  have hk0 : minFloor + 3 * stepCost ≤ k0 := by omega
  have hmb0 : k0 ≤ maxB := by omega
  have hTag := v2Obs_fb_lift_ext api ro hk0 hmb0 (by decide) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has)
  have hGet := v2Obs_fb_lift_ext api ro hk0 hmb0 (by decide) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has)
  have hNargs := v2Obs_fb_lift_ext api ro hk0 hmb0 (by decide) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.exprGetAppNumArgs_has)
  have hNatOp := v2Obs_fb_lift_ext api ro hk0 hmb0 (by decide) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hEx.has_nameIsNatOp)
  refine api.step (k := k) hMem (by omega) (by omega) hmb ?_
  refine lean__tc_reduce_nat_wp _ _ (fun _ _ _ _ _ _ _ h => h) _ m Q _ ?_
  obtain ⟨hd, revArgs, hlen, hlt, hsp, _, _, _⟩ :=
    fb2_appSpine_full (S := fun _ => True) hLh hWf he (TwoZoneReach.root trivial)
  refine ⟨fun r m1 => r.1 = BitVec.ofNat 64 revArgs.length ∧ m1 = m,
    hNargs (e, ()) m _ _ ⟨hd, revArgs.length, hsp, ⟨rfl, rfl⟩⟩, ?_⟩
  rintro ⟨na, ⟨⟩⟩ m1 ⟨rfl, hm1⟩; cases hm1
  have hNaToNat : (BitVec.ofNat 64 revArgs.length).toNat = revArgs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hHeadCheck : ∀ {fp : BitVec 64} {fE : LkExpr}, LiveExprIn H fp fE →
      (match fE with
        | .fvar _ => True
        | .const nm _ => v2ObsIsNatOpName nm = false
        | _ => False) →
      ∀ (cond : BitVec 32 → Bool), cond 0#32 = true →
      cTag (semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k0)
        fp (fun ft m2 =>
          if ft ≠ 4#32 then Q (true, false, 0#64, 0#32, ()) m2
          else cGet (semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
            lkSfAccHookMod.fns) k0)
            fp 1#32 (fun lvls m3 =>
              if (lvls &&& 1#64) = 0#64 then Q (true, false, 0#64, 0#32, ()) m3
              else cGet (semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
                lkSfAccHookMod.fns) k0)
                fp 0#32 (fun fnm =>
                  cCall1 (semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
                    lkSfAccHookMod.fns) k0)
                    "lk_name_is_nat_op" t1 i32 (fnm, ()) (fun op m4 =>
                      if cond op = true then Q (true, false, 0#64, 0#32,
                        ()) m4 else False)) m3) m2) m := by
    intro fp fE hfE hCond cond hc0
    cases fE with
    | fvar fid =>
      refine ⟨fun r m3 => r.1 = 1#32 ∧ m3 = m,
        hTag (fp, ()) m _ _ (liveExprIn_lkObjTagSpec hLh hfE ⟨rfl, rfl⟩), ?_⟩
      rintro ⟨ft, ⟨⟩⟩ m3 ⟨rfl, hm3⟩; cases hm3; rw [ite_eq_left (by decide)]; exact hQ
    | const nm ls =>
      refine ⟨fun r m3 => r.1 = 4#32 ∧ m3 = m,
        hTag (fp, ()) m _ _ (liveExprIn_lkObjTagSpec hLh hfE ⟨rfl, rfl⟩), ?_⟩
      rintro ⟨ft, ⟨⟩⟩ m3 ⟨rfl, hm3⟩; cases hm3; rw [ite_eq_right (by decide)]
      obtain ⟨nmP, lsP, hcF, hNmL, _⟩ := hfE
      obtain ⟨_, _, _, _, _, hmF⟩ := liveCtor_sep hLh hcF
      rw [array64_cons, array64_cons, array64_nil,
        show fp + 8#64 + 8 = fp + 16#64 by rw [BitVec.add_assoc]; rfl] at hmF
      refine ⟨fun r m4 => lsP = r.1 ∧ m4 = m,
        hGet (fp, 1#32, ()) m _ _ ⟨lsP, _, by
          rw [BitVec.add_assoc, show (8#64 : BitVec 64) + (1#32).setWidth 64 <<< 3 = 16#64 by
            decide]
          fperm hmF, ⟨rfl, rfl⟩⟩, ?_⟩
      rintro ⟨lv, ⟨⟩⟩ m4 ⟨rfl, hm4⟩; cases hm4
      by_cases hsc : (lsP &&& 1#64) = 0#64
      · rw [ite_eq_left hsc]; exact hQ
      · rw [ite_eq_right hsc]
        refine ⟨fun r m5 => nmP = r.1 ∧ m5 = m,
          hGet (fp, 0#32, ()) m _ _ ⟨nmP, _, by
            rw [show fp + 8#64 + (0#32).setWidth 64 <<< 3 = fp + 8#64 by simp]
            fperm hmF, ⟨rfl, rfl⟩⟩, ?_⟩
        rintro ⟨fnm, ⟨⟩⟩ m5 ⟨rfl, hm5⟩; cases hm5
        refine ⟨fun r m6 => r.1 = 0#32 ∧ m6 = m,
          hNatOp (nmP, ()) m _ _ (v2Obs_liveName_isNatOp0 hLh hNmL hCond ⟨rfl, rfl⟩), ?_⟩
        rintro ⟨op, ⟨⟩⟩ m6 ⟨rfl, hm6⟩; cases hm6; rw [ite_eq_left hc0]; exact hQ
    | _ => exact hCond.elim
  have mkCnd : ∀ (x : LkExpr),
      (match x with
        | .fvar _ => True
        | .const nm _ =>
          v2ObsIsNatOpName nm = false ∧ v2ObsIsQuotOpName nm = false ∧ v2ObsEnvNoDefRec H ed nm
        | _ => False) →
      (match x with | .fvar _ => True | .const nm _ => v2ObsIsNatOpName nm = false | _ => False) :=
        by
    intro x hx; cases x <;> first | exact hx | exact hx.1
  have cCall_mono_k : ∀ {Γ : Env} {fn : Sym} {as bs : List Ty} {xs : Tup Val as}
      {K1 K2 : Tup Val bs → Mem 64 → Prop} {m0 : Mem 64},
      cCall Γ fn as bs xs K1 m0 → (∀ v m', K1 v m' → K2 v m') → cCall Γ fn as bs xs K2 m0 :=
    fun ⟨P, h1, h2⟩ imp => ⟨P, h1, fun r m' hp => imp _ _ (h2 r m' hp)⟩
  by_cases h1 : BitVec.ofNat 64 revArgs.length = 1#64
  · rw [ite_eq_left h1]
    have hLen1 : (lkExprAppDecomp eE).2.length = 1 := by rw [← hlen, ← hNaToNat, h1]; rfl
    cases eE with
    | app fE aE =>
      obtain ⟨fp, ap, hcE, hfE, _⟩ := he
      have hEqF : fE = (lkExprAppDecomp (.app fE aE)).1 := by
        cases fE <;> simp [lkExprAppDecomp] at hLen1 ⊢
      obtain ⟨_, _, _, _, _, hmC⟩ := liveCtor_sep hLh hcE
      rw [array64_cons, array64_cons, array64_nil] at hmC
      refine ⟨fun r m2 => fp = r.1 ∧ m2 = m,
        hGet (e, 0#32, ()) m _ _ ⟨fp, _, by
          rw [show e + 8#64 + (0#32).setWidth 64 <<< 3 = e + 8#64 by simp]
          fperm hmC, ⟨rfl, rfl⟩⟩, ?_⟩
      rintro ⟨f0, ⟨⟩⟩ m2 ⟨rfl, hm2⟩; cases hm2
      dsimp only [v2ObsWhnfInert] at hIn; rw [← hEqF] at hIn
      have h0 := hHeadCheck hfE (mkCnd fE hIn) (fun op => op != 1#32) (by decide)
      unfold cTag cCall1 at h0 ⊢
      refine cCall_mono_k h0 fun ⟨ft, ⟨⟩⟩ _ hft => ?_
      dsimp only at hft ⊢
      by_cases h4 : ft ≠ 4#32
      · rw [ite_eq_left h4] at hft ⊢; exact hft
      · rw [ite_eq_right h4] at hft ⊢
        unfold cGet at hft ⊢
        refine cCall_mono_k hft fun ⟨lvls, ⟨⟩⟩ _ hlv => ?_
        dsimp only at hlv ⊢
        by_cases hsc : (lvls &&& 1#64) = 0#64
        · rw [ite_eq_left hsc] at hlv ⊢; exact hlv
        · rw [ite_eq_right hsc] at hlv ⊢
          refine cCall_mono_k hlv fun ⟨fnm, ⟨⟩⟩ _ hfn =>
            cCall_mono_k hfn fun ⟨op, ⟨⟩⟩ _ hop => ?_
          dsimp only at hop ⊢
          by_cases hop1 : op ≠ 1#32
          · rw [ite_eq_left hop1]; rw [ite_eq_left (by simp [hop1])] at hop; exact hop
          · rw [ite_eq_right (by simp [Decidable.of_not_not hop1])] at hop; exact hop.elim
    | _ => simp [lkExprAppDecomp] at hLen1
  · rw [ite_eq_right h1]
    by_cases h2 : BitVec.ofNat 64 revArgs.length = 2#64
    · rw [ite_eq_left h2]
      have hLen2 : (lkExprAppDecomp eE).2.length = 2 := by rw [← hlen, ← hNaToNat, h2]; rfl
      cases eE with
      | app efE a2E =>
        cases efE with
        | app fE a1E =>
          obtain ⟨efP, a2P, hcE, ⟨fp, a1P, hcEf, hfE, _⟩, _⟩ := he
          have hEqF : fE = (lkExprAppDecomp (.app (.app fE a1E) a2E)).1 := by
            cases fE <;> simp [lkExprAppDecomp] at hLen2 ⊢
          obtain ⟨_, _, _, _, _, hmE⟩ := liveCtor_sep hLh hcE
          rw [array64_cons, array64_cons, array64_nil] at hmE
          obtain ⟨_, _, _, _, _, hmEf⟩ := liveCtor_sep hLh hcEf
          rw [array64_cons, array64_cons, array64_nil] at hmEf
          refine ⟨fun r m2 => efP = r.1 ∧ m2 = m,
            hGet (e, 0#32, ()) m _ _ ⟨efP, _, by
              rw [show e + 8#64 + (0#32).setWidth 64 <<< 3 = e + 8#64 by simp]
              fperm hmE, ⟨rfl, rfl⟩⟩, ?_⟩
          rintro ⟨ef0, ⟨⟩⟩ m2 ⟨rfl, hm2⟩; cases hm2
          refine ⟨fun r m3 => fp = r.1 ∧ m3 = m,
            hGet (efP, 0#32, ()) m _ _ ⟨fp, _, by
              rw [show efP + 8#64 + (0#32).setWidth 64 <<< 3 = efP + 8#64 by simp]
              fperm hmEf, ⟨rfl, rfl⟩⟩, ?_⟩
          rintro ⟨f0, ⟨⟩⟩ m3 ⟨rfl, hm3⟩; cases hm3
          dsimp only [v2ObsWhnfInert] at hIn; rw [← hEqF] at hIn
          have h0 := hHeadCheck hfE (mkCnd fE hIn) (fun op =>
            (op == 0#32) || (op == 1#32)) (by decide)
          unfold cTag cCall1 at h0 ⊢
          refine cCall_mono_k h0 fun ⟨ft, ⟨⟩⟩ _ hft => ?_
          dsimp only at hft ⊢
          by_cases h4 : ft ≠ 4#32
          · rw [ite_eq_left h4] at hft ⊢; exact hft
          · rw [ite_eq_right h4] at hft ⊢
            unfold cGet at hft ⊢
            refine cCall_mono_k hft fun ⟨lvls, ⟨⟩⟩ _ hlv => ?_
            dsimp only at hlv ⊢
            by_cases hsc : (lvls &&& 1#64) = 0#64
            · rw [ite_eq_left hsc] at hlv ⊢; exact hlv
            · rw [ite_eq_right hsc] at hlv ⊢
              refine cCall_mono_k hlv fun ⟨fnm, ⟨⟩⟩ _ hfn =>
                cCall_mono_k hfn fun ⟨op, ⟨⟩⟩ _ hop => ?_
              dsimp only at hop ⊢
              by_cases hop01 : op = 0#32 ∨ op = 1#32
              · rw [ite_eq_left hop01]; rw [ite_eq_left (by
                  rcases hop01 with rfl | rfl <;> decide)] at hop; exact hop
              · rw [ite_eq_right (by
                  intro h; simp only [Bool.or_eq_true, beq_iff_eq] at h; exact hop01 h)] at hop
                exact hop.elim
        | _ => simp [lkExprAppDecomp] at hLen2
      | _ => simp [lkExprAppDecomp] at hLen2
    · rw [ite_eq_right h2]; exact hQ

end

private theorem fb2_reduceRecursor_inert {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {k : Nat} (hk : minFloor + 6 * stepCost ≤ k) (hmb : k ≤ maxB)
    {rt pool envRaw stRaw tc e lh ln lp lps rd mrd fuel de1 de2 dnm hooks nms : BitVec 64}
    {ds er err pad : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {R : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {fE aE : LkExpr}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed) (hInv : v2HeapInv H (bagAdd ed.bag R))
    (he : LiveExprIn H e (.app fE aE)) (hIn : v2ObsWhnfInert H ed (.app fE aE))
    (heR : HeapReach H (rcSupp (bagAdd ed.bag R)) e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      sfTcMem tc stRaw lh ln lp ds er lps rd mrd fuel err pad de1 de2 dnm hooks nms ⋆
      td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) m)
    (hQ : Q (0#64, ()) m) :
    semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
      "lk_tc_reduce_recursor" t2ii [i64] (tc, e, 0#32, 0#32, ()) m Q (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  have hMemLk : lk_tc_reduce_recursor ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hMemLean : lean__tc_reduce_recursor ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hMemQuot : lean__tc_quot_reduce_rec ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hMemInd : lean__tc_inductive_reduce_rec ∈ lkSfTcEngineSccMod.fns := fb2_mem_rec_rem (by
    dsimp only [lkTcRecursorRemFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hC := sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec
  have hEx := sfAssemblyCore_extraCompiledSpecs sfBotCodeSpec
  have hW := sfAssemblyCore_whnfRecCompiledSpecs sfBotCodeSpec
  let k1 := k - stepCost; let k2 := k1 - stepCost; let k3 := k2 - stepCost
  have hk3 : minFloor + 3 * stepCost ≤ k3 := by omega
  have hmb3 : k3 ≤ maxB := by omega
  have hGetFn := v2Obs_fb_lift_ext api ro hk3 hmb3 (by decide) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.getAppFn_has)
  have hTag := v2Obs_fb_lift_ext api ro hk3 hmb3 (by decide) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has)
  have hGet := v2Obs_fb_lift_ext api ro hk3 hmb3 (by decide) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has)
  have hIsQuot := v2Obs_fb_lift_ext api ro hk3 hmb3 (by decide) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hEx.has_isQuotName)
  have hFindRt := v2Obs_fb_lift_ext api ro hk3 hmb3 (by decide) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hEx.has_envFindRt)
  have hIsRec := v2Obs_fb_lift_ext api ro hk3 hmb3 (by decide) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hW.has_cinfoIsRec)
  have hQuotInit := v2Obs_fb_lift_envIsQuotInit api ro k2
  have hLh := lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
  obtain ⟨hd, revArgs, _, _, hsp, _, hhd, hRhd⟩ := fb2_appSpine_full hLh hInv.1.1 he heR
  have hDoInd : semAt Γ1b k2 "lean__tc_inductive_reduce_rec" t3bb tExpOE
      (rt, tc, e, false, false, ()) m (fun r m' => r = (true, false, 0#64, 0#32, ()) ∧ m' = m)
      (fun _ _ _ _ => False) := by
    refine api.step (k := k2) hMemInd (by omega) (by omega) (by omega) ?_
    refine lean__tc_inductive_reduce_rec_wp _ _ (fun _ _ _ _ _ _ _ h => h) _ m _ _ ?_
    refine ⟨fun r m1 => hd = r.1 ∧ m1 = m,
      hGetFn (e, ()) m _ _ ⟨hd, revArgs.length, hsp, ⟨rfl, rfl⟩⟩, ?_⟩
    rintro ⟨fn, ⟨⟩⟩ m1 ⟨rfl, hm1⟩; cases hm1
    dsimp only [v2ObsWhnfInert] at hIn
    cases hhdE : (lkExprAppDecomp (.app fE aE)).1 with
    | fvar fid =>
      rw [hhdE] at hhd
      refine ⟨fun r m2 => r.1 = 1#32 ∧ m2 = m,
        hTag (hd, ()) m _ _ (liveExprIn_lkObjTagSpec hLh hhd ⟨rfl, rfl⟩), ?_⟩
      rintro ⟨ft, ⟨⟩⟩ m2 ⟨rfl, hm2⟩; cases hm2; rw [ite_eq_left (by decide)]; exact ⟨rfl, rfl⟩
    | const nm ls =>
      rw [hhdE] at hIn hhd
      refine ⟨fun r m2 => r.1 = 4#32 ∧ m2 = m,
        hTag (hd, ()) m _ _ (liveExprIn_lkObjTagSpec hLh hhd ⟨rfl, rfl⟩), ?_⟩
      rintro ⟨ft, ⟨⟩⟩ m2 ⟨rfl, hm2⟩; cases hm2; rw [ite_eq_right (by decide)]
      obtain ⟨nmP, lsP, hcH, hNmL, _⟩ := hhd
      have hNmR : HeapReach H (rcSupp (bagAdd ed.bag R)) nmP :=
        TwoZoneReach.step hRhd (Or.inl ⟨4, [nmP, lsP], _, hcH, by simp⟩)
      obtain ⟨_, _, _, _, _, hmH⟩ := liveCtor_sep hLh hcH
      rw [array64_cons, array64_cons, array64_nil] at hmH
      refine ⟨fun r m3 => nmP = r.1 ∧ m3 = m,
        hGet (hd, 0#32, ()) m _ _ ⟨nmP, _, by
          rw [show hd + 8#64 + (0#32).setWidth 64 <<< 3 = hd + 8#64 by simp]
          fperm hmH, ⟨rfl, rfl⟩⟩, ?_⟩
      rintro ⟨rnm, ⟨⟩⟩ m3 ⟨rfl, hm3⟩; cases hm3
      refine ⟨stRaw, _, by unfold sfTcMem at hm; fperm hm, envRaw, _,
        by unfold LkDecodeTcStateData.mem at hm; fperm hm, ?_⟩
      dsimp only; rw [ite_eq_left hEnv.1]
      refine ⟨rt, _, by unfold LkDecodeTcStateData.mem at hm; fperm hm, pool, _,
        by unfold LkDecodeTcStateData.mem at hm; fperm hm, ?_⟩
      refine ⟨fun r m4 => m4 = m ∧ (r.1 = 0#64 ∨ ∃ s ∈ ed.slots, (s.state &&& 3#64) = 1#64 ∧
          s.cinfo = r.1 ∧ LiveNameIn H s.name nm ∧ ∃ cV, LiveCInfoIn H s.cinfo cV),
        hFindRt (rt, pool, envRaw, nmP, ()) m _ _
          (fb2_envFindRt_v2 hEnv hInv hNmL hNmR (by fperm hm) fun ci hci => ⟨rfl, hci⟩), ?_⟩
      rintro ⟨ci, ⟨⟩⟩ m4 ⟨hm4, hci⟩; cases hm4
      rcases hci with rfl | ⟨s, hs, hst, rfl, hsnm, cV, hcV⟩
      · dsimp only [recIndAfterRecInfo]; rw [ite_eq_left rfl]; exact ⟨rfl, rfl⟩
      · dsimp only [recIndAfterRecInfo]
        have hciNe : s.cinfo ≠ 0#64 := by
          cases cV with
          | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _
          | ctorInfo _ | recInfo _ =>
            obtain ⟨_, hc, _⟩ := hcV; exact hc.1
        rw [ite_eq_right hciNe]
        refine ⟨fun r m5 => r.1 = 0#32 ∧ m5 = m,
          hIsRec (s.cinfo, ()) m _ _ (fb2_cinfo_isRec0 hLh hcV
            (hIn.2.2 s hs hst hsnm cV hcV).2 ⟨rfl, rfl⟩), ?_⟩
        rintro ⟨ir, ⟨⟩⟩ m5 ⟨rfl, hm5⟩; cases hm5; rw [ite_eq_left rfl]; exact ⟨rfl, rfl⟩
    | _ => rw [hhdE] at hIn; exact hIn.elim
  refine api.step (k := k) hMemLk (by omega) (by omega) hmb ?_
  refine lk_tc_reduce_recursor_wp _ _ (fun _ _ _ _ _ _ _ h => h) _ m Q _ ?_
  refine ⟨stRaw, _, by unfold sfTcMem at hm; fperm hm, rt, _,
    by unfold LkDecodeTcStateData.mem at hm; fperm hm, ?_⟩
  refine ⟨fun r m' => r = (true, false, 0#64, 0#32, ()) ∧ m' = m, ?_, ?_⟩
  · refine api.step (k := k1) hMemLean (by omega) (by omega) (by omega) ?_
    refine lean__tc_reduce_recursor_wp _ _ (fun _ _ _ _ _ _ _ h => h) _ m _ _ ?_
    refine ⟨stRaw, _, by unfold sfTcMem at hm; fperm hm, envRaw, _,
      by unfold LkDecodeTcStateData.mem at hm; fperm hm, ?_⟩
    dsimp only; rw [ite_eq_left hEnv.1]
    obtain ⟨mE, mR, huE, hdjE, hmE, hmR⟩ := sep_iff.mp (by fperm hm :
      (ed.mem (H, ext) envRaw ⋆ _) m)
    have hQiE : ∃ Rq, (cell (t := i32) (envRaw + 32#64) ed.qi ⋆ Rq) mE := by
      unfold LkDecodeEnvData.mem at hmE
      by_cases hes : ed.es = 0#64
      · rw [ite_eq_left hes] at hmE; unfold lkEnvFullMem lkEnvStructMem at hmE; exact ⟨_, by
          fperm hmE.2.2⟩
      · obtain ⟨_, _, _, _, _, htok, _⟩ := hEnv.2.2 hes
        rw [ite_eq_right hes, htok] at hmE; unfold lkEnvFullMem lkEnvStructMem at hmE; exact ⟨_, by
          fperm hmE.2.2⟩
    obtain ⟨Rq0, hQiE⟩ := hQiE
    refine ⟨fun _ m1 => m1 = m,
      hQuotInit (envRaw, ()) m _ _ (by
        dsimp only [Wp.lkSfEnvIsQuotInitSpec]; rw [ite_eq_right hEnv.1]
        exact ⟨ed.qi, Rq0 ⋆ Eq mR, by
          have h0 := sep_iff.mpr ⟨mE, mR, huE, hdjE, hQiE, rfl⟩; fperm h0, rfl⟩), ?_⟩
    rintro ⟨qflg, ⟨⟩⟩ m1 hm1; cases hm1
    by_cases hqf : qflg ≠ 0#32
    · rw [ite_eq_left hqf]
      refine ⟨fun r m2 => r = (true, false, 0#64, 0#32, ()) ∧ m2 = m, ?_, ?_⟩
      · refine api.step (k := k2) hMemQuot (by omega) (by omega) (by omega) ?_
        refine lean__tc_quot_reduce_rec_wp _ _ (fun _ _ _ _ _ _ _ h => h) _ m _ _ ?_
        refine ⟨fun r m3 => hd = r.1 ∧ m3 = m,
          hGetFn (e, ()) m _ _ ⟨hd, revArgs.length, hsp, ⟨rfl, rfl⟩⟩, ?_⟩
        rintro ⟨fn, ⟨⟩⟩ m3 ⟨rfl, hm3⟩; cases hm3
        dsimp only [v2ObsWhnfInert] at hIn
        cases hhdE : (lkExprAppDecomp (.app fE aE)).1 with
        | fvar fid =>
          rw [hhdE] at hhd
          refine ⟨fun r m4 => r.1 = 1#32 ∧ m4 = m,
            hTag (hd, ()) m _ _ (liveExprIn_lkObjTagSpec hLh hhd ⟨rfl, rfl⟩), ?_⟩
          rintro ⟨ft, ⟨⟩⟩ m4 ⟨rfl, hm4⟩; cases hm4; rw [ite_eq_left (by decide)]; exact ⟨rfl, rfl⟩
        | const nm ls =>
          rw [hhdE] at hIn hhd
          refine ⟨fun r m4 => r.1 = 4#32 ∧ m4 = m,
            hTag (hd, ()) m _ _ (liveExprIn_lkObjTagSpec hLh hhd ⟨rfl, rfl⟩), ?_⟩
          rintro ⟨ft, ⟨⟩⟩ m4 ⟨rfl, hm4⟩; cases hm4; rw [ite_eq_right (by decide)]
          obtain ⟨nmP, lsP, hcH, hNmL, _⟩ := hhd
          obtain ⟨_, _, _, _, _, hmH⟩ := liveCtor_sep hLh hcH
          rw [array64_cons, array64_cons, array64_nil] at hmH
          refine ⟨fun r m5 => nmP = r.1 ∧ m5 = m,
            hGet (hd, 0#32, ()) m _ _ ⟨nmP, _, by
              rw [show hd + 8#64 + (0#32).setWidth 64 <<< 3 = hd + 8#64 by simp]
              fperm hmH, ⟨rfl, rfl⟩⟩, ?_⟩
          rintro ⟨fnm, ⟨⟩⟩ m5 ⟨rfl, hm5⟩; cases hm5
          refine ⟨fun r m6 => r.1 = 0#32 ∧ m6 = m,
            hIsQuot (nmP, ()) m _ _ (v2Obs_liveName_isQuotOp0 hLh hNmL hIn.2.1 ⟨rfl, rfl⟩), ?_⟩
          rintro ⟨qk, ⟨⟩⟩ m6 ⟨rfl, hm6⟩; cases hm6; rw [ite_eq_left (by decide)]; exact ⟨rfl, rfl⟩
        | _ => rw [hhdE] at hIn; exact hIn.elim
      · rintro ⟨ok, hv, qr, erQ, ⟨⟩⟩ m2 ⟨hEq, hm2⟩; cases hm2
        injection hEq with h1 h2; injection h2 with h2' _
        subst h1; subst h2'; simp only [Bool.true_eq_false, ↓reduceIte]
        exact ⟨_, hDoInd, fun _ _ h => h⟩
    · rw [ite_eq_right hqf]; exact ⟨_, hDoInd, fun _ _ h => h⟩
  · rintro ⟨ok, hv, qr, erR, ⟨⟩⟩ m' ⟨hEq, hm'⟩; cases hm'
    injection hEq with h1 h2; injection h2 with h2' _
    subst h1; subst h2'; simp only [Bool.true_eq_false, ↓reduceIte]; exact hQ

public section

theorem v2Obs_fb2_unfoldDef_inert {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {k : Nat} (hk : minFloor + 6 * stepCost ≤ k) (hmb : k ≤ maxB)
    {rt pool envRaw stRaw tc e lh ln lp lps rd mrd fuel de1 de2 dnm nms : BitVec 64}
    {ds er err pad : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {R : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {eE : LkExpr}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed) (hInv : v2HeapInv H (bagAdd ed.bag R))
    (he : LiveExprIn H e eE) (hIn : v2ObsWhnfInert H ed eE)
    (heR : HeapReach H (rcSupp (bagAdd ed.bag R)) e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      sfTcMem tc stRaw lh ln lp ds er lps rd mrd fuel err pad de1 de2 dnm 0#64 nms ⋆
      td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) m)
    (hQ : Q (0#64, ()) m) :
    semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
      "lk_tc_unfold_definition" t2 [i64] (tc, e, ()) m Q (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  have hMemU : { lk_sf_tc_unfold_definition with name := "lk_tc_unfold_definition" } ∈
      lkSfTcEngineSccMod.fns := by
    refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨lk_tc_unfold_definition,
      List.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩)
    simp only [lkTcEngineOwn_fns, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (by
      dsimp only [lkTcState_fns]; repeat (first | exact List.mem_cons_self | apply
        List.mem_cons_of_mem)))))
  have hMemSp : lk_sf_tc_unfold_app_spine ∈ lkSfTcEngineSccMod.fns := List.mem_cons_self
  have hC := sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec
  let k1 := k - stepCost; let k2 := k1 - stepCost
  have hk2 : minFloor + 3 * stepCost ≤ k2 := by omega
  have hmb2 : k2 ≤ maxB := by omega
  have hTag1 := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k1) (by omega)
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has)
  have hGetFn2 := v2Obs_fb_lift_ext api ro hk2 hmb2 (by decide) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.getAppFn_has)
  have hLh := lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
  have hUnfoldAtom : ∀ {kX : Nat} {p : BitVec 64} {pE : LkExpr},
      minFloor + 3 * stepCost ≤ kX → kX ≤ maxB →
      LiveExprIn H p pE → HeapReach H (rcSupp (bagAdd ed.bag R)) p →
      (match pE with | .const nm _ => v2ObsEnvNoDef H ed nm | .app _ _ => False | _ => True) →
      semAt Γ1b kX "lk_tc_unfold_definition_core" t2 [i64] (tc, p, ()) m
        (fun r m' => r.1 = 0#64 ∧ m' = m) (fun _ _ _ _ => False) := by
    intro kX p pE hkX hmbX hp hpR hNoD
    refine v2Obs_fb_lift_unfoldCore api ro hkX hmbX (tc, p, ()) m _ _ ?_
    dsimp only [sfMsUnfoldCoreLe2Spec, lkTcUnfoldCoreLiveSpec, lkCps]
    refine liveExprIn_lkObjTagSpec hLh hp ?_
    cases pE with
    | const nm ls =>
      simp only [lkExprTag]; rw [ite_eq_right (by decide)]
      dsimp only [lkTcIsDeltaSpec, lkCps]
      obtain ⟨hd0, hsp0, _⟩ := liveExprIn_appSpine hLh hp
      have hhdEq : hd0 = p := hsp0.1.symm; cases hhdEq
      refine ⟨p, 0, hsp0, liveExprIn_lkObjTagSpec hLh hp ?_⟩
      simp only [lkExprTag]; rw [ite_eq_right (by decide)]
      refine ⟨stRaw, envRaw, _, by unfold sfTcMem LkDecodeTcStateData.mem at hm; fperm hm, ?_⟩
      rw [ite_eq_right hEnv.1]
      refine ⟨rt, pool, _, by unfold sfTcMem LkDecodeTcStateData.mem at hm; fperm hm, ?_⟩
      obtain ⟨nmP, lsP, hcP, hNmL, _⟩ := hp
      have hNmR : HeapReach H (rcSupp (bagAdd ed.bag R)) nmP :=
        TwoZoneReach.step hpR (Or.inl ⟨4, [nmP, lsP], _, hcP, by simp⟩)
      obtain ⟨_, _, _, _, _, hmP⟩ := liveCtor_sep hLh hcP
      rw [array64_cons, array64_cons, array64_nil] at hmP
      refine ⟨nmP, _, by
        rw [show p + 8#64 + (0#32).setWidth 64 <<< 3 = p + 8#64 by simp]; fperm hmP, ?_⟩
      refine fb2_envFindRt_v2 hEnv hInv hNmL hNmR (by fperm hm) fun ci hci => ?_
      rcases hci with rfl | ⟨s, hs, hst, rfl, hsnm, cV, hcV⟩
      · rw [ite_eq_left rfl]; simp
      · have hciNe : s.cinfo ≠ 0#64 := by
          cases cV with
          | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _
          | ctorInfo _ | recInfo _ =>
            obtain ⟨_, hc, _⟩ := hcV; exact hc.1
        rw [ite_eq_right hciNe]
        exact fb2_cinfo_hasVal0 hLh hcV (hNoD s hs hst hsnm cV hcV) (by rw [ite_eq_left rfl]; simp)
    | app _ _ => exact hNoD.elim
    | bvar _ | fvar _ | mvar _ | sort _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ _
    | lit _ | mdata _ _ | proj _ _ _ =>
      simp only [lkExprTag]; rw [ite_eq_left (by decide)]; simp
  refine api.step (k := k) hMemU (by omega) (by omega) hmb ?_
  refine lk_sf_tc_unfold_definition_cCall_wp _
    (hm0 := by unfold sfTcMem LkDecodeTcStateData.mem at hm; fperm hm) ?_
  rw [ite_eq_left rfl]
  refine ⟨fun r m1 => r.1 = BitVec.ofNat 32 (lkExprTag eE) ∧ m1 = m,
    hTag1 (e, ()) m _ _ (liveExprIn_lkObjTagSpec hLh he ⟨rfl, rfl⟩), ?_⟩
  rintro ⟨tg, ⟨⟩⟩ m1 ⟨rfl, hm1⟩; cases hm1
  cases eE with
  | app fE aE =>
    dsimp only [lkExprTag]; rw [ite_eq_left rfl]
    refine ⟨Q, api.step (k := k1) hMemSp (by omega) (by omega) (by omega) ?_, fun _ _ h => h⟩
    refine lk_sf_tc_unfold_app_spine_cCall_wp _
      (hm0 := by unfold sfTcMem LkDecodeTcStateData.mem at hm; fperm hm) ?_
    obtain ⟨hd, revArgs, _, _, hsp, _, hhd, hRhd⟩ := fb2_appSpine_full hLh hInv.1.1 he heR
    refine ⟨fun r m2 => r.1 = hd ∧ m2 = m,
      hGetFn2 (e, ()) m _ _ ⟨hd, revArgs.length, hsp, ⟨rfl, rfl⟩⟩, ?_⟩
    rintro ⟨f0, ⟨⟩⟩ m2 ⟨rfl, hm2⟩; cases hm2
    dsimp only [v2ObsWhnfInert] at hIn
    cases hhdE : (lkExprAppDecomp (.app fE aE)).1 with
    | fvar fid =>
      rw [hhdE] at hhd
      refine ⟨fun r m3 => r.1 = 0#64 ∧ m3 = m, hUnfoldAtom hk2 hmb2 hhd hRhd trivial, ?_⟩
      rintro ⟨u, ⟨⟩⟩ m3 ⟨rfl, hm3⟩; cases hm3; dsimp only; rw [ite_eq_left rfl]; exact hQ
    | const nm ls =>
      rw [hhdE] at hIn hhd
      refine ⟨fun r m3 => r.1 = 0#64 ∧ m3 = m,
        hUnfoldAtom hk2 hmb2 hhd hRhd (fun s hs hst hsnm cV hcV =>
          (hIn.2.2 s hs hst hsnm cV hcV).1), ?_⟩
      rintro ⟨u, ⟨⟩⟩ m3 ⟨rfl, hm3⟩; cases hm3; dsimp only; rw [ite_eq_left rfl]; exact hQ
    | _ => rw [hhdE] at hIn; exact hIn.elim
  | const nm ls =>
    dsimp only [lkExprTag]; rw [ite_eq_right (by decide)]
    refine ⟨fun r m2 => r.1 = 0#64 ∧ m2 = m, hUnfoldAtom (by omega) (by omega) he heR hIn, ?_⟩
    rintro ⟨u, ⟨⟩⟩ m2 ⟨rfl, hm2⟩; cases hm2; exact hQ
  | bvar _ | fvar _ | mvar _ | sort _ | lam _ _ _ _ | forallE _ _ _ _ | lit _ =>
    dsimp only [lkExprTag]; rw [ite_eq_right (by decide)]
    refine ⟨fun r m2 => r.1 = 0#64 ∧ m2 = m, hUnfoldAtom (by omega) (by omega) he heR trivial, ?_⟩
    rintro ⟨u, ⟨⟩⟩ m2 ⟨rfl, hm2⟩; cases hm2; exact hQ
  | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ => exact hIn.elim

theorem v2Obs_fb2_cacheBuf_upd_c3 {td : LkDecodeTcStateData} {c3' : LkDecodeExprMapData}
    {q : BitVec 64} {c : Nat}
    (hDisj : c3'.es ≠ 0#64 →
      (td.c0.es ≠ 0#64 → c3'.es ≠ td.c0.es) ∧
      (td.c1.es ≠ 0#64 → c3'.es ≠ td.c1.es) ∧
      (td.c2.es ≠ 0#64 → c3'.es ≠ td.c2.es) ∧
      (td.c4.es ≠ 0#64 → c3'.es ≠ td.c4.es) ∧
      (td.s0.es ≠ 0#64 → c3'.es ≠ td.s0.es) ∧
      (td.s1.es ≠ 0#64 → c3'.es ≠ td.s1.es))
    (h : (c3'.es ≠ 0#64 ∧ q = c3'.es ∧ c3'.tokEs = some c) ∨
         ((td.c3.es ≠ 0#64 → q ≠ td.c3.es) ∧ v2TcCacheBufs td q = some c)) :
    v2TcCacheBufs { td with c3 := c3' } q = some c := by
  have stepIn : ∀ {a : AllocMap} {es : BitVec 64} {tok : Option Nat},
      (es ≠ 0#64 ∧ q = es ∧ tok = some c) ∨ ((es ≠ 0#64 → q ≠ es) ∧ a q = some c) →
      (if es = 0#64 then a else
        match tok with | some k => AllocMap.insert a es k | none => a) q = some c :=
    fun h1 => v2Obs_fb2_cacheBuf_ins.mpr (h1.imp id fun ⟨hn, ha⟩ => ⟨fun h0 _ => hn h0, ha⟩)
  unfold v2TcCacheBufs at h ⊢; dsimp only
  rcases h with ⟨h0, rfl, htk⟩ | ⟨hne3, hb⟩
  · obtain ⟨_, _, _, hn4, hns0, hns1⟩ := hDisj h0
    exact stepIn (Or.inr ⟨hns1,
      stepIn (Or.inr ⟨hns0, stepIn (Or.inr ⟨hn4, stepIn (Or.inl ⟨h0, rfl, htk⟩)⟩)⟩)⟩)
  · rcases v2Obs_fb2_cacheBuf_ins.mp hb with h1 | ⟨hn1, hb⟩
    · exact stepIn (Or.inl h1)
    · refine v2Obs_fb2_cacheBuf_ins.mpr (Or.inr ⟨hn1, ?_⟩)
      rcases v2Obs_fb2_cacheBuf_ins.mp hb with h2 | ⟨hn2, hb⟩
      · exact stepIn (Or.inl h2)
      · refine v2Obs_fb2_cacheBuf_ins.mpr (Or.inr ⟨hn2, ?_⟩)
        rcases v2Obs_fb2_cacheBuf_ins.mp hb with h3 | ⟨hn3, hb⟩
        · exact stepIn (Or.inl h3)
        · refine v2Obs_fb2_cacheBuf_ins.mpr (Or.inr ⟨hn3, ?_⟩)
          rcases v2Obs_fb2_cacheBuf_ins.mp hb with ⟨h30, hq3, _⟩ | ⟨_, hb⟩
          · exact absurd hq3 (hne3 h30)
          · refine stepIn (Or.inr ⟨fun h30 hEq => ?_, hb⟩)
            rcases v2Obs_fb2_cacheBuf_ins.mp hb with ⟨h20, hq2, _⟩ | ⟨_, hb⟩
            · exact (hDisj h30).2.2.1 h20 (hEq.symm.trans hq2)
            · rcases v2Obs_fb2_cacheBuf_ins.mp hb with ⟨h10, hq1, _⟩ | ⟨_, hb⟩
              · exact (hDisj h30).2.1 h10 (hEq.symm.trans hq1)
              · rcases v2Obs_fb2_cacheBuf_ins.mp hb with ⟨h00, hq0, _⟩ | ⟨_, hb⟩
                · exact (hDisj h30).1 h00 (hEq.symm.trans hq0)
                · simp [AllocMap.empty] at hb

end

private theorem fb2_reg_split {a : BitVec 64} {n1 n2 : Nat} {mr : Mem 64}
    (hle1 : n1 ≤ n2) (hle2 : n2 ≤ 2 ^ 64) (h : region a n2 mr) :
    (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) (n2 - n1)) mr := by
  rcases h with ⟨bs, hbl, rfl⟩
  have h1 : (bs.take n1).length = n1 := List.length_take_of_le (by omega)
  have h2 : (bs.drop n1).length = n2 - n1 := by simp [hbl]
  have hsep := Mem.At_append_sep (bs.take n1) (bs.drop n1) a (by omega)
  rw [List.take_append_drop] at hsep
  have hm0 := (congrFun hsep (bs.At a)).mp rfl; rw [h1] at hm0
  exact sep_mono2 (fun _ h => ⟨bs.take n1, h1, h.symm⟩)
    (fun _ h => ⟨bs.drop n1, h2, h.symm⟩) _ hm0

private theorem fb2_reg_merge {a : BitVec 64} {n1 n2 : Nat} {mr : Mem 64}
    (hle1 : n1 ≤ n2) (hle2 : n2 ≤ 2 ^ 64)
    (hm12 : (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) (n2 - n1)) mr) :
    region a n2 mr := by
  obtain ⟨mA, mB, hu, _, ⟨bs1, hl1, rfl⟩, ⟨bs2, hl2, rfl⟩⟩ := sep_iff.mp hm12
  have hsep := Mem.At_append_sep bs1 bs2 a (by omega); rw [hl1] at hsep
  have hEq := (congrFun hsep ((bs1 ++ bs2).At a)).mp rfl
  have hM : ((bs1 ++ bs2).At a) = (bs1.At a).union (bs2.At (a + BitVec.ofNat 64 n1)) := by
    obtain ⟨x1, x2, hux, _, rfl, rfl⟩ := sep_iff.mp hEq; exact hux.symm
  exact ⟨bs1 ++ bs2, by simp [hl1, hl2]; omega, by rw [hM, hu]⟩

private theorem fb2_whnfCore_failOom {Γ : Env}
    {rt pool envRaw stRaw tc lh ln lp lps rd fuel hooks nms : BitVec 64} {ds er pad : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {R : Bag} {fE aE : LkExpr} {F : Mem 64 → Prop} {mX : Mem 64} {Q : Post tExpE}
    (hSetErr : Γ.Has "lk_tc_set_err" lkTcSetErrSpec)
    (hVFree : Γ.Has "lk_tc_u64_vec_free" lkTcU64VecFreeSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hRdSub : (rd + 1#64) - 1#64 = rd)
    (hInv : v2HeapInv H (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))))
    (hmX : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      sfTcMem tc stRaw lh ln lp ds er lps (rd + 1#64) 64#64 fuel 0#32 pad 0#64 0#64 0#64 hooks nms ⋆
      td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) mX)
    (hQ : ∀ (ok : Bool) (r : BitVec 64) (err : BitVec 32) (fuel' : BitVec 64) (H' : LkHeapMap)
      (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) R))))) H H' →
      v2HeapInv H' (bagAdd (v2BagOfOptPtr r) (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) R)))) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
        sfTcMem tc stRaw lh ln lp ds er lps rd 64#64 fuel' err pad 0#64 0#64 0#64 hooks nms ⋆
        td.mem (H', ext) stRaw rt pool envRaw ⋆ ed.mem (H', ext) envRaw ⋆ F) m' →
      (ok = false → r = 0#64 ∧ err ≠ 0#32) →
      (ok = true → err = 0#32 ∧ r ≠ 0#64 ∧
        ∃ rE, LiveExprIn H' r rE ∧ (LkExpr.app fE aE).eqv rE = true) →
      Q (ok, r, err, ()) m') :
    mTcFailOom Γ tc (fun ec =>
      cCall0 Γ "lk_tc_u64_vec_free" t2 (rt, 0#64, ())
        (cDec Γ rt 1#64 (scopedRecDepthExit tc
          (fun m'' => Q (false, 0#64, ec, ()) m'')))) mX := by
  have hInv0 : bagAdd (v2BagOfOptPtr 0#64)
      (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))) =
      bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R)) := by
    funext q; simp [v2BagOfOptPtr, bagAdd, bagEmpty]
  refine ⟨fun () mA =>
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        sfTcMem tc stRaw lh ln lp ds er lps (rd + 1#64) 64#64 fuel 15#32 pad 0#64 0#64 0#64
          hooks nms ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) mA,
    hSetErr (tc, 15#32, 0#64, 0#64, 0#64, ()) mX _ _ (v2Obs_fb2_setErr_zero (by fperm hmX)
      fun mA hmA => by fperm hmA), ?_⟩
  rintro ⟨⟩ mA hmA
  refine ⟨15#32, _, by unfold sfTcMem sfKernelDiagMem at hmA; fperm hmA, ?_⟩
  dsimp only; rw [ite_eq_left (by decide)]
  refine ⟨fun () mB => mB = mA, hVFree (rt, 0#64, ()) mA _ _ (by
    dsimp only [lkTcU64VecFreeSpec]; rw [ite_eq_left rfl]), ?_⟩
  rintro ⟨⟩ mB hmB; cases hmB
  refine ⟨fun _ mC => mC = mA, hDec (rt, 1#64, ()) mA _ _
    (Or.inl (Or.inr (by simp [lkDecNonFreeSpec, isTaggedScalar]))), ?_⟩
  rintro _ mC hmC; cases hmC
  refine ⟨rd + 1#64, _, by unfold sfTcMem at hmA; fperm hmA, fun mD hmD => ?_⟩
  dsimp only at hmD; rw [hRdSub] at hmD
  exact hQ false 0#64 15#32 fuel H mD (LkHeapLeOn.refl _ H) (hInv0.symm ▸ hInv)
    (by unfold sfTcMem; fperm hmD) (fun _ => ⟨rfl, by decide⟩) (fun h => nomatch h)

private theorem fb2_whnfCore_app_miss {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {k2 : Nat} (hk2 : minFloor + 8 * stepCost ≤ k2) (hmb2 : k2 ≤ maxB)
    {rt pool envRaw stRaw tc e lh ln lp lps rd fuel hooks nms : BitVec 64}
    {ds er pad : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {R : Bag} {fE aE : LkExpr}
    {F : Mem 64 → Prop} {m4 : Mem 64} {Q : Post tExpE}
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed)
    (hLctx : LiveLctxChainMemSafe H lctxN lh) (hAllCd : v2ObsLctxAllCdecl H lctxN)
    (hInv : v2HeapInv H (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))))
    (hFr4 : LkExtFramed ext
      (sfTcMem tc stRaw lh ln lp ds er lps (rd + 1#64) 64#64 fuel 0#32 pad 0#64 0#64 0#64 hooks nms
        ⋆
       td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F))
    (htc8 : tc + 8#64 ≠ 0#64) (hrd : rd.toNat < 2) (hfuel : 1 ≤ fuel.toNat)
    (he : LiveExprIn H e (.app fE aE)) (hIn : v2ObsWhnfInert H ed (.app fE aE))
    (heR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R)))) e)
    (hm4 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      sfTcMem tc stRaw lh ln lp ds er lps (rd + 1#64) 64#64 fuel 0#32 pad 0#64 0#64 0#64 hooks nms ⋆
      td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) m4)
    (hQ : ∀ (ok : Bool) (r : BitVec 64) (err : BitVec 32) (fuel' : BitVec 64) (H' : LkHeapMap)
      (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) R))))) H H' →
      v2HeapInv H' (bagAdd (v2BagOfOptPtr r) (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) R)))) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
        sfTcMem tc stRaw lh ln lp ds er lps rd 64#64 fuel' err pad 0#64 0#64 0#64 hooks nms ⋆
        td.mem (H', ext) stRaw rt pool envRaw ⋆ ed.mem (H', ext) envRaw ⋆ F) m' →
      (ok = false → r = 0#64 ∧ err ≠ 0#32) →
      (ok = true → err = 0#32 ∧ r ≠ 0#64 ∧
        ∃ rE, LiveExprIn H' r rE ∧ (LkExpr.app fE aE).eqv rE = true) →
      Q (ok, r, err, ()) m') :
    leanTcWhnfCoreApp (semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
      lkSfAccHookMod.fns) k2) rt tc stRaw pool e false false true Q m4 := by
  let Γ1b := foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Rall := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))
  have hMemCore : lean__tc_whnf_core ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hMemCached : lean__tc_whnf_core_cached ∈ lkSfTcEngineSccMod.fns := fb2_mem_whnf_rem (by
    dsimp only [lkTcWhnfRemFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hC := sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec
  have hW := sfAssemblyCore_whnfRecCompiledSpecs sfBotCodeSpec
  have hTag := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k2) hmb2
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has)
  have hInc := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k2) hmb2
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.inc_has)
  have hDec := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k2) hmb2
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hDecExt)
  have hSetErr := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k2) hmb2
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hLower.hSetErr)
  have hNargs := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k2) hmb2
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.exprGetAppNumArgs_has)
  have hVAlloc := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k2) hmb2
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hW.has_u64VecAlloc)
  have hVFill := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k2) hmb2
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hW.has_u64VecFillRev)
  have hVFree := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k2) hmb2
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hW.has_u64VecFree)
  have hRdSub : (rd + 1#64) - 1#64 = rd := by bv_omega
  have hInv0 : bagAdd (v2BagOfOptPtr 0#64) Rall = Rall := by
    funext q; simp [v2BagOfOptPtr, bagAdd, bagEmpty]
  have hInvInc : ∀ {p : BitVec 64}, p ≠ 0#64 → rcAdd1 Rall p = bagAdd (v2BagOfOptPtr p) Rall :=
    fun {p} hp => by
      funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, hp, ↓reduceIte,
        bagSingle]; split <;> omega
  dsimp only [leanTcWhnfCoreApp, whnfCollectAppRevArgs]
  have hLh4 := lkTwoZoneExt_to_liveHeapInv (by fperm hm4) hInv.1.2.2.2.2.2.1
  obtain ⟨hd, revArgs, hlen, hlt, hsp, _, _, _⟩ := fb2_appSpine_full hLh4 hInv.1.1 he heR
  have hLenPos : 0 < revArgs.length := by rw [hlen]; simp [lkExprAppDecomp]
  have hNne0 : BitVec.ofNat 64 revArgs.length ≠ 0#64 := fun h0 => by
    have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
      show (0#64 : BitVec 64).toNat = 0 from rfl] at this
    omega
  refine ⟨fun r m5 => r.1 = BitVec.ofNat 64 revArgs.length ∧ m5 = m4,
    hNargs (e, ()) m4 _ _ ⟨hd, revArgs.length, hsp, ⟨rfl, rfl⟩⟩, ?_⟩
  rintro ⟨na, ⟨⟩⟩ m5 ⟨rfl, hm5⟩; cases hm5; rw [ite_eq_right hNne0]
  by_cases hBig : (0x01000000#64 : BitVec 64).ult (BitVec.ofNat 64 revArgs.length) = true
  · refine ⟨fun r m6 => r.1 = 0#64 ∧ m6 = m4,
      hVAlloc (rt, 0#64, BitVec.ofNat 64 revArgs.length, ()) m4 _ _ (by
        dsimp only [lkTcU64VecAllocSpec]; rw [ite_eq_left hBig]; exact ⟨rfl, rfl⟩), ?_⟩
    rintro ⟨raw, ⟨⟩⟩ m6 ⟨rfl, hm6⟩; cases hm6
    rw [ite_eq_left rfl]; dsimp only [leanTcWhnfAppAfterVec]; rw [ite_eq_left rfl]
    exact fb2_whnfCore_failOom hSetErr hVFree hDec hRdSub hInv hm4 hQ
  · have hLeMax : revArgs.length ≤ 0x01000000 := by
      simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hBig; omega
    have hShl : ((BitVec.ofNat 64 revArgs.length) <<< (3 : Nat)).toNat = revArgs.length * 8 := by
      have : (BitVec.ofNat 64 revArgs.length) <<< (3 : Nat) =
          BitVec.ofNat 64 (revArgs.length * 8) := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt (by omega : revArgs.length < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : revArgs.length * 8 < 2 ^ 64)]
        omega
      rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨fun r m6 =>
        (r.1 = 0#64 ∧ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
          sfTcMem tc stRaw lh ln lp ds er lps (rd + 1#64) 64#64 fuel 0#32 pad 0#64 0#64 0#64
            hooks nms ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) m6) ∨
        (∃ capB, r.1 ≠ 0#64 ∧ revArgs.length * 8 ≤ capB ∧ r.1.toNat + capB < 2 ^ 64 ∧
          ext r.1 = none ∧
          (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext r.1 capB) ⋆
            region r.1 capB ⋆
            sfTcMem tc stRaw lh ln lp ds er lps (rd + 1#64) 64#64 fuel 0#32 pad 0#64 0#64 0#64
              hooks nms ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) m6),
      hVAlloc (rt, 0#64, BitVec.ofNat 64 revArgs.length, ()) m4 _ _ (by
        dsimp only [lkTcU64VecAllocSpec]; rw [ite_eq_right hBig, ite_eq_left rfl]
        refine lkTwoZoneExt_malloc_buf (by fperm hm4) fun p m6 hres => ?_
        rcases hres with ⟨rfl, hm6⟩ | ⟨capB, hp0, _, hle, _, _, _, hfit, hnone, _, hm6⟩
        · exact Or.inl ⟨rfl, by fperm hm6⟩
        · exact Or.inr ⟨capB, hp0, by rw [← hShl]; exact hle, hfit, hnone, by fperm hm6⟩), ?_⟩
    rintro ⟨raw, ⟨⟩⟩ m6 (⟨rfl, hm6⟩ | ⟨capB, hraw0, hleB, hfitB, hnoneB, hm6⟩)
    · rw [ite_eq_left rfl]; dsimp only [leanTcWhnfAppAfterVec]; rw [ite_eq_left rfl]
      exact fb2_whnfCore_failOom hSetErr hVFree hDec hRdSub hInv hm6 hQ
    · rw [ite_eq_right hraw0]
      let extB := AllocMap.insert ext raw capB
      have hRegSplit := @fb2_reg_split
      have hRegMerge := @fb2_reg_merge
      obtain ⟨mSp, hmSp, hm6Sp⟩ := sep_extract_eq2 (by fperm hm6 :
        ((LkTwoZoneExtInv rt H LkPersistMap.empty extB ⋆
          sfTcMem tc stRaw lh ln lp ds er lps (rd + 1#64) 64#64 fuel 0#32 pad 0#64 0#64 0#64
            hooks nms ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) ⋆
         region raw capB) m6)
      have hSpLh := lkTwoZoneExt_to_liveHeapInv (by fperm hmSp) hInv.1.2.2.2.2.2.1
      obtain ⟨hdS, revS, hlenS, _, _, hrevS, hhdS, hRhdS⟩ := fb2_appSpine_full hSpLh hInv.1.1 he heR
      have hLenSR : revS.length = revArgs.length := hlenS.trans hlen.symm
      have hm6Split : ((region raw (8 * revArgs.length) ⋆
          region (raw + BitVec.ofNat 64 (8 * revArgs.length)) (capB - 8 * revArgs.length)) ⋆
          Eq mSp) m6 :=
        sep_mono (fun _ hr => hRegSplit (by omega) (by omega) hr) (by fperm hm6Sp)
      obtain ⟨mA, hmA, hm6A⟩ := sep_extract_eq2 (by fperm hm6Split :
        (region raw (8 * revArgs.length) ⋆
          (region (raw + BitVec.ofNat 64 (8 * revArgs.length)) (capB - 8 * revArgs.length) ⋆
           Eq mSp)) m6)
      obtain ⟨old, hOldL, hOldA⟩ := region_to_array64 revArgs.length (by omega) hmA
      obtain ⟨mRest, hmRest, hmFill⟩ := sep_extract_eq2 (by fperm (sep_mono (fun _ h =>
        h ▸ hOldA) hm6A) :
        ((region (raw + BitVec.ofNat 64 (8 * revArgs.length)) (capB - 8 * revArgs.length) ⋆
          Eq mSp) ⋆ array64 raw old) m6)
      have hrevS' : lkAppRevArgsMem mRest e hdS revS := by
        let rec liftRev : ∀ {p h : BitVec 64} {rs : List (BitVec 64)},
            lkAppRevArgsMem mSp p h rs → lkAppRevArgsMem mRest p h rs
          | _, _, [], h0 => h0
          | _, _, _ :: _, ⟨fn, R0, R1, h0, h1, htl⟩ =>
            ⟨fn, R0 ⋆
              region (raw + BitVec.ofNat 64 (8 * revArgs.length)) (capB - 8 * revArgs.length),
             R1 ⋆ region (raw + BitVec.ofNat 64 (8 * revArgs.length)) (capB - 8 * revArgs.length),
             by have := sep_mono_r (fun _ h => h ▸ h0) hmRest; fperm this,
             by have := sep_mono_r (fun _ h => h ▸ h1) hmRest; fperm this,
             liftRev htl⟩
        exact liftRev hrevS
      refine ⟨fun r m7 => hdS = r.1 ∧
          (LkTwoZoneExtInv rt H LkPersistMap.empty extB ⋆ region raw capB ⋆
            sfTcMem tc stRaw lh ln lp ds er lps (rd + 1#64) 64#64 fuel 0#32 pad 0#64 0#64 0#64
              hooks nms ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) m7,
        hVFill (e, raw, BitVec.ofNat 64 revArgs.length, ()) m6 _ _
          ⟨hdS, revS, old, mRest, fun _ => True,
           by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hLenSR],
           by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hOldL,
           by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega,
           hrevS', trivial, by fperm hmFill, fun m7 hm7 => ⟨rfl, by
             have h1 : ((region raw (8 * revArgs.length) ⋆
                 region (raw + BitVec.ofNat 64 (8 * revArgs.length)) (capB - 8 * revArgs.length)) ⋆
                 Eq mSp) m7 := by
               have ha := sep_mono (fun _ h => hLenSR ▸ array64_to_region (by omega) h) hm7
               have hb := sep_mono_r (fun _ h => h ▸ hmRest) ha
               fperm hb
             have h2 : (region raw capB ⋆ Eq mSp) m7 :=
               sep_mono (fun _ h => hRegMerge (n1 := 8 * revArgs.length) (by omega) (by omega) h) h1
             have h3 := sep_mono_r (fun _ h => h ▸ hmSp) h2
             fperm h3⟩⟩, ?_⟩
      rintro ⟨f0, ⟨⟩⟩ m7 ⟨rfl, hm7⟩
      dsimp only [leanTcWhnfAppAfterVec]
      rw [ite_eq_right (liveExprIn_ne_zero hhdS)]
      -- Step `lean__tc_whnf_core` on `hdS` (`.fvar` or `.const` → returns `hdS` immediately!)
      have hStepHd : semAt Γ1b k2 "lean__tc_whnf_core" t3bb tExpE (rt, tc, hdS, false, false, ()) m7
          (fun r m8 => r = (true, hdS, 0#32, ()) ∧
            LkHeapLeOn (fun _ => True) H (H.incAtN hdS 1) ∧
            v2HeapInv (H.incAtN hdS 1) (rcAdd1 Rall hdS) ∧
            (LkTwoZoneExtInv rt (H.incAtN hdS 1) LkPersistMap.empty extB ⋆ region raw capB ⋆
              sfTcMem tc stRaw lh ln lp ds er lps (rd + 1#64) 64#64 (fuel - 1#64) 0#32 pad
                0#64 0#64 0#64 hooks nms ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
              ed.mem (H, ext) envRaw ⋆ F) m8)
          (fun _ _ _ _ => False) := by
        let k2a := k2 - stepCost; let k2b := k2a - stepCost
        have hk2b : minFloor + 3 * stepCost ≤ k2b := by omega
        have hTagB := v2Obs_fb_lift_ext api ro hk2b (by omega) (by decide) (by decide) (by decide)
          (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has)
        have hIncB := v2Obs_fb_lift_ext api ro hk2b (by omega) (by decide) (by decide) (by decide)
          (sfMpzBoundLe_lift_asm hC.hRtCore.inc_has)
        have hIsLetB := v2Obs_fb_lift_ext api ro hk2b (by omega) (by decide) (by decide) (by decide)
          (v2Obs_fb_lift_lower_extra 29 rfl)
        refine api.step (k := k2) hMemCore (by omega) (by omega) hmb2 ?_
        refine lean__tc_whnf_core_wp _ _ (fun _ _ _ _ _ _ _ h => h) _ m7 _ _ ?_
        refine ⟨_, api.step (k := k2a) hMemCached (by omega) (by omega) (by omega) ?_, fun _ _ h =>
          h⟩
        refine lean__tc_whnf_core_cached_wp _ _ (fun _ _ _ _ _ _ _ h => h) _ m7 _ _ ?_
        refine ⟨0#32, _, by unfold sfTcMem sfKernelDiagMem at hm7; fperm hm7, ?_⟩
        dsimp only; rw [ite_eq_right (fun h : (0#32 : BitVec 32) ≠ 0#32 => h rfl)]
        have hRd1Lt : (rd + 1#64).ult 64#64 = true := by simp [BitVec.ult, BitVec.toNat_add]; omega
        have hFuelNe0 : fuel ≠ 0#64 := fun h0 => by rw [h0] at hfuel; simp at hfuel
        refine ⟨rd + 1#64, 64#64, fuel, _, by unfold sfTcMem at hm7; fperm hm7, ?_⟩
        rw [ite_eq_right (by rw [hRd1Lt]; decide), ite_eq_right hFuelNe0]
        intro m8a hm8a
        have hm8a' : (LkTwoZoneExtInv rt H LkPersistMap.empty extB ⋆ region raw capB ⋆
            sfTcMem tc stRaw lh ln lp ds er lps (rd + 1#64 + 1#64) 64#64 (fuel - 1#64) 0#32 pad
              0#64 0#64 0#64 hooks nms ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
              ed.mem (H, ext) envRaw ⋆ F) m8a := by unfold sfTcMem; fperm hm8a
        have hLh8a := lkTwoZoneExt_to_liveHeapInv (by fperm hm8a') hInv.1.2.2.2.2.2.1
        have hIncExit : cInc (semAt Γ1b k2b) hdS (scopedRecDepthExit tc (fun m8 =>
            (true, hdS, 0#32, ()) = (true, hdS, 0#32, ()) ∧
            LkHeapLeOn (fun _ => True) H (H.incAtN hdS 1) ∧
            v2HeapInv (H.incAtN hdS 1) (rcAdd1 Rall hdS) ∧
            (LkTwoZoneExtInv rt (H.incAtN hdS 1) LkPersistMap.empty extB ⋆ region raw capB ⋆
              sfTcMem tc stRaw lh ln lp ds er lps (rd + 1#64) 64#64 (fuel - 1#64) 0#32 pad
                0#64 0#64 0#64 hooks nms ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
                ed.mem (H, ext) envRaw ⋆ F) m8)) m8a := by
          refine ⟨fun () m8b => LkHeapLeOn (fun _ => True) H (H.incAtN hdS 1) ∧
              v2HeapInv (H.incAtN hdS 1) (rcAdd1 Rall hdS) ∧
              (LkTwoZoneExtInv rt (H.incAtN hdS 1) LkPersistMap.empty extB ⋆ region raw capB ⋆
                sfTcMem tc stRaw lh ln lp ds er lps (rd + 1#64 + 1#64) 64#64 (fuel - 1#64) 0#32 pad
                  0#64 0#64 0#64 hooks nms ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
                  ed.mem (H, ext) envRaw ⋆ F) m8b,
            hIncB (hdS, ()) m8a _ _ (v2HeapInv_inc hInv (liveExprIn_liveObjAtH hhdS)
              (Or.inr (Or.inr hRhdS)) (by fperm hm8a') fun m8b hSub8b hInv8b hm8b =>
                ⟨hSub8b, hInv8b, by fperm hm8b⟩), ?_⟩
          rintro ⟨⟩ m8b ⟨hSub8b, hInv8b, hm8b⟩
          refine ⟨rd + 1#64 + 1#64, _, by unfold sfTcMem at hm8b; fperm hm8b, fun m8c hm8c => ?_⟩
          dsimp only at hm8c
          rw [show (rd + 1#64 + 1#64) - 1#64 = rd + 1#64 by bv_omega] at hm8c
          exact ⟨rfl, hSub8b, hInv8b, by unfold sfTcMem; fperm hm8c⟩
        dsimp only [v2ObsWhnfInert] at hIn
        have hInvSwap0 : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R)) =
            bagAdd (v2BagOfOptPtr lh) (bagAdd td.bag (bagAdd ed.bag R)) := by
          funext q; simp only [bagAdd]; omega
        cases hhdE : (lkExprAppDecomp (.app fE aE)).1 with
        | fvar fid =>
          rw [hhdE] at hhdS
          refine ⟨fun r m8b => r.1 = 1#32 ∧ m8a = m8b,
            hTagB (hdS, ()) m8a _ _ (liveExprIn_lkObjTagSpec hLh8a hhdS ⟨rfl, rfl⟩), ?_⟩
          rintro ⟨ft, ⟨⟩⟩ m8b ⟨rfl, rfl⟩
          rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
          refine ⟨fun r m8c => r.1 = 0#32 ∧ m8a = m8c,
            hIsLetB (tc + 8#64, hdS, ()) m8a _ _ (v2Obs_fb2_lctxAllCdecl_isLet0 htc8 hLh8a
              (hInvSwap0 ▸ hInv) hLctx hAllCd ⟨_, by unfold sfTcMem at hm8a'; fperm hm8a'⟩
              hhdS (hInvSwap0 ▸ hRhdS) ⟨rfl, rfl⟩), ?_⟩
          rintro ⟨il, ⟨⟩⟩ m8c ⟨rfl, rfl⟩; rw [ite_eq_left rfl]; exact hIncExit
        | const nm ls =>
          rw [hhdE] at hhdS
          refine ⟨fun r m8b => r.1 = 4#32 ∧ m8a = m8b,
            hTagB (hdS, ()) m8a _ _ (liveExprIn_lkObjTagSpec hLh8a hhdS ⟨rfl, rfl⟩), ?_⟩
          rintro ⟨ft, ⟨⟩⟩ m8b ⟨rfl, rfl⟩; rw [ite_eq_left (by decide)]; exact hIncExit
        | _ => rw [hhdE] at hIn; exact hIn.elim
      refine ⟨_, hStepHd, ?_⟩
      rintro ⟨okF, f, errF, ⟨⟩⟩ m8 ⟨hEqF, hSub8, hInv8, hm8⟩
      injection hEqF with hokF hrest; injection hrest with hfEq _
      subst hokF; subst hfEq; simp only [Bool.true_eq_false, ↓reduceIte]
      have hle8 : LkHeapLeOn (HeapReach H (rcSupp Rall)) H (H.incAtN f 1) :=
        hSub8.anti fun _ _ => trivial
      have hLh8 := lkTwoZoneExt_to_liveHeapInv (by fperm hm8) hInv8.1.2.2.2.2.2.1
      refine ⟨fun r m9 => r.1 = BitVec.ofNat 32 (lkExprTag (lkExprAppDecomp (.app fE aE)).1) ∧
        m8 = m9,
        hTag (f, ()) m8 _ _ (liveExprIn_lkObjTagSpec hLh8
          (liveExprIn_mono_on hle8 (heapClosed_reach H _) hRhdS hhdS) ⟨rfl, rfl⟩), ?_⟩
      rintro ⟨ft, ⟨⟩⟩ m9 ⟨rfl, rfl⟩
      have hftNe6 : BitVec.ofNat 32 (lkExprTag (lkExprAppDecomp (.app fE aE)).1) ≠ 6#32 := by
        dsimp only [v2ObsWhnfInert] at hIn
        cases hhdE : (lkExprAppDecomp (.app fE aE)).1 <;> rw [hhdE] at hIn <;>
          first | exact hIn.elim | (dsimp only [lkExprTag]; decide)
      rw [ite_eq_right hftNe6]
      dsimp only [leanTcWhnfSameCont]
      rw [ite_eq_right (by decide), ite_eq_left (by decide)]
      have hEnv8 : sfSafeEnvInv (H.incAtN f 1, extB) envRaw ed :=
        sfSafeEnvInv_preserve (KeepRaw := fun q => q ≠ raw) hEnv
          (lkDecodePreservesOn_of_heapLeOn (hSub8.anti fun _ _ => trivial) (fun p c _ heq => by
            dsimp only at heq ⊢
            have hne : p ≠ raw := fun he' => by subst he'; rw [heq] at hnoneB; cases hnoneB
            unfold extB AllocMap.insert; rw [ite_eq_right hne]; exact heq)) hInv8.1.1
      have hm8E : (LkTwoZoneExtInv rt (H.incAtN f 1) LkPersistMap.empty extB ⋆
          sfTcMem tc stRaw lh ln lp ds er lps (rd + 1#64) 64#64 (fuel - 1#64) 0#32 pad
            0#64 0#64 0#64 hooks nms ⋆ td.mem (H.incAtN f 1, extB) stRaw rt pool envRaw ⋆
          ed.mem (H.incAtN f 1, extB) envRaw ⋆ (region raw capB ⋆ F)) m8 := by
        have hm8_td : (td.mem (H, ext) stRaw rt pool envRaw ⋆
            (LkTwoZoneExtInv rt (H.incAtN f 1) LkPersistMap.empty extB ⋆ region raw capB ⋆
              sfTcMem tc stRaw lh ln lp ds er lps (rd + 1#64) 64#64 (fuel - 1#64) 0#32 pad
                0#64 0#64 0#64 hooks nms ⋆ ed.mem (H, ext) envRaw ⋆ F)) m8 := by fperm hm8
        have h1 := sep_mono (fun _ => v2Obs_fb2_td_mem_mono (HA := H) (HB := H.incAtN f 1) (extB :=
          extB)
          (fun p c _ _ hp => by
            have hne : p ≠ raw := fun he' => by subst he'; rw [hp] at hnoneB; cases hnoneB
            unfold extB AllocMap.insert; rw [ite_eq_right hne]; exact hp)) hm8_td
        have h1_ed : (ed.mem (H, ext) envRaw ⋆
            (td.mem (H.incAtN f 1, extB) stRaw rt pool envRaw ⋆
              LkTwoZoneExtInv rt (H.incAtN f 1) LkPersistMap.empty extB ⋆ region raw capB ⋆
              sfTcMem tc stRaw lh ln lp ds er lps (rd + 1#64) 64#64 (fuel - 1#64) 0#32 pad
                0#64 0#64 0#64 hooks nms ⋆ F)) m8 := by fperm h1
        have h2 := sep_mono (fun _ => v2Obs_fb2_env_mem_mono (HA := H) (HB := H.incAtN f 1) (extB :=
          extB)
          (fun c _ hp => by
            have hne : ed.es ≠ raw := fun he' => by subst he'; rw [hp] at hnoneB; cases hnoneB
            unfold extB AllocMap.insert; rw [ite_eq_right hne]; exact hp)) h1_ed
        fperm h2
      have hInv8Swap : rcAdd1 Rall f =
          bagAdd ed.bag (rcAdd1 (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) R)) f) := by
        funext q; simp only [Rall, rcAdd1, bagAdd]; split <;> omega
      have heR8 : HeapReach (H.incAtN f 1) (rcSupp (rcAdd1 Rall f)) e :=
        heapReach_mono_roots (fun q hq => by unfold rcSupp at hq ⊢; unfold rcAdd1; split <;> omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H _) hle8
            (fun _ hx => TwoZoneReach.root hx) e heR)
      refine ⟨fun r m10 => r.1 = 0#64 ∧ m8 = m10,
        fb2_reduceRecursor_inert api ro (by omega) hmb2 hEnv8 (hInv8Swap ▸ hInv8)
          (liveExprIn_mono_on hle8 (heapClosed_reach H _) heR he)
          (v2Obs_whnfInert_mono (R := bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) R)) hEnv hInv8.1.1
            (hSub8.anti fun _ _ => trivial) hIn) (hInv8Swap ▸ heR8) hm8E ⟨rfl, rfl⟩, ?_⟩
      rintro ⟨rawRr, ⟨⟩⟩ m10 ⟨rfl, rfl⟩
      dsimp only [mAdoptTcOptRes]
      refine ⟨0#32, _, by unfold sfTcMem sfKernelDiagMem at hm8; fperm hm8, ?_⟩
      dsimp only; rw [ite_eq_right (fun h : (0#32 : BitVec 32) ≠ 0#32 => h rfl), ite_eq_left rfl]
      have he0 : e ≠ 0#64 := liveExprIn_ne_zero he
      refine ⟨fun () m11 => LkHeapLeOn (fun _ => True) (H.incAtN f 1) ((H.incAtN f 1).incAtN e 1) ∧
          v2HeapInv ((H.incAtN f 1).incAtN e 1) (rcAdd1 (rcAdd1 Rall f) e) ∧
          (LkTwoZoneExtInv rt ((H.incAtN f 1).incAtN e 1) LkPersistMap.empty extB ⋆
            region raw capB ⋆
            sfTcMem tc stRaw lh ln lp ds er lps (rd + 1#64) 64#64 (fuel - 1#64) 0#32 pad
              0#64 0#64 0#64 hooks nms ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
              ed.mem (H, ext) envRaw ⋆ F) m11,
        hInc (e, ()) m8 _ _ (v2HeapInv_inc hInv8
          (liveExprIn_liveObjAtH (liveExprIn_mono_on hle8 (heapClosed_reach H _) heR he))
          (Or.inr (Or.inr heR8)) (by fperm hm8) fun m11 hSub11 hInv11 hm11 =>
            ⟨hSub11, hInv11, by fperm hm11⟩), ?_⟩
      rintro ⟨⟩ m11 ⟨hSub11, hInv11, hm11⟩
      have hFr4Fuel : LkExtFramed ext
          (sfTcMem tc stRaw lh ln lp ds er lps (rd + 1#64) 64#64 (fuel - 1#64) 0#32 pad
            0#64 0#64 0#64 hooks nms ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
            ed.mem (H, ext) envRaw ⋆ F) := by
        intro q c hq mx hmx
        exact v2Obs_cell64_dom_eq (tc + 64#64) fuel (fuel - 1#64)
          (F := cell64 tc stRaw ⋆ sfLocalCtxMem (tc + 8#64) lh ln lp ⋆
            cell (t := i32) (tc + 32#64) ds ⋆ cell (t := i32) (tc + 36#64) er ⋆
            cell64 (tc + 40#64) lps ⋆ cell64 (tc + 48#64) (rd + 1#64) ⋆ cell64 (tc + 56#64) 64#64 ⋆
            sfKernelDiagMem (tc + 72#64) 0#32 pad 0#64 0#64 0#64 ⋆
            cell64 (tc + 104#64) hooks ⋆ cell64 (tc + 112#64) nms ⋆
            td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) mx
          (by unfold sfTcMem at hmx; fperm hmx) fun m0 hm0 =>
            hFr4 q c hq m0 (by unfold sfTcMem; fperm hm0)
      have hFrB : LkExtFramed extB (region raw capB ⋆
          sfTcMem tc stRaw lh ln lp ds er lps (rd + 1#64) 64#64 (fuel - 1#64) 0#32 pad
            0#64 0#64 0#64 hooks nms ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
            ed.mem (H, ext) envRaw ⋆ F) := by
        intro q c hq mx hmx
        obtain ⟨mR1, mR2, hu1, _, hmR1, hmR2⟩ := sep_iff.mp (by fperm hmx :
          (region raw capB ⋆
            (sfTcMem tc stRaw lh ln lp ds er lps (rd + 1#64) 64#64 (fuel - 1#64) 0#32 pad
              0#64 0#64 0#64 hooks nms ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
              ed.mem (H, ext) envRaw ⋆ F)) mx)
        by_cases hqr : q = raw
        · subst hqr; rw [← hu1, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; left
          obtain ⟨bs, hbl, rfl⟩ := hmR1
          rw [ExtHashMap.mem_iff_isSome_getElem?, get?_At _ _ _ (by omega)]
          simp [BitVec.sub_self]; omega
        · simp only [extB, AllocMap.insert, hqr, ↓reduceIte] at hq
          rw [← hu1, ExtHashMap.union_eq,
            ExtHashMap.mem_union_iff]; exact Or.inr (hFr4Fuel q c hq mR2 hmR2)
      have hSwapBag : rcAdd1 (rcAdd1 Rall f) e = rcAdd1 (rcAdd1 Rall e) f := by
        funext q; unfold rcAdd1; split <;> split <;> omega
      refine ⟨fun _ m12 => ∃ H12, LkHeapLeOn (HeapReach ((H.incAtN f 1).incAtN e 1)
            (rcSupp (rcAdd1 Rall e))) ((H.incAtN f 1).incAtN e 1) H12 ∧
          v2HeapInv H12 (rcAdd1 Rall e) ∧
          (LkTwoZoneExtInv rt H12 LkPersistMap.empty extB ⋆ region raw capB ⋆
            sfTcMem tc stRaw lh ln lp ds er lps (rd + 1#64) 64#64 (fuel - 1#64) 0#32 pad
              0#64 0#64 0#64 hooks nms ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
              ed.mem (H, ext) envRaw ⋆ F) m12,
        hDec (rt, f, ()) m11 _ _ (v2HeapInv_dec hFrB (hSwapBag ▸ hInv11) (by fperm hm11)
          fun _ H12 m12 hle12 _ hInv12 hm12 => ⟨H12, hle12, hInv12, by fperm hm12⟩), ?_⟩
      rintro _ m12 ⟨H12, hle12, hInv12, hm12⟩
      have hExtErase : AllocMap.erase extB raw = ext := by
        funext q; by_cases hqr : q = raw
        · subst hqr; simp [extB, AllocMap.erase, hnoneB]
        · simp [extB, AllocMap.erase, hqr]
      have hFrErase : LkExtFramed (AllocMap.erase extB raw)
          (sfTcMem tc stRaw lh ln lp ds er lps (rd + 1#64) 64#64 (fuel - 1#64) 0#32 pad
            0#64 0#64 0#64 hooks nms ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
            ed.mem (H, ext) envRaw ⋆ F) := by
        rw [hExtErase]; exact hFr4Fuel
      refine ⟨fun () m13 =>
          (LkTwoZoneExtInv rt H12 LkPersistMap.empty ext ⋆
            sfTcMem tc stRaw lh ln lp ds er lps (rd + 1#64) 64#64 (fuel - 1#64) 0#32 pad
              0#64 0#64 0#64 hooks nms ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
              ed.mem (H, ext) envRaw ⋆ F) m13,
        hVFree (rt, raw, ()) m12 _ _ (by
          dsimp only [lkTcU64VecFreeSpec]; rw [ite_eq_right hraw0]
          refine lkTwoZoneExt_free_buf hraw0 (by omega) (AllocMap.insert_self ext raw capB)
            hFrErase (by fperm hm12) fun m13 hm13 => ?_
          rw [hExtErase] at hm13; fperm hm13), ?_⟩
      rintro ⟨⟩ m13 hm13
      refine ⟨fun _ m14 => m14 = m13, hDec (rt, 1#64, ()) m13 _ _
        (Or.inl (Or.inr (by simp [lkDecNonFreeSpec, isTaggedScalar]))), ?_⟩
      rintro _ m14 rfl
      refine ⟨rd + 1#64, _, by unfold sfTcMem at hm13; fperm hm13, fun m15 hm15 => ?_⟩
      dsimp only at hm15; rw [hRdSub] at hm15
      have hle012 : LkHeapLeOn (HeapReach H (rcSupp Rall)) H H12 := by
        have h01 : LkHeapLeOn (fun _ => True) H ((H.incAtN f 1).incAtN e 1) := hSub8.trans hSub11
        have h01' : LkHeapLeOn (HeapReach H (rcSupp Rall)) H ((H.incAtN f 1).incAtN e 1) :=
          h01.anti fun _ _ => trivial
        exact h01'.trans (hle12.anti fun q hq =>
          heapReach_mono_roots (fun x hx => by
            unfold rcSupp at hx ⊢; unfold rcAdd1; split <;> omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H _) h01'
              (fun _ hx => TwoZoneReach.root hx) q hq))
      have hm15' : (LkTwoZoneExtInv rt H12 LkPersistMap.empty ext ⋆
          sfTcMem tc stRaw lh ln lp ds er lps rd 64#64 (fuel - 1#64) 0#32 pad 0#64 0#64 0#64
            hooks nms ⋆ td.mem (H12, ext) stRaw rt pool envRaw ⋆ ed.mem (H12, ext) envRaw ⋆
              F) m15 := by
        have hm15_td : (td.mem (H, ext) stRaw rt pool envRaw ⋆
            (LkTwoZoneExtInv rt H12 LkPersistMap.empty ext ⋆
              sfTcMem tc stRaw lh ln lp ds er lps rd 64#64 (fuel - 1#64) 0#32 pad 0#64 0#64 0#64
                hooks nms ⋆ ed.mem (H, ext) envRaw ⋆ F)) m15 := by unfold sfTcMem; fperm hm15
        have h1 := sep_mono (fun _ => v2Obs_fb2_td_mem_mono (HA := H) (HB := H12) (fun _ _ _ _ hp =>
          hp))
          hm15_td
        have h1_ed : (ed.mem (H, ext) envRaw ⋆
            (td.mem (H12, ext) stRaw rt pool envRaw ⋆
              LkTwoZoneExtInv rt H12 LkPersistMap.empty ext ⋆
              sfTcMem tc stRaw lh ln lp ds er lps rd 64#64 (fuel - 1#64) 0#32 pad 0#64 0#64 0#64
                hooks nms ⋆ F)) m15 := by fperm h1
        have h2 := sep_mono (fun _ => v2Obs_fb2_env_mem_mono (HA := H) (HB := H12) (fun _ _ hp =>
          hp))
          h1_ed
        fperm h2
      exact hQ true e 0#32 (fuel - 1#64) H12 m15 hle012 (hInvInc he0 ▸ hInv12) hm15'
        (fun h => nomatch h)
        (fun _ => ⟨rfl, he0, .app fE aE,
          liveExprIn_mono_on hle012 (heapClosed_reach H _) heR he, v2Obs_eqv_refl _⟩)

public section

theorem v2Obs_fb2_whnfCore_inert {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {k : Nat} (hk : minFloor + 10 * stepCost ≤ k) (hmb : k ≤ maxB)
    {rt pool envRaw stRaw tc e lh ln lp lps rd fuel hooks nms : BitVec 64}
    {ds er pad : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {R : Bag} {eE : LkExpr}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post tExpE}
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed) (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hVer : td.envVer = lkTcEnvVerTag envRaw ed.ver)
    (hLctx : LiveLctxChainMemSafe H lctxN lh) (hAllCd : v2ObsLctxAllCdecl H lctxN)
    (hCok : v2ObsTcCachesOk H ed lctxN td)
    (hInv : v2HeapInv H (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))))
    (hFr : LkExtFramed ext
      (sfTcMem tc stRaw lh ln lp ds er lps rd 64#64 fuel 0#32 pad 0#64 0#64 0#64 hooks nms ⋆
       td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F))
    (htc8 : tc + 8#64 ≠ 0#64) (hrd : rd.toNat < 2) (hfuel : 2 ≤ fuel.toNat)
    (he : LiveExprIn H e eE) (hIn : v2ObsWhnfInert H ed eE)
    (heR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R)))) e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      sfTcMem tc stRaw lh ln lp ds er lps rd 64#64 fuel 0#32 pad 0#64 0#64 0#64 hooks nms ⋆
      td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) m)
    (hQ : ∀ (ok : Bool) (r : BitVec 64) (err : BitVec 32) (fuel' : BitVec 64) (H' : LkHeapMap)
      (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) R))))) H H' →
      v2HeapInv H' (bagAdd (v2BagOfOptPtr r) (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) R)))) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
        sfTcMem tc stRaw lh ln lp ds er lps rd 64#64 fuel' err pad 0#64 0#64 0#64 hooks nms ⋆
        td.mem (H', ext) stRaw rt pool envRaw ⋆ ed.mem (H', ext) envRaw ⋆ F) m' →
      (ok = false → r = 0#64 ∧ err ≠ 0#32) →
      (ok = true → err = 0#32 ∧ r ≠ 0#64 ∧ ∃ rE, LiveExprIn H' r rE ∧ eE.eqv rE = true) →
      Q (ok, r, err, ()) m') :
    semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
      "lean__tc_whnf_core" t3bb tExpE (rt, tc, e, false, false, ()) m Q (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Rall := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))
  have hMemCore : lean__tc_whnf_core ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hMemCached : lean__tc_whnf_core_cached ∈ lkSfTcEngineSccMod.fns := fb2_mem_whnf_rem (by
    dsimp only [lkTcWhnfRemFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hC := sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec
  let k1 := k - stepCost; let k2 := k1 - stepCost
  have hk2 : minFloor + 8 * stepCost ≤ k2 := by omega
  have hmb2 : k2 ≤ maxB := by omega
  have hTag := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k2) hmb2
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has)
  have hInc := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k2) hmb2
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.inc_has)
  have hIsLet := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k2) hmb2
    (by decide) (by decide) (by decide) (v2Obs_fb_lift_lower_extra 29 rfl)
  have hSync := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k2) hmb2
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hLower.hSyncEnv)
  have hSetErr := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k2) hmb2
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hLower.hSetErr)
  have hMapFind := v2Obs_fb_lift_ext api ro (by omega : minFloor + 3 * stepCost ≤ k2) hmb2
    (by decide) (by decide) (by decide) (v2Obs_fb_lift_mpz_extra 32 rfl)
  have hRdLt : rd.ult 64#64 = true := by simp [BitVec.ult]; omega
  have hRdSub : (rd + 1#64) - 1#64 = rd := by bv_omega
  have hFuelNe0 : fuel ≠ 0#64 := fun h0 => by rw [h0] at hfuel; simp at hfuel
  have hFuel1Ge : 1 ≤ (fuel - 1#64).toNat := by
    have : (fuel - 1#64).toNat = fuel.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp
    omega
  have hInv0 : bagAdd (v2BagOfOptPtr 0#64) Rall = Rall := by
    funext q; simp [v2BagOfOptPtr, bagAdd, bagEmpty]
  have hInvInc : ∀ {p : BitVec 64}, p ≠ 0#64 → rcAdd1 Rall p = bagAdd (v2BagOfOptPtr p) Rall :=
    fun {p} hp => by
      funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, hp, ↓reduceIte,
        bagSingle]; split <;> omega
  have hRetSame : ∀ (m1 : Mem 64),
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        sfTcMem tc stRaw lh ln lp ds er lps (rd + 1#64) 64#64 (fuel - 1#64) 0#32 pad
          0#64 0#64 0#64 hooks nms ⋆
        td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) m1 →
      cInc (semAt Γ1b k2) e (scopedRecDepthExit tc (fun m' => Q (true, e, 0#32, ()) m')) m1 := by
    intro m1 hm1
    have he0 : e ≠ 0#64 := liveExprIn_ne_zero he
    refine ⟨fun () m2 => LkHeapLeOn (fun _ => True) H (H.incAtN e 1) ∧
        v2HeapInv (H.incAtN e 1) (rcAdd1 Rall e) ∧
        (LkTwoZoneExtInv rt (H.incAtN e 1) LkPersistMap.empty ext ⋆
          sfTcMem tc stRaw lh ln lp ds er lps (rd + 1#64) 64#64 (fuel - 1#64) 0#32 pad
            0#64 0#64 0#64 hooks nms ⋆
          td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) m2,
      hInc (e, ()) m1 _ _ (v2HeapInv_inc hInv (liveExprIn_liveObjAtH he) (Or.inr (Or.inr heR))
        (by fperm hm1) fun m2 hSub2 hInv2 hm2 => ⟨hSub2, hInv2, by fperm hm2⟩), ?_⟩
    rintro ⟨⟩ m2 ⟨hSub2, hInv2, hm2⟩
    refine ⟨rd + 1#64, _, by unfold sfTcMem at hm2; fperm hm2, fun m3 hm3 => ?_⟩
    dsimp only at hm3; rw [hRdSub] at hm3
    have hle : LkHeapLeOn (HeapReach H (rcSupp Rall)) H (H.incAtN e 1) :=
      hSub2.anti fun _ _ => trivial
    have hm3' : (LkTwoZoneExtInv rt (H.incAtN e 1) LkPersistMap.empty ext ⋆
        sfTcMem tc stRaw lh ln lp ds er lps rd 64#64 (fuel - 1#64) 0#32 pad
          0#64 0#64 0#64 hooks nms ⋆
        td.mem (H.incAtN e 1, ext) stRaw rt pool envRaw ⋆ ed.mem (H.incAtN e 1, ext) envRaw ⋆
          F) m3 := by
      have hm3_td : (td.mem (H, ext) stRaw rt pool envRaw ⋆
          (LkTwoZoneExtInv rt (H.incAtN e 1) LkPersistMap.empty ext ⋆
            sfTcMem tc stRaw lh ln lp ds er lps rd 64#64 (fuel - 1#64) 0#32 pad
              0#64 0#64 0#64 hooks nms ⋆ ed.mem (H, ext) envRaw ⋆ F)) m3 := by
        unfold sfTcMem; fperm hm3
      have h1 := sep_mono (fun _ => v2Obs_fb2_td_mem_mono (HA := H) (HB :=
        H.incAtN e 1) (fun _ _ _ _ hp => hp))
        hm3_td
      have h1_ed : (ed.mem (H, ext) envRaw ⋆
          (td.mem (H.incAtN e 1, ext) stRaw rt pool envRaw ⋆
            LkTwoZoneExtInv rt (H.incAtN e 1) LkPersistMap.empty ext ⋆
            sfTcMem tc stRaw lh ln lp ds er lps rd 64#64 (fuel - 1#64) 0#32 pad
              0#64 0#64 0#64 hooks nms ⋆ F)) m3 := by fperm h1
      have h2 := sep_mono (fun _ => v2Obs_fb2_env_mem_mono (HA := H) (HB :=
        H.incAtN e 1) (fun _ _ hp => hp))
        h1_ed
      fperm h2
    exact hQ true e 0#32 (fuel - 1#64) (H.incAtN e 1) m3 hle (hInvInc he0 ▸ hInv2) hm3'
      (fun h => nomatch h)
      (fun _ => ⟨rfl, he0, eE, liveExprIn_mono_on hle (heapClosed_reach H _) heR he,
        v2Obs_eqv_refl eE⟩)
  refine api.step (k := k) hMemCore (by omega) (by omega) hmb ?_
  refine lean__tc_whnf_core_wp _ _ (fun _ _ _ _ _ _ _ h => h) _ m Q _ ?_
  refine ⟨Q, api.step (k := k1) hMemCached (by omega) (by omega) (by omega) ?_, fun _ _ h => h⟩
  refine lean__tc_whnf_core_cached_wp _ _ (fun _ _ _ _ _ _ _ h => h) _ m Q _ ?_
  refine ⟨0#32, _, by unfold sfTcMem sfKernelDiagMem at hm; fperm hm, ?_⟩
  dsimp only; rw [ite_eq_right (fun h : (0#32 : BitVec 32) ≠ 0#32 => h rfl)]
  refine ⟨rd, 64#64, fuel, _, by unfold sfTcMem at hm; fperm hm, ?_⟩
  rw [ite_eq_right (by rw [hRdLt]; decide), ite_eq_right hFuelNe0]
  intro m1 hm1
  have hm1' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      sfTcMem tc stRaw lh ln lp ds er lps (rd + 1#64) 64#64 (fuel - 1#64) 0#32 pad
        0#64 0#64 0#64 hooks nms ⋆
      td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) m1 := by
    unfold sfTcMem; fperm hm1
  have hLh1 := lkTwoZoneExt_to_liveHeapInv (by fperm hm1') hInv.1.2.2.2.2.2.1
  have hInvSwap0 : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R)) =
      bagAdd (v2BagOfOptPtr lh) (bagAdd td.bag (bagAdd ed.bag R)) := by
    funext q; simp only [bagAdd]; omega
  refine ⟨fun r m2 => r.1 = BitVec.ofNat 32 (lkExprTag eE) ∧ m1 = m2,
    hTag (e, ()) m1 _ _ (liveExprIn_lkObjTagSpec hLh1 he ⟨rfl, rfl⟩), ?_⟩
  rintro ⟨tg, ⟨⟩⟩ m2 ⟨htg, rfl⟩
  have htg' : tg = BitVec.ofNat 32 (lkExprTag eE) := htg
  subst htg'
  cases eE with
  | bvar _ | mvar _ | sort _ | forallE _ _ _ _ | const _ _ | lam _ _ _ _ | lit _ =>
    rw [ite_eq_left (by dsimp only [lkExprTag]; decide)]; exact hRetSame m1 hm1'
  | fvar fid =>
    rw [ite_eq_right (by dsimp only [lkExprTag]; decide),
        ite_eq_right (by dsimp only [lkExprTag]; decide),
        ite_eq_left (show (BitVec.ofNat 32 (lkExprTag (LkExpr.fvar fid)),
          (PUnit.unit : PUnit.{1})).fst = 1#32 from rfl)]
    refine ⟨fun r m3 => r.1 = 0#32 ∧ m1 = m3,
      hIsLet (tc + 8#64, e, ()) m1 _ _ (v2Obs_fb2_lctxAllCdecl_isLet0 htc8 hLh1
        (hInvSwap0 ▸ hInv) hLctx hAllCd ⟨_, by unfold sfTcMem at hm1'; fperm hm1'⟩
        he (hInvSwap0 ▸ heR) ⟨rfl, rfl⟩), ?_⟩
    rintro ⟨il, ⟨⟩⟩ m3 ⟨rfl, rfl⟩; rw [ite_eq_left rfl]; exact hRetSame m1 hm1'
  | app fE aE =>
    rw [ite_eq_right (by dsimp only [lkExprTag]; decide),
        ite_eq_right (by dsimp only [lkExprTag]; decide),
        ite_eq_right (by dsimp only [lkExprTag]; decide)]
    dsimp only [leanTcWhnfCoreAfterEasy]
    refine ⟨stRaw, _, by unfold sfTcMem at hm1'; fperm hm1', pool, _,
      by unfold LkDecodeTcStateData.mem at hm1'; fperm hm1', ?_⟩
    dsimp only; rw [ite_eq_left rfl]
    refine ⟨fun () m3 => m1 = m3,
      hSync (tc, ()) m1 _ _ (v2Obs_fb2_syncEnv_noop hEnv hVer (by fperm hm1') rfl), ?_⟩
    rintro ⟨⟩ m3 rfl
    have hBagC2 : ∀ p, td.c2.bag p ≤ Rall p := fun p => by
      dsimp only [Rall, LkDecodeTcStateData.bag]; unfold bagAdd; omega
    refine ⟨fun r m4 => (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        sfTcMem tc stRaw lh ln lp ds er lps (rd + 1#64) 64#64 (fuel - 1#64) 0#32 pad
          0#64 0#64 0#64 hooks nms ⋆
        td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) m4 ∧
        (r.1 = 0#64 ∨ r.1 = 2#64 ∨ ∃ s ∈ td.c2.slots, s.st = 1#32 ∧ s.val = r.1 ∧
          ∃ kE, LiveExprIn H s.key kE ∧ kE.eqv (.app fE aE) = true),
      hMapFind (rt, pool, stRaw + 88#64, e, ()) m1 _ _ (v2Obs_fb_mapFind_v2 hInv hTc.2.2.2.2.2.1
        hBagC2 he heR (by unfold LkDecodeTcStateData.mem at hm1'; fperm hm1')
        fun hit m4 hm4 hhit => ⟨by unfold LkDecodeTcStateData.mem; fperm hm4, hhit⟩), ?_⟩
    rintro ⟨hit, ⟨⟩⟩ m4 ⟨hm4, hhit⟩
    rcases hhit with rfl | rfl | ⟨s, hs, hst, rfl, kE, hkL, hkEqv⟩
    · rw [ite_eq_right (by decide), ite_eq_right (fun h : (0#64 : BitVec 64) ≠ 0#64 => h rfl)]
      dsimp only [leanTcWhnfCoreDisp]
      rw [ite_eq_right (by dsimp only [lkExprTag]; decide),
          ite_eq_right (by dsimp only [lkExprTag]; decide),
          ite_eq_left (show BitVec.ofNat 32 (lkExprTag (LkExpr.app fE aE)) = 5#32 from rfl)]
      have hFr4 : LkExtFramed ext
          (sfTcMem tc stRaw lh ln lp ds er lps (rd + 1#64) 64#64 (fuel - 1#64) 0#32 pad
            0#64 0#64 0#64 hooks nms ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
            ed.mem (H, ext) envRaw ⋆ F) := by
        intro q c hq mx hmx
        have hmx1 : ∀ m0,
            (sfTcMem tc stRaw lh ln lp ds er lps (rd + 1#64) 64#64 fuel 0#32 pad
              0#64 0#64 0#64 hooks nms ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
              ed.mem (H, ext) envRaw ⋆ F) m0 → q ∈ m0 := fun m0 hm0 =>
          v2Obs_cell64_dom_eq (tc + 48#64) rd (rd + 1#64)
            (F := cell64 tc stRaw ⋆ sfLocalCtxMem (tc + 8#64) lh ln lp ⋆
              cell (t := i32) (tc + 32#64) ds ⋆ cell (t := i32) (tc + 36#64) er ⋆
              cell64 (tc + 40#64) lps ⋆ cell64 (tc + 56#64) 64#64 ⋆ cell64 (tc + 64#64) fuel ⋆
              sfKernelDiagMem (tc + 72#64) 0#32 pad 0#64 0#64 0#64 ⋆
              cell64 (tc + 104#64) hooks ⋆ cell64 (tc + 112#64) nms ⋆
              td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) m0
            (by unfold sfTcMem at hm0; fperm hm0) fun m00 hm00 =>
              hFr q c hq m00 (by unfold sfTcMem; fperm hm00)
        exact v2Obs_cell64_dom_eq (tc + 64#64) fuel (fuel - 1#64)
          (F := cell64 tc stRaw ⋆ sfLocalCtxMem (tc + 8#64) lh ln lp ⋆
            cell (t := i32) (tc + 32#64) ds ⋆ cell (t := i32) (tc + 36#64) er ⋆
            cell64 (tc + 40#64) lps ⋆ cell64 (tc + 48#64) (rd + 1#64) ⋆ cell64 (tc + 56#64) 64#64 ⋆
            sfKernelDiagMem (tc + 72#64) 0#32 pad 0#64 0#64 0#64 ⋆
            cell64 (tc + 104#64) hooks ⋆ cell64 (tc + 112#64) nms ⋆
            td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) mx
          (by unfold sfTcMem at hmx; fperm hmx) fun m0 hm0 =>
            hmx1 m0 (by unfold sfTcMem; fperm hm0)
      exact fb2_whnfCore_app_miss api ro hk2 hmb2 hEnv hLctx hAllCd hInv hFr4 htc8 hrd hFuel1Ge
        he hIn heR hm4 hQ
    · rw [ite_eq_left rfl]
      refine ⟨fun () m5 =>
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
            sfTcMem tc stRaw lh ln lp ds er lps (rd + 1#64) 64#64 (fuel - 1#64) 15#32 pad
              0#64 0#64 0#64 hooks nms ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
              ed.mem (H, ext) envRaw ⋆ F) m5,
        hSetErr (tc, 15#32, 0#64, 0#64, 0#64, ()) m4 _ _ (v2Obs_fb2_setErr_zero (by fperm hm4)
          fun m5 hm5 => by fperm hm5), ?_⟩
      rintro ⟨⟩ m5 hm5
      refine ⟨15#32, _, by unfold sfTcMem sfKernelDiagMem at hm5; fperm hm5, ?_⟩
      dsimp only; rw [ite_eq_left (by decide)]
      refine ⟨rd + 1#64, _, by unfold sfTcMem at hm5; fperm hm5, fun m6 hm6 => ?_⟩
      dsimp only at hm6; rw [hRdSub] at hm6
      exact hQ false 0#64 15#32 (fuel - 1#64) H m6 (LkHeapLeOn.refl _ H) (hInv0.symm ▸ hInv)
        (by unfold sfTcMem; fperm hm6) (fun _ => ⟨rfl, by decide⟩) (fun h => nomatch h)
    · have hneC2 : td.c2.es ≠ 0#64 := fun h0 => by rw [(hTc.2.2.2.2.2.1.1 h0).2.2.1] at hs; cases hs
      obtain ⟨_, ⟨vE0, hv0⟩⟩ := (hTc.2.2.2.2.2.1.2 hneC2).2.2.2.2.2.2.2.2.2.2 s hs hst
      have hHitNe0 : s.val ≠ 0#64 := liveExprIn_ne_zero hv0
      have hHitNe2 : s.val ≠ 2#64 := v2Obs_fb2_liveExpr_ne_two hLh1 hv0
      rw [ite_eq_right hHitNe2, ite_eq_left hHitNe0]
      obtain ⟨vE, hvL, hvEqv⟩ := hCok.1 s hs hst kE hkL
        (v2Obs_eqv_whnfInert (lkExpr_eqv_symm _ _ hkEqv) hIn)
      have hvR : HeapReach H (rcSupp Rall) s.val := TwoZoneReach.root (by
        have hpos := (v2Obs_fb2_bagOfMapSlots_pos hs hst).2
        have hle := hBagC2 s.val; unfold LkDecodeExprMapData.bag at hle; unfold rcSupp; omega)
      refine ⟨fun () m5 => LkHeapLeOn (fun _ => True) H (H.incAtN s.val 1) ∧
          v2HeapInv (H.incAtN s.val 1) (rcAdd1 Rall s.val) ∧
          (LkTwoZoneExtInv rt (H.incAtN s.val 1) LkPersistMap.empty ext ⋆
            sfTcMem tc stRaw lh ln lp ds er lps (rd + 1#64) 64#64 (fuel - 1#64) 0#32 pad
              0#64 0#64 0#64 hooks nms ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
              ed.mem (H, ext) envRaw ⋆ F) m5,
        hInc (s.val,
          ()) m4 _ _ (v2HeapInv_inc hInv (liveExprIn_liveObjAtH hvL) (Or.inr (Or.inr hvR))
          (by fperm hm4) fun m5 hSub5 hInv5 hm5 => ⟨hSub5, hInv5, by fperm hm5⟩), ?_⟩
      rintro ⟨⟩ m5 ⟨hSub5, hInv5, hm5⟩
      refine ⟨rd + 1#64, _, by unfold sfTcMem at hm5; fperm hm5, fun m6 hm6 => ?_⟩
      dsimp only at hm6; rw [hRdSub] at hm6
      have hle : LkHeapLeOn (HeapReach H (rcSupp Rall)) H (H.incAtN s.val 1) :=
        hSub5.anti fun _ _ => trivial
      have hm6' : (LkTwoZoneExtInv rt (H.incAtN s.val 1) LkPersistMap.empty ext ⋆
          sfTcMem tc stRaw lh ln lp ds er lps rd 64#64 (fuel - 1#64) 0#32 pad
            0#64 0#64 0#64 hooks nms ⋆
          td.mem (H.incAtN s.val 1, ext) stRaw rt pool envRaw ⋆
          ed.mem (H.incAtN s.val 1, ext) envRaw ⋆ F) m6 := by
        have hm6_td : (td.mem (H, ext) stRaw rt pool envRaw ⋆
            (LkTwoZoneExtInv rt (H.incAtN s.val 1) LkPersistMap.empty ext ⋆
              sfTcMem tc stRaw lh ln lp ds er lps rd 64#64 (fuel - 1#64) 0#32 pad
                0#64 0#64 0#64 hooks nms ⋆ ed.mem (H, ext) envRaw ⋆ F)) m6 := by
          unfold sfTcMem; fperm hm6
        have h1 := sep_mono (fun _ => v2Obs_fb2_td_mem_mono (HA := H) (HB := H.incAtN s.val 1)
          (fun _ _ _ _ hp => hp)) hm6_td
        have h1_ed : (ed.mem (H, ext) envRaw ⋆
            (td.mem (H.incAtN s.val 1, ext) stRaw rt pool envRaw ⋆
              LkTwoZoneExtInv rt (H.incAtN s.val 1) LkPersistMap.empty ext ⋆
              sfTcMem tc stRaw lh ln lp ds er lps rd 64#64 (fuel - 1#64) 0#32 pad
                0#64 0#64 0#64 hooks nms ⋆ F)) m6 := by fperm h1
        have h2 := sep_mono (fun _ => v2Obs_fb2_env_mem_mono (HA := H) (HB := H.incAtN s.val 1)
          (fun _ _ hp => hp)) h1_ed
        fperm h2
      exact hQ true s.val 0#32 (fuel - 1#64) (H.incAtN s.val 1) m6 hle (hInvInc hHitNe0 ▸ hInv5)
        hm6'
        (fun h => nomatch h)
        (fun _ => ⟨rfl, hHitNe0, vE, liveExprIn_mono_on hle (heapClosed_reach H _) hvR hvL,
          v2Obs_eqv_trans (lkExpr_eqv_symm _ _ hkEqv) hvEqv⟩)
  | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ => exact hIn.elim


end

#assert_std3 v2Obs_fb2_cell64_mem_base
#assert_std3 v2Obs_fb2_mem_core_fns
#assert_std3 v2Obs_fb2_bagOfMapSlots_pos
#assert_std3 v2Obs_fb2_map_mem_mono
#assert_std3 v2Obs_fb2_pset_mem_mono
#assert_std3 v2Obs_fb2_td_mem_mono
#assert_std3 v2Obs_fb2_env_mem_mono
#assert_std3 v2Obs_fb2_cacheBuf_ins
#assert_std3 v2Obs_fb2_map_es_in_mem
#assert_std3 v2Obs_fb2_pset_es_in_mem
#assert_std3 v2Obs_fb2_env_es_in_mem
#assert_std3 v2Obs_fb2_env_base_in_mem
#assert_std3 v2Obs_fb2_syncEnv_noop
#assert_std3 v2Obs_fb2_setErr_zero
#assert_std3 v2Obs_fb2_cell32_dom_eq
#assert_std3 v2Obs_fb2_exprTail_step
#assert_std3 v2Obs_fb2_lift_l2_to_canon
#assert_std3 v2Obs_fb2_lctxAllCdecl_isLet0
#assert_std3 v2Obs_fb2_lctxFindDeclFvar_ty
#assert_std3 v2Obs_fb2_liveExpr_ne_two
#assert_std3 v2Obs_fb2_envRecArityOk_mono
#assert_std3 v2Obs_fb2_reduceNat_inert
#assert_std3 v2Obs_fb2_unfoldDef_inert
#assert_std3 v2Obs_fb2_cacheBuf_upd_c3
#assert_std3 v2Obs_fb2_whnfCore_inert

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeWhnf2a
