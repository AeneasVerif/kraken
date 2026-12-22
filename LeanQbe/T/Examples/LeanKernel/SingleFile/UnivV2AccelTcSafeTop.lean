/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeModeVWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeTc
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 V2 TypeChecker Adapters Total Memory Safety (`SingleFile/UnivV2AccelTcSafeTop`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO** new
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations!) total memory-safety proofs for ALL
`4` V2 `LkAddDeclTcOps` TypeChecker adapters over
`extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀`:

1. **`sfV2AdTcEnv` & Helper Lifts:**
   - Acyclic `foldFnEnv` over `lkSfV2AdTc_fns` (`lk_sf_v2_tc_err_to_ad_err`,
     `lk_sf_v2_sync_ctx_env`,
     `lk_sf_v2_alloc_tc`, `lk_sf_v2_free_tc`, `lk_sf_v2_ad_check`, `lk_sf_v2_ad_ensure_sort`,
     `lk_sf_v2_ad_is_prop`, `lk_sf_v2_ad_is_def_eq`) on top of
     `extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀`.
2. **Clamped `(64, 128)` `sfV2AllocTc_total_safe`:**
   - Proves `lkSfV2AllocTcSpec` (`lctx = 0#64`) enforces `1 ≤ mrd' ≤ 64` and `1 ≤ fuel' ≤ 128`,
     syncs `ctx->tc_st` to `env`, preserves `LkDecodePreservesReach`, `sfSafeEnvInv`, `sfSafeTcInv`,
     and any reachability-local `ExtInv` (covering both Plain `hooks = 0` and live-hook V2
     `SfV2AccelCtxInv`!), with `0` leaks on OOM!
3. **ALL `4` V2 TC Adapters (`lkSfV2AdCheck_total_safe`, `lkSfV2AdEnsureSort_total_safe`,
   `lkSfV2AdIsProp_total_safe`, `lkSfV2AdIsDefEq_total_safe`):**
   - Cleanly parameterized by plain `∀` 4-TC-entry contracts (`0` new `structure`s!), preserving
     `LkDecodePreservesReach`, `sfSafeEnvInv`, `sfSafeTcInv`, `ExtInv`, `0` leaks, `XPost := False`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeTop

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv
open TypeChecker.AccelHook TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.EngineProofs
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon FullWpL2Plain FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeTcBase
open UnivDeclStepTotalSafeTc
open UnivSafeAddIndGlueBase
open UnivV2AccelTcSafeBase UnivV2AccelTcSafeModeVWp
open scoped LeanQbe.T.FC LeanQbe.T.BvHom

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelTcSafeTop leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers -/

private theorem adTop_tcMem_mono {st st' : DecodeSt} {d : LkDecodeTcStateData}
    {stRaw rt pool envRaw : BitVec 64} {m : Mem 64}
    (hp : ∀ q sz tk, lkDecodeModel.rawLive st q sz tk → lkDecodeModel.rawLive st' q sz tk)
    (hm : d.mem st stRaw rt pool envRaw m) : d.mem st' stRaw rt pool envRaw m :=
  tcMem_mono_gl hp hm

private theorem adTop_envMem_mono {st st' : DecodeSt} {d : LkDecodeEnvData}
    {envRaw : BitVec 64} {m : Mem 64}
    (hp : ∀ q sz tk, lkDecodeModel.rawLive st q sz tk → lkDecodeModel.rawLive st' q sz tk)
    (hm : d.mem st envRaw m) : d.mem st' envRaw m :=
  envMem_mono_gl hp hm

private theorem adTop_writeOptU32_step {err : BitVec 32 → BitVec 32} {p : BitVec 64}
    {oldV : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64} {K : Mem 64 → Prop}
    (hm : ((if p = 0#64 then emp else cell (t := i32) p oldV) ⋆ R) m)
    (hK : ∀ m', ((if p = 0#64 then emp else cell (t := i32) p (err oldV)) ⋆ R) m' → K m') :
    sfWriteOptU32 p (err oldV) m K := by
  dsimp only [sfWriteOptU32]
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at hm ⊢; exact hK m (by rw [ite_eq_left hp]; exact hm)
  · rw [ite_eq_right hp] at hm ⊢
    exact ⟨oldV, R, hm, fun m' hm' => hK m' (by rw [ite_eq_right hp]; exact hm')⟩

private theorem adTop_bagAdd_pos_elim {a b : Bag} {q : BitVec 64}
    (h : 0 < bagAdd a b q) : 0 < a q ∨ 0 < b q := by
  dsimp only [bagAdd] at h; omega

private theorem adTop_tcInitSpec_mono : SpecMono lkTcInitSpec := by
  rintro ⟨tc, st, safety, mrd, fl, hooks, ⟨⟩⟩ m Q1 Q2 _ _ ⟨pool, R, hm, hk⟩ hi
  exact ⟨pool, R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩

private theorem adTop_bagAdd_comm3 (a b c d : Bag) :
    bagAdd a (bagAdd b (bagAdd c d)) = bagAdd b (bagAdd a (bagAdd c d)) := by
  funext q; simp only [bagAdd]; omega

private theorem adTop_bagAdd_assoc4 (a b c d : Bag) :
    bagAdd a (bagAdd b (bagAdd c d)) = bagAdd (bagAdd a b) (bagAdd c d) := by
  funext q; simp only [bagAdd]; omega

private theorem adTop_bagAdd_swap_outer (a b c : Bag) :
    bagAdd a (bagAdd b c) = bagAdd b (bagAdd a c) := by
  funext q; simp only [bagAdd]; omega

public section

/-! ## 1. Canonical V2 Adapter Environment `sfV2AdTcEnv` over `extendSemEnv` -/

/-- The `8` V2 adapter & helper functions: `4` `SimpleInductV2` TC lifecycle helpers +
`4` `LkAddDeclTcOps` TC adapters (`lkSfV2AdCbSrc_fns`). -/
@[expose] def lkSfV2AdTc_fns : List Fn :=
  [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env, lk_sf_v2_alloc_tc, lk_sf_v2_free_tc] ++
  lkSfV2AdCbSrc_fns

/-- Acyclic `foldFnEnv` for all `8` V2 TC adapter & lifecycle functions layered directly on top of
`extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀`! -/
@[expose] def sfV2AdTcEnv (ro : RoState) (Ψ : CodeSpecEnv)
    (semL2 : Env → Env) (Γ₀ : Env) : Env :=
  foldFnEnv ro Ψ (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀) lkSfV2AdTc_fns

theorem sfV2AdTcEnv_has_errMap (ro : RoState) (Ψ : CodeSpecEnv)
    (semL2 : Env → Env) (Γ₀ : Env) :
    (sfV2AdTcEnv ro Ψ semL2 Γ₀).Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec := by
  let Γ2 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀
  change (foldFnEnv ro Ψ Γ2 ([] ++ lk_sf_v2_tc_err_to_ad_err ::
    [lk_sf_v2_sync_ctx_env, lk_sf_v2_alloc_tc, lk_sf_v2_free_tc,
     lk_sf_v2_ad_check, lk_sf_v2_ad_ensure_sort, lk_sf_v2_ad_is_prop,
     lk_sf_v2_ad_is_def_eq])).Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec
  exact foldFnEnv_has_of_funcWp_split (extendSemEnv_xFree _ _ _)
    (by decide) (fun xs m Q h => lk_sf_v2_tc_err_to_ad_err_wp _ xs m Q _ h)
    (fun _ _ _ _ _ h => h)

theorem sfV2AdTcEnv_has_sync (ro : RoState) (Ψ : CodeSpecEnv)
    (semL2 : Env → Env) (Γ₀ : Env) {S_clr : Spec [i64] []}
    (hClrM : SpecMono S_clr)
    (hClr : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_state_clear_caches" S_clr) :
    (sfV2AdTcEnv ro Ψ semL2 Γ₀).Has "lk_sf_v2_sync_ctx_env" (lkSfSyncCtxEnvSpec S_clr) := by
  let Γ2 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀
  change (foldFnEnv ro Ψ Γ2 ([lk_sf_v2_tc_err_to_ad_err] ++ lk_sf_v2_sync_ctx_env ::
    [lk_sf_v2_alloc_tc, lk_sf_v2_free_tc, lk_sf_v2_ad_check, lk_sf_v2_ad_ensure_sort,
     lk_sf_v2_ad_is_prop, lk_sf_v2_ad_is_def_eq])).Has
    "lk_sf_v2_sync_ctx_env" (lkSfSyncCtxEnvSpec S_clr)
  refine foldFnEnv_has_of_funcWp_split (extendSemEnv_xFree _ _ _) (by decide) ?_
    (fun _ _ _ _ _ h => h)
  have hClr1 : (foldFnEnv ro Ψ Γ2 [lk_sf_v2_tc_err_to_ad_err]).Has
      "lk_tc_state_clear_caches" S_clr := by
    intro xs m Q X h
    rw [foldFnEnv_eq_of_not_mem (by decide)]
    exact hClr xs m Q X h
  exact fun xs m Q h => lk_sf_v2_sync_ctx_env_wp _ hClrM hClr1 xs m Q _ h

theorem sfV2AdTcEnv_has_alloc (ro : RoState) (Ψ : CodeSpecEnv)
    (semL2 : Env → Env) (Γ₀ : Env)
    {S_clr : Spec [i64] []} {S_mal : Spec [i64, i64] [i64]}
    {S_init : Spec [i64, i64, i32, i64, i64, i64] []}
    (hClrM : SpecMono S_clr) (hMalM : SpecMono S_mal) (hInM : SpecMono S_init)
    (hClr : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_state_clear_caches" S_clr)
    (hMal : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "c0_mheap_malloc" S_mal)
    (hInit : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_init" S_init)
    (hInc : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_inc" lkIncSpec) :
    (sfV2AdTcEnv ro Ψ semL2 Γ₀).Has "lk_sf_v2_alloc_tc"
      (lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec S_clr) S_mal S_init) := by
  let Γ2 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀
  let pre := [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env]
  change (foldFnEnv ro Ψ Γ2 (pre ++ lk_sf_v2_alloc_tc ::
    [lk_sf_v2_free_tc, lk_sf_v2_ad_check, lk_sf_v2_ad_ensure_sort,
     lk_sf_v2_ad_is_prop, lk_sf_v2_ad_is_def_eq])).Has
    "lk_sf_v2_alloc_tc" (lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec S_clr) S_mal S_init)
  refine foldFnEnv_has_of_funcWp_split (extendSemEnv_xFree _ _ _) (by decide) ?_
    (fun _ _ _ _ _ h => h)
  have hSync : (foldFnEnv ro Ψ Γ2 pre).Has "lk_sf_v2_sync_ctx_env" (lkSfSyncCtxEnvSpec S_clr) := by
    change (foldFnEnv ro Ψ Γ2 ([lk_sf_v2_tc_err_to_ad_err] ++ lk_sf_v2_sync_ctx_env :: [])).Has _ _
    refine foldFnEnv_has_of_funcWp_split (extendSemEnv_xFree _ _ _) (by decide) ?_
      (fun _ _ _ _ _ h => h)
    exact fun xs m Q h => lk_sf_v2_sync_ctx_env_wp _ hClrM (fun xs m Q X h => by
      rw [foldFnEnv_eq_of_not_mem (by decide)]; exact hClr xs m Q X h) xs m Q _ h
  have hMal1 : (foldFnEnv ro Ψ Γ2 pre).Has "c0_mheap_malloc" S_mal := fun xs m Q X h => by
    rw [foldFnEnv_eq_of_not_mem (by decide)]; exact hMal xs m Q X h
  have hIn1 : (foldFnEnv ro Ψ Γ2 pre).Has "lk_tc_init" S_init := fun xs m Q X h => by
    rw [foldFnEnv_eq_of_not_mem (by decide)]; exact hInit xs m Q X h
  have hInc1 : (foldFnEnv ro Ψ Γ2 pre).Has "lk_inc" lkIncSpec := fun xs m Q X h => by
    rw [foldFnEnv_eq_of_not_mem (by decide)]; exact hInc xs m Q X h
  exact fun xs m Q h =>
    lk_sf_v2_alloc_tc_wp _ (lkSfSyncCtxEnvSpec_mono hClrM) hMalM hInM hSync hMal1 hIn1 hInc1
      xs m Q _ h

theorem sfV2AdTcEnv_has_free (ro : RoState) (Ψ : CodeSpecEnv)
    (semL2 : Env → Env) (Γ₀ : Env)
    {S_dest : Spec [i64] []} {S_free : Spec [i64, i64] []}
    (hDM : SpecMono S_dest) (hFM : SpecMono S_free)
    (hDest : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_destroy" S_dest)
    (hFree : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "c0_mheap_free" S_free) :
    (sfV2AdTcEnv ro Ψ semL2 Γ₀).Has "lk_sf_v2_free_tc" (lkSfFreeTcSpec S_dest S_free) := by
  let Γ2 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀
  let pre := [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env, lk_sf_v2_alloc_tc]
  change (foldFnEnv ro Ψ Γ2 (pre ++ lk_sf_v2_free_tc ::
    [lk_sf_v2_ad_check, lk_sf_v2_ad_ensure_sort, lk_sf_v2_ad_is_prop,
     lk_sf_v2_ad_is_def_eq])).Has
    "lk_sf_v2_free_tc" (lkSfFreeTcSpec S_dest S_free)
  refine foldFnEnv_has_of_funcWp_split (extendSemEnv_xFree _ _ _) (by decide) ?_
    (fun _ _ _ _ _ h => h)
  have hD1 : (foldFnEnv ro Ψ Γ2 pre).Has "lk_tc_destroy" S_dest := fun xs m Q X h => by
    rw [foldFnEnv_eq_of_not_mem (by decide)]; exact hDest xs m Q X h
  have hF1 : (foldFnEnv ro Ψ Γ2 pre).Has "c0_mheap_free" S_free := fun xs m Q X h => by
    rw [foldFnEnv_eq_of_not_mem (by decide)]; exact hFree xs m Q X h
  exact fun xs m Q h => lk_sf_v2_free_tc_wp _ hDM hFM hD1 hF1 xs m Q _ h

private theorem sfV2AdTcPre4_has_all (ro : RoState) (Ψ : CodeSpecEnv)
    (semL2 : Env → Env) (Γ₀ : Env)
    {S_clr : Spec [i64] []} {S_mal : Spec [i64, i64] [i64]}
    {S_init : Spec [i64, i64, i32, i64, i64, i64] []}
    {S_dest : Spec [i64] []} {S_free : Spec [i64, i64] []}
    (hClrM : SpecMono S_clr) (hMalM : SpecMono S_mal) (hInM : SpecMono S_init)
    (hDM : SpecMono S_dest) (hFM : SpecMono S_free)
    (hClr : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_state_clear_caches" S_clr)
    (hMal : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "c0_mheap_malloc" S_mal)
    (hInit : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_init" S_init)
    (hInc : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_inc" lkIncSpec)
    (hDest : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_destroy" S_dest)
    (hFree : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "c0_mheap_free" S_free) :
    let pre4 := [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env,
      lk_sf_v2_alloc_tc, lk_sf_v2_free_tc]
    let Γ4 := foldFnEnv ro Ψ (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀) pre4
    Γ4.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec ∧
    Γ4.Has "lk_sf_v2_alloc_tc" (lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec S_clr) S_mal S_init) ∧
    Γ4.Has "lk_sf_v2_free_tc" (lkSfFreeTcSpec S_dest S_free) := by
  let Γ2 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀
  refine ⟨?_, ?_, ?_⟩
  · change (foldFnEnv ro Ψ Γ2 ([] ++ lk_sf_v2_tc_err_to_ad_err ::
      [lk_sf_v2_sync_ctx_env, lk_sf_v2_alloc_tc, lk_sf_v2_free_tc])).Has _ _
    exact foldFnEnv_has_of_funcWp_split (extendSemEnv_xFree _ _ _) (by decide)
      (fun xs m Q h => lk_sf_v2_tc_err_to_ad_err_wp _ xs m Q _ h) (fun _ _ _ _ _ h => h)
  · let pre2 := [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env]
    change (foldFnEnv ro Ψ Γ2 (pre2 ++ lk_sf_v2_alloc_tc :: [lk_sf_v2_free_tc])).Has _ _
    refine foldFnEnv_has_of_funcWp_split (extendSemEnv_xFree _ _ _) (by decide) ?_
      (fun _ _ _ _ _ h => h)
    have hSync : (foldFnEnv ro Ψ Γ2 pre2).Has "lk_sf_v2_sync_ctx_env"
        (lkSfSyncCtxEnvSpec S_clr) := by
      change (foldFnEnv ro Ψ Γ2 ([lk_sf_v2_tc_err_to_ad_err] ++
        lk_sf_v2_sync_ctx_env :: [])).Has _ _
      refine foldFnEnv_has_of_funcWp_split (extendSemEnv_xFree _ _ _) (by decide) ?_
        (fun _ _ _ _ _ h => h)
      exact fun xs m Q h => lk_sf_v2_sync_ctx_env_wp _ hClrM (fun xs m Q X h => by
        rw [foldFnEnv_eq_of_not_mem (by decide)]; exact hClr xs m Q X h) xs m Q _ h
    exact fun xs m Q h => lk_sf_v2_alloc_tc_wp _ (lkSfSyncCtxEnvSpec_mono hClrM) hMalM hInM hSync
      (fun xs m Q X h => by rw [foldFnEnv_eq_of_not_mem (by decide)]; exact hMal xs m Q X h)
      (fun xs m Q X h => by rw [foldFnEnv_eq_of_not_mem (by decide)]; exact hInit xs m Q X h)
      (fun xs m Q X h => by rw [foldFnEnv_eq_of_not_mem (by decide)]; exact hInc xs m Q X h)
      xs m Q _ h
  · let pre3 := [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env, lk_sf_v2_alloc_tc]
    change (foldFnEnv ro Ψ Γ2 (pre3 ++ lk_sf_v2_free_tc :: [])).Has _ _
    refine foldFnEnv_has_of_funcWp_split (extendSemEnv_xFree _ _ _) (by decide) ?_
      (fun _ _ _ _ _ h => h)
    exact fun xs m Q h => lk_sf_v2_free_tc_wp _ hDM hFM
      (fun xs m Q X h => by rw [foldFnEnv_eq_of_not_mem (by decide)]; exact hDest xs m Q X h)
      (fun xs m Q X h => by rw [foldFnEnv_eq_of_not_mem (by decide)]; exact hFree xs m Q X h)
      xs m Q _ h

theorem sfV2AdTcEnv_has_ad_check (ro : RoState) (Ψ : CodeSpecEnv)
    (semL2 : Env → Env) (Γ₀ : Env)
    {S_clr : Spec [i64] []} {S_mal : Spec [i64, i64] [i64]}
    {S_init : Spec [i64, i64, i32, i64, i64, i64] []}
    {S_dest : Spec [i64] []} {S_free : Spec [i64, i64] []}
    {S_chk : Spec [i64, i64, i64] [i64]}
    (hClrM : SpecMono S_clr) (hMalM : SpecMono S_mal) (hInM : SpecMono S_init)
    (hDM : SpecMono S_dest) (hFM : SpecMono S_free) (hCkM : SpecMono S_chk)
    (hClr : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_state_clear_caches" S_clr)
    (hMal : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "c0_mheap_malloc" S_mal)
    (hInit : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_init" S_init)
    (hInc : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_inc" lkIncSpec)
    (hDest : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_destroy" S_dest)
    (hFree : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "c0_mheap_free" S_free)
    (hChk : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_check" S_chk) :
    (sfV2AdTcEnv ro Ψ semL2 Γ₀).Has "lk_sf_v2_ad_check"
      (lkSfAdExprCbSpec (lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec S_clr) S_mal S_init)
        S_chk (lkSfFreeTcSpec S_dest S_free) 13#32) := by
  let Γ2 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀
  let pre4 := [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env,
    lk_sf_v2_alloc_tc, lk_sf_v2_free_tc]
  change (foldFnEnv ro Ψ Γ2 (pre4 ++ lk_sf_v2_ad_check ::
    [lk_sf_v2_ad_ensure_sort, lk_sf_v2_ad_is_prop, lk_sf_v2_ad_is_def_eq])).Has _ _
  refine foldFnEnv_has_of_funcWp_split (extendSemEnv_xFree _ _ _) (by decide) ?_
    (fun _ _ _ _ _ h => h)
  obtain ⟨hMap, hAl, hFr⟩ := sfV2AdTcPre4_has_all ro Ψ semL2 Γ₀ hClrM hMalM hInM hDM hFM
    hClr hMal hInit hInc hDest hFree
  have hOp : (foldFnEnv ro Ψ Γ2 pre4).Has "lk_tc_check" S_chk := fun xs m Q X h => by
    rw [foldFnEnv_eq_of_not_mem (by decide)]; exact hChk xs m Q X h
  exact fun xs m Q h => lk_sf_v2_ad_check_wp _
    (lkSfV2AllocTcSpec_mono (lkSfSyncCtxEnvSpec_mono hClrM) hMalM hInM)
    hCkM (lkSfFreeTcSpec_mono hDM hFM) hAl hOp hMap hFr xs m Q _ h

theorem sfV2AdTcEnv_has_ad_ensure_sort (ro : RoState) (Ψ : CodeSpecEnv)
    (semL2 : Env → Env) (Γ₀ : Env)
    {S_clr : Spec [i64] []} {S_mal : Spec [i64, i64] [i64]}
    {S_init : Spec [i64, i64, i32, i64, i64, i64] []}
    {S_dest : Spec [i64] []} {S_free : Spec [i64, i64] []}
    {S_es : Spec [i64, i64, i64] [i64]}
    (hClrM : SpecMono S_clr) (hMalM : SpecMono S_mal) (hInM : SpecMono S_init)
    (hDM : SpecMono S_dest) (hFM : SpecMono S_free) (hEsM : SpecMono S_es)
    (hClr : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_state_clear_caches" S_clr)
    (hMal : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "c0_mheap_malloc" S_mal)
    (hInit : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_init" S_init)
    (hInc : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_inc" lkIncSpec)
    (hDest : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_destroy" S_dest)
    (hFree : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "c0_mheap_free" S_free)
    (hEs : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_ensure_sort" S_es) :
    (sfV2AdTcEnv ro Ψ semL2 Γ₀).Has "lk_sf_v2_ad_ensure_sort"
      (lkSfAdExprCbSpec (lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec S_clr) S_mal S_init)
        S_es (lkSfFreeTcSpec S_dest S_free) 7#32) := by
  let Γ2 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀
  let pre4 := [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env,
    lk_sf_v2_alloc_tc, lk_sf_v2_free_tc]
  let pre5 := pre4 ++ [lk_sf_v2_ad_check]
  change (foldFnEnv ro Ψ Γ2 (pre5 ++ lk_sf_v2_ad_ensure_sort ::
    [lk_sf_v2_ad_is_prop, lk_sf_v2_ad_is_def_eq])).Has _ _
  refine foldFnEnv_has_of_funcWp_split (extendSemEnv_xFree _ _ _) (by decide) ?_
    (fun _ _ _ _ _ h => h)
  obtain ⟨hMap4, hAl4, hFr4⟩ := sfV2AdTcPre4_has_all ro Ψ semL2 Γ₀ hClrM hMalM hInM hDM hFM
    hClr hMal hInit hInc hDest hFree
  have hMap : (foldFnEnv ro Ψ Γ2 pre5).Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec := by
    intro xs m Q X h
    rw [foldFnEnv_append ro Ψ (extendSemEnv_xFree _ _ _), foldFnEnv_eq_of_not_mem (by decide)]
    exact hMap4 xs m Q X h
  have hAl : (foldFnEnv ro Ψ Γ2 pre5).Has "lk_sf_v2_alloc_tc"
      (lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec S_clr) S_mal S_init) := by
    intro xs m Q X h
    rw [foldFnEnv_append ro Ψ (extendSemEnv_xFree _ _ _), foldFnEnv_eq_of_not_mem (by decide)]
    exact hAl4 xs m Q X h
  have hFr : (foldFnEnv ro Ψ Γ2 pre5).Has "lk_sf_v2_free_tc" (lkSfFreeTcSpec S_dest S_free) := by
    intro xs m Q X h
    rw [foldFnEnv_append ro Ψ (extendSemEnv_xFree _ _ _), foldFnEnv_eq_of_not_mem (by decide)]
    exact hFr4 xs m Q X h
  have hOp : (foldFnEnv ro Ψ Γ2 pre5).Has "lk_tc_ensure_sort" S_es := fun xs m Q X h => by
    rw [foldFnEnv_eq_of_not_mem (by decide)]; exact hEs xs m Q X h
  exact fun xs m Q h => lk_sf_v2_ad_ensure_sort_wp _
    (lkSfV2AllocTcSpec_mono (lkSfSyncCtxEnvSpec_mono hClrM) hMalM hInM)
    hEsM (lkSfFreeTcSpec_mono hDM hFM) hAl hOp hMap hFr xs m Q _ h

theorem sfV2AdTcEnv_has_ad_is_prop (ro : RoState) (Ψ : CodeSpecEnv)
    (semL2 : Env → Env) (Γ₀ : Env)
    {S_clr : Spec [i64] []} {S_mal : Spec [i64, i64] [i64]}
    {S_init : Spec [i64, i64, i32, i64, i64, i64] []}
    {S_dest : Spec [i64] []} {S_free : Spec [i64, i64] []}
    {S_ip : Spec [i64, i64] [i32]}
    (hClrM : SpecMono S_clr) (hMalM : SpecMono S_mal) (hInM : SpecMono S_init)
    (hDM : SpecMono S_dest) (hFM : SpecMono S_free) (hIpM : SpecMono S_ip)
    (hClr : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_state_clear_caches" S_clr)
    (hMal : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "c0_mheap_malloc" S_mal)
    (hInit : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_init" S_init)
    (hInc : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_inc" lkIncSpec)
    (hDest : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_destroy" S_dest)
    (hFree : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "c0_mheap_free" S_free)
    (hIp : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_is_prop" S_ip) :
    (sfV2AdTcEnv ro Ψ semL2 Γ₀).Has "lk_sf_v2_ad_is_prop"
      (lkSfAdIsPropSpec (lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec S_clr) S_mal S_init)
        S_ip (lkSfFreeTcSpec S_dest S_free)) := by
  let Γ2 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀
  let pre4 := [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env,
    lk_sf_v2_alloc_tc, lk_sf_v2_free_tc]
  let pre6 := pre4 ++ [lk_sf_v2_ad_check, lk_sf_v2_ad_ensure_sort]
  change (foldFnEnv ro Ψ Γ2 (pre6 ++ lk_sf_v2_ad_is_prop :: [lk_sf_v2_ad_is_def_eq])).Has _ _
  refine foldFnEnv_has_of_funcWp_split (extendSemEnv_xFree _ _ _) (by decide) ?_
    (fun _ _ _ _ _ h => h)
  obtain ⟨hMap4, hAl4, hFr4⟩ := sfV2AdTcPre4_has_all ro Ψ semL2 Γ₀ hClrM hMalM hInM hDM hFM
    hClr hMal hInit hInc hDest hFree
  have hMap : (foldFnEnv ro Ψ Γ2 pre6).Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec := by
    intro xs m Q X h
    rw [foldFnEnv_append ro Ψ (extendSemEnv_xFree _ _ _), foldFnEnv_eq_of_not_mem (by decide)]
    exact hMap4 xs m Q X h
  have hAl : (foldFnEnv ro Ψ Γ2 pre6).Has "lk_sf_v2_alloc_tc"
      (lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec S_clr) S_mal S_init) := by
    intro xs m Q X h
    rw [foldFnEnv_append ro Ψ (extendSemEnv_xFree _ _ _), foldFnEnv_eq_of_not_mem (by decide)]
    exact hAl4 xs m Q X h
  have hFr : (foldFnEnv ro Ψ Γ2 pre6).Has "lk_sf_v2_free_tc" (lkSfFreeTcSpec S_dest S_free) := by
    intro xs m Q X h
    rw [foldFnEnv_append ro Ψ (extendSemEnv_xFree _ _ _), foldFnEnv_eq_of_not_mem (by decide)]
    exact hFr4 xs m Q X h
  have hOp : (foldFnEnv ro Ψ Γ2 pre6).Has "lk_tc_is_prop" S_ip := fun xs m Q X h => by
    rw [foldFnEnv_eq_of_not_mem (by decide)]; exact hIp xs m Q X h
  exact fun xs m Q h => lk_sf_v2_ad_is_prop_wp _
    (lkSfV2AllocTcSpec_mono (lkSfSyncCtxEnvSpec_mono hClrM) hMalM hInM)
    hIpM (lkSfFreeTcSpec_mono hDM hFM) hAl hOp hMap hFr xs m Q _ h

theorem sfV2AdTcEnv_has_ad_is_def_eq (ro : RoState) (Ψ : CodeSpecEnv)
    (semL2 : Env → Env) (Γ₀ : Env)
    {S_clr : Spec [i64] []} {S_mal : Spec [i64, i64] [i64]}
    {S_init : Spec [i64, i64, i32, i64, i64, i64] []}
    {S_dest : Spec [i64] []} {S_free : Spec [i64, i64] []}
    {S_de : Spec [i64, i64, i64] [i32]}
    (hClrM : SpecMono S_clr) (hMalM : SpecMono S_mal) (hInM : SpecMono S_init)
    (hDM : SpecMono S_dest) (hFM : SpecMono S_free) (hDeM : SpecMono S_de)
    (hClr : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_state_clear_caches" S_clr)
    (hMal : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "c0_mheap_malloc" S_mal)
    (hInit : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_init" S_init)
    (hInc : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_inc" lkIncSpec)
    (hDest : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_destroy" S_dest)
    (hFree : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "c0_mheap_free" S_free)
    (hDe : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_is_def_eq" S_de) :
    (sfV2AdTcEnv ro Ψ semL2 Γ₀).Has "lk_sf_v2_ad_is_def_eq"
      (lkSfAdIsDefEqSpec (lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec S_clr) S_mal S_init)
        S_de (lkSfFreeTcSpec S_dest S_free)) := by
  let Γ2 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀
  let pre4 := [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env,
    lk_sf_v2_alloc_tc, lk_sf_v2_free_tc]
  let pre7 := pre4 ++ [lk_sf_v2_ad_check, lk_sf_v2_ad_ensure_sort, lk_sf_v2_ad_is_prop]
  change (foldFnEnv ro Ψ Γ2 (pre7 ++ lk_sf_v2_ad_is_def_eq :: [])).Has _ _
  refine foldFnEnv_has_of_funcWp_split (extendSemEnv_xFree _ _ _) (by decide) ?_
    (fun _ _ _ _ _ h => h)
  obtain ⟨hMap4, hAl4, hFr4⟩ := sfV2AdTcPre4_has_all ro Ψ semL2 Γ₀ hClrM hMalM hInM hDM hFM
    hClr hMal hInit hInc hDest hFree
  have hMap : (foldFnEnv ro Ψ Γ2 pre7).Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec := by
    intro xs m Q X h
    rw [foldFnEnv_append ro Ψ (extendSemEnv_xFree _ _ _), foldFnEnv_eq_of_not_mem (by decide)]
    exact hMap4 xs m Q X h
  have hAl : (foldFnEnv ro Ψ Γ2 pre7).Has "lk_sf_v2_alloc_tc"
      (lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec S_clr) S_mal S_init) := by
    intro xs m Q X h
    rw [foldFnEnv_append ro Ψ (extendSemEnv_xFree _ _ _), foldFnEnv_eq_of_not_mem (by decide)]
    exact hAl4 xs m Q X h
  have hFr : (foldFnEnv ro Ψ Γ2 pre7).Has "lk_sf_v2_free_tc" (lkSfFreeTcSpec S_dest S_free) := by
    intro xs m Q X h
    rw [foldFnEnv_append ro Ψ (extendSemEnv_xFree _ _ _), foldFnEnv_eq_of_not_mem (by decide)]
    exact hFr4 xs m Q X h
  have hOp : (foldFnEnv ro Ψ Γ2 pre7).Has "lk_tc_is_def_eq" S_de := fun xs m Q X h => by
    rw [foldFnEnv_eq_of_not_mem (by decide)]; exact hDe xs m Q X h
  exact fun xs m Q h => lk_sf_v2_ad_is_def_eq_wp _
    (lkSfV2AllocTcSpec_mono (lkSfSyncCtxEnvSpec_mono hClrM) hMalM hInM)
    hDeM (lkSfFreeTcSpec_mono hDM hFM) hAl hOp hMap hFr xs m Q _ h

private theorem adTop_trans_free_fresh {st st2 st3 : DecodeSt} {R : Bag} {tcRaw : BitVec 64}
    (hfresh : ∀ q szq tokq, lkDecodeModel.rawLive st q szq tokq → q ≠ tcRaw)
    (h12 : LkDecodePreservesReach st st2 R (fun _ => True))
    (h23 : LkDecodePreservesReach st2 st3 R (fun q => q ≠ tcRaw)) :
    LkDecodePreservesReach st st3 R (fun _ => True) :=
  ⟨⟨fun q v hq hd => h23.1.1 q v hq (h12.1.1 q v hq hd),
    fun q sz tk _ hl => h23.1.2 q sz tk (hfresh q sz tk hl) (h12.1.2 q sz tk trivial hl)⟩,
    ((h12.mono (fun _ h => h) (fun _ _ => trivial) :
        LkDecodePreservesReach st st2 R (fun _ => False)).trans
      (h23.mono (fun _ h => h) (fun _ h => False.elim h))).2⟩

private theorem adTop_freeTc_ext {rt pool envRaw stRaw tcRaw hooks mrd fl : BitVec 64}
    {lh ln lp lps rd de1 de2 dnm nms : BitVec 64} {ds er err pad : BitVec 32}
    {tcCap : Nat} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {ExtInv : DecodeSt → Bag → Mem 64 → Prop} {st : DecodeSt}
    {hBag extra rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {K : Mem 64 → Prop}
    (htc0 : tcRaw ≠ 0#64) (hge120 : 120 ≤ tcCap)
    (hlive : lkDecodeModel.rawLive st tcRaw 120 tcCap)
    (hEnv : sfSafeEnvInv st envRaw envData) (hTc : sfSafeTcInv st stRaw envRaw td)
    (hExtLocal : ∀ stA stB hB mE (KeepRaw : BitVec 64 → Prop),
      ExtInv stA hB mE →
        LkDecodePreservesReach stA stB (bagAdd envData.bag (bagAdd hB rest)) KeepRaw →
      (∀ q, q ∈ mE → KeepRaw q) → ExtInv stB hB mE)
    (hm : (lkDecodeModel.inv rt st (bagAdd (bagOfTcTmp lh de1 de2 dnm)
             (bagAdd td.bag (bagAdd envData.bag (bagAdd extra (bagAdd hBag rest))))) ⋆
           sfTcMem tcRaw stRaw lh ln lp ds er lps rd mrd fl err pad de1 de2 dnm hooks nms ⋆
           lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
           td.mem st stRaw rt pool envRaw ⋆ envData.mem st envRaw ⋆ ExtInv st hBag ⋆ F) m)
    (hK : ∀ st3 ex3 m4,
      LkDecodePreservesReach st st3
        (bagAdd td.bag (bagAdd envData.bag (bagAdd extra (bagAdd hBag rest))))
        (fun q => q ≠ tcRaw) →
      sfSafeEnvInv st3 envRaw envData → sfSafeTcInv st3 stRaw envRaw td →
      (lkDecodeModel.inv rt st3
          (bagAdd ex3 (bagAdd td.bag (bagAdd envData.bag (bagAdd extra (bagAdd hBag rest))))) ⋆
       td.mem st3 stRaw rt pool envRaw ⋆ envData.mem st3 envRaw ⋆ ExtInv st3 hBag ⋆ F) m4 →
      K m4) :
    lkCps (lkSfFreeTcSpec lkTcDestroyExtSpec c0MheapFreeSpec) (tcRaw, ()) (fun () => K) m := by
  let R_post := bagAdd extra (bagAdd hBag rest)
  obtain ⟨mE, mRest, huE, hdE, hExt, hmRest⟩ := sep_iff.mp (by fperm hm :
    (ExtInv st hBag ⋆
      (lkDecodeModel.inv rt st (bagAdd (bagOfTcTmp lh de1 de2 dnm)
          (bagAdd td.bag (bagAdd envData.bag R_post))) ⋆
       sfTcMem tcRaw stRaw lh ln lp ds er lps rd mrd fl err pad de1 de2 dnm hooks nms ⋆
       lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
       td.mem st stRaw rt pool envRaw ⋆ envData.mem st envRaw ⋆ F)) m)
  have htcNotExt : ∀ q, q ∈ mE → q ≠ tcRaw := fun q hq heq => by
    rw [heq] at hq
    obtain ⟨mC, mRest2, hU2, _, hC, _⟩ := sep_iff.mp (by unfold sfTcMem at hmRest; fperm hmRest :
      (cell64 tcRaw stRaw ⋆ _) mRest)
    have hqB : tcRaw ∈ mRest := by
      rw [← hU2]; exact Std.ExtHashMap.mem_union_iff.mpr (Or.inl (cell64_mem_base hC))
    have hIn : tcRaw ∈ mE.inter mRest := Std.ExtHashMap.mem_inter_iff.mpr ⟨hq, hqB⟩
    rw [hdE] at hIn; exact (Std.ExtHashMap.not_mem_empty hIn).elim
  have hmEq : (lkDecodeModel.inv rt st (bagAdd (bagOfTcTmp lh de1 de2 dnm)
        (bagAdd td.bag (bagAdd envData.bag R_post))) ⋆
      sfTcMem tcRaw stRaw lh ln lp ds er lps rd mrd fl err pad de1 de2 dnm hooks nms ⋆
      lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
      td.mem st stRaw rt pool envRaw ⋆ envData.mem st envRaw ⋆ (Eq mE ⋆ F)) m := by
    have h0 := sep_iff.mpr ⟨mE, mRest, huE, hdE, rfl, hmRest⟩; fperm h0
  refine sfSafeTc_freeTc_envTc (rest := R_post) htc0 hge120 hlive hEnv hTc hmEq
    fun st3 ex3 m4 hpr3 hEnv3 hTc3 hm4 => ?_
  have hpr3Ext : LkDecodePreservesReach st st3 (bagAdd envData.bag (bagAdd hBag rest))
      (fun q => q ≠ tcRaw) :=
    hpr3.mono (fun q hq => by
      dsimp only [R_post]
      rcases adTop_bagAdd_pos_elim hq with h | h
      · exact bagAdd_pos_right (bagAdd_pos_left h)
      · exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right h))) (fun _ h => h)
  have hm4Ext : (ExtInv st3 hBag ⋆
      (lkDecodeModel.inv rt st3 (bagAdd ex3 (bagAdd td.bag (bagAdd envData.bag R_post))) ⋆
       td.mem st3 stRaw rt pool envRaw ⋆ envData.mem st3 envRaw ⋆ F)) m4 :=
    sep_mono (P := Eq mE) (P' := ExtInv st3 hBag)
      (fun m0 hEq => by
        subst hEq; exact hExtLocal st st3 hBag mE (fun q => q ≠ tcRaw) hExt hpr3Ext htcNotExt)
      (by fperm hm4)
  exact hK st3 ex3 m4 hpr3 hEnv3 hTc3 (by dsimp only [R_post] at hm4Ext; fperm hm4Ext)

/-! ## 2. Clamped `(64, 128)` `lk_sf_v2_alloc_tc` Total Safety -/

/-- Exact clamped-`(64, 128)` total-safety step for `lk_sf_v2_alloc_tc(ctx, env, 0, safety)`:
syncs `ctx->tc_st` to `env`, clamps `(max_rec_depth, fuel)` into `[1, 64] × [1, 128]`, allocates
and initializes `120` B `LkTypeChecker` inside `rt->mh`, preserving `LkDecodePreservesReach`,
`sfSafeEnvInv`, `sfSafeTcInv`, and any reachability-local `ExtInv` (`0` leaks on OOM!). -/
theorem sfV2AllocTc_total_safe {rt pool envRaw stRaw ctxRaw hooks mrd fuel : BitVec 64}
    {safety le pad : BitVec 32} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {ExtInv : DecodeSt → Bag → Mem 64 → Prop} {st : DecodeSt} {hBag rest : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hCtxNe : ctxRaw ≠ 0#64) (hEnv : sfSafeEnvInv st envRaw envData)
    (hTc : sfSafeTcInv st stRaw envRaw td)
    (hExtLocal : ∀ stA stB mE, ExtInv stA hBag mE →
      LkDecodePreservesReach stA stB (bagAdd envData.bag (bagAdd hBag rest)) (fun _ => True) →
      ExtInv stB hBag mE)
    (hm : (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag (bagAdd hBag rest))) ⋆
           sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
           td.mem st stRaw rt pool envRaw ⋆ envData.mem st envRaw ⋆ ExtInv st hBag ⋆ F) m)
    (hOom : ∀ (st' : DecodeSt) (ex' : Bag) (td' : LkDecodeTcStateData) (m' : Mem 64),
      LkDecodePreservesReach st st' (bagAdd envData.bag (bagAdd hBag rest)) (fun _ => True) →
      sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' stRaw envRaw td' →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd td'.bag (bagAdd envData.bag (bagAdd hBag rest)))) ⋆
       sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
       td'.mem st' stRaw rt pool envRaw ⋆ envData.mem st' envRaw ⋆ ExtInv st' hBag ⋆ F) m' →
      Q (0#64, ()) m')
    (hOk : ∀ (tcRaw : BitVec 64) (tcCap : Nat) (st' : DecodeSt) (ex' : Bag)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
      tcRaw ≠ 0#64 → 120 ≤ tcCap → lkDecodeModel.rawLive st' tcRaw 120 tcCap →
      (∀ q szq tokq, lkDecodeModel.rawLive st q szq tokq → q ≠ tcRaw) →
      LkDecodePreservesReach st st' (bagAdd envData.bag (bagAdd hBag rest)) (fun _ => True) →
      td'.envVer = lkTcEnvVerTag envRaw envData.ver →
      sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' stRaw envRaw td' →
      1 ≤ (lkSfV2ClampMrd mrd).toNat ∧ (lkSfV2ClampMrd mrd).toNat ≤ 64 →
      1 ≤ (lkSfV2ClampFuel fuel).toNat ∧ (lkSfV2ClampFuel fuel).toNat ≤ 128 →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd td'.bag (bagAdd envData.bag (bagAdd hBag rest)))) ⋆
       sfTcMem tcRaw stRaw 1#64 0#64 pool safety 0#32 0#64 0#64
         (lkSfV2ClampMrd mrd) (lkSfV2ClampFuel fuel)
         0#32 0#32 0#64 0#64 0#64 hooks (128#64 * 1024#64 * 1024#64) ⋆
       lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
       sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
       td'.mem st' stRaw rt pool envRaw ⋆ envData.mem st' envRaw ⋆ ExtInv st' hBag ⋆ F) m' →
      Q (tcRaw, ()) m') :
    lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec)
      c0MheapMallocSpec lkTcInitSpec (ctxRaw, envRaw, 0#64, safety, ()) m Q
      (fun _ _ _ _ => False) := by
  dsimp only [lkSfV2AllocTcSpec]
  rw [ite_eq_right hCtxNe]
  refine ⟨stRaw, _, by unfold sfCtxMem at hm; fperm hm, ?_⟩
  rw [ite_eq_right hTc.1]
  refine sfSafeTc_syncCtxEnv_anyEnv_step (rest := bagAdd hBag rest)
    (F := sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ ExtInv st hBag ⋆ F)
    hEnv hTc (by fperm hm)
    fun st1 ex1 td1 m1 hp1 hle1 hVer1 hEnv1 hTc1 _ hm1 => ?_
  have hpr1 : LkDecodePreservesReach st st1
      (bagAdd envData.bag (bagAdd hBag rest)) (fun _ => True) :=
    ⟨⟨fun q v hq hd => hp1.1 q v hq hd, fun q sz tk _ hl => hp1.2 q sz tk hl⟩, hle1⟩
  have hExt1 : (ExtInv st1 hBag ⋆
      (lkDecodeModel.inv rt st1
          (bagAdd ex1 (bagAdd td1.bag (bagAdd envData.bag (bagAdd hBag rest)))) ⋆
       sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
       td1.mem st1 stRaw rt pool envRaw ⋆ envData.mem st1 envRaw ⋆ F)) m1 :=
    sep_mono (fun _ hE => hExtLocal st st1 _ hE hpr1) (by fperm hm1)
  refine ⟨rt, _, by unfold LkDecodeTcStateData.mem at hExt1; fperm hExt1, ?_⟩
  refine lkDecodeInv_mheap_malloc_eqH (sz := 120#64) (by decide) (by fperm hExt1)
    (fun stO m2 hHO hpO hm2 => by
      dsimp only; rw [ite_eq_left rfl]
      have hprO : LkDecodePreservesReach st1 stO
          (bagAdd envData.bag (bagAdd hBag rest)) (fun _ => True) := by
        refine ⟨⟨fun q v hq hd => hpO.1 q v
            (bagAdd_pos_right (bagAdd_pos_right hq)) hd,
          fun q sz tk _ hl => hpO.2 q sz tk hl⟩, ?_⟩
        rw [hHO]; exact LkHeapLeOn.refl _ st1.1
      have hprAll := hpr1.trans hprO
      have hwfO : LkHeapWf stO.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hm2)).2.2.1
      have hEnvO : sfSafeEnvInv stO envRaw envData :=
        sfSafeEnvInv_preserve hEnv1
          (hprO.1.mono (K1 := fun _ => True) (fun _ hq => bagAdd_pos_left hq) fun _ _ => trivial)
          hwfO
      have hTcO : sfSafeTcInv stO stRaw envRaw td1 :=
        sfSafeTcInv_preserve hTc1
          (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => True)
            (hpO.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)))
      have hm2a := sep_mono (P' := td1.mem stO stRaw rt pool envRaw)
        (fun _ => adTop_tcMem_mono hpO.2) (by fperm hm2 :
        (td1.mem st1 stRaw rt pool envRaw ⋆ _) m2)
      have hm2b := sep_mono (P' := envData.mem stO envRaw)
        (fun _ => adTop_envMem_mono hpO.2) (by fperm hm2a :
        (envData.mem st1 envRaw ⋆ _) m2)
      have hm2c := sep_mono (P' := ExtInv stO hBag)
        (fun _ hE => hExtLocal st1 stO _ hE hprO) (by fperm hm2b :
        (ExtInv st1 hBag ⋆ _) m2)
      exact hOom stO ex1 td1 m2 hprAll hEnvO hTcO (by fperm hm2c))
    fun tcRaw st2 tcCap m2 htc0 hH2 hp2 hlive2 hfresh2 hm2 => ?_
  dsimp only; rw [ite_eq_right htc0]
  have hge120 : 120 ≤ tcCap := hlive2.2.2.1
  have hfresh0 : ∀ q szq tokq, lkDecodeModel.rawLive st q szq tokq → q ≠ tcRaw :=
    fun q szq tokq hl => hfresh2 q szq tokq (hpr1.1.2 q szq tokq trivial hl)
  have hpr2 : LkDecodePreservesReach st1 st2
      (bagAdd envData.bag (bagAdd hBag rest)) (fun _ => True) := by
    refine ⟨⟨fun q v hq hd => hp2.1 q v (bagAdd_pos_right (bagAdd_pos_right hq)) hd,
      fun q sz tk _ hl => hp2.2 q sz tk hl⟩, ?_⟩
    rw [hH2]; exact LkHeapLeOn.refl _ st1.1
  have hprAll := hpr1.trans hpr2
  have hwf2 : LkHeapWf st2.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hm2)).2.2.1
  have hEnv2 : sfSafeEnvInv st2 envRaw envData :=
    sfSafeEnvInv_preserve hEnv1
      (hpr2.1.mono (K1 := fun _ => True) (fun _ hq => bagAdd_pos_left hq) fun _ _ => trivial) hwf2
  have hTc2 : sfSafeTcInv st2 stRaw envRaw td1 :=
    sfSafeTcInv_preserve hTc1
      (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => True)
        (hp2.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)))
  have hm2a := sep_mono (P' := td1.mem st2 stRaw rt pool envRaw)
    (fun _ => adTop_tcMem_mono hp2.2) (by fperm hm2 :
    (td1.mem st1 stRaw rt pool envRaw ⋆ _) m2)
  have hm2b := sep_mono (P' := envData.mem st2 envRaw)
    (fun _ => adTop_envMem_mono hp2.2) (by fperm hm2a :
    (envData.mem st1 envRaw ⋆ _) m2)
  have hm2c := sep_mono (P' := ExtInv st2 hBag)
    (fun _ hE => hExtLocal st1 st2 _ hE hpr2) (by fperm hm2b :
    (ExtInv st1 hBag ⋆ _) m2)
  refine ⟨hooks, mrd, fuel, _, by unfold sfCtxMem at hm2c; fperm hm2c, ?_⟩
  obtain ⟨hmrdLo, hmrdHi⟩ := lkSfV2ClampMrd_bounds mrd
  obtain ⟨hflLo, hflHi⟩ := lkSfV2ClampFuel_bounds fuel
  have hmrdNe0 : lkSfV2ClampMrd mrd ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h; simp at this; omega
  have hflNe0 : lkSfV2ClampFuel fuel ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h; simp at this; omega
  dsimp only [lkCps, lkTcInitSpec]
  refine ⟨pool, _, by unfold LkDecodeTcStateData.mem at hm2c; fperm hm2c, fun m3 hm3 => ?_⟩
  rw [ite_eq_right hmrdNe0, ite_eq_right hflNe0] at hm3
  rw [ite_eq_left rfl]
  exact hOk tcRaw tcCap st2 ex1 td1 m3 htc0 hge120 hlive2 hfresh0 hprAll hVer1 hEnv2 hTc2
    ⟨hmrdLo, hmrdHi⟩ ⟨hflLo, hflHi⟩ (by
      unfold sfTcMem FullWpL1Env2.sfLocalCtxMem sfKernelDiagMem LkDecodeTcStateData.mem
      unfold lkTypeCheckerMem lkLocalCtxMem lkKernelDiagMem at hm3
      have h128 : (128#64 * 1024#64 * 1024#64 : BitVec 64) = 134217728#64 := by decide
      have h120 : (120#64 : BitVec 64).toNat = 120 := by decide
      rw [h128]; rw [h120] at hm3; fperm hm3)

/-! ## 3. Plain `∀` 4-TC-Entry Total-Safety Contracts (`0` New `structure`s!) -/

/-- Plain `∀` total-safety contract for `lk_tc_check` over `Γ2` at clamped `(64, 128)` budgets. -/
@[expose] def SfV2TcCheckEntrySafe (Γ2 : Env)
    (rt pool envRaw stRaw hooks : BitVec 64)
    (ExtInv : DecodeSt → Bag → Mem 64 → Prop) : Prop :=
  ∃ S_chk : Spec [i64, i64, i64] [i64], SpecMono S_chk ∧ Γ2.Has "lk_tc_check" S_chk ∧
  ∀ (tcRaw e lps mrd fl : BitVec 64) (safety : BitVec 32) (tcCap : Nat)
    (envData : LkDecodeEnvData) (td : LkDecodeTcStateData)
    (st : DecodeSt) (hBag rest : Bag) (F : Mem 64 → Prop) (m : Mem 64) (Q : Post [i64]),
    tcRaw ≠ 0#64 → 120 ≤ tcCap → lkDecodeModel.rawLive st tcRaw 120 tcCap →
    1 ≤ mrd.toNat ∧ mrd.toNat ≤ 64 → 1 ≤ fl.toNat ∧ fl.toNat ≤ 128 →
    td.envVer = lkTcEnvVerTag envRaw envData.ver →
    sfSafeEnvInv st envRaw envData → sfSafeTcInv st stRaw envRaw td →
    0 < rest e → (∃ eE : LkExpr, lkDecodeModel.den st e (.expr eE)) →
    0 < rest lps → (∃ lpV : List LkName, lkDecodeModel.den st lps (.nameList lpV)) →
    (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag (bagAdd hBag rest))) ⋆
     sfTcMem tcRaw stRaw 1#64 0#64 pool safety 0#32 0#64 0#64 mrd fl
       0#32 0#32 0#64 0#64 0#64 hooks (128#64 * 1024#64 * 1024#64) ⋆
     lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
     td.mem st stRaw rt pool envRaw ⋆ envData.mem st envRaw ⋆ ExtInv st hBag ⋆ F) m →
    (∀ (r : BitVec 64) (st' : DecodeSt) (ex' hBag' : Bag) (td' : LkDecodeTcStateData)
       (lh' ln' lp' lps' rd' de1' de2' dnm' nms' : BitVec 64) (ds' er' err' pad' : BitVec 32)
       (m' : Mem 64),
      lkDecodeModel.rawLive st' tcRaw 120 tcCap →
      LkDecodePreservesReach st st' (bagAdd envData.bag rest) (fun _ => True) →
      sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' stRaw envRaw td' →
      (r = 0#64 ∨ ∃ rE : LkExpr, lkDecodeModel.den st' r (.expr rE)) →
      (lkDecodeModel.inv rt st'
          (bagAdd (bagOfTcTmp lh' de1' de2' dnm')
            (bagAdd ex' (bagAdd (if r = 0#64 then bagEmpty else bagSingle r)
              (bagAdd td'.bag (bagAdd envData.bag (bagAdd hBag' rest)))))) ⋆
       sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd fl err' pad' de1' de2' dnm' hooks nms' ⋆
       lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
       td'.mem st' stRaw rt pool envRaw ⋆ envData.mem st' envRaw ⋆ ExtInv st' hBag' ⋆ F) m' →
      Q (r, ()) m') →
    S_chk (tcRaw, e, lps, ()) m Q (fun _ _ _ _ => False)

/-- Plain `∀` total-safety contract for `lk_tc_ensure_sort` over `Γ2` at clamped `(64, 128)`. -/
@[expose] def SfV2TcEnsureSortEntrySafe (Γ2 : Env)
    (rt pool envRaw stRaw hooks : BitVec 64)
    (ExtInv : DecodeSt → Bag → Mem 64 → Prop) : Prop :=
  ∃ S_es : Spec [i64, i64, i64] [i64], SpecMono S_es ∧ Γ2.Has "lk_tc_ensure_sort" S_es ∧
  ∀ (tcRaw se oe mrd fl : BitVec 64) (safety : BitVec 32) (tcCap : Nat)
    (envData : LkDecodeEnvData) (td : LkDecodeTcStateData)
    (st : DecodeSt) (hBag rest : Bag) (F : Mem 64 → Prop) (m : Mem 64) (Q : Post [i64]),
    tcRaw ≠ 0#64 → 120 ≤ tcCap → lkDecodeModel.rawLive st tcRaw 120 tcCap →
    1 ≤ mrd.toNat ∧ mrd.toNat ≤ 64 → 1 ≤ fl.toNat ∧ fl.toNat ≤ 128 →
    td.envVer = lkTcEnvVerTag envRaw envData.ver →
    sfSafeEnvInv st envRaw envData → sfSafeTcInv st stRaw envRaw td →
    0 < rest se → (∃ seE : LkExpr, lkDecodeModel.den st se (.expr seE)) →
    0 < rest oe → (∃ oeE : LkExpr, lkDecodeModel.den st oe (.expr oeE)) →
    (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag (bagAdd hBag rest))) ⋆
     sfTcMem tcRaw stRaw 1#64 0#64 pool safety 0#32 0#64 0#64 mrd fl
       0#32 0#32 0#64 0#64 0#64 hooks (128#64 * 1024#64 * 1024#64) ⋆
     lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
     td.mem st stRaw rt pool envRaw ⋆ envData.mem st envRaw ⋆ ExtInv st hBag ⋆ F) m →
    (∀ (r : BitVec 64) (st' : DecodeSt) (ex' hBag' : Bag) (td' : LkDecodeTcStateData)
       (lh' ln' lp' lps' rd' de1' de2' dnm' nms' : BitVec 64) (ds' er' err' pad' : BitVec 32)
       (m' : Mem 64),
      lkDecodeModel.rawLive st' tcRaw 120 tcCap →
      LkDecodePreservesReach st st' (bagAdd envData.bag rest) (fun _ => True) →
      sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' stRaw envRaw td' →
      (r = 0#64 ∨ ∃ rE : LkExpr, lkDecodeModel.den st' r (.expr rE)) →
      (lkDecodeModel.inv rt st'
          (bagAdd (bagOfTcTmp lh' de1' de2' dnm')
            (bagAdd ex' (bagAdd (if r = 0#64 then bagEmpty else bagSingle r)
              (bagAdd td'.bag (bagAdd envData.bag (bagAdd hBag' rest)))))) ⋆
       sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd fl err' pad' de1' de2' dnm' hooks nms' ⋆
       lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
       td'.mem st' stRaw rt pool envRaw ⋆ envData.mem st' envRaw ⋆ ExtInv st' hBag' ⋆ F) m' →
      Q (r, ()) m') →
    S_es (tcRaw, se, oe, ()) m Q (fun _ _ _ _ => False)

/-- Plain `∀` total-safety contract for `lk_tc_is_prop` over `Γ2` at clamped `(64, 128)`. -/
@[expose] def SfV2TcIsPropEntrySafe (Γ2 : Env)
    (rt pool envRaw stRaw hooks : BitVec 64)
    (ExtInv : DecodeSt → Bag → Mem 64 → Prop) : Prop :=
  ∃ S_ip : Spec [i64, i64] [i32], SpecMono S_ip ∧ Γ2.Has "lk_tc_is_prop" S_ip ∧
  ∀ (tcRaw ty mrd fl : BitVec 64) (safety : BitVec 32) (tcCap : Nat)
    (envData : LkDecodeEnvData) (td : LkDecodeTcStateData)
    (st : DecodeSt) (hBag rest : Bag) (F : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]),
    tcRaw ≠ 0#64 → 120 ≤ tcCap → lkDecodeModel.rawLive st tcRaw 120 tcCap →
    1 ≤ mrd.toNat ∧ mrd.toNat ≤ 64 → 1 ≤ fl.toNat ∧ fl.toNat ≤ 128 →
    td.envVer = lkTcEnvVerTag envRaw envData.ver →
    sfSafeEnvInv st envRaw envData → sfSafeTcInv st stRaw envRaw td →
    0 < rest ty → (∃ tyE : LkExpr, lkDecodeModel.den st ty (.expr tyE)) →
    (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag (bagAdd hBag rest))) ⋆
     sfTcMem tcRaw stRaw 1#64 0#64 pool safety 0#32 0#64 0#64 mrd fl
       0#32 0#32 0#64 0#64 0#64 hooks (128#64 * 1024#64 * 1024#64) ⋆
     lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
     td.mem st stRaw rt pool envRaw ⋆ envData.mem st envRaw ⋆ ExtInv st hBag ⋆ F) m →
    (∀ (r : BitVec 32) (st' : DecodeSt) (ex' hBag' : Bag) (td' : LkDecodeTcStateData)
       (lh' ln' lp' lps' rd' de1' de2' dnm' nms' : BitVec 64) (ds' er' err' pad' : BitVec 32)
       (m' : Mem 64),
      lkDecodeModel.rawLive st' tcRaw 120 tcCap →
      LkDecodePreservesReach st st' (bagAdd envData.bag rest) (fun _ => True) →
      sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' stRaw envRaw td' →
      (lkDecodeModel.inv rt st'
          (bagAdd (bagOfTcTmp lh' de1' de2' dnm')
            (bagAdd ex' (bagAdd td'.bag (bagAdd envData.bag (bagAdd hBag' rest))))) ⋆
       sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd fl err' pad' de1' de2' dnm' hooks nms' ⋆
       lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
       td'.mem st' stRaw rt pool envRaw ⋆ envData.mem st' envRaw ⋆ ExtInv st' hBag' ⋆ F) m' →
      Q (r, ()) m') →
    S_ip (tcRaw, ty, ()) m Q (fun _ _ _ _ => False)

/-- Plain `∀` total-safety contract for `lk_tc_is_def_eq` over `Γ2` at clamped `(64, 128)`. -/
@[expose] def SfV2TcIsDefEqEntrySafe (Γ2 : Env)
    (rt pool envRaw stRaw hooks : BitVec 64)
    (ExtInv : DecodeSt → Bag → Mem 64 → Prop) : Prop :=
  ∃ S_de : Spec [i64, i64, i64] [i32], SpecMono S_de ∧ Γ2.Has "lk_tc_is_def_eq" S_de ∧
  ∀ (tcRaw t s mrd fl : BitVec 64) (safety : BitVec 32) (tcCap : Nat)
    (envData : LkDecodeEnvData) (td : LkDecodeTcStateData)
    (st : DecodeSt) (hBag rest : Bag) (F : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]),
    tcRaw ≠ 0#64 → 120 ≤ tcCap → lkDecodeModel.rawLive st tcRaw 120 tcCap →
    1 ≤ mrd.toNat ∧ mrd.toNat ≤ 64 → 1 ≤ fl.toNat ∧ fl.toNat ≤ 128 →
    td.envVer = lkTcEnvVerTag envRaw envData.ver →
    sfSafeEnvInv st envRaw envData → sfSafeTcInv st stRaw envRaw td →
    0 < rest t → (∃ tE : LkExpr, lkDecodeModel.den st t (.expr tE)) →
    0 < rest s → (∃ sE : LkExpr, lkDecodeModel.den st s (.expr sE)) →
    (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag (bagAdd hBag rest))) ⋆
     sfTcMem tcRaw stRaw 1#64 0#64 pool safety 0#32 0#64 0#64 mrd fl
       0#32 0#32 0#64 0#64 0#64 hooks (128#64 * 1024#64 * 1024#64) ⋆
     lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
     td.mem st stRaw rt pool envRaw ⋆ envData.mem st envRaw ⋆ ExtInv st hBag ⋆ F) m →
    (∀ (r : BitVec 32) (st' : DecodeSt) (ex' hBag' : Bag) (td' : LkDecodeTcStateData)
       (lh' ln' lp' lps' rd' de1' de2' dnm' nms' : BitVec 64) (ds' er' err' pad' : BitVec 32)
       (m' : Mem 64),
      lkDecodeModel.rawLive st' tcRaw 120 tcCap →
      LkDecodePreservesReach st st' (bagAdd envData.bag rest) (fun _ => True) →
      sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' stRaw envRaw td' →
      (lkDecodeModel.inv rt st'
          (bagAdd (bagOfTcTmp lh' de1' de2' dnm')
            (bagAdd ex' (bagAdd td'.bag (bagAdd envData.bag (bagAdd hBag' rest))))) ⋆
       sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd fl err' pad' de1' de2' dnm' hooks nms' ⋆
       lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
       td'.mem st' stRaw rt pool envRaw ⋆ envData.mem st' envRaw ⋆ ExtInv st' hBag' ⋆ F) m' →
      Q (r, ()) m') →
    S_de (tcRaw, t, s, ()) m Q (fun _ _ _ _ => False)

/-! ## 4. Total Memory Safety of ALL `4` V2 TC Adapters -/

/-- **V2 TC Adapter 1/4 (`lk_sf_v2_ad_check`):** total memory safety (`XPost := False`, `0` leaks,
`LkDecodePreservesReach`, `sfSafeEnvInv` & `sfSafeTcInv` & `ExtInv` preservation) over
`sfV2AdTcEnv ro Ψ semL2 Γ₀`! -/
theorem lkSfV2AdCheck_total_safe (ro : RoState) (Ψ : CodeSpecEnv)
    (semL2 : Env → Env) (Γ₀ : Env)
    {rt pool envRaw stRaw ctxRaw hooks mrd fuel e lps outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {ExtInv : DecodeSt → Bag → Mem 64 → Prop} {st : DecodeSt} {hBag rest : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hClr : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_state_clear_caches" lkTcStateClearCachesExtSpec)
    (hMal : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "c0_mheap_malloc" c0MheapMallocSpec)
    (hInit : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_init" lkTcInitSpec)
    (hInc : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_inc" lkIncSpec)
    (hDest : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_destroy" lkTcDestroyExtSpec)
    (hFree : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "c0_mheap_free" c0MheapFreeSpec)
    (hChk : SfV2TcCheckEntrySafe (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀)
      rt pool envRaw stRaw hooks ExtInv)
    (hCtxNe : ctxRaw ≠ 0#64) (hEnv : sfSafeEnvInv st envRaw envData)
    (hTc : sfSafeTcInv st stRaw envRaw td)
    (hExtLocal : ∀ stA stB hB mE (KeepRaw : BitVec 64 → Prop), ExtInv stA hB mE →
      LkDecodePreservesReach stA stB (bagAdd envData.bag (bagAdd hB rest)) KeepRaw →
      (∀ q, q ∈ mE → KeepRaw q) → ExtInv stB hB mE)
    (hERoot : 0 < rest e) (hEDen : ∃ eE : LkExpr, lkDecodeModel.den st e (.expr eE))
    (hLpRoot : 0 < rest lps) (hLpDen : ∃ lpV : List LkName,
      lkDecodeModel.den st lps (.nameList lpV))
    (hm : (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag (bagAdd hBag rest))) ⋆
           sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
           td.mem st stRaw rt pool envRaw ⋆ envData.mem st envRaw ⋆ ExtInv st hBag ⋆
           (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr) ⋆ F) m)
    (hOut : ∀ (r : BitVec 64) (errOut : BitVec 32) (st' : DecodeSt) (ex' hBag' : Bag)
       (td' : LkDecodeTcStateData) (m' : Mem 64),
      LkDecodePreservesReach st st' (bagAdd envData.bag rest) (fun _ => True) →
      sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' stRaw envRaw td' →
      (r = 0#64 ∨ ∃ rE : LkExpr, lkDecodeModel.den st' r (.expr rE)) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if r = 0#64 then bagEmpty else bagSingle r)
            (bagAdd td'.bag (bagAdd envData.bag (bagAdd hBag' rest))))) ⋆
       sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
       td'.mem st' stRaw rt pool envRaw ⋆ envData.mem st' envRaw ⋆ ExtInv st' hBag' ⋆
       (if outErr = 0#64 then emp else cell (t := i32) outErr errOut) ⋆ F) m' →
      Q (r, ()) m') :
    sfV2AdTcEnv ro Ψ semL2 Γ₀ "lk_sf_v2_ad_check"
      [i64, i64, i32, i64, i64, i64] [i64] (ctxRaw, envRaw, safety, e, lps, outErr, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨S_chk, hCkM, hCkHas, hCkSafe⟩ := hChk
  apply sfV2AdTcEnv_has_ad_check ro Ψ semL2 Γ₀ lkTcStateClearCachesExtSpec_mono
    c0MheapMallocSpec_mono_d2 adTop_tcInitSpec_mono lkTcDestroyExtSpec_mono
    c0MheapFreeSpec_mono_d2 hCkM hClr hMal hInit hInc hDest hFree hCkHas
  dsimp only [lkSfAdExprCbSpec]
  refine sfV2AllocTc_total_safe (F := (if outErr = 0#64 then emp else cell (t :=
    i32) outErr oldErr) ⋆ F)
    hCtxNe hEnv hTc (fun stA stB mE hE hpr => hExtLocal stA stB hBag mE _ hE hpr fun _ _ => trivial)
    (by fperm hm)
    (fun st1 ex1 td1 m1 hpr1 hEnv1 hTc1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact adTop_writeOptU32_step (err := fun _ => 15#32) (by fperm hm1) fun m2 hm2 =>
        hOut 0#64 15#32 st1 ex1 hBag td1 m2
          (hpr1.mono (fun q hq => by
            rcases adTop_bagAdd_pos_elim hq with h | h
            · exact bagAdd_pos_left h
            · exact bagAdd_pos_right (bagAdd_pos_right h)) fun _ _ => trivial)
          hEnv1 hTc1 (Or.inl rfl) (by rw [ite_eq_left rfl, bagAdd_empty_left]; fperm hm2))
    fun tcRaw tcCap st1 ex1 td1 m1 htc0 hge120 hlive1 hfresh0 hpr1 hVer1 hEnv1 hTc1 hmrdB hflB hm1
      => ?_
  dsimp only; rw [ite_eq_right htc0]
  have hEDen1 : ∃ eE, lkDecodeModel.den st1 e (.expr eE) :=
    let ⟨eE, h⟩ := hEDen
    ⟨eE, hpr1.1.1 e _ (bagAdd_pos_right (bagAdd_pos_right hERoot)) h⟩
  have hLpDen1 : ∃ lpV, lkDecodeModel.den st1 lps (.nameList lpV) :=
    let ⟨lpV, h⟩ := hLpDen
    ⟨lpV, hpr1.1.1 lps _ (bagAdd_pos_right (bagAdd_pos_right hLpRoot)) h⟩
  have hm1R : (lkDecodeModel.inv rt st1
        (bagAdd td1.bag (bagAdd envData.bag (bagAdd hBag (bagAdd ex1 rest)))) ⋆
      sfTcMem tcRaw stRaw 1#64 0#64 pool safety 0#32 0#64 0#64
        (lkSfV2ClampMrd mrd) (lkSfV2ClampFuel fuel)
        0#32 0#32 0#64 0#64 0#64 hooks (128#64 * 1024#64 * 1024#64) ⋆
      lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
      td1.mem st1 stRaw rt pool envRaw ⋆ envData.mem st1 envRaw ⋆ ExtInv st1 hBag ⋆
      (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
       (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr) ⋆ F)) m1 := by
    have hbg : bagAdd ex1 (bagAdd td1.bag (bagAdd envData.bag (bagAdd hBag rest))) =
        bagAdd td1.bag (bagAdd envData.bag (bagAdd hBag (bagAdd ex1 rest))) := by
      funext q; simp only [bagAdd]; omega
    rw [← hbg]; fperm hm1
  refine hCkSafe tcRaw e lps (lkSfV2ClampMrd mrd) (lkSfV2ClampFuel fuel) safety tcCap envData td1
    st1 hBag (bagAdd ex1 rest) _ m1 _ htc0 hge120 hlive1 hmrdB hflB hVer1 hEnv1 hTc1
    (bagAdd_pos_right hERoot) hEDen1 (bagAdd_pos_right hLpRoot) hLpDen1 hm1R
    fun r st2 ex2 hBag2 td2 lh2 ln2 lp2 lps2 rd2 de12 de22 dnm2 nms2 ds2 er2 err2 pad2 m2
      hlive2 hpr2 hEnv2 hTc2 hrDen2 hm2 => ?_
  refine ⟨err2, _, by unfold sfTcMem sfKernelDiagMem at hm2; fperm hm2, ?_⟩
  let errOut : BitVec 32 :=
    if r = 0#64 ∧ lkSfTcErrToAdErr err2 = 0#32 then 13#32 else lkSfTcErrToAdErr err2
  refine adTop_writeOptU32_step (err := fun _ => errOut) (by fperm hm2) fun m3 hm3 => ?_
  let extra := bagAdd ex2 (bagAdd (if r = 0#64 then bagEmpty else bagSingle r) ex1)
  have hm3Rearr : (lkDecodeModel.inv rt st2 (bagAdd (bagOfTcTmp lh2 de12 de22 dnm2)
        (bagAdd td2.bag (bagAdd envData.bag (bagAdd extra (bagAdd hBag2 rest))))) ⋆
      sfTcMem tcRaw stRaw lh2 ln2 lp2 ds2 er2 lps2 rd2 (lkSfV2ClampMrd mrd) (lkSfV2ClampFuel fuel)
        err2 pad2 de12 de22 dnm2 hooks nms2 ⋆
      lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
      td2.mem st2 stRaw rt pool envRaw ⋆ envData.mem st2 envRaw ⋆ ExtInv st2 hBag2 ⋆
      (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
       (if outErr = 0#64 then emp else cell (t := i32) outErr errOut) ⋆ F)) m3 := by
    have hbg : bagAdd (bagOfTcTmp lh2 de12 de22 dnm2)
        (bagAdd ex2 (bagAdd (if r = 0#64 then bagEmpty else bagSingle r)
          (bagAdd td2.bag (bagAdd envData.bag (bagAdd hBag2 (bagAdd ex1 rest)))))) =
        bagAdd (bagOfTcTmp lh2 de12 de22 dnm2)
          (bagAdd td2.bag (bagAdd envData.bag (bagAdd extra (bagAdd hBag2 rest)))) := by
      dsimp only [extra]; funext q; simp only [bagAdd]; omega
    rw [← hbg]; fperm hm3
  refine adTop_freeTc_ext htc0 hge120 hlive2 hEnv2 hTc2 hExtLocal hm3Rearr
    fun st3 ex3 m4 hpr3 hEnv3 hTc3 hm4 => ?_
  have hpr3R : LkDecodePreservesReach st2 st3 (bagAdd envData.bag rest) (fun q => q ≠ tcRaw) :=
    hpr3.mono (fun q hq => by
      rcases adTop_bagAdd_pos_elim hq with h | h
      · exact bagAdd_pos_right (bagAdd_pos_left h)
      · exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right h))))
      (fun _ h => h)
  have hpr12 : LkDecodePreservesReach st st2 (bagAdd envData.bag rest) (fun _ => True) :=
    (hpr1.mono (fun q hq => by
      rcases adTop_bagAdd_pos_elim hq with h | h
      · exact bagAdd_pos_left h
      · exact bagAdd_pos_right (bagAdd_pos_right h)) fun _ _ => trivial).trans
      (hpr2.mono (fun q hq => by
        rcases adTop_bagAdd_pos_elim hq with h | h
        · exact bagAdd_pos_left h
        · exact bagAdd_pos_right (bagAdd_pos_right h)) fun _ _ => trivial)
  have hpr123 : LkDecodePreservesReach st st3 (bagAdd envData.bag rest) (fun _ => True) :=
    adTop_trans_free_fresh hfresh0 hpr12 hpr3R
  have hrDen3 : r = 0#64 ∨ ∃ rE : LkExpr, lkDecodeModel.den st3 r (.expr rE) := by
    rcases hrDen2 with rfl | ⟨rE, hrE⟩
    · exact Or.inl rfl
    · by_cases hr0 : r = 0#64
      · exact Or.inl hr0
      · refine Or.inr ⟨rE, hpr3.1.1 r _ ?_ hrE⟩
        dsimp only [extra]; rw [ite_eq_right hr0]
        exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left (bagAdd_pos_right
          (bagAdd_pos_left (bagSingle_pos r)))))
  have hbgOut : bagAdd ex3 (bagAdd td2.bag (bagAdd envData.bag (bagAdd extra (bagAdd hBag2 rest))))
    =
      bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) (bagAdd (if r = 0#64 then bagEmpty else bagSingle r)
        (bagAdd td2.bag (bagAdd envData.bag (bagAdd hBag2 rest)))) := by
    dsimp only [extra]; funext q; simp only [bagAdd]; omega
  rw [hbgOut] at hm4
  exact hOut r errOut st3 (bagAdd ex3 (bagAdd ex2 ex1)) hBag2 td2 m4 hpr123 hEnv3 hTc3 hrDen3
    (by fperm hm4)

/-- **V2 TC Adapter 2/4 (`lk_sf_v2_ad_ensure_sort`):** total memory safety (`XPost := False`,
`0` leaks, `LkDecodePreservesReach`, `sfSafeEnvInv` & `sfSafeTcInv` & `ExtInv` preservation) over
`sfV2AdTcEnv ro Ψ semL2 Γ₀`! -/
theorem lkSfV2AdEnsureSort_total_safe (ro : RoState) (Ψ : CodeSpecEnv)
    (semL2 : Env → Env) (Γ₀ : Env)
    {rt pool envRaw stRaw ctxRaw hooks mrd fuel se oe outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {ExtInv : DecodeSt → Bag → Mem 64 → Prop} {st : DecodeSt} {hBag rest : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hClr : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_state_clear_caches" lkTcStateClearCachesExtSpec)
    (hMal : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "c0_mheap_malloc" c0MheapMallocSpec)
    (hInit : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_init" lkTcInitSpec)
    (hInc : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_inc" lkIncSpec)
    (hDest : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_destroy" lkTcDestroyExtSpec)
    (hFree : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "c0_mheap_free" c0MheapFreeSpec)
    (hEs : SfV2TcEnsureSortEntrySafe (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀)
      rt pool envRaw stRaw hooks ExtInv)
    (hCtxNe : ctxRaw ≠ 0#64) (hEnv : sfSafeEnvInv st envRaw envData)
    (hTc : sfSafeTcInv st stRaw envRaw td)
    (hExtLocal : ∀ stA stB hB mE (KeepRaw : BitVec 64 → Prop), ExtInv stA hB mE →
      LkDecodePreservesReach stA stB (bagAdd envData.bag (bagAdd hB rest)) KeepRaw →
      (∀ q, q ∈ mE → KeepRaw q) → ExtInv stB hB mE)
    (hSeRoot : 0 < rest se) (hSeDen : ∃ seE : LkExpr, lkDecodeModel.den st se (.expr seE))
    (hOeRoot : 0 < rest oe) (hOeDen : ∃ oeE : LkExpr, lkDecodeModel.den st oe (.expr oeE))
    (hm : (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag (bagAdd hBag rest))) ⋆
           sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
           td.mem st stRaw rt pool envRaw ⋆ envData.mem st envRaw ⋆ ExtInv st hBag ⋆
           (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr) ⋆ F) m)
    (hOut : ∀ (r : BitVec 64) (errOut : BitVec 32) (st' : DecodeSt) (ex' hBag' : Bag)
       (td' : LkDecodeTcStateData) (m' : Mem 64),
      LkDecodePreservesReach st st' (bagAdd envData.bag rest) (fun _ => True) →
      sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' stRaw envRaw td' →
      (r = 0#64 ∨ ∃ rE : LkExpr, lkDecodeModel.den st' r (.expr rE)) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if r = 0#64 then bagEmpty else bagSingle r)
            (bagAdd td'.bag (bagAdd envData.bag (bagAdd hBag' rest))))) ⋆
       sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
       td'.mem st' stRaw rt pool envRaw ⋆ envData.mem st' envRaw ⋆ ExtInv st' hBag' ⋆
       (if outErr = 0#64 then emp else cell (t := i32) outErr errOut) ⋆ F) m' →
      Q (r, ()) m') :
    sfV2AdTcEnv ro Ψ semL2 Γ₀ "lk_sf_v2_ad_ensure_sort"
      [i64, i64, i32, i64, i64, i64] [i64] (ctxRaw, envRaw, safety, se, oe, outErr, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨S_es, hEsM, hEsHas, hEsSafe⟩ := hEs
  apply sfV2AdTcEnv_has_ad_ensure_sort ro Ψ semL2 Γ₀ lkTcStateClearCachesExtSpec_mono
    c0MheapMallocSpec_mono_d2 adTop_tcInitSpec_mono lkTcDestroyExtSpec_mono
    c0MheapFreeSpec_mono_d2 hEsM hClr hMal hInit hInc hDest hFree hEsHas
  dsimp only [lkSfAdExprCbSpec]
  refine sfV2AllocTc_total_safe (F := (if outErr = 0#64 then emp else cell (t :=
    i32) outErr oldErr) ⋆ F)
    hCtxNe hEnv hTc (fun stA stB mE hE hpr => hExtLocal stA stB hBag mE _ hE hpr fun _ _ => trivial)
    (by fperm hm)
    (fun st1 ex1 td1 m1 hpr1 hEnv1 hTc1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact adTop_writeOptU32_step (err := fun _ => 15#32) (by fperm hm1) fun m2 hm2 =>
        hOut 0#64 15#32 st1 ex1 hBag td1 m2
          (hpr1.mono (fun q hq => by
            rcases adTop_bagAdd_pos_elim hq with h | h
            · exact bagAdd_pos_left h
            · exact bagAdd_pos_right (bagAdd_pos_right h)) fun _ _ => trivial)
          hEnv1 hTc1 (Or.inl rfl) (by rw [ite_eq_left rfl, bagAdd_empty_left]; fperm hm2))
    fun tcRaw tcCap st1 ex1 td1 m1 htc0 hge120 hlive1 hfresh0 hpr1 hVer1 hEnv1 hTc1 hmrdB hflB hm1
      => ?_
  dsimp only; rw [ite_eq_right htc0]
  have hSeDen1 : ∃ seE, lkDecodeModel.den st1 se (.expr seE) :=
    let ⟨seE, h⟩ := hSeDen
    ⟨seE, hpr1.1.1 se _ (bagAdd_pos_right (bagAdd_pos_right hSeRoot)) h⟩
  have hOeDen1 : ∃ oeE, lkDecodeModel.den st1 oe (.expr oeE) :=
    let ⟨oeE, h⟩ := hOeDen
    ⟨oeE, hpr1.1.1 oe _ (bagAdd_pos_right (bagAdd_pos_right hOeRoot)) h⟩
  have hm1R : (lkDecodeModel.inv rt st1
        (bagAdd td1.bag (bagAdd envData.bag (bagAdd hBag (bagAdd ex1 rest)))) ⋆
      sfTcMem tcRaw stRaw 1#64 0#64 pool safety 0#32 0#64 0#64
        (lkSfV2ClampMrd mrd) (lkSfV2ClampFuel fuel)
        0#32 0#32 0#64 0#64 0#64 hooks (128#64 * 1024#64 * 1024#64) ⋆
      lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
      td1.mem st1 stRaw rt pool envRaw ⋆ envData.mem st1 envRaw ⋆ ExtInv st1 hBag ⋆
      (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
       (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr) ⋆ F)) m1 := by
    have hbg : bagAdd ex1 (bagAdd td1.bag (bagAdd envData.bag (bagAdd hBag rest))) =
        bagAdd td1.bag (bagAdd envData.bag (bagAdd hBag (bagAdd ex1 rest))) := by
      funext q; simp only [bagAdd]; omega
    rw [← hbg]; fperm hm1
  refine hEsSafe tcRaw se oe (lkSfV2ClampMrd mrd) (lkSfV2ClampFuel fuel) safety tcCap envData td1
    st1 hBag (bagAdd ex1 rest) _ m1 _ htc0 hge120 hlive1 hmrdB hflB hVer1 hEnv1 hTc1
    (bagAdd_pos_right hSeRoot) hSeDen1 (bagAdd_pos_right hOeRoot) hOeDen1 hm1R
    fun r st2 ex2 hBag2 td2 lh2 ln2 lp2 lps2 rd2 de12 de22 dnm2 nms2 ds2 er2 err2 pad2 m2
      hlive2 hpr2 hEnv2 hTc2 hrDen2 hm2 => ?_
  refine ⟨err2, _, by unfold sfTcMem sfKernelDiagMem at hm2; fperm hm2, ?_⟩
  let errOut : BitVec 32 :=
    if r = 0#64 ∧ lkSfTcErrToAdErr err2 = 0#32 then 7#32 else lkSfTcErrToAdErr err2
  refine adTop_writeOptU32_step (err := fun _ => errOut) (by fperm hm2) fun m3 hm3 => ?_
  let extra := bagAdd ex2 (bagAdd (if r = 0#64 then bagEmpty else bagSingle r) ex1)
  have hm3Rearr : (lkDecodeModel.inv rt st2 (bagAdd (bagOfTcTmp lh2 de12 de22 dnm2)
        (bagAdd td2.bag (bagAdd envData.bag (bagAdd extra (bagAdd hBag2 rest))))) ⋆
      sfTcMem tcRaw stRaw lh2 ln2 lp2 ds2 er2 lps2 rd2 (lkSfV2ClampMrd mrd) (lkSfV2ClampFuel fuel)
        err2 pad2 de12 de22 dnm2 hooks nms2 ⋆
      lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
      td2.mem st2 stRaw rt pool envRaw ⋆ envData.mem st2 envRaw ⋆ ExtInv st2 hBag2 ⋆
      (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
       (if outErr = 0#64 then emp else cell (t := i32) outErr errOut) ⋆ F)) m3 := by
    have hbg : bagAdd (bagOfTcTmp lh2 de12 de22 dnm2)
        (bagAdd ex2 (bagAdd (if r = 0#64 then bagEmpty else bagSingle r)
          (bagAdd td2.bag (bagAdd envData.bag (bagAdd hBag2 (bagAdd ex1 rest)))))) =
        bagAdd (bagOfTcTmp lh2 de12 de22 dnm2)
          (bagAdd td2.bag (bagAdd envData.bag (bagAdd extra (bagAdd hBag2 rest)))) := by
      dsimp only [extra]; funext q; simp only [bagAdd]; omega
    rw [← hbg]; fperm hm3
  refine adTop_freeTc_ext htc0 hge120 hlive2 hEnv2 hTc2 hExtLocal hm3Rearr
    fun st3 ex3 m4 hpr3 hEnv3 hTc3 hm4 => ?_
  have hpr3R : LkDecodePreservesReach st2 st3 (bagAdd envData.bag rest) (fun q => q ≠ tcRaw) :=
    hpr3.mono (fun q hq => by
      rcases adTop_bagAdd_pos_elim hq with h | h
      · exact bagAdd_pos_right (bagAdd_pos_left h)
      · exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right h))))
      (fun _ h => h)
  have hpr123 : LkDecodePreservesReach st st3 (bagAdd envData.bag rest) (fun _ => True) :=
    adTop_trans_free_fresh hfresh0
      ((hpr1.mono (fun q hq => by
        rcases adTop_bagAdd_pos_elim hq with h | h
        · exact bagAdd_pos_left h
        · exact bagAdd_pos_right (bagAdd_pos_right h)) fun _ _ => trivial).trans
        (hpr2.mono (fun q hq => by
          rcases adTop_bagAdd_pos_elim hq with h | h
          · exact bagAdd_pos_left h
          · exact bagAdd_pos_right (bagAdd_pos_right h)) fun _ _ => trivial))
      hpr3R
  have hrDen3 : r = 0#64 ∨ ∃ rE : LkExpr, lkDecodeModel.den st3 r (.expr rE) := by
    rcases hrDen2 with rfl | ⟨rE, hrE⟩
    · exact Or.inl rfl
    · by_cases hr0 : r = 0#64
      · exact Or.inl hr0
      · refine Or.inr ⟨rE, hpr3.1.1 r _ ?_ hrE⟩
        dsimp only [extra]; rw [ite_eq_right hr0]
        exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left (bagAdd_pos_right
          (bagAdd_pos_left (bagSingle_pos r)))))
  have hbgOut : bagAdd ex3 (bagAdd td2.bag (bagAdd envData.bag (bagAdd extra (bagAdd hBag2 rest))))
    =
      bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) (bagAdd (if r = 0#64 then bagEmpty else bagSingle r)
        (bagAdd td2.bag (bagAdd envData.bag (bagAdd hBag2 rest)))) := by
    dsimp only [extra]; funext q; simp only [bagAdd]; omega
  rw [hbgOut] at hm4
  exact hOut r errOut st3 (bagAdd ex3 (bagAdd ex2 ex1)) hBag2 td2 m4 hpr123 hEnv3 hTc3 hrDen3
    (by fperm hm4)

/-- **V2 TC Adapter 3/4 (`lk_sf_v2_ad_is_prop`):** total memory safety (`XPost := False`,
`0` leaks, `LkDecodePreservesReach`, `sfSafeEnvInv` & `sfSafeTcInv` & `ExtInv` preservation) over
`sfV2AdTcEnv ro Ψ semL2 Γ₀`! -/
theorem lkSfV2AdIsProp_total_safe (ro : RoState) (Ψ : CodeSpecEnv)
    (semL2 : Env → Env) (Γ₀ : Env)
    {rt pool envRaw stRaw ctxRaw hooks mrd fuel ty outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {ExtInv : DecodeSt → Bag → Mem 64 → Prop} {st : DecodeSt} {hBag rest : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hClr : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_state_clear_caches" lkTcStateClearCachesExtSpec)
    (hMal : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "c0_mheap_malloc" c0MheapMallocSpec)
    (hInit : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_init" lkTcInitSpec)
    (hInc : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_inc" lkIncSpec)
    (hDest : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_destroy" lkTcDestroyExtSpec)
    (hFree : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "c0_mheap_free" c0MheapFreeSpec)
    (hIp : SfV2TcIsPropEntrySafe (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀)
      rt pool envRaw stRaw hooks ExtInv)
    (hCtxNe : ctxRaw ≠ 0#64) (hEnv : sfSafeEnvInv st envRaw envData)
    (hTc : sfSafeTcInv st stRaw envRaw td)
    (hExtLocal : ∀ stA stB hB mE (KeepRaw : BitVec 64 → Prop), ExtInv stA hB mE →
      LkDecodePreservesReach stA stB (bagAdd envData.bag (bagAdd hB rest)) KeepRaw →
      (∀ q, q ∈ mE → KeepRaw q) → ExtInv stB hB mE)
    (hTyRoot : 0 < rest ty) (hTyDen : ∃ tyE : LkExpr, lkDecodeModel.den st ty (.expr tyE))
    (hm : (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag (bagAdd hBag rest))) ⋆
           sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
           td.mem st stRaw rt pool envRaw ⋆ envData.mem st envRaw ⋆ ExtInv st hBag ⋆
           (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr) ⋆ F) m)
    (hOut : ∀ (ret errOut : BitVec 32) (st' : DecodeSt) (ex' hBag' : Bag)
       (td' : LkDecodeTcStateData) (m' : Mem 64),
      (ret = 0#32 ∨ ret = 1#32) →
      LkDecodePreservesReach st st' (bagAdd envData.bag rest) (fun _ => True) →
      sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' stRaw envRaw td' →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd td'.bag (bagAdd envData.bag (bagAdd hBag' rest)))) ⋆
       sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
       td'.mem st' stRaw rt pool envRaw ⋆ envData.mem st' envRaw ⋆ ExtInv st' hBag' ⋆
       (if outErr = 0#64 then emp else cell (t := i32) outErr errOut) ⋆ F) m' →
      Q (ret, ()) m') :
    sfV2AdTcEnv ro Ψ semL2 Γ₀ "lk_sf_v2_ad_is_prop"
      [i64, i64, i32, i64, i64] [i32] (ctxRaw, envRaw, safety, ty, outErr, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨S_ip, hIpM, hIpHas, hIpSafe⟩ := hIp
  apply sfV2AdTcEnv_has_ad_is_prop ro Ψ semL2 Γ₀ lkTcStateClearCachesExtSpec_mono
    c0MheapMallocSpec_mono_d2 adTop_tcInitSpec_mono lkTcDestroyExtSpec_mono
    c0MheapFreeSpec_mono_d2 hIpM hClr hMal hInit hInc hDest hFree hIpHas
  dsimp only [lkSfAdIsPropSpec]
  refine sfV2AllocTc_total_safe (F := (if outErr = 0#64 then emp else cell (t :=
    i32) outErr oldErr) ⋆ F)
    hCtxNe hEnv hTc (fun stA stB mE hE hpr => hExtLocal stA stB hBag mE _ hE hpr fun _ _ => trivial)
    (by fperm hm)
    (fun st1 ex1 td1 m1 hpr1 hEnv1 hTc1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact adTop_writeOptU32_step (err := fun _ => 15#32) (by fperm hm1) fun m2 hm2 =>
        hOut 0#32 15#32 st1 ex1 hBag td1 m2 (Or.inl rfl)
          (hpr1.mono (fun q hq => by
            rcases adTop_bagAdd_pos_elim hq with h | h
            · exact bagAdd_pos_left h
            · exact bagAdd_pos_right (bagAdd_pos_right h)) fun _ _ => trivial)
          hEnv1 hTc1 (by fperm hm2))
    fun tcRaw tcCap st1 ex1 td1 m1 htc0 hge120 hlive1 hfresh0 hpr1 hVer1 hEnv1 hTc1 hmrdB hflB hm1
      => ?_
  dsimp only; rw [ite_eq_right htc0]
  have hTyDen1 : ∃ tyE, lkDecodeModel.den st1 ty (.expr tyE) :=
    let ⟨tyE, h⟩ := hTyDen
    ⟨tyE, hpr1.1.1 ty _ (bagAdd_pos_right (bagAdd_pos_right hTyRoot)) h⟩
  have hm1R : (lkDecodeModel.inv rt st1
        (bagAdd td1.bag (bagAdd envData.bag (bagAdd hBag (bagAdd ex1 rest)))) ⋆
      sfTcMem tcRaw stRaw 1#64 0#64 pool safety 0#32 0#64 0#64
        (lkSfV2ClampMrd mrd) (lkSfV2ClampFuel fuel)
        0#32 0#32 0#64 0#64 0#64 hooks (128#64 * 1024#64 * 1024#64) ⋆
      lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
      td1.mem st1 stRaw rt pool envRaw ⋆ envData.mem st1 envRaw ⋆ ExtInv st1 hBag ⋆
      (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
       (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr) ⋆ F)) m1 := by
    have hbg : bagAdd ex1 (bagAdd td1.bag (bagAdd envData.bag (bagAdd hBag rest))) =
        bagAdd td1.bag (bagAdd envData.bag (bagAdd hBag (bagAdd ex1 rest))) := by
      funext q; simp only [bagAdd]; omega
    rw [← hbg]; fperm hm1
  refine hIpSafe tcRaw ty (lkSfV2ClampMrd mrd) (lkSfV2ClampFuel fuel) safety tcCap envData td1
    st1 hBag (bagAdd ex1 rest) _ m1 _ htc0 hge120 hlive1 hmrdB hflB hVer1 hEnv1 hTc1
    (bagAdd_pos_right hTyRoot) hTyDen1 hm1R
    fun r st2 ex2 hBag2 td2 lh2 ln2 lp2 lps2 rd2 de12 de22 dnm2 nms2 ds2 er2 err2 pad2 m2
      hlive2 hpr2 hEnv2 hTc2 hm2 => ?_
  have hFinish : ∀ (retVal errOut : BitVec 32) (m3 : Mem 64),
      (retVal = 0#32 ∨ retVal = 1#32) →
      (lkDecodeModel.inv rt st2 (bagAdd (bagOfTcTmp lh2 de12 de22 dnm2)
          (bagAdd ex2 (bagAdd td2.bag (bagAdd envData.bag (bagAdd hBag2 (bagAdd ex1 rest)))))) ⋆
       sfTcMem tcRaw stRaw lh2 ln2 lp2 ds2 er2 lps2 rd2 (lkSfV2ClampMrd mrd) (lkSfV2ClampFuel fuel)
         err2 pad2 de12 de22 dnm2 hooks nms2 ⋆
       lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
       td2.mem st2 stRaw rt pool envRaw ⋆ envData.mem st2 envRaw ⋆ ExtInv st2 hBag2 ⋆
       sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
       (if outErr = 0#64 then emp else cell (t := i32) outErr errOut) ⋆ F) m3 →
      lkCps (lkSfFreeTcSpec lkTcDestroyExtSpec c0MheapFreeSpec) (tcRaw, ())
        (fun () m4 => Q (retVal, ()) m4) m3 := by
    intro retVal errOut m3 hRetB hm3
    let extra := bagAdd ex2 ex1
    have hm3R : (lkDecodeModel.inv rt st2 (bagAdd (bagOfTcTmp lh2 de12 de22 dnm2)
          (bagAdd td2.bag (bagAdd envData.bag (bagAdd extra (bagAdd hBag2 rest))))) ⋆
        sfTcMem tcRaw stRaw lh2 ln2 lp2 ds2 er2 lps2 rd2 (lkSfV2ClampMrd mrd) (lkSfV2ClampFuel fuel)
          err2 pad2 de12 de22 dnm2 hooks nms2 ⋆
        lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
        td2.mem st2 stRaw rt pool envRaw ⋆ envData.mem st2 envRaw ⋆ ExtInv st2 hBag2 ⋆
        (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
         (if outErr = 0#64 then emp else cell (t := i32) outErr errOut) ⋆ F)) m3 := by
      have hbg : bagAdd (bagOfTcTmp lh2 de12 de22 dnm2)
          (bagAdd ex2 (bagAdd td2.bag (bagAdd envData.bag (bagAdd hBag2 (bagAdd ex1 rest))))) =
          bagAdd (bagOfTcTmp lh2 de12 de22 dnm2)
            (bagAdd td2.bag (bagAdd envData.bag (bagAdd extra (bagAdd hBag2 rest)))) := by
        dsimp only [extra]; funext q; simp only [bagAdd]; omega
      rw [← hbg]; fperm hm3
    refine adTop_freeTc_ext htc0 hge120 hlive2 hEnv2 hTc2 hExtLocal hm3R
      fun st3 ex3 m4 hpr3 hEnv3 hTc3 hm4 => ?_
    have hpr3R : LkDecodePreservesReach st2 st3 (bagAdd envData.bag rest) (fun q => q ≠ tcRaw) :=
      hpr3.mono (fun q hq => by
        rcases adTop_bagAdd_pos_elim hq with h | h
        · exact bagAdd_pos_right (bagAdd_pos_left h)
        · exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right h))))
        (fun _ h => h)
    have hpr123 : LkDecodePreservesReach st st3 (bagAdd envData.bag rest) (fun _ => True) :=
      adTop_trans_free_fresh hfresh0
        ((hpr1.mono (fun q hq => by
          rcases adTop_bagAdd_pos_elim hq with h | h
          · exact bagAdd_pos_left h
          · exact bagAdd_pos_right (bagAdd_pos_right h)) fun _ _ => trivial).trans
          (hpr2.mono (fun q hq => by
            rcases adTop_bagAdd_pos_elim hq with h | h
            · exact bagAdd_pos_left h
            · exact bagAdd_pos_right (bagAdd_pos_right h)) fun _ _ => trivial))
        hpr3R
    have hbgOut : bagAdd ex3 (bagAdd td2.bag (bagAdd envData.bag (bagAdd extra (bagAdd hBag2
      rest)))) =
        bagAdd (bagAdd ex3 (bagAdd ex2 ex1))
          (bagAdd td2.bag (bagAdd envData.bag (bagAdd hBag2 rest))) := by
      dsimp only [extra]; funext q; simp only [bagAdd]; omega
    rw [hbgOut] at hm4
    exact hOut retVal errOut st3 (bagAdd ex3 (bagAdd ex2 ex1)) hBag2 td2 m4 hRetB hpr123 hEnv3 hTc3
      (by fperm hm4)
  by_cases hr2 : r = 2#32
  · rw [ite_eq_left hr2]
    refine ⟨err2, _, by unfold sfTcMem sfKernelDiagMem at hm2; fperm hm2, ?_⟩
    let errOut := if lkSfTcErrToAdErr err2 = 0#32 then 13#32 else lkSfTcErrToAdErr err2
    exact adTop_writeOptU32_step (err := fun _ => errOut) (by fperm hm2) fun m3 hm3 =>
      hFinish 0#32 errOut m3 (Or.inl rfl) (by fperm hm3)
  · rw [ite_eq_right hr2]
    exact adTop_writeOptU32_step (err := fun _ => 0#32) (by fperm hm2) fun m3 hm3 =>
      hFinish (if r = 1#32 then 1#32 else 0#32) 0#32 m3
        (by by_cases hr1 : r = 1#32 <;> simp [hr1]) (by fperm hm3)

/-- **V2 TC Adapter 4/4 (`lk_sf_v2_ad_is_def_eq`):** total memory safety (`XPost := False`,
`0` leaks, `LkDecodePreservesReach`, `sfSafeEnvInv` & `sfSafeTcInv` & `ExtInv` preservation) over
`sfV2AdTcEnv ro Ψ semL2 Γ₀`! -/
theorem lkSfV2AdIsDefEq_total_safe (ro : RoState) (Ψ : CodeSpecEnv)
    (semL2 : Env → Env) (Γ₀ : Env)
    {rt pool envRaw stRaw ctxRaw hooks mrd fuel t s outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {ExtInv : DecodeSt → Bag → Mem 64 → Prop} {st : DecodeSt} {hBag rest : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hClr : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_state_clear_caches" lkTcStateClearCachesExtSpec)
    (hMal : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "c0_mheap_malloc" c0MheapMallocSpec)
    (hInit : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_init" lkTcInitSpec)
    (hInc : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_inc" lkIncSpec)
    (hDest : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "lk_tc_destroy" lkTcDestroyExtSpec)
    (hFree : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has
      "c0_mheap_free" c0MheapFreeSpec)
    (hDe : SfV2TcIsDefEqEntrySafe (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀)
      rt pool envRaw stRaw hooks ExtInv)
    (hCtxNe : ctxRaw ≠ 0#64) (hEnv : sfSafeEnvInv st envRaw envData)
    (hTc : sfSafeTcInv st stRaw envRaw td)
    (hExtLocal : ∀ stA stB hB mE (KeepRaw : BitVec 64 → Prop), ExtInv stA hB mE →
      LkDecodePreservesReach stA stB (bagAdd envData.bag (bagAdd hB rest)) KeepRaw →
      (∀ q, q ∈ mE → KeepRaw q) → ExtInv stB hB mE)
    (hTRoot : 0 < rest t) (hTDen : ∃ tE : LkExpr, lkDecodeModel.den st t (.expr tE))
    (hSRoot : 0 < rest s) (hSDen : ∃ sE : LkExpr, lkDecodeModel.den st s (.expr sE))
    (hm : (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag (bagAdd hBag rest))) ⋆
           sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
           td.mem st stRaw rt pool envRaw ⋆ envData.mem st envRaw ⋆ ExtInv st hBag ⋆
           (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr) ⋆ F) m)
    (hOut : ∀ (ret errOut : BitVec 32) (st' : DecodeSt) (ex' hBag' : Bag)
       (td' : LkDecodeTcStateData) (m' : Mem 64),
      (ret = 0#32 ∨ ret = 1#32) →
      LkDecodePreservesReach st st' (bagAdd envData.bag rest) (fun _ => True) →
      sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' stRaw envRaw td' →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd td'.bag (bagAdd envData.bag (bagAdd hBag' rest)))) ⋆
       sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
       td'.mem st' stRaw rt pool envRaw ⋆ envData.mem st' envRaw ⋆ ExtInv st' hBag' ⋆
       (if outErr = 0#64 then emp else cell (t := i32) outErr errOut) ⋆ F) m' →
      Q (ret, ()) m') :
    sfV2AdTcEnv ro Ψ semL2 Γ₀ "lk_sf_v2_ad_is_def_eq"
      [i64, i64, i32, i64, i64, i64] [i32] (ctxRaw, envRaw, safety, t, s, outErr, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨S_de, hDeM, hDeHas, hDeSafe⟩ := hDe
  apply sfV2AdTcEnv_has_ad_is_def_eq ro Ψ semL2 Γ₀ lkTcStateClearCachesExtSpec_mono
    c0MheapMallocSpec_mono_d2 adTop_tcInitSpec_mono lkTcDestroyExtSpec_mono
    c0MheapFreeSpec_mono_d2 hDeM hClr hMal hInit hInc hDest hFree hDeHas
  dsimp only [lkSfAdIsDefEqSpec]
  refine sfV2AllocTc_total_safe (F := (if outErr = 0#64 then emp else cell (t :=
    i32) outErr oldErr) ⋆ F)
    hCtxNe hEnv hTc (fun stA stB mE hE hpr => hExtLocal stA stB hBag mE _ hE hpr fun _ _ => trivial)
    (by fperm hm)
    (fun st1 ex1 td1 m1 hpr1 hEnv1 hTc1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact adTop_writeOptU32_step (err := fun _ => 15#32) (by fperm hm1) fun m2 hm2 =>
        hOut 0#32 15#32 st1 ex1 hBag td1 m2 (Or.inl rfl)
          (hpr1.mono (fun q hq => by
            rcases adTop_bagAdd_pos_elim hq with h | h
            · exact bagAdd_pos_left h
            · exact bagAdd_pos_right (bagAdd_pos_right h)) fun _ _ => trivial)
          hEnv1 hTc1 (by fperm hm2))
    fun tcRaw tcCap st1 ex1 td1 m1 htc0 hge120 hlive1 hfresh0 hpr1 hVer1 hEnv1 hTc1 hmrdB hflB hm1
      => ?_
  dsimp only; rw [ite_eq_right htc0]
  have hTDen1 : ∃ tE, lkDecodeModel.den st1 t (.expr tE) :=
    let ⟨tE, h⟩ := hTDen
    ⟨tE, hpr1.1.1 t _ (bagAdd_pos_right (bagAdd_pos_right hTRoot)) h⟩
  have hSDen1 : ∃ sE, lkDecodeModel.den st1 s (.expr sE) :=
    let ⟨sE, h⟩ := hSDen
    ⟨sE, hpr1.1.1 s _ (bagAdd_pos_right (bagAdd_pos_right hSRoot)) h⟩
  have hm1R : (lkDecodeModel.inv rt st1
        (bagAdd td1.bag (bagAdd envData.bag (bagAdd hBag (bagAdd ex1 rest)))) ⋆
      sfTcMem tcRaw stRaw 1#64 0#64 pool safety 0#32 0#64 0#64
        (lkSfV2ClampMrd mrd) (lkSfV2ClampFuel fuel)
        0#32 0#32 0#64 0#64 0#64 hooks (128#64 * 1024#64 * 1024#64) ⋆
      lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
      td1.mem st1 stRaw rt pool envRaw ⋆ envData.mem st1 envRaw ⋆ ExtInv st1 hBag ⋆
      (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
       (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr) ⋆ F)) m1 := by
    have hbg : bagAdd ex1 (bagAdd td1.bag (bagAdd envData.bag (bagAdd hBag rest))) =
        bagAdd td1.bag (bagAdd envData.bag (bagAdd hBag (bagAdd ex1 rest))) := by
      funext q; simp only [bagAdd]; omega
    rw [← hbg]; fperm hm1
  refine hDeSafe tcRaw t s (lkSfV2ClampMrd mrd) (lkSfV2ClampFuel fuel) safety tcCap envData td1
    st1 hBag (bagAdd ex1 rest) _ m1 _ htc0 hge120 hlive1 hmrdB hflB hVer1 hEnv1 hTc1
    (bagAdd_pos_right hTRoot) hTDen1 (bagAdd_pos_right hSRoot) hSDen1 hm1R
    fun r st2 ex2 hBag2 td2 lh2 ln2 lp2 lps2 rd2 de12 de22 dnm2 nms2 ds2 er2 err2 pad2 m2
      hlive2 hpr2 hEnv2 hTc2 hm2 => ?_
  have hFinish : ∀ (retVal errOut : BitVec 32) (m3 : Mem 64),
      (retVal = 0#32 ∨ retVal = 1#32) →
      (lkDecodeModel.inv rt st2 (bagAdd (bagOfTcTmp lh2 de12 de22 dnm2)
          (bagAdd ex2 (bagAdd td2.bag (bagAdd envData.bag (bagAdd hBag2 (bagAdd ex1 rest)))))) ⋆
       sfTcMem tcRaw stRaw lh2 ln2 lp2 ds2 er2 lps2 rd2 (lkSfV2ClampMrd mrd) (lkSfV2ClampFuel fuel)
         err2 pad2 de12 de22 dnm2 hooks nms2 ⋆
       lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
       td2.mem st2 stRaw rt pool envRaw ⋆ envData.mem st2 envRaw ⋆ ExtInv st2 hBag2 ⋆
       sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
       (if outErr = 0#64 then emp else cell (t := i32) outErr errOut) ⋆ F) m3 →
      lkCps (lkSfFreeTcSpec lkTcDestroyExtSpec c0MheapFreeSpec) (tcRaw, ())
        (fun () m4 => Q (retVal, ()) m4) m3 := by
    intro retVal errOut m3 hRetB hm3
    let extra := bagAdd ex2 ex1
    have hm3R : (lkDecodeModel.inv rt st2 (bagAdd (bagOfTcTmp lh2 de12 de22 dnm2)
          (bagAdd td2.bag (bagAdd envData.bag (bagAdd extra (bagAdd hBag2 rest))))) ⋆
        sfTcMem tcRaw stRaw lh2 ln2 lp2 ds2 er2 lps2 rd2 (lkSfV2ClampMrd mrd) (lkSfV2ClampFuel fuel)
          err2 pad2 de12 de22 dnm2 hooks nms2 ⋆
        lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
        td2.mem st2 stRaw rt pool envRaw ⋆ envData.mem st2 envRaw ⋆ ExtInv st2 hBag2 ⋆
        (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
         (if outErr = 0#64 then emp else cell (t := i32) outErr errOut) ⋆ F)) m3 := by
      have hbg : bagAdd (bagOfTcTmp lh2 de12 de22 dnm2)
          (bagAdd ex2 (bagAdd td2.bag (bagAdd envData.bag (bagAdd hBag2 (bagAdd ex1 rest))))) =
          bagAdd (bagOfTcTmp lh2 de12 de22 dnm2)
            (bagAdd td2.bag (bagAdd envData.bag (bagAdd extra (bagAdd hBag2 rest)))) := by
        dsimp only [extra]; funext q; simp only [bagAdd]; omega
      rw [← hbg]; fperm hm3
    refine adTop_freeTc_ext htc0 hge120 hlive2 hEnv2 hTc2 hExtLocal hm3R
      fun st3 ex3 m4 hpr3 hEnv3 hTc3 hm4 => ?_
    have hpr3R : LkDecodePreservesReach st2 st3 (bagAdd envData.bag rest) (fun q => q ≠ tcRaw) :=
      hpr3.mono (fun q hq => by
        rcases adTop_bagAdd_pos_elim hq with h | h
        · exact bagAdd_pos_right (bagAdd_pos_left h)
        · exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right h))))
        (fun _ h => h)
    have hpr123 : LkDecodePreservesReach st st3 (bagAdd envData.bag rest) (fun _ => True) :=
      adTop_trans_free_fresh hfresh0
        ((hpr1.mono (fun q hq => by
          rcases adTop_bagAdd_pos_elim hq with h | h
          · exact bagAdd_pos_left h
          · exact bagAdd_pos_right (bagAdd_pos_right h)) fun _ _ => trivial).trans
          (hpr2.mono (fun q hq => by
            rcases adTop_bagAdd_pos_elim hq with h | h
            · exact bagAdd_pos_left h
            · exact bagAdd_pos_right (bagAdd_pos_right h)) fun _ _ => trivial))
        hpr3R
    have hbgOut : bagAdd ex3 (bagAdd td2.bag (bagAdd envData.bag (bagAdd extra (bagAdd hBag2
      rest)))) =
        bagAdd (bagAdd ex3 (bagAdd ex2 ex1))
          (bagAdd td2.bag (bagAdd envData.bag (bagAdd hBag2 rest))) := by
      dsimp only [extra]; funext q; simp only [bagAdd]; omega
    rw [hbgOut] at hm4
    exact hOut retVal errOut st3 (bagAdd ex3 (bagAdd ex2 ex1)) hBag2 td2 m4 hRetB hpr123 hEnv3 hTc3
      (by fperm hm4)
  by_cases hr2 : r = 2#32
  · rw [ite_eq_left hr2]
    refine ⟨err2, _, by unfold sfTcMem sfKernelDiagMem at hm2; fperm hm2, ?_⟩
    let errOut := if lkSfTcErrToAdErr err2 = 0#32 then 13#32 else lkSfTcErrToAdErr err2
    exact adTop_writeOptU32_step (err := fun _ => errOut) (by fperm hm2) fun m3 hm3 =>
      hFinish 0#32 errOut m3 (Or.inl rfl) (by fperm hm3)
  · rw [ite_eq_right hr2]
    exact adTop_writeOptU32_step (err := fun _ => 0#32) (by fperm hm2) fun m3 hm3 =>
      hFinish (if r = 1#32 then 1#32 else 0#32) 0#32 m3
        (by by_cases hr1 : r = 1#32 <;> simp [hr1]) (by fperm hm3)

end

/-! ## Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkSfV2AdTc_fns
#assert_std3 sfV2AdTcEnv
#assert_std3 sfV2AdTcEnv_has_errMap
#assert_std3 sfV2AdTcEnv_has_sync
#assert_std3 sfV2AdTcEnv_has_alloc
#assert_std3 sfV2AdTcEnv_has_free
#assert_std3 sfV2AdTcEnv_has_ad_check
#assert_std3 sfV2AdTcEnv_has_ad_ensure_sort
#assert_std3 sfV2AdTcEnv_has_ad_is_prop
#assert_std3 sfV2AdTcEnv_has_ad_is_def_eq
#assert_std3 sfV2AllocTc_total_safe
#assert_std3 SfV2TcCheckEntrySafe
#assert_std3 SfV2TcEnsureSortEntrySafe
#assert_std3 SfV2TcIsPropEntrySafe
#assert_std3 SfV2TcIsDefEqEntrySafe
#assert_std3 lkSfV2AdCheck_total_safe
#assert_std3 lkSfV2AdEnsureSort_total_safe
#assert_std3 lkSfV2AdIsProp_total_safe
#assert_std3 lkSfV2AdIsDefEq_total_safe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeTop
