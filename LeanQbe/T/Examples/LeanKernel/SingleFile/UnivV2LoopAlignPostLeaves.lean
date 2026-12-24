/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesGuard
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesStd3Canon
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesStd3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesQuotBuild1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesQuotBuild2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesQuotCheck
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesQuot
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesUnsync
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesNonInd
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp7
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Loop Invariant Alignment — Post-Decode Runtime Leaves & Unsync Adapters Capstone
(`SingleFile/UnivV2LoopAlignPostLeaves`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Top-level barrel & compile-time `0`-hypothesis (`raw & Meta.whnf isForall = false`) witness for
Phase 2 Pieces **2c** (`v2HeapInv` post-decode leaves + non-inductive `lk_env_add_decl` paths)
and **2a** (stale-`td.envVer` unsync adapters for Plain & Mode-V Kissat):

1. **Leaf 1 (`lk_env_update_clean_single`):** `v2EnvUpdateCleanSingleSpec` &
   `sfCanonΓL1_has_v2_env_update_clean_single` (`UnivV2LoopAlignPostLeavesBase`).
2. **Leaf 2 (`lk_sf_v2_decl_depth_no_mdata`):** `v2DeclDepthNoMDataSpec` &
   `sfV2Std3GateEnv_has_v2_decl_depth_no_mdata` (`UnivV2LoopAlignPostLeavesGuard`).
3. **Leaf 3 (`lk_sf_v2_check_std3_decl`):** `v2CheckStd3DeclSpec` &
   `sfV2Std3GateEnv_has_v2_check_std3_decl` (`UnivV2LoopAlignPostLeavesStd3`, ZERO `mpAlloc`
   bound needed on `env`).
4. **Leaf 4 (`lk_env_add_quot`):** `v2EnvAddQuotSpec` & `sfCanonΓL1_has_v2_env_add_quot`
   (`UnivV2LoopAlignPostLeavesQuot`, ZERO `mpAlloc` bound needed on `env`).
5. **Leaf 5 (`lk_sf_free_obj_array`):** `sfCanonΓL1_has_free_obj_array_v2NoMd` &
   `sfCanonΓL1_has_v2_free_obj_array` (`UnivV2LoopAlignPostLeavesBase`).
6. **Leaf 6 (`lk_sf_free_mode_v_spec`):** `sfCanonΓL1_has_free_mode_v_spec_v2NoMd` &
   `sfCanonΓL1_has_v2_free_mode_v_spec` (`UnivV2LoopAlignPostLeavesBase`).
7. **Non-Inductive `lk_env_add_decl` Paths (`AX`, `DEFN` [safe + unsafe rollback], `THM`,
   `QUOT`):** `v2AdPost_has_env_add_decl_v2` & `v2AddDeclNonInd_preserves_align`
   (`UnivV2LoopAlignPostLeavesNonInd`) preserving `v2AlignEnvInv`, `v2AlignTcInv`, `v2HeapInv`,
   and `LkMpzAllocClosedOn`.
8. **Piece 2a (Stale-`td.envVer` Unsync Adapters):** `v2AdMvKissat_4adapters_Γ1b_unsync` &
   `v2AdPlain_4adapters_Γ1b_unsync` (`UnivV2LoopAlignPostLeavesUnsync`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeaves

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open Runtime.Spec Core.Spec
open Kernel KernelV2 Env.AddDecl Wp FullWpCanon FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp2 UnivDecodeHelpersWp7
open UnivArenaTotalSafetyWpBase
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcBudgetStepMemSafeWitness (sfBudgetWitSemL2 sfBudgetWitApi)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2SimpleIndSafeSpecs (v2ExprCheckStructSpec)
open UnivV2CapstoneWireInd2Lctx (sfCanonΓL1_has_v2_expr_check_structural)
open UnivV2Std3GateWpTop (sfV2Std3GateEnv)
open UnivV2LoopInvAlignState (lkDecodeModelV2NoMd)
open UnivV2LoopAlignPostLeavesBase
open UnivV2LoopAlignPostLeavesGuard
open UnivV2LoopAlignPostLeavesStd3
open UnivV2LoopAlignPostLeavesQuot
open UnivV2LoopAlignPostLeavesUnsync
open UnivV2LoopAlignPostLeavesNonInd

private theorem pl_sfCanonΓL1_xFree : EnvXFree (sfCanonΓL1 lkSfRtLiveMod RoState.empty) := by
  unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopAlignPostLeaves leaked arch imports: {arch.toList}"

public section

/-- **Compile-Time `#eval`-Verified `0`-Hypothesis (`raw & Meta.whnf isForall = false`)
Post-Decode Leaves & Unsync Adapters Witness (`0` ISA imports, `<= std3`, `0` open structures):**
jointly certifies ALL `6` lifted post-decode runtime leaves (`lk_env_update_clean_single`,
`lk_sf_v2_decl_depth_no_mdata`, `lk_sf_v2_check_std3_decl`, `lk_env_add_quot`,
`lk_sf_free_obj_array`, `lk_sf_free_mode_v_spec`), `lk_expr_check_structural`, real compiled
`v2HeapInv` `lk_env_add_decl` (`v2AdPost_has_env_add_decl_v2`), AND the stale-`td.envVer`
unsync Plain `"lk_sf_v2_ad_check"` adapter (`.1` of `v2AdPlain_4adapters_Γ1b_unsync`) on
compiled `sfCanonΓL1 lkSfRtLiveMod` with **ZERO hypotheses**! -/
theorem lk_sf_v2_loop_align_post_leaves_zero_hyp :
    let ro := RoState.empty
    let maxB := 1024 + tcMemSafeDagConst 0 * (128 + 1) * 1024
    let ΓL1 := sfCanonΓL1 lkSfRtLiveMod ro
    let ΓGate := sfV2Std3GateEnv ro sfBotCodeSpec
    let ΓAdPost := foldFnEnv ro sfBotCodeSpec ΓL1 lkAddDecl_fns
    let Γ1b := foldFnEnv ro sfBotCodeSpec ΓL1 lkSfAccHookMod.fns
    let ΓAd := sfV2AdTcEnv ro sfBotCodeSpec (sfBudgetWitSemL2 1024 maxB) Γ1b
    ΓL1.Has "lk_env_update_clean_single" v2EnvUpdateCleanSingleSpec ∧
    ΓGate.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec ∧
    ΓGate.Has "lk_sf_v2_check_std3_decl" v2CheckStd3DeclSpec ∧
    ΓL1.Has "lk_env_add_quot" v2EnvAddQuotSpec ∧
    ΓL1.Has "lk_sf_free_obj_array" (univFreeObjArraySpec lkDecodeModelV2NoMd) ∧
    ΓL1.Has "lk_sf_free_obj_array" v2FreeObjArraySpec ∧
    ΓL1.Has "lk_sf_free_mode_v_spec" (univFreeModeVSpecSpec lkDecodeModelV2NoMd) ∧
    ΓL1.Has "lk_sf_free_mode_v_spec" v2FreeModeVSpecSpec ∧
    ΓL1.Has "lk_expr_check_structural" v2ExprCheckStructSpec ∧
    ΓAdPost.Has "lk_env_add_decl" (v2EnvAddDeclNonIndSpec sfBotCodeSpec) ∧
    (∀ (rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64) (F_out : Mem 64 → Prop),
      (∀ {rest : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
          {safety le errSlot : BitVec 32} {H : LkHeapMap}
          {ext : Std.Alloc.Spec.AllocMap} {ex : Bag} {ed : LkDecodeEnvData}
          {td : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i64]},
        LiveExprIn H e eV →
        HeapReach H (fun q => 0 < rest q) e →
        LiveLpsIn H lp lpsV →
        HeapReach H (fun q => 0 < rest q) lp →
        v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out H ext
          ex ed td le errSlot m →
        (∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : Std.Alloc.Spec.AllocMap)
            (td' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
          LkHeapLeOn (HeapReach H (UnivTcWhnfDeepWpBase.rcSupp (bagAdd ed.bag rest))) H H' →
          (r ≠ 0#64 → ∃ rV : LkExpr, LiveExprIn H' r rV) →
          v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
            (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex ed td' le
            errOut m' → Q (r, ()) m') →
        ΓAd "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
          (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False))) := by
  have hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup :=
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hL1xf : EnvXFree (sfCanonΓL1 lkSfRtLiveMod RoState.empty) := pl_sfCanonΓL1_xFree
  have hApi := sfBudgetWitApi (stepCost := 1024) (minFloor := 1024)
    (maxB := 1024 + tcMemSafeDagConst 0 * (128 + 1) * 1024) (Nat.succ_pos _)
  refine ⟨sfCanonΓL1_has_v2_env_update_clean_single RoState.empty hnd,
    sfV2Std3GateEnv_has_v2_decl_depth_no_mdata RoState.empty sfBotCodeSpec hnd,
    sfV2Std3GateEnv_has_v2_check_std3_decl RoState.empty sfBotCodeSpec hnd,
    sfCanonΓL1_has_v2_env_add_quot RoState.empty hnd,
    sfCanonΓL1_has_free_obj_array_v2NoMd RoState.empty hnd,
    sfCanonΓL1_has_v2_free_obj_array RoState.empty hnd,
    sfCanonΓL1_has_free_mode_v_spec_v2NoMd RoState.empty hnd,
    sfCanonΓL1_has_v2_free_mode_v_spec RoState.empty hnd,
    sfCanonΓL1_has_v2_expr_check_structural RoState.empty hnd,
    v2AdPost_has_env_add_decl_v2 RoState.empty sfBotCodeSpec hL1xf (fun _ _ _ _ _ _ _ h => h),
    fun rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI F_out =>
      (v2AdPlain_4adapters_Γ1b_unsync (rt := rt) (envRaw := envRaw) (stRaw := stRaw)
        (ctxRaw := ctxRaw) (opsRaw := opsRaw) (pChk := pChk) (pES := pES) (pIP := pIP)
        (pDE := pDE) (pAI := pAI) (F_out := F_out)
        hApi RoState.empty sfBotCodeSpec sfBotCodeSpec hnd (Nat.le_refl _)).1⟩

end

-- Compile-time zero-hypothesis (`isForall = false` raw & `Meta.whnf`) guard!
#eval show Lean.Meta.MetaM Unit from do
  let env ← Lean.getEnv
  let nm := ``lk_sf_v2_loop_align_post_leaves_zero_hyp
  let some info := env.find? nm | throwError "missing headline theorem {nm}"
  if info.type.isForall then
    throwError "headline theorem {nm} must have 0 hypotheses (raw isForall = false)"
  let wh ← Lean.Meta.whnf info.type
  if wh.isForall then
    throwError "headline theorem {nm} must have 0 hypotheses (whnf isForall = false)"
  Lean.logInfo "UnivV2LoopAlignPostLeaves OK: 0-hyp (raw & whnf isForall = false) verified!"

#assert_std3 lk_sf_v2_loop_align_post_leaves_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeaves
