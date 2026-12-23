/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireGates
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeAddDeclBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundScc
import LeanQbe.T.RodataLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2

/-!
# V2 Driver Body Close — Acyclic `lkSfV2AdPreFns` + `lkSfV2AdPostFns` Wrapper Chain
(`SingleFile/UnivV2DriverBodyCloseChain`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, ZERO new open hypothesis structures):

1. **`sfCanonΓL1_empty_le_ro`**: unconditional embedding
   `sfCanonΓL1 lkSfRtLiveMod RoState.empty ≤ sfCanonΓL1 lkSfRtLiveMod ro`.
2. **`v2AdPre_has_guard_and_shortName`**: lifts `lk_v2_ind_mk_short_name` and MR 132's
   `lk_sf_v2_decl_depth_no_mdata` directly into `foldFnEnv ro Ψ Γ0 lkSfV2AdPreFns`.
3. **`v2AdPost_has_env_add_decl_ext`**: lifts ALL `29` `lkAddDecl_fns` (`lk_env_add_decl` with
   all `3` MR 106 leaf specs) directly into `foldFnEnv ro Ψ Γ0 lkAddDecl_fns`.
4. **`v2AdPost_has_std3_and_check_decl_hooks`** &
   **`v2AdPost_preDeclsHooks_has_check_decl_hooks`**: lift MR 132's `lk_sf_v2_check_std3_decl`,
   `lk_env_add_decl`, AND `lk_sf_v2_check_decl_hooks` directly into
   `foldFnEnv ro Ψ Γ0 lkSfV2AdPostFns` (discharging `hDeclOut`!).
5. **`v2AdPost_has_all_driver_wrappers`** &
   **`v2AdPost_std3_arenaSpecLiftNoWrap_dom_noWrap_noMvNe`**: discharge ALL `7` acyclic V2 driver
   wrappers (`lk_sf_v2_check_decl_hooks` → `lk_sf_v2_check_decls_hooks` →
   `lk_sf_v2_check_file_from_empty` → `lk_sf_v2_check_file_mode_v_with_jit` →
   `lk_sf_v2_run_arena_decoded` → `lk_sf_v2_check_arena_native` →
   `lk_sf_v2_check_single_file_std3`) AND all `4` PIC accessors directly inside
   `foldFnEnv ro Ψ Γ0 lkSfV2AdPostFns`, eliminating ALL `6` `hWrap` obligations AND `hMvPtrNe`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverBodyCloseChain

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Decl Env.Spec Env.Quot Env.ProofsEnv Env.ProofsUpstreamBase Env.Std3CleanCacheWp
open Env.AddDecl Env.AddDeclProofs
open Env.QuotProofs (SpecMono lkCps lkCps_mono lkQuotErrOfEnvRc)
open TypeChecker.Spec TypeChecker.EngineProofs
open TypeChecker.EngineWpState hiding SpecMono lkCps lkCps_mono wp_call_m
open Kernel KernelV2 SimpleInductV2 Wp Wp2 KissatWitness NativeBinCb NativeBinWpCore NativeBinMulti
open FullWpCanon FullWpDecode FullWpBadHdr FullWpL1Env FullWpL1Check FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp2 UnivDecodeHelpersWp6
open UnivDecodeHelpersWp7 UnivDecodeHelpersWp8 UnivDecodeHelpersWp9
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivAddDeclIndWpBase (SfScratchOwned)
open UnivSingleFileTcBase UnivSingleFileDeclLoop
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeEnv UnivDeclStepTotalSafeTcBase UnivDeclStepTotalSafeAddDeclBase
open UnivAddDeclLeafTotalSafeStructBase UnivAddDeclLeafTotalSafeStruct
open UnivLeafUpdQuotSafeUpd UnivLeafQuotSafeCore UnivLeafQuotSafeCtors
open UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckDisj5 sfLiveTree)
open UnivV2DriverWpRo UnivV2DriverWpDeclStep UnivV2DriverWpLoop UnivV2DriverWpModeV
open UnivV2DriverWpTopBase UnivV2DriverWpTop
open UnivV2Std3GateWpBase UnivV2Std3GateWpSc UnivV2Std3GateWpEnv UnivV2Std3GateWpTop
open UnivV2CapstoneWireGates
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2DriverBodyCloseChain leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfV2RoFramedL1 sfV2RoFramedGateEnv

/-! ## 0. Public Arch-Free `lkSfV2AdPreFns` / `lkSfV2AdPostFns` & Fast Name-List Witnesses -/

public section

/-- Arch-free Layer-3b Pass-2 `Pre` prefix (`40` fns, definitionally equal to
`lkSfV2AdPre_fns`): `SimpleInductV2` (`32`) + `GuardSrc` (`4`) + `AdCbSrc` (`4`). -/
@[expose] def lkSfV2AdPreFns : List Fn :=
  lkSfV2SimpleInd_fns ++ lkSfV2GuardSrc_fns ++ lkSfV2AdCbSrc_fns

/-- Arch-free Layer-3b Pass-2 `Post` suffix (`68` fns, definitionally equal to
`lkSfV2AdPost_fns`): `AddDecl` (`29`) + `ModeV` (`7`) + `NbCb` (`10`) + `NbRoAccessor` (`4`) +
`Std3` (`5`) + `EntrySrc` (`13`). -/
@[expose] def lkSfV2AdPostFns : List Fn :=
  lkAddDecl_fns ++ lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
  lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns

/-- Prefix of `lkSfV2AdPostFns` immediately before `lk_sf_v2_check_decls_hooks` (containing
`lk_sf_v2_check_decl_hooks`). -/
@[expose] def lkSfV2AdPostPreDeclsHooks : List Fn :=
  lkAddDecl_fns ++ lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
  lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb, lk_sf_v2_check_decl_hooks, lk_sf_v2_check_decl]

end

private def bcAdPostPreStd3 : List Fn :=
  lkAddDecl_fns ++ lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns

private def bcAdPostPreDeclHooks : List Fn :=
  bcAdPostPreStd3 ++ lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]

private def bcAdPostPreFileEmpty : List Fn :=
  lkSfV2AdPostPreDeclsHooks ++ [lk_sf_v2_check_decls_hooks, lk_sf_v2_check_decls]

private def bcAdPostPreModeV : List Fn :=
  bcAdPostPreFileEmpty ++ [lk_sf_v2_check_file_from_empty, lk_sf_v2_check_decls_native,
    lk_sf_v2_check_file_native]

private def bcAdPostPreRunArena : List Fn :=
  bcAdPostPreModeV ++ [lk_sf_v2_check_file_mode_v_with_jit, lk_sf_v2_check_file_mode_v]

private def bcAdPostPreArena : List Fn :=
  bcAdPostPreRunArena ++ [lk_sf_v2_run_arena_decoded]

private def bcAdPostPreStd3Entry : List Fn :=
  bcAdPostPreArena ++ [lk_sf_v2_check_arena_native]

-- Precomputed plain `List String` name tables (instant `decide` with ZERO `Fn`-body reduction!).
private def bcAdPostNames : List String := by_elab
  let fns := lkAddDecl_fns ++ lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
    lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns
  return Lean.toExpr (fns.map Fn.name)

private theorem bc_adPostNames_eq : lkSfV2AdPostFns.map Fn.name = bcAdPostNames := by
  t_kernel_rfl

private def bcAdPreNames : List String := by_elab
  let fns := lkSfV2SimpleInd_fns ++ lkSfV2GuardSrc_fns ++ lkSfV2AdCbSrc_fns
  return Lean.toExpr (fns.map Fn.name)

private theorem bc_adPreNames_eq : lkSfV2AdPreFns.map Fn.name = bcAdPreNames := by
  t_kernel_rfl

private theorem bc_adLayer_eq_pre_post :
    lkSfV2AdLayer_fns = lkSfV2AdPreFns ++ lkSfV2AdPostFns := by
  dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPreFns, lkSfV2AdPostFns]
  simp only [List.append_assoc]

private theorem bc_adPost_eq_full :
    lkSfV2AdPostFns = bcAdPostPreStd3Entry ++ [lk_sf_v2_check_single_file_std3] := by
  have hEnt : lkSfV2EntrySrc_fns =
      [lk_sf_v2_accel_cb, lk_sf_v2_check_decl_hooks, lk_sf_v2_check_decl] ++
      [lk_sf_v2_check_decls_hooks, lk_sf_v2_check_decls] ++
      [lk_sf_v2_check_file_from_empty, lk_sf_v2_check_decls_native, lk_sf_v2_check_file_native] ++
      [lk_sf_v2_check_file_mode_v_with_jit, lk_sf_v2_check_file_mode_v] ++
      [lk_sf_v2_run_arena_decoded] ++ [lk_sf_v2_check_arena_native] ++
      [lk_sf_v2_check_single_file_std3] := rfl
  dsimp only [lkSfV2AdPostFns, bcAdPostPreStd3Entry, bcAdPostPreArena, bcAdPostPreRunArena,
    bcAdPostPreModeV, bcAdPostPreFileEmpty, lkSfV2AdPostPreDeclsHooks]
  rw [hEnt]
  simp only [List.append_assoc]

private theorem bc_not_mem_of_contains_false {a : Sym} {l : List Sym}
    (h : l.contains a = false) : a ∉ l := fun hm => by
  have ht : l.contains a = true := List.contains_iff_mem.mpr hm; rw [ht] at h; cases h

private theorem bc_not_in_adPost_sub {pre suf : List Fn} (hEq : lkSfV2AdPostFns = pre ++ suf)
    {g : Sym} (h : bcAdPostNames.contains g = false) :
    g ∉ pre.map Fn.name ∧ g ∉ suf.map Fn.name := by
  have hnot : g ∉ lkSfV2AdPostFns.map Fn.name := by
    rw [bc_adPostNames_eq]; exact bc_not_mem_of_contains_false h
  rw [hEq, List.map_append] at hnot
  exact ⟨fun hm => hnot (List.mem_append_left _ hm), fun hm => hnot (List.mem_append_right _ hm)⟩

private theorem bc_adPost_nodup : (lkSfV2AdPostFns.map Fn.name).Nodup := by
  have hnd := lkSfV2AdLayer_names_nodup
  rw [bc_adLayer_eq_pre_post, List.map_append, List.nodup_append] at hnd
  exact hnd.2.1

private theorem bc_foldFnEnv_mono {ro1 ro2 : RoState} {Ψ : CodeSpecEnv} {Γ1 Γ2 : Env}
    {fs : List Fn} (hro : RoState.CodeExtends ro1 ro2) (hΓ : Env.le Γ1 Γ2) :
    Env.le (foldFnEnv ro1 Ψ Γ1 fs) (foldFnEnv ro2 Ψ Γ2 fs) := by
  induction fs generalizing Γ1 Γ2 with
  | nil => intro g a b xs m Q _ h; exact hΓ g a b xs m Q (fun _ _ _ _ => False) h
  | cons f fs ih =>
    apply ih
    intro g a b xs m Q X h
    dsimp only [extendFnEnv] at h ⊢
    by_cases hg : g = f.name
    · rw [ite_eq_left hg] at h ⊢
      rcases h with ⟨has, hrs, hwp⟩
      exact ⟨has, hrs, wpRoInd_conseq hro hΓ (fun _ _ _ _ _ _ _ hp => hp)
        (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m hwp⟩
    · rw [ite_eq_right hg] at h ⊢; exact hΓ g a b xs m Q _ h

private theorem bc_roExtends_empty (ro : RoState) : RoState.CodeExtends RoState.empty ro :=
  ⟨⟨fun _ _ h => by simp [RoState.empty] at h, fun _ _ h => by simp [RoState.empty] at h⟩,
   fun _ _ h => by simp [RoState.empty] at h⟩

private theorem bc_specMono_xFree {as rs : List Ty} {S : Spec as rs} (hM : SpecMono S) :
    S.XFree := fun _ _ _ _ _ hs => hM _ _ _ _ _ _ hs fun _ _ hr => hr

private theorem bc_extendFnEnv_self {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {f : Fn}
    {S : Spec f.as f.rs} (hxf : S.XFree)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wpRoInd ro Γ Ψ f.body xs m Q (fun _ _ _ _ => False)) :
    (extendFnEnv ro Ψ Γ f).Has f.name S := fun xs m Q X hs => by
  dsimp only [extendFnEnv]; rw [ite_eq_left rfl]
  exact ⟨rfl, rfl, hwp xs m Q (hxf xs m Q X (fun _ _ _ _ => False) hs)⟩

private theorem bc_extendFnEnv_prev {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {f : Fn}
    {g : Sym} {as rs : List Ty} {S : Spec as rs} (hxf : EnvXFree Γ) (h : Γ.Has g S)
    (hne : g ≠ f.name) : (extendFnEnv ro Ψ Γ f).Has g S := fun xs m Q X hs => by
  dsimp only [extendFnEnv]; rw [ite_eq_right hne]
  exact hxf g as rs xs m Q X (fun _ _ _ _ => False) (h xs m Q X hs)

private theorem bc_foldFnEnv_prev {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {fs : List Fn}
    {g : Sym} {as rs : List Ty} {S : Spec as rs} (hxf : EnvXFree Γ) (h : Γ.Has g S)
    (hnin : g ∉ fs.map Fn.name) : (foldFnEnv ro Ψ Γ fs).Has g S := fun xs m Q X hs => by
  rw [foldFnEnv_eq_of_not_mem hnin]
  exact hxf g as rs xs m Q X (fun _ _ _ _ => False) (h xs m Q X hs)

private theorem bc_wp_to_wpRoInd {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {f : Fn}
    {S : Spec f.as f.rs} (hwp : ∀ xs m Q X, S xs m Q X → Func.wp Γ f.body xs m Q X) :
    ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wpRoInd ro Γ Ψ f.body xs m Q (fun _ _ _ _ => False) :=
  fun xs m Q hs => wpRoInd_conseq (bc_roExtends_empty ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => False.elim h) (fun _ _ h => h) (fun _ _ _ _ h => h)
    _ m ((wp_iff_wpRoInd_empty _ m).mp (hwp xs m Q (fun _ _ _ _ => False) hs))

private theorem bc_tblPtr_mono (ro : RoState) : SpecMono (lkSfV2NativeBinTablePtrRoSpec ro) := by
  rintro ⟨⟩ m Q1 Q2 _ _ ⟨p, hp, hq⟩ hi; exact ⟨p, hp, hi _ _ hq⟩

private theorem bc_tblCnt_mono (ro : RoState) : SpecMono (lkSfV2NativeBinTableCountRoSpec ro) := by
  rintro ⟨⟩ m Q1 Q2 _ _ ⟨p, n, hp, hl, hq⟩ hi; exact ⟨p, n, hp, hl, hi _ _ hq⟩

private theorem bc_mvPtr_mono (ro : RoState) : SpecMono (lkSfV2BuiltinMvPtrRoSpec ro) := by
  rintro ⟨⟩ m Q1 Q2 _ _ ⟨p, hp, hq⟩ hi; exact ⟨p, hp, hi _ _ hq⟩

private theorem bc_mvLen_mono (ro : RoState) : SpecMono (lkSfV2BuiltinMvLenRoSpec ro) := by
  rintro ⟨⟩ m Q1 Q2 _ _ ⟨p, n, hp, hl, hq⟩ hi; exact ⟨p, n, hp, hl, hi _ _ hq⟩

private theorem bc_pre_not_in_adPost {pre suf : List Fn}
    (hEq : lkSfV2AdPostFns = pre ++ suf) (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) {g : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : Γ0.Has g S) (hc : bcAdPostNames.contains g = false) :
    (foldFnEnv ro Ψ Γ0 pre).Has g S :=
  bc_foldFnEnv_prev hxb h (bc_not_in_adPost_sub hEq hc).1

private theorem bc_adPost_split_preStd3 :
    lkSfV2AdPostFns = bcAdPostPreStd3 ++ (lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns) := by
  dsimp only [lkSfV2AdPostFns, bcAdPostPreStd3]; simp only [List.append_assoc]

private theorem bc_adPost_split_preDeclHooks :
    lkSfV2AdPostFns = bcAdPostPreDeclHooks ++ lkSfV2EntrySrc_fns.drop 1 := by
  have hEnt : lkSfV2EntrySrc_fns = [lk_sf_v2_accel_cb] ++ lkSfV2EntrySrc_fns.drop 1 := rfl
  dsimp only [lkSfV2AdPostFns, bcAdPostPreDeclHooks, bcAdPostPreStd3]
  conv => lhs; rw [hEnt]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem bc_adPost_split_preDeclsHooks :
    lkSfV2AdPostFns = lkSfV2AdPostPreDeclsHooks ++ lkSfV2EntrySrc_fns.drop 3 := by
  have hEnt : lkSfV2EntrySrc_fns =
      [lk_sf_v2_accel_cb, lk_sf_v2_check_decl_hooks, lk_sf_v2_check_decl] ++
      lkSfV2EntrySrc_fns.drop 3 := rfl
  dsimp only [lkSfV2AdPostFns, lkSfV2AdPostPreDeclsHooks]
  conv => lhs; rw [hEnt]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem bc_adPost_split_preFileEmpty :
    lkSfV2AdPostFns = bcAdPostPreFileEmpty ++ lkSfV2EntrySrc_fns.drop 5 := by
  have hEnt : lkSfV2EntrySrc_fns =
      [lk_sf_v2_accel_cb, lk_sf_v2_check_decl_hooks, lk_sf_v2_check_decl] ++
      [lk_sf_v2_check_decls_hooks, lk_sf_v2_check_decls] ++ lkSfV2EntrySrc_fns.drop 5 := rfl
  dsimp only [lkSfV2AdPostFns, bcAdPostPreFileEmpty, lkSfV2AdPostPreDeclsHooks]
  conv => lhs; rw [hEnt]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem bc_adPost_split_preModeV :
    lkSfV2AdPostFns = bcAdPostPreModeV ++ lkSfV2EntrySrc_fns.drop 8 := by
  have hEnt : lkSfV2EntrySrc_fns =
      [lk_sf_v2_accel_cb, lk_sf_v2_check_decl_hooks, lk_sf_v2_check_decl] ++
      [lk_sf_v2_check_decls_hooks, lk_sf_v2_check_decls] ++
      [lk_sf_v2_check_file_from_empty, lk_sf_v2_check_decls_native, lk_sf_v2_check_file_native] ++
      lkSfV2EntrySrc_fns.drop 8 := rfl
  dsimp only [lkSfV2AdPostFns, bcAdPostPreModeV, bcAdPostPreFileEmpty, lkSfV2AdPostPreDeclsHooks]
  conv => lhs; rw [hEnt]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem bc_adPost_split_preRunArena :
    lkSfV2AdPostFns = bcAdPostPreRunArena ++ lkSfV2EntrySrc_fns.drop 10 := by
  have hEnt : lkSfV2EntrySrc_fns =
      [lk_sf_v2_accel_cb, lk_sf_v2_check_decl_hooks, lk_sf_v2_check_decl] ++
      [lk_sf_v2_check_decls_hooks, lk_sf_v2_check_decls] ++
      [lk_sf_v2_check_file_from_empty, lk_sf_v2_check_decls_native, lk_sf_v2_check_file_native] ++
      [lk_sf_v2_check_file_mode_v_with_jit, lk_sf_v2_check_file_mode_v] ++
      lkSfV2EntrySrc_fns.drop 10 := rfl
  dsimp only [lkSfV2AdPostFns, bcAdPostPreRunArena, bcAdPostPreModeV, bcAdPostPreFileEmpty,
    lkSfV2AdPostPreDeclsHooks]
  conv => lhs; rw [hEnt]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem bc_adPost_split_preArena :
    lkSfV2AdPostFns = bcAdPostPreArena ++ lkSfV2EntrySrc_fns.drop 11 := by
  have hEnt : lkSfV2EntrySrc_fns =
      [lk_sf_v2_accel_cb, lk_sf_v2_check_decl_hooks, lk_sf_v2_check_decl] ++
      [lk_sf_v2_check_decls_hooks, lk_sf_v2_check_decls] ++
      [lk_sf_v2_check_file_from_empty, lk_sf_v2_check_decls_native, lk_sf_v2_check_file_native] ++
      [lk_sf_v2_check_file_mode_v_with_jit, lk_sf_v2_check_file_mode_v] ++
      [lk_sf_v2_run_arena_decoded] ++ lkSfV2EntrySrc_fns.drop 11 := rfl
  dsimp only [lkSfV2AdPostFns, bcAdPostPreArena, bcAdPostPreRunArena, bcAdPostPreModeV,
    bcAdPostPreFileEmpty, lkSfV2AdPostPreDeclsHooks]
  conv => lhs; rw [hEnt]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem bc_arenaSpec_mono
    {S_rtInit : Spec [i64] []} {S_addReg : Spec [i64, i64, i64] [i64]}
    {S_run : Spec [i64, i64, i64, i64, i64] [i64]} {S_rtDest : Spec [i64] []}
    (hRi : SpecMono S_rtInit) (hAr : SpecMono S_addReg)
    (hRn : SpecMono S_run) (hRd : SpecMono S_rtDest) :
    SpecMono (lkSfCheckArenaNativeSpec S_rtInit S_addReg S_run S_rtDest) := by
  rintro ⟨sp, sl, ip, il, mv, oh, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  have hStep : ∀ m0,
      (if sp = 0#64 ∨ sl.ult 4096#64 = true then Q1 (15#64, ()) m0
       else lkCps S_rtInit (sp, ()) (fun () m1 =>
         lkCps S_addReg (sp, sp + 1600#64, sl - 1600#64, ()) (fun r2 m2 =>
           if r2.1 = 0#64 then lkCps S_rtDest (sp, ()) (fun () m3 => Q1 (15#64, ()) m3) m2
           else lkCps S_run (sp, ip, il, mv, oh, ()) (fun r3 m3 =>
             ∃ (leaked : BitVec 64) (Rl : Mem 64 → Prop),
               (cell64 (sp + 1576#64) leaked ⋆ Rl) m3 ∧
               lkCps S_rtDest (sp, ()) (fun () m4 =>
                 Q1 (if r3.1 = 0#64 ∧ leaked ≠ 0#64 then 13#64 else r3.1, ()) m4) m3) m2) m1)
           m0) →
      (if sp = 0#64 ∨ sl.ult 4096#64 = true then Q2 (15#64, ()) m0
       else lkCps S_rtInit (sp, ()) (fun () m1 =>
         lkCps S_addReg (sp, sp + 1600#64, sl - 1600#64, ()) (fun r2 m2 =>
           if r2.1 = 0#64 then lkCps S_rtDest (sp, ()) (fun () m3 => Q2 (15#64, ()) m3) m2
           else lkCps S_run (sp, ip, il, mv, oh, ()) (fun r3 m3 =>
             ∃ (leaked : BitVec 64) (Rl : Mem 64 → Prop),
               (cell64 (sp + 1576#64) leaked ⋆ Rl) m3 ∧
               lkCps S_rtDest (sp, ()) (fun () m4 =>
                 Q2 (if r3.1 = 0#64 ∧ leaked ≠ 0#64 then 13#64 else r3.1, ()) m4) m3) m2) m1)
           m0) := fun m0 h0 => by
    by_cases hb : sp = 0#64 ∨ sl.ult 4096#64 = true
    · rw [ite_eq_left hb] at h0 ⊢; exact hi _ _ h0
    · rw [ite_eq_right hb] at h0 ⊢
      refine lkCps_mono hRi h0 fun () m1 h1 => lkCps_mono hAr h1 fun r2 m2 h2 => ?_
      by_cases hr2 : r2.1 = 0#64
      · rw [ite_eq_left hr2] at h2 ⊢; exact lkCps_mono hRd h2 fun () m3 => hi _ _
      · rw [ite_eq_right hr2] at h2 ⊢
        refine lkCps_mono hRn h2 fun r3 m3 ⟨lk, Rl, hm3, h3⟩ =>
          ⟨lk, Rl, hm3, lkCps_mono hRd h3 fun () m4 => hi _ _⟩
  dsimp only [lkSfCheckArenaNativeSpec, sfWriteOptU64] at h ⊢
  by_cases hoh : oh = 0#64
  · rw [ite_eq_left hoh] at h ⊢; exact hStep m h
  · rw [ite_eq_right hoh] at h ⊢
    rcases h with ⟨old, R, hm, hk⟩; exact ⟨old, R, hm, fun m0 hm0 => hStep m0 (hk m0 hm0)⟩

private theorem bc_adPost_nodup_split {pre : List Fn} {f : Fn} {suf : List Fn}
    (hEq : lkSfV2AdPostFns = pre ++ f :: suf) : f.name ∉ suf.map Fn.name := by
  have hnd := bc_adPost_nodup
  rw [hEq, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnd
  exact hnd.2.1.1

public section

/-! ## 1. Acyclic V2 `lkSfV2AdPreFns` + `lkSfV2AdPostFns` Lifting (`0` `hWrap`, `0` `hDeclOut`) -/

/-- Unconditional embedding `sfCanonΓL1 lkSfRtLiveMod RoState.empty ≤ sfCanonΓL1 lkSfRtLiveMod ro`
for every `ro : RoState` (`0` hypotheses!). -/
theorem sfCanonΓL1_empty_le_ro (ro : RoState) :
    Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) (sfCanonΓL1 lkSfRtLiveMod ro) := by
  unfold sfCanonΓL1
  generalize lkSfRtLiveMod.fns = fns
  exact bc_foldFnEnv_mono (bc_roExtends_empty ro) (fun _ _ _ _ _ _ _ h => False.elim h)

/-- **Arch-Free V2 `lkSfV2AdPreFns` Guard & Short-Name Lifter (`0` extra hyps):**
lifts `lk_v2_ind_mk_short_name` (`lkV2IndMkShortNameEqSpec`) AND MR 132's
`lk_sf_v2_decl_depth_no_mdata` (`lkSfV2DeclDepthNoMDataSpec`) directly into
`foldFnEnv ro Ψ Γ0 lkSfV2AdPreFns` for ANY exit-free `Γ0` extending
`sfCanonΓL1 lkSfRtLiveMod RoState.empty`! -/
theorem v2AdPre_has_guard_and_shortName (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0) :
    (foldFnEnv ro Ψ Γ0 lkSfV2AdPreFns).Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec ∧
    (foldFnEnv ro Ψ Γ0 lkSfV2AdPreFns).Has "lk_sf_v2_decl_depth_no_mdata"
      lkSfV2DeclDepthNoMDataSpec := by
  have hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup :=
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hL1Has : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has g S → Γ0.Has g S :=
    fun h xs m Q X hs => hL1 _ _ _ xs m Q X (h xs m Q X hs)
  have hPreNd : (lkSfV2AdPreFns.map Fn.name).Nodup := by
    have hnd := lkSfV2AdLayer_names_nodup
    rw [bc_adLayer_eq_pre_post, List.map_append, List.nodup_append] at hnd; exact hnd.1
  have hNotPre : ∀ {pre suf : List Fn} {g : Sym}, lkSfV2AdPreFns = pre ++ suf →
      bcAdPreNames.contains g = false → g ∉ pre.map Fn.name := fun {_ _ g} hEq hc hm => by
    have hnot : g ∉ lkSfV2AdPreFns.map Fn.name := by
      rw [bc_adPreNames_eq]; exact bc_not_mem_of_contains_false hc
    rw [hEq, List.map_append] at hnot; exact hnot (List.mem_append_left _ hm)
  let hPre := lkSfV2SyncSrc_fns ++ lkSfV2IndHelperSrc_fns.take 1
  let hMid := lkSfV2IndHelperSrc_fns.drop 3 ++ lkSfV2IndCheckSrc_fns ++
    lkSfV2IndBuildSrc_fns ++ lkSfV2IndEntrySrc_fns
  have hSplitPre : lkSfV2AdPreFns =
      hPre ++ lk_v2_ind_mk_short_str :: lk_v2_ind_mk_short_name ::
        (hMid ++ lkSfV2GuardSrc_fns ++ lkSfV2AdCbSrc_fns) := by
    have hH : lkSfV2IndHelperSrc_fns =
        lkSfV2IndHelperSrc_fns.take 1 ++
          lk_v2_ind_mk_short_str :: lk_v2_ind_mk_short_name :: lkSfV2IndHelperSrc_fns.drop 3 := rfl
    dsimp only [lkSfV2AdPreFns, lkSfV2SimpleInd_fns, hPre, hMid]
    conv => lhs; rw [hH]
    simp only [List.append_assoc, List.cons_append]
  have hShortNm : (foldFnEnv ro Ψ Γ0 lkSfV2AdPreFns).Has
      "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec := by
    have hNmNotSuf : "lk_v2_ind_mk_short_name" ∉
        (hMid ++ lkSfV2GuardSrc_fns ++ lkSfV2AdCbSrc_fns).map Fn.name := by
      have hnd := hPreNd
      rw [hSplitPre, List.map_append, List.map_cons, List.map_cons,
        List.nodup_append, List.nodup_cons, List.nodup_cons] at hnd
      exact hnd.2.1.2.1
    rw [hSplitPre, foldFnEnv_append ro Ψ hxb]
    let Γa := foldFnEnv ro Ψ Γ0 hPre
    have hxa : EnvXFree Γa := foldFnEnv_xFree _ _ _ _
    let Γb := extendFnEnv ro Ψ Γa lk_v2_ind_mk_short_str
    have hStr : Γb.Has "lk_v2_ind_mk_short_str" lkV2IndMkShortStrEqSpec :=
      bc_extendFnEnv_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
        bc_wp_to_wpRoInd (lk_v2_ind_mk_short_str_eq_wp Γa
          (bc_foldFnEnv_prev hxb (hL1Has (sfCanonΓL1_has_alloc_string_reach RoState.empty hndRt))
            (hNotPre hSplitPre (by decide)))) xs m Q hs
    let Γc := extendFnEnv ro Ψ Γb lk_v2_ind_mk_short_name
    have hNm : Γc.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec :=
      bc_extendFnEnv_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
        bc_wp_to_wpRoInd (lk_v2_ind_mk_short_name_eq_wp Γb hStr
          (bc_extendFnEnv_prev hxa (bc_foldFnEnv_prev hxb
            (hL1Has (sfCanonΓL1_has_name_anon RoState.empty hndRt))
            (hNotPre hSplitPre (by decide))) (by decide))
          (bc_extendFnEnv_prev hxa (bc_foldFnEnv_prev hxb
            (hL1Has (sfCanonΓL1_has_name_mk_str_reach RoState.empty hndRt))
            (hNotPre hSplitPre (by decide))) (by decide))) xs m Q hs
    change (foldFnEnv ro Ψ Γc (hMid ++ lkSfV2GuardSrc_fns ++ lkSfV2AdCbSrc_fns)).Has
      "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec
    exact bc_foldFnEnv_prev (extendFnEnv_xFree _ _ _ _) hNm hNmNotSuf
  have hGuard : (foldFnEnv ro Ψ Γ0 lkSfV2AdPreFns).Has
      "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec := by
    have hSplitG : lkSfV2AdPreFns =
        (lkSfV2SimpleInd_fns ++ lkSfV2GuardSrc_fns) ++ lkSfV2AdCbSrc_fns := rfl
    have hGdNotCb : "lk_sf_v2_decl_depth_no_mdata" ∉ lkSfV2AdCbSrc_fns.map Fn.name := by
      have hnd := hPreNd
      rw [hSplitG, List.map_append, List.map_append, List.nodup_append] at hnd
      intro hm
      exact hnd.2.2 _ (List.mem_append_right _
        (List.mem_map_of_mem (f := Fn.name) (a := lk_sf_v2_decl_depth_no_mdata)
          (by dsimp only [lkSfV2GuardSrc_fns]; simp))) _ hm rfl
    rw [hSplitG, foldFnEnv_append ro Ψ hxb, foldFnEnv_append ro Ψ hxb]
    let Γs := foldFnEnv ro Ψ Γ0 lkSfV2SimpleInd_fns
    have hGuardIn : (foldFnEnv ro Ψ Γs lkSfV2GuardSrc_fns).Has
        "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec := by
      have hG0 := (sfV2GuardEnv_has_all RoState.empty Ψ hndRt).2.2.2
      unfold sfV2GuardEnv at hG0
      have hLeS : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γs := by
        intro g a b xs m Q X hg
        have hDom : g ∈ lkSfRtLiveMod.fns.map Fn.name := by
          unfold sfCanonΓL1 at hg
          revert hg; generalize lkSfRtLiveMod.fns = fns; intro hg
          have hDS : EnvDomSub (foldFnEnv RoState.empty sfBotCodeSpec
              (fun _ _ _ _ _ _ _ => False) fns) (fns.map Fn.name) := by
            simpa only [List.append_nil] using
              envDomSub_foldFn (ro := RoState.empty) (Ψ := sfBotCodeSpec)
                (fns := fns) envDomSub_bot
          exact hDS g a b xs m Q X hg
        have hnin : g ∉ lkSfV2SimpleInd_fns.map Fn.name := fun hSI => by
          have hInPre : g ∈ bcAdPreNames := by
            rw [← bc_adPreNames_eq]; dsimp only [lkSfV2AdPreFns]
            rw [List.map_append, List.map_append]
            exact List.mem_append_left _ (List.mem_append_left _ hSI)
          have hAllF : bcAdPreNames.all (fun s => !sfLiveTree.mem s) = true := by t_kernel_rfl
          have hns : sfLiveTree.mem g = false := by
            have := List.all_eq_true.mp hAllF g hInPre; simpa using this
          have hD := sfBudSccCovers_b.2
          simp only [sfCheckDisj5, Bool.and_eq_true] at hD
          obtain ⟨f, hfm, rfl⟩ := List.mem_map.mp hDom
          have h1 := List.all_eq_true.mp hD.1.1.1.1.1.1.1 f.name
            (List.contains_iff_mem.mp (List.mem_filter.mp hfm).2)
          rw [hns] at h1; cases h1
        dsimp only [Γs]; rw [foldFnEnv_eq_of_not_mem hnin]
        exact hxb g a b xs m Q X _ (hL1 g a b xs m Q X hg)
      have hLeG := bc_foldFnEnv_mono (Ψ := Ψ) (fs := lkSfV2GuardSrc_fns)
        (bc_roExtends_empty ro) hLeS
      exact fun xs m Q X hs => hLeG _ _ _ xs m Q X (hG0 xs m Q X hs)
    exact bc_foldFnEnv_prev (foldFnEnv_xFree _ _ _ _) hGuardIn hGdNotCb
  exact ⟨hShortNm, hGuard⟩

/-- **Arch-Free V2 `lkAddDecl_fns` (`lk_env_add_decl`) Lifter (`0` `hWrap`):**
for ANY exit-free base environment `Γ0` extending `sfCanonΓL1 lkSfRtLiveMod RoState.empty`,
lifts real compiled `lk_env_add_decl` (`lkEnvAddDeclExtSpec Ψ` with all `3` MR 106 leaf specs)
directly into `foldFnEnv ro Ψ Γ0 lkAddDecl_fns`! -/
theorem v2AdPost_has_env_add_decl_ext (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0) :
    (foldFnEnv ro Ψ Γ0 lkAddDecl_fns).Has "lk_env_add_decl"
      (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec) := by
  have hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup :=
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hL1Has : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has g S → Γ0.Has g S :=
    fun h xs m Q X hs => hL1 _ _ _ xs m Q X (h xs m Q X hs)
  let S_st := lkExprCheckStructuralSafeSpec
  let S_upd := lkEnvUpdateCleanSingleSafeSpec
  let S_quot := lkEnvAddQuotSafeSpec
  have hStM := lkExprCheckStructuralSafeSpec_mono
  have hUpdM := lkEnvUpdateCleanSingleSafeSpec_mono
  have hQM := lkEnvAddQuotSafeSpec_mono
  have hStoreM : SpecMono (lkEnvStoreConstSpec lkSfEnvAddConstLocalSpec
      (fun _ _ _ _ => False) S_upd) := by
    rintro ⟨rt, pool, env, ci, check, ⟨⟩⟩ m Q1 Q2 _ _ h hi
    dsimp only [lkEnvStoreConstSpec] at h ⊢
    have hfin : ∀ (r : Tup Val [i32]) m',
        (if r.1 ≠ 0#32 then Q1 (false, lkQuotErrOfEnvRc r.1, ()) m'
         else if check ≠ 0#32 then
           lkCps S_upd (rt, pool, env, ci, ()) (fun _ m'' => Q1 (true, 0#32, ()) m'') m'
         else lkCps lkEnvInvalidateCleanSpec (env, ()) (fun _ m2 => Q1 (true, 0#32, ()) m2) m') →
        (if r.1 ≠ 0#32 then Q2 (false, lkQuotErrOfEnvRc r.1, ()) m'
         else if check ≠ 0#32 then
           lkCps S_upd (rt, pool, env, ci, ()) (fun _ m'' => Q2 (true, 0#32, ()) m'') m'
         else lkCps lkEnvInvalidateCleanSpec (env, ()) (fun _ m2 => Q2 (true, 0#32, ()) m2) m') :=
      by
        rintro ⟨rc, ⟨⟩⟩ m' hr; by_cases hrc : rc ≠ 0#32
        · rw [ite_eq_left hrc] at hr ⊢; exact hi _ _ hr
        · rw [ite_eq_right hrc] at hr ⊢; by_cases hc : check ≠ 0#32
          · rw [ite_eq_left hc] at hr ⊢; exact lkCps_mono hUpdM hr fun _ _ => hi _ _
          · rw [ite_eq_right hc] at hr ⊢
            exact lkCps_mono lkEnvInvalidateCleanSpec_mono hr fun _ _ => hi _ _
    by_cases hc : check ≠ 0#32
    · rw [ite_eq_left hc] at h ⊢
      exact lkCps_mono lkSfEnvAddConstLocalSpec_mono h fun ⟨rc, ⟨⟩⟩ m' hr => hfin (rc, ()) m' hr
    · rw [ite_eq_right hc] at h ⊢; exact False.elim h
  let S_store := lkEnvStoreConstSpec lkSfEnvAddConstLocalSpec (fun _ _ _ _ => False) S_upd
  let S_cv := lkLeanCheckConstantValExtSpec Ψ S_st
  let S_vt := lkLeanCheckValHasTypeExtSpec Ψ S_st
  let S_ax := lkLeanAddAxiomGenSpec S_cv S_store
  let S_df := lkLeanAddDefnGenSpec S_cv S_vt S_store lkEnvEraseExtSpec
  let S_th := lkLeanAddThmGenSpec Ψ S_cv S_vt S_store
  let S_op := lkLeanAddOpaqueGenSpec S_cv S_vt S_store
  let S_mu := lkLeanAddMutualExtSpec S_cv S_vt S_store
  let S_ad := lkLeanAddDeclExtSpec Ψ S_quot S_ax S_df S_th S_op S_mu
  have hCvM := lkLeanCheckConstantValExtSpec_mono Ψ hStM
  have hVtM := lkLeanCheckValHasTypeExtSpec_mono Ψ hStM
  have hAxM := lkLeanAddAxiomGenSpec_mono hCvM hStoreM
  have hDfM := lkLeanAddDefnGenSpec_mono hCvM hVtM hStoreM lkEnvEraseExtSpec_mono
  have hThM := lkLeanAddThmGenSpec_mono Ψ hCvM hVtM hStoreM
  have hOpM := lkLeanAddOpaqueGenSpec_mono hCvM hVtM hStoreM
  have hMuM := lkLeanAddMutualExtSpec_mono hCvM hVtM hStoreM
  have hAdM := lkLeanAddDeclExtSpec_mono Ψ hQM hAxM hDfM hThM hOpM hMuM
  let pre21 : List Fn :=
    [lk_check_name, lk_check_dup_univ_params, lk_check_no_mvar_no_fvar, lk_check_no_loose_bvars,
     lk_name_list_eq, lk_env_rollback_mutual, lean__add_decl_tc_check,
     lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq,
     lean__add_decl_tc_add_inductive, lean__expect_ok_rc, lean__env_store_const,
     lean__check_constant_val, lean__check_val_has_type, lean__add_axiom, lean__add_defn,
     lean__add_thm, lean__add_opaque, lean__add_mutual, lean__add_decl]
  let skip7 : List Fn :=
    [lk_check_constant_val, lk_check_val_has_type, lk_env_add_axiom,
     lk_env_add_defn, lk_env_add_thm, lk_env_add_opaque, lk_env_add_mutual]
  have hSplit : lkAddDecl_fns = pre21 ++ skip7 ++ [lk_env_add_decl] := by t_kernel_rfl
  let L1Ok (G : Env) : Prop :=
    EnvXFree G ∧
    ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has g S →
      bcAdPostNames.contains g = false → G.Has g S
  have hL0 : L1Ok Γ0 := ⟨hxb, fun h _ => hL1Has h⟩
  have hStepL1 : ∀ {G : Env} {f : Fn}, L1Ok G →
      bcAdPostNames.contains f.name = true → L1Ok (extendFnEnv ro Ψ G f) :=
    fun {G f} hG hf =>
      ⟨extendFnEnv_xFree ro Ψ G f, fun h hnin =>
        bc_extendFnEnv_prev hG.1 (hG.2 h hnin) (fun heq => by rw [heq, hf] at hnin; cases hnin)⟩
  have hL : ∀ {G : Env} {g as bs} {S : Spec as bs}, L1Ok G →
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has g S →
      bcAdPostNames.contains g = false → G.Has g S := fun hG h hc => hG.2 h hc
  have hSt0 := sfCanonΓL1_has_expr_check_structural_safe RoState.empty hndRt
  have hUpd0 := sfCanonΓL1_has_env_update_clean_single_safe RoState.empty hndRt
  have hQuot0 := sfCanonΓL1_has_env_add_quot_safe RoState.empty hndRt
  let Γ1 := extendFnEnv ro Ψ Γ0 lk_check_name
  have hL1' : L1Ok Γ1 := hStepL1 hL0 (by decide)
  have hCn1 : Γ1.Has "lk_check_name" lkCheckNameLocalSpec :=
    bc_extendFnEnv_self (bc_specMono_xFree lkCheckNameLocalSpec_mono) fun xs m Q hs =>
      bc_wp_to_wpRoInd (lk_check_name_local_wp Γ0 (hL hL0
        (sfCanonΓL1_has_env_contains_local RoState.empty hndRt) (by decide))) xs m Q hs
  let Γ2 := extendFnEnv ro Ψ Γ1 lk_check_dup_univ_params
  have hL2 : L1Ok Γ2 := hStepL1 hL1' (by decide)
  have hDup2 : Γ2.Has "lk_check_dup_univ_params" lkCheckDupUnivParamsSpec :=
    bc_extendFnEnv_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      bc_wp_to_wpRoInd (lk_check_dup_univ_params_wp Γ1
        (hL hL1' (sfCanonΓL1_has_list_head RoState.empty hndRt) (by decide))
        (hL hL1' (sfCanonΓL1_has_list_tail RoState.empty hndRt) (by decide))
        (hL hL1' (sfCanonΓL1_has_name_eq_ro RoState.empty hndRt) (by decide))) xs m Q hs
  let Γ3 := extendFnEnv ro Ψ Γ2 lk_check_no_mvar_no_fvar
  have hL3 : L1Ok Γ3 := hStepL1 hL2 (by decide)
  have hNoMf3 : Γ3.Has "lk_check_no_mvar_no_fvar" lkCheckNoMVarNoFVarSpec :=
    bc_extendFnEnv_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      bc_wp_to_wpRoInd (lk_check_no_mvar_no_fvar_wp Γ2
        (hL hL2 (sfCanonΓL1_has_expr_has_mvar RoState.empty hndRt) (by decide))
        (hL hL2 (sfCanonΓL1_has_expr_has_fvar RoState.empty hndRt) (by decide))) xs m Q hs
  let Γ4 := extendFnEnv ro Ψ Γ3 lk_check_no_loose_bvars
  have hL4 : L1Ok Γ4 := hStepL1 hL3 (by decide)
  have hNoLb4 : Γ4.Has "lk_check_no_loose_bvars" lkCheckNoLooseBVarsSpec :=
    bc_extendFnEnv_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      bc_wp_to_wpRoInd (lk_check_no_loose_bvars_wp Γ3
        (hL hL3 (sfCanonΓL1_has_expr_has_loose_bvars RoState.empty hndRt) (by decide))) xs m Q hs
  let Γ5 := extendFnEnv ro Ψ Γ4 lk_name_list_eq
  have hL5 : L1Ok Γ5 := hStepL1 hL4 (by decide)
  have hLpsEq5 : Γ5.Has "lk_name_list_eq" lkNameListEqSpec :=
    bc_extendFnEnv_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      bc_wp_to_wpRoInd (lk_name_list_eq_wp Γ4
        (hL hL4 (sfCanonΓL1_has_list_head RoState.empty hndRt) (by decide))
        (hL hL4 (sfCanonΓL1_has_list_tail RoState.empty hndRt) (by decide))
        (hL hL4 (sfCanonΓL1_has_name_eq_ro RoState.empty hndRt) (by decide))) xs m Q hs
  let Γ6 := extendFnEnv ro Ψ Γ5 lk_env_rollback_mutual
  have hL6 : L1Ok Γ6 := hStepL1 hL5 (by decide)
  have hRb6 : Γ6.Has "lk_env_rollback_mutual" lkEnvRollbackMutualExtSpec :=
    bc_extendFnEnv_self (bc_specMono_xFree lkEnvRollbackMutualExtSpec_mono) fun xs m Q hs =>
      bc_wp_to_wpRoInd (lk_env_rollback_mutual_ext_wp Γ5
        (hL hL5 (sfCanonΓL1_has_list_head RoState.empty hndRt) (by decide))
        (hL hL5 (sfCanonΓL1_has_list_tail RoState.empty hndRt) (by decide))
        (hL hL5 (FullWpL1Env.sfCanonΓL1_has_ctor_get RoState.empty hndRt) (by decide))
        (hL hL5 (sfCanonΓL1_has_cval_name RoState.empty hndRt) (by decide))
        (hL hL5 (sfCanonΓL1_has_env_erase_ext RoState.empty hndRt) (by decide))) xs m Q hs
  let Γ7 := extendFnEnv ro Ψ Γ6 lean__add_decl_tc_check
  have hL7 : L1Ok Γ7 := hStepL1 hL6 (by decide)
  have hTcChk7 : Γ7.Has "lean__add_decl_tc_check" (lkTcExprCallExtSpec Ψ 0#64 13#32) :=
    bc_extendFnEnv_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lean__add_decl_tc_check_ext_wp ro Γ6 Ψ
        (hL hL6 (sfCanonΓL1_has_dec_reach RoState.empty hndRt) (by decide)) xs m Q _ hs
  let Γ8 := extendFnEnv ro Ψ Γ7 lean__add_decl_tc_ensure_sort
  have hL8 : L1Ok Γ8 := hStepL1 hL7 (by decide)
  have hTcES8 : Γ8.Has "lean__add_decl_tc_ensure_sort" (lkTcExprCallExtSpec Ψ 8#64 7#32) :=
    bc_extendFnEnv_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lean__add_decl_tc_ensure_sort_ext_wp ro Γ7 Ψ
        (hL hL7 (sfCanonΓL1_has_dec_reach RoState.empty hndRt) (by decide)) xs m Q _ hs
  let Γ9 := extendFnEnv ro Ψ Γ8 lean__add_decl_tc_is_prop
  have hL9 : L1Ok Γ9 := hStepL1 hL8 (by decide)
  have hTcIP9 : Γ9.Has "lean__add_decl_tc_is_prop" (lkTcIsPropExtSpec Ψ) :=
    bc_extendFnEnv_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lean__add_decl_tc_is_prop_ext_wp ro Γ8 Ψ xs m Q _ hs
  let Γ10 := extendFnEnv ro Ψ Γ9 lean__add_decl_tc_is_def_eq
  have hL10 : L1Ok Γ10 := hStepL1 hL9 (by decide)
  have hTcDE10 : Γ10.Has "lean__add_decl_tc_is_def_eq" (lkTcIsDefEqExtSpec Ψ) :=
    bc_extendFnEnv_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lean__add_decl_tc_is_def_eq_ext_wp ro Γ9 Ψ xs m Q _ hs
  let Γ11 := extendFnEnv ro Ψ Γ10 lean__add_decl_tc_add_inductive
  have hL11 : L1Ok Γ11 := hStepL1 hL10 (by decide)
  have hTcInd11 : Γ11.Has "lean__add_decl_tc_add_inductive" (lkTcAddInductiveExtSpec Ψ) :=
    bc_extendFnEnv_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lean__add_decl_tc_add_inductive_ext_wp ro Γ10 Ψ xs m Q _ hs
  let Γ12 := extendFnEnv ro Ψ Γ11 lean__expect_ok_rc
  have hL12 : L1Ok Γ12 := hStepL1 hL11 (by decide)
  have hOk12 : Γ12.Has "lean__expect_ok_rc" lkExpectOkRcSpec :=
    bc_extendFnEnv_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lean__expect_ok_rc_wp ro Γ11 Ψ xs m Q _ hs
  let Γ13 := extendFnEnv ro Ψ Γ12 lean__env_store_const
  have hL13 : L1Ok Γ13 := hStepL1 hL12 (by decide)
  have hSto13 : Γ13.Has "lean__env_store_const" S_store :=
    bc_extendFnEnv_self (bc_specMono_xFree hStoreM) fun xs m Q hs =>
      lean__env_store_const_wp ro Γ12 Ψ
        lkSfEnvAddConstLocalSpec (fun _ _ _ _ => False) S_upd
        lkSfEnvAddConstLocalSpec_mono (fun _ _ _ _ _ _ h _ => False.elim h) hUpdM
        (hL hL12 (sfCanonΓL1_has_env_add_const_local RoState.empty hndRt) (by decide))
        (fun _ _ _ _ h => False.elim h) (hL hL12 hUpd0 (by decide))
        (hL hL12 (sfCanonΓL1_has_env_invalidate_clean RoState.empty hndRt) (by decide))
        (hL hL12 (sfCanonΓL1_has_quot_err_of_env_rc RoState.empty hndRt) (by decide)) xs m Q _ hs
  let Γ14 := extendFnEnv ro Ψ Γ13 lean__check_constant_val
  have hL14 : L1Ok Γ14 := hStepL1 hL13 (by decide)
  have hCv14 : Γ14.Has "lean__check_constant_val" S_cv :=
    bc_extendFnEnv_self (bc_specMono_xFree hCvM) fun xs m Q hs =>
      lean__check_constant_val_ext_wp ro Γ13 Ψ S_st hStM
        (hL hL13 (sfCanonΓL1_has_dec_reach RoState.empty hndRt) (by decide))
        (hL hL13 (sfCanonΓL1_has_cval_name RoState.empty hndRt) (by decide))
        (hL hL13 (sfCanonΓL1_has_cval_lparams RoState.empty hndRt) (by decide))
        (hL hL13 (sfCanonΓL1_has_cval_type RoState.empty hndRt) (by decide))
        (bc_foldFnEnv_prev (fs := [lk_check_dup_univ_params, lk_check_no_mvar_no_fvar,
          lk_check_no_loose_bvars, lk_name_list_eq, lk_env_rollback_mutual,
          lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop,
          lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive, lean__expect_ok_rc,
          lean__env_store_const]) hL1'.1 hCn1 (by decide))
        (bc_foldFnEnv_prev (fs := [lk_check_no_mvar_no_fvar, lk_check_no_loose_bvars,
          lk_name_list_eq, lk_env_rollback_mutual, lean__add_decl_tc_check,
          lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq,
          lean__add_decl_tc_add_inductive, lean__expect_ok_rc, lean__env_store_const])
          hL2.1 hDup2 (by decide))
        (bc_foldFnEnv_prev (fs := [lk_check_no_loose_bvars, lk_name_list_eq,
          lk_env_rollback_mutual, lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort,
          lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive,
          lean__expect_ok_rc, lean__env_store_const]) hL3.1 hNoMf3 (by decide))
        (hL hL13 hSt0 (by decide))
        (bc_foldFnEnv_prev (fs := [lk_name_list_eq, lk_env_rollback_mutual,
          lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop,
          lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive, lean__expect_ok_rc,
          lean__env_store_const]) hL4.1 hNoLb4 (by decide))
        (bc_extendFnEnv_prev hL12.1 hOk12 (by decide))
        (bc_foldFnEnv_prev (fs := [lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop,
          lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive, lean__expect_ok_rc,
          lean__env_store_const]) hL7.1 hTcChk7 (by decide))
        (bc_foldFnEnv_prev (fs := [lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq,
          lean__add_decl_tc_add_inductive, lean__expect_ok_rc, lean__env_store_const])
          hL8.1 hTcES8 (by decide)) xs m Q _ hs
  let Γ15 := extendFnEnv ro Ψ Γ14 lean__check_val_has_type
  have hL15 : L1Ok Γ15 := hStepL1 hL14 (by decide)
  have hVt15 : Γ15.Has "lean__check_val_has_type" S_vt :=
    bc_extendFnEnv_self (bc_specMono_xFree hVtM) fun xs m Q hs =>
      lean__check_val_has_type_ext_wp ro Γ14 Ψ S_st hStM
        (hL hL14 (sfCanonΓL1_has_dec_reach RoState.empty hndRt) (by decide))
        (hL hL14 (sfCanonΓL1_has_cval_lparams RoState.empty hndRt) (by decide))
        (hL hL14 (sfCanonΓL1_has_cval_type RoState.empty hndRt) (by decide))
        (bc_foldFnEnv_prev (fs := [lk_check_no_loose_bvars, lk_name_list_eq,
          lk_env_rollback_mutual, lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort,
          lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive,
          lean__expect_ok_rc, lean__env_store_const, lean__check_constant_val])
          hL3.1 hNoMf3 (by decide))
        (hL hL14 hSt0 (by decide))
        (bc_foldFnEnv_prev (fs := [lk_name_list_eq, lk_env_rollback_mutual,
          lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop,
          lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive, lean__expect_ok_rc,
          lean__env_store_const, lean__check_constant_val]) hL4.1 hNoLb4 (by decide))
        (bc_foldFnEnv_prev (fs := [lean__env_store_const, lean__check_constant_val])
          hL12.1 hOk12 (by decide))
        (bc_foldFnEnv_prev (fs := [lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop,
          lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive, lean__expect_ok_rc,
          lean__env_store_const, lean__check_constant_val]) hL7.1 hTcChk7 (by decide))
        (bc_foldFnEnv_prev (fs := [lean__add_decl_tc_add_inductive, lean__expect_ok_rc,
          lean__env_store_const, lean__check_constant_val]) hL10.1 hTcDE10 (by decide)) xs m Q _ hs
  let Γ16 := extendFnEnv ro Ψ Γ15 lean__add_axiom
  have hL16 : L1Ok Γ16 := hStepL1 hL15 (by decide)
  have hSto15 : Γ15.Has "lean__env_store_const" S_store :=
    bc_foldFnEnv_prev (fs := [lean__check_constant_val, lean__check_val_has_type])
      hL13.1 hSto13 (by decide)
  have hCv15 : Γ15.Has "lean__check_constant_val" S_cv :=
    bc_extendFnEnv_prev hL14.1 hCv14 (by decide)
  have hAx16 : Γ16.Has "lean__add_axiom" S_ax :=
    bc_extendFnEnv_self (bc_specMono_xFree hAxM) fun xs m Q hs =>
      lean__add_axiom_gen_wp ro Γ15 Ψ hCvM hStoreM
        (hL hL15 (FullWpL1Env.sfCanonΓL1_has_ctor_get RoState.empty hndRt) (by decide))
        (hL hL15 (sfCanonΓL1_has_ax_val_is_unsafe RoState.empty hndRt) (by decide))
        (hL hL15 (sfCanonΓL1_has_decl_kind RoState.empty hndRt) (by decide))
        (hL hL15 (sfCanonΓL1_has_decl_val RoState.empty hndRt) (by decide))
        hSto15 hCv15 xs m Q _ hs
  let Γ17 := extendFnEnv ro Ψ Γ16 lean__add_defn
  have hL17 : L1Ok Γ17 := hStepL1 hL16 (by decide)
  have hSto16 : Γ16.Has "lean__env_store_const" S_store :=
    bc_extendFnEnv_prev hL15.1 hSto15 (by decide)
  have hCv16 : Γ16.Has "lean__check_constant_val" S_cv :=
    bc_extendFnEnv_prev hL15.1 hCv15 (by decide)
  have hVt16 : Γ16.Has "lean__check_val_has_type" S_vt :=
    bc_extendFnEnv_prev hL15.1 hVt15 (by decide)
  have hDf17 : Γ17.Has "lean__add_defn" S_df :=
    bc_extendFnEnv_self (bc_specMono_xFree hDfM) fun xs m Q hs =>
      lean__add_defn_gen_wp ro Γ16 Ψ hCvM hVtM hStoreM lkEnvEraseExtSpec_mono
        (hL hL16 (FullWpL1Env.sfCanonΓL1_has_ctor_get RoState.empty hndRt) (by decide))
        (hL hL16 (sfCanonΓL1_has_cval_name RoState.empty hndRt) (by decide))
        (hL hL16 (sfCanonΓL1_has_defn_val_value RoState.empty hndRt) (by decide))
        (hL hL16 (sfCanonΓL1_has_defn_val_safety RoState.empty hndRt) (by decide))
        (hL hL16 (sfCanonΓL1_has_decl_kind RoState.empty hndRt) (by decide))
        (hL hL16 (sfCanonΓL1_has_decl_val RoState.empty hndRt) (by decide))
        hSto16
        (hL hL16 (sfCanonΓL1_has_env_erase_ext RoState.empty hndRt) (by decide))
        hCv16 hVt16 xs m Q _ hs
  let Γ18 := extendFnEnv ro Ψ Γ17 lean__add_thm
  have hL18 : L1Ok Γ18 := hStepL1 hL17 (by decide)
  have hSto17 : Γ17.Has "lean__env_store_const" S_store :=
    bc_extendFnEnv_prev hL16.1 hSto16 (by decide)
  have hCv17 : Γ17.Has "lean__check_constant_val" S_cv :=
    bc_extendFnEnv_prev hL16.1 hCv16 (by decide)
  have hVt17 : Γ17.Has "lean__check_val_has_type" S_vt :=
    bc_extendFnEnv_prev hL16.1 hVt16 (by decide)
  have hTh18 : Γ18.Has "lean__add_thm" S_th :=
    bc_extendFnEnv_self (bc_specMono_xFree hThM) fun xs m Q hs =>
      lean__add_thm_gen_wp ro Γ17 Ψ hCvM hVtM hStoreM
        (hL hL17 (FullWpL1Env.sfCanonΓL1_has_ctor_get RoState.empty hndRt) (by decide))
        (hL hL17 (sfCanonΓL1_has_cval_type RoState.empty hndRt) (by decide))
        (hL hL17 (sfCanonΓL1_has_thm_val_value RoState.empty hndRt) (by decide))
        (hL hL17 (sfCanonΓL1_has_decl_kind RoState.empty hndRt) (by decide))
        (hL hL17 (sfCanonΓL1_has_decl_val RoState.empty hndRt) (by decide))
        hSto17
        (bc_foldFnEnv_prev (fs := [lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive,
          lean__expect_ok_rc, lean__env_store_const, lean__check_constant_val,
          lean__check_val_has_type, lean__add_axiom, lean__add_defn]) hL9.1 hTcIP9 (by decide))
        hCv17 hVt17 xs m Q _ hs
  let Γ19 := extendFnEnv ro Ψ Γ18 lean__add_opaque
  have hL19 : L1Ok Γ19 := hStepL1 hL18 (by decide)
  have hSto18 : Γ18.Has "lean__env_store_const" S_store :=
    bc_extendFnEnv_prev hL17.1 hSto17 (by decide)
  have hCv18 : Γ18.Has "lean__check_constant_val" S_cv :=
    bc_extendFnEnv_prev hL17.1 hCv17 (by decide)
  have hVt18 : Γ18.Has "lean__check_val_has_type" S_vt :=
    bc_extendFnEnv_prev hL17.1 hVt17 (by decide)
  have hOp19 : Γ19.Has "lean__add_opaque" S_op :=
    bc_extendFnEnv_self (bc_specMono_xFree hOpM) fun xs m Q hs =>
      lean__add_opaque_gen_wp ro Γ18 Ψ hCvM hVtM hStoreM
        (hL hL18 (FullWpL1Env.sfCanonΓL1_has_ctor_get RoState.empty hndRt) (by decide))
        (hL hL18 (sfCanonΓL1_has_opaque_val_value RoState.empty hndRt) (by decide))
        (hL hL18 (sfCanonΓL1_has_decl_kind RoState.empty hndRt) (by decide))
        (hL hL18 (sfCanonΓL1_has_decl_val RoState.empty hndRt) (by decide))
        hSto18 hCv18 hVt18 xs m Q _ hs
  let Γ20 := extendFnEnv ro Ψ Γ19 lean__add_mutual
  have hL20 : L1Ok Γ20 := hStepL1 hL19 (by decide)
  have hMu20 : Γ20.Has "lean__add_mutual" S_mu :=
    bc_extendFnEnv_self (bc_specMono_xFree hMuM) fun xs m Q hs =>
      lean__add_mutual_ext_wp ro Γ19 Ψ hCvM hVtM hStoreM
        (hL hL19 (sfCanonΓL1_has_inc RoState.empty hndRt) (by decide))
        (hL hL19 (sfCanonΓL1_has_dec_reach RoState.empty hndRt) (by decide))
        (hL hL19 (FullWpL1Env.sfCanonΓL1_has_ctor_get RoState.empty hndRt) (by decide))
        (hL hL19 (sfCanonΓL1_has_name_eq_ro RoState.empty hndRt) (by decide))
        (hL hL19 (sfCanonΓL1_has_list_head RoState.empty hndRt) (by decide))
        (hL hL19 (sfCanonΓL1_has_list_tail RoState.empty hndRt) (by decide))
        (hL hL19 (sfCanonΓL1_has_cval_name RoState.empty hndRt) (by decide))
        (hL hL19 (sfCanonΓL1_has_cval_lparams RoState.empty hndRt) (by decide))
        (hL hL19 (sfCanonΓL1_has_defn_val_value RoState.empty hndRt) (by decide))
        (hL hL19 (sfCanonΓL1_has_defn_val_safety RoState.empty hndRt) (by decide))
        (hL hL19 (sfCanonΓL1_has_cinfo_mk_defn_reach RoState.empty hndRt) (by decide))
        (hL hL19 (sfCanonΓL1_has_decl_kind RoState.empty hndRt) (by decide))
        (hL hL19 (sfCanonΓL1_has_decl_val RoState.empty hndRt) (by decide))
        (bc_extendFnEnv_prev hL18.1 hSto18 (by decide))
        (bc_foldFnEnv_prev (fs := [lk_env_rollback_mutual, lean__add_decl_tc_check,
          lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq,
          lean__add_decl_tc_add_inductive, lean__expect_ok_rc, lean__env_store_const,
          lean__check_constant_val, lean__check_val_has_type, lean__add_axiom, lean__add_defn,
          lean__add_thm, lean__add_opaque]) hL5.1 hLpsEq5 (by decide))
        (bc_foldFnEnv_prev (fs := [lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort,
          lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive,
          lean__expect_ok_rc, lean__env_store_const, lean__check_constant_val,
          lean__check_val_has_type, lean__add_axiom, lean__add_defn, lean__add_thm,
          lean__add_opaque]) hL6.1 hRb6 (by decide))
        (bc_extendFnEnv_prev hL18.1 hCv18 (by decide))
        (bc_extendFnEnv_prev hL18.1 hVt18 (by decide)) xs m Q _ hs
  let Γ21 := extendFnEnv ro Ψ Γ20 lean__add_decl
  have hAd21 : Γ21.Has "lean__add_decl" S_ad :=
    bc_extendFnEnv_self (bc_specMono_xFree hAdM) fun xs m Q hs =>
      lean__add_decl_ext_wp ro Γ20 Ψ hQM hAxM hDfM hThM hOpM hMuM
        (hL hL20 (sfCanonΓL1_has_decl_kind RoState.empty hndRt) (by decide))
        (bc_foldFnEnv_prev (fs := [lean__env_store_const, lean__check_constant_val,
          lean__check_val_has_type, lean__add_axiom, lean__add_defn, lean__add_thm,
          lean__add_opaque, lean__add_mutual]) hL12.1 hOk12 (by decide))
        (hL hL20 hQuot0 (by decide))
        (bc_foldFnEnv_prev (fs := [lean__add_defn, lean__add_thm, lean__add_opaque,
          lean__add_mutual]) hL16.1 hAx16 (by decide))
        (bc_foldFnEnv_prev (fs := [lean__add_thm, lean__add_opaque, lean__add_mutual])
          hL17.1 hDf17 (by decide))
        (bc_foldFnEnv_prev (fs := [lean__add_opaque, lean__add_mutual])
          hL18.1 hTh18 (by decide))
        (bc_extendFnEnv_prev hL19.1 hOp19 (by decide))
        hMu20
        (bc_foldFnEnv_prev (fs := [lean__expect_ok_rc, lean__env_store_const,
          lean__check_constant_val, lean__check_val_has_type, lean__add_axiom, lean__add_defn,
          lean__add_thm, lean__add_opaque, lean__add_mutual]) hL11.1 hTcInd11 (by decide))
        xs m Q _ hs
  let Γ28 := foldFnEnv ro Ψ Γ21 skip7
  have hAd28 : Γ28.Has "lean__add_decl" S_ad :=
    bc_foldFnEnv_prev (extendFnEnv_xFree ro Ψ Γ20 lean__add_decl) hAd21 (by decide)
  let Γ29 := extendFnEnv ro Ψ Γ28 lk_env_add_decl
  have hEnvAd29 : Γ29.Has "lk_env_add_decl" (lkEnvAddDeclExtSpec Ψ S_st S_upd S_quot) :=
    bc_extendFnEnv_self (bc_specMono_xFree (lkEnvAddDeclExtSpec_mono Ψ hStM hUpdM hQM))
      fun xs m Q hs => lk_env_add_decl_wp ro Γ28 Ψ S_ad hAdM hAd28 xs m Q _
        (by unfold lkEnvAddDeclExtSpec at hs; exact hs)
  rw [hSplit, foldFnEnv_append ro Ψ hxb, foldFnEnv_append ro Ψ hxb]
  exact hEnvAd29

/-- **Arch-Free V2 `lkSfV2AdPostFns` MR 132 Gate & `lk_sf_v2_check_decl_hooks` Lifter (`hDeclOut`
discharged!):**
lifts MR 132's `lk_sf_v2_check_std3_decl`, `lk_env_add_decl`, AND `lk_sf_v2_check_decl_hooks`
directly into `foldFnEnv ro Ψ Γ0 lkSfV2AdPostFns`! -/
theorem v2AdPost_has_std3_and_check_decl_hooks (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec) :
    let Γfin := foldFnEnv ro Ψ Γ0 lkSfV2AdPostFns
    let S_decl := lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
      c0MheapMallocSpec c0MheapFreeSpec
      (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
    Γfin.Has "lk_sf_v2_check_std3_decl" lkSfV2CheckStd3DeclSpec ∧
    Γfin.Has "lk_env_add_decl"
      (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec) ∧
    Γfin.Has "lk_sf_v2_check_decl_hooks" S_decl := by
  have hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup :=
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hL1Has : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has g S → Γ0.Has g S :=
    fun h xs m Q X hs => hL1 _ _ _ xs m Q X (h xs m Q X hs)
  let Γpre := foldFnEnv ro Ψ Γ0 bcAdPostPreStd3
  have hxPre : EnvXFree Γpre := foldFnEnv_xFree _ _ _ _
  have hLpre : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has g S →
      bcAdPostNames.contains g = false → Γpre.Has g S :=
    fun h hc => bc_pre_not_in_adPost bc_adPost_split_preStd3 ro Ψ hxb (hL1Has h) hc
  have hSc := sfCanonΓL1_has_sc_std3_sound RoState.empty hndRt
  have hFind := sfCanonΓL1_has_sf_env_find_local RoState.empty hndRt
  have hIsSc := sfCanonΓL1_has_is_scalar RoState.empty hndRt
  have hTag := FullWpL1Env.sfCanonΓL1_has_obj_tag RoState.empty hndRt
  have hGet := FullWpL1Env.sfCanonΓL1_has_ctor_get RoState.empty hndRt
  have hU8 := sfCanonΓL1_has_ctor_get_u8 RoState.empty hndRt
  let Γs1 := extendFnEnv ro Ψ Γpre lk_sf_v2_env_has_canon_eq
  let Γs2 := extendFnEnv ro Ψ Γs1 lk_sf_v2_env_has_canon_iff
  let Γs3 := extendFnEnv ro Ψ Γs2 lk_sf_v2_env_has_canon_nonempty
  let Γs4 := extendFnEnv ro Ψ Γs3 lk_sf_v2_env_has_canon_quot_types
  let Γs5 := extendFnEnv ro Ψ Γs4 lk_sf_v2_check_std3_decl
  have hEq1 : Γs1.Has "lk_sf_v2_env_has_canon_eq" lkSfV2EnvHasCanonEqSpec :=
    bc_extendFnEnv_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      bc_wp_to_wpRoInd (lk_sf_v2_env_has_canon_eq_wp Γpre
        (hLpre hFind (by decide)) (hLpre hIsSc (by decide)) (hLpre hTag (by decide))
        (hLpre hGet (by decide)) (hLpre hU8 (by decide)) (hLpre hSc.1 (by decide))
        (hLpre hSc.2.1 (by decide)) (hLpre hSc.2.2.2.1 (by decide))
        (hLpre hSc.2.2.2.2.1 (by decide)) (hLpre hSc.2.2.2.2.2.1 (by decide))
        (hLpre hSc.2.2.2.2.2.2.1 (by decide))) xs m Q hs
  have hL1s : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has g S →
      bcAdPostNames.contains g = false → g ≠ "lk_sf_v2_env_has_canon_eq" → Γs1.Has g S :=
    fun h hc hne => bc_extendFnEnv_prev hxPre (hLpre h hc) hne
  have hIff2 : Γs2.Has "lk_sf_v2_env_has_canon_iff" lkSfV2EnvHasCanonIffSpec :=
    bc_extendFnEnv_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      bc_wp_to_wpRoInd (lk_sf_v2_env_has_canon_iff_wp Γs1
        (hL1s hFind (by decide) (by decide)) (hL1s hIsSc (by decide) (by decide))
        (hL1s hTag (by decide) (by decide)) (hL1s hGet (by decide) (by decide))
        (hL1s hU8 (by decide) (by decide)) (hL1s hSc.1 (by decide) (by decide))
        (hL1s hSc.2.1 (by decide) (by decide)) (hL1s hSc.2.2.2.2.1 (by decide) (by decide))
        (hL1s hSc.2.2.2.2.2.1 (by decide) (by decide))) xs m Q hs
  have hL2s : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has g S → bcAdPostNames.contains g = false →
      (["lk_sf_v2_env_has_canon_eq", "lk_sf_v2_env_has_canon_iff"].contains g) = false →
      Γs2.Has g S := fun h hc hc2 =>
    bc_foldFnEnv_prev (fs := [lk_sf_v2_env_has_canon_eq, lk_sf_v2_env_has_canon_iff]) hxPre
      (hLpre h hc) (bc_not_mem_of_contains_false hc2)
  have hNe3 : Γs3.Has "lk_sf_v2_env_has_canon_nonempty" lkSfV2EnvHasCanonNonemptySpec :=
    bc_extendFnEnv_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      bc_wp_to_wpRoInd (lk_sf_v2_env_has_canon_nonempty_wp Γs2
        (hL2s hFind (by decide) (by decide)) (hL2s hIsSc (by decide) (by decide))
        (hL2s hTag (by decide) (by decide)) (hL2s hGet (by decide) (by decide))
        (hL2s hU8 (by decide) (by decide)) (hL2s hSc.1 (by decide) (by decide))
        (hL2s hSc.2.1 (by decide) (by decide)) (hL2s hSc.2.2.2.1 (by decide) (by decide))
        (hL2s hSc.2.2.2.2.1 (by decide) (by decide)) (hL2s hSc.2.2.2.2.2.1 (by decide) (by decide))
        (hL2s hSc.2.2.2.2.2.2.1 (by decide) (by decide))) xs m Q hs
  have hL3s : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has g S → bcAdPostNames.contains g = false →
      (["lk_sf_v2_env_has_canon_eq", "lk_sf_v2_env_has_canon_iff",
        "lk_sf_v2_env_has_canon_nonempty"].contains g) = false → Γs3.Has g S := fun h hc hc3 =>
    bc_foldFnEnv_prev (fs := [lk_sf_v2_env_has_canon_eq, lk_sf_v2_env_has_canon_iff,
      lk_sf_v2_env_has_canon_nonempty]) hxPre (hLpre h hc) (bc_not_mem_of_contains_false hc3)
  have hQt4 : Γs4.Has "lk_sf_v2_env_has_canon_quot_types" lkSfV2EnvHasCanonQuotTypesSpec :=
    bc_extendFnEnv_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      bc_wp_to_wpRoInd (lk_sf_v2_env_has_canon_quot_types_wp Γs3
        (hL3s hFind (by decide) (by decide)) (hL3s hIsSc (by decide) (by decide))
        (hL3s hTag (by decide) (by decide)) (hL3s hGet (by decide) (by decide))
        (hL3s hU8 (by decide) (by decide))) xs m Q hs
  have hL4s : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has g S → bcAdPostNames.contains g = false →
      (["lk_sf_v2_env_has_canon_eq", "lk_sf_v2_env_has_canon_iff",
        "lk_sf_v2_env_has_canon_nonempty", "lk_sf_v2_env_has_canon_quot_types"].contains g) =
          false → Γs4.Has g S := fun h hc hc4 =>
    bc_foldFnEnv_prev (fs := [lk_sf_v2_env_has_canon_eq, lk_sf_v2_env_has_canon_iff,
      lk_sf_v2_env_has_canon_nonempty, lk_sf_v2_env_has_canon_quot_types]) hxPre
      (hLpre h hc) (bc_not_mem_of_contains_false hc4)
  have hS3_5 : Γs5.Has "lk_sf_v2_check_std3_decl" lkSfV2CheckStd3DeclSpec :=
    bc_extendFnEnv_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      bc_wp_to_wpRoInd (lk_sf_v2_check_std3_decl_wp Γs4
        (bc_foldFnEnv_prev (fs := [lk_sf_v2_env_has_canon_eq, lk_sf_v2_env_has_canon_iff,
          lk_sf_v2_env_has_canon_nonempty, lk_sf_v2_env_has_canon_quot_types]) hxPre
          (bc_pre_not_in_adPost bc_adPost_split_preStd3 ro Ψ hxb hShortNm (by decide)) (by decide))
        (bc_foldFnEnv_prev (fs := [lk_sf_v2_env_has_canon_iff, lk_sf_v2_env_has_canon_nonempty,
          lk_sf_v2_env_has_canon_quot_types]) (extendFnEnv_xFree _ _ _ _) hEq1 (by decide))
        (bc_foldFnEnv_prev (fs := [lk_sf_v2_env_has_canon_nonempty,
          lk_sf_v2_env_has_canon_quot_types]) (extendFnEnv_xFree _ _ _ _) hIff2 (by decide))
        (bc_extendFnEnv_prev (extendFnEnv_xFree _ _ _ _) hNe3 (by decide))
        hQt4
        (hL4s (sfCanonΓL1_has_dec_reach RoState.empty hndRt) (by decide) (by decide))
        (hL4s hIsSc (by decide) (by decide))
        (hL4s (sfCanonΓL1_has_decl_kind RoState.empty hndRt) (by decide) (by decide))
        (hL4s hSc.2.2.2.2.2.2.2 (by decide) (by decide))
        (hL4s hGet (by decide) (by decide)) (hL4s hU8 (by decide) (by decide))
        (hL4s hSc.1 (by decide) (by decide)) (hL4s hSc.2.1 (by decide) (by decide))
        (hL4s hSc.2.2.1 (by decide) (by decide))
        (hL4s (sfCanonΓL1_has_decl_is_unsafe_induct RoState.empty hndRt) (by decide) (by decide))
        (hL4s (sfCanonΓL1_has_decl_induct_types RoState.empty hndRt) (by decide) (by decide))
        (hL4s (sfCanonΓL1_has_indtype_name RoState.empty hndRt) (by decide) (by decide))
        (hL4s (sfCanonΓL1_has_indtype_ctors RoState.empty hndRt) (by decide) (by decide))
        (hL4s (sfCanonΓL1_has_ctor_decl_name RoState.empty hndRt) (by decide) (by decide)))
        xs m Q hs
  have hS5Eq : foldFnEnv ro Ψ Γ0 (bcAdPostPreStd3 ++ lkSfV2Std3Src_fns) = Γs5 := by
    rw [foldFnEnv_append ro Ψ hxb]; rfl
  let ΓpreDH := foldFnEnv ro Ψ Γ0 bcAdPostPreDeclHooks
  have hS3PreDH : ΓpreDH.Has "lk_sf_v2_check_std3_decl" lkSfV2CheckStd3DeclSpec := by
    dsimp only [ΓpreDH, bcAdPostPreDeclHooks]; rw [foldFnEnv_append ro Ψ hxb, hS5Eq]
    exact bc_extendFnEnv_prev (extendFnEnv_xFree _ _ _ _) hS3_5 (by decide)
  have hAdPreDH : ΓpreDH.Has "lk_env_add_decl"
      (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec) := by
    have hSp : bcAdPostPreDeclHooks =
        lkAddDecl_fns ++ (lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
          lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]) := by
      dsimp only [bcAdPostPreDeclHooks, bcAdPostPreStd3]; simp only [List.append_assoc]
    have hNotRest : "lk_env_add_decl" ∉
        (lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
          lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]).map Fn.name := by
      have hnd := bc_adPost_nodup
      rw [bc_adPost_split_preDeclHooks, hSp, List.map_append, List.map_append,
        List.nodup_append, List.nodup_append] at hnd
      intro hm
      exact hnd.1.2.2 _ (List.mem_map_of_mem (f := Fn.name) (a := lk_env_add_decl)
        (by dsimp only [lkAddDecl_fns]
            repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem)) _ hm rfl
    dsimp only [ΓpreDH]; rw [hSp, foldFnEnv_append ro Ψ hxb]
    exact bc_foldFnEnv_prev (foldFnEnv_xFree _ _ _ _) (v2AdPost_has_env_add_decl_ext ro Ψ hxb hL1)
      hNotRest
  have hGdPreDH : ΓpreDH.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec :=
    bc_pre_not_in_adPost bc_adPost_split_preDeclHooks ro Ψ hxb hGd (by decide)
  have hMalPreDH : ΓpreDH.Has "c0_mheap_malloc" c0MheapMallocSpec :=
    bc_pre_not_in_adPost bc_adPost_split_preDeclHooks ro Ψ hxb
      (hL1Has (sfCanonΓL1_has_mheap_malloc RoState.empty hndRt)) (by decide)
  have hFreePreDH : ΓpreDH.Has "c0_mheap_free" c0MheapFreeSpec :=
    bc_pre_not_in_adPost bc_adPost_split_preDeclHooks ro Ψ hxb
      (hL1Has (sfCanonΓL1_has_mheap_free RoState.empty hndRt)) (by decide)
  have hAdM := lkEnvAddDeclExtSpec_mono Ψ lkExprCheckStructuralSafeSpec_mono
    lkEnvUpdateCleanSingleSafeSpec_mono lkEnvAddQuotSafeSpec_mono
  have hDeclM := lkSfV2CheckDeclHooksSpec_mono (ro := ro) lkSfV2DeclDepthNoMDataSpec_mono
    lkSfV2CheckStd3DeclSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 hAdM
  let Γdh := extendFnEnv ro Ψ ΓpreDH lk_sf_v2_check_decl_hooks
  have hDH : Γdh.Has "lk_sf_v2_check_decl_hooks"
      (lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
        c0MheapMallocSpec c0MheapFreeSpec
        (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
          lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)) :=
    bc_extendFnEnv_self (bc_specMono_xFree hDeclM) fun xs m Q hs =>
      lk_sf_v2_check_decl_hooks_wp ro ΓpreDH Ψ lkSfV2DeclDepthNoMDataSpec_mono
        lkSfV2CheckStd3DeclSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 hAdM
        hGdPreDH hS3PreDH hMalPreDH hFreePreDH hAdPreDH xs m Q _ hs
  have hTailSplit : lkSfV2AdPostFns =
      bcAdPostPreDeclHooks ++ lk_sf_v2_check_decl_hooks :: lkSfV2EntrySrc_fns.drop 2 := by
    have hEnt : lkSfV2EntrySrc_fns =
        [lk_sf_v2_accel_cb] ++ lk_sf_v2_check_decl_hooks :: lkSfV2EntrySrc_fns.drop 2 := rfl
    dsimp only [lkSfV2AdPostFns, bcAdPostPreDeclHooks, bcAdPostPreStd3]
    conv => lhs; rw [hEnt]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hDrop1 : (lkSfV2EntrySrc_fns.drop 1).map Fn.name =
      ["lk_sf_v2_check_decl_hooks", "lk_sf_v2_check_decl", "lk_sf_v2_check_decls_hooks",
       "lk_sf_v2_check_decls", "lk_sf_v2_check_file_from_empty", "lk_sf_v2_check_decls_native",
       "lk_sf_v2_check_file_native", "lk_sf_v2_check_file_mode_v_with_jit",
       "lk_sf_v2_check_file_mode_v", "lk_sf_v2_run_arena_decoded", "lk_sf_v2_check_arena_native",
       "lk_sf_v2_check_single_file_std3"] := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [bc_adPost_split_preDeclHooks, foldFnEnv_append ro Ψ hxb]
    exact bc_foldFnEnv_prev (foldFnEnv_xFree _ _ _ _) hS3PreDH (by rw [hDrop1]; decide)
  · rw [bc_adPost_split_preDeclHooks, foldFnEnv_append ro Ψ hxb]
    exact bc_foldFnEnv_prev (foldFnEnv_xFree _ _ _ _) hAdPreDH (by rw [hDrop1]; decide)
  · rw [hTailSplit, foldFnEnv_append ro Ψ hxb]
    change (foldFnEnv ro Ψ Γdh (lkSfV2EntrySrc_fns.drop 2)).Has "lk_sf_v2_check_decl_hooks" _
    exact bc_foldFnEnv_prev (extendFnEnv_xFree _ _ _ _) hDH (bc_adPost_nodup_split hTailSplit)

/-- Prefix-level `lk_sf_v2_check_decl_hooks` lifter at `lkSfV2AdPostPreDeclsHooks` (feeding
`v2AdPost_has_all_driver_wrappers` directly with `0` `hDeclOut` hypotheses!). -/
theorem v2AdPost_preDeclsHooks_has_check_decl_hooks (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec) :
    (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclsHooks).Has "lk_sf_v2_check_decl_hooks"
      (lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
        c0MheapMallocSpec c0MheapFreeSpec
        (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
          lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)) := by
  have hMain := v2AdPost_has_std3_and_check_decl_hooks ro Ψ hxb hL1 hShortNm hGd
  have hDrop3 : (lkSfV2EntrySrc_fns.drop 3).map Fn.name =
      ["lk_sf_v2_check_decls_hooks", "lk_sf_v2_check_decls", "lk_sf_v2_check_file_from_empty",
       "lk_sf_v2_check_decls_native", "lk_sf_v2_check_file_native",
       "lk_sf_v2_check_file_mode_v_with_jit", "lk_sf_v2_check_file_mode_v",
       "lk_sf_v2_run_arena_decoded", "lk_sf_v2_check_arena_native",
       "lk_sf_v2_check_single_file_std3"] := rfl
  intro xs m Q X hs
  have hfin := hMain.2.2 xs m Q X hs
  rw [bc_adPost_split_preDeclsHooks, foldFnEnv_append ro Ψ hxb,
    foldFnEnv_eq_of_not_mem (by rw [hDrop3]; decide)] at hfin
  exact foldFnEnv_xFree ro Ψ Γ0 lkSfV2AdPostPreDeclsHooks _ _ _ _ _ _ _ X hfin

/-- **Arch-Free Complete Acyclic V2 Driver-Wrapper Chain (`0` `hWrap`!):**
discharges ALL `7` acyclic V2 driver wrappers (`lk_sf_v2_check_decl_hooks` →
`lk_sf_v2_check_decls_hooks` → `lk_sf_v2_check_file_from_empty` →
`lk_sf_v2_check_file_mode_v_with_jit` → `lk_sf_v2_run_arena_decoded` →
`lk_sf_v2_check_arena_native` → `lk_sf_v2_check_single_file_std3`) directly inside
`foldFnEnv ro Ψ Γ0 lkSfV2AdPostFns` for ANY exit-free `Γ0` providing Layer-1 + lifecycle
(`lk_tc_state_init`, `lk_tc_state_destroy`, `lk_cpp0_accel_hooks_init`, `RoDisj` callees)! -/
theorem v2AdPost_has_all_driver_wrappers (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    {S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hxb : EnvXFree Γ0) (hDeclM : SpecMono S_decl)
    (hDeclAt : (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclsHooks).Has "lk_sf_v2_check_decl_hooks"
      S_decl)
    (hMal : Γ0.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ0.Has "c0_mheap_free" c0MheapFreeSpec)
    (hEnvInit : Γ0.Has "lk_env_init" sfEnvInitSpec)
    (hEnvDest : Γ0.Has "lk_env_destroy" lkEnvDestroyExtSpec)
    (hStInit : Γ0.Has "lk_tc_state_init" lkTcStateInitExtSpec)
    (hStDest : Γ0.Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec)
    (hHkInit : Γ0.Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec)
    (hRtInit : Γ0.Has "lk_rt_init" (lkSfV2RoDisjSpec ro.mem lkRtInitSpec))
    (hAddReg : Γ0.Has "lk_rt_add_region" (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec))
    (hRtDest : Γ0.Has "lk_rt_destroy" lkRtDestroySpec)
    (hMalRo : Γ0.Has "c0_mheap_malloc" (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec))
    (hDecFile : Γ0.Has "lk_sf_decode_file"
      (lkSfV2RoDisjSpec ro.mem (univDecodeFileSpec lkDecodeModel)))
    (hDecShort : Γ0.Has "lk_sf_decode_file" sfDecodeFileShortSpec)
    (hDecMv : Γ0.Has "lk_sf_decode_mode_v_blob"
      (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel)))
    (hFreeMv : Γ0.Has "lk_sf_free_mode_v_spec" (univFreeModeVSpecSpec lkDecodeModel))
    (hFreeArr : Γ0.Has "lk_sf_free_obj_array" (univFreeObjArraySpec lkDecodeModel)) :
    let Γfin := foldFnEnv ro Ψ Γ0 lkSfV2AdPostFns
    let S_declsH := lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec
      lkTcStateInitExtSpec lkTcStateDestroyExtSpec S_decl
    let S_file := lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec
      sfEnvInitSpec lkEnvDestroyExtSpec S_declsH
    let S_modeV := lkSfV2CheckFileModeVWithJitSpec ro
      (lkSfV2NativeBinTablePtrRoSpec ro) (lkSfV2NativeBinTableCountRoSpec ro)
      c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec lkTcStateDestroyExtSpec
      lkCpp0AccelHooksInitSpec S_file
    let S_run := lkSfV2RunArenaDecodedSpec ro
      (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) c0MheapFreeSpec
      (lkSfV2RoDisjSpec ro.mem (univDecodeFileSpec lkDecodeModel))
      (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel))
      S_modeV S_file (univFreeModeVSpecSpec lkDecodeModel) (univFreeObjArraySpec lkDecodeModel)
    let S_runShort := lkSfV2RunArenaDecodedSpec ro
      (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) c0MheapFreeSpec sfDecodeFileShortSpec
      (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
      (fun _ _ _ _ => False) (fun _ _ _ _ => False)
    let S_arena := lkSfCheckArenaNativeSpec
      (lkSfV2RoDisjSpec ro.mem lkRtInitSpec) (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec)
      S_run lkRtDestroySpec
    let S_arenaShort := lkSfCheckArenaNativeSpec
      (lkSfV2RoDisjSpec ro.mem lkRtInitSpec) (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec)
      S_runShort lkRtDestroySpec
    Γfin.Has "lk_sf_v2_check_single_file_std3"
      (lkSfV2CheckSingleFileStd3Spec
        (lkSfV2BuiltinMvLenRoSpec ro) (lkSfV2BuiltinMvPtrRoSpec ro) S_arena) ∧
    Γfin.Has "lk_sf_v2_check_single_file_std3"
      (lkSfV2CheckSingleFileStd3Spec
        (lkSfV2BuiltinMvLenRoSpec ro) (lkSfV2BuiltinMvPtrRoSpec ro) S_arenaShort) := by
  intro Γfin S_declsH S_file S_modeV S_run S_runShort S_arena S_arenaShort
  have hDeclsM := lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    lkTcStateInitExtSpec_mono lkTcStateDestroyExtSpec_mono hDeclM
  have hFileM := lkSfCheckFileFromEmptySpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    sfEnvInitSpec_mono_d2 lkEnvDestroyExtSpec_mono hDeclsM
  have hMvM := @lkSfV2CheckFileModeVWithJitSpec_mono ro _ _ _ _ _ _ _ _ (bc_tblPtr_mono ro)
    (bc_tblCnt_mono ro) c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    lkTcStateInitExtSpec_mono lkTcStateDestroyExtSpec_mono lkCpp0AccelHooksInitSpec_mono_m hFileM
  have hDecFM : SpecMono (lkSfV2RoDisjSpec ro.mem (univDecodeFileSpec lkDecodeModel)) :=
    lkSfV2RoDisjSpec_mono ro.mem fun _ _ _ _ _ _ h hi => univDecodeFileSpec_mono _ _ _ _ _ _ _ h hi
  have hDecMvM : SpecMono (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel)) :=
    lkSfV2RoDisjSpec_mono ro.mem fun _ _ _ _ _ _ h hi =>
      univDecodeModeVBlobRoSpec_mono _ _ _ _ _ _ _ _ h hi
  have hFmM : SpecMono (univFreeModeVSpecSpec lkDecodeModel) :=
    fun _ _ _ _ _ _ h hi => univFreeModeVSpecSpec_mono _ _ _ _ _ _ _ h hi
  have hFaM : SpecMono (univFreeObjArraySpec lkDecodeModel) :=
    fun _ _ _ _ _ _ h hi => univFreeObjArraySpec_mono _ _ _ _ _ _ _ h hi
  have hShM : SpecMono sfDecodeFileShortSpec :=
    fun _ _ _ _ _ _ h hi => sfDecodeFileShortSpec_mono _ _ _ _ _ _ h hi
  have hRunM := lkSfV2RunArenaDecodedSpec_mono (ro := ro)
    (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2) c0MheapFreeSpec_mono_d2
    hDecFM hDecMvM hMvM hFileM hFmM hFaM
  have hRunSM := lkSfV2RunArenaDecodedSpec_mono (ro := ro)
    (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2) c0MheapFreeSpec_mono_d2 hShM
    (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ _ _ h _ => False.elim h)
    (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ _ _ h _ => False.elim h)
    (fun _ _ _ _ _ _ h _ => False.elim h)
  have hArM := bc_arenaSpec_mono
    (lkSfV2RoDisjSpec_mono ro.mem lkRtInitSpec_mono_d2)
    (lkSfV2RoDisjSpec_mono ro.mem lkRtAddRegionSpec_mono_d2) hRunM lkRtDestroySpec_mono_d2
  have hArSM := bc_arenaSpec_mono
    (lkSfV2RoDisjSpec_mono ro.mem lkRtInitSpec_mono_d2)
    (lkSfV2RoDisjSpec_mono ro.mem lkRtAddRegionSpec_mono_d2) hRunSM lkRtDestroySpec_mono_d2
  have hStdM := lkSfV2CheckSingleFileStd3Spec_mono (bc_mvLen_mono ro) (bc_mvPtr_mono ro) hArM
  have hStdSM := lkSfV2CheckSingleFileStd3Spec_mono (bc_mvLen_mono ro) (bc_mvPtr_mono ro) hArSM
  let Γ1 := foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclsHooks
  have hDecls1 : (foldFnEnv ro Ψ Γ0 bcAdPostPreFileEmpty).Has "lk_sf_v2_check_decls_hooks"
      (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
        lkTcStateDestroyExtSpec S_decl) := by
    dsimp only [bcAdPostPreFileEmpty]; rw [foldFnEnv_append ro Ψ hxb]
    refine bc_extendFnEnv_prev (extendFnEnv_xFree _ _ _ _) ?_ (by decide)
    exact bc_extendFnEnv_self (bc_specMono_xFree hDeclsM) fun xs m Q hs =>
      lk_sf_v2_check_decls_hooks_wp ro Γ1 Ψ c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
        lkTcStateInitExtSpec_mono lkTcStateDestroyExtSpec_mono hDeclM
        (bc_pre_not_in_adPost bc_adPost_split_preDeclsHooks ro Ψ hxb hMal (by decide))
        (bc_pre_not_in_adPost bc_adPost_split_preDeclsHooks ro Ψ hxb hFree (by decide))
        (bc_pre_not_in_adPost bc_adPost_split_preDeclsHooks ro Ψ hxb hStInit (by decide))
        (bc_pre_not_in_adPost bc_adPost_split_preDeclsHooks ro Ψ hxb hStDest (by decide))
        hDeclAt xs m Q _ hs
  let Γ2 := foldFnEnv ro Ψ Γ0 bcAdPostPreFileEmpty
  have hFile2 : (foldFnEnv ro Ψ Γ0 bcAdPostPreModeV).Has "lk_sf_v2_check_file_from_empty"
      (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
        lkEnvDestroyExtSpec (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec
          lkTcStateInitExtSpec lkTcStateDestroyExtSpec S_decl)) := by
    dsimp only [bcAdPostPreModeV]; rw [foldFnEnv_append ro Ψ hxb]
    refine bc_foldFnEnv_prev (fs := [lk_sf_v2_check_decls_native, lk_sf_v2_check_file_native])
      (extendFnEnv_xFree _ _ _ _) ?_ (by decide)
    exact bc_extendFnEnv_self (bc_specMono_xFree hFileM) fun xs m Q hs =>
      lk_sf_v2_check_file_from_empty_wp ro Γ2 Ψ c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
        sfEnvInitSpec_mono_d2 lkEnvDestroyExtSpec_mono hDeclsM
        (bc_pre_not_in_adPost bc_adPost_split_preFileEmpty ro Ψ hxb hMal (by decide))
        (bc_pre_not_in_adPost bc_adPost_split_preFileEmpty ro Ψ hxb hFree (by decide))
        (bc_pre_not_in_adPost bc_adPost_split_preFileEmpty ro Ψ hxb hEnvInit (by decide))
        (bc_pre_not_in_adPost bc_adPost_split_preFileEmpty ro Ψ hxb hEnvDest (by decide))
        hDecls1 xs m Q _ hs
  have hPicIn : ∀ (pre : List Fn) (f : Fn) (suf : List Fn) {S : Spec f.as f.rs},
      f.name ∉ suf.map Fn.name → S.XFree →
      (∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
        Func.wpRoInd ro (foldFnEnv ro Ψ Γ0 pre) Ψ f.body xs m Q (fun _ _ _ _ => False)) →
      (foldFnEnv ro Ψ Γ0 (pre ++ f :: suf)).Has f.name S := fun pre f suf {_} hns hxf hwp => by
    rw [foldFnEnv_append ro Ψ hxb]
    dsimp only [foldFnEnv]
    exact bc_foldFnEnv_prev (extendFnEnv_xFree _ _ _ _) (bc_extendFnEnv_self hxf hwp) hns
  let pRo0 := lkAddDecl_fns ++ lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns
  have hTblPtr2 : (foldFnEnv ro Ψ Γ0 bcAdPostPreModeV).Has
      "lk_sf_v2_native_bin_table_ptr" (lkSfV2NativeBinTablePtrRoSpec ro) := by
    let suf := [lk_sf_v2_native_bin_table_count, lk_sf_v2_builtin_mv_ptr,
      lk_sf_v2_builtin_mv_len] ++ lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns.take 8
    have hEnt8 : lkSfV2EntrySrc_fns.take 8 =
        [lk_sf_v2_accel_cb] ++ [lk_sf_v2_check_decl_hooks, lk_sf_v2_check_decl] ++
        [lk_sf_v2_check_decls_hooks, lk_sf_v2_check_decls] ++
        [lk_sf_v2_check_file_from_empty, lk_sf_v2_check_decls_native,
          lk_sf_v2_check_file_native] := rfl
    have hSp : bcAdPostPreModeV = pRo0 ++ lk_sf_v2_native_bin_table_ptr :: suf := by
      dsimp only [bcAdPostPreModeV, bcAdPostPreFileEmpty, lkSfV2AdPostPreDeclsHooks,
        bcAdPostPreDeclHooks, bcAdPostPreStd3, pRo0, suf, lkSfV2NbRoAccessor_fns]
      rw [hEnt8]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hFull : lkSfV2AdPostFns = pRo0 ++ lk_sf_v2_native_bin_table_ptr ::
        (suf ++ lkSfV2EntrySrc_fns.drop 8) := by
      rw [bc_adPost_split_preModeV, hSp, List.append_assoc, List.cons_append]
    rw [hSp]
    exact hPicIn _ _ _
      (fun hm => bc_adPost_nodup_split hFull (List.map_append .. ▸ List.mem_append_left _ hm))
      (bc_specMono_xFree (bc_tblPtr_mono ro))
      (fun xs m Q hs => lk_sf_v2_native_bin_table_ptr_wpRoInd ro _ _ xs m Q _ hs)
  have hTblCnt2 : (foldFnEnv ro Ψ Γ0 bcAdPostPreModeV).Has
      "lk_sf_v2_native_bin_table_count" (lkSfV2NativeBinTableCountRoSpec ro) := by
    let suf := [lk_sf_v2_builtin_mv_ptr, lk_sf_v2_builtin_mv_len] ++
      lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns.take 8
    have hEnt8 : lkSfV2EntrySrc_fns.take 8 =
        [lk_sf_v2_accel_cb] ++ [lk_sf_v2_check_decl_hooks, lk_sf_v2_check_decl] ++
        [lk_sf_v2_check_decls_hooks, lk_sf_v2_check_decls] ++
        [lk_sf_v2_check_file_from_empty, lk_sf_v2_check_decls_native,
          lk_sf_v2_check_file_native] := rfl
    have hSp : bcAdPostPreModeV = (pRo0 ++ [lk_sf_v2_native_bin_table_ptr]) ++
        lk_sf_v2_native_bin_table_count :: suf := by
      dsimp only [bcAdPostPreModeV, bcAdPostPreFileEmpty, lkSfV2AdPostPreDeclsHooks,
        bcAdPostPreDeclHooks, bcAdPostPreStd3, pRo0, suf, lkSfV2NbRoAccessor_fns]
      rw [hEnt8]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hFull : lkSfV2AdPostFns = (pRo0 ++ [lk_sf_v2_native_bin_table_ptr]) ++
        lk_sf_v2_native_bin_table_count :: (suf ++ lkSfV2EntrySrc_fns.drop 8) := by
      rw [bc_adPost_split_preModeV, hSp, List.append_assoc, List.cons_append]
    rw [hSp]
    exact hPicIn _ _ _
      (fun hm => bc_adPost_nodup_split hFull (List.map_append .. ▸ List.mem_append_left _ hm))
      (bc_specMono_xFree (bc_tblCnt_mono ro))
      (fun xs m Q hs => lk_sf_v2_native_bin_table_count_wpRoInd ro _ _ xs m Q _ hs)
  let Γ3 := foldFnEnv ro Ψ Γ0 bcAdPostPreModeV
  have hMv3 : (foldFnEnv ro Ψ Γ0 bcAdPostPreRunArena).Has
      "lk_sf_v2_check_file_mode_v_with_jit" S_modeV := by
    dsimp only [bcAdPostPreRunArena]; rw [foldFnEnv_append ro Ψ hxb]
    refine bc_extendFnEnv_prev (extendFnEnv_xFree _ _ _ _) ?_ (by decide)
    exact bc_extendFnEnv_self (bc_specMono_xFree hMvM) fun xs m Q hs =>
      lk_sf_v2_check_file_mode_v_with_jit_wp ro Γ3 Ψ (bc_tblPtr_mono ro) (bc_tblCnt_mono ro)
        c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 lkTcStateInitExtSpec_mono
        lkTcStateDestroyExtSpec_mono lkCpp0AccelHooksInitSpec_mono_m hFileM
        hTblPtr2 hTblCnt2
        (bc_pre_not_in_adPost bc_adPost_split_preModeV ro Ψ hxb hMal (by decide))
        (bc_pre_not_in_adPost bc_adPost_split_preModeV ro Ψ hxb hFree (by decide))
        (bc_pre_not_in_adPost bc_adPost_split_preModeV ro Ψ hxb hStInit (by decide))
        (bc_pre_not_in_adPost bc_adPost_split_preModeV ro Ψ hxb hStDest (by decide))
        (bc_pre_not_in_adPost bc_adPost_split_preModeV ro Ψ hxb hHkInit (by decide))
        hFile2 xs m Q _ hs
  have hFile3 : (foldFnEnv ro Ψ Γ0 bcAdPostPreRunArena).Has "lk_sf_v2_check_file_from_empty"
      S_file := by
    dsimp only [bcAdPostPreRunArena]; rw [foldFnEnv_append ro Ψ hxb]
    exact bc_foldFnEnv_prev (foldFnEnv_xFree _ _ _ _) hFile2 (by decide)
  let Γ4 := foldFnEnv ro Ψ Γ0 bcAdPostPreRunArena
  have hRun4 : (foldFnEnv ro Ψ Γ0 bcAdPostPreArena).Has "lk_sf_v2_run_arena_decoded" S_run := by
    dsimp only [bcAdPostPreArena]; rw [foldFnEnv_append ro Ψ hxb]
    exact bc_extendFnEnv_self (bc_specMono_xFree hRunM) fun xs m Q hs =>
      lk_sf_v2_run_arena_decoded_wp ro Γ4 Ψ (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2)
        c0MheapFreeSpec_mono_d2 hDecFM hDecMvM hMvM hFileM hFmM hFaM
        (bc_pre_not_in_adPost bc_adPost_split_preRunArena ro Ψ hxb hMalRo (by decide))
        (bc_pre_not_in_adPost bc_adPost_split_preRunArena ro Ψ hxb hFree (by decide))
        (bc_pre_not_in_adPost bc_adPost_split_preRunArena ro Ψ hxb hDecFile (by decide))
        (bc_pre_not_in_adPost bc_adPost_split_preRunArena ro Ψ hxb hDecMv (by decide))
        hMv3 hFile3
        (bc_pre_not_in_adPost bc_adPost_split_preRunArena ro Ψ hxb hFreeMv (by decide))
        (bc_pre_not_in_adPost bc_adPost_split_preRunArena ro Ψ hxb hFreeArr (by decide))
        xs m Q _ hs
  have hRun4S : (foldFnEnv ro Ψ Γ0 bcAdPostPreArena).Has "lk_sf_v2_run_arena_decoded"
      S_runShort := by
    dsimp only [bcAdPostPreArena]; rw [foldFnEnv_append ro Ψ hxb]
    exact bc_extendFnEnv_self (bc_specMono_xFree hRunSM) fun xs m Q hs =>
      lk_sf_v2_run_arena_decoded_wp ro Γ4 Ψ (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2)
        c0MheapFreeSpec_mono_d2 hShM (fun _ _ _ _ _ _ h _ => False.elim h)
        (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ _ _ h _ => False.elim h)
        (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ _ _ h _ => False.elim h)
        (bc_pre_not_in_adPost bc_adPost_split_preRunArena ro Ψ hxb hMalRo (by decide))
        (bc_pre_not_in_adPost bc_adPost_split_preRunArena ro Ψ hxb hFree (by decide))
        (bc_pre_not_in_adPost bc_adPost_split_preRunArena ro Ψ hxb hDecShort (by decide))
        (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
        (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
        (fun _ _ _ _ h => False.elim h) xs m Q _ hs
  let Γ5 := foldFnEnv ro Ψ Γ0 bcAdPostPreArena
  have hAr5 : (foldFnEnv ro Ψ Γ0 bcAdPostPreStd3Entry).Has "lk_sf_v2_check_arena_native"
      S_arena := by
    dsimp only [bcAdPostPreStd3Entry]; rw [foldFnEnv_append ro Ψ hxb]
    exact bc_extendFnEnv_self (bc_specMono_xFree hArM) fun xs m Q hs =>
      lk_sf_v2_check_arena_native_wp ro Γ5 Ψ
        (lkSfV2RoDisjSpec_mono ro.mem lkRtInitSpec_mono_d2)
        (lkSfV2RoDisjSpec_mono ro.mem lkRtAddRegionSpec_mono_d2) hRunM lkRtDestroySpec_mono_d2
        (bc_pre_not_in_adPost bc_adPost_split_preArena ro Ψ hxb hRtInit (by decide))
        (bc_pre_not_in_adPost bc_adPost_split_preArena ro Ψ hxb hAddReg (by decide))
        hRun4
        (bc_pre_not_in_adPost bc_adPost_split_preArena ro Ψ hxb hRtDest (by decide))
        xs m Q _ hs
  have hAr5S : (foldFnEnv ro Ψ Γ0 bcAdPostPreStd3Entry).Has "lk_sf_v2_check_arena_native"
      S_arenaShort := by
    dsimp only [bcAdPostPreStd3Entry]; rw [foldFnEnv_append ro Ψ hxb]
    exact bc_extendFnEnv_self (bc_specMono_xFree hArSM) fun xs m Q hs =>
      lk_sf_v2_check_arena_native_wp ro Γ5 Ψ
        (lkSfV2RoDisjSpec_mono ro.mem lkRtInitSpec_mono_d2)
        (lkSfV2RoDisjSpec_mono ro.mem lkRtAddRegionSpec_mono_d2) hRunSM lkRtDestroySpec_mono_d2
        (bc_pre_not_in_adPost bc_adPost_split_preArena ro Ψ hxb hRtInit (by decide))
        (bc_pre_not_in_adPost bc_adPost_split_preArena ro Ψ hxb hAddReg (by decide))
        hRun4S
        (bc_pre_not_in_adPost bc_adPost_split_preArena ro Ψ hxb hRtDest (by decide))
        xs m Q _ hs
  have hMvPtr5 : (foldFnEnv ro Ψ Γ0 bcAdPostPreStd3Entry).Has
      "lk_sf_v2_builtin_mv_ptr" (lkSfV2BuiltinMvPtrRoSpec ro) := by
    let suf := [lk_sf_v2_builtin_mv_len] ++ lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns.take 12
    have hEnt12 : lkSfV2EntrySrc_fns.take 12 =
        [lk_sf_v2_accel_cb] ++ [lk_sf_v2_check_decl_hooks, lk_sf_v2_check_decl] ++
        [lk_sf_v2_check_decls_hooks, lk_sf_v2_check_decls] ++
        [lk_sf_v2_check_file_from_empty, lk_sf_v2_check_decls_native,
          lk_sf_v2_check_file_native] ++
        [lk_sf_v2_check_file_mode_v_with_jit, lk_sf_v2_check_file_mode_v] ++
        [lk_sf_v2_run_arena_decoded] ++ [lk_sf_v2_check_arena_native] := rfl
    have hSp : bcAdPostPreStd3Entry =
        (pRo0 ++ [lk_sf_v2_native_bin_table_ptr, lk_sf_v2_native_bin_table_count]) ++
        lk_sf_v2_builtin_mv_ptr :: suf := by
      dsimp only [bcAdPostPreStd3Entry, bcAdPostPreArena, bcAdPostPreRunArena, bcAdPostPreModeV,
        bcAdPostPreFileEmpty, lkSfV2AdPostPreDeclsHooks, bcAdPostPreDeclHooks, bcAdPostPreStd3,
        pRo0, suf, lkSfV2NbRoAccessor_fns]
      rw [hEnt12]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hFull : lkSfV2AdPostFns =
        (pRo0 ++ [lk_sf_v2_native_bin_table_ptr, lk_sf_v2_native_bin_table_count]) ++
        lk_sf_v2_builtin_mv_ptr :: (suf ++ [lk_sf_v2_check_single_file_std3]) := by
      rw [bc_adPost_eq_full, hSp, List.append_assoc, List.cons_append]
    rw [hSp]
    exact hPicIn _ _ _
      (fun hm => bc_adPost_nodup_split hFull (List.map_append .. ▸ List.mem_append_left _ hm))
      (bc_specMono_xFree (bc_mvPtr_mono ro))
      (fun xs m Q hs => lk_sf_v2_builtin_mv_ptr_wpRoInd ro _ _ xs m Q _ hs)
  have hMvLen5 : (foldFnEnv ro Ψ Γ0 bcAdPostPreStd3Entry).Has
      "lk_sf_v2_builtin_mv_len" (lkSfV2BuiltinMvLenRoSpec ro) := by
    let suf := lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns.take 12
    have hEnt12 : lkSfV2EntrySrc_fns.take 12 =
        [lk_sf_v2_accel_cb] ++ [lk_sf_v2_check_decl_hooks, lk_sf_v2_check_decl] ++
        [lk_sf_v2_check_decls_hooks, lk_sf_v2_check_decls] ++
        [lk_sf_v2_check_file_from_empty, lk_sf_v2_check_decls_native,
          lk_sf_v2_check_file_native] ++
        [lk_sf_v2_check_file_mode_v_with_jit, lk_sf_v2_check_file_mode_v] ++
        [lk_sf_v2_run_arena_decoded] ++ [lk_sf_v2_check_arena_native] := rfl
    have hSp : bcAdPostPreStd3Entry =
        (pRo0 ++ [lk_sf_v2_native_bin_table_ptr, lk_sf_v2_native_bin_table_count,
          lk_sf_v2_builtin_mv_ptr]) ++ lk_sf_v2_builtin_mv_len :: suf := by
      dsimp only [bcAdPostPreStd3Entry, bcAdPostPreArena, bcAdPostPreRunArena, bcAdPostPreModeV,
        bcAdPostPreFileEmpty, lkSfV2AdPostPreDeclsHooks, bcAdPostPreDeclHooks, bcAdPostPreStd3,
        pRo0, suf, lkSfV2NbRoAccessor_fns]
      rw [hEnt12]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hFull : lkSfV2AdPostFns =
        (pRo0 ++ [lk_sf_v2_native_bin_table_ptr, lk_sf_v2_native_bin_table_count,
          lk_sf_v2_builtin_mv_ptr]) ++
        lk_sf_v2_builtin_mv_len :: (suf ++ [lk_sf_v2_check_single_file_std3]) := by
      rw [bc_adPost_eq_full, hSp, List.append_assoc, List.cons_append]
    rw [hSp]
    exact hPicIn _ _ _
      (fun hm => bc_adPost_nodup_split hFull (List.map_append .. ▸ List.mem_append_left _ hm))
      (bc_specMono_xFree (bc_mvLen_mono ro))
      (fun xs m Q hs => lk_sf_v2_builtin_mv_len_wpRoInd ro _ _ xs m Q _ hs)
  let Γ6 := foldFnEnv ro Ψ Γ0 bcAdPostPreStd3Entry
  refine ⟨?_, ?_⟩
  · dsimp only [Γfin]; rw [bc_adPost_eq_full, foldFnEnv_append ro Ψ hxb]
    exact bc_extendFnEnv_self (bc_specMono_xFree hStdM) fun xs m Q hs =>
      lk_sf_v2_check_single_file_std3_wp ro Γ6 Ψ (bc_mvLen_mono ro) (bc_mvPtr_mono ro) hArM
        hMvLen5 hMvPtr5 hAr5 xs m Q _ hs
  · dsimp only [Γfin]; rw [bc_adPost_eq_full, foldFnEnv_append ro Ψ hxb]
    exact bc_extendFnEnv_self (bc_specMono_xFree hStdSM) fun xs m Q hs =>
      lk_sf_v2_check_single_file_std3_wp ro Γ6 Ψ (bc_mvLen_mono ro) (bc_mvPtr_mono ro) hArSM
        hMvLen5 hMvPtr5 hAr5S xs m Q _ hs

/-- **Zero-`hWrap` & Zero-`hMvPtrNe` Top-Level `lk_sf_v2_check_single_file_std3` Spec:**
discharges `lk_sf_v2_check_single_file_std3` directly inside `foldFnEnv ro Ψ Γ0 lkSfV2AdPostFns`
for BOTH `mvPtr ≠ 0#64` (Mode-V) AND `mvPtr = 0#64` (plain), with ZERO `hWrap` and ZERO
`hMvPtrNe`! -/
theorem v2AdPost_std3_arenaSpecLiftNoWrap_dom_noWrap_noMvNe (ro : RoState) (Ψ : CodeSpecEnv)
    {Γ0 : Env} {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {entries : List NativeBinTableEntry} {pCb pExec : BitVec 64} {slabLen maxArena : Nat}
    (hxb : EnvXFree Γ0) (hInM : SpecMono S_declIn) (hOutM : SpecMono S_declOut)
    (hDeclAt : (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclsHooks).Has "lk_sf_v2_check_decl_hooks"
      S_declOut)
    (hMal : Γ0.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ0.Has "c0_mheap_free" c0MheapFreeSpec)
    (hEnvInit : Γ0.Has "lk_env_init" sfEnvInitSpec)
    (hEnvDest : Γ0.Has "lk_env_destroy" lkEnvDestroyExtSpec)
    (hStInit : Γ0.Has "lk_tc_state_init" lkTcStateInitExtSpec)
    (hStDest : Γ0.Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec)
    (hHkInit : Γ0.Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec)
    (hRtInit : Γ0.Has "lk_rt_init" (lkSfV2RoDisjSpec ro.mem lkRtInitSpec))
    (hAddReg : Γ0.Has "lk_rt_add_region" (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec))
    (hRtDest : Γ0.Has "lk_rt_destroy" lkRtDestroySpec)
    (hMalRo : Γ0.Has "c0_mheap_malloc" (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec))
    (hDecFile : Γ0.Has "lk_sf_decode_file"
      (lkSfV2RoDisjSpec ro.mem (univDecodeFileSpec lkDecodeModel)))
    (hDecShort : Γ0.Has "lk_sf_decode_file" sfDecodeFileShortSpec)
    (hDecMv : Γ0.Has "lk_sf_decode_mode_v_blob"
      (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel)))
    (hFreeMv : Γ0.Has "lk_sf_free_mode_v_spec" (univFreeModeVSpecSpec lkDecodeModel))
    (hFreeArr : Γ0.Has "lk_sf_free_obj_array" (univFreeObjArraySpec lkDecodeModel))
    (hconf : RoConformsAt (lkSfV2FullModWithRodata "lk_sf_native_bin_table" entries) ro)
    (hEntLe : entries.length ≤ 1024)
    (hCb : ro.codeAddr "lk_sf_v2_accel_cb" = some pCb)
    (hEx : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hSlabFit : slabLen < 2 ^ 64) (hArenaFit : maxArena < 2 ^ 64)
    (hStepPlainSafe : ∀ slabPtr,
      SfDeclStepTotalSafe S_declIn (fun _ => True) sfSafeEnvInv sfSafeTcInv bagEmpty slabPtr 0#64
        sfPlainHookInv (fun _ => False))
    (hStepPlainSound : ∀ slabPtr envRaw stRaw declsPtr : BitVec 64,
      lkSfV2LoopStepSoundCastB sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr 0#64)
    (hStepMvSafe : ∀ (slabPtr nbTbl blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        ro.addr "lk_sf_native_bin_table" = some nbTbl →
        blk ≠ 0#64 → univDecodeModeVBlobPure mv_kissat = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe S_declIn (fun _ => True) sfSafeEnvInv sfSafeTcInv
          (sfModeVRootsBag rsl ev roH pm cw cs pes) slabPtr (blk + 400#64)
          (lkSfV2ModeVBlkInv sfSafeTcInv slabPtr blk rsl ev roH pm cw cs pins np nbTbl
            (BitVec.ofNat 64 entries.length) pCb pExec pes mvM) (fun q => q = blk))
    (hStepMvSound : ∀ (slabPtr blk envRaw stRaw declsPtr : BitVec 64),
      lkSfV2LoopStepSoundCastB sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr (blk + 400#64)) :
    ArenaSpecLiftNoWrap ro.mem (lkSfV2SingleFileStd3Abi slabLen)
      (lkSfV2SingleFileStd3Dom slabLen maxArena) lkSfV2SingleFileStd3Post
      (foldFnEnv ro Ψ Γ0 lkSfV2AdPostFns "lk_sf_v2_check_single_file_std3"
        [i64, i64, i64, i64, i64] [i64]) := by
  have ⟨hStdFull, hStdShort⟩ := v2AdPost_has_all_driver_wrappers ro Ψ hxb hOutM hDeclAt
    hMal hFree hEnvInit hEnvDest hStInit hStDest hHkInit hRtInit hAddReg hRtDest hMalRo
    hDecFile hDecShort hDecMv hFreeMv hFreeArr
  intro ins hdom inBufs scrBufs hin hscr _ _ m0 hm hdisjRo
  obtain ⟨hA, _, hsz⟩ := lkSfV2SingleFileStd3Dom_implies_arenaDom hdom
  have hBsFit : ins[0]!.length < 2 ^ 64 := by
    unfold nativeArenaDom NativeAbi.guardDom lkSfV2SingleFileStd3Abi NativeAbi.ofArgs at hA
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hA
    have hTot := hA.2
    cases ins with
    | mk l =>
      rcases l with _ | ⟨bs, _ | _⟩ <;> try (cases hsz)
      simp only [List.map, List.sum_cons, List.sum_nil] at hTot
      change bs.length < 2 ^ 64; omega
  rcases hin with ⟨hli, hgi⟩; rcases hscr with ⟨hls, hgs⟩
  have hli1 : inBufs.length = 1 := hli.trans hsz
  rcases inBufs with _ | ⟨⟨filePtr, fb⟩, _ | _⟩ <;> try (cases hli1)
  rcases scrBufs with _ | ⟨⟨slabPtr, sb⟩, _ | ⟨⟨hitsPtr, hb⟩, _ | _⟩⟩ <;> try (cases hls)
  have hfb : fb = ins[0]! := by rw [getElem!_pos ins 0 (by omega)]; exact hgi 0 (by omega)
  have hsb : sb = List.replicate slabLen 0 := by
    simpa [lkSfV2SingleFileStd3Abi, NativeAbi.ofArgs] using
      hgs 0 (by simp [lkSfV2SingleFileStd3Abi, NativeAbi.ofArgs])
  have hhb : hb = List.replicate 8 0 := by
    simpa [lkSfV2SingleFileStd3Abi, NativeAbi.ofArgs] using
      hgs 1 (by simp [lkSfV2SingleFileStd3Abi, NativeAbi.ofArgs])
  subst hfb; subst hsb; subst hhb
  have hArgs : nativeArgs [(filePtr, ins[0]!)]
      [(slabPtr, List.replicate slabLen 0), (hitsPtr, List.replicate 8 0)]
      (lkSfV2SingleFileStd3Abi slabLen).args.toList =
      (slabPtr, BitVec.ofNat 64 slabLen, filePtr, BitVec.ofNat 64 ins[0]!.length, hitsPtr, ()) := by
    simp [nativeArgs, evalNativeArg, lkSfV2SingleFileStd3Abi, NativeAbi.ofArgs,
      List.length_replicate]; rfl
  rw [hArgs]
  have hdisj0 : m0.inter ro.mem = ∅ := by
    apply ext_getElem?; intro k
    have hk : (ro.mem.inter m0)[k]? = none := by rw [hdisjRo]; exact getElem?_empty
    rw [inter_eq, getElem?_inter] at hk; rw [inter_eq, getElem?_inter, getElem?_empty]
    by_cases hr : k ∈ ro.mem
    · rw [ite_eq_left hr]; cases hm0k : m0[k]? with
      | none => rfl
      | some _ =>
        rw [ite_eq_left (mem_iff_isSome_getElem?.mpr (by simp [hm0k]))] at hk
        obtain ⟨_, hb⟩ := Option.isSome_iff_exists.mp (mem_iff_isSome_getElem?.mp hr)
        rw [hb] at hk; cases hk
    · rw [ite_eq_right hr]
  have hCell0 : Eq ((List.replicate 8 (0 : UInt8)).At hitsPtr) = cell64 hitsPtr 0#64 := by
    change Eq ((List.replicate 8 (0 : UInt8)).At hitsPtr) =
      Eq ((Int.toBytes 8 (0#64 : BitVec 64).toInt).At hitsPtr)
    rw [show List.replicate 8 (0 : UInt8) = Int.toBytes 8 (0#64 : BitVec 64).toInt by decide]
  have hReg : (bytes filePtr ins[0]! ⋆ region slabPtr slabLen ⋆ cell64 hitsPtr 0#64) m0 := by
    dsimp only [arenaMem] at hm; rw [sep_emp, sep_emp, hCell0] at hm
    rcases sep_iff.mp hm with ⟨mA, mB, hu1, hd1, hmA, hmB⟩
    rcases sep_iff.mp hmB with ⟨mB1, mB2, hu2, hd2, hmB1, hmB2⟩
    have h1 : (bytes filePtr ins[0]! ⋆ (region slabPtr slabLen ⋆ cell64 hitsPtr 0#64)) m0 :=
      sep_iff.mpr ⟨mA, mB, hu1, hd1, hmA, sep_iff.mpr ⟨mB1, mB2, hu2, hd2,
        ⟨List.replicate slabLen 0, List.length_replicate, hmB1.symm⟩, hmB2⟩⟩
    fperm h1
  have hMkOut : ∀ (m' : Mem 64) (hits : BitVec 64) (Rh : Mem 64 → Prop),
      ((if hitsPtr = 0#64 then emp else cell64 hitsPtr hits) ⋆
       (if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp) ⋆ Rh) m' →
      ∃ outs : NativeOutputs,
        ArenaReadsOuts m' [(slabPtr, List.replicate slabLen 0), (hitsPtr, List.replicate 8 0)]
          (lkSfV2SingleFileStd3Abi slabLen).outs outs ∧ outs.size = 1 ∧ outs[0]!.length = 8 := by
    intro m' hits Rh hm'
    have hCell : ∃ v Rh', (cell64 hitsPtr v ⋆ Rh') m' := by
      by_cases hh : hitsPtr = 0#64
      · rw [ite_eq_left hh, ite_eq_left hh] at hm'; exact ⟨0#64, _, by fperm hm'⟩
      · rw [ite_eq_right hh, ite_eq_right hh] at hm'; exact ⟨hits, _, by fperm hm'⟩
    obtain ⟨v, Rh', hmV⟩ := hCell
    have hld : m'.loadBytes hitsPtr 8 = some (Int.toBytes 8 v.toInt) := by
      have h0 := loadBytes_sep_At (a := hitsPtr) (bs := Int.toBytes 8 v.toInt)
        (by rw [Int.toBytes_length]; decide) hmV
      rwa [Int.toBytes_length] at h0
    exact ⟨#[Int.toBytes 8 v.toInt], ArenaReadsOuts.singleton (j := 1) (len := 8)
      (bs := Int.toBytes 8 v.toInt) (by simpa using hld), rfl, by simp [Int.toBytes_length]⟩
  have hSlabTn : (BitVec.ofNat 64 slabLen).toNat = slabLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSlabFit]
  obtain ⟨pTbl, pCnt, pMv, pLen, _, Rmv, _, haTbl, haCnt, haMv, haLen, _, hmMv, _, hld⟩ :=
    rodataMemAt_extract_v2_count hconf
  have hLenNe : BitVec.ofNat 64 mv_kissat.length ≠ 0#64 := by rw [mv_kissat_length_eq]; decide
  by_cases hfp0 : filePtr = 0#64
  · subst hfp0
    apply hStdShort
    dsimp only [lkSfV2CheckSingleFileStd3Spec, lkCps, TypeChecker.EngineWpState.lkCps,
      lkSfV2BuiltinMvLenRoSpec]
    refine ⟨pLen, BitVec.ofNat 64 mv_kissat.length, haLen, (hld m0 hdisj0).2, ?_⟩
    rw [ite_eq_left hLenNe]
    dsimp only [lkCps, TypeChecker.EngineWpState.lkCps, lkSfV2BuiltinMvPtrRoSpec]
    refine ⟨pMv, haMv, ?_⟩
    have hmNull : (region slabPtr (BitVec.ofNat 64 slabLen).toNat ⋆
        (if hitsPtr = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) ⋆
        (bytes 0#64 ins[0]! ⋆ if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp)) m0 := by
      rw [hSlabTn]; by_cases hh : hitsPtr = 0#64
      · rw [ite_eq_left hh, ite_eq_left hh]; fperm hReg
      · rw [ite_eq_right hh, ite_eq_right hh]
        have h1 := sep_mono (P := cell64 hitsPtr 0#64)
          (P' := fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) (fun _ hc => ⟨0#64, hc⟩)
          (by fperm hReg)
        fperm h1
    refine lkSfV2ArenaStage1RoDisj (R_buf := emp) hdisj0 (by rw [emp_sep]; exact hmNull)
      (fun rc64 m' Rh hne hm' => by
        obtain ⟨outs, hRO, hSzO, hLenO⟩ := hMkOut m' 0#64 (bytes 0#64 ins[0]! ⋆ Rh) (by fperm hm')
        refine ⟨outs, hRO, hSzO, hLenO, ?_⟩
        rw [Array.getElem?_eq_getElem (by omega)]; exact fun h0 => absurd h0 hne)
      fun ab abCap st0 m4 _ habNe hge88 hnwAb _ habLive0 hm4 => ?_
    refine ⟨habNe, ?_, Or.inl rfl, 0#64, 0#64,
      lkDecodeModel.inv slabPtr st0 bagEmpty ⋆ FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64
        0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆
        (if hitsPtr = 0#64 then emp else cell64 hitsPtr 0#64) ⋆
        (bytes 0#64 ins[0]! ⋆ if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp),
      by rw [sep_emp] at hm4; fperm hm4, fun m5 hm5 => ?_⟩
    · intro h0; have h1 := congrArg BitVec.toNat h0
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : ab.toNat + 8 < 2 ^ 64)] at h1
      change ab.toNat + 8 = 0 at h1; omega
    · dsimp only; rw [ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)]
      exact lkSfV2FreeAbRtDestroy (rc := 13#32)
        (Q := fun (rc64, ()) m' => ∃ outs : NativeOutputs,
          ArenaReadsOuts m' [(slabPtr, List.replicate slabLen 0), (hitsPtr, List.replicate 8 0)]
            (lkSfV2SingleFileStd3Abi slabLen).outs outs ∧
          lkSfV2SingleFileStd3Post ins ⟨rc64, outs⟩)
        (F_keep := (if hitsPtr = 0#64 then emp else cell64 hitsPtr 0#64) ⋆
          (bytes 0#64 ins[0]! ⋆ if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp))
        (R_drop := emp) habLive0
        (by unfold FullWpDecode.sfModeVSpecMem at hm5; unfold lkSfModeVSpecMem; rw [sep_emp];
            fperm hm5)
        fun lk m' Rh hm' => by
          have hne : (if (13#32 : BitVec 32).setWidth 64 = 0#64 ∧ lk ≠ 0#64 then 13#64
              else (13#32 : BitVec 32).setWidth 64) ≠ 0#64 := by
            by_cases h1 : (13#32 : BitVec 32).setWidth 64 = 0#64 ∧ lk ≠ 0#64
            · rw [ite_eq_left h1]; decide
            · rw [ite_eq_right h1]; decide
          obtain ⟨outs, hRO, hSzO, hLenO⟩ :=
            hMkOut m' 0#64 (bytes 0#64 ins[0]! ⋆ Rh) (by fperm hm')
          refine ⟨outs, hRO, hSzO, hLenO, ?_⟩
          rw [Array.getElem?_eq_getElem (by omega)]; exact fun h0 => absurd h0 hne
  · apply hStdFull
    dsimp only [lkSfV2CheckSingleFileStd3Spec, lkCps, TypeChecker.EngineWpState.lkCps,
      lkSfV2BuiltinMvLenRoSpec]
    refine ⟨pLen, BitVec.ofNat 64 mv_kissat.length, haLen, (hld m0 hdisj0).2, ?_⟩
    rw [ite_eq_left hLenNe]
    dsimp only [lkCps, TypeChecker.EngineWpState.lkCps, lkSfV2BuiltinMvPtrRoSpec]
    refine ⟨pMv, haMv, ?_⟩
    have hmFull : (bytes filePtr ins[0]! ⋆ emp ⋆
        region slabPtr (BitVec.ofNat 64 slabLen).toNat ⋆
        (if hitsPtr = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) ⋆
        (if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp)) m0 := by
      rw [hSlabTn, sep_emp]; by_cases hh : hitsPtr = 0#64
      · rw [ite_eq_left hh, ite_eq_left hh]; fperm hReg
      · rw [ite_eq_right hh, ite_eq_right hh]
        have h1 := sep_mono (P := cell64 hitsPtr 0#64)
          (P' := fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) (fun _ hc => ⟨0#64, hc⟩)
          (by fperm hReg)
        fperm h1
    have hSpec := lkSfV2CheckArenaNative_total_safe_and_sound (ro := ro)
      (EnvInv := sfSafeEnvInv) (TcInv := sfSafeTcInv) (MvTcInv := sfSafeTcInv)
      (DeclPre := fun _ => True) (R_mv := emp) (mvBs := mv_kissat)
      hInM hOutM hfp0 hBsFit hdisj0
      (fun _ => by rw [mv_kissat_length_eq]; decide)
      (fun _ => sfModeVBlobHeaderSafe_mv_kissat)
      (fun _ => Or.inr ⟨Rmv, hmMv⟩)
      (fun _ => hCb) (fun _ => hEx) (fun _ => haTbl)
      (fun _ => ⟨haCnt, fun m hd => (hld m hd).1⟩)
      (fun _ => by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hEntLe)
      (fun _ _ _ _ => trivial) sfSafeEnvInv_empty sfSafeTcInv_init
      (fun _ => sfSafeTcInv_mvInit)
      (fun _ blk _ => sfSafeTcInv_mvLocal slabPtr blk)
      (fun _ => hStepPlainSafe slabPtr)
      (fun _ envRaw stRaw declsPtr => hStepPlainSound slabPtr envRaw stRaw declsPtr)
      (fun _ blk rsl ev roH pm cw cs pins np pes mvM =>
        hStepMvSafe slabPtr pTbl blk rsl ev roH pm cw cs pins np pes mvM haTbl)
      (fun _ blk envRaw stRaw declsPtr => hStepMvSound slabPtr blk envRaw stRaw declsPtr)
      hmFull
      (Q := fun (_, ()) m' => ∃ outs : NativeOutputs,
        ArenaReadsOuts m' [(slabPtr, List.replicate slabLen 0), (hitsPtr, List.replicate 8 0)]
          (lkSfV2SingleFileStd3Abi slabLen).outs outs ∧ outs.size = 1 ∧ outs[0]!.length = 8)
      (fun _ hits m' Rh hm' => hMkOut m' hits Rh hm')
    have hArM : SpecMono (lkSfCheckArenaNativeSpec
        (lkSfV2RoDisjSpec ro.mem lkRtInitSpec) (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec)
        (lkSfV2RunArenaDecodedSpec ro (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) c0MheapFreeSpec
          (lkSfV2RoDisjSpec ro.mem (univDecodeFileSpec lkDecodeModel))
          (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel))
          (lkSfV2CheckFileModeVWithJitSpec ro (lkSfV2NativeBinTablePtrRoSpec ro)
            (lkSfV2NativeBinTableCountRoSpec ro) c0MheapMallocSpec c0MheapFreeSpec
            lkTcStateInitExtSpec lkTcStateDestroyExtSpec lkCpp0AccelHooksInitSpec
            (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
              lkEnvDestroyExtSpec (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec
                lkTcStateInitExtSpec lkTcStateDestroyExtSpec S_declOut)))
          (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
            lkEnvDestroyExtSpec (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec
              lkTcStateInitExtSpec lkTcStateDestroyExtSpec S_declOut))
          (univFreeModeVSpecSpec lkDecodeModel) (univFreeObjArraySpec lkDecodeModel))
        lkRtDestroySpec) :=
      bc_arenaSpec_mono
        (lkSfV2RoDisjSpec_mono ro.mem lkRtInitSpec_mono_d2)
        (lkSfV2RoDisjSpec_mono ro.mem lkRtAddRegionSpec_mono_d2)
        (lkSfV2RunArenaDecodedSpec_mono (ro := ro)
          (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2) c0MheapFreeSpec_mono_d2
          (lkSfV2RoDisjSpec_mono ro.mem fun _ _ _ _ _ _ h hi =>
            univDecodeFileSpec_mono _ _ _ _ _ _ _ h hi)
          (lkSfV2RoDisjSpec_mono ro.mem fun _ _ _ _ _ _ h hi =>
            univDecodeModeVBlobRoSpec_mono _ _ _ _ _ _ _ _ h hi)
          (@lkSfV2CheckFileModeVWithJitSpec_mono ro _ _ _ _ _ _ _ _ (bc_tblPtr_mono ro)
            (bc_tblCnt_mono ro) c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
            lkTcStateInitExtSpec_mono lkTcStateDestroyExtSpec_mono lkCpp0AccelHooksInitSpec_mono_m
            (lkSfCheckFileFromEmptySpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
              sfEnvInitSpec_mono_d2 lkEnvDestroyExtSpec_mono
              (lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
                lkTcStateInitExtSpec_mono lkTcStateDestroyExtSpec_mono hOutM)))
          (lkSfCheckFileFromEmptySpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
            sfEnvInitSpec_mono_d2 lkEnvDestroyExtSpec_mono
            (lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
              lkTcStateInitExtSpec_mono lkTcStateDestroyExtSpec_mono hOutM))
          (fun _ _ _ _ _ _ h hi => univFreeModeVSpecSpec_mono _ _ _ _ _ _ _ h hi)
          (fun _ _ _ _ _ _ h hi => univFreeObjArraySpec_mono _ _ _ _ _ _ _ h hi))
        lkRtDestroySpec_mono_d2
    exact hArM _ _ _ _ _ _ hSpec fun ⟨rc64, ⟨⟩⟩ m' ⟨⟨outs, hRO, hSzO, hLenO⟩, hSnd⟩ => by
      refine ⟨outs, hRO, hSzO, hLenO, ?_⟩
      rw [Array.getElem?_eq_getElem (by omega)]
      rw [getElem!_pos ins 0 (by omega)] at hSnd; exact hSnd

end

#assert_std3 lkSfV2AdPreFns
#assert_std3 lkSfV2AdPostFns
#assert_std3 lkSfV2AdPostPreDeclsHooks
#assert_std3 sfCanonΓL1_empty_le_ro
#assert_std3 v2AdPre_has_guard_and_shortName
#assert_std3 v2AdPost_has_env_add_decl_ext
#assert_std3 v2AdPost_has_std3_and_check_decl_hooks
#assert_std3 v2AdPost_preDeclsHooks_has_check_decl_hooks
#assert_std3 v2AdPost_has_all_driver_wrappers
#assert_std3 v2AdPost_std3_arenaSpecLiftNoWrap_dom_noWrap_noMvNe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverBodyCloseChain
