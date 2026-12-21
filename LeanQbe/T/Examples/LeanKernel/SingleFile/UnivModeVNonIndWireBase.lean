/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpCleanCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpExpr
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# SingleFile Mode-V Non-Inductive Wiring Base (`SingleFile/UnivModeVNonIndWireBase`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `0` `maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`) foundational wiring discharging concrete `(Γext, Ψ)`, `CodeSpecMono` (`hΨm`),
`CodeSpec.Conforms` (`hcs`), compiled `lk_env_add_decl` entry-to-body soundness, and
non-inductive scratch/pin/frame lemmas on compiled SingleFile modules:

1. **Concrete Real-C0 `Γext`, `sfCallbackSyms`, & Zero-Mock `sfCbOnlyRo` Conformance:**
   - `sfModeVWireExtEnv := sfRealC0AddDeclCoreExtEnvGen` (`AddDeclCoreExtCompat` + `3/3`
     realization in `sfCanonΓL1 lkSfRtLiveMod ro`).
   - `lkAddDeclIndFullEnv_not_callback`: proves no function accepted by
     `lkAddDeclIndFullEnv sfModeVWireExtEnv Ψ ro` lies in `sfCallbackSyms`.
   - `sfCbOnlyRo`: exact callback-preserving restriction of any `RoState` (`RoState.CodeExtends`
     into `ro`, identical `SfAdOpsRoMatch`, unconditional `0`-mock `CodeSpec.Conforms` for ANY
     `Ψ` including literal `sfModeVAdCodeWithNb ... [bvSolveVerifiedBin]`).
   - `sfModeVNonIndPsi` & `sfModeVRealCompiledPsi`: concrete SingleFile `CodeSpecEnv`s
     discharging `CodeSpecMono` (`hΨm`), `CodeSpecAll`, `CodeSpecLe` from `sf3bAdCode` /
     `sf3bAdCodeWithNb` / `sfModeVAdCodeWithNb`, and `CodeSpec.Conforms` (`hcs`).
2. **Compiled `lk_env_add_decl` Soundness & Non-Inductive Frame/Scratch/Pin Discharges:**
   - `sfModeVWire_entry_to_body_fullRo`: lifts `lkAddDeclFullEntrySpec → lkAddDeclFullBodySpec`
     to ANY full `ro : RoState` on literal `sfModeVNonIndPsi ... ro` via `sfCbOnlyRo_codeExtends`
     with ZERO `hcs` hypothesis at `ro`!
   - `sfModeVWire_checkDeclHooks_entry_to_body_fullRo`: lifts through `lkSfCheckDeclHooksSpec`.
   - `sfModeVWire_corevm_in_rtLive`, `sfModeVWire_keepMetaOnFrame_of_inFrame`,
     `sfModeVWire_keepMetaOnFrame_st216`, `sfModeVWire_noQuot_bsKissat`, and
     `sfModeVWire_envWf3aStd_clean`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVNonIndWireBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.LinkRec
open LeanQbe.T.Native Std.Alloc.Spec Std.Alloc.Spec.Slab Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Core.Spec Env Env.Spec Env.Decl Env.ProofsDecl Env.ProofsEnv
open Env.AddDecl Env.AddDeclProofs Env.AddDeclFullCert Env.InductiveCicBridge Env.DeclCicBridge
open Env.QuotProofs (lkCps_mono)
open Env.InductiveWp7 (envMonoWrapX)
open TypeChecker.EngineWpCore (EnvSub)
open TypeChecker.EngineWpState (SpecMono)
open Decode Kernel Wp Wp2 FullWpPlain FullWpL2Api FullWpL1Dec
open FullWpCanon hiding sfCanonΓ_of_L1
open KissatWitness NativeBinCb NativeBinWp NativeBinMulti UnivNativeBinSlabIndepBitblast
open UnivSingleFileTopWp
open UnivHeapDen hiding LkHeapDen
open UnivAddDeclOwned UnivAddDeclCoreWpBase UnivAddDeclCoreWp UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain
open UnivArenaSnapWpCleanCore UnivArenaSnapWpExpr
open UnivCbBridgeWpTop (CodeSpecAll)
open UnivTcEnvBridgeBase
open UnivLeafQuotSafeWitness
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivModeVNonIndWireBase leaked arch imports: {arch.toList}"

/-! ## 1. Real-C0 `Γext`, `sfCallbackSyms`, & Zero-Mock `sfCbOnlyRo` Conformance -/

public section

attribute [local irreducible] sfCanonΓL1

/-- Concrete real-C0 external callee environment for `lkAddDeclIndFullEnv` (`3/3` entries
realized directly in `sfCanonΓL1 lkSfRtLiveMod ro`, `0` mocks!). -/
abbrev sfModeVWireExtEnv : Env := sfRealC0AddDeclCoreExtEnvGen

/-- Exact `14`-symbol SingleFile callback table (`5` `lk_sf_ad_*`, `3` Mode-V/NativeBin, and
`6` `lk_sf_ind_*` callbacks). -/
@[expose] def sfCallbackSyms : List Sym :=
  ["lk_sf_ad_check", "lk_sf_ad_ensure_sort", "lk_sf_ad_is_prop", "lk_sf_ad_is_def_eq",
   "lk_sf_ad_add_inductive", "lk_sf_corevm_exec_cb", "lk_sf_mode_v_cb", "lk_sf_native_bin_cb",
   "lk_sf_ind_whnf", "lk_sf_ind_infer_type", "lk_sf_ind_tc_check", "lk_sf_ind_ensure_sort",
   "lk_sf_ind_ensure_type", "lk_sf_ind_is_def_eq"]

/-- `0`-hypothesis `AddDeclCoreExtCompat` discharge for `sfModeVWireExtEnv`. -/
theorem sfModeVWireExtEnv_compat : AddDeclCoreExtCompat sfModeVWireExtEnv :=
  sfRealC0AddDeclCoreExtEnvGen_compat

/-- `0`-hypothesis realization of all `3/3` `sfModeVWireExtEnv` functions on real compiled
`lkSfRtLiveMod`. -/
theorem sfModeVWireExtEnv_realized (ro : RoState) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_check_structural"
      (sfModeVWireExtEnv "lk_expr_check_structural" [i64, i64] [i32]) ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_update_clean_single"
      (sfModeVWireExtEnv "lk_env_update_clean_single" [i64, i64, i64, i64] [i32]) ∧
    (∀ Γ : Env, Γ.Has "lk_sf_env_find_local" lkSfEnvFindLocalSpec →
      ∀ xs m Q X, sfModeVWireExtEnv "lk_env_find_rt" [i64, i64, i64, i64] [i64] xs m Q X →
        Func.wp Γ lk_sf_env_find_rt_local.body xs m Q X) := by
  have h1 := sfCanonΓL1_has_expr_check_structural_gen ro lkSfRtLiveMod_fns_nodup
  have h2 := sfCanonΓL1_has_env_update_clean_single_gen ro lkSfRtLiveMod_fns_nodup
  generalize sfCanonΓL1 lkSfRtLiveMod ro = Γ1 at h1 h2 ⊢
  refine ⟨?_, ?_, ?_⟩
  · intro xs m Q X h
    dsimp only [sfModeVWireExtEnv, sfRealC0AddDeclCoreExtEnvGen, Env.ofTable] at h
    rcases h with ⟨_, hs⟩ | ⟨hne, _⟩
    · exact h1 xs m Q X hs
    · exact absurd ⟨rfl, rfl, rfl⟩ hne
  · intro xs m Q X h
    dsimp only [sfModeVWireExtEnv, sfRealC0AddDeclCoreExtEnvGen, Env.ofTable] at h
    rcases h with ⟨⟨he, _, _⟩, _⟩ | ⟨_, h2'⟩
    · exact absurd he (by decide)
    rcases h2' with ⟨_, hs⟩ | ⟨hne, _⟩
    · exact h2 xs m Q X hs
    · exact absurd ⟨rfl, rfl, rfl⟩ hne
  · intro Γ hFind ⟨rt, pool, env, nm, ⟨⟩⟩ m Q X h
    dsimp only [sfModeVWireExtEnv, sfRealC0AddDeclCoreExtEnvGen, Env.ofTable] at h
    rcases h with ⟨⟨he, _, _⟩, _⟩ | ⟨_, h2'⟩
    · exact absurd he (by decide)
    rcases h2' with ⟨⟨he, _, _⟩, _⟩ | ⟨_, h3'⟩
    · exact absurd he (by decide)
    rcases h3' with ⟨_, hs⟩ | ⟨hne, _⟩
    · exact Wp.lk_sf_env_find_rt_local_wp Γ hFind rt pool env nm m Q X hs
    · exact absurd ⟨rfl, rfl, rfl⟩ hne

end

private theorem ofTable_mem_names {tbl : List SpecEntry} {f : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : Env.ofTable tbl f as bs xs m Q X) :
    f ∈ tbl.map SpecEntry.name := by
  induction tbl with
  | nil => exact False.elim h
  | cons e rest ih =>
    rcases h with ⟨⟨rfl, _, _⟩, _⟩ | ⟨_, hrest⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hrest)

private theorem ofTable_mem_mod {M : Module} {tbl : List SpecEntry}
    (hsigs : tbl.map SpecEntry.sig = M.fns.map Fn.sig)
    {f : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : Env.ofTable tbl f as bs xs m Q X) :
    f ∈ M.fns.map Fn.name := by
  have h1 := ofTable_mem_names h
  have hnm : tbl.map SpecEntry.name = M.fns.map Fn.name := by
    have := congrArg (List.map Prod.fst) hsigs
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using this
  rwa [hnm] at h1

private theorem list_not_mem_of_any_false {fs : List Fn} {nm : Sym}
    (h : (fs.any fun g => g.name == nm) = false) : nm ∉ fs.map Fn.name := by
  intro hm; obtain ⟨g, hg, hEq⟩ := List.mem_map.mp hm
  have ht : (fs.any fun x => x.name == nm) = true :=
    List.any_eq_true.mpr ⟨g, hg, beq_iff_eq.mpr hEq⟩
  rw [ht] at h; cases h

private theorem cbSyms_disj_addDeclFull_bool :
    (sfCallbackSyms.all fun nm =>
      !(Core.FullCert.lkCoreFullCertMod.fns.any fun g => g.name == nm) &&
      !(Env.Std3CleanCacheWp.lkStd3CleanFlagsCertMod.fns.any fun g => g.name == nm) &&
      !(TypeChecker.LocalCtxProofs.lkLocalCtxValidateCertMod.fns.any fun g => g.name == nm) &&
      !(Env.QuotProofs.lkQuotBuildCertMod.fns.any fun g => g.name == nm) &&
      !(Env.AddDeclProofs.lkAddDeclChecksCertMod.fns.any fun g => g.name == nm) &&
      !(Env.InductiveWp4.lkIndWp4CertMod.fns.any fun g => g.name == nm) &&
      !((Env.InductiveWp7.lkIndDecl6_fns ++ Env.InductiveWp7.lkIndRem37_fns).any
          fun g => g.name == nm) &&
      !(Env.InductiveNested.lkIndNested_fns.any fun g => g.name == nm) &&
      !(lkQuotAddDeclTailFns.any fun g => g.name == nm)) = true := by
  t_kernel_rfl

private theorem cb_not_in_parts {f : Sym} (hcb : f ∈ sfCallbackSyms) :
    f ∉ Core.FullCert.lkCoreFullCertMod.fns.map Fn.name ∧
    f ∉ Env.Std3CleanCacheWp.lkStd3CleanFlagsCertMod.fns.map Fn.name ∧
    f ∉ TypeChecker.LocalCtxProofs.lkLocalCtxValidateCertMod.fns.map Fn.name ∧
    f ∉ Env.QuotProofs.lkQuotBuildCertMod.fns.map Fn.name ∧
    f ∉ Env.AddDeclProofs.lkAddDeclChecksCertMod.fns.map Fn.name ∧
    f ∉ Env.InductiveWp4.lkIndWp4CertMod.fns.map Fn.name ∧
    f ∉ (Env.InductiveWp7.lkIndDecl6_fns ++ Env.InductiveWp7.lkIndRem37_fns).map Fn.name ∧
    f ∉ Env.InductiveNested.lkIndNested_fns.map Fn.name ∧
    f ∉ lkQuotAddDeclTailFns.map Fn.name := by
  have hb := List.all_eq_true.mp cbSyms_disj_addDeclFull_bool f hcb
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
  rcases hb with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
  exact ⟨list_not_mem_of_any_false h1, list_not_mem_of_any_false h2,
    list_not_mem_of_any_false h3, list_not_mem_of_any_false h4, list_not_mem_of_any_false h5,
    list_not_mem_of_any_false h6, list_not_mem_of_any_false h7, list_not_mem_of_any_false h8,
    list_not_mem_of_any_false h9⟩

private theorem lkFullBase0Env_not_cb {f : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : lkFullBase0Env sfModeVWireExtEnv f as bs xs m Q X) :
    f ∉ sfCallbackSyms := by
  intro hcb
  obtain ⟨h1, h2, h3, h4, h5, h6, _, _, _⟩ := cb_not_in_parts hcb
  rcases h with c1 | c2 | c3 | c4 | c5 | c6 | ⟨_, hExt⟩
  · exact h1 (ofTable_mem_mod Core.FullCert.lkCoreFullCertSpecs_sigs c1)
  · exact h2 (ofTable_mem_mod Env.Std3CleanCacheWp.lkStd3CleanFlagsCertSpecs_sigs c2)
  · exact h3 (ofTable_mem_mod TypeChecker.LocalCtxProofs.lkLocalCtxValidateCertSpecs_sigs c3)
  · exact h4 (ofTable_mem_mod Env.QuotProofs.lkQuotBuildCertSpecs_sigs c4)
  · exact h5 (ofTable_mem_mod Env.AddDeclProofs.lkAddDeclChecksCertSpecs_sigs c5)
  · exact h6 (ofTable_mem_mod Env.InductiveWp4.lkIndWp4CertSpecs_sigs c6)
  · have hExtM : f ∈ ["lk_expr_check_structural", "lk_env_update_clean_single",
        "lk_env_find_rt"] := ofTable_mem_names hExt
    have h3s : ["lk_expr_check_structural", "lk_env_update_clean_single", "lk_env_find_rt"].all
        (fun s => !(sfCallbackSyms.contains s)) = true := by decide
    have ha := List.all_eq_true.mp h3s f hExtM
    have hc : sfCallbackSyms.contains f = true := List.contains_iff_mem.mpr hcb
    rw [hc] at ha; cases ha

private theorem envFold5_mem {Γ₀ : Env} {ss : List InductiveWp5.EnvStep} {f : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : InductiveWp5.envFold Γ₀ ss f as bs xs m Q X) :
    f ∈ ss.map (·.fn.name) ∨ Γ₀ f as bs xs m Q X := by
  induction ss generalizing Γ₀ with
  | nil => exact Or.inr h
  | cons s rest ih =>
    rcases ih h with hr | hb
    · exact Or.inl (List.mem_cons_of_mem _ hr)
    · dsimp only [InductiveWp5.envBind] at hb
      split at hb
      · rename_i heq; exact Or.inl (heq.1 ▸ List.mem_cons_self)
      · exact Or.inr hb

private theorem envFoldN_mem {Γ₀ : Env} {ss : List InductiveNestedWp2.EnvStep} {f : Sym}
    {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : InductiveNestedWp2.envFold Γ₀ ss f as bs xs m Q X) :
    f ∈ ss.map (·.fn.name) ∨ Γ₀ f as bs xs m Q X := by
  induction ss generalizing Γ₀ with
  | nil => exact Or.inr h
  | cons s rest ih =>
    rcases ih h with hr | hb
    · exact Or.inl (List.mem_cons_of_mem _ hr)
    · dsimp only [InductiveNestedWp2.envBind] at hb
      split at hb
      · rename_i heq; exact Or.inl (heq.1 ▸ List.mem_cons_self)
      · exact Or.inr hb

private theorem lkFullLayer1Env_not_cb (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    {f : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : lkFullLayer1Env sfModeVWireExtEnv Ψ ro f as bs xs m Q X) :
    f ∉ sfCallbackSyms := by
  rcases h with hB0 | hInd
  · exact lkFullBase0Env_not_cb hB0
  · rcases envFold5_mem hInd with hIS | hIB
    · intro hcb
      have hEq : (InductiveWp7.lkIndSteps (Ψ ro)).map (·.fn.name) =
          (Env.InductiveWp7.lkIndDecl6_fns ++ Env.InductiveWp7.lkIndRem37_fns).map Fn.name := rfl
      rw [hEq] at hIS
      exact (cb_not_in_parts hcb).2.2.2.2.2.2.1 hIS
    · dsimp only [InductiveWp7.lkIndBaseEnv] at hIB
      split at hIB
      · exact False.elim hIB
      · split at hIB
        · rename_i hWp4; intro hcb; exact (cb_not_in_parts hcb).2.2.2.2.2.1 hWp4
        · rcases hIB with ⟨_, hB0, _⟩; exact lkFullBase0Env_not_cb hB0

private theorem extendFnEnv_mono_both_w {ro : RoState} {Ψ₁ Ψ₂ : CodeSpecEnv} {Γ₁ Γ₂ : Env}
    (hΨ : CodeSpecLe Ψ₁ Ψ₂) (hΓ : Env.le Γ₁ Γ₂) (f : Fn) :
    Env.le (extendFnEnv ro Ψ₁ Γ₁ f) (extendFnEnv ro Ψ₂ Γ₂ f) := by
  intro g a b xs m Q X h
  dsimp only [extendFnEnv] at h ⊢
  by_cases hg : g = f.name
  · rw [ite_eq_left hg] at h ⊢
    rcases h with ⟨has, hrs, hwp⟩
    exact ⟨has, hrs, wpRoInd_conseq (RoState.CodeExtends.refl ro) hΓ hΨ (fun _ _ hp => hp)
      (fun _ _ _ _ hx => hx) _ m hwp⟩
  · rw [ite_eq_right hg] at h ⊢
    exact hΓ g a b xs m Q _ h

private theorem foldFnEnv_mono_both_w {ro : RoState} {Ψ₁ Ψ₂ : CodeSpecEnv}
    (hΨ : CodeSpecLe Ψ₁ Ψ₂) {Γ₁ Γ₂ : Env} (hΓ : Env.le Γ₁ Γ₂) (fs : List Fn) :
    Env.le (foldFnEnv ro Ψ₁ Γ₁ fs) (foldFnEnv ro Ψ₂ Γ₂ fs) := by
  induction fs generalizing Γ₁ Γ₂ with
  | nil => exact fun g a b xs m P _ h => hΓ g a b xs m P _ h
  | cons f rest ih => exact ih (extendFnEnv_mono_both_w hΨ hΓ f)

attribute [local irreducible] foldFnEnv

public section

/-- No function accepted by `lkAddDeclIndFullEnv sfModeVWireExtEnv Ψ ro` lies in
`sfCallbackSyms` (`0` hyps). -/
theorem lkAddDeclIndFullEnv_not_callback (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    {f : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : lkAddDeclIndFullEnv sfModeVWireExtEnv Ψ ro f as bs xs m Q X) :
    f ∉ sfCallbackSyms := by
  rcases envFoldN_mem h with hTail | hL3
  · intro hcb
    have hEq : (lkQuotAddDeclCoreSteps (lkFullLayer3Base sfModeVWireExtEnv Ψ ro) (Ψ ro)).map
        (·.fn.name) = lkQuotAddDeclTailFns.map Fn.name := rfl
    rw [hEq] at hTail
    exact (cb_not_in_parts hcb).2.2.2.2.2.2.2.2 hTail
  · rcases hL3 with ⟨_, _, hL2, _, _⟩
    rcases hL2 with hL1 | hNest
    · exact lkFullLayer1Env_not_cb Ψ ro hL1
    · rcases envFoldN_mem hNest with hNS | hNB
      · intro hcb
        have hEq : (InductiveNestedWp5.lkIndNestedAllSteps (Ψ ro)).map (·.fn.name) =
            Env.InductiveNested.lkIndNested_fns.map Fn.name := rfl
        rw [hEq] at hNS
        exact (cb_not_in_parts hcb).2.2.2.2.2.2.2.1 hNS
      · rcases hNB with ⟨_, ⟨_, hL1⟩, _⟩
        exact lkFullLayer1Env_not_cb Ψ ro hL1

/-- Exact callback-preserving `RoState` restriction keeping `ro.addr`, `ro.mem`, and ALL `14`
SingleFile indirect callback addresses (`sfCallbackSyms`) 100% identical while masking
non-callback symbols. -/
@[expose] def sfCbOnlyRo (ro : RoState) : RoState where
  addr := ro.addr
  mem := ro.mem
  codeAddr := fun f => if f ∈ sfCallbackSyms then ro.codeAddr f else none

/-- `sfCbOnlyRo ro` is a strict `RoState.CodeExtends` sub-state of `ro` (`0` hyps). -/
theorem sfCbOnlyRo_codeExtends (ro : RoState) : RoState.CodeExtends (sfCbOnlyRo ro) ro where
  addr_mono := fun _ _ h => h
  mem_mono := fun _ _ h => h
  codeAddr_mono := fun f p h => by
    dsimp only [sfCbOnlyRo] at h
    split at h
    · exact h
    · cases h

/-- `sfCbOnlyRo ro` preserves `SfAdOpsRoMatch` identically (`iff`, `0` hyps). -/
theorem sfCbOnlyRo_adOpsRoMatch_iff (ro : RoState) (pChk pES pIP pDE pAI : BitVec 64) :
    SfAdOpsRoMatch (sfCbOnlyRo ro) pChk pES pIP pDE pAI ↔
      SfAdOpsRoMatch ro pChk pES pIP pDE pAI := by
  have h1 : "lk_sf_ad_check" ∈ sfCallbackSyms := by decide
  have h2 : "lk_sf_ad_ensure_sort" ∈ sfCallbackSyms := by decide
  have h3 : "lk_sf_ad_is_prop" ∈ sfCallbackSyms := by decide
  have h4 : "lk_sf_ad_is_def_eq" ∈ sfCallbackSyms := by decide
  have h5 : "lk_sf_ad_add_inductive" ∈ sfCallbackSyms := by decide
  simp only [SfAdOpsRoMatch, sfCbOnlyRo, ite_eq_left h1, ite_eq_left h2, ite_eq_left h3,
    ite_eq_left h4, ite_eq_left h5]

/-- **Unconditional Zero-Mock `CodeSpec.Conforms` (`hcs`) on `sfCbOnlyRo ro`:**
holds for EVERY `Ψ : RoState → CodeSpecEnv` (including literal `sfModeVAdCodeWithNb ...
[bvSolveVerifiedBin]`) and EVERY `ro : RoState` with ZERO mocks and ZERO `True` specs! -/
theorem sfCbOnlyRo_conforms (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    CodeSpec.Conforms (sfCbOnlyRo ro)
      (lkAddDeclIndFullEnv sfModeVWireExtEnv Ψ (sfCbOnlyRo ro)) (Ψ (sfCbOnlyRo ro)) := by
  intro f p hp as bs xs m Q X h
  have hNotCb := lkAddDeclIndFullEnv_not_callback Ψ (sfCbOnlyRo ro) h
  dsimp only [sfCbOnlyRo] at hp
  rw [ite_eq_right hNotCb] at hp
  cases hp

/-- Concrete SingleFile Mode-V `WithNb` indirect-call spec environment (`sfModeVNonIndPsi`). -/
abbrev sfModeVNonIndPsi (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (ro : RoState) : CodeSpecEnv :=
  sfModeVAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro

/-- **Unconditional `hΨm` (`∀ ro', CodeSpecMono (sfModeVNonIndPsi ... ro')`)** on any SingleFile
module chain satisfying `Sf5StageCanonDeps` with `"lk_sf_corevm_exec_cb" ∈ L1Mod`. -/
theorem sfModeVNonIndPsi_mono {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (hCoreVm : "lk_sf_corevm_exec_cb" ∈ L1Mod.fns.map Fn.name) (ro : RoState) :
    CodeSpecMono (sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro) :=
  specMono_to_codeSpecMono
    (sfModeVAdCodeWithNb_specMono deps [bvSolveVerifiedBin] ro hCoreVm)

/-- `CodeSpecLe` embedding of `sf3bAdCode ... true ro` into `sfModeVNonIndPsi ... ro`. -/
theorem sf3bAdCode_le_modeVNonIndPsi {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState) :
    CodeSpecLe (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro)
      (sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro) :=
  sf3bAdCode_le_sfModeVAdCodeWithNb deps [bvSolveVerifiedBin] ro

/-- `CodeSpecLe` embedding of `sf3bAdCodeWithNb ... [bvSolveVerifiedBin] ro` into
`sfModeVNonIndPsi ... ro`. -/
theorem sf3bAdCodeWithNb_le_modeVNonIndPsi (L1Mod L2PlainMod L2Mod : Module)
    (semL2Plain semL2 : Env → Env) (ro : RoState) :
    CodeSpecLe (sf3bAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro)
      (sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro) :=
  CodeSpecLe.union_left _ _

/-- Real compiled `foldFnEnv` closure of all `609` functions of `lkAddDeclIndFullMod` over
`sfModeVWireExtEnv` and an open-world `Ψ : CodeSpecEnv`. -/
@[expose] def sfAddDeclWpFold (ro : RoState) (Ψ : CodeSpecEnv) : Env :=
  foldFnEnv ro Ψ (envMonoWrapX sfModeVWireExtEnv) lkAddDeclIndFullMod.fns

/-- Knaster-Tarski least `(CodeSpecMono ∧ CodeSpecAll)` real-compiled closure of
`sfModeVNonIndPsi` and `sfAddDeclWpFold` (`0` mocks, `0` `True` specs, every address backed by
real compiled `Func.wpRoInd`!). -/
@[expose] def sfModeVRealCompiledPsi (L1Mod L2PlainMod L2Mod : Module)
    (semL2Plain semL2 : Env → Env) (ro : RoState) : CodeSpecEnv :=
  fun p as bs xs m Q X =>
    ∀ Ψ' : CodeSpecEnv,
      CodeSpecMono Ψ' →
      CodeSpecAll Ψ' →
      CodeSpecLe (sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro) Ψ' →
      CodeSpec.Conforms ro (sfAddDeclWpFold ro Ψ') Ψ' →
      Ψ' p as bs xs m Q X

/-- Unconditional `CodeSpecMono` (`hΨm`) for `sfModeVRealCompiledPsi`. -/
theorem sfModeVRealCompiledPsi_mono (L1Mod L2PlainMod L2Mod : Module)
    (semL2Plain semL2 : Env → Env) (ro : RoState) :
    CodeSpecMono (sfModeVRealCompiledPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro) :=
  fun p as bs xs m Q1 Q2 h himp Ψ' hM hA hLe hConf =>
    hM p as bs xs m Q1 Q2 (h Ψ' hM hA hLe hConf) himp

/-- Unconditional `CodeSpecAll` for `sfModeVRealCompiledPsi`. -/
theorem sfModeVRealCompiledPsi_all (L1Mod L2PlainMod L2Mod : Module)
    (semL2Plain semL2 : Env → Env) (ro : RoState) :
    CodeSpecAll (sfModeVRealCompiledPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro) :=
  fun h Ψ' hM hA hLe hConf => hA fun i => h i Ψ' hM hA hLe hConf

/-- Unconditional `CodeSpecLe` embedding of `sfModeVNonIndPsi` into `sfModeVRealCompiledPsi`. -/
theorem sfModeVNonIndPsi_le_realCompiledPsi (L1Mod L2PlainMod L2Mod : Module)
    (semL2Plain semL2 : Env → Env) (ro : RoState) :
    CodeSpecLe (sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro)
      (sfModeVRealCompiledPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro) :=
  fun p as bs xs m Q X h _ _ _ hLe _ => hLe p as bs xs m Q X h

/-- Unconditional `CodeSpec.Conforms` of `sfAddDeclWpFold` (`609` real compiled
`lkAddDeclIndFullMod` fns + `sfModeVWireExtEnv`) into `sfModeVRealCompiledPsi` for EVERY
`ro : RoState` (`0` mocks!). -/
theorem sfModeVRealCompiledPsi_conforms_fold (L1Mod L2PlainMod L2Mod : Module)
    (semL2Plain semL2 : Env → Env) (ro : RoState) :
    CodeSpec.Conforms ro
      (sfAddDeclWpFold ro (sfModeVRealCompiledPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro))
      (sfModeVRealCompiledPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro) := by
  intro f p hp as bs xs m Q X h Ψ' hM hA hLe hConf
  have hPsiLe : CodeSpecLe (sfModeVRealCompiledPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro) Ψ' :=
    fun p' a' b' x' m' Q' X' h' => h' Ψ' hM hA hLe hConf
  have hFoldLe : Env.le
      (sfAddDeclWpFold ro (sfModeVRealCompiledPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro))
      (sfAddDeclWpFold ro Ψ') :=
    foldFnEnv_mono_both_w hPsiLe (Env.le_refl _) lkAddDeclIndFullMod.fns
  exact hConf f p hp as bs xs m Q X (hFoldLe f as bs xs m Q X h)

/-! ## 2. Compiled `lk_env_add_decl` Soundness & Non-Inductive Frame/Scratch/Pin Discharges -/

/-- **Unconditional Full-`ro` Compiled `lk_env_add_decl` Entry-to-Body Soundness
(`sfModeVWire_entry_to_body_fullRo`):**
for ANY `ro : RoState` (including full `1,398`-fn x86-64 `roS`!) and ANY monotonic `Ψ₀ :
CodeSpecEnv` (in particular literal `sfModeVNonIndPsi ... ro`), lifts
`lkAddDeclFullEntrySpec → lkAddDeclFullBodySpec` via `sfCbOnlyRo_conforms` +
`lk_env_add_decl_full_wpRoInd` + `wpRoInd_conseq (sfCbOnlyRo_codeExtends ro)` with **ZERO**
`hcs` hypothesis at `ro`! -/
theorem sfModeVWire_entry_to_body_fullRo (Ψ₀ : CodeSpecEnv) (hΨ₀ : CodeSpecMono Ψ₀)
    (ro : RoState) :
    ∀ xs m Q,
      lkAddDeclFullEntrySpec sfModeVWireExtEnv (fun _ => Ψ₀) ro xs m Q (fun _ _ _ _ => False) →
      lkAddDeclFullBodySpec sfModeVWireExtEnv (fun _ => Ψ₀) ro xs m Q (fun _ _ _ _ => False) := by
  intro xs m Q hEntry
  have hcsCb : CodeSpec.Conforms (sfCbOnlyRo ro)
      (lkAddDeclIndFullEnv sfModeVWireExtEnv (fun _ => Ψ₀) (sfCbOnlyRo ro)) Ψ₀ :=
    sfCbOnlyRo_conforms (fun _ => Ψ₀) ro
  have hWpCb : Func.wpRoInd (sfCbOnlyRo ro)
      (lkAddDeclIndFullEnv sfModeVWireExtEnv (fun _ => Ψ₀) (sfCbOnlyRo ro)) Ψ₀
      lk_env_add_decl.body xs m Q (fun _ _ _ _ => False) :=
    lk_env_add_decl_full_wpRoInd sfModeVWireExtEnv (fun _ => Ψ₀) (fun _ => hΨ₀) (sfCbOnlyRo ro)
      hcsCb hEntry
  exact wpRoInd_conseq (sfCbOnlyRo_codeExtends ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) (fun _ _ h => h) (fun _ _ _ _ h => h) _ m hWpCb

/-- Direct `lkSfCheckDeclHooksSpec` lift of `sfModeVWire_entry_to_body_fullRo` for any full
`ro : RoState` and monotonic `Ψ₀`. -/
theorem sfModeVWire_checkDeclHooks_entry_to_body_fullRo (Ψ₀ : CodeSpecEnv)
    (hΨ₀ : CodeSpecMono Ψ₀) (ro : RoState) :
    ∀ xs m Q,
      lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullEntrySpec sfModeVWireExtEnv (fun _ => Ψ₀) ro) xs m Q
        (fun _ _ _ _ => False) →
      lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullBodySpec sfModeVWireExtEnv (fun _ => Ψ₀) ro) xs m Q
        (fun _ _ _ _ => False) := by
  rintro ⟨rt, pool, st, decl, cf, hooks, ⟨⟩⟩ m Q h
  dsimp only [lkSfCheckDeclHooksSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ st = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact h
  rw [ite_eq_right h0] at h ⊢
  rcases h with ⟨env, upEnv, R0, hm0, hbr⟩
  refine ⟨env, upEnv, R0, hm0, ?_⟩
  by_cases he : env = 0#64 ∨ decl = 0#64 ∨ upEnv ≠ 0#64
  · rw [ite_eq_left he] at hbr ⊢; exact hbr
  rw [ite_eq_right he] at hbr ⊢
  refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _ hbr fun ⟨ctxRaw, ⟨⟩⟩ m1 h1 => ?_
  by_cases hc0 : ctxRaw = 0#64
  · rw [ite_eq_left hc0] at h1 ⊢; exact h1
  rw [ite_eq_right hc0] at h1 ⊢
  refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _ h1 fun ⟨opsRaw, ⟨⟩⟩ m2 h2 => ?_
  by_cases ho0 : opsRaw = 0#64
  · rw [ite_eq_left ho0] at h2 ⊢; exact h2
  rw [ite_eq_right ho0] at h2 ⊢
  rcases h2 with ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6,
    o7, Rm, ha1, ha2, ha3, ha4, ha5, hm2, hcont⟩
  exact ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, o7, Rm,
    ha1, ha2, ha3, ha4, ha5, hm2, fun m3 hm3 =>
      sfModeVWire_entry_to_body_fullRo Ψ₀ hΨ₀ ro _ _ _ (hcont m3 hm3)⟩

/-- `0`-hypothesis discharge of `SfKissat10ModeVNonIndWiring.hCoreVm` on real `lkSfRtLiveMod`. -/
theorem sfModeVWire_corevm_in_rtLive :
    "lk_sf_corevm_exec_cb" ∈ lkSfRtLiveMod.fns.map Fn.name := by
  have hGate : lk_sf_corevm_exec_cb ∈ Decode.lkSfGateSrc_fns := by
    simp [Decode.lkSfGateSrc_fns]
  have hDec : lk_sf_corevm_exec_cb ∈ Decode.lkSfDecodeLayer1_fns := by
    simp only [Decode.lkSfDecodeLayer1_fns, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr hGate)))
  have hCore : lk_sf_corevm_exec_cb ∈ lkSfRtCoreEnv_fns := by
    simp only [lkSfRtCoreEnv_fns, List.mem_append]
    exact Or.inr hDec
  have hNm : lk_sf_corevm_exec_cb.name = "lk_sf_corevm_exec_cb" := rfl
  have hLive : lkSfRtLiveNames.contains lk_sf_corevm_exec_cb.name = true := by
    rw [hNm]; t_kernel_rfl
  have hMem : lk_sf_corevm_exec_cb ∈ lkSfRtLiveMod.fns :=
    List.mem_filter.mpr ⟨hCore, hLive⟩
  exact hNm ▸ List.mem_map_of_mem hMem

/-- General scoped `KeepMetaOnFrame` for `SfScratchOwned (sfScratchOwn rt) kept` whenever every
tracked scratch block pointer lies in `ExtFrame`. -/
theorem sfModeVWire_keepMetaOnFrame_of_inFrame {rt : BitVec 64} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    (hIn : ∀ bp ∈ kept, ∀ mF, ExtFrame mF → bp.2 ∈ mF) :
    KeepMetaOnFrame rt ExtFrame (SfScratchOwned (sfScratchOwn rt) kept) :=
  sfScratchOwn_keepMetaOnFrame hIn

/-- `0`-hypothesis `KeepMetaOnFrame` discharge for the exact Kissat-10 arena loop frame
`SfDeclStepExtFrame sfTcStateInitMem sfScratchPad` and `kept := [(216#64, st)]`! -/
theorem sfModeVWire_keepMetaOnFrame_st216 (rt pool envPtr st hooks ctxRaw opsRaw : BitVec 64)
    (RoFrame : Mem 64 → Prop) :
    KeepMetaOnFrame rt
      (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt pool envPtr st hooks ctxRaw opsRaw
        RoFrame)
      (SfScratchOwned (sfScratchOwn rt) [(216#64, st)]) := by
  refine sfScratchOwn_keepMetaOnFrame fun bp hbp mF hF => ?_
  simp only [List.mem_singleton] at hbp
  subst hbp
  have hStFront : (sfTcStateInitMem st rt pool envPtr ⋆
      ((fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
          lkSfCtxMem ctxRaw st hooks mR fu lE pC m) ⋆
        sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame)) mF := by
    dsimp only [SfDeclStepExtFrame] at hF
    fperm hF
  obtain ⟨mSt, _, rfl, _, hSt, _⟩ := sep_iff.mp hStFront
  obtain ⟨Rst, hStCell⟩ := sfTcStateInitMem_header hSt
  have hStCell' : (cell64 st rt ⋆
      (cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envPtr ⋆ Rst)) mSt := by
    fperm hStCell
  have hInSt : st ∈ mSt := by
    obtain ⟨mc, _, rfl, _, hCell, _⟩ := sep_iff.mp hStCell'
    have hMemC : st ∈ mc :=
      (region_mem_iff (cell_to_region (b := 8) hCell) st).mpr ⟨0, by decide, by simp⟩
    exact Std.ExtHashMap.mem_union_iff.mpr (Or.inl hMemC)
  exact Std.ExtHashMap.mem_union_iff.mpr (Or.inl hInSt)

private theorem noQuot_mkNativeBinDecls (sym : String) (b0Nat b1Nat workCap : Nat)
    (ctorNm thmNm : String) (stubRet claimRet : Nat) {idx : Nat} {decl : LkDecl}
    (hAt : (mkNativeBinDecls sym b0Nat b1Nat workCap ctorNm thmNm stubRet claimRet)[idx]? =
      some decl) :
    lkDeclPinOn decl = false := by
  rcases idx with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | idx
  all_goals
    simp only [mkNativeBinDecls, mkNativeBinPreludeDecls,
      List.cons_append, List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hAt
  all_goals (subst hAt; rfl)

/-- `0`-hypothesis proof that NO declaration in real `bs_kissat_decls` is `.quotDecl`, so
`lkDeclPinOn decl = false` across ALL `10/10` entries! -/
theorem sfModeVWire_noQuot_bsKissat {idx : Nat} {decl : LkDecl}
    (hAt : bs_kissat_decls[idx]? = some decl) :
    lkDeclPinOn decl = false :=
  noQuot_mkNativeBinDecls _ _ _ _ _ _ _ _ hAt

/-- Clean aligned + `SfEnvLiveCore` non-inductive `envWf3aStd` discharge for EVERY declaration of
`bs_kissat_decls` (discharging `ExtraLivePinSafe` unconditionally via `lkDeclPinOn decl = false`!).
-/
theorem sfModeVWire_envWf3aStd_clean {rt pool envPtr st hooks ctxRaw opsRaw
    pChk pES pIP pDE pAI : BitVec 64} {lkenv : LkEnv} {H0 : LkHeapMap}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {RoFrame Fwf : Mem 64 → Prop} {m3 : Mem 64} {decl : LkDecl}
    (hPinOff : lkDeclPinOn decl = false) (hOpsAl : opsRaw.toNat % 8 = 0)
    (hSep : (SfEnvLiveCore rt H0 envPtr lkenv ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      SfDeclStepExtFrame StInitMem sfScratchPad rt pool envPtr st hooks ctxRaw opsRaw RoFrame ⋆
      Fwf) m3) :
    opsRaw.toNat % 8 = 0 ∧
    (∃ F', (SfEnvLiveCore rt H0 envPtr lkenv ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      SfDeclStepExtFrame StInitMem sfScratchPad rt pool envPtr st hooks ctxRaw opsRaw RoFrame ⋆
      F') m3) ∧
    (lkDeclPinOn decl = true → lkenv.quotInit = false →
      ∀ regs live rm R, rm.delCap < 2 ^ 64 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m3 →
        ExtraLivePinSafe rt H0 rm live m3) :=
  ⟨hOpsAl, ⟨Fwf, hSep⟩, fun hPin => by rw [hPinOff] at hPin; cases hPin⟩

end

/-! ## 3. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 sfModeVWireExtEnv
#assert_std3 sfCallbackSyms
#assert_std3 sfModeVWireExtEnv_compat
#assert_std3 sfModeVWireExtEnv_realized
#assert_std3 lkAddDeclIndFullEnv_not_callback
#assert_std3 sfCbOnlyRo
#assert_std3 sfCbOnlyRo_codeExtends
#assert_std3 sfCbOnlyRo_adOpsRoMatch_iff
#assert_std3 sfCbOnlyRo_conforms
#assert_std3 sfModeVNonIndPsi
#assert_std3 sfModeVNonIndPsi_mono
#assert_std3 sf3bAdCode_le_modeVNonIndPsi
#assert_std3 sf3bAdCodeWithNb_le_modeVNonIndPsi
#assert_std3 sfAddDeclWpFold
#assert_std3 sfModeVRealCompiledPsi
#assert_std3 sfModeVRealCompiledPsi_mono
#assert_std3 sfModeVRealCompiledPsi_all
#assert_std3 sfModeVNonIndPsi_le_realCompiledPsi
#assert_std3 sfModeVRealCompiledPsi_conforms_fold
#assert_std3 sfModeVWire_entry_to_body_fullRo
#assert_std3 sfModeVWire_checkDeclHooks_entry_to_body_fullRo
#assert_std3 sfModeVWire_corevm_in_rtLive
#assert_std3 sfModeVWire_keepMetaOnFrame_of_inFrame
#assert_std3 sfModeVWire_keepMetaOnFrame_st216
#assert_std3 sfModeVWire_noQuot_bsKissat
#assert_std3 sfModeVWire_envWf3aStd_clean

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVNonIndWireBase
