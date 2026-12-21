/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndPinnedSoundBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVNonIndWireTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# SingleFile Kissat10 Non-Inductive Pinned Soundness — Pin 3 `CodeSpecAll` for `sfModeVNonIndPsi`
(`SingleFile/UnivKissatNonIndPinnedSoundPsi`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `0` `maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` new open hypothesis structures) Pin 3 discharge:

- `sfAllCallbackSyms`, `RoCallbackCodeAddrInj`: standard `ro.codeAddr` injectivity across all
  SingleFile callback symbols (`sfCallbackSyms` + `sfIndCbFns`).
- `sfModeVNonIndPsi_codeSpecAll`: proves literal
  `CodeSpecAll (sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro)` under
  `RoCallbackCodeAddrInj ro`, bypassing `MR 117` Obstruction 3 constructively!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndPinnedSoundPsi

open LeanQbe.T hiding VEnv
open LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs (SpecMono)
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpBase (EnvPostMono)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpTop (CodeSpecAll)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVNonIndWireBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndPinnedSoundBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissatNonIndPinnedSoundPsi leaked arch imports: {arch.toList}"

public section

/-! ## 1. Pin 3: `RoCallbackCodeAddrInj` & `CodeSpecAll` for `sfModeVNonIndPsi` -/

/-- Complete SingleFile callback symbol list covering `sfCallbackSyms` and `sfIndCbFns`. -/
@[expose] def sfAllCallbackSyms : List Sym :=
  sfCallbackSyms ++
    ["lk_sf_ind_whnf", "lk_sf_ind_infer", "lk_sf_ind_check",
     "lk_sf_ind_ensure_sort", "lk_sf_ind_ensure_type", "lk_sf_ind_is_def_eq"]

/-- Standard `ro.codeAddr` injectivity across `sfAllCallbackSyms` (true on every compiled
`RoCodeImage` assigning distinct addresses to distinct callback functions). -/
@[expose] def RoCallbackCodeAddrInj (ro : RoState) : Prop :=
  ∀ s1 ∈ sfAllCallbackSyms, ∀ s2 ∈ sfAllCallbackSyms, ∀ p : BitVec 64,
    ro.codeAddr s1 = some p → ro.codeAddr s2 = some p → s1 = s2


private theorem sfBotCodeSpec_all : CodeSpecAll sfBotCodeSpec := by
  intro ι hne _ _ _ _ _ _ _ hAll
  obtain ⟨i0⟩ := hne; exact False.elim (hAll i0)

private theorem sfBotCodeSpec_specMono : ∀ p as bs, SpecMono (sfBotCodeSpec p as bs) :=
  fun _ _ _ _ _ _ _ _ _ h _ => False.elim h

private theorem sfSingletonCodeSpec_all (ro : RoState) (sym : Sym) (as0 bs0 : List Ty)
    {S : Spec as0 bs0}
    (hA : ∀ {ι : Type} [Nonempty ι] {xs : Tup Val as0} {m : Mem 64} {Qs : ι → Post bs0} {X : XPost},
      (∀ i, S xs m (Qs i) X) → S xs m (fun r m' => ∀ i, Qs i r m') X) :
    CodeSpecAll (sfSingletonCodeSpec ro sym as0 bs0 S) := by
  intro ι hne p as bs xs m Qs X hAll
  haveI : Nonempty ι := hne
  obtain ⟨i0⟩ := hne
  obtain ⟨ha, hb, hca, _⟩ := hAll i0
  subst ha; subst hb
  exact ⟨rfl, rfl, hca, hA fun i => (hAll i).2.2.2⟩

private theorem sfFnsCodeSpec_all (ro : RoState) {Γ : Env} (hA : EnvAll Γ) {fns : List Fn}
    (hNd : (fns.map Fn.name).Nodup)
    (hInj : ∀ f1 ∈ fns, ∀ f2 ∈ fns, ∀ p,
      ro.codeAddr f1.name = some p → ro.codeAddr f2.name = some p → f1.name = f2.name) :
    CodeSpecAll (sfFnsCodeSpec ro Γ fns) := by
  intro ι hne p as bs xs m Qs X hAll
  haveI : Nonempty ι := hne
  obtain ⟨i0⟩ := hne
  obtain ⟨f0, hf0, ha, hb, hca0, _⟩ := hAll i0
  subst ha; subst hb
  refine ⟨f0, hf0, rfl, rfl, hca0, hA fun i => ?_⟩
  obtain ⟨fi, hfi, hai, hbi, hcai, hGi⟩ := hAll i
  have hnmEq : fi.name = f0.name := hInj fi hfi f0 hf0 p hcai hca0
  have hfEq : fi = f0 := by
    clear hAll hGi hcai hai hbi
    induction fns with
    | nil => cases hf0
    | cons a l ih =>
      obtain ⟨haNot, hlNd⟩ := List.nodup_cons.mp hNd
      rcases List.mem_cons.mp hfi with rfl | hfi' <;> rcases List.mem_cons.mp hf0 with rfl | hf0'
      · rfl
      · exact False.elim (haNot (hnmEq ▸ List.mem_map_of_mem hf0'))
      · exact False.elim (haNot (hnmEq.symm ▸ List.mem_map_of_mem hfi'))
      · exact ih hlNd (fun x hx y hy q h1 h2 =>
          hInj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) q h1 h2) hf0' hfi'
  subst hfEq; exact hGi

private theorem sfCanonΓL1_meta {L1Mod : Module} (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf) (ro : RoState) :
    EnvPostMono (sfCanonΓL1 L1Mod ro) ∧ EnvXMono (sfCanonΓL1 L1Mod ro) ∧
    EnvAll (sfCanonΓL1 L1Mod ro) := by
  unfold sfCanonΓL1
  refine ⟨foldFnEnv_postMono (fun _ _ _ _ _ _ _ _ _ h => False.elim h) L1Mod.fns,
    envXFree_to_xMono (foldFnEnv_xFree _ _ _ _),
    foldFnEnv_all sfBotCodeSpec_specMono sfBotCodeSpec_all
      (fun _ _ _ _ _ _ _ _ _ h => False.elim h) (fun _ _ _ _ _ _ _ _ _ h => False.elim h)
      (fun {_} hne _ _ _ _ _ _ _ h => let ⟨i0⟩ := hne; False.elim (h i0)) L1Mod.fns hL1Wf⟩

private theorem sfCanonΓplain_meta {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSP_M : ∀ Γ, EnvPostMono Γ → EnvPostMono (semL2Plain Γ))
    (hSP_A : ∀ Γ, EnvAll Γ → EnvAll (semL2Plain Γ)) (ro : RoState) :
    EnvPostMono (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) ∧
    EnvXMono (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) ∧
    EnvAll (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) := by
  obtain ⟨h1M, h1X, h1A⟩ := sfCanonΓL1_meta hL1Wf ro
  have h1XFree : EnvXFree (sfCanonΓL1 L1Mod ro) := foldFnEnv_xFree _ _ _ _
  have h1bM : EnvPostMono (sfCanonΓ1bPlain L1Mod ro) :=
    foldFnEnv_postMono h1M lkSfAccHookMod.fns
  have h1bX : EnvXMono (sfCanonΓ1bPlain L1Mod ro) :=
    envXFree_to_xMono (foldFnEnv_xFree _ _ _ _)
  have h1bA : EnvAll (sfCanonΓ1bPlain L1Mod ro) :=
    foldFnEnv_all sfBotCodeSpec_specMono sfBotCodeSpec_all
      h1M h1X h1A lkSfAccHookMod.fns lkSfAccHook_fns_wf
  have h2M : EnvPostMono (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro) :=
    extendSemEnv_postMono (hSP_M _) h1bM
  have h2X : EnvXMono (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro) :=
    envXFree_to_xMono (extendSemEnv_xFree _ _ _)
  have h2A : EnvAll (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro) :=
    extendSemEnv_all (hSP_A _) h1bA
  have hSyWf : ∀ f ∈ ([lk_sf_sync_ctx_env] : List Fn), f.Wf := fun f hf => by
    simp only [List.mem_singleton] at hf; subst hf
    exact lk_sf_sync_ctx_env_wf
  have hSyM : EnvPostMono (sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro) :=
    foldFnEnv_postMono h2M [lk_sf_sync_ctx_env]
  have hSyX : EnvXMono (sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro) :=
    envXFree_to_xMono (foldFnEnv_xFree _ _ _ _)
  have hSyA : EnvAll (sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro) :=
    foldFnEnv_all sfBotCodeSpec_specMono sfBotCodeSpec_all
      h2M h2X h2A [lk_sf_sync_ctx_env] hSyWf
  have hMvWf : ∀ f ∈ lkSfModeVSrc_fns, f.Wf := fun f hf =>
    lkSfAdLayer_fns_wf f (by
      have hsub : List.Sublist lkSfModeVSrc_fns lkSfAdLayer_fns :=
        (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
      exact hsub.subset hf)
  have hCvM : ∀ p as bs, SpecMono (sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro p as bs) := by
    intro p as bs xs m Q₁ Q₂ X₁ X₂ ⟨ha, hb, hca, hs⟩ himp
    subst ha; subst hb
    exact ⟨rfl, rfl, hca, h1XFree _ _ _ _ _ _ X₁ X₂ (h1M _ _ _ _ _ _ _ _ himp hs)⟩
  have hCvA : CodeSpecAll (sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro) :=
    sfSingletonCodeSpec_all ro _ _ _ (fun h => h1A h)
  exact ⟨foldFnEnv_postMono hSyM lkSfModeVSrc_fns,
    envXFree_to_xMono (foldFnEnv_xFree _ _ _ _),
    foldFnEnv_all hCvM hCvA hSyM hSyX hSyA lkSfModeVSrc_fns hMvWf⟩

private theorem sfNativeBinPlainΓ_meta {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSP_M : ∀ Γ, EnvPostMono Γ → EnvPostMono (semL2Plain Γ))
    (hSP_A : ∀ Γ, EnvAll Γ → EnvAll (semL2Plain Γ)) (ro : RoState)
    (bin : VerifiedNativeBin) :
    EnvPostMono (sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain ro [bin]) ∧
    EnvXMono (sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain ro [bin]) ∧
    EnvAll (sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain ro [bin]) := by
  obtain ⟨hpM, hpX, hpA⟩ := sfCanonΓplain_meta hL1Wf hSP_M hSP_A ro
  have hBinM : ∀ p as bs, SpecMono (lkSfNativeBinsCodeSpec ro [bin] p as bs) := by
    intro p as bs xs m Q₁ Q₂ _ _ ⟨b, hb, ha, hr, hca, hs⟩ himp
    subst ha; subst hr
    obtain ⟨b0, b1, wC, hwp, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hm, hQ⟩ := hs
    exact ⟨b, hb, rfl, rfl, hca, b0, b1, wC, hwp, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      hm, fun m' hm' => himp _ m' (hQ m' hm')⟩
  exact ⟨foldFnEnv_postMono hpM lkSfNativeBinMod.fns,
    envXFree_to_xMono (foldFnEnv_xFree _ _ _ _),
    foldFnEnv_all hBinM (lkSfNativeBinsCodeSpec_single_all ro bin) hpM hpX hpA
      lkSfNativeBinMod.fns lkSfNativeBin_fns_wf⟩

private theorem sfCanonΓ3bPreWithNb_meta {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSP_M : ∀ Γ, EnvPostMono Γ → EnvPostMono (semL2Plain Γ))
    (hSP_A : ∀ Γ, EnvAll Γ → EnvAll (semL2Plain Γ))
    (hS_M : ∀ Γ, EnvPostMono Γ → EnvPostMono (semL2 Γ))
    (hS_A : ∀ Γ, EnvAll Γ → EnvAll (semL2 Γ))
    {ro : RoState} (hInj : RoCallbackCodeAddrInj ro) :
    EnvPostMono (sfCanonΓ3bPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2
      [bvSolveVerifiedBin] ro) ∧
    EnvXMono (sfCanonΓ3bPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2
      [bvSolveVerifiedBin] ro) ∧
    EnvAll (sfCanonΓ3bPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2
      [bvSolveVerifiedBin] ro) := by
  obtain ⟨h1M, h1X, h1A⟩ := sfCanonΓL1_meta hL1Wf ro
  obtain ⟨_, _, hpA⟩ := sfCanonΓplain_meta hL1Wf hSP_M hSP_A ro
  obtain ⟨_, _, hnbA⟩ := sfNativeBinPlainΓ_meta hL1Wf hSP_M hSP_A ro bvSolveVerifiedBin
  have hMvNbM : ∀ p as bs,
      SpecMono (sfModeVAndNbCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (fun r => sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain r [bvSolveVerifiedBin]) ro
        p as bs) :=
    sfModeVAndNbCodeSpec_specMono L1Mod L2PlainMod semL2Plain [bvSolveVerifiedBin] ro
  have hMvNbA : CodeSpecAll (sfModeVAndNbCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
      (fun r => sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain r [bvSolveVerifiedBin]) ro) := by
    intro ι hne p as bs xs m Qs X hAll
    haveI : Nonempty ι := hne
    obtain ⟨i0⟩ := hne
    rcases hAll i0 with ⟨ha, hb, hca0, _⟩ | ⟨hca0, ha, hb, _⟩
    · subst ha; subst hb
      refine Or.inl ⟨rfl, rfl, hca0, hpA fun i => ?_⟩
      rcases hAll i with ⟨_, _, _, hs⟩ | ⟨hcaNb, _, _, _⟩
      · exact hs
      · exact False.elim (by
          have heq := hInj "lk_sf_mode_v_cb" (by decide) "lk_sf_native_bin_cb" (by decide) p
            hca0 hcaNb
          cases heq)
    · subst ha; subst hb
      refine Or.inr ⟨hca0, rfl, rfl, hnbA fun i => ?_⟩
      rcases hAll i with ⟨_, _, hcaMv, _⟩ | ⟨_, _, _, hs⟩
      · exact False.elim (by
          have heq := hInj "lk_sf_mode_v_cb" (by decide) "lk_sf_native_bin_cb" (by decide) p
            hcaMv hca0
          cases heq)
      · exact hs
  have h1bM : EnvPostMono (sfCanonΓ1bWithNb L1Mod L2PlainMod semL2Plain [bvSolveVerifiedBin] ro) :=
    foldFnEnv_postMono h1M lkSfAccHookMod.fns
  have h1bX : EnvXMono (sfCanonΓ1bWithNb L1Mod L2PlainMod semL2Plain [bvSolveVerifiedBin] ro) :=
    envXFree_to_xMono (foldFnEnv_xFree _ _ _ _)
  have h1bA : EnvAll (sfCanonΓ1bWithNb L1Mod L2PlainMod semL2Plain [bvSolveVerifiedBin] ro) :=
    foldFnEnv_all hMvNbM hMvNbA h1M h1X h1A lkSfAccHookMod.fns lkSfAccHook_fns_wf
  have h2M : EnvPostMono (sfCanonΓ2WithNb L1Mod L2PlainMod L2Mod semL2Plain semL2
      [bvSolveVerifiedBin] ro) := extendSemEnv_postMono (hS_M _) h1bM
  have h2X : EnvXMono (sfCanonΓ2WithNb L1Mod L2PlainMod L2Mod semL2Plain semL2
      [bvSolveVerifiedBin] ro) := envXFree_to_xMono (extendSemEnv_xFree _ _ _)
  have h2A : EnvAll (sfCanonΓ2WithNb L1Mod L2PlainMod L2Mod semL2Plain semL2
      [bvSolveVerifiedBin] ro) := extendSemEnv_all (hS_A _) h1bA
  have h3aPreWf : ∀ f ∈ lkSfIndHelperSrc_fns, f.Wf := fun f hf =>
    lkSfIndLayer_fns_wf f (by
      have hsub : List.Sublist lkSfIndHelperSrc_fns lkSfIndLayer_fns := by
        dsimp only [lkSfIndLayer_fns]
        exact List.sublist_append_left _ _
      exact hsub.subset hf)
  have h3aPreM : EnvPostMono (sfCanonΓ3aPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2
      [bvSolveVerifiedBin] ro) := foldFnEnv_postMono h2M lkSfIndHelperSrc_fns
  have h3aPreXFree : EnvXFree (sfCanonΓ3aPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2
      [bvSolveVerifiedBin] ro) := foldFnEnv_xFree _ _ _ _
  have h3aPreX : EnvXMono (sfCanonΓ3aPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2
      [bvSolveVerifiedBin] ro) := envXFree_to_xMono h3aPreXFree
  have h3aPreA : EnvAll (sfCanonΓ3aPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2
      [bvSolveVerifiedBin] ro) :=
    foldFnEnv_all sfBotCodeSpec_specMono sfBotCodeSpec_all
      h2M h2X h2A lkSfIndHelperSrc_fns h3aPreWf
  have hIndM : ∀ p as bs, SpecMono (sfIndCodeSpec (sfCanonΓ3aPreWithNb L1Mod L2PlainMod L2Mod
      semL2Plain semL2 [bvSolveVerifiedBin]) ro p as bs) := by
    intro p as bs xs m Q₁ Q₂ X₁ X₂ ⟨f, hf, ha, hb, hca, hG⟩ himp
    subst ha; subst hb
    exact ⟨f, hf, rfl, rfl, hca, h3aPreXFree _ _ _ _ _ _ X₁ X₂ (h3aPreM _ _ _ _ _ _ _ _ himp hG)⟩
  have hIndNames : sfIndCbFns.map Fn.name =
      ["lk_sf_ind_whnf", "lk_sf_ind_infer", "lk_sf_ind_check",
       "lk_sf_ind_ensure_sort", "lk_sf_ind_ensure_type", "lk_sf_ind_is_def_eq"] := rfl
  have hIndNd : (sfIndCbFns.map Fn.name).Nodup := by rw [hIndNames]; decide
  have hIndA : CodeSpecAll (sfIndCodeSpec (sfCanonΓ3aPreWithNb L1Mod L2PlainMod L2Mod semL2Plain
      semL2 [bvSolveVerifiedBin]) ro) :=
    sfFnsCodeSpec_all ro h3aPreA hIndNd fun f1 hf1 f2 hf2 p h1 h2 =>
      hInj f1.name (by
          dsimp only [sfAllCallbackSyms]; rw [← hIndNames]
          exact List.mem_append_right _ (List.mem_map_of_mem hf1))
        f2.name (by
          dsimp only [sfAllCallbackSyms]; rw [← hIndNames]
          exact List.mem_append_right _ (List.mem_map_of_mem hf2)) p h1 h2
  have h3aPostWf : ∀ f ∈ sf3aPostFns, f.Wf := fun f hf =>
    lkSfIndLayer_fns_wf f (by
      dsimp only [sf3aPostFns, lkSfIndLayer_fns] at hf ⊢
      rcases List.mem_append.mp hf with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h1))
        · exact List.mem_append_left _ (List.mem_append_right _ h2)
      · exact List.mem_append_right _ h3)
  have h3aM : EnvPostMono (sfCanonΓ3aWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2
      [bvSolveVerifiedBin] ro) := foldFnEnv_postMono h3aPreM sf3aPostFns
  have h3aX : EnvXMono (sfCanonΓ3aWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2
      [bvSolveVerifiedBin] ro) := envXFree_to_xMono (foldFnEnv_xFree _ _ _ _)
  have h3aA : EnvAll (sfCanonΓ3aWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2
      [bvSolveVerifiedBin] ro) :=
    foldFnEnv_all hIndM hIndA h3aPreM h3aPreX h3aPreA sf3aPostFns h3aPostWf
  have h3bPreWf : ∀ f ∈ lkSfAdCbSrc_fns, f.Wf := fun f hf =>
    lkSfAdLayer_fns_wf f (by
      dsimp only [lkSfAdLayer_fns]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hf)))
  exact ⟨foldFnEnv_postMono h3aM lkSfAdCbSrc_fns,
    envXFree_to_xMono (foldFnEnv_xFree _ _ _ _),
    foldFnEnv_all sfBotCodeSpec_specMono sfBotCodeSpec_all
      h3aM h3aX h3aA lkSfAdCbSrc_fns h3bPreWf⟩

private theorem sfModeVNonIndPsi_branch_sym
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env} {ro : RoState}
    {p : BitVec 64} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro p as bs xs m Q X) :
    (∃ f ∈ lkSfAdCbSrc_fns, ∃ (ha : as = f.as) (hb : bs = f.rs), ro.codeAddr f.name = some p ∧
      sfCanonΓ3bPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro
        f.name f.as f.rs (ha ▸ xs) m (hb ▸ Q) X) ∨
    (∃ (ha : as = lk_sf_ad_add_inductive.as) (hb : bs = lk_sf_ad_add_inductive.rs),
      ro.codeAddr "lk_sf_ad_add_inductive" = some p ∧
      sfCanonΓ3bPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro
        "lk_sf_ad_add_inductive" lk_sf_ad_add_inductive.as lk_sf_ad_add_inductive.rs
        (ha ▸ xs) m (hb ▸ Q) X) ∨
    (∃ (ha : as = [i64, i64, i64, i64, i64, i64]) (hb : bs = [i32]),
      ro.codeAddr "lk_sf_corevm_exec_cb" = some p ∧
      sfCanonΓ3bPreWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro
        "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32] (ha ▸ xs) m (hb ▸ Q) X) ∨
    (∃ (ha : as = [i64, i64, i64, i64]) (hb : bs = [i64]),
      ro.codeAddr "lk_sf_mode_v_cb" = some p ∧
      sfCanonΓplain L1Mod L2PlainMod semL2Plain ro
        "lk_sf_mode_v_cb" [i64, i64, i64, i64] [i64] (ha ▸ xs) m (hb ▸ Q) X) ∨
    (∃ (ha : as = [i64, i64, i64, i64]) (hb : bs = [i64]),
      ro.codeAddr "lk_sf_native_bin_cb" = some p ∧
      sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain ro [bvSolveVerifiedBin]
        "lk_sf_native_bin_cb" [i64, i64, i64, i64] [i64] (ha ▸ xs) m (hb ▸ Q) X) := by
  rcases h with h3b | hMvNb
  · rcases h3b with hAd | hRest
    · exact Or.inl hAd
    · rcases hRest with hInd | hRest2
      · exact Or.inr (Or.inl hInd)
      · rcases hRest2 with hCv | hMv
        · exact Or.inr (Or.inr (Or.inl hCv))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hMv)))
  · rcases hMvNb with hMv | ⟨hca, ha, hb, hs⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl hMv)))
    · subst ha; subst hb; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hca, hs⟩)))

/-- **Pin 3 Discharge (`sfModeVNonIndPsi_codeSpecAll`):**
under standard `RoCallbackCodeAddrInj ro` (true on every real compiled `RoCodeImage`!),
`deps : Sf5StageCanonDeps`, and `EnvPostMono ∧ EnvAll`-preserving Layer-2 SCC semantics
`(semL2Plain, semL2)`, literal **`sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro`**
satisfies **`CodeSpecAll`** constructively (bypassing `MR 117` Obstruction 3!). -/
theorem sfModeVNonIndPsi_codeSpecAll {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (hSP_M : ∀ Γ, EnvPostMono Γ → EnvPostMono (semL2Plain Γ))
    (hSP_A : ∀ Γ, EnvAll Γ → EnvAll (semL2Plain Γ))
    (hS_M : ∀ Γ, EnvPostMono Γ → EnvPostMono (semL2 Γ))
    (hS_A : ∀ Γ, EnvAll Γ → EnvAll (semL2 Γ))
    {ro : RoState} (hInj : RoCallbackCodeAddrInj ro) :
    CodeSpecAll (sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro) := by
  obtain ⟨_, _, hpA⟩ := sfCanonΓplain_meta deps.hL1Wf hSP_M hSP_A ro
  obtain ⟨_, _, hnbA⟩ := sfNativeBinPlainΓ_meta deps.hL1Wf hSP_M hSP_A ro bvSolveVerifiedBin
  obtain ⟨_, _, h3bA⟩ := sfCanonΓ3bPreWithNb_meta deps.hL1Wf hSP_M hSP_A hS_M hS_A hInj
  have hAdNames : lkSfAdCbSrc_fns.map Fn.name =
      ["lk_sf_ad_check", "lk_sf_ad_ensure_sort", "lk_sf_ad_is_prop", "lk_sf_ad_is_def_eq"] := rfl
  have hAdMem : ∀ f ∈ lkSfAdCbSrc_fns, f.name ∈ sfAllCallbackSyms := fun f hf => by
    have hm : f.name ∈ ["lk_sf_ad_check", "lk_sf_ad_ensure_sort", "lk_sf_ad_is_prop",
        "lk_sf_ad_is_def_eq"] := hAdNames ▸ List.mem_map_of_mem hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h <;> rw [h] <;> decide
  have hAdNe : ∀ f ∈ lkSfAdCbSrc_fns, f.name ≠ "lk_sf_ad_add_inductive" ∧
      f.name ≠ "lk_sf_corevm_exec_cb" ∧ f.name ≠ "lk_sf_mode_v_cb" ∧
      f.name ≠ "lk_sf_native_bin_cb" := fun f hf => by
    have hm : f.name ∈ ["lk_sf_ad_check", "lk_sf_ad_ensure_sort", "lk_sf_ad_is_prop",
        "lk_sf_ad_is_def_eq"] := hAdNames ▸ List.mem_map_of_mem hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h <;> rw [h] <;> decide
  have hAdNd : (lkSfAdCbSrc_fns.map Fn.name).Nodup := by rw [hAdNames]; decide
  intro ι hne p as bs xs m Qs X hAll
  haveI : Nonempty ι := hne
  obtain ⟨i0⟩ := hne
  rcases sfModeVNonIndPsi_branch_sym (hAll i0) with
    ⟨f0, hf0, ha, hb, hca0, _⟩ | ⟨ha, hb, hca0, _⟩ | ⟨ha, hb, hca0, _⟩ |
    ⟨ha, hb, hca0, _⟩ | ⟨ha, hb, hca0, _⟩
  · subst ha; subst hb
    refine Or.inl (Or.inl (sfFnsCodeSpec_all ro h3bA hAdNd
      (fun f1 hf1 f2 hf2 q h1 h2 => hInj _ (hAdMem f1 hf1) _ (hAdMem f2 hf2) q h1 h2)
      (fun i => ?_)))
    rcases sfModeVNonIndPsi_branch_sym (hAll i) with
      ⟨fi, hfi, hai, hbi, hcai, hGi⟩ | ⟨_, _, hcaI, _⟩ | ⟨_, _, hcaC, _⟩ |
      ⟨_, _, hcaM, _⟩ | ⟨_, _, hcaN, _⟩
    · exact ⟨fi, hfi, hai, hbi, hcai, hGi⟩
    · exact False.elim ((hAdNe f0 hf0).1 (hInj _ (hAdMem f0 hf0) _ (by decide) p hca0 hcaI))
    · exact False.elim ((hAdNe f0 hf0).2.1 (hInj _ (hAdMem f0 hf0) _ (by decide) p hca0 hcaC))
    · exact False.elim ((hAdNe f0 hf0).2.2.1 (hInj _ (hAdMem f0 hf0) _ (by decide) p hca0 hcaM))
    · exact False.elim ((hAdNe f0 hf0).2.2.2 (hInj _ (hAdMem f0 hf0) _ (by decide) p hca0 hcaN))
  · subst ha; subst hb
    refine Or.inl (Or.inr (Or.inl ⟨rfl, rfl, hca0, h3bA fun i => ?_⟩))
    rcases sfModeVNonIndPsi_branch_sym (hAll i) with
      ⟨fi, hfi, _, _, hcaF, _⟩ | ⟨_, _, _, hGi⟩ | ⟨_, _, hcaC, _⟩ |
      ⟨_, _, hcaM, _⟩ | ⟨_, _, hcaN, _⟩
    · exact False.elim ((hAdNe fi hfi).1 (hInj _ (hAdMem fi hfi) _ (by decide) p hcaF hca0))
    · exact hGi
    · exact False.elim (by
        have := hInj "lk_sf_ad_add_inductive" (by decide) "lk_sf_corevm_exec_cb" (by decide) p
          hca0 hcaC; cases this)
    · exact False.elim (by
        have := hInj "lk_sf_ad_add_inductive" (by decide) "lk_sf_mode_v_cb" (by decide) p
          hca0 hcaM; cases this)
    · exact False.elim (by
        have := hInj "lk_sf_ad_add_inductive" (by decide) "lk_sf_native_bin_cb" (by decide) p
          hca0 hcaN; cases this)
  · subst ha; subst hb
    refine Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hca0, h3bA fun i => ?_⟩)))
    rcases sfModeVNonIndPsi_branch_sym (hAll i) with
      ⟨fi, hfi, _, _, hcaF, _⟩ | ⟨_, _, hcaI, _⟩ | ⟨_, _, _, hGi⟩ |
      ⟨_, _, hcaM, _⟩ | ⟨_, _, hcaN, _⟩
    · exact False.elim ((hAdNe fi hfi).2.1 (hInj _ (hAdMem fi hfi) _ (by decide) p hcaF hca0))
    · exact False.elim (by
        have := hInj "lk_sf_corevm_exec_cb" (by decide) "lk_sf_ad_add_inductive" (by decide) p
          hca0 hcaI; cases this)
    · exact hGi
    · exact False.elim (by
        have := hInj "lk_sf_corevm_exec_cb" (by decide) "lk_sf_mode_v_cb" (by decide) p
          hca0 hcaM; cases this)
    · exact False.elim (by
        have := hInj "lk_sf_corevm_exec_cb" (by decide) "lk_sf_native_bin_cb" (by decide) p
          hca0 hcaN; cases this)
  · subst ha; subst hb
    refine Or.inr (Or.inl ⟨rfl, rfl, hca0, hpA fun i => ?_⟩)
    rcases sfModeVNonIndPsi_branch_sym (hAll i) with
      ⟨fi, hfi, _, _, hcaF, _⟩ | ⟨_, _, hcaI, _⟩ | ⟨_, _, hcaC, _⟩ |
      ⟨_, _, _, hGi⟩ | ⟨_, _, hcaN, _⟩
    · exact False.elim ((hAdNe fi hfi).2.2.1 (hInj _ (hAdMem fi hfi) _ (by decide) p hcaF hca0))
    · exact False.elim (by
        have := hInj "lk_sf_mode_v_cb" (by decide) "lk_sf_ad_add_inductive" (by decide) p
          hca0 hcaI; cases this)
    · exact False.elim (by
        have := hInj "lk_sf_mode_v_cb" (by decide) "lk_sf_corevm_exec_cb" (by decide) p
          hca0 hcaC; cases this)
    · exact hGi
    · exact False.elim (by
        have := hInj "lk_sf_mode_v_cb" (by decide) "lk_sf_native_bin_cb" (by decide) p
          hca0 hcaN; cases this)
  · subst ha; subst hb
    refine Or.inr (Or.inr ⟨hca0, rfl, rfl, hnbA fun i => ?_⟩)
    rcases sfModeVNonIndPsi_branch_sym (hAll i) with
      ⟨fi, hfi, _, _, hcaF, _⟩ | ⟨_, _, hcaI, _⟩ | ⟨_, _, hcaC, _⟩ |
      ⟨_, _, hcaM, _⟩ | ⟨_, _, _, hGi⟩
    · exact False.elim ((hAdNe fi hfi).2.2.2 (hInj _ (hAdMem fi hfi) _ (by decide) p hcaF hca0))
    · exact False.elim (by
        have := hInj "lk_sf_native_bin_cb" (by decide) "lk_sf_ad_add_inductive" (by decide) p
          hca0 hcaI; cases this)
    · exact False.elim (by
        have := hInj "lk_sf_native_bin_cb" (by decide) "lk_sf_corevm_exec_cb" (by decide) p
          hca0 hcaC; cases this)
    · exact False.elim (by
        have := hInj "lk_sf_native_bin_cb" (by decide) "lk_sf_mode_v_cb" (by decide) p
          hca0 hcaM; cases this)
    · exact hGi


end

/-! ## Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 sfAllCallbackSyms
#assert_std3 RoCallbackCodeAddrInj
#assert_std3 sfModeVNonIndPsi_codeSpecAll

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndPinnedSoundPsi
