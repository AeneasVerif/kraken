/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverBodyCloseChain
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepGates
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Capstone Sound Step — Concrete `S_declOut`, `hDeclOutPre`, `hOutM`, & `ΓpreDH` Conjunction
(`SingleFile/UnivV2CapstoneSoundStepBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/
`abbrev .*Hyp`**):

1. **Concrete `S_declOut` + `0`-Hypothesis `hDeclOutPre` & `hOutM`:**
   - `lkSfV2AdPostPreDeclHooks`: exact prefix immediately before `lk_sf_v2_check_decl_hooks`.
   - `sfV2CapstoneDeclOutSpec`: binds `lk_sf_v2_check_decl_hooks` directly to its compiled
     `foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclsHooks` semantics, proving:
     - `sfV2CapstoneDeclOutSpec_has` (`hDeclOutPre`, `0` hypotheses!),
     - `sfV2CapstoneDeclOutSpec_mono` (`hOutM`, only `EnvXFree Γ0`!),
     - `sfV2CapstoneDeclOutSpec_of_preDeclHooks` (direct entry into `lk_sf_v2_check_decl_hooks`).
2. **Compiled `ΓpreDH` Postcondition Monotonicity & Conjunction (`v2ObsEnvConj`):**
   - `lkSfV2AdPostPreDeclHooks_wf` (from `lkSfV2AdLayer_fns_wf`),
   - `v2PreDeclHooks_postMono`, `v2PreDeclHooks_all`, and `v2PreDeclHooks_conj`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepBase

open LeanQbe.T LeanQbe.T.Native
open Env.AddDecl Env.QuotProofs
open Kernel KernelV2 Wp FullWpCanon
open UnivV2DriverBodyCloseChain UnivV2IndObsBase UnivV2CapstoneSoundStepGates

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2CapstoneSoundStepBase leaked arch imports: {arch.toList}"

public section

/-- Exact prefix of `lkSfV2AdPostFns` immediately before `lk_sf_v2_check_decl_hooks`. -/
@[expose] def lkSfV2AdPostPreDeclHooks : List Fn :=
  lkAddDecl_fns ++ lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
  lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]

theorem lkSfV2AdPostPreDeclsHooks_eq_split :
    lkSfV2AdPostPreDeclsHooks =
      lkSfV2AdPostPreDeclHooks ++ [lk_sf_v2_check_decl_hooks, lk_sf_v2_check_decl] := by
  dsimp only [lkSfV2AdPostPreDeclsHooks, lkSfV2AdPostPreDeclHooks]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- Concrete arch-free `S_declOut` for `lk_sf_v2_check_decl_hooks`: directly binds its compiled
semantics inside `foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclsHooks`, unconditionally discharging BOTH
`hDeclOutPre` AND `hOutM`! -/
@[expose] def sfV2CapstoneDeclOutSpec (ro : RoState) (Ψ : CodeSpecEnv) (Γ0 : Env) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  fun xs m Q _ =>
    foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclsHooks
      "lk_sf_v2_check_decl_hooks" [i64, i64, i64, i64, i32, i64] [i32]
      xs m Q (fun _ _ _ _ => False)

/-- **Unconditional `0`-Hypothesis `hDeclOutPre` Discharge:**
`foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclsHooks` unconditionally realizes `sfV2CapstoneDeclOutSpec`
for `"lk_sf_v2_check_decl_hooks"`! -/
theorem sfV2CapstoneDeclOutSpec_has (ro : RoState) (Ψ : CodeSpecEnv) (Γ0 : Env) :
    (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclsHooks).Has "lk_sf_v2_check_decl_hooks"
      (sfV2CapstoneDeclOutSpec ro Ψ Γ0) :=
  fun xs m Q X h =>
    foldFnEnv_xFree ro Ψ Γ0 lkSfV2AdPostPreDeclsHooks
      "lk_sf_v2_check_decl_hooks" [i64, i64, i64, i64, i32, i64] [i32] xs m Q _ X h

/-- **Unconditional `hOutM` (`SpecMono`) Discharge** for `sfV2CapstoneDeclOutSpec` (only
`EnvXFree Γ0`)! -/
theorem sfV2CapstoneDeclOutSpec_mono (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) :
    SpecMono (sfV2CapstoneDeclOutSpec ro Ψ Γ0) := by
  intro xs m Q1 Q2 _ _ h himp
  dsimp only [sfV2CapstoneDeclOutSpec] at h ⊢
  rw [lkSfV2AdPostPreDeclsHooks_eq_split, foldFnEnv_append ro Ψ hxb] at h ⊢
  dsimp only [foldFnEnv, extendFnEnv] at h ⊢
  have hne : ("lk_sf_v2_check_decl_hooks" : Sym) ≠ lk_sf_v2_check_decl.name := by decide
  rw [ite_eq_right hne] at h ⊢
  have heq : ("lk_sf_v2_check_decl_hooks" : Sym) = lk_sf_v2_check_decl_hooks.name := rfl
  simp only [heq, ↓reduceIte] at h ⊢
  rcases h with ⟨ha, hr, hwp⟩
  exact ⟨ha, hr, wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ x => x)
    (fun _ _ _ _ _ _ _ x => x) (fun r m' hq => by cases hr; exact himp r m' hq)
    (fun _ _ _ _ x => x) _ m hwp⟩

/-- Direct entry into `sfV2CapstoneDeclOutSpec` from `Func.wpRoInd` of
`lk_sf_v2_check_decl_hooks.body` over `foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks`. -/
theorem sfV2CapstoneDeclOutSpec_of_preDeclHooks (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) {xs : Tup Val [i64, i64, i64, i64, i32, i64]} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hwp : Func.wpRoInd ro (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks) Ψ
      lk_sf_v2_check_decl_hooks.body xs m Q (fun _ _ _ _ => False)) :
    sfV2CapstoneDeclOutSpec ro Ψ Γ0 xs m Q X := by
  dsimp only [sfV2CapstoneDeclOutSpec]
  rw [lkSfV2AdPostPreDeclsHooks_eq_split, foldFnEnv_append ro Ψ hxb]
  dsimp only [foldFnEnv, extendFnEnv]
  have hne : ("lk_sf_v2_check_decl_hooks" : Sym) ≠ lk_sf_v2_check_decl.name := by decide
  rw [ite_eq_right hne]
  have heq : ("lk_sf_v2_check_decl_hooks" : Sym) = lk_sf_v2_check_decl_hooks.name := rfl
  simp only [heq, ↓reduceIte]
  exact ⟨rfl, rfl, hwp⟩

/-- Every function in `lkSfV2AdPostPreDeclHooks` is well-formed (`Fn.Wf`), inherited directly
from `lkSfV2AdLayer_fns_wf`. -/
theorem lkSfV2AdPostPreDeclHooks_wf : ∀ f ∈ lkSfV2AdPostPreDeclHooks, f.Wf := by
  intro f hf
  apply lkSfV2AdLayer_fns_wf
  have hSub : ∀ x ∈ lkSfV2AdPostPreDeclHooks, x ∈ lkSfV2AdPostFns := by
    intro x hx
    have hEnt : lkSfV2EntrySrc_fns = [lk_sf_v2_accel_cb] ++ lkSfV2EntrySrc_fns.drop 1 := rfl
    have hEq : lkSfV2AdPostFns = lkSfV2AdPostPreDeclHooks ++ lkSfV2EntrySrc_fns.drop 1 := by
      dsimp only [lkSfV2AdPostFns, lkSfV2AdPostPreDeclHooks]
      conv => lhs; rw [hEnt]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hEq]; exact List.mem_append_left _ hx
  have hLayer : lkSfV2AdLayer_fns = lkSfV2AdPreFns ++ lkSfV2AdPostFns := by
    dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPreFns, lkSfV2AdPostFns]
    simp only [List.append_assoc]
  rw [hLayer]; exact List.mem_append_right _ (hSub f hf)

/-- `foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks` satisfies `v2ObsEnvPostMono`. -/
theorem v2PreDeclHooks_postMono (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hM : v2ObsEnvPostMono Γ0) :
    v2ObsEnvPostMono (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks) :=
  v2Obs_foldFnEnv_postMono hM lkSfV2AdPostPreDeclHooks

/-- `foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks` satisfies universal `v2ObsEnvAll`. -/
theorem v2PreDeclHooks_all (ro : RoState) {Ψ : CodeSpecEnv} {Γ0 : Env}
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    (hM : v2ObsEnvPostMono Γ0) (hX : v2ObsEnvXMono Γ0) (hA : v2ObsEnvAll Γ0) :
    v2ObsEnvAll (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks) :=
  v2Obs_foldFnEnv_all hΨM hΨA hM hX hA lkSfV2AdPostPreDeclHooks lkSfV2AdPostPreDeclHooks_wf

/-- `foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks` satisfies binary `v2ObsEnvConj`. -/
theorem v2PreDeclHooks_conj (ro : RoState) {Ψ : CodeSpecEnv} {Γ0 : Env}
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    (hM : v2ObsEnvPostMono Γ0) (hX : v2ObsEnvXMono Γ0) (hA : v2ObsEnvAll Γ0) :
    v2ObsEnvConj (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks) :=
  v2ObsEnvAll_to_conj (v2PreDeclHooks_postMono ro Ψ hM)
    (v2PreDeclHooks_all ro hΨM hΨA hM hX hA)

end

#assert_std3 lkSfV2AdPostPreDeclHooks
#assert_std3 lkSfV2AdPostPreDeclsHooks_eq_split
#assert_std3 sfV2CapstoneDeclOutSpec
#assert_std3 sfV2CapstoneDeclOutSpec_has
#assert_std3 sfV2CapstoneDeclOutSpec_mono
#assert_std3 sfV2CapstoneDeclOutSpec_of_preDeclHooks
#assert_std3 lkSfV2AdPostPreDeclHooks_wf
#assert_std3 v2PreDeclHooks_postMono
#assert_std3 v2PreDeclHooks_all
#assert_std3 v2PreDeclHooks_conj

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepBase
