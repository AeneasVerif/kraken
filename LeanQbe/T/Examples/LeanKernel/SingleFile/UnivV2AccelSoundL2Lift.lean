/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundModeVWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundL1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundLift
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.InlineLemmas
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpEmbed
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase

/-!
# Wave-E6 V2 Pass-1/Pass-2 `sfV2CanonΨ1b` & Budget-Stepped L2 Extern/Lifecycle Lift
(`SingleFile/UnivV2AccelSoundL2Lift`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`,
**ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`**) V2 Pass-1 Plain + Pass-2 Mode-V
environment hierarchy binding LIVE V2 **`"lk_sf_v2_accel_cb"`** (NOT V1 `"lk_sf_mode_v_cb"`!)
directly into `sfV2CanonΨ1b`, `sfV2CanonΓ1b`, and `sfV2CanonΓ2`, with:

1. **V2 Pass-1 Plain Hierarchy (`sfV2ExecCodeSpec`, `sfV2CanonΓNbHelperPlain`,
   `sfV2CanonΓSyncPlain`, `sfV2CanonΓPlainPre`, `sfV2CanonΓPlain`, `sfV2CanonΨ1b`):**
   - Binds `ro.codeAddr "lk_sf_v2_accel_cb" = some pV2` directly to real compiled
     `lk_sf_v2_accel_cb` over Pass-1 Plain V2 (`CoreVm` + `[bvSolveVerifiedBin]` + parametric JIT).
   - Proves unconditional monotonicity (`sfV2CanonΨ1b_mono`), direct WP lifting
     (`sfV2CanonΨ1b_has_accel_cb`), AND non-vacuous inhabitation at any `ro.codeAddr
     "lk_sf_v2_accel_cb" = some pV2` (`sfV2CanonΨ1b_nonvacuous_null`).
2. **Parametric V2 Pass-2 `MR 123` Budget-Stepped Lift (`sfV2TcCompiledLiftCore`,
   `lkTcFullRecEnv_compiled_le_sfV2CanonΓ2`):**
   - Lifts ALL `115/115` `lkTcFullRecMod.externs` into `semAt (sfV2CanonΓ1bOf L1Mod Ψ1b ro)` AND
     ALL `6` callback lifecycle callees + finite-depth `lkTcFullRecEnv` into `sfV2CanonΓ2` under
     `hΨLe : CodeSpecLe Ψ (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro)`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundL2Lift

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel
open Core.Spec Env.Spec Spec TypeChecker.Engine TypeChecker.EngineWpCore
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic TypeChecker.EngineWpState
open SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.KernelV2 SingleFile.Wp
open SingleFile.NativeBinCb SingleFile.NativeBinWp SingleFile.FullWpCanon
open SingleFile.FullWpEmbed SingleFile.FullWpL2Api SingleFile.FullWpL3Plain
open SingleFile.UnivArenaDriverWpPlain SingleFile.UnivLeafQuotSafeBase
open SingleFile.UnivLeafQuotSafeWitness SingleFile.UnivTcCicEnvWpCompiled
open SingleFile.UnivTcZeroAlgBase SingleFile.UnivTcBudgetStepSoundBase
open SingleFile.UnivTcBudgetStepSoundL1 SingleFile.UnivTcBudgetStepSoundScc
open SingleFile.UnivTcBudgetStepSoundLift
open SingleFile.UnivV2AccelSoundBase SingleFile.UnivV2AccelSoundModeVWp

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelSoundL2Lift leaked arch imports: {arch.toList}"

public section

/-! ## 1. V2 Pass-1 Plain & Pass-2 `sfV2CanonΨ1b` Canonical Environment Hierarchy -/

/-- Combined Pass-1 indirect execution code-spec table for V2 (`lk_sf_corevm_exec_cb` +
NativeBin binaries `bins` + parametric JIT execution `Ψjit`). -/
@[expose] def sfV2ExecCodeSpec (L1Mod : Module) (bins : List VerifiedNativeBin)
    (Ψjit : CodeSpecEnv) (ro : RoState) : CodeSpecEnv :=
  sfUnionCodeSpec (sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro)
    (sfUnionCodeSpec (lkSfNativeBinsCodeSpec ro bins) Ψjit)

/-- Pass-1 Plain V2 environment extending `sfCanonΓ2Plain` with the `13` pure NativeBin helpers
`lkSfV2NbHelper_fns`. -/
@[expose] def sfV2CanonΓNbHelperPlain (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (ro : RoState) : Env :=
  foldFnEnv ro sfBotCodeSpec (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro) lkSfV2NbHelper_fns

/-- Pass-1 Plain V2 environment extending `sfV2CanonΓNbHelperPlain` with the `4` V2 sync/alloc/free
helpers `lkSfV2SyncSrc_fns`. -/
@[expose] def sfV2CanonΓSyncPlain (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (ro : RoState) : Env :=
  foldFnEnv ro sfBotCodeSpec
    (sfV2CanonΓNbHelperPlain L1Mod L2PlainMod semL2Plain ro) lkSfV2SyncSrc_fns

/-- Pass-1 Plain V2 environment extending `sfV2CanonΓSyncPlain` with all `7` Mode-V functions
(`lkSfV2ModeVSrc_fns`) and all `10` NativeBin 4-arg/5-arg callback functions (`lkSfV2NbCbSrc_fns`)
under indirect execution table `Ψexec`. -/
@[expose] def sfV2CanonΓPlainPre (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (Ψexec : CodeSpecEnv) (ro : RoState) : Env :=
  foldFnEnv ro Ψexec (sfV2CanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro)
    (lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns)

/-- Complete Pass-1 Plain V2 environment extending `sfV2CanonΓPlainPre` with unified
`lk_sf_v2_accel_cb`! -/
@[expose] def sfV2CanonΓPlain (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (Ψexec : CodeSpecEnv) (ro : RoState) : Env :=
  extendFnEnv ro Ψexec (sfV2CanonΓPlainPre L1Mod L2PlainMod semL2Plain Ψexec ro) lk_sf_v2_accel_cb

/-- **Live Pass-2 V2 Indirect-Call Hook Table (`sfV2CanonΨ1b`):**
binds `ro.codeAddr "lk_sf_v2_accel_cb" = some pV2` DIRECTLY to real compiled `lk_sf_v2_accel_cb` in
Pass-1 Plain `sfV2CanonΓPlain` (NOT V1 `"lk_sf_mode_v_cb"`!). -/
@[expose] def sfV2CanonΨ1b (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (Ψexec : CodeSpecEnv) (ro : RoState) : CodeSpecEnv :=
  sfSingletonCodeSpec ro "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]
    (sfV2CanonΓPlain L1Mod L2PlainMod semL2Plain Ψexec ro
      "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64])

/-- Parametric Layer-1b environment folding `lkSfAccHookMod.fns` over `sfCanonΓL1 L1Mod ro` with
indirect hook table `Ψ1b`. -/
@[expose] def sfV2CanonΓ1bOf (L1Mod : Module) (Ψ1b : CodeSpecEnv) (ro : RoState) : Env :=
  foldFnEnv ro Ψ1b (sfCanonΓL1 L1Mod ro) lkSfAccHookMod.fns

/-- Parametric Layer-2 environment extending `sfV2CanonΓ1bOf` with `semL2` on `L2Mod`. -/
@[expose] def sfV2CanonΓ2Of (L1Mod L2Mod : Module) (semL2 : Env → Env)
    (Ψ1b : CodeSpecEnv) (ro : RoState) : Env :=
  extendSemEnv (L2Mod.fns.map Fn.name) semL2 (sfV2CanonΓ1bOf L1Mod Ψ1b ro)

/-- Concrete Pass-2 V2 Layer-1b environment with LIVE `sfV2CanonΨ1b` (`"lk_sf_v2_accel_cb"`!). -/
@[expose] def sfV2CanonΓ1b (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (Ψexec : CodeSpecEnv) (ro : RoState) : Env :=
  sfV2CanonΓ1bOf L1Mod (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro) ro

/-- Concrete Pass-2 V2 Layer-2 environment with LIVE `sfV2CanonΨ1b` (`"lk_sf_v2_accel_cb"`!). -/
@[expose] def sfV2CanonΓ2 (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (Ψexec : CodeSpecEnv) (ro : RoState) : Env :=
  sfV2CanonΓ2Of L1Mod L2Mod semL2 (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro) ro

/-- Unconditional `SpecMono` for `sfV2CanonΨ1b` (for ANY `Ψexec`!). -/
theorem sfV2CanonΨ1b_mono (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (Ψexec : CodeSpecEnv) (ro : RoState) :
    ∀ p as bs, SpecMono (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro p as bs) := by
  intro p as bs xs m Q1 Q2 X1 X2 h himp
  rcases h with ⟨rfl, rfl, haddr, hplain⟩
  refine ⟨rfl, rfl, haddr, ?_⟩
  dsimp only [sfV2CanonΓPlain, extendFnEnv] at hplain ⊢
  have hnm : ("lk_sf_v2_accel_cb" : Sym) = lk_sf_v2_accel_cb.name := rfl
  rw [ite_eq_left hnm] at hplain ⊢
  rcases hplain with ⟨ha, hb, hwp⟩
  refine ⟨ha, hb, wpRoInd_mono (fun r m' hq => ?_) (fun _ _ _ _ hf => hf.elim) _ m hwp⟩
  cases hb; exact himp r m' hq

/-- Direct WP introduction into `sfV2CanonΨ1b` at `ro.codeAddr "lk_sf_v2_accel_cb" = some pV2`! -/
theorem sfV2CanonΨ1b_has_accel_cb (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (Ψexec : CodeSpecEnv) (ro : RoState) {pV2 : BitVec 64}
    (hAddr : ro.codeAddr "lk_sf_v2_accel_cb" = some pV2)
    {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwp : Func.wpRoInd ro (sfV2CanonΓPlainPre L1Mod L2PlainMod semL2Plain Ψexec ro) Ψexec
      lk_sf_v2_accel_cb.body xs m Q (fun _ _ _ _ => False)) :
    sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro
      pV2 [i64, i64, i64, i64] [i64] xs m Q X := by
  refine ⟨rfl, rfl, hAddr, ?_⟩
  dsimp only [sfV2CanonΓPlain, extendFnEnv]
  have hnm : ("lk_sf_v2_accel_cb" : Sym) = lk_sf_v2_accel_cb.name := rfl
  rw [ite_eq_left hnm]
  exact ⟨rfl, rfl, hwp⟩

/-- **Unconditional Non-Vacuity of `sfV2CanonΨ1b` at Live `pV2`:**
for ANY `ro` with `ro.codeAddr "lk_sf_v2_accel_cb" = some pV2`, `sfV2CanonΨ1b` genuinely inhabits
`pV2` (executing real compiled `lk_sf_v2_accel_cb` on null-guard inputs and returning `0#64`)! -/
theorem sfV2CanonΨ1b_nonvacuous_null (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (Ψexec : CodeSpecEnv) (ro : RoState) {pV2 : BitVec 64}
    (hAddr : ro.codeAddr "lk_sf_v2_accel_cb" = some pV2) {X : XPost} :
    sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro
      pV2 [i64, i64, i64, i64] [i64] (0#64, 0#64, 0#64, 0#64, ()) ∅
      (fun (r, ()) m' => r = 0#64 ∧ m' = ∅) X := by
  refine sfV2CanonΨ1b_has_accel_cb L1Mod L2PlainMod semL2Plain Ψexec ro hAddr ?_
  refine lk_sf_v2_accel_cb_wp ro (sfV2CanonΓPlainPre L1Mod L2PlainMod semL2Plain Ψexec ro) Ψexec
    (S_nb4 := fun _ _ _ _ => False) (S_nb5 := fun _ _ _ _ => False) (S_mv := fun _ _ _ _ => False)
    (fun _ _ _ _ _ _ h _ => h.elim) (fun _ _ _ _ _ _ h _ => h.elim)
    (fun _ _ _ _ _ _ h _ => h.elim)
    (fun _ _ _ _ h => h.elim) (fun _ _ _ _ h => h.elim) (fun _ _ _ _ h => h.elim) _ _ _ _ ?_
  dsimp only [lkSfV2AccelCbSpec]; simp only [true_or, ↓reduceIte, and_self]

end

attribute [local irreducible] sfCanonΓL1 sfV2CanonΓ1bOf sfV2CanonΓ2Of

public section

/-- Lift any `sfCanonΓL1 lkSfRtLiveMod ro` derivation into `sfV2CanonΓ1bOf L1Mod Ψ1b ro`. -/
theorem sfV2CanonΓ1bOf_of_L1 {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (Ψ1b : CodeSpecEnv)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro)) :
    Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfV2CanonΓ1bOf L1Mod Ψ1b ro) := by
  intro g a b xs m P E hg
  have h1 := hL1Le g a b xs m P E hg
  have h12 := (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_append.mp deps.hAllNodup).1).1).1
  obtain ⟨_, hnd1b, hdisj1b⟩ := List.nodup_append.mp h12
  have hDom1 : EnvDomSub (sfCanonΓL1 L1Mod ro) (L1Mod.fns.map Fn.name) := by
    unfold sfCanonΓL1
    simpa using envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := L1Mod.fns) envDomSub_bot
  unfold sfV2CanonΓ1bOf
  exact foldFnEnv_le (ro := ro) (Ψ := Ψ1b)
    (by unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _) hDom1 hnd1b
    (fun nm hnm hm => hdisj1b nm hm nm hnm rfl) g a b xs m P E h1

/-- Lift any `sfCanonΓL1 lkSfRtLiveMod ro` derivation into `sfV2CanonΓ2Of L1Mod L2Mod semL2 Ψ1b ro`.
-/
theorem sfV2CanonΓ2Of_of_L1 {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (Ψ1b : CodeSpecEnv)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro)) :
    Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfV2CanonΓ2Of L1Mod L2Mod semL2 Ψ1b ro) := by
  intro g a b xs m P E hg
  have h1 := hL1Le g a b xs m P E hg
  have hDom1 : EnvDomSub (sfCanonΓL1 L1Mod ro) (L1Mod.fns.map Fn.name) := by
    unfold sfCanonΓL1
    simpa using envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := L1Mod.fns) envDomSub_bot
  have hgm : g ∈ L1Mod.fns.map Fn.name := hDom1 g a b xs m P E h1
  have h123 := (List.nodup_append.mp (List.nodup_append.mp deps.hAllNodup).1).1
  have hnin2 : g ∉ L2Mod.fns.map Fn.name := fun hm =>
    (List.nodup_append.mp h123).2.2 g (List.mem_append_left _ hgm) g hm rfl
  unfold sfV2CanonΓ2Of extendSemEnv
  rw [ite_eq_right hnin2]
  have hxf1 : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
    unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
  exact sfV2CanonΓ1bOf_of_L1 deps Ψ1b ro hL1Le g a b xs m P _ (hxf1 g a b xs m P E _ hg)

/-- Lift any Layer-2 `semAt (sfV2CanonΓ1bOf L1Mod Ψ1b ro) maxB` derivation into
`sfV2CanonΓ2Of L1Mod L2Mod semL2 Ψ1b ro`. -/
theorem sfV2CanonΓ2Of_of_l2Api {L1Mod L2Mod : Module} {semL2 : Env → Env}
    {extSigs : List SigEntry} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod extSigs stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (Ψ1b : CodeSpecEnv) (ro : RoState) {f : Fn} (hf : f ∈ lkSfTcEngineSccMod.fns)
    {xs : Tup Val f.as} {m : Mem 64} {P : Post f.rs} {E : XPost}
    (h : semAt (sfV2CanonΓ1bOf L1Mod Ψ1b ro) maxB
      f.name f.as f.rs xs m P (fun _ _ _ _ => False)) :
    sfV2CanonΓ2Of L1Mod L2Mod semL2 Ψ1b ro f.name f.as f.rs xs m P E := by
  unfold sfV2CanonΓ2Of extendSemEnv
  rw [ite_eq_left (List.mem_map_of_mem (hL2Sub f hf))]
  exact api.hsem _ f.name f.as f.rs xs m P _ h

end

/-! ## 2. Parametric `MR 123` Extern & Lifecycle Lift for Arbitrary `Ψ1b` (`sfV2CanonΨ1b`!) -/

private def v2L1bNames : List String :=
  by_elab return Lean.toExpr (lkSfAccHookMod.fns.map Fn.name)
private def v2L2Names : List String :=
  by_elab return Lean.toExpr (lkSfTcEngineSccMod.fns.map Fn.name)
private def v2DeadCompNames : List String :=
  by_elab
    let comp := (sfFullCompiledTcMod.fns.map Fn.name).eraseDups
    let l1b := lkSfAccHookMod.fns.map Fn.name; let l2 := lkSfTcEngineSccMod.fns.map Fn.name
    return Lean.toExpr (comp.filter fun n =>
      !lkSfRtLiveNames.contains n && !l1b.contains n && !l2.contains n &&
      n != "lk_sf_tc_unfold_definition")

private theorem v2Eq_of_mem_nodup {fs : List Fn} (hnd : (fs.map Fn.name).Nodup)
    {f g : Fn} (hf : f ∈ fs) (hg : g ∈ fs) (hnm : f.name = g.name) : f = g := by
  induction fs with | nil => cases hf | cons _ _ ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hf with rfl | hf' <;> rcases List.mem_cons.mp hg with rfl | hg'
    · rfl
    · exact (hnd.1 (hnm ▸ List.mem_map_of_mem hg')).elim
    · exact (hnd.1 (hnm.symm ▸ List.mem_map_of_mem hf')).elim
    · exact ih hnd.2 hf' hg'

private theorem v2Mem_consH (hd : Fn) (tl : List Fn) : hd ∈ hd :: tl := List.mem_cons_self
private theorem v2Mem_consT (hd e : Fn) (tl : List Fn) (h : e ∈ tl) : e ∈ hd :: tl :=
  List.mem_cons_of_mem hd h
private theorem v2Mem_appL (e : Fn) (l r : List Fn) (h : e ∈ l) : e ∈ l ++ r :=
  List.mem_append_left r h
private theorem v2Mem_appR (e : Fn) (l r : List Fn) (h : e ∈ r) : e ∈ l ++ r :=
  List.mem_append_right l h
private theorem v2Forall_mem_nil {P : Fn → Prop} : ∀ f ∈ ([] : List Fn), P f :=
  fun _ h => nomatch h
private theorem v2Forall_mem_cons {P : Fn → Prop} {a : Fn} {as : List Fn} (ha : P a)
    (has : ∀ f ∈ as, P f) : ∀ f ∈ a :: as, P f :=
  fun _ h => (List.mem_cons.mp h).elim (· ▸ ha) (has _)
private theorem v2Forall_mem_append {P : Fn → Prop} {l r : List Fn} (hl : ∀ f ∈ l, P f)
    (hr : ∀ f ∈ r, P f) : ∀ f ∈ l ++ r, P f :=
  fun f h => (List.mem_append.mp h).elim (hl f) (hr f)

private def v2PoolSpec (f : Fn) : Prop :=
  (lkSfRtLiveNames.contains f.name = true → sfTcBadUpstreamNames.contains f.name = false →
    f ∈ lkSfRtLiveMod.fns) ∧ (v2L1bNames.contains f.name = true → f ∈ lkSfAccHookMod.fns) ∧
  (v2L2Names.contains f.name = true → f.name ≠ "lk_tc_unfold_definition" →
    f ∈ lkSfTcEngineSccMod.fns) ∧
  (f.name = "lk_sf_tc_unfold_definition" → f = lk_sf_tc_unfold_definition)

private def v2RtPool_fns : List Fn :=
  Core.Abstract.lkCoreFullMod.fns ++ Env.Decl.lkDecl_fns ++ Env.WhnfCore.lkWhnfCore_fns ++
  Env.C0pp1Prelude.lkC0pp1Util_fns ++ Runtime.RbMap.lkRbMap_fns ++ Core.ExprMap.lkExprMap_fns ++
  TypeChecker.LocalCtx.lkLocalCtx_fns

private theorem v2RtPool_sub_rtCore {f : Fn} (h : f ∈ v2RtPool_fns) : f ∈ lkSfRtCoreEnv_fns := by
  dsimp only [v2RtPool_fns] at h; dsimp only [lkSfRtCoreEnv_fns]
  simp only [List.mem_append] at h ⊢
  rcases h with (((((h | h) | h) | h) | h) | h) | h <;> simp [h]

private theorem v2NotMem_of_tree_false {xs : List String} {t : SfStrTree}
    (hc : (xs.all fun s => t.mem s) = true) {s : String} (h : t.mem s = false) :
    xs.contains s = false := by
  cases hm : xs.contains s
  · rfl
  · have ht := List.all_eq_true.mp hc s (List.contains_iff_mem.mp hm); rw [h] at ht; cases ht

private theorem v2LiveTree_complete : (lkSfRtLiveNames.all fun s => sfLiveTree.mem s) = true := by
  have hD := sfBudSccCovers_b.2; simp only [sfCheckDisj5, Bool.and_eq_true] at hD
  exact hD.1.1.1.1.1.1.1

private theorem v2L2Tree_complete : (v2L2Names.all fun s => sfL2Tree.mem s) = true := by
  t_kernel_rfl

private theorem v2Pool_disj_all_b :
    ((v2RtPool_fns.all fun f => !v2L1bNames.contains f.name && !sfL2Tree.mem f.name &&
        (f.name != "lk_sf_tc_unfold_definition")) &&
     (lkSfAccHookMod.fns.all fun f => !sfLiveTree.mem f.name && !sfL2Tree.mem f.name &&
        (f.name != "lk_sf_tc_unfold_definition")) &&
     (lkTcEngineOwn_fns.all fun f => f.name == "lk_tc_set_err" ||
        (!sfLiveTree.mem f.name && !v2L1bNames.contains f.name &&
         (f.name != "lk_sf_tc_unfold_definition"))) &&
     (Env.CertSegs.lkEnvUpstreamCert_fns.all fun f => !sfLiveTree.mem f.name &&
        !v2L1bNames.contains f.name && !sfL2Tree.mem f.name &&
        (f.name != "lk_sf_tc_unfold_definition")) &&
     (v2DeadCompNames.all fun nm => !sfLiveTree.mem nm && !v2L1bNames.contains nm &&
        !sfL2Tree.mem nm && (nm != "lk_sf_tc_unfold_definition")) &&
     (Env.Environment.lkEnv_fns.all fun g => !v2L1bNames.contains g.name &&
        !sfL2Tree.mem g.name && (g.name != "lk_sf_tc_unfold_definition") &&
        (!sfLiveTree.mem g.name || (g.name != "lk_env_attach_upstream" &&
          g.name != "lk_env_detach_upstream"))) &&
     (Env.Environment.lkEnvRt_fns.all fun g => !v2L1bNames.contains g.name &&
        !sfL2Tree.mem g.name && (g.name != "lk_sf_tc_unfold_definition"))) = true := by t_kernel_rfl

private theorem v2False_of_eq {b : Bool} (h1 : b = false) (h2 : b = true) : False := by
  rw [h1] at h2; cases h2
private theorem v2NotLive_of_f {nm : String} (hf : sfIsLiveName nm = false)
    (hl : lkSfRtLiveNames.contains nm = true) : False := by
  rw [← sfIsLiveName_eq, hf] at hl; cases hl
private theorem v2NLv {s} (h : sfLiveTree.mem s = false) (hl : lkSfRtLiveNames.contains s = true) :
    False := v2False_of_eq (v2NotMem_of_tree_false v2LiveTree_complete h) hl
private theorem v2NL2 {s} (h : sfL2Tree.mem s = false) (hl : v2L2Names.contains s = true) :
    False := v2False_of_eq (v2NotMem_of_tree_false v2L2Tree_complete h) hl

private theorem v2PoolSpec_of_rtCore {f : Fn} (h : f ∈ v2RtPool_fns) : v2PoolSpec f := by
  have ha := v2Pool_disj_all_b; simp only [Bool.and_eq_true] at ha
  have hd := List.all_eq_true.mp ha.1.1.1.1.1.1 f h
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hd
  exact ⟨fun hl _ => List.mem_filter.mpr ⟨v2RtPool_sub_rtCore h, hl⟩,
    fun h' => (v2False_of_eq hd.1.1 h').elim, fun h' _ => (v2NL2 hd.1.2 h').elim,
    fun heq => (hd.2 heq).elim⟩

private theorem v2PoolSpec_of_l1b {f : Fn} (h : f ∈ lkSfAccHookMod.fns) : v2PoolSpec f := by
  have ha := v2Pool_disj_all_b; simp only [Bool.and_eq_true] at ha
  have hd := List.all_eq_true.mp ha.1.1.1.1.1.2 f h
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hd
  exact ⟨fun h' _ => (v2NLv hd.1.1 h').elim, fun _ => h,
    fun h' _ => (v2NL2 hd.1.2 h').elim, fun heq => (hd.2 heq).elim⟩

private theorem v2PoolSpec_of_engineOwn {f : Fn} (h : f ∈ lkTcEngineOwn_fns)
    (hneSet : f.name ≠ "lk_tc_set_err") : v2PoolSpec f := by
  have ha := v2Pool_disj_all_b; simp only [Bool.and_eq_true] at ha
  have hd := List.all_eq_true.mp ha.1.1.1.1.2 f h
  have hns : (f.name == "lk_tc_set_err") = false := beq_false_of_ne hneSet
  simp only [hns, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hd
  refine ⟨fun h' _ => (v2NLv hd.1.1 h').elim, fun h' => (v2False_of_eq hd.1.2 h').elim,
    fun _ hneUnf => ?_, fun heq => (hd.2 heq).elim⟩
  dsimp only [lkSfTcEngineSccMod, lkSfTcEngine_fns]; apply List.mem_cons_of_mem
  exact List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨h, by simp [bne, hns]⟩,
    by simp [beq_false_of_ne hneUnf]⟩

private theorem v2PoolSpec_of_lkEnv {f : Fn} (h : f ∈ Env.Environment.lkEnv_fns) :
    v2PoolSpec f := by
  have ha := v2Pool_disj_all_b; simp only [Bool.and_eq_true] at ha
  have hd := List.all_eq_true.mp ha.1.2 f h
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hd
  refine ⟨fun hl hnb => ?_, fun h' => (v2False_of_eq hd.1.1.1 h').elim,
    fun h' _ => (v2NL2 hd.1.1.2 h').elim, fun heq => (hd.1.2 heq).elim⟩
  have hNotUp :
      (f.name != "lk_env_attach_upstream" && f.name != "lk_env_detach_upstream") = true := by
    have hg := hd.2; have hlt := List.all_eq_true.mp v2LiveTree_complete f.name
      (List.contains_iff_mem.mp hl); simp only [hlt, Bool.not_true, Bool.false_or] at hg; exact hg
  dsimp only [sfTcBadUpstreamNames] at hnb
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff] at hnb
  have hInLoc : f ∈ lkSfEnvLocalCore_fns := by
    dsimp only [lkSfEnvLocalCore_fns]; apply List.mem_append_right
    exact List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨h, hNotUp⟩,
      by simp [hnb.1, hnb.2.1, hnb.2.2.1, hnb.2.2.2.2.1]⟩
  exact List.mem_filter.mpr ⟨by dsimp only [lkSfRtCoreEnv_fns]; simp [hInLoc], hl⟩

private theorem v2PoolSpec_of_lkEnvRt {f : Fn} (h : f ∈ Env.Environment.lkEnvRt_fns)
    (h1 : (f.name == "lk_env_find_rt") = false) (h2 : (f.name == "lk_env_contains_rt") = false) :
    v2PoolSpec f := by
  have ha := v2Pool_disj_all_b; simp only [Bool.and_eq_true] at ha
  have hd := List.all_eq_true.mp ha.2 f h
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hd
  refine ⟨fun hl _ => ?_, fun h' => (v2False_of_eq hd.1.1 h').elim,
    fun h' _ => (v2NL2 hd.1.2 h').elim, fun heq => (hd.2 heq).elim⟩
  have hInLoc : f ∈ lkSfEnvLocalRt_fns := List.mem_map.mpr ⟨f, h, by simp [h1, h2]⟩
  exact List.mem_filter.mpr ⟨by dsimp only [lkSfRtCoreEnv_fns]; simp [hInLoc], hl⟩

private theorem v2PoolSpec_of_disj {f : Fn} (hd : (!sfLiveTree.mem f.name &&
    !v2L1bNames.contains f.name && !sfL2Tree.mem f.name &&
    (f.name != "lk_sf_tc_unfold_definition")) = true) : v2PoolSpec f := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hd
  exact ⟨fun h' _ => (v2NLv hd.1.1.1 h').elim, fun h' => (v2False_of_eq hd.1.1.2 h').elim,
    fun h' _ => (v2NL2 hd.1.2 h').elim, fun heq => (hd.2 heq).elim⟩

private theorem v2PoolSpec_of_upstream {f : Fn} (h : f ∈ Env.CertSegs.lkEnvUpstreamCert_fns) :
    v2PoolSpec f := by
  have ha := v2Pool_disj_all_b; simp only [Bool.and_eq_true] at ha
  exact v2PoolSpec_of_disj (List.all_eq_true.mp ha.1.1.1.2 f h)

private theorem v2PoolSpec_of_dead {f : Fn} (h : v2DeadCompNames.contains f.name = true) :
    v2PoolSpec f := by
  have ha := v2Pool_disj_all_b; simp only [Bool.and_eq_true] at ha
  exact v2PoolSpec_of_disj (List.all_eq_true.mp ha.1.1.2 f.name (List.mem_of_elem_eq_true h))

private theorem v2PoolSpec_sfEnvFindLocal : v2PoolSpec lk_sf_env_find_local :=
  ⟨fun hl _ => List.mem_filter.mpr
      ⟨by dsimp only [lkSfRtCoreEnv_fns, lkSfEnvLocalCore_fns]; simp, hl⟩,
   fun h => (v2False_of_eq (by t_kernel_rfl) h).elim,
   fun h _ => (v2False_of_eq (by t_kernel_rfl) h).elim, fun heq => by cases heq⟩

private theorem v2PoolSpec_sfEnvFindRtFn : v2PoolSpec sfEnvFindRtFn :=
  ⟨fun hl _ => List.mem_filter.mpr ⟨by
      have hIn : sfEnvFindRtFn ∈ lkSfEnvLocalRt_fns :=
        List.mem_map.mpr ⟨Env.Environment.lk_env_find_rt, List.mem_cons_self, rfl⟩
      dsimp only [lkSfRtCoreEnv_fns]; simp [hIn], hl⟩,
   fun h => (v2False_of_eq (by t_kernel_rfl) h).elim,
   fun h _ => (v2False_of_eq (by t_kernel_rfl) h).elim, fun heq => by cases heq⟩

private theorem v2PoolSpec_sfUnfoldAppSpine : v2PoolSpec lk_sf_tc_unfold_app_spine :=
  ⟨fun h _ => (v2NotLive_of_f (by t_kernel_rfl) h).elim,
   fun h => (v2False_of_eq (by t_kernel_rfl) h).elim,
   fun _ _ => List.mem_cons_self, fun heq => by cases heq⟩

private theorem v2PoolSpec_tcUnfoldDef : v2PoolSpec TypeChecker.State.lk_tc_unfold_definition :=
  ⟨fun h _ => (v2NotLive_of_f (by t_kernel_rfl) h).elim,
   fun h => (v2False_of_eq (by t_kernel_rfl) h).elim, fun _ hne => (hne rfl).elim,
   fun heq => by cases heq⟩

private theorem v2PoolSpec_tcSetErr : v2PoolSpec TypeChecker.State.lk_tc_set_err :=
  v2PoolSpec_of_l1b List.mem_cons_self

private theorem v2PoolSpec_sfTcUnfoldDef : v2PoolSpec lk_sf_tc_unfold_definition :=
  ⟨fun h _ => (v2NotLive_of_f (by t_kernel_rfl) h).elim,
   fun h => (v2False_of_eq (by t_kernel_rfl) h).elim,
   fun h _ => (v2False_of_eq (by t_kernel_rfl) h).elim, fun _ => rfl⟩

meta partial def v2IndexMemTreeFn (e : Lean.Expr) (w : Lean.Expr → Lean.Expr → Lean.Expr)
    (acc : Std.HashMap Lean.Expr Lean.Expr) :
    Lean.MetaM (Std.HashMap Lean.Expr Lean.Expr) := do
  if let .letE _ _ v b _ := e then return ← v2IndexMemTreeFn (b.instantiate1 v) w acc
  if let some e' ← unwrapModFnsL1? e then return ← v2IndexMemTreeFn e' w acc
  if let some (l, r) := splitAppendL1? e then
    let acc ← v2IndexMemTreeFn l (fun x p => w x (Lean.mkApp4 (.const ``v2Mem_appL []) x l r p)) acc
    return ← v2IndexMemTreeFn r (fun x p => w x (Lean.mkApp4 (.const ``v2Mem_appR []) x l r p)) acc
  match e.getAppFnArgs with
  | (``List.nil, _) => return acc
  | (``List.cons, #[_, hd, tl]) =>
    let acc := if acc.contains hd then acc
      else acc.insert hd (w hd (Lean.mkApp2 (.const ``v2Mem_consH []) hd tl))
    v2IndexMemTreeFn tl (fun x p => w x (Lean.mkApp4 (.const ``v2Mem_consT []) hd x tl p)) acc
  | _ => match ← Lean.Meta.unfoldDefinition? e with
    | some e' => v2IndexMemTreeFn e' w acc | none => return acc

meta partial def v2BuildPoolSpecForList (e : Lean.Expr)
    (m : Std.HashMap Lean.Expr Lean.Expr × Std.HashMap Lean.Expr Lean.Expr ×
         Std.HashMap Lean.Expr Lean.Expr × Std.HashMap Lean.Expr Lean.Expr ×
         Std.HashMap Lean.Expr Lean.Expr) : Lean.MetaM Lean.Expr := do
  let pFn := Lean.mkConst ``v2PoolSpec; let (rt, l1b, eng, env, envRt) := m
  if let .letE _ _ v b _ := e then return ← v2BuildPoolSpecForList (b.instantiate1 v) m
  if let some e' ← unwrapModFnsL1? e then return ← v2BuildPoolSpecForList e' m
  if let some (l, r) := splitAppendL1? e then
    return Lean.mkApp5 (.const ``v2Forall_mem_append []) pFn l r
      (← v2BuildPoolSpecForList l m) (← v2BuildPoolSpecForList r m)
  match e.getAppFnArgs with
  | (``List.nil, _) => return Lean.mkApp (.const ``v2Forall_mem_nil []) pFn
  | (``List.cons, #[_, hd, tl]) =>
    let rflB b := Lean.mkApp2 (.const ``Eq.refl [.succ .zero]) (.const ``Bool []) (.const b [])
    let k1 n := pure (Lean.mkConst n); let k2 n p := pure (Lean.mkApp2 (.const n []) hd p)
    let elem ←
      if hd.isConstOf ``sfEnvFindRtFn then k1 ``v2PoolSpec_sfEnvFindRtFn
      else if hd.isConstOf ``lk_sf_env_find_local then k1 ``v2PoolSpec_sfEnvFindLocal
      else if hd.isConstOf ``lk_sf_tc_unfold_app_spine then k1 ``v2PoolSpec_sfUnfoldAppSpine
      else if hd.isConstOf ``TypeChecker.State.lk_tc_unfold_definition then
        k1 ``v2PoolSpec_tcUnfoldDef
      else if hd.isConstOf ``TypeChecker.State.lk_tc_set_err then k1 ``v2PoolSpec_tcSetErr
      else if hd.isConstOf ``lk_sf_tc_unfold_definition then k1 ``v2PoolSpec_sfTcUnfoldDef
      else if let some p := rt.get? hd then k2 ``v2PoolSpec_of_rtCore p
      else if let some p := env.get? hd then k2 ``v2PoolSpec_of_lkEnv p
      else if let some p := envRt.get? hd then
        pure (Lean.mkApp4 (.const ``v2PoolSpec_of_lkEnvRt []) hd p
          (rflB ``Bool.false) (rflB ``Bool.false))
      else if let some p := l1b.get? hd then k2 ``v2PoolSpec_of_l1b p
      else if let some p := eng.get? hd then
        let ne ← Lean.Meta.mkDecideProof (Lean.mkApp3 (.const ``Ne [.succ .zero])
          (.const ``String []) (Lean.mkApp (.const ``Fn.name []) hd) (Lean.toExpr "lk_tc_set_err"))
        pure (Lean.mkApp3 (.const ``v2PoolSpec_of_engineOwn []) hd p ne)
      else k2 ``v2PoolSpec_of_dead (rflB ``Bool.true)
    return Lean.mkApp5 (.const ``v2Forall_mem_cons []) pFn hd tl elem
      (← v2BuildPoolSpecForList tl m)
  | (c, _) =>
    if c == ``Env.Environment.lkEnv_fns || c == ``Env.CertSegs.lkEnvTableFull_fns then
      return Lean.mkConst ``v2PoolSpec_of_lkEnv
    else if c == ``Env.CertSegs.lkEnvUpstreamCert_fns then
      return Lean.mkConst ``v2PoolSpec_of_upstream
    else match ← Lean.Meta.unfoldDefinition? e with
      | some e' => v2BuildPoolSpecForList e' m
      | none => throwError "v2BuildPoolSpecForList: cannot unfold {e}"

private theorem v2FullCompiledTcMod_sub_sfPool : ∀ f ∈ sfFullCompiledTcMod.fns, v2PoolSpec f :=
  by_elab do
    let ix e := v2IndexMemTreeFn e (fun _ p => p) {}
    let modFns c := Lean.mkApp (.const ``LeanQbe.T.Module.fns []) (.const c [])
    let ms := (← ix (.const ``v2RtPool_fns []), ← ix (modFns ``lkSfAccHookMod),
      ← ix (.const ``lkTcEngineOwn_fns []), ← ix (.const ``Env.Environment.lkEnv_fns []),
      ← ix (.const ``Env.Environment.lkEnvRt_fns []))
    v2BuildPoolSpecForList (modFns ``sfFullCompiledTcMod) ms

private theorem v2Filter_split_at_getElem {fs : List Fn} {sb : Sym → Bool}
    {i : Nat} (hi : i < fs.length) (hsi : sb fs[i].name = true) :
    ∃ post, fs.filter (fun g => sb g.name) =
      ((fs.take i).filter fun g => sb g.name) ++ fs[i] :: post := by
  have hsp : fs = fs.take i ++ fs[i] :: fs.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  refine ⟨(fs.drop (i + 1)).filter fun g => sb g.name, ?_⟩
  have h2 := congrArg (List.filter fun g => sb g.name) hsp
  rw [List.filter_append, List.filter_cons, ite_eq_left hsi] at h2; exact h2

private theorem v2UnfoldDef_mem_l2 :
    { lk_sf_tc_unfold_definition with name := "lk_tc_unfold_definition" } ∈
      lkSfTcEngineSccMod.fns := by
  dsimp only [lkSfTcEngineSccMod, lkSfTcEngine_fns]; apply List.mem_cons_of_mem
  exact List.mem_map.mpr ⟨TypeChecker.State.lk_tc_unfold_definition,
    List.mem_filter.mpr ⟨by simp [lkTcEngineOwn_fns, TypeChecker.State.lkTcState_fns,
      TypeChecker.State.lkTcStateSrc_fns], rfl⟩, rfl⟩

private theorem v2CleanL1bNames_sub_l1b_b :
    (sfTcCleanL1bNames.all fun n => v2L1bNames.contains n) = true := by t_kernel_rfl

private theorem v2NotMem_of_cf {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {x : α} (h : xs.contains x = false) : x ∉ xs := fun hm => by
  have ht := List.contains_iff_mem.mpr hm; rw [h] at ht; cases ht

private theorem v2ReachL1_wp_sound (ro : RoState) {Ψ : CodeSpecEnv}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs)) {f : Fn} (hf : f ∈ sfTcReachL1Fns)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : sfFullCompiledTcEnv Ψ f.name f.as f.rs xs m Q X) :
    Func.wpRoInd ro (sfFullCompiledTcEnv Ψ) Ψ f.body xs m Q X := by
  obtain ⟨g, hg, hgnm, _, _, hwp⟩ := sfFullCompiledTcEnv_sound ro Ψ hΨM _ _ _ xs m Q X h
  have hlive : lkSfRtLiveNames.contains f.name = true := by
    rw [← sfIsLiveName_eq]; exact List.all_eq_true.mp sfL1L2_checks_all.2.1 f hf
  have hnobad : sfTcBadUpstreamNames.contains f.name = false := by
    simpa using List.all_eq_true.mp sfL1L2_checks_all.2.2.1 f hf
  have hgf := v2Eq_of_mem_nodup lkSfRtLiveMod_fns_nodup
    ((v2FullCompiledTcMod_sub_sfPool g hg).1 (hgnm ▸ hlive) (hgnm ▸ hnobad))
    (sfL1L2_checks_all.2.2.2.2.1.subset hf) hgnm
  subst hgf; exact hwp

private theorem v2CleanL1b_wp_sound (ro : RoState) {Ψ : CodeSpecEnv}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    {f : Fn} (hf : f ∈ lkSfAccHookMod.fns) (hc : sfTcCleanL1bName f.name = true)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : sfFullCompiledTcEnv Ψ f.name f.as f.rs xs m Q X) :
    Func.wpRoInd ro (sfFullCompiledTcEnv Ψ) Ψ f.body xs m Q X := by
  obtain ⟨g, hg, hgnm, _, _, hwp⟩ := sfFullCompiledTcEnv_sound ro Ψ hΨM _ _ _ xs m Q X h
  have hD := sfBudSccCovers_b.2; simp only [sfCheckDisj5, Bool.and_eq_true] at hD
  have hok := List.all_eq_true.mp v2CleanL1bNames_sub_l1b_b f.name (List.mem_of_elem_eq_true hc)
  have hgf := v2Eq_of_mem_nodup (listNodup_nodup hD.1.1.1.1.1.2)
    ((v2FullCompiledTcMod_sub_sfPool g hg).2.1 (hgnm ▸ hok)) hf hgnm
  subst hgf; exact hwp

private theorem v2CleanL2_wp_sound (ro : RoState) {Ψ : CodeSpecEnv}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    {f : Fn} (hf : f ∈ lkSfTcEngineSccMod.fns) (hc : sfTcCleanL2Name f.name = true)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : sfFullCompiledTcEnv Ψ f.name f.as f.rs xs m Q X) :
    Func.wpRoInd ro (sfFullCompiledTcEnv Ψ) Ψ f.body xs m Q X := by
  obtain ⟨g, hg, hgnm, _, _, hwp⟩ := sfFullCompiledTcEnv_sound ro Ψ hΨM _ _ _ xs m Q X h
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  have hneU : f.name ≠ "lk_tc_unfold_definition" := fun heq => by
    have h0 : sfTcCleanL2D1Names.contains "lk_tc_unfold_definition" = false := by t_kernel_rfl
    simp only [sfTcCleanL2Name, sfTcL2Depth, heq, h0] at hc; cases hc
  have hIn2 : v2L2Names.contains f.name = true := List.all_eq_true.mp (by t_kernel_rfl :
    (lkSfTcEngineSccMod.fns.all fun x => v2L2Names.contains x.name) = true) f hf
  have hgf := v2Eq_of_mem_nodup (listNodup_nodup hS.2)
    ((v2FullCompiledTcMod_sub_sfPool g hg).2.2.1 (hgnm ▸ hIn2) (hgnm ▸ hneU)) hf hgnm
  subst hgf; exact hwp

private theorem v2CleanGuard_of_mem_l2All {g : Sym} {a b : List Ty}
    (hmem : (g, a, b) ∈ sfTcCleanL2Sigs ++ sfTcCleanL2ExtSigs) :
    sfTcReachL1Name g = true ∨ sfTcCleanL1bName g = true ∨ sfTcCleanL2Name g = true := by
  rcases List.mem_append.mp hmem with h2 | he
  · obtain ⟨fg, hfg, hsig⟩ := List.mem_map.mp h2
    have hnm : fg.name = g := congrArg Prod.fst hsig
    exact Or.inr (Or.inr (hnm ▸ (List.mem_filter.mp hfg).2))
  · obtain ⟨ex, hex, hsig⟩ := List.mem_map.mp he
    have hnm : ex.name = g := congrArg Prod.fst hsig
    have hor := Bool.or_eq_true_iff.mp (List.mem_filter.mp hex).2
    exact hor.elim (fun h1 => Or.inl (hnm ▸ h1)) (fun h1b => Or.inr (Or.inl (hnm ▸ h1b)))

private theorem v2Func_wp_botX_env_xFree {Γ : Env} {fn : Fn} (hwf : fn.Wf)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    (h : Func.wp Γ fn.body xs m Q (fun _ _ _ _ => False)) :
    Func.wp (fun g a b y m0 P _ => Γ g a b y m0 P (fun _ _ _ _ => False))
      fn.body xs m Q (fun _ _ _ _ => False) :=
  (wp_iff_wpRoInd_empty _ m).mpr (func_wpRoInd_botX_env_xFree hwf ((wp_iff_wpRoInd_empty _ m).mp h))

private theorem v2AllFns_of_forall {P : Fn → Prop} :
    ∀ {fs : List Fn}, (∀ f ∈ fs, P f) → AllFns P fs
  | [], _ => trivial
  | _ :: _, h =>
    ⟨h _ List.mem_cons_self, v2AllFns_of_forall fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

private theorem v2ReachL1_le_sfCanonΓL1 (ro : RoState) {Ψ : CodeSpecEnv}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs)) {f : Fn} (hf : f ∈ sfTcReachL1Fns)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : sfFullCompiledTcEnv Ψ f.name f.as f.rs xs m Q (fun _ _ _ _ => False)) :
    sfCanonΓL1 lkSfRtLiveMod ro f.name f.as f.rs xs m Q X := by
  have hwfAll : AllFns Fn.Wf sfTcReachL1Mod.fns :=
    v2AllFns_of_forall fun g hg => lkSfRtCoreEnv_fns_wf g (sfTcReachL1Fns_sublist_rtCore.subset hg)
  have hndReach := (sfL1L2_checks_all.2.2.2.2.1.map Fn.name).nodup lkSfRtLiveMod_fns_nodup
  have hModOk : ModuleOk (sfFullCompiledTcEnv Ψ) sfTcReachL1Mod :=
    { nodup := by change (sfTcReachL1Fns.map Fn.name ++ ([] : List Extern).map Extern.name).Nodup
                  rw [List.map_nil, List.append_nil]; exact hndReach
      fnsOk := fun pre g post hsp => by
        have htr := module_callsOk_of_checkAcyclicTrie sfL1L2_checks_all.1 hwfAll pre g post hsp
        have hgMem : g ∈ sfTcReachL1Fns := by
          change g ∈ sfTcReachL1Mod.fns; rw [hsp]; exact List.mem_append_right _ List.mem_cons_self
        have hNoInd := List.all_eq_true.mp sfL1L2_checks_all.2.2.2.1 g hgMem
        exact ⟨htr.1, by simpa [sfTcReachL1Mod] using htr.2, fun y m0 P E hG =>
          (wp_iff_wpRoInd_empty _ m0).mpr (func_wpRoInd_callsOk_conseq
            (Ψ₂ := fun _ _ _ _ _ _ _ => False) htr.1 htr.2 (fun _ _ _ _ _ _ _ _ hg0 => hg0)
            (fun hnf => by rw [hNoInd] at hnf; cases hnf)
            (v2ReachL1_wp_sound RoState.empty hΨM hgMem hG))⟩ }
  have hnd := lkSfRtLiveMod_fns_nodup; have hSub := sfL1L2_checks_all.2.2.2.2.1
  unfold sfCanonΓL1; generalize lkSfRtLiveMod.fns = fnsL at hnd hSub ⊢
  exact foldFnEnv_embeds_moduleOk_sublist (Ψ := sfBotCodeSpec)
    (fun _ _ _ _ _ _ _ _ hx => hx.elim) hnd hSub hModOk rfl rfl f hf xs m Q _ X h

private theorem v2FnSig_env {Γ₁ Γ₂ : Env} {fs : List Fn} {g a b}
    (hm : (g, a, b) ∈ fs.map Fn.sig)
    (h : ∀ f ∈ fs, ∀ xs m Q X,
      Γ₁ f.name f.as f.rs xs m Q (fun _ _ _ _ => False) → Γ₂ f.name f.as f.rs xs m Q X)
    {xs m Q X} (h1 : Γ₁ g a b xs m Q (fun _ _ _ _ => False)) : Γ₂ g a b xs m Q X := by
  obtain ⟨fg, hfgM, hfgS⟩ := List.mem_map.mp hm
  have h1' : fg.name = g := congrArg Prod.fst hfgS
  have h2 : fg.as = a := congrArg (fun t => t.2.1) hfgS
  have h3 : fg.rs = b := congrArg (fun t => t.2.2) hfgS
  subst h1' h2 h3; exact h fg hfgM xs m Q X h1

section
variable {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
  {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}

private theorem v2CleanL1b_le_sfV2CanonΓ1bOf (Ψ1b : CodeSpecEnv) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    {f : Fn} (hf : f ∈ lkSfAccHookMod.fns) (hc : sfTcCleanL1bName f.name = true)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : sfFullCompiledTcEnv Ψ f.name f.as f.rs xs m Q (fun _ _ _ _ => False)) :
    sfV2CanonΓ1bOf L1Mod Ψ1b ro f.name f.as f.rs xs m Q X := by
  have hD := sfBudSccCovers_b.2; simp only [sfCheckDisj5, Bool.and_eq_true] at hD
  unfold sfV2CanonΓ1bOf
  refine env_le_foldFnEnv_of_topo (ro := ro) (Ψ := Ψ) (Ψ' := Ψ1b)
    (Γ_src := sfFullCompiledTcEnv Ψ) (Γ_base := sfCanonΓL1 L1Mod ro)
    (extAllowed := sfCleanL1bMod.externs.map Extern.sig) (sb := sfTcCleanL1bName)
    (by unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _)
    (listNodup_nodup hD.1.1.1.1.1.2) lkSfAccHook_fns_wf
    (fun g _ _ hmem => by
      obtain ⟨ex, hex, hsig⟩ := List.mem_map.mp hmem
      have hnm : ex.name = g := congrArg Prod.fst hsig; subst hnm
      have hok := List.all_eq_true.mp sfL1L2_checks_all.2.2.2.2.2.2.1 ex hex
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
      exact v2NotMem_of_cf hok.2)
    (fun _ _ _ hmem x m0 P hsrc => by
      obtain ⟨ex, hex, hsig⟩ := List.mem_map.mp hmem
      have hok := List.all_eq_true.mp sfL1L2_checks_all.2.2.2.2.2.2.1 ex hex
      simp only [Bool.and_eq_true] at hok
      exact hL1Le _ _ _ x m0 P _ (v2FnSig_env (hsig ▸ List.mem_of_elem_eq_true hok.1)
        (fun _ hf' _ _ _ _ h' => v2ReachL1_le_sfCanonΓL1 ro hΨM hf' h') hsrc))
    (fun _ hg hgc _ _ _ hsrc => v2CleanL1b_wp_sound ro hΨM hg hgc hsrc) ?_ f hf hc xs m Q X h
  intro i hi hci; obtain ⟨post, hsp⟩ := v2Filter_split_at_getElem hi hci
  have hwfAll : AllFns Fn.Wf sfCleanL1bMod.fns :=
    v2AllFns_of_forall fun g hg => lkSfAccHook_fns_wf g (List.mem_filter.mp hg).1
  have hCalls := (module_callsOk_of_checkAcyclicTrie sfL1L2_checks_all.2.2.2.2.2.1 hwfAll _ _ post
    hsp).2
  exact ⟨by simpa [sfCleanL1bMod] using hCalls, fun _ p a b x m0 P E hp => hΨLe p a b x m0 P E hp⟩

section
variable (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
  (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
    stepCost minFloor maxB semAt)
  (Ψ1b : CodeSpecEnv) (ro : RoState)
  (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
  {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
  (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
include deps api Ψ1b ro hL1Le hΨM hΨLe

omit api in
private theorem v2GuardExt_to_Γ1bOf {g a b}
    (hmem : (g, a, b) ∈ lkSfTcEngineSccMod.externs.map Extern.sig)
    (hGuard : sfTcReachL1Name g = true ∨ sfTcCleanL1bName g = true ∨ sfTcCleanL2Name g = true)
    {xs m Q X} (hComp : sfFullCompiledTcEnv Ψ g a b xs m Q (fun _ _ _ _ => False)) :
    sfV2CanonΓ1bOf L1Mod Ψ1b ro g a b xs m Q X := by
  have hExtB := List.all_eq_true.mp sfL1L2_checks_all.2.2.2.2.2.2.2.2.2.1 (g, a, b) hmem
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hExtB
  rcases hGuard with h1 | h1b | h2
  · have ht := hExtB.1.1; simp only [h1, ↓reduceIte] at ht
    exact sfV2CanonΓ1bOf_of_L1 deps Ψ1b ro hL1Le _ _ _ xs m Q X (v2FnSig_env
      (List.mem_of_elem_eq_true ht) (fun _ hf' _ _ _ _ h' =>
        v2ReachL1_le_sfCanonΓL1 ro hΨM hf' h') hComp)
  · have ht := hExtB.1.2; simp only [h1b, ↓reduceIte] at ht
    exact v2FnSig_env (List.mem_of_elem_eq_true ht) (fun _ hf' _ _ _ _ h' =>
      let ⟨hm', hc'⟩ := List.mem_filter.mp hf'
      v2CleanL1b_le_sfV2CanonΓ1bOf Ψ1b ro hL1Le hΨM hΨLe hm' hc' h') hComp
  · rw [hExtB.2] at h2; cases h2

private theorem v2CleanL2Depth4_le_semAt (hB4 : minFloor + 4 * stepCost ≤ maxB)
    {f : Fn} (hf : f ∈ lkSfTcEngineSccMod.fns) (hc : sfTcCleanL2Name f.name = true)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : sfFullCompiledTcEnv Ψ f.name f.as f.rs xs m Q (fun _ _ _ _ => False)) :
    semAt (sfV2CanonΓ1bOf L1Mod Ψ1b ro) (minFloor + 4 * stepCost) f.name f.as f.rs xs m Q X := by
  let Γsrc : Env := fun g a b x m0 P _ =>
    (sfTcReachL1Name g = true ∨ sfTcCleanL1bName g = true ∨ sfTcCleanL2Name g = true) ∧
    sfFullCompiledTcEnv Ψ g a b x m0 P (fun _ _ _ _ => False)
  have h1le4 : 1 ≤ sfTcL2Depth f.name ∧ sfTcL2Depth f.name ≤ 4 := by
    dsimp only [sfTcCleanL2Name] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc
  refine env_le_semAt_of_l2Depth api (Γ₀ := sfV2CanonΓ1bOf L1Mod Ψ1b ro)
    (Γ_src := Γsrc) (Ψ := sfBotCodeSpec) (depth := sfTcL2Depth) (D := 4) hB4 ?_ ?_ ?_ ?_ 4
    (Nat.le_refl 4) f hf h1le4.1 h1le4.2 xs m Q X ⟨Or.inr (Or.inr hc), h⟩
  · intro g _ _ hmem; obtain ⟨ex, hex, hsig⟩ := List.mem_map.mp hmem
    have hnm : ex.name = g := congrArg Prod.fst hsig; subst hnm
    exact v2NotMem_of_cf
      (by simpa using List.all_eq_true.mp sfL1L2_checks_all.2.2.2.2.2.2.2.1 ex hex)
  · intro _ _ _ hmem _ _ _ _ ⟨hG, hC⟩
    exact v2GuardExt_to_Γ1bOf deps Ψ1b ro hL1Le hΨM hΨLe hmem hG hC
  · intro g hg h1g h4g x m0 P _ ⟨_, hComp⟩
    have hcg : sfTcCleanL2Name g.name = true := by dsimp only [sfTcCleanL2Name]; simp [h1g, h4g]
    have hSt := List.all_eq_true.mp sfL1L2_checks_all.2.2.2.2.2.2.2.2.1 g hg
    simp only [hcg, ↓reduceIte, Bool.and_eq_true] at hSt
    have hCC := Fn.callsOk_of_checkCallsOk hSt.2
    have hwpE := (wp_iff_wpRoInd_empty _ m0).mpr (func_wpRoInd_callsOk_conseq
      (Ψ₂ := fun _ _ _ _ _ _ _ => False) (lkSfTcEngine_fns_wf g hg) hCC
      (fun _ _ _ _ _ _ _ _ hg0 => hg0) (fun hnf => by rw [hSt.1.1] at hnf; cases hnf)
      (v2CleanL2_wp_sound RoState.empty hΨM hg hcg hComp))
    exact (wp_iff_wpRoInd_empty _ m0).mp (wp_mono (fun _ _ hq => hq) (fun _ _ _ _ hf => hf.elim)
      _ m0 (func_wp_callsOk_noExit_conseq (lkSfTcEngine_fns_wf g hg) hCC
        (fun _ _ _ hm _ _ _ _ hG => ⟨v2CleanGuard_of_mem_l2All hm, hG⟩)
        (v2Func_wp_botX_env_xFree (lkSfTcEngine_fns_wf g hg) hwpE)))
  · intro g hg h1g h4g
    have hcg : sfTcCleanL2Name g.name = true := by dsimp only [sfTcCleanL2Name]; simp [h1g, h4g]
    have hSt := List.all_eq_true.mp sfL1L2_checks_all.2.2.2.2.2.2.2.2.1 g hg
    simp only [hcg, ↓reduceIte, Bool.and_eq_true] at hSt
    exact ⟨lkSfTcEngine_fns_wf g hg, hSt.1.1, Fn.callsOk_of_checkCallsOk hSt.1.2⟩

private theorem v2SemAt_has_sf_unfold_definition_p
    (hB5 : minFloor + sfTcNonRecDepth * stepCost ≤ maxB)
    {xs : Tup Val [i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : sfFullCompiledTcEnv Ψ "lk_sf_tc_unfold_definition" [i64, i64] [i64] xs m Q
      (fun _ _ _ _ => False)) :
    semAt (sfV2CanonΓ1bOf L1Mod Ψ1b ro) (minFloor + sfTcNonRecDepth * stepCost)
      "lk_tc_unfold_definition" [i64, i64] [i64] xs m Q X := by
  have h5 : sfTcNonRecDepth * stepCost = 4 * stepCost + stepCost := by
    unfold sfTcNonRecDepth; exact Nat.succ_mul 4 stepCost
  have hB4 : minFloor + 4 * stepCost ≤ maxB := by omega
  have hsc : stepCost ≤ minFloor + sfTcNonRecDepth * stepCost := by omega
  have hsub : minFloor + sfTcNonRecDepth * stepCost - stepCost = minFloor + 4 * stepCost := by omega
  obtain ⟨g, hg, hgnm, _, _, hwp0⟩ := sfFullCompiledTcEnv_sound RoState.empty Ψ hΨM _ _ _ xs m Q _ h
  have hgeq := (v2FullCompiledTcMod_sub_sfPool g hg).2.2.2 hgnm; subst hgeq
  have hChk := sfL1L2_checks_all.2.2.2.2.2.2.2.2.2.2.1; simp only [Bool.and_eq_true] at hChk
  have hWf : lk_sf_tc_unfold_definition.Wf := lk_sf_tc_unfold_definition_wf
  have hCC := Fn.callsOk_of_checkCallsOk hChk.2
  have hwpE : Func.wp (sfFullCompiledTcEnv Ψ) lk_sf_tc_unfold_definition.body xs m Q
      (fun _ _ _ _ => False) := (wp_iff_wpRoInd_empty _ m).mpr (func_wpRoInd_callsOk_conseq
    (Ψ₂ := fun _ _ _ _ _ _ _ => False) hWf hCC
    (fun _ _ _ _ _ _ _ _ hg0 => hg0) (fun hnf => by rw [hChk.1.1] at hnf; cases hnf) hwp0)
  have hwpG : Func.wp (fun nm a b y m1 P1 _ => (sfTcReachL1Name nm = true ∨
      sfTcCleanL1bName nm = true ∨ sfTcCleanL2Name nm = true) ∧
      sfFullCompiledTcEnv Ψ nm a b y m1 P1 (fun _ _ _ _ => False))
      lk_sf_tc_unfold_definition.body xs m Q (fun _ _ _ _ => False) :=
    func_wp_callsOk_noExit_conseq hWf hCC
      (fun _ _ _ hm _ _ _ _ hG => ⟨v2CleanGuard_of_mem_l2All hm, hG⟩)
      (v2Func_wp_botX_env_xFree hWf hwpE)
  refine api.step v2UnfoldDef_mem_l2 (Nat.le_add_right _ _) hsc hB5 ?_; rw [hsub]
  refine wp_mono (fun _ _ hq => hq) (fun _ _ _ _ hf => hf.elim) _ m (func_wp_callsOk_noExit_conseq
    hWf (Fn.callsOk_of_checkCallsOk hChk.1.2) ?_ hwpG)
  intro nm a b hmem y m1 P1 _ ⟨hGuard, hG⟩; rcases List.mem_append.mp hmem with hL2 | hExt
  · exact v2FnSig_env hL2 (fun _ hf' _ _ _ _ h' => let ⟨hm', hc'⟩ := List.mem_filter.mp hf'
      v2CleanL2Depth4_le_semAt deps api Ψ1b ro hL1Le hΨM hΨLe hB4 hm' hc' h') hG
  · obtain ⟨ex, hex, hsig⟩ := List.mem_map.mp hExt
    have hNotL2 : nm ∉ lkSfTcEngineSccMod.fns.map Fn.name := by
      have hnm : ex.name = nm := congrArg Prod.fst hsig; subst hnm
      exact v2NotMem_of_cf
        (by simpa using List.all_eq_true.mp sfL1L2_checks_all.2.2.2.2.2.2.2.1 ex hex)
    exact api.hext _ _ nm a b hExt hNotL2 y m1 P1 _
      (v2GuardExt_to_Γ1bOf deps Ψ1b ro hL1Le hΨM hΨLe hExt hGuard hG)
end
end

public section

/-- **Parametric `115/115` Compiled Layer-1/1b/2 Extern & Lifecycle Lift:**
works for **ANY** `Ψ1b : CodeSpecEnv` (specifically V2 `sfV2CanonΨ1b` binding LIVE
`"lk_sf_v2_accel_cb"`!), lifting `lk_env_is_quot_init`, depth-5 `lk_tc_unfold_definition`, all
`115/115` `lkTcFullRecMod.externs`, and all `6` callback lifecycle callees into `sfV2CanonΓ2Of`! -/
theorem sfV2TcCompiledLiftCore {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (Ψ1b : CodeSpecEnv) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E) :
    let Γ1b := sfV2CanonΓ1bOf L1Mod Ψ1b ro
    let Γ2 := sfV2CanonΓ2Of L1Mod L2Mod semL2 Ψ1b ro
    (∀ B, (semAt Γ1b B).Has "lk_env_is_quot_init" Wp.lkSfEnvIsQuotInitSpec) ∧
    (minFloor + sfTcNonRecDepth * stepCost ≤ maxB →
      (∀ xs m Q X, sfFullCompiledTcEnv Ψ "lk_sf_tc_unfold_definition" [i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False) →
        semAt Γ1b (minFloor + sfTcNonRecDepth * stepCost)
          "lk_tc_unfold_definition" [i64, i64] [i64] xs m Q X) ∧
      (∀ ex ∈ lkTcFullRecMod.externs, ∀ xs m Q X1 X2,
        sfTcCompiledExtEnv Ψ ex.name ex.as ex.rs xs m Q X1 →
        semAt Γ1b (minFloor + sfTcNonRecDepth * stepCost) ex.name ex.as ex.rs xs m Q X2)) ∧
    (minFloor + 4 * stepCost ≤ maxB →
      (∀ xs m Q X, sfFullCompiledTcEnv Ψ "lk_tc_state_clear_caches" [i64] [] xs m Q
        (fun _ _ _ _ => False) → Γ2 "lk_tc_state_clear_caches" [i64] [] xs m Q X) ∧
      (∀ xs m Q X, sfFullCompiledTcEnv Ψ "c0_mheap_malloc" [i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False) → Γ2 "c0_mheap_malloc" [i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfFullCompiledTcEnv Ψ "lk_tc_init" [i64, i64, i32, i64, i64, i64] [] xs m Q
        (fun _ _ _ _ => False) → Γ2 "lk_tc_init" [i64, i64, i32, i64, i64, i64] [] xs m Q X) ∧
      (∀ xs m Q X, sfFullCompiledTcEnv Ψ "lk_tc_destroy" [i64] [] xs m Q
        (fun _ _ _ _ => False) → Γ2 "lk_tc_destroy" [i64] [] xs m Q X) ∧
      (∀ xs m Q X, sfFullCompiledTcEnv Ψ "c0_mheap_free" [i64, i64] [] xs m Q
        (fun _ _ _ _ => False) → Γ2 "c0_mheap_free" [i64, i64] [] xs m Q X) ∧
      (∀ xs m Q X, sfFullCompiledTcEnv Ψ "lk_inc" [i64] [] xs m Q
        (fun _ _ _ _ => False) → Γ2 "lk_inc" [i64] [] xs m Q X)) := by
  have hL2Γ2 : ∀ (hB4 : minFloor + 4 * stepCost ≤ maxB) {g a b}, (g, a, b) ∈ sfTcCleanL2Sigs →
      ∀ xs m Q X, sfFullCompiledTcEnv Ψ g a b xs m Q (fun _ _ _ _ => False) →
      sfV2CanonΓ2Of L1Mod L2Mod semL2 Ψ1b ro g a b xs m Q X :=
    fun hB4 {_ _ _} hm _ _ _ _ h => v2FnSig_env hm (fun _ hf' _ _ _ _ h' =>
      let ⟨hm', hc'⟩ := List.mem_filter.mp hf'
      sfV2CanonΓ2Of_of_l2Api api hL2Sub Ψ1b ro hm' (api.hbmono _ _ _ hB4 _ _ _ _ _ _ _
        (v2CleanL2Depth4_le_semAt deps api Ψ1b ro hL1Le hΨM hΨLe hB4 hm' hc' h'))) h
  have hL1Γ2 : ∀ {g a b}, (g, a, b) ∈ sfTcReachL1Fns.map Fn.sig → ∀ xs m Q X,
      sfFullCompiledTcEnv Ψ g a b xs m Q (fun _ _ _ _ => False) →
      sfV2CanonΓ2Of L1Mod L2Mod semL2 Ψ1b ro g a b xs m Q X :=
    fun hm _ _ _ _ h => sfV2CanonΓ2Of_of_L1 deps Ψ1b ro hL1Le _ _ _ _ _ _ _ (v2FnSig_env hm
      (fun _ hf' _ _ _ _ h' => v2ReachL1_le_sfCanonΓL1 ro hΨM hf' h') h)
  have hQI : ∀ B, (semAt (sfV2CanonΓ1bOf L1Mod Ψ1b ro) B).Has
      "lk_env_is_quot_init" Wp.lkSfEnvIsQuotInitSpec := fun B => by
    have hC := sfL1L2_checks_all.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hC
    exact api.has_ext (List.mem_of_elem_eq_true hC.1) (v2NotMem_of_cf hC.2)
      fun xs m Q X hs => sfV2CanonΓ1bOf_of_L1 deps Ψ1b ro hL1Le _ _ _ xs m Q X
        (sfCanonΓL1_has_env_is_quot_init ro lkSfRtLiveMod_fns_nodup xs m Q X hs)
  refine ⟨hQI, fun hB5 => ⟨fun _ _ _ _ h =>
      v2SemAt_has_sf_unfold_definition_p deps api Ψ1b ro hL1Le hΨM hΨLe hB5 h,
    fun ⟨nm, as, rs⟩ hex xs m Q _ X2 h => by
      dsimp only [sfTcCompiledExtEnv] at h ⊢
      by_cases hQ : nm = "lk_env_is_quot_init"
      · rw [ite_eq_left hQ] at h; obtain ⟨ha, hb, hs⟩ := h; subst hQ ha hb; exact hQI _ xs m Q X2 hs
      · rw [ite_eq_right hQ] at h
        by_cases hU : nm = "lk_tc_unfold_definition"
        · rw [ite_eq_left hU] at h; obtain ⟨ha, hb, hs⟩ := h; subst hU ha hb
          exact v2SemAt_has_sf_unfold_definition_p deps api Ψ1b ro hL1Le hΨM hΨLe hB5 hs
        · rw [ite_eq_right hU] at h
          have h45 := Nat.mul_le_mul_right stepCost (by decide : 4 ≤ sfTcNonRecDepth)
          have hC := List.all_eq_true.mp sfL1L2_checks_all.2.2.2.2.2.2.2.2.2.2.2.2.1
            ⟨nm, as, rs⟩ hex
          simp only [beq_false_of_ne hQ, beq_false_of_ne hU, Bool.false_or, Bool.or_eq_true,
            Bool.and_eq_true, Bool.not_eq_true'] at hC
          rcases hC with ((⟨⟨h1S, hExt⟩, hNotL2⟩ | ⟨⟨h1bS, hExt⟩, hNotL2⟩) | h2S)
          · exact api.hext _ _ nm as rs (List.mem_of_elem_eq_true hExt) (v2NotMem_of_cf hNotL2)
              xs m Q X2 (sfV2CanonΓ1bOf_of_L1 deps Ψ1b ro hL1Le _ _ _ xs m Q X2 (v2FnSig_env
                (List.mem_of_elem_eq_true h1S) (fun _ hf' _ _ _ _ h' =>
                  v2ReachL1_le_sfCanonΓL1 ro hΨM hf' h') h))
          · exact api.hext _ _ nm as rs (List.mem_of_elem_eq_true hExt) (v2NotMem_of_cf hNotL2)
              xs m Q X2 (v2FnSig_env (List.mem_of_elem_eq_true h1bS) (fun _ hf' _ _ _ _ h' =>
                let ⟨hm', hc'⟩ := List.mem_filter.mp hf'
                v2CleanL1b_le_sfV2CanonΓ1bOf Ψ1b ro hL1Le hΨM hΨLe hm' hc' h') h)
          · exact api.hbmono _ _ _ (by omega) _ _ _ xs m Q X2 (v2FnSig_env
              (List.mem_of_elem_eq_true h2S) (fun _ hf' _ _ _ _ h' =>
                let ⟨hm', hc'⟩ := List.mem_filter.mp hf'
                v2CleanL2Depth4_le_semAt deps api Ψ1b ro hL1Le hΨM hΨLe (by omega) hm' hc' h') h)⟩,
    fun hB4 => by
      have hS := sfL1L2_checks_all.2.2.2.2.2.2.2.2.2.2.2.2.2; simp only [Bool.and_eq_true] at hS
      exact ⟨hL2Γ2 hB4 (List.mem_of_elem_eq_true hS.1.1.2),
        hL1Γ2 (List.mem_of_elem_eq_true hS.1.1.1.1.1), hL2Γ2 hB4 (List.mem_of_elem_eq_true hS.1.2),
        hL2Γ2 hB4 (List.mem_of_elem_eq_true hS.2), hL1Γ2 (List.mem_of_elem_eq_true hS.1.1.1.1.2),
        hL1Γ2 (List.mem_of_elem_eq_true hS.1.1.1.2)⟩⟩

/-- **Finite-Depth `lkTcFullRecEnv` Lift into LIVE V2 `sfV2CanonΓ2` (`lk_sf_v2_accel_cb`!):**
under `CodeSpecLe Ψ (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro)` and
`minFloor + (sfTcNonRecDepth + n) * stepCost ≤ maxB`, lifts finite-depth
`lkTcFullRecEnv (sfTcCompiledExtEnv Ψ) n` directly into `sfV2CanonΓ2`! -/
theorem lkTcFullRecEnv_compiled_le_sfV2CanonΓ2 {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (Ψexec : CodeSpecEnv) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E →
      sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro p a b x m0 P E)
    {n : Nat} (hB : minFloor + (sfTcNonRecDepth + n) * stepCost ≤ maxB) {fn : Fn}
    (hfn : fn ∈ lkTcFullRecMod.fns) {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hrec : lkTcFullRecEnv (sfTcCompiledExtEnv Ψ) n fn.name fn.as fn.rs xs m Q
      (fun _ _ _ _ => False)) :
    sfV2CanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro fn.name fn.as fn.rs xs m Q X := by
  have hB' : minFloor + sfTcNonRecDepth * stepCost + n * stepCost ≤ maxB := by
    rw [Nat.add_mul] at hB; omega
  have hCore := sfV2TcCompiledLiftCore deps api hL2Sub
    (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro) ro hL1Le hΨM hΨLe
  have hExt : ∀ ex ∈ lkTcFullRecMod.externs, ∀ y m0 P E,
      sfTcCompiledExtEnv Ψ ex.name ex.as ex.rs y m0 P E →
      semAt (sfV2CanonΓ1b L1Mod L2PlainMod semL2Plain Ψexec ro)
        (minFloor + sfTcNonRecDepth * stepCost) ex.name ex.as ex.rs y m0 P E :=
    fun ex hex y m0 P E h => (hCore.2.1 (by omega)).2 ex hex y m0 P E E h
  unfold sfV2CanonΓ2 sfV2CanonΓ2Of extendSemEnv
  rw [ite_eq_left (List.mem_map_of_mem (hL2Sub fn (lkTcFullRecMod_fns_sub_l2 fn hfn)))]
  exact lkTcFullRecEnv_le_semL2 api (Nat.le_add_right _ _) hExt hB' hfn hrec

end

#assert_std3 sfV2ExecCodeSpec
#assert_std3 sfV2CanonΓNbHelperPlain
#assert_std3 sfV2CanonΓSyncPlain
#assert_std3 sfV2CanonΓPlainPre
#assert_std3 sfV2CanonΓPlain
#assert_std3 sfV2CanonΨ1b
#assert_std3 sfV2CanonΓ1bOf
#assert_std3 sfV2CanonΓ2Of
#assert_std3 sfV2CanonΓ1b
#assert_std3 sfV2CanonΓ2
#assert_std3 sfV2CanonΨ1b_mono
#assert_std3 sfV2CanonΨ1b_has_accel_cb
#assert_std3 sfV2CanonΨ1b_nonvacuous_null
#assert_std3 sfV2CanonΓ1bOf_of_L1
#assert_std3 sfV2CanonΓ2Of_of_L1
#assert_std3 sfV2CanonΓ2Of_of_l2Api
#assert_std3 sfV2TcCompiledLiftCore
#assert_std3 lkTcFullRecEnv_compiled_le_sfV2CanonΓ2

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundL2Lift
