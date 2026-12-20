/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Base
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Walk
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Base
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundTop
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp5
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Compiled `.inductDecl` → Headroom-7 Loop-Step Bridge (`SingleFile/UnivAddIndLoop7Top`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) master bridge snapping `#63`'s
populated-cache freeing-safe `SfIndPhase1CompiledBridge` (and direct headroom-7
`SfIndPhase1CompiledBridge7`) + `TcSoundOpsBCast` directly into the `.inductDecl` branch of the
headroom-7 decl-loop step (`SfLoopStepSoundCastB7Step`, preserving
`WFStd3CastB7 ∧ TrEnvCastB7 ∧ EnvFreshAligned ∧ SfMetaIndState7 ∧ GEnvInv`, populated-cache
`sfTcStateLiveMemH`, and `sfOpsLkHeapDenFramedH` with `0` unguarded-`Γ` `→ False` hypotheses!):

1. **Direct Headroom-7 Compiled Bridge (`SfIndPhase1CompiledBridge7`):**
   - `SfIndPhase1CompiledBridge7`, `sfIndPhase1CompiledBridge7_to_bridge`, and
     `addIndFaithfulB7_of_compiled_env_add_inductive` (unconditionally discharging all 4 initial
     structural guards via `lkAddDeclIndFullEnv_phase1_guards_discharge` while preserving
     `InductWFB InBound7`!).
2. **Master Headroom-7 `.inductDecl` Half-Snaps:**
   - `sfAddIndLoop7_induct_half_of_compiled` (from `#63`'s verbatim `SfIndPhase1CompiledBridge` +
     `SfIndLoop7StepOracle`) and `sfAddIndLoop7_induct_half_of_compiled7` (from direct
     `SfIndPhase1CompiledBridge7` + `SfIndLoop7StepOracle7`).
3. **Headroom-7 `7/7` Step-Provider & Loop Step (`SfLoopStepSoundCastB7Step`):**
   - `AddDeclStepFaithfulCastB7`, `SfAddDeclStepProviderCastB7Ext`,
     `sfAddDeclStepProviderCastB7Ext_of_induct_compiled`,
     `sfAddDeclStepProviderCastB7Ext_of_induct_compiled7`,
     `lkSfCheckDeclHooksSpec_castB7_sound_bounded_ext`, `SfLoopStepSoundCastB7Step`,
     `sfLoopStepSoundCastB7Step_of_checkDeclHooks_ext`,
     **`sfAddIndLoop7_step_sound_of_compiledBridge`**, and
     **`sfAddIndLoop7_step_sound_of_compiledBridge7`**!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Top

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Core.FullCert
open LeanQbe.T.Examples.LeanKernel.Env
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.Quot
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs (lkCps lkCps_mono SpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2 (cSpec cCall cCall0 cCall1 envFold)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp4 (lkLeanEnvAddInductiveSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp5
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileDeclLoop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpInit
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpDest
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Walk
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndLoop7Top leaked arch imports: {arch.toList}"

local notation "ty1" => ([i64] : List Ty)
local notation "t5" => ([i64, i64, i64, i64, i64] : List Ty)
local notation "tExpV" => ([Ty.bool, i32] : List Ty)

private theorem mem_coreCert_isScalar :
    ⟨"lk_is_scalar", ty1, [i32], lkIsScalarSpec, false⟩ ∈ lkCoreCertSpecs := by
  dsimp only [lkCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_of_getElem? (i := 3) rfl))))

/-! ## 1. Direct Headroom-7 Compiled Bridge (`SfIndPhase1CompiledBridge7`) -/

private theorem loop7_mono_add_inductive {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {xs : Tup Val t5} {m : Mem 64} {Q1 Q2 : Post [i32]}
    (h : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive" t5 [i32] xs m Q1
      (fun _ _ _ _ => False))
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive" t5 [i32] xs m Q2
      (fun _ _ _ _ => False) := by
  let Γb := lkFullLayer3Base Γext Ψ ro
  let ss := lkQuotAddDeclCoreSteps Γb (Ψ ro)
  have hni31 : "lk_env_add_inductive" ∉ ss.map (·.fn.name) := by
    have hEq : ss.map (·.fn.name) = (lkQuotCore_fns ++ lkAddDeclCore_fns).map Fn.name := rfl
    rw [hEq]; decide
  change envFold Γb ss "lk_env_add_inductive" t5 [i32] xs m Q1 _ at h
  change envFold Γb ss "lk_env_add_inductive" t5 [i32] xs m Q2 _
  rw [InductiveNestedWp2.envFold_notin _ _ "lk_env_add_inductive" t5 [i32] hni31] at h ⊢
  rcases h with ⟨Q0, X0, hL2, hQ0, hX0⟩
  exact ⟨Q0, X0, hL2, fun r m' hq => himp r m' (hQ0 r m' hq), hX0⟩

private theorem loop7_enter_add_inductive {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {rt pool envPtr declPtr opsPtr : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (h : lkEnvAddInductiveSpec
      (lkLeanEnvAddInductiveSpec
        (envFold (lkIndNestedBaseEnv (lkFullLayer1Env Γext Ψ ro))
          ((lkIndNestedAllSteps (Ψ ro)).take 23)))
      (rt, pool, envPtr, declPtr, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive" t5 [i32]
      (rt, pool, envPtr, declPtr, opsPtr, ()) m Q (fun _ _ _ _ => False) := by
  let Γb := lkFullLayer3Base Γext Ψ ro
  let ss := lkQuotAddDeclCoreSteps Γb (Ψ ro)
  have hni31 : "lk_env_add_inductive" ∉ ss.map (·.fn.name) := by
    have hEq : ss.map (·.fn.name) = (lkQuotCore_fns ++ lkAddDeclCore_fns).map Fn.name := rfl
    rw [hEq]; decide
  change envFold Γb ss "lk_env_add_inductive" t5 [i32] _ m Q _
  rw [InductiveNestedWp2.envFold_notin _ _ "lk_env_add_inductive" t5 [i32] hni31]
  refine ⟨Q, fun _ _ _ _ => False, Or.inr ?_, fun _ _ hq => hq, fun _ _ _ _ hx => hx⟩
  dsimp only [lkIndNestedAllEnv]
  let ns := lkIndNestedAllSteps (Ψ ro)
  have hsp24 : ns = ns.take 24 ++ [⟨lk_env_add_inductive, fun Γc =>
      lkEnvAddInductiveSpec (cSpec Γc "lean__env_add_inductive" t5 tExpV)⟩] := rfl
  change envFold (lkIndNestedBaseEnv (lkFullLayer1Env Γext Ψ ro)) ns
    "lk_env_add_inductive" t5 [i32] _ m Q _
  rw [hsp24]
  refine envFold_bind_at (by decide) ?_
  dsimp only [lkEnvAddInductiveSpec, lkCps] at h ⊢
  by_cases hrt : rt = 0#64
  · rw [ite_eq_left hrt] at h ⊢; exact h
  · rw [ite_eq_right hrt] at h ⊢
    refine ⟨fun (ok, err, ()) m' => Q (if ok then 0#32 else err, ()) m', ?_, fun _ _ hq => hq⟩
    have hsp23 : ns.take 24 = ns.take 23 ++
        [⟨lean__env_add_inductive, lkLeanEnvAddInductiveSpec⟩] := rfl
    rw [hsp23]
    exact envFold_bind_at (by decide) h

private theorem loop7_nested23_has_isScalar {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} :
    (envFold (lkIndNestedBaseEnv (lkFullLayer1Env Γext Ψ ro))
      ((lkIndNestedAllSteps (Ψ ro)).take 23)).Has "lk_is_scalar" lkIsScalarSpec := by
  intro xs m Q X hs
  have hni23 : "lk_is_scalar" ∉ ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) := by
    have hEq : ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) =
        (lkIndNested_fns.take 23).map Fn.name := by
      change ((lkIndNestedAllSteps (Ψ ro)).take 23).map
        (Fn.name ∘ InductiveNestedWp2.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; decide
  rw [InductiveNestedWp2.envFold_notin _ _ "lk_is_scalar" ty1 [i32] hni23]
  refine ⟨Q, ⟨by decide, Or.inl (Or.inl ?_)⟩, fun _ _ hq => hq⟩
  have hsat : lkCoreFullCertEnv.Sat lkCoreFullCertSpecs :=
    Env.Sat.ofTable_self (nodup_of_checkAcyclicTrie lkCoreFullCertMod_checkAcyclicTrie
      (by have h := congrArg (List.map Prod.fst) lkCoreFullCertSpecs_sigs
          simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h))
  have hmem : ⟨"lk_is_scalar", ty1, [i32], lkIsScalarSpec, false⟩ ∈ lkCoreFullCertSpecs := by
    dsimp only [lkCoreFullCertSpecs]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ mem_coreCert_isScalar)))
  exact Env.Sat.has_of_noExit_false hsat hmem rfl xs m Q _ hs

private theorem loop7_nested23_has_declKind {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} :
    (envFold (lkIndNestedBaseEnv (lkFullLayer1Env Γext Ψ ro))
      ((lkIndNestedAllSteps (Ψ ro)).take 23)).Has "lk_decl_kind" lkObjTagSpec := by
  intro xs m Q X hs
  have hni23 : "lk_decl_kind" ∉ ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) := by
    have hEq : ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) =
        (lkIndNested_fns.take 23).map Fn.name := by
      change ((lkIndNestedAllSteps (Ψ ro)).take 23).map
        (Fn.name ∘ InductiveNestedWp2.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; decide
  rw [InductiveNestedWp2.envFold_notin _ _ "lk_decl_kind" ty1 [i32] hni23]
  refine ⟨Q, ⟨by decide, Or.inr ?_⟩, fun _ _ hq => hq⟩
  dsimp only [lkIndFullEnv]
  have hsp : lkIndSteps (Ψ ro) = ⟨lk_decl_kind, fun _ => lkObjTagSpec⟩ ::
      (lkIndSteps (Ψ ro)).tail := rfl
  have hniT : "lk_decl_kind" ∉ (lkIndSteps (Ψ ro)).tail.map (·.fn.name) := by
    have hEq : (lkIndSteps (Ψ ro)).tail.map (·.fn.name) = lkIndOwnNames.tail := by
      change (lkIndSteps (Ψ ro)).tail.map (Fn.name ∘ InductiveWp5.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; decide
  rw [hsp]
  change InductiveWp5.envFold
    (InductiveWp5.envBind (lkIndBaseEnv (lkFullBase0Env Γext)) "lk_decl_kind" ty1 [i32]
      lkObjTagSpec) (lkIndSteps (Ψ ro)).tail "lk_decl_kind" ty1 [i32] xs m Q (fun _ _ _ _ => False)
  rw [InductiveWp5.envFold_notin _ _ "lk_decl_kind" ty1 [i32] hniT]
  dsimp only [InductiveWp5.envBind]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
  exact ⟨Q, hs, fun _ _ hq => hq⟩

private theorem loop7_nested23_has_nparams {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} :
    (envFold (lkIndNestedBaseEnv (lkFullLayer1Env Γext Ψ ro))
      ((lkIndNestedAllSteps (Ψ ro)).take 23)).Has "lk_decl_induct_nparams" (lkFieldGetSpec 1) := by
  intro xs m Q X hs
  have hni23 : "lk_decl_induct_nparams" ∉
      ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) := by
    have hEq : ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) =
        (lkIndNested_fns.take 23).map Fn.name := by
      change ((lkIndNestedAllSteps (Ψ ro)).take 23).map
        (Fn.name ∘ InductiveNestedWp2.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; decide
  rw [InductiveNestedWp2.envFold_notin _ _ "lk_decl_induct_nparams" ty1 ty1 hni23]
  refine ⟨Q, ⟨by decide, Or.inr ?_⟩, fun _ _ hq => hq⟩
  dsimp only [lkIndFullEnv]
  have hsp : lkIndSteps (Ψ ro) =
      [⟨lk_decl_kind, fun _ => lkObjTagSpec⟩,
       ⟨lk_decl_induct_nparams, fun _ => lkFieldGetSpec 1⟩] ++
      (lkIndSteps (Ψ ro)).drop 2 := rfl
  have hniD2 : "lk_decl_induct_nparams" ∉ ((lkIndSteps (Ψ ro)).drop 2).map (·.fn.name) := by
    have hEq : ((lkIndSteps (Ψ ro)).drop 2).map (·.fn.name) = lkIndOwnNames.drop 2 := by
      change ((lkIndSteps (Ψ ro)).drop 2).map (Fn.name ∘ InductiveWp5.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; decide
  rw [hsp]
  change InductiveWp5.envFold
    (InductiveWp5.envBind
      (InductiveWp5.envBind (lkIndBaseEnv (lkFullBase0Env Γext)) "lk_decl_kind" ty1 [i32]
        lkObjTagSpec)
      "lk_decl_induct_nparams" ty1 ty1 (lkFieldGetSpec 1))
    ((lkIndSteps (Ψ ro)).drop 2) "lk_decl_induct_nparams" ty1 ty1 xs m Q (fun _ _ _ _ => False)
  rw [InductiveWp5.envFold_notin _ _ "lk_decl_induct_nparams" ty1 ty1 hniD2]
  dsimp only [InductiveWp5.envBind]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
  exact ⟨Q, hs, fun _ _ hq => hq⟩

public section

/-- **Direct Headroom-7 Compiled Bridge (`SfIndPhase1CompiledBridge7`, `InductWFB InBound7`)**:
exact headroom-7 sibling of `#63`'s `SfIndPhase1CompiledBridge`, strengthening `rc = 0#32` to
`(lkenv', vd, okInd)` with `InductWFB InBound7 bud env vd okInd` (`uElim ≤ 7`)! -/
structure SfIndPhase1CompiledBridge7 (bud : VBudget) (Γext : Env) (Ψ : RoState → CodeSpecEnv)
    (ro : RoState) (Γalg : Env) (den : Env.InductiveCicBridge.LkHeapDen)
    (env : Spec.VEnv) (lkenv : LkEnv) (rt pool envPtr declPtr opsPtr : BitVec 64)
    (pW pI pC pS pT pD : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType) : Prop where
  cbs : SfInd6CbSoundOps Ψ ro Γalg pW pI pC pS pT pD
  core_phase1_sound7 :
    SfInd6CbSoundOps Ψ ro Γalg pW pI pC pS pT pD →
    ∀ {m : Mem 64} {Q2 : Post tExpV},
      let Γ23 := envFold (lkIndNestedBaseEnv (lkFullLayer1Env Γext Ψ ro))
        ((lkIndNestedAllSteps (Ψ ro)).take 23)
      rt ≠ 0#64 → envPtr ≠ 0#64 → opsPtr ≠ 0#64 → declPtr ≠ 0#64 →
      isTaggedScalar declPtr = false →
      den.denEnv m envPtr lkenv →
      SfIndDeclAt rt lps np tys m declPtr →
      lkInductPhase1NonNested tys = true →
      LkInductHookSafe lkenv env lps np tys →
      lkPhase1PostGuardsSpec Γ23 rt pool envPtr declPtr opsPtr m Q2 →
      lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive" t5 [i32]
        (rt, pool, envPtr, declPtr, opsPtr, ()) m
        (fun (rc, ()) m' =>
          (∃ ok err, rc = (if ok then 0#32 else err) ∧ Q2 (ok, err, ()) m') ∧
          (rc = 0#32 →
            ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
              den.denEnv m' envPtr lkenv' ∧
              AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
              AddInductDomainClosed lkenv lkenv' tys ∧
              InductWFB InBound7 bud env vd okInd ∧
              RespectsStdHooks (.induct vd)))
        (fun _ _ _ _ => False)

/-- Every direct headroom-7 `SfIndPhase1CompiledBridge7` embeds monotonically into `#63`'s
`SfIndPhase1CompiledBridge`. -/
theorem sfIndPhase1CompiledBridge7_to_bridge {bud : VBudget} {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {Γalg : Env}
    {den : Env.InductiveCicBridge.LkHeapDen} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr pW pI pC pS pT pD : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hBr7 : SfIndPhase1CompiledBridge7 bud Γext Ψ ro Γalg den env lkenv rt pool envPtr declPtr
      opsPtr pW pI pC pS pT pD lps np tys) :
    SfIndPhase1CompiledBridge bud Γext Ψ ro Γalg den env lkenv rt pool envPtr declPtr opsPtr
      pW pI pC pS pT pD lps np tys where
  cbs := hBr7.cbs
  core_phase1_sound := fun hcbs {m} {Q2} hrt henv hops hdecl hns hDen hDeclAt hNN hHook hCore =>
    loop7_mono_add_inductive
      (hBr7.core_phase1_sound7 hcbs hrt henv hops hdecl hns hDen hDeclAt hNN hHook hCore)
      fun ⟨rc, ⟨⟩⟩ m' ⟨hq, hok⟩ =>
        ⟨hq, fun h0 => by
          obtain ⟨lkenv', vd, okInd, hD', hA, hDom, hW7, hSh⟩ := hok h0
          exact ⟨lkenv', vd, okInd, hD', hA, hDom,
            inductWFB_mono_inBound_bud (fun _ => inBound7_to_inBound8)
              ⟨fun _ _ h => h, fun _ _ h => h⟩ hW7, hSh⟩⟩

/-- Discharges direct headroom-7 `AddIndFaithfulB7` from compiled `lk_env_add_inductive` via
`lkAddDeclIndFullEnv_phase1_guards_discharge` + `SfIndPhase1CompiledBridge7`! -/
theorem addIndFaithfulB7_of_compiled_env_add_inductive {bud : VBudget} {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {Γalg : Env}
    {den : Env.InductiveCicBridge.LkHeapDen} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr pW pI pC pS pT pD : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hBr7 : SfIndPhase1CompiledBridge7 bud Γext Ψ ro Γalg den env lkenv rt pool envPtr declPtr
      opsPtr pW pI pC pS pT pD lps np tys) :
    AddIndFaithfulB7 bud (lkAddDeclIndFull_addIndSpec Γext Ψ ro) den (SfIndDeclAt rt lps np tys)
      env lkenv rt pool envPtr declPtr opsPtr lps np tys where
  ind_step_b7 := by
    intro m Q hDen hDeclAt hNonNest hHook hPre
    dsimp only [lkAddDeclIndFull_addIndSpec, cSpec, InductiveNestedWp2.cCall] at hPre ⊢
    rcases hPre with ⟨P0, hCall0, hP0⟩
    have hGuard := lkAddDeclIndFullEnv_phase1_guards_discharge hDeclAt hCall0
    rcases hGuard with ⟨hNull, hQ2⟩ | ⟨hrt, henv, hops, hdecl, hns, Q2, hQ2imp, hCoreOrOv⟩
    · refine ⟨fun (rc, ()) m' => rc = 2#32 ∧ m' = m, ?_, fun ⟨rc, ⟨⟩⟩ m' ⟨hrc, hmEq⟩ => by
        subst rc; subst m'; exact ⟨hP0 _ _ hQ2, fun h0 => absurd h0 (by decide)⟩⟩
      refine loop7_enter_add_inductive ?_
      dsimp only [lkEnvAddInductiveSpec, lkCps]
      by_cases hrt : rt = 0#64
      · rw [ite_eq_left hrt]; exact ⟨rfl, rfl⟩
      · rw [ite_eq_right hrt]; dsimp only [lkLeanEnvAddInductiveSpec]
        rw [ite_eq_left (hNull.resolve_left hrt)]; exact ⟨rfl, rfl⟩
    · rcases hCoreOrOv with ⟨hdr, Rh, npp, Rnp, hTag6, hmHdr, hmNp, hNpNs, hQ2err⟩ | hCore
      · refine ⟨fun (rc, ()) m' => rc = 2#32 ∧ m' = m, ?_, fun ⟨rc, ⟨⟩⟩ m' ⟨hrc, hmEq⟩ => by
          subst rc; subst m'
          exact ⟨hP0 _ _ (hQ2imp false 2#32 m hQ2err), fun h0 => absurd h0 (by decide)⟩⟩
        refine loop7_enter_add_inductive ?_
        dsimp only [lkEnvAddInductiveSpec, lkCps]; rw [ite_eq_right hrt]
        dsimp only [lkLeanEnvAddInductiveSpec]
        rw [ite_eq_right (fun h => by rcases h with rfl | rfl | rfl <;> contradiction)]
        refine ⟨fun (r, ()) m1 => r = 0#32 ∧ m1 = m,
          loop7_nested23_has_isScalar (declPtr, ()) m _ _ (by simp [lkIsScalarSpec, hns]),
          fun ⟨r, ⟨⟩⟩ m1 ⟨hr, hm1⟩ => by
            subst r; subst m1; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
            refine ⟨fun (dk, ()) m2 => dk = 6#32 ∧ m2 = m,
              loop7_nested23_has_declKind (declPtr, ()) m _ _ (by
                dsimp only [lkObjTagSpec]; rw [hns]; simp only [Bool.false_eq_true, ↓reduceIte]
                exact ⟨hdr, Rh, hmHdr, by simp [hTag6]⟩),
              fun ⟨dk, ⟨⟩⟩ m2 ⟨hdk, hm2⟩ => by
                subst dk; subst m2; simp only [not_true_eq_false, ↓reduceIte]
                refine ⟨fun (npv, ()) m3 => npv = npp ∧ m3 = m,
                  loop7_nested23_has_nparams (declPtr, ()) m _ _ (by
                    dsimp only [lkFieldGetSpec]
                    have h16 : declPtr + BitVec.ofNat 64 (8 + 8 * 1) = declPtr + 16#64 := rfl
                    rw [h16]; exact ⟨npp, Rnp, hmNp, rfl, rfl⟩),
                  fun ⟨npv, ⟨⟩⟩ m3 ⟨hnpv, hm3⟩ => by
                    subst npv; subst m3
                    refine ⟨fun (sc, ()) m4 => sc = 0#32 ∧ m4 = m,
                      loop7_nested23_has_isScalar (npp, ()) m _ _
                        (by simp [lkIsScalarSpec, hNpNs]),
                      fun ⟨sc, ⟨⟩⟩ m4 ⟨hsc, hm4⟩ => by
                        subst sc; subst m4; exact ⟨rfl, rfl⟩⟩⟩⟩⟩
      · have hRes := hBr7.core_phase1_sound7 hBr7.cbs hrt henv hops hdecl hns hDen hDeclAt hNonNest
          hHook hCore
        exact ⟨_, hRes, fun ⟨rc, ⟨⟩⟩ m' ⟨⟨ok, err, hrc, hq2⟩, hok⟩ =>
          ⟨hP0 _ _ (hrc ▸ hQ2imp ok err m' hq2), hok⟩⟩

/-! ## 2. Master Headroom-7 `.inductDecl` Half-Snaps -/

/-- **Master Headroom-7 `.inductDecl` Half-Snap (`sfAddIndLoop7_induct_half_of_compiled`)**:
snaps `#63`'s verbatim `SfIndPhase1CompiledBridge` + `SfIndLoop7StepOracle` into compiled
`lk_env_add_decl.body`, returning populated-cache freeing-safe `LkIndHeapExtFaithful`,
`AddIndFaithfulB`, AND `DeclAddOutcomeCastB7 GEnvInv` (`WFStd3CastB7 ∧ TrEnvCastB7 ∧
EnvFreshAligned ∧ SfMetaIndState7 ∧ GEnvInv`)! -/
theorem sfAddIndLoop7_induct_half_of_compiled
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {rt : BitVec 64} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {Γext Γalg : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {addrs : LkTcCallbackAddrs}
    {env : Spec.VEnv} {lkenv : LkEnv} {Msem : VName → List Nat → boundedHierarchy8.Val}
    {H H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    {pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {m : Mem 64} {Q : Post [i32]}
    (hKeptIn : ∀ bp ∈ kept, bp.2 = opsPtr ∨ ∀ mE, ExtFrame mE → bp.2 ∈ mE)
    (hState : SfLoop7State GEnvInv budSub bud oc lkenv env Msem)
    (hpol : Std3DeclPolicy env lkenv (.inductDecl lps np tys isU))
    (hinv : LkLiveHeapInv rt H m)
    (hEnv : sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
      (SfScratchOwned (sfScratchOwn rt) kept) m envPtr lkenv)
    (hdecl : LiveDeclIn H declPtr (.inductDecl lps np tys isU))
    (hdecl0 : isU = false → LiveDeclIn H0 declPtr (.inductDecl lps np tys false))
    (hRootDecl : Roots declPtr)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hPsiAddInd : ∀ {m0 : Mem 64} {Q0 : Post [i32]},
      Ψ ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
        (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) m0 Q0 (fun _ _ _ _ => False) ↔
      lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
        (lkSfAdAddInductiveRunSpec ro sfTcStateDestroyGenSpec c0MheapFreeSpec
          (lkAddDeclIndFull_addIndSpec Γext Ψ ro))
        (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) m0 Q0 (fun _ _ _ _ => False))
    (hBridge : ∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      SfIndPhase1CompiledBridge budSub Γext Ψ ro Γalg
        (sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
          (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad rt pool envPtr stRaw ctxRaw
            opsRaw pW pI pC pS pT pD H ⋆ ExtFrame)
          (fun H mx => sfTcStateLivePrivOwn rt H stRaw mx ∧
            SfScratchOwned (sfScratchOwn rt)
              ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept) mx)
          env lkenv lps)
        env lkenv rt pool envPtr declPtr opsRaw pW pI pC pS pT pD lps np tys)
    (hOracle : SfIndLoop7StepOracle GEnvInv budSub bud env oc lkenv lps np tys)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    LkIndHeapExtFaithful rt Ψ ro addrs
      c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec sfTcStateDestroyGenSpec
      (lkAddDeclIndFull_addIndSpec Γext Ψ ro)
      sfScratchPad (sfScratchOwn rt) sfTcStateLiveMemH (sfTcStateLivePrivOwn rt)
      pool envPtr declPtr opsPtr ∧
    (∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      AddIndFaithfulB budSub (lkAddDeclIndFull_addIndSpec Γext Ψ ro)
        (sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
          (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad rt pool envPtr stRaw ctxRaw
            opsRaw pW pI pC pS pT pD H ⋆ ExtFrame)
          (fun H mx => sfTcStateLivePrivOwn rt H stRaw mx ∧
            SfScratchOwned (sfScratchOwn rt)
              ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept) mx)
          env lkenv lps)
        (SfIndDeclAt rt lps np tys)
        env lkenv rt pool envPtr declPtr opsRaw lps np tys) ∧
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
            (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop),
            sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
              (SfScratchOwned (sfScratchOwn rt) kept) m' envPtr lkenv' ∧
            DeclAddOutcomeCastB7 GEnvInv budSub bud lkenv env oc (.inductDecl lps np tys isU)
              budSub' bud' lkenv' env' oc'))
      (fun _ _ _ _ => False) := by
  have hHeap := lkIndHeapExtFaithful_of_compiled (lkAddDeclIndFull_addIndSpec_mono Γext Ψ ro)
    hPsiAddInd
  have hIndF : ∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      AddIndFaithfulB budSub (lkAddDeclIndFull_addIndSpec Γext Ψ ro)
        (sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
          (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad rt pool envPtr stRaw ctxRaw
            opsRaw pW pI pC pS pT pD H ⋆ ExtFrame)
          (fun H mx => sfTcStateLivePrivOwn rt H stRaw mx ∧
            SfScratchOwned (sfScratchOwn rt)
              ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept) mx)
          env lkenv lps)
        (SfIndDeclAt rt lps np tys)
        env lkenv rt pool envPtr declPtr opsRaw lps np tys :=
    fun stRaw ctxRaw opsRaw pW pI pC pS pT pD hRo =>
      addIndFaithfulB_of_compiled_env_add_inductive
        (hBridge stRaw ctxRaw opsRaw pW pI pC pS pT pD hRo)
  have hPay7 := addDeclPayloadCastB7_of_induct_phase1_ext hKeptIn hinv hEnv hdecl hdecl0 hRootDecl
    hNonNest hHook hHeap hIndF hOracle
  exact ⟨hHeap, hIndF, addDeclStep_induct_castB7_sound hΨm hcs hState hpol hPay7 hPre⟩

/-- Direct headroom-7 twin (`sfAddIndLoop7_induct_half_of_compiled7`): takes
`SfIndPhase1CompiledBridge7` + `SfIndLoop7StepOracle7` without downgrading `InductWFB InBound7`! -/
theorem sfAddIndLoop7_induct_half_of_compiled7
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {rt : BitVec 64} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {Γext Γalg : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {addrs : LkTcCallbackAddrs}
    {env : Spec.VEnv} {lkenv : LkEnv} {Msem : VName → List Nat → boundedHierarchy8.Val}
    {H H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    {pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {m : Mem 64} {Q : Post [i32]}
    (hKeptIn : ∀ bp ∈ kept, bp.2 = opsPtr ∨ ∀ mE, ExtFrame mE → bp.2 ∈ mE)
    (hState : SfLoop7State GEnvInv budSub bud oc lkenv env Msem)
    (hpol : Std3DeclPolicy env lkenv (.inductDecl lps np tys isU))
    (hinv : LkLiveHeapInv rt H m)
    (hEnv : sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
      (SfScratchOwned (sfScratchOwn rt) kept) m envPtr lkenv)
    (hdecl : LiveDeclIn H declPtr (.inductDecl lps np tys isU))
    (hdecl0 : isU = false → LiveDeclIn H0 declPtr (.inductDecl lps np tys false))
    (hRootDecl : Roots declPtr)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hPsiAddInd : ∀ {m0 : Mem 64} {Q0 : Post [i32]},
      Ψ ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
        (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) m0 Q0 (fun _ _ _ _ => False) ↔
      lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
        (lkSfAdAddInductiveRunSpec ro sfTcStateDestroyGenSpec c0MheapFreeSpec
          (lkAddDeclIndFull_addIndSpec Γext Ψ ro))
        (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) m0 Q0 (fun _ _ _ _ => False))
    (hBridge7 : ∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      SfIndPhase1CompiledBridge7 budSub Γext Ψ ro Γalg
        (sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
          (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad rt pool envPtr stRaw ctxRaw
            opsRaw pW pI pC pS pT pD H ⋆ ExtFrame)
          (fun H mx => sfTcStateLivePrivOwn rt H stRaw mx ∧
            SfScratchOwned (sfScratchOwn rt)
              ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept) mx)
          env lkenv lps)
        env lkenv rt pool envPtr declPtr opsRaw pW pI pC pS pT pD lps np tys)
    (hOracle7 : SfIndLoop7StepOracle7 GEnvInv budSub bud env oc lkenv lps np tys)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    LkIndHeapExtFaithful rt Ψ ro addrs
      c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec sfTcStateDestroyGenSpec
      (lkAddDeclIndFull_addIndSpec Γext Ψ ro)
      sfScratchPad (sfScratchOwn rt) sfTcStateLiveMemH (sfTcStateLivePrivOwn rt)
      pool envPtr declPtr opsPtr ∧
    (∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      AddIndFaithfulB7 budSub (lkAddDeclIndFull_addIndSpec Γext Ψ ro)
        (sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
          (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad rt pool envPtr stRaw ctxRaw
            opsRaw pW pI pC pS pT pD H ⋆ ExtFrame)
          (fun H mx => sfTcStateLivePrivOwn rt H stRaw mx ∧
            SfScratchOwned (sfScratchOwn rt)
              ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept) mx)
          env lkenv lps)
        (SfIndDeclAt rt lps np tys)
        env lkenv rt pool envPtr declPtr opsRaw lps np tys) ∧
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
            (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop),
            sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
              (SfScratchOwned (sfScratchOwn rt) kept) m' envPtr lkenv' ∧
            DeclAddOutcomeCastB7 GEnvInv budSub bud lkenv env oc (.inductDecl lps np tys isU)
              budSub' bud' lkenv' env' oc'))
      (fun _ _ _ _ => False) := by
  have hHeap := lkIndHeapExtFaithful_of_compiled (lkAddDeclIndFull_addIndSpec_mono Γext Ψ ro)
    hPsiAddInd
  have hIndF7 : ∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      AddIndFaithfulB7 budSub (lkAddDeclIndFull_addIndSpec Γext Ψ ro)
        (sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
          (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad rt pool envPtr stRaw ctxRaw
            opsRaw pW pI pC pS pT pD H ⋆ ExtFrame)
          (fun H mx => sfTcStateLivePrivOwn rt H stRaw mx ∧
            SfScratchOwned (sfScratchOwn rt)
              ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept) mx)
          env lkenv lps)
        (SfIndDeclAt rt lps np tys)
        env lkenv rt pool envPtr declPtr opsRaw lps np tys :=
    fun stRaw ctxRaw opsRaw pW pI pC pS pT pD hRo =>
      addIndFaithfulB7_of_compiled_env_add_inductive
        (hBridge7 stRaw ctxRaw opsRaw pW pI pC pS pT pD hRo)
  have hPay7 := addDeclPayloadCastB7_of_induct_phase1_ext7 hKeptIn hinv hEnv hdecl hdecl0 hRootDecl
    hNonNest hHook hHeap hIndF7 hOracle7
  exact ⟨hHeap, hIndF7, addDeclStep_induct_castB7_sound hΨm hcs hState hpol hPay7 hPre⟩

/-! ## 3. Headroom-7 Step-Provider & Loop Step (`SfLoopStepSoundCastB7Step`) -/

/-- Headroom-7 single-declaration `lk_env_add_decl.body` step contract (combining `TcSoundOpsBCast`
with compiled `DeclAddOutcomeCastB7 GEnvInv` preservation, compatible across ALL `7/7` `LkDecl`
kinds!). -/
structure AddDeclStepFaithfulCastB7
    (GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop)
    (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (den : Env.InductiveCicBridge.LkHeapDen) (addrs : LkTcCallbackAddrs)
    (env : Spec.VEnv) (lkenv : LkEnv) (rt pool envPtr declPtr opsPtr : BitVec 64)
    (decl : LkDecl) (m : Mem 64) : Prop where
  tc_sound_cast :
    ∃ okVal, LkDeclLevelsBound InBound8 bud env okVal decl ∧
      TcSoundOpsBCast InBound8 bud env oc okVal den addrs (Ψ ro) lkenv envPtr
  step_castB7 :
    ∀ {Q : Post [i32]},
      lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
        [i64, i64, i64, i64, i32, i64] [i32]
        (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False) →
      Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
        (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
        (fun (rc, ()) m' =>
          Q (rc, ()) m' ∧
          (rc = 0#32 →
            ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
              (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop),
              den.denEnv m' envPtr lkenv' ∧
              DeclAddOutcomeCastB7 GEnvInv budSub bud lkenv env oc decl
                budSub' bud' lkenv' env' oc'))
        (fun _ _ _ _ => False)

/-- **Freeing-Safe Headroom-7 `7/7`-Decl Step Provider (`SfAddDeclStepProviderCastB7Ext`)**:
exact headroom-7 sibling of `#63`'s `SfAddDeclStepProviderCastBExt` over `LkLiveHeapExtCore rt H0`
and `SfDeclLoopInvCastB7 GEnvInv` (ZERO `SfTcStateFrameOk`!). -/
@[expose] def SfAddDeclStepProviderCastB7Ext
    (GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop)
    (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (rt pool envPtr : BitVec 64)
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop) (decl : LkDecl) : Prop :=
  ∀ (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (env : Spec.VEnv) (H0 : LkHeapMap)
    (st hooks ctxRaw opsRaw declPtr pChk pES pIP pDE pAI : BitVec 64)
    (Roots : BitVec 64 → Prop) (RoFrame F0 : Mem 64 → Prop)
    (kept : List (BitVec 64 × BitVec 64)) (m3 : Mem 64),
    SfAdOpsRoMatch ro pChk pES pIP pDE pAI →
    SfDeclLoopInvCastB7 GEnvInv rt envPtr budSub bud oc lkenv env H0 m3 →
    SfSupportedDecl decl →
    SfPhase1DeclPolicy env lkenv decl →
    LiveDeclIn H0 declPtr decl →
    Roots declPtr →
    SfScratchOwned ScratchOwn kept m3 →
    let ExtFrame := SfDeclStepExtFrame StInitMem ScratchPad rt pool envPtr st hooks ctxRaw
      opsRaw RoFrame
    (∀ bp ∈ kept, bp.2 = opsRaw ∨ ∀ mE, ExtFrame mE → bp.2 ∈ mE) →
    (LkLiveHeapExtCore rt H0 ⋆
     lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
     lkEnvLiveMem H0 envPtr lkenv ⋆ ExtFrame ⋆ F0) m3 →
    ∃ (den : Env.InductiveCicBridge.LkHeapDen) (addrs : LkTcCallbackAddrs),
      addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw ∧
      den.denEnv m3 envPtr lkenv ∧
      (∀ lkenv' m', den.denEnv m' envPtr lkenv' →
        ∃ (H' : LkHeapMap) (F' : Mem 64 → Prop),
          LkHeapLeOn (HeapReach H0 Roots) H0 H' ∧
          SfScratchOwned ScratchOwn kept m' ∧
          (SfLiveEnvCore (lkConcreteHeapDenExt rt) H' envPtr lkenv' ⋆
            region opsRaw 56 ⋆ ExtFrame ⋆ F') m') ∧
      AddDeclStepFaithfulCastB7 GEnvInv budSub bud oc Γext Ψ ro den addrs env lkenv rt pool envPtr
        declPtr opsRaw decl m3

/-- **Freeing-Safe Headroom-7 `.inductDecl` Step Provider from `#63`'s `SfIndPhase1CompiledBridge`
(`sfAddDeclStepProviderCastB7Ext_of_induct_compiled`)**! -/
theorem sfAddDeclStepProviderCastB7Ext_of_induct_compiled
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {Γext Γalg : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {rt pool envPtr : BitVec 64}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {lpsI : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    (hTcAndInd : ∀ (pChk pES pIP pDE pAI ctxRaw : BitVec 64),
      SfAdOpsRoMatch ro pChk pES pIP pDE pAI →
      ∃ addrs : LkTcCallbackAddrs,
        addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
        addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw ∧
        ∀ (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv : LkEnv) (env : Spec.VEnv) (Msem : VName → List Nat → boundedHierarchy8.Val)
          (H0 : LkHeapMap) (opsRaw declPtr : BitVec 64) (Roots : BitVec 64 → Prop)
          (ExtFrame : Mem 64 → Prop) (kept : List (BitVec 64 × BitVec 64)),
          SfLoop7State GEnvInv budSub bud oc lkenv env Msem →
          let denInd := sfOpsLkHeapDenFramed (lkConcreteHeapDenExt rt) addrs opsRaw H0 Roots
            ExtFrame (SfScratchOwned (sfScratchOwn rt) kept) env lkenv lpsI
          (∃ okVal, LkDeclLevelsBound InBound8 bud env okVal (.inductDecl lpsI np tys isU) ∧
            TcSoundOpsBCast InBound8 bud env oc okVal denInd addrs (Ψ ro) lkenv envPtr) ∧
          (∀ {m0 : Mem 64} {Q0 : Post [i32]},
            Ψ ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
              (addrs.tcCtx, rt, pool, envPtr, declPtr, opsRaw + 48#64, ()) m0 Q0
              (fun _ _ _ _ => False) ↔
            lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
              (lkSfAdAddInductiveRunSpec ro sfTcStateDestroyGenSpec c0MheapFreeSpec
                (lkAddDeclIndFull_addIndSpec Γext Ψ ro))
              (addrs.tcCtx, rt, pool, envPtr, declPtr, opsRaw + 48#64, ()) m0 Q0
              (fun _ _ _ _ => False)) ∧
          (∀ (stRaw' ctxRaw' opsRaw' pW pI pC pS pT pD : BitVec 64),
            SfIndOpsRoMatch ro pW pI pC pS pT pD →
            SfIndPhase1CompiledBridge budSub Γext Ψ ro Γalg
              (sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsRaw H0 Roots
                (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad rt pool envPtr stRaw'
                  ctxRaw' opsRaw' pW pI pC pS pT pD H ⋆ ExtFrame)
                (fun H mx => sfTcStateLivePrivOwn rt H stRaw' mx ∧
                  SfScratchOwned (sfScratchOwn rt)
                    ((56#64, opsRaw') :: (40#64, ctxRaw') :: (216#64, stRaw') :: kept) mx)
                env lkenv lpsI)
              env lkenv rt pool envPtr declPtr opsRaw' pW pI pC pS pT pD lpsI np tys) ∧
          SfIndLoop7StepOracle GEnvInv budSub bud env oc lkenv lpsI np tys) :
    SfAddDeclStepProviderCastB7Ext GEnvInv Γext Ψ ro rt pool envPtr StInitMem sfScratchPad
      (sfScratchOwn rt) (.inductDecl lpsI np tys isU) := by
  intro budSub bud oc lkenv env H0 st hooks ctxRaw opsRaw declPtr pChk pES pIP pDE pAI
    Roots RoFrame F0 kept m3 hRo hInv _ hPol hDecl hRoot hOwn3 ExtFrame hKeptIn hm3
  obtain ⟨Msem, hMeta7⟩ := hInv.2.2.2.1
  have hState : SfLoop7State GEnvInv budSub bud oc lkenv env Msem :=
    ⟨hInv.1, hInv.2.1, hInv.2.2.1, hMeta7, hInv.2.2.2.2.1⟩
  obtain ⟨addrs, h0, h1, h2, h3, h4, h5, hRest⟩ := hTcAndInd pChk pES pIP pDE pAI ctxRaw hRo
  obtain ⟨hTcInd, hPsiEq, hBridge, hOracle⟩ :=
    hRest budSub bud oc lkenv env Msem H0 opsRaw declPtr Roots ExtFrame kept hState
  have hOps3 : sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsRaw H0 Roots ExtFrame
      (SfScratchOwned (sfScratchOwn rt) kept) m3 envPtr lkenv := by
    have t : ((LkLiveHeapExtCore rt H0 ⋆
        lkAddDeclTcOpsMem opsRaw addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx 0#32 0#32 ⋆
        lkEnvLiveMem H0 envPtr lkenv) ⋆ (ExtFrame ⋆ F0)) m3 := by
      rw [h0, h1, h2, h3, h4, h5]; fperm hm3
    have t' := sep_mono
      (P' := sfOpsEnvCore (lkConcreteHeapDenExt rt) addrs opsRaw H0 envPtr lkenv)
      (fun _ hc => ⟨0#32, 0#32, hc⟩) t
    exact ⟨H0, F0, LkHeapLeOn.refl _ H0, hOwn3, by fperm t'⟩
  have hHeap :=
    lkIndHeapExtFaithful_of_compiled (lkAddDeclIndFull_addIndSpec_mono Γext Ψ ro) hPsiEq
  have hIndF : ∀ (stRaw' ctxRaw' opsRaw' pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      AddIndFaithfulB budSub (lkAddDeclIndFull_addIndSpec Γext Ψ ro)
        (sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsRaw H0 Roots
          (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad rt pool envPtr stRaw' ctxRaw'
            opsRaw' pW pI pC pS pT pD H ⋆ ExtFrame)
          (fun H mx => sfTcStateLivePrivOwn rt H stRaw' mx ∧
            SfScratchOwned (sfScratchOwn rt)
              ((56#64, opsRaw') :: (40#64, ctxRaw') :: (216#64, stRaw') :: kept) mx)
          env lkenv lpsI)
        (SfIndDeclAt rt lpsI np tys)
        env lkenv rt pool envPtr declPtr opsRaw' lpsI np tys :=
    fun stRaw' ctxRaw' opsRaw' pW pI pC pS pT pD hRoI =>
      addIndFaithfulB_of_compiled_env_add_inductive
        (hBridge stRaw' ctxRaw' opsRaw' pW pI pC pS pT pD hRoI)
  have hisU : isU = false := hPol.1
  have hPay7 := addDeclPayloadCastB7_of_induct_phase1_ext hKeptIn hInv.2.2.2.2.2.2.1 hOps3 hDecl
    (fun _ => hisU ▸ hDecl) hRoot hPol.2.1 hPol.2.2 hHeap hIndF hOracle
  refine ⟨sfOpsLkHeapDenFramed (lkConcreteHeapDenExt rt) addrs opsRaw H0 Roots ExtFrame
    (SfScratchOwned (sfScratchOwn rt) kept) env lkenv lpsI,
    addrs, h0, h1, h2, h3, h4, h5, hOps3, ?_,
    ⟨hTcInd, fun hPre => addDeclStep_induct_castB7_sound hΨm hcs hState hPol.1 hPay7 hPre⟩⟩
  intro lkenv' m' hDen'
  obtain ⟨H', F', hLe', hOwn', _, _, hCore'⟩ := sfOpsDenEnvFramed_to_liveEnvCore hDen'
  exact ⟨H', F', hLe', hOwn', hCore'⟩

/-- Direct headroom-7 twin (`sfAddDeclStepProviderCastB7Ext_of_induct_compiled7`): takes
`SfIndPhase1CompiledBridge7` + `SfIndLoop7StepOracle7`! -/
theorem sfAddDeclStepProviderCastB7Ext_of_induct_compiled7
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {Γext Γalg : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {rt pool envPtr : BitVec 64}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {lpsI : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    (hTcAndInd7 : ∀ (pChk pES pIP pDE pAI ctxRaw : BitVec 64),
      SfAdOpsRoMatch ro pChk pES pIP pDE pAI →
      ∃ addrs : LkTcCallbackAddrs,
        addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
        addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw ∧
        ∀ (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv : LkEnv) (env : Spec.VEnv) (Msem : VName → List Nat → boundedHierarchy8.Val)
          (H0 : LkHeapMap) (opsRaw declPtr : BitVec 64) (Roots : BitVec 64 → Prop)
          (ExtFrame : Mem 64 → Prop) (kept : List (BitVec 64 × BitVec 64)),
          SfLoop7State GEnvInv budSub bud oc lkenv env Msem →
          let denInd := sfOpsLkHeapDenFramed (lkConcreteHeapDenExt rt) addrs opsRaw H0 Roots
            ExtFrame (SfScratchOwned (sfScratchOwn rt) kept) env lkenv lpsI
          (∃ okVal, LkDeclLevelsBound InBound8 bud env okVal (.inductDecl lpsI np tys isU) ∧
            TcSoundOpsBCast InBound8 bud env oc okVal denInd addrs (Ψ ro) lkenv envPtr) ∧
          (∀ {m0 : Mem 64} {Q0 : Post [i32]},
            Ψ ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
              (addrs.tcCtx, rt, pool, envPtr, declPtr, opsRaw + 48#64, ()) m0 Q0
              (fun _ _ _ _ => False) ↔
            lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
              (lkSfAdAddInductiveRunSpec ro sfTcStateDestroyGenSpec c0MheapFreeSpec
                (lkAddDeclIndFull_addIndSpec Γext Ψ ro))
              (addrs.tcCtx, rt, pool, envPtr, declPtr, opsRaw + 48#64, ()) m0 Q0
              (fun _ _ _ _ => False)) ∧
          (∀ (stRaw' ctxRaw' opsRaw' pW pI pC pS pT pD : BitVec 64),
            SfIndOpsRoMatch ro pW pI pC pS pT pD →
            SfIndPhase1CompiledBridge7 budSub Γext Ψ ro Γalg
              (sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsRaw H0 Roots
                (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad rt pool envPtr stRaw'
                  ctxRaw' opsRaw' pW pI pC pS pT pD H ⋆ ExtFrame)
                (fun H mx => sfTcStateLivePrivOwn rt H stRaw' mx ∧
                  SfScratchOwned (sfScratchOwn rt)
                    ((56#64, opsRaw') :: (40#64, ctxRaw') :: (216#64, stRaw') :: kept) mx)
                env lkenv lpsI)
              env lkenv rt pool envPtr declPtr opsRaw' pW pI pC pS pT pD lpsI np tys) ∧
          SfIndLoop7StepOracle7 GEnvInv budSub bud env oc lkenv lpsI np tys) :
    SfAddDeclStepProviderCastB7Ext GEnvInv Γext Ψ ro rt pool envPtr StInitMem sfScratchPad
      (sfScratchOwn rt) (.inductDecl lpsI np tys isU) := by
  intro budSub bud oc lkenv env H0 st hooks ctxRaw opsRaw declPtr pChk pES pIP pDE pAI
    Roots RoFrame F0 kept m3 hRo hInv _ hPol hDecl hRoot hOwn3 ExtFrame hKeptIn hm3
  obtain ⟨Msem, hMeta7⟩ := hInv.2.2.2.1
  have hState : SfLoop7State GEnvInv budSub bud oc lkenv env Msem :=
    ⟨hInv.1, hInv.2.1, hInv.2.2.1, hMeta7, hInv.2.2.2.2.1⟩
  obtain ⟨addrs, h0, h1, h2, h3, h4, h5, hRest⟩ := hTcAndInd7 pChk pES pIP pDE pAI ctxRaw hRo
  obtain ⟨hTcInd, hPsiEq, hBridge7, hOracle7⟩ :=
    hRest budSub bud oc lkenv env Msem H0 opsRaw declPtr Roots ExtFrame kept hState
  have hOps3 : sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsRaw H0 Roots ExtFrame
      (SfScratchOwned (sfScratchOwn rt) kept) m3 envPtr lkenv := by
    have t : ((LkLiveHeapExtCore rt H0 ⋆
        lkAddDeclTcOpsMem opsRaw addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx 0#32 0#32 ⋆
        lkEnvLiveMem H0 envPtr lkenv) ⋆ (ExtFrame ⋆ F0)) m3 := by
      rw [h0, h1, h2, h3, h4, h5]; fperm hm3
    have t' := sep_mono
      (P' := sfOpsEnvCore (lkConcreteHeapDenExt rt) addrs opsRaw H0 envPtr lkenv)
      (fun _ hc => ⟨0#32, 0#32, hc⟩) t
    exact ⟨H0, F0, LkHeapLeOn.refl _ H0, hOwn3, by fperm t'⟩
  have hHeap :=
    lkIndHeapExtFaithful_of_compiled (lkAddDeclIndFull_addIndSpec_mono Γext Ψ ro) hPsiEq
  have hIndF7 : ∀ (stRaw' ctxRaw' opsRaw' pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      AddIndFaithfulB7 budSub (lkAddDeclIndFull_addIndSpec Γext Ψ ro)
        (sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsRaw H0 Roots
          (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad rt pool envPtr stRaw' ctxRaw'
            opsRaw' pW pI pC pS pT pD H ⋆ ExtFrame)
          (fun H mx => sfTcStateLivePrivOwn rt H stRaw' mx ∧
            SfScratchOwned (sfScratchOwn rt)
              ((56#64, opsRaw') :: (40#64, ctxRaw') :: (216#64, stRaw') :: kept) mx)
          env lkenv lpsI)
        (SfIndDeclAt rt lpsI np tys)
        env lkenv rt pool envPtr declPtr opsRaw' lpsI np tys :=
    fun stRaw' ctxRaw' opsRaw' pW pI pC pS pT pD hRoI =>
      addIndFaithfulB7_of_compiled_env_add_inductive
        (hBridge7 stRaw' ctxRaw' opsRaw' pW pI pC pS pT pD hRoI)
  have hisU : isU = false := hPol.1
  have hPay7 := addDeclPayloadCastB7_of_induct_phase1_ext7 hKeptIn hInv.2.2.2.2.2.2.1 hOps3 hDecl
    (fun _ => hisU ▸ hDecl) hRoot hPol.2.1 hPol.2.2 hHeap hIndF7 hOracle7
  refine ⟨sfOpsLkHeapDenFramed (lkConcreteHeapDenExt rt) addrs opsRaw H0 Roots ExtFrame
    (SfScratchOwned (sfScratchOwn rt) kept) env lkenv lpsI,
    addrs, h0, h1, h2, h3, h4, h5, hOps3, ?_,
    ⟨hTcInd, fun hPre => addDeclStep_induct_castB7_sound hΨm hcs hState hPol.1 hPay7 hPre⟩⟩
  intro lkenv' m' hDen'
  obtain ⟨H', F', hLe', hOwn', _, _, hCore'⟩ := sfOpsDenEnvFramed_to_liveEnvCore hDen'
  exact ⟨H', F', hLe', hOwn', hCore'⟩

/-- **Freeing-Safe Headroom-7 Single-Decl Driver Step
(`lkSfCheckDeclHooksSpec_castB7_sound_bounded_ext`, ZERO `SfTcStateFrameOk`!)**:
walks `lkSfCheckDeclHooksSpec` over `SfLiveEnvCore (lkConcreteHeapDenExt rt)` using
`sfMHeapExtFrameOk_real` + `SfAddDeclStepProviderCastB7Ext`, preserving
`SfDeclLoopInvCastB7 GEnvInv` and `DeclAddOutcomeCastB7 GEnvInv`! -/
theorem lkSfCheckDeclHooksSpec_castB7_sound_bounded_ext
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hStHdr : ∀ {stRaw rt pool envPtr : BitVec 64} {m : Mem 64},
      StInitMem stRaw rt pool envPtr m →
      ∃ R, (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆ R) m)
    {rt pool st envPtr declPtr hooks : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {RoFrame F0 : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {decl : LkDecl} {m : Mem 64} {Q : Post [i32]}
    (hKeptSt : ∀ bp ∈ kept, bp.2 = st ∨ ∀ mR, RoFrame mR → bp.2 ∈ mR)
    (hInv : SfDeclLoopInvCastB7 GEnvInv rt envPtr budSub bud oc lkenv env H0 m)
    (hSup : SfSupportedDecl decl)
    (hPol : SfPhase1DeclPolicy env lkenv decl)
    (hDecl : LiveDeclIn H0 declPtr decl)
    (hRootDecl : Roots declPtr)
    (hOwn0 : SfScratchOwned (sfScratchOwn rt) kept m)
    (hMem : (SfLiveEnvCore (lkConcreteHeapDenExt rt) H0 envPtr lkenv ⋆
      StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F0) m)
    (hProv : SfAddDeclStepProviderCastB7Ext GEnvInv Γext Ψ ro rt pool envPtr StInitMem
      sfScratchPad (sfScratchOwn rt) decl)
    (hPre : lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
      (lkAddDeclFullEntrySpec Γext Ψ ro) (rt, pool, st, declPtr, 1#32, hooks, ()) m Q
      (fun _ _ _ _ => False)) :
    lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
      (lkAddDeclFullBodySpec Γext Ψ ro) (rt, pool, st, declPtr, 1#32, hooks, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F' : Mem 64 → Prop),
            SfDeclLoopInvCastB7 GEnvInv rt envPtr budSub' bud' oc' lkenv' env' H' m' ∧
            (SfLiveEnvCore (lkConcreteHeapDenExt rt) H' envPtr lkenv' ⋆
             StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F') m' ∧
            SfScratchOwned (sfScratchOwn rt) kept m' ∧
            LkHeapLeOn (HeapReach H0 Roots) H0 H' ∧
            env.LE env' ∧
            DeclAddOutcomeCastB7 GEnvInv budSub bud lkenv env oc decl
              budSub' bud' lkenv' env' oc'))
      (fun _ _ _ _ => False) := by
  have hMh := sfMHeapExtFrameOk_real rt
  let Q' : Post [i32] := fun (rc, ()) m' =>
    Q (rc, ()) m' ∧
    (rc = 0#32 →
      ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F' : Mem 64 → Prop),
        SfDeclLoopInvCastB7 GEnvInv rt envPtr budSub' bud' oc' lkenv' env' H' m' ∧
        (SfLiveEnvCore (lkConcreteHeapDenExt rt) H' envPtr lkenv' ⋆
         StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F') m' ∧
        SfScratchOwned (sfScratchOwn rt) kept m' ∧
        LkHeapLeOn (HeapReach H0 Roots) H0 H' ∧
        env.LE env' ∧
        DeclAddOutcomeCastB7 GEnvInv budSub bud lkenv env oc decl budSub' bud' lkenv' env' oc')
  have hErr : ∀ (e : BitVec 32) (m' : Mem 64), e ≠ 0#32 → Q (e, ()) m' → Q' (e, ()) m' :=
    fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
  dsimp only [lkSfCheckDeclHooksSpec, lkCps] at hPre ⊢
  by_cases h0 : rt = 0#64 ∨ st = 0#64
  · rw [ite_eq_left h0] at hPre ⊢; exact hErr 13#32 m (by decide) hPre
  rw [ite_eq_right h0] at hPre ⊢
  rcases hPre with ⟨envP, upEnv, R0, hm0, hbr⟩
  refine ⟨envP, upEnv, R0, hm0, ?_⟩
  have hEqEnv : envP = envPtr := by
    have hStM : (StInitMem st rt pool envPtr ⋆
        (SfLiveEnvCore (lkConcreteHeapDenExt rt) H0 envPtr lkenv ⋆ RoFrame ⋆ F0)) m := by
      fperm hMem
    obtain ⟨mS, mR, hu, hd, hS, _⟩ := sep_iff.mp hStM
    obtain ⟨Rs, hRs⟩ := hStHdr hS
    have h16 : (cell64 (st + 16#64) envPtr ⋆
        (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ Rs ⋆ Eq mR)) m := by
      have t : ((cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envPtr ⋆ Rs) ⋆
        Eq mR) m := sep_iff.mpr ⟨mS, mR, hu, hd, hRs, rfl⟩
      fperm t
    exact sfCell64_agree (by rw [sep_assoc] at hm0; exact hm0) h16
  subst envP
  by_cases hbad : envPtr = 0#64 ∨ declPtr = 0#64 ∨ upEnv ≠ 0#64
  · rw [ite_eq_left hbad] at hbr ⊢; exact hErr 13#32 m (by decide) hbr
  rw [ite_eq_right hbad] at hbr ⊢
  have hmCore0 : (LkLiveHeapExtCore rt H0 ⋆
      (lkEnvLiveMem H0 envPtr lkenv ⋆ StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F0)) m := by
    dsimp only [SfLiveEnvCore, lkConcreteHeapDenExt, lkConcreteHeapDen] at hMem; fperm hMem
  refine hMh.mal_mono _ _ _ _ _ _ (hMh.mal_pres (by decide) hmCore0 hOwn0 hbr)
    fun ⟨ctxRaw, ⟨⟩⟩ m1 ⟨h1, hCx1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases hcx : ctxRaw = 0#64
  · rw [ite_eq_left hcx] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right hcx] at h1 ⊢
  obtain ⟨hm1a, hOwnCx1, hOwnK1, hNeCx⟩ := hCx1 hcx
  have hOwn1 : SfScratchOwned (sfScratchOwn rt) ((40#64, ctxRaw) :: kept) m1 := fun bp hbp => by
    rcases List.mem_cons.mp hbp with rfl | hmem
    · exact hOwnCx1
    · exact hOwnK1 bp hmem
  have hm1 : (LkLiveHeapExtCore rt H0 ⋆
      (region ctxRaw 40 ⋆ sfScratchPad 40#64 ctxRaw ⋆
       lkEnvLiveMem H0 envPtr lkenv ⋆ StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F0)) m1 := by
    fperm hm1a
  refine hMh.mal_mono _ _ _ _ _ _ (hMh.mal_pres (by decide) hm1 hOwn1 h1)
    fun ⟨opsRaw, ⟨⟩⟩ m2 ⟨h2, hOp2⟩ => ?_
  dsimp only at h2 ⊢
  by_cases hop : opsRaw = 0#64
  · rw [ite_eq_left hop] at h2 ⊢
    exact hMh.free_mono _ _ _ _ _ _ h2 fun () m3 h3 => hErr 15#32 m3 (by decide) h3
  rw [ite_eq_right hop] at h2 ⊢
  obtain ⟨hm2All, hOwnOp2, hOwnK2, hNeOp⟩ := hOp2 hop
  let kept2 : List (BitVec 64 × BitVec 64) := (56#64, opsRaw) :: (40#64, ctxRaw) :: kept
  have hOwn2 : SfScratchOwned (sfScratchOwn rt) kept2 m2 := fun bp hbp => by
    rcases List.mem_cons.mp hbp with rfl | hmem
    · exact hOwnOp2
    · exact hOwnK2 bp hmem
  rcases h2 with ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5,
    o0, o1, o2, o3, o4, o5, o6, o7, Rm, hA, hB, hC, hD, hE, hm2, hk3⟩
  obtain ⟨mBlk2, mRm2, hu2, hd2, hBlk2, hRm2⟩ := sep_iff.mp hm2
  have hm2Eq : (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
      lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆ Eq mRm2) m2 :=
    sep_iff.mpr ⟨mBlk2, mRm2, hu2, hd2, hBlk2, rfl⟩
  refine ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5,
    o0, o1, o2, o3, o4, o5, o6, o7, Eq mRm2, hA, hB, hC, hD, hE, hm2Eq, fun m3 hm3 => ?_⟩
  have hm3Rm : (lkSfCtxMem ctxRaw st hooks 0#64 0#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ Rm) m3 :=
    sep_mono_r (fun _ h => h ▸ hRm2) hm3
  have hDom23 : ∀ ma, (region ctxRaw 40 ⋆ region opsRaw 56) ma →
      ∀ k, k ∈ ma ↔ (∃ i < 40, k = ctxRaw + BitVec.ofNat 64 i) ∨
        (∃ i < 56, k = opsRaw + BitVec.ofNat 64 i) :=
    fun _ h => sep_dom_iff (fun _ => region_mem_iff) (fun _ => region_mem_iff) h
  have hDom23b : ∀ mb, (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
        lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7) mb →
      ∀ k, k ∈ mb ↔ (∃ i < 40, k = ctxRaw + BitVec.ofNat 64 i) ∨
        (∃ i < 56, k = opsRaw + BitVec.ofNat 64 i) :=
    fun _ h => sep_dom_iff (fun _ hc => region_mem_iff (lkSfCtxMem_to_region hc))
      (fun _ ho => region_mem_iff (lkAddDeclTcOpsMem_to_region ho)) h
  obtain ⟨hP3, hOwn3⟩ := sep_sameDom_replace_extCoreLocal
    (P := lkEnvLiveMem H0 envPtr lkenv ⋆ StInitMem st rt pool envPtr ⋆
      sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F0)
    (sfScratchOwned_extLocal hMh.own_local kept2)
    hDom23 hDom23b (by fperm hm2All) hm2Eq hm3 hOwn2
  let ExtFrame := SfDeclStepExtFrame StInitMem sfScratchPad rt pool envPtr st hooks ctxRaw
    opsRaw RoFrame
  have hExt3 : (LkLiveHeapExtCore rt H0 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      lkEnvLiveMem H0 envPtr lkenv ⋆ ExtFrame ⋆ F0) m3 := by
    have t1 : (lkSfCtxMem ctxRaw st hooks 0#64 0#64 0#32 0#32 ⋆
        (LkLiveHeapExtCore rt H0 ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
         lkEnvLiveMem H0 envPtr lkenv ⋆ StInitMem st rt pool envPtr ⋆
         sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F0)) m3 := by fperm hP3
    have t2 := sep_mono
      (P' := fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
        lkSfCtxMem ctxRaw st hooks mR fu lE pC m)
      (fun _ hc => ⟨0#64, 0#64, 0#32, 0#32, hc⟩) t1
    dsimp only [ExtFrame, SfDeclStepExtFrame]; fperm t2
  have hKeptIn2 : ∀ bp ∈ kept2, bp.2 = opsRaw ∨ ∀ mE, ExtFrame mE → bp.2 ∈ mE := by
    intro bp hbp
    simp only [kept2, List.mem_cons] at hbp
    rcases hbp with rfl | rfl | hmem
    · exact Or.inl rfl
    · refine Or.inr fun mE hE => sep_mem_of_left (by
        dsimp only [ExtFrame, SfDeclStepExtFrame] at hE
        fperm hE : ((fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
          lkSfCtxMem ctxRaw st hooks mR fu lE pC m) ⋆
          (StInitMem st rt pool envPtr ⋆ sfScratchPad 40#64 ctxRaw ⋆
           sfScratchPad 56#64 opsRaw ⋆ RoFrame)) mE)
        fun _ ⟨_, _, _, _, hc⟩ => region_mem_base (by decide) (lkSfCtxMem_to_region hc)
    · rcases hKeptSt bp hmem with hStEq | hRoIn
      · refine Or.inr fun mE hE => by
          rw [hStEq]
          exact sep_mem_of_left (by
            dsimp only [ExtFrame, SfDeclStepExtFrame] at hE
            fperm hE : (StInitMem st rt pool envPtr ⋆
              ((fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
                lkSfCtxMem ctxRaw st hooks mR fu lE pC m) ⋆
               sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame)) mE)
            fun _ hS =>
              let ⟨Rs, hRs⟩ := hStHdr hS
              sep_mem_of_left (by fperm hRs : (cell64 st rt ⋆
                (cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envPtr ⋆ Rs)) _)
                (fun _ => cell64_mem_base)
      · exact Or.inr fun mE hE => sep_mem_of_left (by
          dsimp only [ExtFrame, SfDeclStepExtFrame] at hE
          fperm hE : (RoFrame ⋆
            (StInitMem st rt pool envPtr ⋆
             (fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
               lkSfCtxMem ctxRaw st hooks mR fu lE pC m) ⋆
             sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw)) mE) hRoIn
  have hLive3 : SfLiveEnvMem (lkConcreteHeapDen rt) H0 envPtr lkenv m3 := by
    obtain ⟨Fds, hStd⟩ := sfLiveEnvCore_ext_to_std (P :=
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ ExtFrame ⋆ F0)
      (by dsimp only [SfLiveEnvCore, lkConcreteHeapDenExt, lkConcreteHeapDen]; fperm hExt3)
    exact ⟨(lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ ExtFrame ⋆ F0) ⋆ Fds,
      by dsimp only [SfLiveEnvCore, lkConcreteHeapDen] at hStd ⊢; fperm hStd⟩
  have hInv3 : SfDeclLoopInvCastB7 GEnvInv rt envPtr budSub bud oc lkenv env H0 m3 :=
    ⟨hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1, hInv.2.2.2.2.1, hInv.2.2.2.2.2.1,
     sfLiveEnvMem_to_heapInv hLive3, hLive3⟩
  have hRoM : SfAdOpsRoMatch ro pChk pES pIP pDE pAI := ⟨hA, hB, hC, hD, hE⟩
  obtain ⟨den, addrs, h0a, h1a, h2a, h3a, h4a, h5a, hDen3, hDenOut, hStepF⟩ :=
    hProv budSub bud oc lkenv env H0 st hooks ctxRaw opsRaw declPtr pChk pES pIP pDE pAI
      Roots RoFrame F0 kept2 m3 hRoM hInv3 hSup hPol hDecl hRootDecl hOwn3 hKeptIn2 hExt3
  have hWpAd := hStepF.step_castB7 (hk3 m3 hm3Rm)
  refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m3 hWpAd
  rintro ⟨rc, ⟨⟩⟩ m4 ⟨h4, hOut4⟩
  by_cases hrc : rc = 0#32
  · subst hrc
    obtain ⟨budSub', bud', lkenv', env', oc', hDen4, hOutC⟩ := hOut4 rfl
    obtain ⟨H4, F4, hLe4, hOwn4, hAll4⟩ := hDenOut lkenv' m4 hDen4
    have hOwnOp4 : sfScratchOwn rt 56#64 opsRaw m4 := hOwn4 (56#64, opsRaw) List.mem_cons_self
    have hOwnK4 : SfScratchOwned (sfScratchOwn rt) ((40#64, ctxRaw) :: kept) m4 :=
      fun bp hbp => hOwn4 bp (List.mem_cons_of_mem _ hbp)
    have hm4Op : (LkLiveHeapExtCore rt H4 ⋆ region opsRaw 56 ⋆ sfScratchPad 56#64 opsRaw ⋆
        (region ctxRaw 40 ⋆ sfScratchPad 40#64 ctxRaw ⋆ lkEnvLiveMem H4 envPtr lkenv' ⋆
         StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F4)) m4 := by
      dsimp only [SfLiveEnvCore, lkConcreteHeapDenExt, lkConcreteHeapDen, ExtFrame,
        SfDeclStepExtFrame] at hAll4
      have t1 : ((fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
            lkSfCtxMem ctxRaw st hooks mR fu lE pC m) ⋆
          (LkLiveHeapExtCore rt H4 ⋆ region opsRaw 56 ⋆ sfScratchPad 56#64 opsRaw ⋆
           sfScratchPad 40#64 ctxRaw ⋆ lkEnvLiveMem H4 envPtr lkenv' ⋆
           StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F4)) m4 := by fperm hAll4
      have t2 := sep_mono (P' := region ctxRaw 40)
        (fun _ ⟨_, _, _, _, hc⟩ => lkSfCtxMem_to_region hc) t1
      fperm t2
    refine hMh.free_mono _ _ _ _ _ _
      (hMh.free_pres (sz := 56#64) (by decide) hop hm4Op hOwnOp4 hOwnK4
        (fun bp hbp => (hNeOp bp hbp).symm) h4)
      fun () m5 ⟨h5, hm5, hOwn5⟩ => ?_
    have hOwnCx5 : sfScratchOwn rt 40#64 ctxRaw m5 := hOwn5 (40#64, ctxRaw) List.mem_cons_self
    have hOwnK5 : SfScratchOwned (sfScratchOwn rt) kept m5 :=
      fun bp hbp => hOwn5 bp (List.mem_cons_of_mem _ hbp)
    have hm5Cx : (LkLiveHeapExtCore rt H4 ⋆ region ctxRaw 40 ⋆ sfScratchPad 40#64 ctxRaw ⋆
        (lkEnvLiveMem H4 envPtr lkenv' ⋆ StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F4)) m5 := by
      fperm hm5
    refine hMh.free_mono _ _ _ _ _ _
      (hMh.free_pres (sz := 40#64) (by decide) hcx hm5Cx hOwnCx5 hOwnK5
        (fun bp hbp => (hNeCx bp hbp).symm) h5)
      fun () m6 ⟨h6, hm6, hOwn6⟩ => ?_
    have hCore6 : (SfLiveEnvCore (lkConcreteHeapDenExt rt) H4 envPtr lkenv' ⋆
        StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F4) m6 := by
      dsimp only [SfLiveEnvCore, lkConcreteHeapDenExt, lkConcreteHeapDen]; fperm hm6
    have hLive6 : SfLiveEnvMem (lkConcreteHeapDen rt) H4 envPtr lkenv' m6 := by
      obtain ⟨Fds, hStd⟩ := sfLiveEnvCore_ext_to_std
        (P := StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F4) (by fperm hCore6)
      exact ⟨(StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F4) ⋆ Fds, by
        dsimp only [SfLiveEnvCore, lkConcreteHeapDen] at hStd ⊢; fperm hStd⟩
    have hEnvLe : env.LE env' := hOutC.2.2.2.2.2.1
    have hLeEmpty : Spec.VEnv.empty.LE env' :=
      ⟨fun n ci h => hEnvLe.1 n ci (hInv.2.2.2.2.2.1.1 n ci h),
       fun df h => hEnvLe.2 df (hInv.2.2.2.2.2.1.2 df h)⟩
    have hInv6 : SfDeclLoopInvCastB7 GEnvInv rt envPtr budSub' bud' oc' lkenv' env' H4 m6 :=
      ⟨hOutC.1, hOutC.2.1, hOutC.2.2.1, hOutC.2.2.2.1, hOutC.2.2.2.2.1, hLeEmpty,
       sfLiveEnvMem_to_heapInv hLive6, hLive6⟩
    exact ⟨h6, fun _ => ⟨budSub', bud', oc', lkenv', env', H4, F4, hInv6, hCore6, hOwn6,
      hLe4, hEnvLe, hOutC⟩⟩
  · refine hMh.free_mono _ _ _ _ _ _ h4 fun () _ h5 =>
      hMh.free_mono _ _ _ _ _ _ h5 fun () m6 h6 => hErr rc m6 hrc h6

/-- **Headroom-7 Decl-Loop Step Soundness Predicate (`SfLoopStepSoundCastB7Step`)**:
freeing-safe headroom-7 sibling of `SfLoopStepSoundCastBStepExt` preserving
`SfDeclLoopInvCastB7 GEnvInv` (`WFStd3CastB7 ∧ TrEnvCastB7 ∧ EnvFreshAligned ∧ SfMetaIndState7
∧ GEnvInv`) and `DeclAddOutcomeCastB7 GEnvInv`! -/
@[expose] def SfLoopStepSoundCastB7Step
    (GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop)
    (CanonAxOk : LkAxiomVal → Prop)
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (KeepFrame KeepMeta : Mem 64 → Prop)
    (S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32])
    (rt pool st envPtr declsPtr hooks : BitVec 64) : Prop :=
  ∀ (idx : Nat) (p : BitVec 64) (ps : List (BitVec 64)) (d : LkDecl) (ds : List LkDecl)
    (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (env : Spec.VEnv) (H : LkHeapMap)
    (F_used : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]),
    SfDeclLoopInvCastB7 GEnvInv rt envPtr budSub bud oc lkenv env H m →
    SfSupportedDecl d →
    SfDeclPolicyOn CanonAxOk env lkenv d →
    SfDeclsLiveIn (p :: ps) (d :: ds) H →
    KeepMeta m →
    (SfLiveEnvCore (lkConcreteHeapDenExt rt) H envPtr lkenv ⋆
     StInitMem st rt pool envPtr ⋆
     SfDeclsArrayMem declsPtr idx (p :: ps) ⋆
     KeepFrame ⋆ F_used) m →
    lkCps S_declIn (rt, pool, st, p, 1#32, hooks, ()) Q m →
    lkCps S_declOut (rt, pool, st, p, 1#32, hooks, ()) (fun (rc, ()) m' =>
      Q (rc, ()) m' ∧
      (rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F_used' : Mem 64 → Prop),
          SfDeclLoopInvCastB7 GEnvInv rt envPtr budSub' bud' oc' lkenv' env' H' m' ∧
          KeepMeta m' ∧
          env.LE env' ∧
          DeclAddOutcomeCastB7 GEnvInv budSub bud lkenv env oc d budSub' bud' lkenv' env' oc' ∧
          SfDeclsLiveIn ps ds H' ∧
          (SfLiveEnvCore (lkConcreteHeapDenExt rt) H' envPtr lkenv' ⋆
           StInitMem st rt pool envPtr ⋆
           SfDeclsArrayMem declsPtr (idx + 1) ps ⋆
           KeepFrame ⋆ F_used') m')) m

/-- Lifts any `7/7` `SfAddDeclStepProviderCastB7Ext` directly into `SfLoopStepSoundCastB7Step`! -/
theorem sfLoopStepSoundCastB7Step_of_checkDeclHooks_ext
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {CanonAxOk : LkAxiomVal → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hStHdr : ∀ {stRaw rt pool envPtr : BitVec 64} {m : Mem 64},
      StInitMem stRaw rt pool envPtr m →
      ∃ R, (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆ R) m)
    {KeepFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {rt pool st envPtr declsPtr hooks : BitVec 64}
    (hKeptSt : ∀ bp ∈ kept, bp.2 = st ∨ ∀ mK, KeepFrame mK → bp.2 ∈ mK)
    (hProv : ∀ d, SfSupportedDecl d →
      SfAddDeclStepProviderCastB7Ext GEnvInv Γext Ψ ro rt pool envPtr StInitMem sfScratchPad
        (sfScratchOwn rt) d) :
    SfLoopStepSoundCastB7Step GEnvInv CanonAxOk StInitMem KeepFrame
      (SfScratchOwned (sfScratchOwn rt) kept)
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullEntrySpec Γext Ψ ro))
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullBodySpec Γext Ψ ro))
      rt pool st envPtr declsPtr hooks := by
  intro idx p ps d ds budSub bud oc lkenv env H F_used m Q hInv hSup hPol hLive hOwn hMem hPre
  let Roots : BitVec 64 → Prop := fun q => q ∈ p :: ps
  have hStep := lkSfCheckDeclHooksSpec_castB7_sound_bounded_ext hStHdr
    (RoFrame := SfDeclsArrayMem declsPtr idx (p :: ps) ⋆ KeepFrame) (F0 := F_used) (Roots := Roots)
    (fun bp hbp => by
      rcases hKeptSt bp hbp with hSt | hK
      · exact Or.inl hSt
      · exact Or.inr fun mR hR => sep_mem_of_left (by fperm hR :
          (KeepFrame ⋆ SfDeclsArrayMem declsPtr idx (p :: ps)) mR) hK)
    hInv hSup (sfDeclPolicyOn_to_phase1 hPol) (sfDeclsLiveIn_head hLive) List.mem_cons_self
    hOwn (by fperm hMem) (hProv d hSup) hPre
  refine lkSfCheckDeclHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    (lkAddDeclFullBodySpec_mono Γext Ψ ro) _ _ _ _ _ _ hStep
    fun ⟨rc, ⟨⟩⟩ m' ⟨hq, hok⟩ => ⟨hq, fun hrc => ?_⟩
  obtain ⟨budSub', bud', oc', lkenv', env', H', F', hInv', hMem', hOwn', hLe, hEnvLe, hOut⟩ :=
    hok hrc
  have hLiveTail : SfDeclsLiveIn ps ds H' := sfDeclsLiveIn_tail_mono_on hLive hLe
  have hArrSplit : (SfLiveEnvCore (lkConcreteHeapDenExt rt) H' envPtr lkenv' ⋆
      StInitMem st rt pool envPtr ⋆ SfDeclsArrayMem declsPtr (idx + 1) ps ⋆
      KeepFrame ⋆ (cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆ F')) m' := by
    have t1 : (SfDeclsArrayMem declsPtr idx (p :: ps) ⋆
        (SfLiveEnvCore (lkConcreteHeapDenExt rt) H' envPtr lkenv' ⋆
         StInitMem st rt pool envPtr ⋆ KeepFrame ⋆ F')) m' := by fperm hMem'
    have t2 := sep_mono
      (P' := cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆
        SfDeclsArrayMem declsPtr (idx + 1) ps)
      (fun _ hA => sfDeclsArrayMem_cons_split hA) t1
    fperm t2
  exact ⟨budSub', bud', oc', lkenv', env', H', cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆ F',
    hInv', hOwn', hEnvLe, hOut, hLiveTail, hArrSplit⟩

/-- **Headline `.inductDecl` Headroom-7 Loop-Step Soundness Theorem
(`sfAddIndLoop7_step_sound_of_compiledBridge`)**:
snaps `#63`'s populated-cache freeing-safe `SfIndPhase1CompiledBridge` + `TcSoundOpsBCast` +
`SfIndLoop7StepOracle` directly into the `.inductDecl` branch of `SfLoopStepSoundCastB7Step`
(preserving `WFStd3CastB7 ∧ TrEnvCastB7 ∧ EnvFreshAligned ∧ SfMetaIndState7 ∧ GEnvInv`,
populated-cache `sfTcStateLiveMemH`, and `sfOpsLkHeapDenFramedH` with `0` unguarded-`Γ` `→ False`
hypotheses)! -/
theorem sfAddIndLoop7_step_sound_of_compiledBridge
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {CanonAxOk : LkAxiomVal → Prop}
    {Γext Γalg : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hStHdr : ∀ {stRaw rt pool envPtr : BitVec 64} {m : Mem 64},
      StInitMem stRaw rt pool envPtr m →
      ∃ R, (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆ R) m)
    {KeepFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {rt pool st envPtr declsPtr hooks : BitVec 64}
    (hKeptSt : ∀ bp ∈ kept, bp.2 = st ∨ ∀ mK, KeepFrame mK → bp.2 ∈ mK)
    {idx : Nat} {p : BitVec 64} {ps : List (BitVec 64)}
    {lpsI : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {ds : List LkDecl} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H : LkHeapMap}
    {F_used : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hInv : SfDeclLoopInvCastB7 GEnvInv rt envPtr budSub bud oc lkenv env H m)
    (hPol : SfDeclPolicyOn CanonAxOk env lkenv (.inductDecl lpsI np tys isU))
    (hLive : SfDeclsLiveIn (p :: ps) (.inductDecl lpsI np tys isU :: ds) H)
    (hOwn : SfScratchOwned (sfScratchOwn rt) kept m)
    (hMem : (SfLiveEnvCore (lkConcreteHeapDenExt rt) H envPtr lkenv ⋆
      StInitMem st rt pool envPtr ⋆
      SfDeclsArrayMem declsPtr idx (p :: ps) ⋆
      KeepFrame ⋆ F_used) m)
    (hTcAndInd : ∀ (pChk pES pIP pDE pAI ctxRaw : BitVec 64),
      SfAdOpsRoMatch ro pChk pES pIP pDE pAI →
      ∃ addrs : LkTcCallbackAddrs,
        addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
        addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw ∧
        ∀ (budSub0 bud0 : VBudget) (oc0 : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv0 : LkEnv) (env0 : Spec.VEnv) (Msem0 : VName → List Nat → boundedHierarchy8.Val)
          (H0 : LkHeapMap) (opsRaw declPtr : BitVec 64) (Roots : BitVec 64 → Prop)
          (ExtFrame : Mem 64 → Prop) (kept0 : List (BitVec 64 × BitVec 64)),
          SfLoop7State GEnvInv budSub0 bud0 oc0 lkenv0 env0 Msem0 →
          let denInd := sfOpsLkHeapDenFramed (lkConcreteHeapDenExt rt) addrs opsRaw H0 Roots
            ExtFrame (SfScratchOwned (sfScratchOwn rt) kept0) env0 lkenv0 lpsI
          (∃ okVal, LkDeclLevelsBound InBound8 bud0 env0 okVal (.inductDecl lpsI np tys isU) ∧
            TcSoundOpsBCast InBound8 bud0 env0 oc0 okVal denInd addrs (Ψ ro) lkenv0 envPtr) ∧
          (∀ {m0 : Mem 64} {Q0 : Post [i32]},
            Ψ ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
              (addrs.tcCtx, rt, pool, envPtr, declPtr, opsRaw + 48#64, ()) m0 Q0
              (fun _ _ _ _ => False) ↔
            lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
              (lkSfAdAddInductiveRunSpec ro sfTcStateDestroyGenSpec c0MheapFreeSpec
                (lkAddDeclIndFull_addIndSpec Γext Ψ ro))
              (addrs.tcCtx, rt, pool, envPtr, declPtr, opsRaw + 48#64, ()) m0 Q0
              (fun _ _ _ _ => False)) ∧
          (∀ (stRaw' ctxRaw' opsRaw' pW pI pC pS pT pD : BitVec 64),
            SfIndOpsRoMatch ro pW pI pC pS pT pD →
            SfIndPhase1CompiledBridge budSub0 Γext Ψ ro Γalg
              (sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsRaw H0 Roots
                (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad rt pool envPtr stRaw'
                  ctxRaw' opsRaw' pW pI pC pS pT pD H ⋆ ExtFrame)
                (fun H mx => sfTcStateLivePrivOwn rt H stRaw' mx ∧
                  SfScratchOwned (sfScratchOwn rt)
                    ((56#64, opsRaw') :: (40#64, ctxRaw') :: (216#64, stRaw') :: kept0) mx)
                env0 lkenv0 lpsI)
              env0 lkenv0 rt pool envPtr declPtr opsRaw' pW pI pC pS pT pD lpsI np tys) ∧
          SfIndLoop7StepOracle GEnvInv budSub0 bud0 env0 oc0 lkenv0 lpsI np tys)
    (hPre : lkCps (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
      (lkAddDeclFullEntrySpec Γext Ψ ro)) (rt, pool, st, p, 1#32, hooks, ()) Q m) :
    lkCps (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
      (lkAddDeclFullBodySpec Γext Ψ ro)) (rt, pool, st, p, 1#32, hooks, ())
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F_used' : Mem 64 → Prop),
            SfDeclLoopInvCastB7 GEnvInv rt envPtr budSub' bud' oc' lkenv' env' H' m' ∧
            SfScratchOwned (sfScratchOwn rt) kept m' ∧
            env.LE env' ∧
            DeclAddOutcomeCastB7 GEnvInv budSub bud lkenv env oc (.inductDecl lpsI np tys isU)
              budSub' bud' lkenv' env' oc' ∧
            SfDeclsLiveIn ps ds H' ∧
            (SfLiveEnvCore (lkConcreteHeapDenExt rt) H' envPtr lkenv' ⋆
             StInitMem st rt pool envPtr ⋆
             SfDeclsArrayMem declsPtr (idx + 1) ps ⋆
             KeepFrame ⋆ F_used') m')) m := by
  let Roots : BitVec 64 → Prop := fun q => q ∈ p :: ps
  have hProv := sfAddDeclStepProviderCastB7Ext_of_induct_compiled (StInitMem := StInitMem)
    hΨm hcs hTcAndInd
  have hStep := lkSfCheckDeclHooksSpec_castB7_sound_bounded_ext hStHdr
    (RoFrame := SfDeclsArrayMem declsPtr idx (p :: ps) ⋆ KeepFrame) (F0 := F_used) (Roots := Roots)
    (fun bp hbp => by
      rcases hKeptSt bp hbp with hSt | hK
      · exact Or.inl hSt
      · exact Or.inr fun mR hR => sep_mem_of_left (by fperm hR :
          (KeepFrame ⋆ SfDeclsArrayMem declsPtr idx (p :: ps)) mR) hK)
    hInv (show SfSupportedDecl (.inductDecl lpsI np tys isU) from trivial)
      (sfDeclPolicyOn_to_phase1 hPol) (sfDeclsLiveIn_head hLive) List.mem_cons_self
    hOwn (by fperm hMem) hProv hPre
  refine lkSfCheckDeclHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    (lkAddDeclFullBodySpec_mono Γext Ψ ro) _ _ _ _ _ _ hStep
    fun ⟨rc, ⟨⟩⟩ m' ⟨hq, hok⟩ => ⟨hq, fun hrc => ?_⟩
  obtain ⟨budSub', bud', oc', lkenv', env', H', F', hInv', hMem', hOwn', hLe, hEnvLe, hOut⟩ :=
    hok hrc
  have hLiveTail : SfDeclsLiveIn ps ds H' := sfDeclsLiveIn_tail_mono_on hLive hLe
  have hArrSplit : (SfLiveEnvCore (lkConcreteHeapDenExt rt) H' envPtr lkenv' ⋆
      StInitMem st rt pool envPtr ⋆ SfDeclsArrayMem declsPtr (idx + 1) ps ⋆
      KeepFrame ⋆ (cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆ F')) m' := by
    have t1 : (SfDeclsArrayMem declsPtr idx (p :: ps) ⋆
        (SfLiveEnvCore (lkConcreteHeapDenExt rt) H' envPtr lkenv' ⋆
         StInitMem st rt pool envPtr ⋆ KeepFrame ⋆ F')) m' := by fperm hMem'
    have t2 := sep_mono
      (P' := cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆
        SfDeclsArrayMem declsPtr (idx + 1) ps)
      (fun _ hA => sfDeclsArrayMem_cons_split hA) t1
    fperm t2
  exact ⟨budSub', bud', oc', lkenv', env', H', cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆ F',
    hInv', hOwn', hEnvLe, hOut, hLiveTail, hArrSplit⟩

/-- Direct headroom-7 twin (`sfAddIndLoop7_step_sound_of_compiledBridge7`): snaps
`SfIndPhase1CompiledBridge7` + `TcSoundOpsBCast` + `SfIndLoop7StepOracle7` directly into the
`.inductDecl` branch of `SfLoopStepSoundCastB7Step`! -/
theorem sfAddIndLoop7_step_sound_of_compiledBridge7
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {CanonAxOk : LkAxiomVal → Prop}
    {Γext Γalg : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hStHdr : ∀ {stRaw rt pool envPtr : BitVec 64} {m : Mem 64},
      StInitMem stRaw rt pool envPtr m →
      ∃ R, (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆ R) m)
    {KeepFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {rt pool st envPtr declsPtr hooks : BitVec 64}
    (hKeptSt : ∀ bp ∈ kept, bp.2 = st ∨ ∀ mK, KeepFrame mK → bp.2 ∈ mK)
    {idx : Nat} {p : BitVec 64} {ps : List (BitVec 64)}
    {lpsI : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {ds : List LkDecl} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H : LkHeapMap}
    {F_used : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hInv : SfDeclLoopInvCastB7 GEnvInv rt envPtr budSub bud oc lkenv env H m)
    (hPol : SfDeclPolicyOn CanonAxOk env lkenv (.inductDecl lpsI np tys isU))
    (hLive : SfDeclsLiveIn (p :: ps) (.inductDecl lpsI np tys isU :: ds) H)
    (hOwn : SfScratchOwned (sfScratchOwn rt) kept m)
    (hMem : (SfLiveEnvCore (lkConcreteHeapDenExt rt) H envPtr lkenv ⋆
      StInitMem st rt pool envPtr ⋆
      SfDeclsArrayMem declsPtr idx (p :: ps) ⋆
      KeepFrame ⋆ F_used) m)
    (hTcAndInd7 : ∀ (pChk pES pIP pDE pAI ctxRaw : BitVec 64),
      SfAdOpsRoMatch ro pChk pES pIP pDE pAI →
      ∃ addrs : LkTcCallbackAddrs,
        addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
        addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw ∧
        ∀ (budSub0 bud0 : VBudget) (oc0 : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv0 : LkEnv) (env0 : Spec.VEnv) (Msem0 : VName → List Nat → boundedHierarchy8.Val)
          (H0 : LkHeapMap) (opsRaw declPtr : BitVec 64) (Roots : BitVec 64 → Prop)
          (ExtFrame : Mem 64 → Prop) (kept0 : List (BitVec 64 × BitVec 64)),
          SfLoop7State GEnvInv budSub0 bud0 oc0 lkenv0 env0 Msem0 →
          let denInd := sfOpsLkHeapDenFramed (lkConcreteHeapDenExt rt) addrs opsRaw H0 Roots
            ExtFrame (SfScratchOwned (sfScratchOwn rt) kept0) env0 lkenv0 lpsI
          (∃ okVal, LkDeclLevelsBound InBound8 bud0 env0 okVal (.inductDecl lpsI np tys isU) ∧
            TcSoundOpsBCast InBound8 bud0 env0 oc0 okVal denInd addrs (Ψ ro) lkenv0 envPtr) ∧
          (∀ {m0 : Mem 64} {Q0 : Post [i32]},
            Ψ ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
              (addrs.tcCtx, rt, pool, envPtr, declPtr, opsRaw + 48#64, ()) m0 Q0
              (fun _ _ _ _ => False) ↔
            lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
              (lkSfAdAddInductiveRunSpec ro sfTcStateDestroyGenSpec c0MheapFreeSpec
                (lkAddDeclIndFull_addIndSpec Γext Ψ ro))
              (addrs.tcCtx, rt, pool, envPtr, declPtr, opsRaw + 48#64, ()) m0 Q0
              (fun _ _ _ _ => False)) ∧
          (∀ (stRaw' ctxRaw' opsRaw' pW pI pC pS pT pD : BitVec 64),
            SfIndOpsRoMatch ro pW pI pC pS pT pD →
            SfIndPhase1CompiledBridge7 budSub0 Γext Ψ ro Γalg
              (sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsRaw H0 Roots
                (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad rt pool envPtr stRaw'
                  ctxRaw' opsRaw' pW pI pC pS pT pD H ⋆ ExtFrame)
                (fun H mx => sfTcStateLivePrivOwn rt H stRaw' mx ∧
                  SfScratchOwned (sfScratchOwn rt)
                    ((56#64, opsRaw') :: (40#64, ctxRaw') :: (216#64, stRaw') :: kept0) mx)
                env0 lkenv0 lpsI)
              env0 lkenv0 rt pool envPtr declPtr opsRaw' pW pI pC pS pT pD lpsI np tys) ∧
          SfIndLoop7StepOracle7 GEnvInv budSub0 bud0 env0 oc0 lkenv0 lpsI np tys)
    (hPre : lkCps (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
      (lkAddDeclFullEntrySpec Γext Ψ ro)) (rt, pool, st, p, 1#32, hooks, ()) Q m) :
    lkCps (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
      (lkAddDeclFullBodySpec Γext Ψ ro)) (rt, pool, st, p, 1#32, hooks, ())
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F_used' : Mem 64 → Prop),
            SfDeclLoopInvCastB7 GEnvInv rt envPtr budSub' bud' oc' lkenv' env' H' m' ∧
            SfScratchOwned (sfScratchOwn rt) kept m' ∧
            env.LE env' ∧
            DeclAddOutcomeCastB7 GEnvInv budSub bud lkenv env oc (.inductDecl lpsI np tys isU)
              budSub' bud' lkenv' env' oc' ∧
            SfDeclsLiveIn ps ds H' ∧
            (SfLiveEnvCore (lkConcreteHeapDenExt rt) H' envPtr lkenv' ⋆
             StInitMem st rt pool envPtr ⋆
             SfDeclsArrayMem declsPtr (idx + 1) ps ⋆
             KeepFrame ⋆ F_used') m')) m := by
  let Roots : BitVec 64 → Prop := fun q => q ∈ p :: ps
  have hProv := sfAddDeclStepProviderCastB7Ext_of_induct_compiled7 (StInitMem := StInitMem)
    hΨm hcs hTcAndInd7
  have hStep := lkSfCheckDeclHooksSpec_castB7_sound_bounded_ext hStHdr
    (RoFrame := SfDeclsArrayMem declsPtr idx (p :: ps) ⋆ KeepFrame) (F0 := F_used) (Roots := Roots)
    (fun bp hbp => by
      rcases hKeptSt bp hbp with hSt | hK
      · exact Or.inl hSt
      · exact Or.inr fun mR hR => sep_mem_of_left (by fperm hR :
          (KeepFrame ⋆ SfDeclsArrayMem declsPtr idx (p :: ps)) mR) hK)
    hInv (show SfSupportedDecl (.inductDecl lpsI np tys isU) from trivial)
      (sfDeclPolicyOn_to_phase1 hPol) (sfDeclsLiveIn_head hLive) List.mem_cons_self
    hOwn (by fperm hMem) hProv hPre
  refine lkSfCheckDeclHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    (lkAddDeclFullBodySpec_mono Γext Ψ ro) _ _ _ _ _ _ hStep
    fun ⟨rc, ⟨⟩⟩ m' ⟨hq, hok⟩ => ⟨hq, fun hrc => ?_⟩
  obtain ⟨budSub', bud', oc', lkenv', env', H', F', hInv', hMem', hOwn', hLe, hEnvLe, hOut⟩ :=
    hok hrc
  have hLiveTail : SfDeclsLiveIn ps ds H' := sfDeclsLiveIn_tail_mono_on hLive hLe
  have hArrSplit : (SfLiveEnvCore (lkConcreteHeapDenExt rt) H' envPtr lkenv' ⋆
      StInitMem st rt pool envPtr ⋆ SfDeclsArrayMem declsPtr (idx + 1) ps ⋆
      KeepFrame ⋆ (cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆ F')) m' := by
    have t1 : (SfDeclsArrayMem declsPtr idx (p :: ps) ⋆
        (SfLiveEnvCore (lkConcreteHeapDenExt rt) H' envPtr lkenv' ⋆
         StInitMem st rt pool envPtr ⋆ KeepFrame ⋆ F')) m' := by fperm hMem'
    have t2 := sep_mono
      (P' := cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆
        SfDeclsArrayMem declsPtr (idx + 1) ps)
      (fun _ hA => sfDeclsArrayMem_cons_split hA) t1
    fperm t2
  exact ⟨budSub', bud', oc', lkenv', env', H', cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆ F',
    hInv', hOwn', hEnvLe, hOut, hLiveTail, hArrSplit⟩

/-! ## 4. Direct Snaps to `UnivLoopCastB7Base` & `UnivAddIndCoreSoundTop` -/

/-- Exact projection from `UnivAddIndLoop7Base.TrEnvCastB7` into
`UnivLoopCastB7Base.TrEnvCastB7`. -/
theorem trEnvCastB7_to_loopCastB7 {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (h : TrEnvCastB7 budSub bud env oc lkenv) :
    UnivLoopCastB7Base.TrEnvCastB7 budSub bud env oc lkenv :=
  ⟨h.wf7, h.consts_tr, h.quot_tr, h.defns_tr⟩

/-- Exact projection from `UnivAddIndLoop7Base.DeclAddOutcomeCastB7` into
`UnivLoopCastB7Base.DeclAddOutcomeCastB7` (preserving `oc'` alignment across all 7 decl kinds!). -/
theorem declAddOutcomeCastB7_to_loopCastB7
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {budSub bud budSub' bud' : VBudget} {lkenv lkenv' : LkEnv} {env env' : Spec.VEnv}
    {oc oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop} {decl : LkDecl}
    (h : DeclAddOutcomeCastB7 GEnvInv budSub bud lkenv env oc decl budSub' bud' lkenv' env' oc') :
    UnivLoopCastB7Base.DeclAddOutcomeCastB7 budSub bud lkenv env oc decl
      budSub' bud' lkenv' env' oc' :=
  ⟨h.1, trEnvCastB7_to_loopCastB7 h.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Exact forward lift from `UnivAddIndLoop7Base.SfDeclLoopInvCastB7` into
`UnivLoopCastB7Base.SfDeclLoopInvCastB7`! -/
theorem sfDeclLoopInvCastB7_to_loopCastB7
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {rt envPtr : BitVec 64} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H : LkHeapMap} {m : Mem 64}
    (h : SfDeclLoopInvCastB7 GEnvInv rt envPtr budSub bud oc lkenv env H m) :
    UnivLoopCastB7Base.SfDeclLoopInvCastB7 (fun bs b oc0 le e => GEnvInv bs b e oc0 le)
      rt envPtr budSub bud oc lkenv env H m :=
  ⟨h.1, trEnvCastB7_to_loopCastB7 h.2.1, h.2.2.1, h.2.2.2.2.2.1,
   h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, ⟨h.2.2.2.1, h.2.2.2.2.1⟩⟩

/-- Exact reverse lift from `UnivLoopCastB7Base.SfDeclLoopInvCastB7` into
`UnivAddIndLoop7Base.SfDeclLoopInvCastB7`! -/
theorem sfDeclLoopInvCastB7_of_loopCastB7
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {rt envPtr : BitVec 64} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H : LkHeapMap} {m : Mem 64}
    (h : UnivLoopCastB7Base.SfDeclLoopInvCastB7 (fun bs b oc0 le e => GEnvInv bs b e oc0 le)
      rt envPtr budSub bud oc lkenv env H m) :
    SfDeclLoopInvCastB7 GEnvInv rt envPtr budSub bud oc lkenv env H m :=
  ⟨h.1, ⟨h.2.1.wf7, h.2.1.consts_tr, h.2.1.quot_tr, h.2.1.defns_tr⟩, h.2.2.1,
   h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- **Direct Headroom-7 `AddIndFaithfulB7` Discharge from Compiled `AddIndCore`**:
snaps `UnivAddIndCoreSoundTop`'s real compiled `609`-fn `lk_env_add_inductive` `InBound7`
verification directly into `AddIndFaithfulB7` (ZERO mocks, ZERO `Env.override` shadowing)! -/
theorem addIndFaithfulB7_of_addIndCore {budSub : VBudget} {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {den : Env.InductiveCicBridge.LkHeapDen}
    {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {NestedStateFor : BitVec 64 → Mem 64 → Prop}
    {OwnedDeclFor : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {IndStateFor : BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hWrap : LkIndPhase1NestedWrapFaithful
      (UnivAddIndCoreSoundBase.lkIndNestedPre23 Γext Ψ ro) den DenIndDecl
      NestedStateFor OwnedDeclFor rt pool envPtr declPtr opsPtr lkenv tys)
    (hEntry : UnivAddIndCoreSoundRun.SfIndCoreEntryFaithful InBound7 budSub Γext Ψ ro
      den DenIndDecl OwnedDeclFor IndStateFor env lkenv rt pool envPtr opsPtr lps np tys) :
    AddIndFaithfulB7 budSub (lkAddDeclIndFull_addIndSpec Γext Ψ ro) den DenIndDecl
      env lkenv rt pool envPtr declPtr opsPtr lps np tys where
  ind_step_b7 := fun hDen hDecl hNN hHook hPre => by
    dsimp only [lkAddDeclIndFull_addIndSpec, cSpec, InductiveNestedWp2.cCall] at hPre ⊢
    rcases hPre with ⟨P0, hCall0, hP0⟩
    refine ⟨_, UnivAddIndCoreSoundTop.lkAddDeclIndFullEnv_env_add_inductive_phase1_sound_gen
      hWrap hEntry hDen hDecl hNN hHook hCall0,
      fun ⟨rc, ⟨⟩⟩ m' ⟨hp, hok⟩ => ⟨hP0 _ _ hp, hok⟩⟩

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 SfIndPhase1CompiledBridge7
#assert_std3 sfIndPhase1CompiledBridge7_to_bridge
#assert_std3 addIndFaithfulB7_of_compiled_env_add_inductive
#assert_std3 sfAddIndLoop7_induct_half_of_compiled
#assert_std3 sfAddIndLoop7_induct_half_of_compiled7
#assert_std3 AddDeclStepFaithfulCastB7
#assert_std3 SfAddDeclStepProviderCastB7Ext
#assert_std3 sfAddDeclStepProviderCastB7Ext_of_induct_compiled
#assert_std3 sfAddDeclStepProviderCastB7Ext_of_induct_compiled7
#assert_std3 lkSfCheckDeclHooksSpec_castB7_sound_bounded_ext
#assert_std3 SfLoopStepSoundCastB7Step
#assert_std3 sfLoopStepSoundCastB7Step_of_checkDeclHooks_ext
#assert_std3 sfAddIndLoop7_step_sound_of_compiledBridge
#assert_std3 sfAddIndLoop7_step_sound_of_compiledBridge7
#assert_std3 trEnvCastB7_to_loopCastB7
#assert_std3 declAddOutcomeCastB7_to_loopCastB7
#assert_std3 sfDeclLoopInvCastB7_to_loopCastB7
#assert_std3 sfDeclLoopInvCastB7_of_loopCastB7
#assert_std3 addIndFaithfulB7_of_addIndCore

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Top
