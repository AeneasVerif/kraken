/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundRun
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileDeclLoop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpTop
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 End-to-End Compiled `lk_env_add_inductive` `core_phase1_sound` & `SfSnapTcIndHyp`
(`SingleFile/UnivAddIndCoreSoundTop`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) top-level assembly wiring
Shards 1–3 (`UnivAddIndCoreSoundBase`, `UnivAddIndCoreSoundCb`, `UnivAddIndCoreSoundRun`) directly
onto REAL compiled **`lk_env_add_inductive.body`** and **`lk_env_add_decl.body`** inside the closed
`609`-fn `lkAddDeclIndFullMod`:

1. **Direct Post-Guards `core_phase1_sound` (`lkPhase1PostGuardsSpec_core_phase1_sound`)**:
   - Walks `lkPhase1PostGuardsSpec (lkIndNestedPre23 Γext Ψ ro)` via real compiled
     `sfInd_addInductiveCore_phase1_sound` (`13`-stage `lkAddIndRunSpec` +
     `lkAddInductiveCoreSpec`), proving that on every `rc = 0#32` return after passing the Phase-1
     guards, it produces `AddInduct`, `AddInductDomainClosed`, `InductWFB InBound`, and
     `RespectsStdHooks`!
2. **Real Compiled `lk_env_add_inductive` `AddIndFaithfulB` & `IndNestedSpecRefinesB`**:
   - `lkAddDeclIndFullEnv_env_add_inductive_addIndFaithfulB` & `_7_to_8`: discharges literal
     `UnivAddDeclIndWpBase.AddIndFaithfulB` directly on `lkAddDeclIndFullEnv Γext Ψ ro
     "lk_env_add_inductive"` (ZERO mocks, ZERO `Env.override` shadowing!),
   - `lkAddDeclIndFullEnv_indNestedSpecRefinesB`: discharges `IndNestedSpecRefinesB`.
3. **Headline Compiled `Func.wpRoInd` `core_phase1_sound` Theorems on `lk_env_add_inductive.body`**:
   - **`lk_env_add_inductive_core_phase1_sound_castB`** (`Sort 0..8` `WFStd3CastB` + `TrEnvCastB`
     + `EnvFreshAligned` + `RespectsStdHooks` + `DeclAddOutcomeCastB`),
   - **`lk_env_add_inductive_core_phase1_sound_castB7`** (headroom-7 **`WFStd3CastB7`** +
     **`AddDeclCastB7`** + `TrEnvCastB` + `EnvFreshAligned` + `RespectsStdHooks` +
     `DeclAddOutcomeCastB`, `<= std3`, `0` `OmegaInaccessible`!).
4. **SingleFile `.inductDecl` Half of `hTc` (`SfSnapTcIndHyp` & `lk_env_add_decl.body`)**:
   - `SfSnapTcIndHyp`: bundles the Phase-1 wrapper/core refinement over real compiled
     `lkAddDeclIndFullEnv` (`609` fns) + `LkIndHeapFaithful` framing on `sfOpsLkHeapDenFramed`,
   - `sfSnapTcIndHyp_to_addIndFaithfulB`, `sfSnapTcIndHyp_to_addDeclPayloadCastB`, and
     `lk_env_add_decl_induct_core_phase1_sound_castB` (executing REAL compiled
     `lk_env_add_decl.body` via `addDeclStep_castB_sound`).
5. **Direct Snap Bridge into `SF-E5-AddIndSnap` (`UnivAddIndSnapWpTop`)**:
   - `sfIndPhase1CompiledBridge_of_core_sound` & `sfIndPhase1CompiledBridge_of_core_sound_7`:
     directly discharge `UnivAddIndSnapWpTop.SfIndPhase1CompiledBridge` from `SfInd6CbSoundOps` +
     `LkIndPhase1NestedWrapFaithful` + `SfIndCoreEntryFaithful`,
   - `sfAddIndSnap_induct_half_of_core_sound`: composes directly with
     `UnivAddIndSnapWpTop.sfAddIndSnap_induct_half_of_compiled` over `sfOpsLkHeapDenFramedH` +
     `SfIndScratchFrameH` (populated-cache freeing-safe `LkIndHeapExtFaithful` + framed
     `AddIndFaithfulB` + compiled `lk_env_add_decl.body` `DeclAddOutcomeCastB`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundTop

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Core.FullCert
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.Decl (lk_decl_kind lk_decl_induct_nparams)
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl (lk_env_add_decl)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs (CodeSpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested (lk_env_add_inductive lkIndNested_fns)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp (lkEnvAddInductiveSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2 (cCall_mono)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp4 (lkLeanEnvAddInductiveSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp5 (lkIndNestedAllSteps)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7 (lkIndOwnNames lkIndSteps lkIndBaseEnv
  lkIndFullEnv)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileDeclLoop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpInit
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpDest
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundRun
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndCoreSoundTop leaked arch imports: {arch.toList}"

public section

/-! ## 1. Direct Post-Guards `core_phase1_sound` (`lkPhase1PostGuardsSpec`) -/

/-- **Direct Post-Guards `core_phase1_sound` (`lkPhase1PostGuardsSpec_core_phase1_sound`)**:
walks `lkPhase1PostGuardsSpec (lkIndNestedPre23 Γext Ψ ro)` across real compiled
`lean__add_inductive_core` (`13`-stage `lkAddIndRunSpec` + `lkAddInductiveCoreSpec`), `lk_dec`,
and `lk_nested_state_destroy`: on every `rc = 0#32` return, produces `den.denEnv m' envPtr lkenv'`,
`AddInduct`, `AddInductDomainClosed`, `InductWFB InBound`, and `RespectsStdHooks`! -/
theorem lkPhase1PostGuardsSpec_core_phase1_sound {InBound : Nat → Prop} {budSub : VBudget}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} {den : LkHeapDen}
    {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {NestedStateFor : BitVec 64 → Mem 64 → Prop}
    {OwnedDeclFor : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {IndStateFor : BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr st decl' opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hWrap : LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 Γext Ψ ro) den DenIndDecl
      NestedStateFor OwnedDeclFor rt pool envPtr declPtr opsPtr lkenv tys)
    (hEntry : SfIndCoreEntryFaithful InBound budSub Γext Ψ ro den DenIndDecl OwnedDeclFor
      IndStateFor env lkenv rt pool envPtr opsPtr lps np tys)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    {m : Mem 64} {Q : Post [i32]}
    (hDen : den.denEnv m envPtr lkenv) (hDecl : DenIndDecl m decl')
    (hOwn : OwnedDeclFor st decl' m)
    (hPost : lkPhase1PostGuardsSpec (lkIndNestedPre23 Γext Ψ ro)
      rt pool envPtr st decl' opsPtr m Q) :
    lkPhase1PostGuardsSpec (lkIndNestedPre23 Γext Ψ ro) rt pool envPtr st decl' opsPtr m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
            den.denEnv m' envPtr lkenv' ∧
            AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
            AddInductDomainClosed lkenv lkenv' tys ∧
            InductWFB InBound budSub env vd okInd ∧
            RespectsStdHooks (.induct vd))) := by
  have hCore := sfInd_addInductiveCore_phase1_sound hEntry
  refine cCall_mono (hCore.core_ok_gen hDen hDecl hOwn hHook hPost)
    fun ⟨okC, errC, ⟨⟩⟩ m8 ⟨h8, hErrC, hOkC⟩ => ?_
  cases okC with
  | false =>
    simp only [↓reduceIte] at h8 ⊢
    exact cCall_mono h8 fun _ _ h9 =>
      cCall_mono h9 fun _ m10 hq => ⟨hq, fun h0 => absurd h0 (hErrC rfl)⟩
  | true =>
    simp only [Bool.true_eq_false, ↓reduceIte] at h8 ⊢
    obtain ⟨lkenv', vd, okInd, hD8, hOwn8, hAdd, hDom, hWfb, hSh⟩ := hOkC rfl
    refine cCall_mono (hWrap.dec_pres hD8 hOwn8 h8) fun _ m9 ⟨h9, hD9, hNst9⟩ => ?_
    refine cCall_mono (hWrap.state_destroy_pres hD9 hNst9 h9) fun _ m10 ⟨hq, hD10⟩ => ?_
    exact ⟨hq, fun _ => ⟨lkenv', vd, okInd, hD10, hAdd, hDom, hWfb, hSh⟩⟩

/-! ## 2. Real Compiled `lkAddDeclIndFullEnv "lk_env_add_inductive"` Refinement -/

/-- **Generalized Phase-1 Soundness on Real Compiled `lkAddDeclIndFullEnv "lk_env_add_inductive"`**:
unwraps `"lk_env_add_inductive"` from `609`-fn `lkAddDeclIndFullEnv`, walks ALL Phase-1 guards via
`lkEnvAddInductive_phase1_postGuards_split` into `lkPhase1PostGuardsSpec_core_phase1_sound`
(`13`-stage `lkAddIndRunSpec` + `lkAddInductiveCoreSpec`), and re-enters `lkAddDeclIndFullEnv`
with ZERO mocks and ZERO shadowing! -/
theorem lkAddDeclIndFullEnv_env_add_inductive_phase1_sound_gen {InBound : Nat → Prop}
    {budSub : VBudget} {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} {den : LkHeapDen}
    {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {NestedStateFor : BitVec 64 → Mem 64 → Prop}
    {OwnedDeclFor : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {IndStateFor : BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hWrap : LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 Γext Ψ ro) den DenIndDecl
      NestedStateFor OwnedDeclFor rt pool envPtr declPtr opsPtr lkenv tys)
    (hEntry : SfIndCoreEntryFaithful InBound budSub Γext Ψ ro den DenIndDecl OwnedDeclFor
      IndStateFor env lkenv rt pool envPtr opsPtr lps np tys)
    {m : Mem 64} {Q : Post [i32]}
    (hDen : den.denEnv m envPtr lkenv) (hDecl : DenIndDecl m declPtr)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive"
      [i64, i64, i64, i64, i64] [i32]
      (rt, pool, envPtr, declPtr, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive"
      [i64, i64, i64, i64, i64] [i32]
      (rt, pool, envPtr, declPtr, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
            den.denEnv m' envPtr lkenv' ∧
            AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
            AddInductDomainClosed lkenv lkenv' tys ∧
            InductWFB InBound budSub env vd okInd ∧
            RespectsStdHooks (.induct vd)))
      (fun _ _ _ _ => False) := by
  obtain ⟨Q1, hEnv1, hQ1⟩ := lkAddDeclIndFullEnv_unwrap_env_add_inductive hPre
  refine lkAddDeclIndFullEnv_enter_env_add_inductive ?_
  let Q' : Post [i32] := fun (rc, ()) m' =>
    Q (rc, ()) m' ∧
    (rc = 0#32 →
      ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
        den.denEnv m' envPtr lkenv' ∧
        AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
        AddInductDomainClosed lkenv lkenv' tys ∧
        InductWFB InBound budSub env vd okInd ∧
        RespectsStdHooks (.induct vd))
  dsimp only [lkEnvAddInductiveSpec, Env.QuotProofs.lkCps] at hEnv1 ⊢
  by_cases hrt : rt = 0#64
  · rw [ite_eq_left hrt] at hEnv1 ⊢
    exact ⟨hQ1 _ _ hEnv1, fun h0 => absurd h0 (by decide)⟩
  rw [ite_eq_right hrt] at hEnv1 ⊢
  rcases hEnv1 with ⟨Q2, hL24, hQ2⟩
  obtain ⟨Q3, hLean, hQ3⟩ := lkIndNestedPre24_unwrap_lean_env_add_inductive hL24
  let Q3' : Post Env.InductiveNestedWp2.tExpV := fun (ok, err, ()) m' =>
    Q' (if ok then 0#32 else err, ()) m'
  have hErr3 : ∀ e m', e ≠ 0#32 → Q3 (false, e, ()) m' → Q3' (false, e, ()) m' :=
    fun e m' hne hq3 => ⟨hQ1 _ _ (hQ2 _ _ (hQ3 _ _ hq3)), fun h0 => absurd h0 hne⟩
  have hLean' : lkLeanEnvAddInductiveSpec (lkIndNestedPre23 Γext Ψ ro)
      (rt, pool, envPtr, declPtr, opsPtr, ()) m Q3' (fun _ _ _ _ => False) := by
    dsimp only [lkLeanEnvAddInductiveSpec] at hLean ⊢
    by_cases hnull : envPtr = 0#64 ∨ opsPtr = 0#64 ∨ declPtr = 0#64
    · rw [ite_eq_left hnull] at hLean ⊢; exact hErr3 2#32 m (by decide) hLean
    rw [ite_eq_right hnull] at hLean ⊢
    refine cCall_mono (hWrap.is_scalar_pres hDen hDecl hLean)
      fun ⟨isSc, ⟨⟩⟩ m1 ⟨h1, hD1, hDc1⟩ => ?_
    dsimp only at h1 ⊢
    by_cases hsc : isSc ≠ 0#32
    · rw [ite_eq_left hsc] at h1 ⊢; exact hErr3 2#32 m1 (by decide) h1
    rw [ite_eq_right hsc] at h1 ⊢
    refine cCall_mono (hWrap.decl_kind_pres hD1 hDc1 h1) fun ⟨dk, ⟨⟩⟩ m2 ⟨h2, hD2, hDc2⟩ => ?_
    dsimp only at h2 ⊢
    by_cases hdk : dk ≠ 6#32
    · rw [ite_eq_left hdk] at h2 ⊢; exact hErr3 2#32 m2 (by decide) h2
    rw [ite_eq_right hdk] at h2 ⊢
    refine cCall_mono (hWrap.decl_nparams_pres hD2 hDc2 h2)
      fun ⟨npP, ⟨⟩⟩ m2b ⟨h2b, hD2b, hDc2b⟩ => ?_
    refine cCall_mono (hWrap.is_scalar_pres hD2b hDc2b h2b)
      fun ⟨npSc, ⟨⟩⟩ m3 ⟨h3, hD3, hDc3⟩ => ?_
    dsimp only at h3 ⊢
    by_cases hnp : npSc = 0#32
    · rw [ite_eq_left hnp] at h3 ⊢; exact hErr3 2#32 m3 (by decide) h3
    rw [ite_eq_right hnp] at h3 ⊢
    refine cCall_mono (hWrap.precheck_pres hD3 hDc3 h3)
      fun ⟨okPre, errPre, ⟨⟩⟩ m4 ⟨h4, hPreE, hD4, hDc4⟩ => ?_
    dsimp only at h4 ⊢
    by_cases hop : okPre = false
    · rw [ite_eq_left hop] at h4 ⊢; exact hErr3 errPre m4 (hPreE hop) h4
    rw [ite_eq_right hop] at h4 ⊢
    refine cCall_mono (hWrap.state_new_pres hD4 hDc4 h4) fun ⟨st, ⟨⟩⟩ m5 ⟨h5, hSt5⟩ => ?_
    dsimp only at h5 ⊢
    by_cases hst : st = 0#64
    · rw [ite_eq_left hst] at h5 ⊢; exact hErr3 1#32 m5 (by decide) h5
    rw [ite_eq_right hst] at h5 ⊢
    obtain ⟨hD5, hNst5⟩ := hSt5 hst
    refine cCall_mono (hWrap.elim_run_phase1 hD5 hNst5 hNonNest h5)
      fun ⟨okR, decl', errR, ⟨⟩⟩ m6 ⟨h6, hRunE, hRunOk⟩ => ?_
    dsimp only at h6 ⊢
    by_cases hor : okR = false
    · rw [ite_eq_left hor] at h6 ⊢
      exact cCall_mono h6 fun _ m7 hq => hErr3 errR m7 (hRunE hor) hq
    rw [ite_eq_right hor] at h6 ⊢
    have horT : okR = true := by cases okR with | false => exact absurd rfl hor | true => rfl
    obtain ⟨hD6, hDecl', hOwn6, hNn0⟩ := hRunOk horT
    rcases h6 with ⟨nn, Rnn, hmNn, h7⟩
    refine ⟨nn, Rnn, hmNn, ?_⟩
    have hnnEq : nn = 0#64 := hNn0 nn Rnn hmNn
    dsimp only at h7 ⊢
    rw [ite_eq_left hnnEq] at h7 ⊢
    have hPost0 : lkPhase1PostGuardsSpec (lkIndNestedPre23 Γext Ψ ro)
        rt pool envPtr st decl' opsPtr m6 Q :=
      cCall_mono h7 fun ⟨okC, errC, ⟨⟩⟩ _ h8 =>
        cCall_mono h8 fun _ _ h9 =>
          cCall_mono h9 fun _ m10 hq => by
            cases okC
            · exact hQ1 _ _ (hQ2 _ _ (hQ3 _ _ (by simpa using hq)))
            · exact hQ1 _ _ (hQ2 _ _ (hQ3 _ _ (by simpa using hq)))
    have hPost' := lkPhase1PostGuardsSpec_core_phase1_sound hWrap hEntry hHook
      hD6 hDecl' hOwn6 hPost0
    exact cCall_mono hPost' fun ⟨okC, errC, ⟨⟩⟩ _ h8 =>
      cCall_mono h8 fun _ _ h9 =>
        cCall_mono h9 fun _ m10 hq => by cases okC <;> simpa [Q3', Q'] using hq
  exact ⟨Q3', lkIndNestedPre24_enter_lean_env_add_inductive hLean', fun _ _ hx => hx⟩

/-- **Direct Discharge of `UnivAddDeclIndWpBase.AddIndFaithfulB`** on REAL compiled `609`-fn
`lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive"` (`Sort 0..8`)! -/
theorem lkAddDeclIndFullEnv_env_add_inductive_addIndFaithfulB {budSub : VBudget}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} {den : LkHeapDen}
    {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {NestedStateFor : BitVec 64 → Mem 64 → Prop}
    {OwnedDeclFor : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {IndStateFor : BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hWrap : LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 Γext Ψ ro) den DenIndDecl
      NestedStateFor OwnedDeclFor rt pool envPtr declPtr opsPtr lkenv tys)
    (hEntry : SfIndCoreEntryFaithful (fun k => k ≤ 8) budSub Γext Ψ ro den DenIndDecl OwnedDeclFor
      IndStateFor env lkenv rt pool envPtr opsPtr lps np tys) :
    AddIndFaithfulB budSub
      (fun xs m Q X => lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive"
        [i64, i64, i64, i64, i64] [i32] xs m Q X)
      den DenIndDecl env lkenv rt pool envPtr declPtr opsPtr lps np tys :=
  ⟨fun hDen hDecl hNonNest hHook hPre =>
    lkAddDeclIndFullEnv_env_add_inductive_phase1_sound_gen hWrap hEntry
      hDen hDecl hNonNest hHook hPre⟩

/-- **Headroom-7 → `AddIndFaithfulB` Discharge** on REAL compiled `609`-fn
`lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive"`! -/
theorem lkAddDeclIndFullEnv_env_add_inductive_addIndFaithfulB_of_7 {budSub : VBudget}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} {den : LkHeapDen}
    {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {NestedStateFor : BitVec 64 → Mem 64 → Prop}
    {OwnedDeclFor : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {IndStateFor : BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hWrap : LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 Γext Ψ ro) den DenIndDecl
      NestedStateFor OwnedDeclFor rt pool envPtr declPtr opsPtr lkenv tys)
    (hEntry : SfIndCoreEntryFaithful InBound7 budSub Γext Ψ ro den DenIndDecl OwnedDeclFor
      IndStateFor env lkenv rt pool envPtr opsPtr lps np tys) :
    AddIndFaithfulB budSub
      (fun xs m Q X => lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive"
        [i64, i64, i64, i64, i64] [i32] xs m Q X)
      den DenIndDecl env lkenv rt pool envPtr declPtr opsPtr lps np tys := by
  refine ⟨fun hDen hDecl hNonNest hHook hPre =>
    lkAddDeclIndFullEnv_post_mono Γext Ψ ro "lk_env_add_inductive"
      [i64, i64, i64, i64, i64] [i32]
      (lkAddDeclIndFullEnv_env_add_inductive_phase1_sound_gen hWrap hEntry
        hDen hDecl hNonNest hHook hPre)
      (fun ⟨rc, ⟨⟩⟩ m' ⟨hq, hok⟩ => ⟨hq, fun hrc => ?_⟩)⟩
  obtain ⟨lkenv', vd, okInd, hD', hAdd, hDom, hWfb7, hSh⟩ := hok hrc
  exact ⟨lkenv', vd, okInd, hD', hAdd, hDom, inductWFB_inBound7_to_inBound8 hWfb7, hSh⟩

/-- **Direct Discharge of `InductiveCicBridge.IndNestedSpecRefinesB`** from real compiled
`lkAddDeclIndFullEnv "lk_env_add_inductive"`! -/
theorem lkAddDeclIndFullEnv_indNestedSpecRefinesB {budSub : VBudget}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} {den : LkHeapDen}
    {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {NestedStateFor : BitVec 64 → Mem 64 → Prop}
    {OwnedDeclFor : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {IndStateFor : BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hDenToDecl : ∀ m, den.denEnv m envPtr lkenv → DenIndDecl m declPtr)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hWrap : LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 Γext Ψ ro) den DenIndDecl
      NestedStateFor OwnedDeclFor rt pool envPtr declPtr opsPtr lkenv tys)
    (hEntry : SfIndCoreEntryFaithful (fun k => k ≤ 8) budSub Γext Ψ ro den DenIndDecl OwnedDeclFor
      IndStateFor env lkenv rt pool envPtr opsPtr lps np tys) :
    IndNestedSpecRefinesB budSub Γext Ψ ro den env lkenv rt pool envPtr declPtr opsPtr
      lps np tys :=
  indNestedSpecRefinesB_of_addIndFaithfulB hDenToDecl hNonNest hHook
    (lkAddDeclIndFullEnv_env_add_inductive_addIndFaithfulB hWrap hEntry)

/-! ## 3. Headline Compiled `Func.wpRoInd` Theorems on `lk_env_add_inductive.body` -/

/-- **Headline `core_phase1_sound` Theorem (`Sort 0..8`, 19-Rule `WFStd3CastB` + `TrEnvCastB` +
`EnvFreshAligned` + `RespectsStdHooks` + `DeclAddOutcomeCastB`)**:
executes REAL compiled **`lk_env_add_inductive.body`** inside `609`-fn `lkAddDeclIndFullMod`
(`CodeSpec.Conforms`), proving that on every `rc = 0#32` return it yields `AddInduct`,
`AddInductDomainClosed`, `InductWFB (· ≤ 8)`, `RespectsStdHooks`, `WFStd3CastB (· ≤ 8)`,
`TrEnvCastB (· ≤ 8)`, `EnvFreshAligned`, and full `DeclAddOutcomeCastB`! -/
theorem lk_env_add_inductive_core_phase1_sound_castB
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {den : LkHeapDen} {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {NestedStateFor : BitVec 64 → Mem 64 → Prop}
    {OwnedDeclFor : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {IndStateFor : BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hal : EnvFreshAligned lkenv env)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hWrap : LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 Γext Ψ ro) den DenIndDecl
      NestedStateFor OwnedDeclFor rt pool envPtr declPtr opsPtr lkenv tys)
    (hEntry : SfIndCoreEntryFaithful (fun k => k ≤ 8) budSub Γext Ψ ro den DenIndDecl OwnedDeclFor
      IndStateFor env lkenv rt pool envPtr opsPtr lps np tys)
    {m : Mem 64} {Q : Post [i32]}
    (hDen : den.denEnv m envPtr lkenv) (hDecl : DenIndDecl m declPtr)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive"
      [i64, i64, i64, i64, i64] [i32]
      (rt, pool, envPtr, declPtr, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_inductive.body
      (rt, pool, envPtr, declPtr, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
            let budSub' := addInductBudget (InBound := fun k => k ≤ 8) budSub vd okInd
            let bud' := addInductBudget (InBound := fun k => k ≤ 8) bud vd okInd
            let oc' := fun I np0 ni nf nrecs curIdx =>
              oc I np0 ni nf nrecs curIdx ∨ DeclOneCtorField (.induct vd) I np0 ni nf nrecs curIdx
            den.denEnv m' envPtr lkenv' ∧
            AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
            AddInductDomainClosed lkenv lkenv' tys ∧
            InductWFB (fun k => k ≤ 8) budSub env vd okInd ∧
            RespectsStdHooks (.induct vd) ∧
            DeclAddOutcomeCastB budSub bud lkenv env oc (.inductDecl lps np tys false)
              budSub' bud' lkenv' (vd.addInduct env) oc'))
      (fun _ _ _ _ => False) := by
  have hS := lkAddDeclIndFullEnv_env_add_inductive_phase1_sound_gen hWrap hEntry
    hDen hDecl hNonNest hHook hPre
  have hwp := lk_env_add_inductive_full_wpRoInd Γext Ψ hΨm ro hcs hS
  refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m hwp
  rintro ⟨rc, ⟨⟩⟩ m' ⟨hq, hok⟩
  refine ⟨hq, fun hrc => ?_⟩
  obtain ⟨lkenv', vd, okInd, hD', hAdd, hDom, hWfb, hSh⟩ := hok hrc
  exact ⟨lkenv', vd, okInd, hD', hAdd, hDom, hWfb, hSh,
    lkIndPhase1_to_declAddOutcomeCastB htr hal hAdd hDom hWfb hSh⟩

/-- **Headline Headroom-7 `core_phase1_sound` Theorem (`WFStd3CastB7` + `AddDeclCastB7` +
`TrEnvCastB` + `EnvFreshAligned` + `RespectsStdHooks` + `DeclAddOutcomeCastB`)**:
executes REAL compiled **`lk_env_add_inductive.body`** inside `609`-fn `lkAddDeclIndFullMod`,
preserving BOTH headroom-7 `WFStd3CastB7` (`0` `OmegaInaccessible`, `<= std3`!) AND `Sort 0..8`
`DeclAddOutcomeCastB`! -/
theorem lk_env_add_inductive_core_phase1_sound_castB7
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {den : LkHeapDen} {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {NestedStateFor : BitVec 64 → Mem 64 → Prop}
    {OwnedDeclFor : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {IndStateFor : BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hwf7 : WFStd3CastB7 budSub bud env oc)
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hal : EnvFreshAligned lkenv env)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hWrap : LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 Γext Ψ ro) den DenIndDecl
      NestedStateFor OwnedDeclFor rt pool envPtr declPtr opsPtr lkenv tys)
    (hEntry : SfIndCoreEntryFaithful InBound7 budSub Γext Ψ ro den DenIndDecl OwnedDeclFor
      IndStateFor env lkenv rt pool envPtr opsPtr lps np tys)
    {m : Mem 64} {Q : Post [i32]}
    (hDen : den.denEnv m envPtr lkenv) (hDecl : DenIndDecl m declPtr)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive"
      [i64, i64, i64, i64, i64] [i32]
      (rt, pool, envPtr, declPtr, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_inductive.body
      (rt, pool, envPtr, declPtr, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
            let budSub7' := addInductBudget (InBound := InBound7) budSub vd okInd
            let bud7' := addInductBudget (InBound := InBound7) bud vd okInd
            let budSub8' := addInductBudget (InBound := fun k => k ≤ 8) budSub vd okInd
            let bud8' := addInductBudget (InBound := fun k => k ≤ 8) bud vd okInd
            let oc' := fun I np0 ni nf nrecs curIdx =>
              oc I np0 ni nf nrecs curIdx ∨ DeclOneCtorField (.induct vd) I np0 ni nf nrecs curIdx
            den.denEnv m' envPtr lkenv' ∧
            AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
            AddInductDomainClosed lkenv lkenv' tys ∧
            InductWFB InBound7 budSub env vd okInd ∧
            RespectsStdHooks (.induct vd) ∧
            AddDeclCastB7 budSub bud env oc (.induct vd) budSub7' bud7' (vd.addInduct env) ∧
            WFStd3CastB7 budSub7' bud7' (vd.addInduct env) oc' ∧
            DeclAddOutcomeCastB budSub bud lkenv env oc (.inductDecl lps np tys false)
              budSub8' bud8' lkenv' (vd.addInduct env) oc'))
      (fun _ _ _ _ => False) := by
  have hS := lkAddDeclIndFullEnv_env_add_inductive_phase1_sound_gen hWrap hEntry
    hDen hDecl hNonNest hHook hPre
  have hwp := lk_env_add_inductive_full_wpRoInd Γext Ψ hΨm ro hcs hS
  refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m hwp
  rintro ⟨rc, ⟨⟩⟩ m' ⟨hq, hok⟩
  refine ⟨hq, fun hrc => ?_⟩
  obtain ⟨lkenv', vd, okInd, hD', hAdd, hDom, hWfb7, hSh⟩ := hok hrc
  obtain ⟨hStep7, hWf7', hOut8⟩ := lkIndPhase1_to_wfStd3CastB7 hwf7 htr hal hAdd hDom hWfb7 hSh
  exact ⟨lkenv', vd, okInd, hD', hAdd, hDom, hWfb7, hSh, hStep7, hWf7', hOut8⟩

/-! ## 4. SingleFile `.inductDecl` Half of `hTc` (`SfSnapTcIndHyp`) & `lk_env_add_decl` -/

/-- **SingleFile `.inductDecl` Half of `hTc` (`SfSnapTcIndHyp`)**:
snaps real compiled `609`-fn `lkAddDeclIndFullEnv` `"lk_env_add_inductive"` (via
`LkIndPhase1NestedWrapFaithful` + `SfIndCoreEntryFaithful`) directly onto `SF-3b`'s
`sfOpsLkHeapDenFramed` + `LkIndHeapFaithful`, ready for `UnivSingleFileDeclLoop` /
`UnivSingleFileModeVWp`! -/
structure SfSnapTcIndHyp (InBound : Nat → Prop) (budSub : VBudget)
    (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) (addrs : LkTcCallbackAddrs)
    (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (S_stInit : Spec [i64, i64, i64, i64] [i32]) (S_stDest : Spec [i64] [])
    (ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (env : Spec.VEnv) (lkenv : LkEnv) (H0 : LkHeapMap)
    (Roots : BitVec 64 → Prop) (ExtFrame : Mem 64 → Prop)
    (kept : List (BitVec 64 × BitVec 64))
    (rt pool envPtr declPtr opsPtr : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType) : Prop where
  heap_faithful : LkIndHeapFaithful rt Ψ ro addrs S_mal S_free S_stInit S_stDest
    (fun xs m Q X => lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive"
      [i64, i64, i64, i64, i64] [i32] xs m Q X)
    ScratchPad ScratchOwn StInitMem pool envPtr declPtr opsPtr
  phase1_core : ∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
    SfIndOpsRoMatch ro pW pI pC pS pT pD →
    let denInd := sfOpsLkHeapDenFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots
      (SfIndScratchFrame StInitMem ScratchPad rt pool envPtr stRaw ctxRaw opsRaw
        pW pI pC pS pT pD ⋆ ExtFrame)
      (SfScratchOwned ScratchOwn ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept))
      env lkenv lps
    ∃ (NestedStateFor : BitVec 64 → Mem 64 → Prop)
      (OwnedDeclFor : BitVec 64 → BitVec 64 → Mem 64 → Prop)
      (IndStateFor : BitVec 64 → Mem 64 → Prop),
      LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 Γext Ψ ro) denInd
        (SfIndDeclAt rt lps np tys) NestedStateFor OwnedDeclFor
        rt pool envPtr declPtr opsRaw lkenv tys ∧
      SfIndCoreEntryFaithful InBound budSub Γext Ψ ro denInd
        (SfIndDeclAt rt lps np tys) OwnedDeclFor IndStateFor
        env lkenv rt pool envPtr opsRaw lps np tys

/-- Discharge `AddIndFaithfulB` directly from `SfSnapTcIndHyp (fun k => k ≤ 8)`! -/
theorem sfSnapTcIndHyp_to_addIndFaithfulB {budSub : VBudget}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} {addrs : LkTcCallbackAddrs}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    {rt pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hSnap : SfSnapTcIndHyp (fun k => k ≤ 8) budSub Γext Ψ ro addrs S_mal S_free S_stInit S_stDest
      ScratchPad ScratchOwn StInitMem env lkenv H0 Roots ExtFrame kept
      rt pool envPtr declPtr opsPtr lps np tys)
    {stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64}
    (hRoM : SfIndOpsRoMatch ro pW pI pC pS pT pD) :
    AddIndFaithfulB budSub
      (fun xs m Q X => lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive"
        [i64, i64, i64, i64, i64] [i32] xs m Q X)
      (sfOpsLkHeapDenFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots
        (SfIndScratchFrame StInitMem ScratchPad rt pool envPtr stRaw ctxRaw opsRaw
          pW pI pC pS pT pD ⋆ ExtFrame)
        (SfScratchOwned ScratchOwn ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept))
        env lkenv lps)
      (SfIndDeclAt rt lps np tys) env lkenv rt pool envPtr declPtr opsRaw lps np tys := by
  obtain ⟨_, _, _, hWrap, hEntry⟩ := hSnap.phase1_core stRaw ctxRaw opsRaw pW pI pC pS pT pD hRoM
  exact lkAddDeclIndFullEnv_env_add_inductive_addIndFaithfulB hWrap hEntry

/-- Discharge `AddDeclPayloadCastB` on `.inductDecl` directly from `SfSnapTcIndHyp`! -/
theorem sfSnapTcIndHyp_to_addDeclPayloadCastB {budSub : VBudget}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} {addrs : LkTcCallbackAddrs}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {H H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    {rt pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m)
    (hEnv : sfOpsDenEnvFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots ExtFrame
      (SfScratchOwned ScratchOwn kept) m envPtr lkenv)
    (hdecl : LiveDeclIn H declPtr (.inductDecl lps np tys isU))
    (hdecl0 : isU = false → LiveDeclIn H0 declPtr (.inductDecl lps np tys false))
    (hRootDecl : Roots declPtr)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hSnap : SfSnapTcIndHyp (fun k => k ≤ 8) budSub Γext Ψ ro addrs S_mal S_free S_stInit S_stDest
      ScratchPad ScratchOwn StInitMem env lkenv H0 Roots ExtFrame kept
      rt pool envPtr declPtr opsPtr lps np tys) :
    AddDeclPayloadCastB budSub Γext Ψ ro
      (sfOpsLkHeapDenFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots ExtFrame
        (SfScratchOwned ScratchOwn kept) env lkenv lps)
      addrs env lkenv rt pool envPtr declPtr opsPtr (.inductDecl lps np tys isU) m :=
  addDeclPayloadCastB_of_induct_phase1 hΨm
    (addDeclPayloadB_induct_phase1 hinv hEnv hdecl hdecl0 hRootDecl hNonNest hHook
      hSnap.heap_faithful (fun _ _ _ _ _ _ _ _ _ hRoM =>
        sfSnapTcIndHyp_to_addIndFaithfulB hSnap hRoM))

/-- **End-to-End Compiled `lk_env_add_decl.body` Phase-1 `.inductDecl` Soundness** inside `609`-fn
`lkAddDeclIndFullMod`: wires `SfSnapTcIndHyp` directly into `addDeclStep_castB_sound`, yielding
`WFStd3CastB`, `TrEnvCastB`, `EnvFreshAligned`, `AddInduct`, and full `DeclAddOutcomeCastB`! -/
theorem lk_env_add_decl_induct_core_phase1_sound_castB
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {addrs : LkTcCallbackAddrs}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    {rt pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {m : Mem 64} {Q : Post [i32]}
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hal : EnvFreshAligned lkenv env)
    (hinv : LkLiveHeapInv rt H0 m)
    (hEnv : sfOpsDenEnvFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots ExtFrame
      (SfScratchOwned ScratchOwn kept) m envPtr lkenv)
    (hdecl : LiveDeclIn H0 declPtr (.inductDecl lps np tys false))
    (hRootDecl : Roots declPtr)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (htc : ∃ okVal,
      LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal (.inductDecl lps np tys false) ∧
      TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal
        (sfOpsLkHeapDenFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots ExtFrame
          (SfScratchOwned ScratchOwn kept) env lkenv lps)
        addrs (Ψ ro) lkenv envPtr)
    (hSnap : SfSnapTcIndHyp (fun k => k ≤ 8) budSub Γext Ψ ro addrs S_mal S_free S_stInit S_stDest
      ScratchPad ScratchOwn StInitMem env lkenv H0 Roots ExtFrame kept
      rt pool envPtr declPtr opsPtr lps np tys)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
            (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop),
            sfOpsDenEnvFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots ExtFrame
              (SfScratchOwned ScratchOwn kept) m' envPtr lkenv' ∧
            DeclAddOutcomeCastB budSub bud lkenv env oc (.inductDecl lps np tys false)
              budSub' bud' lkenv' env' oc'))
      (fun _ _ _ _ => False) :=
  addDeclStep_castB_sound (decl := .inductDecl lps np tys false) hΨm hcs htr hal rfl
    ⟨htc, sfSnapTcIndHyp_to_addDeclPayloadCastB hΨm hinv hEnv hdecl (fun _ => hdecl)
      hRootDecl hNonNest hHook hSnap⟩
    hEnv hPre

end

/-! ## 5. Direct Snap Bridge into `SF-E5-AddIndSnap` (`UnivAddIndSnapWpTop`) -/

private theorem mem_coreCert_isScalar_t :
    ⟨"lk_is_scalar", [i64], [i32], lkIsScalarSpec, false⟩ ∈ lkCoreCertSpecs := by
  dsimp only [lkCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_of_getElem? (i := 3) rfl))))

private theorem lkIndNestedPre23_has_isScalar {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} :
    (lkIndNestedPre23 Γext Ψ ro).Has "lk_is_scalar" lkIsScalarSpec := by
  intro xs m Q X hs
  have hni23 : "lk_is_scalar" ∉ ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) := by
    have hEq : ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) =
        (lkIndNested_fns.take 23).map Fn.name := by
      change ((lkIndNestedAllSteps (Ψ ro)).take 23).map
        (Fn.name ∘ Env.InductiveNestedWp2.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; decide
  dsimp only [lkIndNestedPre23]
  rw [Env.InductiveNestedWp2.envFold_notin _ _ "lk_is_scalar" [i64] [i32] hni23]
  refine ⟨Q, ⟨by decide, Or.inl (Or.inl ?_)⟩, fun _ _ hq => hq⟩
  have hsat : lkCoreFullCertEnv.Sat lkCoreFullCertSpecs :=
    Env.Sat.ofTable_self (nodup_of_checkAcyclicTrie lkCoreFullCertMod_checkAcyclicTrie
      (by have h := congrArg (List.map Prod.fst) lkCoreFullCertSpecs_sigs
          simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h))
  have hmem : ⟨"lk_is_scalar", [i64], [i32], lkIsScalarSpec, false⟩ ∈ lkCoreFullCertSpecs := by
    dsimp only [lkCoreFullCertSpecs]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ mem_coreCert_isScalar_t)))
  exact Env.Sat.has_of_noExit_false hsat hmem rfl xs m Q _ hs

private theorem lkIndNestedPre23_has_declKind {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} :
    (lkIndNestedPre23 Γext Ψ ro).Has "lk_decl_kind" lkObjTagSpec := by
  intro xs m Q X hs
  have hni23 : "lk_decl_kind" ∉ ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) := by
    have hEq : ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) =
        (lkIndNested_fns.take 23).map Fn.name := by
      change ((lkIndNestedAllSteps (Ψ ro)).take 23).map
        (Fn.name ∘ Env.InductiveNestedWp2.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; decide
  dsimp only [lkIndNestedPre23]
  rw [Env.InductiveNestedWp2.envFold_notin _ _ "lk_decl_kind" [i64] [i32] hni23]
  refine ⟨Q, ⟨by decide, Or.inr ?_⟩, fun _ _ hq => hq⟩
  dsimp only [lkIndFullEnv]
  have hsp : lkIndSteps (Ψ ro) = ⟨lk_decl_kind, fun _ => lkObjTagSpec⟩ ::
      (lkIndSteps (Ψ ro)).tail := rfl
  have hniT : "lk_decl_kind" ∉ (lkIndSteps (Ψ ro)).tail.map (·.fn.name) := by
    have hEq : (lkIndSteps (Ψ ro)).tail.map (·.fn.name) = lkIndOwnNames.tail := by
      change (lkIndSteps (Ψ ro)).tail.map (Fn.name ∘ Env.InductiveWp5.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; decide
  rw [hsp]
  change Env.InductiveWp5.envFold
    (Env.InductiveWp5.envBind (lkIndBaseEnv (lkFullBase0Env Γext)) "lk_decl_kind" [i64] [i32]
      lkObjTagSpec) (lkIndSteps (Ψ ro)).tail "lk_decl_kind" [i64] [i32] xs m Q
      (fun _ _ _ _ => False)
  rw [Env.InductiveWp5.envFold_notin _ _ "lk_decl_kind" [i64] [i32] hniT]
  dsimp only [Env.InductiveWp5.envBind]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
  exact ⟨Q, hs, fun _ _ hq => hq⟩

private theorem lkIndNestedPre23_has_nparams {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} :
    (lkIndNestedPre23 Γext Ψ ro).Has "lk_decl_induct_nparams" (lkFieldGetSpec 1) := by
  intro xs m Q X hs
  have hni23 : "lk_decl_induct_nparams" ∉
      ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) := by
    have hEq : ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) =
        (lkIndNested_fns.take 23).map Fn.name := by
      change ((lkIndNestedAllSteps (Ψ ro)).take 23).map
        (Fn.name ∘ Env.InductiveNestedWp2.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; decide
  dsimp only [lkIndNestedPre23]
  rw [Env.InductiveNestedWp2.envFold_notin _ _ "lk_decl_induct_nparams" [i64] [i64] hni23]
  refine ⟨Q, ⟨by decide, Or.inr ?_⟩, fun _ _ hq => hq⟩
  dsimp only [lkIndFullEnv]
  have hsp : lkIndSteps (Ψ ro) =
      [⟨lk_decl_kind, fun _ => lkObjTagSpec⟩,
       ⟨lk_decl_induct_nparams, fun _ => lkFieldGetSpec 1⟩] ++
      (lkIndSteps (Ψ ro)).drop 2 := rfl
  have hniD2 : "lk_decl_induct_nparams" ∉ ((lkIndSteps (Ψ ro)).drop 2).map (·.fn.name) := by
    have hEq : ((lkIndSteps (Ψ ro)).drop 2).map (·.fn.name) = lkIndOwnNames.drop 2 := by
      change ((lkIndSteps (Ψ ro)).drop 2).map (Fn.name ∘ Env.InductiveWp5.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; decide
  rw [hsp]
  change Env.InductiveWp5.envFold
    (Env.InductiveWp5.envBind
      (Env.InductiveWp5.envBind (lkIndBaseEnv (lkFullBase0Env Γext)) "lk_decl_kind" [i64] [i32]
        lkObjTagSpec)
      "lk_decl_induct_nparams" [i64] [i64] (lkFieldGetSpec 1))
    ((lkIndSteps (Ψ ro)).drop 2) "lk_decl_induct_nparams" [i64] [i64] xs m Q (fun _ _ _ _ => False)
  rw [Env.InductiveWp5.envFold_notin _ _ "lk_decl_induct_nparams" [i64] [i64] hniD2]
  dsimp only [Env.InductiveWp5.envBind]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
  exact ⟨Q, hs, fun _ _ hq => hq⟩

private theorem sfIndDeclAt_hdr_npp {rt declPtr : BitVec 64} {lps : List LkName} {np : Nat}
    {tys : List LkInductiveType} {m : Mem 64}
    (hNpSmall : np ≤ lkMaxSmallNat)
    (hDeclAt : SfIndDeclAt rt lps np tys m declPtr) :
    ∃ (hdr : LeanObjHdr) (Rh : Mem 64 → Prop) (npp : BitVec 64) (Rnp : Mem 64 → Prop),
      hdr.tag = 6#8 ∧ (LeanObjHdr.bytesRep.atPtr declPtr hdr ⋆ Rh) m ∧
      (cell64 (declPtr + 16#64) npp ⋆ Rnp) m ∧ isTaggedScalar npp = true := by
  obtain ⟨H, hinv, hLiveD⟩ := hDeclAt
  obtain ⟨_, _, _, ⟨_, npp, _, _, ⟨Rnp, hNpAt⟩, _, _, hLiveNp, _⟩, _⟩ :=
    liveDeclIn_induct_layout hinv hLiveD
  have hNpSc : isTaggedScalar npp = true := by
    rcases hLiveNp with (⟨_, hEq⟩ | ⟨hgt, _⟩) | ⟨hgt, _⟩
    · subst hEq
      unfold isTaggedScalar lkBox
      apply bne_iff_ne.mpr; intro h
      have h0 := congrArg (fun x : BitVec 64 => x.getLsbD 0) h
      have h1 : (1#64 : BitVec 64).getLsbD 0 = true := by decide
      have hz : (0#64 : BitVec 64).getLsbD 0 = false := by decide
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, h1, hz, Bool.or_true, Bool.and_true] at h0
      exact Bool.noConfusion h0
    · omega
    · omega
  rcases hLiveD with ⟨lp, npp0, tp, ⟨_, _, hzone⟩, _, _, _⟩
  rcases hzone with ⟨o, ho, htag, _, hpay⟩ | ⟨_, hpers, _⟩
  · obtain ⟨Fobj, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hobj
    rw [hpay] at hobj
    dsimp only [LkObjPayload.atPtr] at hobj
    have hTagEq : o.hdr.tag = 6#8 := BitVec.eq_of_toNat_eq (by simpa using htag)
    rw [sep_assoc] at hobj
    exact ⟨o.hdr, _, npp, Rnp, hTagEq, hobj, hNpAt, hNpSc⟩
  · cases hpers

private theorem lkAddDeclIndFullEnv_enter_from_postGuards {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {rt pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    {m : Mem 64} {Q2 : Post Env.InductiveNestedWp2.tExpV}
    (hNpSmall : np ≤ lkMaxSmallNat)
    (hrt : rt ≠ 0#64) (henv : envPtr ≠ 0#64) (hops : opsPtr ≠ 0#64) (hdecl : declPtr ≠ 0#64)
    (hns : isTaggedScalar declPtr = false)
    (hDeclAt : SfIndDeclAt rt lps np tys m declPtr)
    (hPost : UnivAddIndSnapWpTop.lkPhase1PostGuardsSpec (lkIndNestedPre23 Γext Ψ ro)
      rt pool envPtr declPtr opsPtr m Q2) :
    lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive" [i64, i64, i64, i64, i64] [i32]
      (rt, pool, envPtr, declPtr, opsPtr, ()) m
      (fun (rc, ()) m' => ∃ ok err, rc = (if ok then 0#32 else err) ∧ Q2 (ok, err, ()) m')
      (fun _ _ _ _ => False) := by
  obtain ⟨hdr, Rh, npp, Rnp, hTag6, hmHdr, hmNp, hNpSc⟩ := sfIndDeclAt_hdr_npp hNpSmall hDeclAt
  refine lkAddDeclIndFullEnv_enter_env_add_inductive ?_
  dsimp only [lkEnvAddInductiveSpec, Env.QuotProofs.lkCps]
  rw [ite_eq_right hrt]
  refine ⟨Q2, lkIndNestedPre24_enter_lean_env_add_inductive ?_,
    fun ⟨ok, err, ⟨⟩⟩ m' hq2 => ⟨ok, err, rfl, hq2⟩⟩
  dsimp only [lkLeanEnvAddInductiveSpec]
  rw [ite_eq_right (fun h => by rcases h with rfl | rfl | rfl <;> contradiction)]
  refine ⟨fun (r, ()) m1 => r = 0#32 ∧ m1 = m,
    lkIndNestedPre23_has_isScalar (declPtr, ()) m _ _ (by simp [lkIsScalarSpec, hns]),
    fun ⟨r, ⟨⟩⟩ m1 ⟨hr, hm1⟩ => by
      subst r; subst m1; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      refine ⟨fun (dk, ()) m2 => dk = 6#32 ∧ m2 = m,
        lkIndNestedPre23_has_declKind (declPtr, ()) m _ _ (by
          dsimp only [lkObjTagSpec]; rw [hns]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨hdr, Rh, hmHdr, by simp [hTag6]⟩),
        fun ⟨dk, ⟨⟩⟩ m2 ⟨hdk, hm2⟩ => by
          subst dk; subst m2; simp only [not_true_eq_false, ↓reduceIte]
          refine ⟨fun (npv, ()) m3 => npv = npp ∧ m3 = m,
            lkIndNestedPre23_has_nparams (declPtr, ()) m _ _ (by
              dsimp only [lkFieldGetSpec]
              have h16 : declPtr + BitVec.ofNat 64 (8 + 8 * 1) = declPtr + 16#64 := rfl
              rw [h16]; exact ⟨npp, Rnp, hmNp, rfl, rfl⟩),
            fun ⟨npv, ⟨⟩⟩ m3 ⟨hnpv, hm3⟩ => by
              subst npv; subst m3
              refine ⟨fun (sc, ()) m4 => sc = 1#32 ∧ m4 = m,
                lkIndNestedPre23_has_isScalar (npp, ()) m _ _ (by simp [lkIsScalarSpec, hNpSc]),
                fun ⟨sc, ⟨⟩⟩ m4 ⟨hsc, hm4⟩ => by
                  subst sc; subst m4
                  have h10 : (1#32 : BitVec 32) ≠ 0#32 := by decide
                  rw [ite_eq_right h10]
                  exact hPost⟩⟩⟩⟩

public section

/-- **Direct Snap Bridge into `SF-E5-AddIndSnap` (`sfIndPhase1CompiledBridge_of_core_sound`,
`Sort 0..8`)**:
discharges `UnivAddIndSnapWpTop.SfIndPhase1CompiledBridge` directly from `SfInd6CbSoundOps` +
`LkIndPhase1NestedWrapFaithful` + `SfIndCoreEntryFaithful (· ≤ 8)` (walking ALL `13` stages of
real compiled `lean__add_inductive_fn__run` + `lean__add_inductive_core`)! -/
theorem sfIndPhase1CompiledBridge_of_core_sound {budSub : VBudget}
    {Γext Γalg : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} {den : LkHeapDen}
    {NestedStateFor : BitVec 64 → Mem 64 → Prop}
    {OwnedDeclFor : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {IndStateFor : BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr pW pI pC pS pT pD : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hNpSmall : np ≤ lkMaxSmallNat)
    (hCbs : UnivAddIndSnapWpTop.SfInd6CbSoundOps Ψ ro Γalg pW pI pC pS pT pD)
    (hWrap : LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 Γext Ψ ro) den
      (SfIndDeclAt rt lps np tys) NestedStateFor OwnedDeclFor
      rt pool envPtr declPtr opsPtr lkenv tys)
    (hEntry : SfIndCoreEntryFaithful (fun k => k ≤ 8) budSub Γext Ψ ro den
      (SfIndDeclAt rt lps np tys) OwnedDeclFor IndStateFor
      env lkenv rt pool envPtr opsPtr lps np tys) :
    UnivAddIndSnapWpTop.SfIndPhase1CompiledBridge budSub Γext Ψ ro Γalg den env lkenv
      rt pool envPtr declPtr opsPtr pW pI pC pS pT pD lps np tys where
  cbs := hCbs
  core_phase1_sound := fun _ {_ _} hrt henv hops hdecl hns hDen hDeclAt hNonNest hHook hPost =>
    lkAddDeclIndFullEnv_env_add_inductive_phase1_sound_gen hWrap hEntry
      hDen hDeclAt hNonNest hHook
      (lkAddDeclIndFullEnv_enter_from_postGuards hNpSmall hrt henv hops hdecl hns hDeclAt hPost)

/-- **Headroom-7 Direct Snap Bridge into `SF-E5-AddIndSnap`
(`sfIndPhase1CompiledBridge_of_core_sound_7`)**:
discharges `UnivAddIndSnapWpTop.SfIndPhase1CompiledBridge` from headroom-7
`SfIndCoreEntryFaithful InBound7` via `inductWFB_inBound7_to_inBound8`! -/
theorem sfIndPhase1CompiledBridge_of_core_sound_7 {budSub : VBudget}
    {Γext Γalg : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} {den : LkHeapDen}
    {NestedStateFor : BitVec 64 → Mem 64 → Prop}
    {OwnedDeclFor : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {IndStateFor : BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr pW pI pC pS pT pD : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hNpSmall : np ≤ lkMaxSmallNat)
    (hCbs : UnivAddIndSnapWpTop.SfInd6CbSoundOps Ψ ro Γalg pW pI pC pS pT pD)
    (hWrap : LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 Γext Ψ ro) den
      (SfIndDeclAt rt lps np tys) NestedStateFor OwnedDeclFor
      rt pool envPtr declPtr opsPtr lkenv tys)
    (hEntry : SfIndCoreEntryFaithful InBound7 budSub Γext Ψ ro den
      (SfIndDeclAt rt lps np tys) OwnedDeclFor IndStateFor
      env lkenv rt pool envPtr opsPtr lps np tys) :
    UnivAddIndSnapWpTop.SfIndPhase1CompiledBridge budSub Γext Ψ ro Γalg den env lkenv
      rt pool envPtr declPtr opsPtr pW pI pC pS pT pD lps np tys where
  cbs := hCbs
  core_phase1_sound := fun _ {_ _} hrt henv hops hdecl hns hDen hDeclAt hNonNest hHook hPost =>
    lkAddDeclIndFullEnv_post_mono Γext Ψ ro "lk_env_add_inductive"
      [i64, i64, i64, i64, i64] [i32]
      (lkAddDeclIndFullEnv_env_add_inductive_phase1_sound_gen hWrap hEntry
        hDen hDeclAt hNonNest hHook
        (lkAddDeclIndFullEnv_enter_from_postGuards hNpSmall hrt henv hops hdecl hns hDeclAt hPost))
      (fun ⟨rc, ⟨⟩⟩ m' ⟨hq, hok⟩ => ⟨hq, fun hrc => by
        obtain ⟨lkenv', vd, okInd, hD', hAdd, hDom, hWfb7, hSh⟩ := hok hrc
        exact ⟨lkenv', vd, okInd, hD', hAdd, hDom, inductWFB_inBound7_to_inBound8 hWfb7, hSh⟩⟩)

/-- **End-to-End Composition with `UnivAddIndSnapWpTop.sfAddIndSnap_induct_half_of_compiled`
(`sfAddIndSnap_induct_half_of_core_sound`)**:
snaps `sfIndPhase1CompiledBridge_of_core_sound` directly into `SF-E5-AddIndSnap`'s master
`.inductDecl` half theorem over `sfOpsLkHeapDenFramedH` + `SfIndScratchFrameH`, simultaneously
producing populated-cache freeing-safe `LkIndHeapExtFaithful`, framed `AddIndFaithfulB`, and
compiled `lk_env_add_decl.body` `DeclAddOutcomeCastB`! -/
theorem sfAddIndSnap_induct_half_of_core_sound {rt : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {Γext Γalg : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {addrs : LkTcCallbackAddrs}
    {env : Spec.VEnv} {lkenv : LkEnv} {H H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    {pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {okVal : List Nat → Prop} {m : Mem 64} {Q : Post [i32]}
    (hNpSmall : np ≤ lkMaxSmallNat)
    (hKeptIn : ∀ bp ∈ kept, bp.2 = opsPtr ∨ ∀ mE, ExtFrame mE → bp.2 ∈ mE)
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hal : EnvFreshAligned lkenv env)
    (hpol : Std3DeclPolicy env lkenv (.inductDecl lps np tys isU))
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal (.inductDecl lps np tys isU))
    (htc : TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal
      (sfOpsLkHeapDenFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
        (SfScratchOwned (sfScratchOwn rt) kept) env lkenv lps)
      addrs (Ψ ro) lkenv envPtr)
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
          (UnivAddIndSnapWpTop.lkAddDeclIndFull_addIndSpec Γext Ψ ro))
        (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) m0 Q0 (fun _ _ _ _ => False))
    (hCoreBridge : ∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      let denIndH := sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
        (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad rt pool envPtr stRaw ctxRaw
          opsRaw pW pI pC pS pT pD H ⋆ ExtFrame)
        (fun H mx => sfTcStateLivePrivOwn rt H stRaw mx ∧
          SfScratchOwned (sfScratchOwn rt)
            ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept) mx)
        env lkenv lps
      UnivAddIndSnapWpTop.SfInd6CbSoundOps Ψ ro Γalg pW pI pC pS pT pD ∧
      ∃ (NestedStateFor : BitVec 64 → Mem 64 → Prop)
        (OwnedDeclFor : BitVec 64 → BitVec 64 → Mem 64 → Prop)
        (IndStateFor : BitVec 64 → Mem 64 → Prop),
        LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 Γext Ψ ro) denIndH
          (SfIndDeclAt rt lps np tys) NestedStateFor OwnedDeclFor
          rt pool envPtr declPtr opsRaw lkenv tys ∧
        SfIndCoreEntryFaithful (fun k => k ≤ 8) budSub Γext Ψ ro denIndH
          (SfIndDeclAt rt lps np tys) OwnedDeclFor IndStateFor
          env lkenv rt pool envPtr opsRaw lps np tys)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    LkIndHeapExtFaithful rt Ψ ro addrs
      c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec sfTcStateDestroyGenSpec
      (UnivAddIndSnapWpTop.lkAddDeclIndFull_addIndSpec Γext Ψ ro)
      sfScratchPad (sfScratchOwn rt) sfTcStateLiveMemH (sfTcStateLivePrivOwn rt)
      pool envPtr declPtr opsPtr ∧
    (∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      AddIndFaithfulB budSub (UnivAddIndSnapWpTop.lkAddDeclIndFull_addIndSpec Γext Ψ ro)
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
            DeclAddOutcomeCastB budSub bud lkenv env oc (.inductDecl lps np tys isU)
              budSub' bud' lkenv' env' oc'))
      (fun _ _ _ _ => False) :=
  UnivAddIndSnapWpTop.sfAddIndSnap_induct_half_of_compiled hΨm hcs hKeptIn htr hal hpol hLvlB htc
    hinv hEnv hdecl hdecl0 hRootDecl hNonNest hHook hPsiAddInd
    (fun stRaw ctxRaw opsRaw pW pI pC pS pT pD hRo => by
      obtain ⟨hCbs, _, _, _, hWrap, hEntry⟩ :=
        hCoreBridge stRaw ctxRaw opsRaw pW pI pC pS pT pD hRo
      exact sfIndPhase1CompiledBridge_of_core_sound hNpSmall hCbs hWrap hEntry)
    hPre

end

/-! ## 6. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 lkPhase1PostGuardsSpec_core_phase1_sound
#assert_std3 lkAddDeclIndFullEnv_env_add_inductive_phase1_sound_gen
#assert_std3 lkAddDeclIndFullEnv_env_add_inductive_addIndFaithfulB
#assert_std3 lkAddDeclIndFullEnv_env_add_inductive_addIndFaithfulB_of_7
#assert_std3 lkAddDeclIndFullEnv_indNestedSpecRefinesB
#assert_std3 lk_env_add_inductive_core_phase1_sound_castB
#assert_std3 lk_env_add_inductive_core_phase1_sound_castB7
#assert_std3 SfSnapTcIndHyp
#assert_std3 sfSnapTcIndHyp_to_addIndFaithfulB
#assert_std3 sfSnapTcIndHyp_to_addDeclPayloadCastB
#assert_std3 lk_env_add_decl_induct_core_phase1_sound_castB
#assert_std3 sfIndPhase1CompiledBridge_of_core_sound
#assert_std3 sfIndPhase1CompiledBridge_of_core_sound_7
#assert_std3 sfAddIndSnap_induct_half_of_core_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundTop
