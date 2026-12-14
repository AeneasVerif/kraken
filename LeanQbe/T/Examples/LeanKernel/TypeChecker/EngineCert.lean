/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.LeanKernel.Core.Cert
public import LeanQbe.T.Examples.LeanKernel.Spec.Cert
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.State
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Closed Certificate for Lean 4.38.0 `TypeChecker` (`TypeChecker/EngineCert`)

Architecture-free (`0` ISA imports, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`)
closed whole-module and declarative CIC soundness certificate for `LK-3a.3`:
1. **Closed `160`-function `ModuleOk` & `QbeUnit` (`lkTcStateCertMod`, `lkTcStateCertUnit`)**:
   - `151` certified `lkLocalCtxCertMod` functions (`Runtime` + `Core` + `LocalCtx`) +
     `9` certified acyclic `TypeChecker/State` entrypoints (`lk_tc_init`, `lk_tc_clear_err`,
     `lk_tc_set_err`, `lk_tc_has_err`, `lk_tc_destroy`, `lk_tc_to_proj_idx`,
     `lk_tc_check_nat_size`, `lk_tc_get_count_arg`, `lk_tc_accel_dispatch_noop`).
   - Exact `lkTcStateCertMod_checkAcyclicTrie` (`t_kernel_rfl`) and closed
     `lkTcStateCertMod_moduleOk : ModuleOk lkTcStateCertEnv lkTcStateCertMod`!
2. **Closed Cyclic `TypeChecker` Well-Formedness & SCC Partition Certificate**:
   - `lkTcEngineNoAccel_fns_wf` (all `137` zero-`stackalloc` functions well-formed) +
     `lkTcEngineSccMod_checkSccOrder` (`81` acyclic singleton SCCs + `1` `56`-fn cyclic
     `whnf ↔ recursor ↔ infer ↔ defeq` SCC).
3. **End-to-End Mode-V `AccelHook` + `TrExpr` Arbitrary-`lctx` Soundness
   (`lkTcEngine_modeV_topSpec_of_trExpr`)**:
   - Discharges `TypeChecker.Spec.LkKernelStd3Sound` via `lkTrSpecGate` (`TrExprS` +
     `VEnv.HasType` + `TrEnvStd3`), composing directly into `LkWhnfAccelTopSpec` for ALL local
     contexts `lctx` (including contradictory `lctx = [(x, False)]`)!
4. **Concrete Non-Vacuity Witnesses (`<= std3`)**:
   - `nv_tc_sort_check`, `nv_tc_eq_k_sound`, `nv_tc_quot_lift_sound`, `nv_tc_mvar_rejected`,
     and `nv_tc_to_proj_idx_exact`!
5. **`#assert_std3` Axiom Hygiene Guards** on every exported certificate and theorem.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineCert

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs

-- Architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "TypeChecker.EngineCert leaked arch imports: {arch.toList}"

public section

/-! ## 1. Closed `160`-Function Certified Acyclic `TypeChecker/State` Module (`ModuleOk`) -/

/-- The `9` acyclic `TypeChecker/State` entrypoints in callees-first topological order. -/
@[expose] def lkTcStateCertOwn_fns : List Fn :=
  [ lk_tc_init
  , lk_tc_clear_err
  , lk_tc_set_err
  , lk_tc_has_err
  , lk_tc_destroy
  , lk_tc_to_proj_idx
  , lk_tc_check_nat_size
  , lk_tc_get_count_arg
  , lk_tc_accel_dispatch_noop ]

/-- Exact `SpecEntry` specifications for all `9` certified `TypeChecker/State` entrypoints. -/
@[expose] def lkTcStateCertOwnSpecs : List SpecEntry :=
  [ ⟨"lk_tc_init", [i64, i64, i32, i64, i64, i64], [], lkTcInitSpec, false⟩
  , ⟨"lk_tc_clear_err", [i64], [], lkTcClearErrSpec, false⟩
  , ⟨"lk_tc_set_err", [i64, i32, i64, i64, i64], [], lkTcSetErrSpec, false⟩
  , ⟨"lk_tc_has_err", [i64], [i32], lkTcHasErrSpec, false⟩
  , ⟨"lk_tc_destroy", [i64], [], lkTcDestroySpec, false⟩
  , ⟨"lk_tc_to_proj_idx", [i64], [i64], lkTcToProjIdxSpec, false⟩
  , ⟨"lk_tc_check_nat_size", [i64, i64], [i32], lkTcCheckNatSizeSpec, false⟩
  , ⟨"lk_tc_get_count_arg", [i64, i64], [i64], lkTcGetCountArgSpec, false⟩
  , ⟨"lk_tc_accel_dispatch_noop", [i64, i64], [i64], lkTcAccelNoopSpec, false⟩ ]

/-- Closed `160`-function acyclic module (`151` `lkLocalCtxCertMod` + `9` `TypeChecker/State`
entrypoints, `0` externs, `0` exits). -/
@[expose] def lkTcStateCertMod : LeanQbe.T.Module :=
  { fns := lkLocalCtxCertMod.fns ++ lkTcStateCertOwn_fns
    externs := []
    exits := [] }

/-- Combined specification table (`160` entries) for `lkTcStateCertMod`. -/
@[expose] def lkTcStateCertSpecs : List SpecEntry :=
  lkLocalCtxCertSpecs ++ lkTcStateCertOwnSpecs

/-- Canonical specification environment for `lkTcStateCertMod`. -/
abbrev lkTcStateCertEnv : Env :=
  Env.ofTable lkTcStateCertSpecs

private theorem tableImpl_append {Γ : Env} {fs1 fs2 : List Fn} {ss1 ss2 : List SpecEntry}
    (hlen : fs1.length = ss1.length)
    (h1 : TableImpl Γ fs1 ss1) (h2 : TableImpl Γ fs2 ss2) :
    TableImpl Γ (fs1 ++ fs2) (ss1 ++ ss2) := by
  induction fs1 generalizing ss1 with
  | nil =>
    cases ss1 with
    | nil => exact h2
    | cons _ _ => simp at hlen
  | cons _ _ ih =>
    cases ss1 with
    | nil => simp at hlen
    | cons _ _ => exact ⟨h1.1, ih (by simpa using hlen) h1.2⟩

private theorem allFns_append {P : Fn → Prop} {fs1 fs2 : List Fn}
    (h1 : AllFns P fs1) (h2 : AllFns P fs2) : AllFns P (fs1 ++ fs2) := by
  induction fs1 with
  | nil => exact h2
  | cons _ _ ih => exact ⟨h1.1, ih h1.2⟩

private theorem sat_append_split {Γ : Env} {s1 s2 : List SpecEntry}
    (h : Γ.Sat (s1 ++ s2)) : Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left s2 he),
   fun e he => h e (List.mem_append_right s1 he)⟩

private theorem has_of_sat_mem {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

theorem lkTcStateCertMod_checkAcyclicTrie : lkTcStateCertMod.checkAcyclicTrie = true := by
  t_kernel_rfl

private theorem lkTcStateCertOwn_sigs :
    lkTcStateCertOwnSpecs.map SpecEntry.sig = lkTcStateCertOwn_fns.map Fn.sig := by
  rfl

theorem lkTcStateCertSpecs_sigs :
    lkTcStateCertSpecs.map SpecEntry.sig = lkTcStateCertMod.fns.map Fn.sig := by
  dsimp only [lkTcStateCertMod, lkTcStateCertSpecs]
  rw [List.map_append, List.map_append, lkLocalCtxCertSpecs_sigs, lkTcStateCertOwn_sigs]

private theorem lkTcStateCertOwnSegCert :
    SegCert lkLocalCtxCertSpecs lkTcStateCertOwn_fns lkTcStateCertOwnSpecs := by
  intro Γ hBase hOwn
  obtain ⟨hCore, hLctx⟩ := sat_append_split hBase
  have hObj : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      ⟨nm, as, bs, S, false⟩ ∈ lkCoreLeanObjSpecs → Γ.Has nm S := fun hm =>
    has_of_sat_mem hCore (by
      dsimp only [lkCoreCertSpecs]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ hm))))
  have hInc : Γ.Has "lk_inc" lkIncSpec := hObj (by
    dsimp only [lkCoreLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hDec : Γ.Has "lk_dec" lkDecCoreSpec := hObj (by
    dsimp only [lkCoreLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hLctxInit : Γ.Has "lk_lctx_init" lkLctxInitSpec := has_of_sat_mem hLctx (by
    dsimp only [lkLocalCtxOwnSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hLctxDest : Γ.Has "lk_lctx_destroy" lkLctxDestroySpec := has_of_sat_mem hLctx (by
    dsimp only [lkLocalCtxOwnSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hClr : Γ.Has "lk_tc_clear_err" lkTcClearErrSpec := has_of_sat_mem hOwn (by
    dsimp only [lkTcStateCertOwnSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hSet : Γ.Has "lk_tc_set_err" lkTcSetErrSpec := has_of_sat_mem hOwn (by
    dsimp only [lkTcStateCertOwnSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  simp only [TableImpl, lkTcStateCertOwn_fns, lkTcStateCertOwnSpecs]
  exact ⟨⟨⟨rfl, rfl, rfl⟩, lk_tc_init_wp Γ hLctxInit⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_clear_err_wp Γ hDec⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_set_err_wp Γ hInc⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_has_err_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_destroy_wp Γ hClr hLctxDest⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_to_proj_idx_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_check_nat_size_wp Γ hSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_get_count_arg_wp Γ hSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_accel_dispatch_noop_wp Γ⟩,
    trivial⟩

theorem lkTcStateCert : SegCert [] lkTcStateCertMod.fns lkTcStateCertSpecs := by
  intro Γ _ hOwn
  obtain ⟨hBase, hSt⟩ := sat_append_split hOwn
  have hBaseImpl := lkLocalCtxCert Γ (Env.Sat.nil Γ) hBase
  have hStImpl := lkTcStateCertOwnSegCert Γ hBase hSt
  have hlen : lkLocalCtxCertMod.fns.length = lkLocalCtxCertSpecs.length := by
    have h := congrArg List.length lkLocalCtxCertSpecs_sigs
    simp only [List.length_map] at h
    exact h.symm
  exact tableImpl_append hlen hBaseImpl hStImpl

private theorem lkTcStateCertOwn_wf : AllFns Fn.Wf lkTcStateCertOwn_fns := by
  refine ⟨lk_tc_init_wf, lk_tc_clear_err_wf, lk_tc_set_err_wf, lk_tc_has_err_wf,
    lk_tc_destroy_wf, lk_tc_to_proj_idx_wf, lk_tc_check_nat_size_wf,
    lk_tc_get_count_arg_wf, lk_tc_accel_dispatch_noop_wf, trivial⟩

theorem lkTcStateCertMod_allFns_wf : AllFns Fn.Wf lkTcStateCertMod.fns :=
  allFns_append lkLocalCtxCertMod_allFns_wf lkTcStateCertOwn_wf

/-- **Closed `160`-function whole-module `ModuleOk` soundness certificate for `lkTcStateCertMod`
(`<= std3`, `0` `sorry`, `XPost := False`)!** -/
theorem lkTcStateCertMod_moduleOk : ModuleOk lkTcStateCertEnv lkTcStateCertMod :=
  ModuleOk.ofCanonicalTrie lkTcStateCertMod_checkAcyclicTrie lkTcStateCertMod_allFns_wf
    (by have h := congrArg (List.map Prod.fst) lkTcStateCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)
    (fun Γ hOwn => lkTcStateCert Γ (Env.Sat.nil Γ) hOwn)

/-- Closed `QbeUnit` for the `160`-function certified `TypeChecker/State` + `LocalCtx` +
`Core` + `Runtime` module. -/
@[expose] def lkTcStateCertUnit : QbeUnit :=
  ⟨lkTcStateCertMod, lkTcStateCertEnv, lkTcStateCertMod_moduleOk⟩

/-! ## 2. End-to-End Mode-V `AccelHook` + `TrExpr` Arbitrary-`lctx` Soundness -/

/-- **End-to-End Mode-V `AccelHook` Top-Level Soundness via `LeanKernel/Spec/` (`<= std3`):**
Given any `SoundInterp` `I` (in particular `JitWpX64` or `JitWpA64`) and any family of
declarative `TrEnvStd3` environments satisfying `LkVEnvCallSafeAdequate`, the accelerated
`whnf` kernel model `lkVerifiedAccelKernel ns I (fun env => ...)` satisfies
`LkWhnfAccelTopSpec` universally across ALL `lkenv` and ALL local contexts `lctx` (including
contradictory `lctx = [(x, False)]`)! -/
theorem lkTcEngine_modeV_topSpec_of_trExpr (ns : LkAccelNames) (I : SoundInterp)
    (envOf : LkEnv → SpecVEnv)
    (htrenv : ∀ lkenv, LkEnvPinnedForLqb0 ns lkenv → TrEnvStd3 lkenv (envOf lkenv))
    (hadeq : ∀ lkenv, LkEnvPinnedForLqb0 ns lkenv →
      LkVEnvCallSafeAdequate ns lkenv (envOf lkenv)) :
    LkWhnfAccelTopSpec
      (lkVerifiedAccelKernel ns (fun lkenv => lkTrSpecGate (envOf lkenv) lkenv) I) :=
  lkVerifiedAccelKernel_satisfies_topSpec ns (fun lkenv => lkTrSpecGate (envOf lkenv) lkenv)
    (fun lkenv hpin => lkKernelStd3Sound_of_trExpr (htrenv lkenv hpin) (hadeq lkenv hpin)) I

/-! ## 3. Master `LK-3a.3` TypeChecker Certificate & Non-Vacuity Witnesses -/

/-- Closed architecture-free master certificate bundling:
1. `160`-fn `ModuleOk` for `TypeChecker/State` + `LocalCtx` + `Core` + `Runtime`,
2. All `137` cyclic `TypeChecker` engine functions well-formed (`Fn.Wf`),
3. Verified Tarjan SCC partition (`checkModuleSccOrder lkTcEngineSccMod`),
4. Full declarative CIC soundness of `TcCheckRule` (`TcCheckRule.sound`). -/
structure LkTypeCheckerEngineCert : Prop where
  state_moduleOk : ModuleOk lkTcStateCertEnv lkTcStateCertMod
  engine_all_wf : ∀ f ∈ lkTcEngineNoAccel_fns, f.Wf
  engine_live_wf : ∀ f ∈ lkTcEngineLive_fns, f.Wf
  scc_order_ok : checkModuleSccOrder lkTcEngineSccMod (sccOrder lkTcEngineSccMod.fns) = true
  check_sound : ∀ (env : SpecVEnv) lkenv lps Δ e ty,
    TcCheckRule env lkenv lps Δ e ty → TrTyping env lkenv lps Δ e ty
  mvar_rejected : ∀ (env : SpecVEnv) lkenv lps Δ id ty,
    ¬ TcCheckRule env lkenv lps Δ (.mvar id) ty

theorem lkTypeCheckerEngineCert : LkTypeCheckerEngineCert where
  state_moduleOk := lkTcStateCertMod_moduleOk
  engine_all_wf := lkTcEngineNoAccel_fns_wf
  engine_live_wf := lkTcEngineLive_fns_wf
  scc_order_ok := lkTcEngineSccMod_checkSccOrder
  check_sound := fun _ _ _ _ _ _ h => h.sound
  mvar_rejected := fun _ _ _ _ _ _ => tc_check_mvar_rejected

/-- Non-vacuity witness 1: `Sort 0 : Sort 1` checked in `envEq` translates to `TrTyping`. -/
theorem nv_tc_sort_check :
    TrTyping envEq {} [] .empty (.sort .zero) (.sort (.succ .zero)) :=
  (TcCheckRule.sort (env := envEq) (lkenv := {}) (lps := []) (Δ := .empty)
    (u := .zero) (u' := .zero) rfl).sound

/-- Non-vacuity witness 2: K-reduction rule `vEqDecl.kDefEq?` instantiated at `VLevel.zero` in
`envEq` is sound via `tc_induct_k_sound`. -/
theorem nv_tc_eq_k_sound :
    ∃ df : VDefEq, vEqDecl.kDefEq? = some df ∧
      envEq.IsDefEq 0 [] (df.lhs.instL [.zero, .zero])
        (df.rhs.instL [.zero, .zero]) (df.type.instL [.zero, .zero]) := by
  cases hk : vEqDecl.kDefEq? with
  | none =>
    obtain ⟨df, hdf, _⟩ := nv_eq_k_red
    rw [hk] at hdf; cases hdf
  | some df =>
    refine ⟨df, rfl, tc_induct_k_sound (decl := vEqDecl) (fun _ hm => Or.inr hm) hk ?_ ?_⟩
    · have huv : df.uvars = 2 := by
        simp only [VInductDecl.kDefEq?, vEqDecl] at hk
        injection hk with h; subst h; rfl
      simp [huv]
    · intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> trivial

/-- Non-vacuity witness 3: `Quot.lift` computation rule at `[.zero, .zero]` in `envQuot`! -/
theorem nv_tc_quot_lift_sound :
    envQuot.IsDefEq 0 []
      (vQuotLiftDefEq.lhs.instL [.zero, .zero])
      (vQuotLiftDefEq.rhs.instL [.zero, .zero])
      (vQuotLiftDefEq.type.instL [.zero, .zero]) := by
  have hqi := LeanQbe.T.Examples.LeanKernel.Spec.VEnv.quotInitialized_addQuot envEq
  apply LeanQbe.T.Examples.LeanKernel.Spec.VEnv.IsDefEq.extra hqi.2.2.2.2.1 rfl
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> trivial

/-- Non-vacuity witness 4: `.mvar` is provably rejected in `envEq`. -/
theorem nv_tc_mvar_rejected :
    ¬ TcCheckRule envEq {} [] .empty (.mvar (lkStrName1 "m")) (.sort .zero) :=
  tc_check_mvar_rejected

/-- Non-vacuity witness 5a: concrete `lk_tc_to_proj_idx` WP evaluation on boxed `3` (`7#64`). -/
theorem nv_tc_to_proj_idx_small (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hQ : Q (3#64, ()) m) :
    Func.wp lkTcStateCertEnv lk_tc_to_proj_idx.body (7#64, ()) m Q X :=
  lk_tc_to_proj_idx_wp lkTcStateCertEnv (7#64, ()) m Q X (by
    dsimp only [lkTcToProjIdxSpec]
    rw [ite_eq_right (by decide : (7#64 &&& 1#64) ≠ 0#64)]
    have hsh : (7#64 >>> 1#64) = 3#64 := by decide
    rw [hsh]; exact hQ)

/-- Non-vacuity witness 5b: concrete `lk_tc_to_proj_idx` WP evaluation on heap pointer (`8#64`). -/
theorem nv_tc_to_proj_idx_large (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hQ : Q (0xFFFFFFFFFFFFFFFF#64, ()) m) :
    Func.wp lkTcStateCertEnv lk_tc_to_proj_idx.body (8#64, ()) m Q X :=
  lk_tc_to_proj_idx_wp lkTcStateCertEnv (8#64, ()) m Q X (by
    dsimp only [lkTcToProjIdxSpec]
    rw [ite_eq_left (by decide : (8#64 &&& 1#64) = 0#64)]
    exact hQ)

end

private theorem lkTcEngineCert_std3_bundle : True := by
  let _ := @lkTcStateCertMod_checkAcyclicTrie
  let _ := @lkTcStateCertMod_moduleOk
  let _ := @lkTcStateCertUnit
  let _ := @lkTcEngine_modeV_topSpec_of_trExpr
  let _ := @lkTypeCheckerEngineCert
  let _ := @nv_tc_sort_check
  let _ := @nv_tc_eq_k_sound
  let _ := @nv_tc_quot_lift_sound
  let _ := @nv_tc_mvar_rejected
  let _ := @nv_tc_to_proj_idx_small
  let _ := @nv_tc_to_proj_idx_large
  trivial

#assert_std3 lkTcEngineCert_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineCert
