/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermClose
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Finite-Budget `SfL2BudgetApi` Lift for Total Memory-Safe TypeChecker
(`SingleFile/UnivTcBudgetStepMemSafeBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`, ZERO new open hypothesis
`structure`s) parametric bridge lifting `MR 80`'s `102`-fn cyclic `lkTcFullRecEnv` step-indexed
total memory-safety induction (`lkTcFullMemSafe_ind`) directly onto ANY `SfL2BudgetApi`!

## Main Results
1. **Verified Constants (`tcMemSafeDagConst`, `tcMemSafeL2ExtDepth`):**
   - `tcMemSafeDagConst M := 13 * (M + 2)` (giving `26` at `M = 0`): exact DAG-depth multiplier
     between `ScopedRecDepth` fuel decrements matching `kBudget M fl rk md`.
   - `tcMemSafeL2ExtDepth := 5`: exact Layer-2 acyclic helper depth (`lk_tc_unfold_definition` →
     `lk_sf_tc_unfold_app_spine` → `lk_tc_unfold_definition_core` → `lk_tc_sync_env` →
     `lk_tc_state_clear_caches` → Layer 1).
2. **`lkTcFullRecMod_fns_sub_lkSfTcEngineSccMod`:** exact `Fn`-level inclusion proving all `102`
   cyclic functions of `lkTcFullRecMod.fns` belong literally to `lkSfTcEngineSccMod.fns`.
3. **`lkTcFullRecEnv_le_semAt_of_budgetApi` & `lkTcFullRecEnv_le_semL2_of_budgetApi`:** strong
   induction on step index `j` embedding `lkTcFullRecEnv Γext j` directly into
   `semAt Γ₀ (kBase + j * stepCost)` and `semL2 Γ₀` via `api.hstep`, `api.hbmono`, `api.hsem`.
4. **`lkTcFullMemSafe_budgetApi` & `lkTcFullMemSafe_budgetApi_semAt`:** parametric lift of
   `lkTcFullMemSafe_ind` onto any `SfL2BudgetApi` delivering all `7` top-level TC entry points
   (`lk_tc_check`, `lk_tc_ensure_sort`, `lk_tc_is_prop`, `lk_tc_is_def_eq`, `lk_tc_whnf`,
   `lk_tc_infer`, `lk_tc_ensure_sort_core`) directly in `semL2 Γ₀` (and `semAt Γ₀ ...`) whenever
   `minFloor + tcMemSafeDagConst M * (fl + 1) * stepCost ≤ maxB` (for `dExt ≤ 5`).
5. **`tcMemSafeLower_map_env`:** covariant environment transport mapping `TcMemSafeLower ... Γ₁`
   onto `TcMemSafeLower ... Γ₂` given extern lifting off `"lk_tc_unfold_definition"` plus a
   target `"lk_tc_unfold_definition"` proof in `Γ₂`.
6. **Direct `cCall` WPs (`leanObjHdr_tag_det`, `lk_sf_tc_unfold_app_spine_cCall_wp`,
   `lk_sf_tc_unfold_definition_cCall_wp`):** `SpecMono`-free `Func.wp` theorems for SingleFile's
   Layer-2 `lk_sf_tc_unfold_app_spine` and `lk_sf_tc_unfold_definition`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeBase

open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase (LkLiveObjAtH)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine (lkTcEngineOwn_fns)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Recursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
  (EnvSub cCall cCall1 cGet cDec wp_cCall mRd32 t1 t2 t3)
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2 (lkTcCoreRecFns)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer (lkTcInferRemFns)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf (lkTcWhnfRemFns)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor (lkTcRecursorRemFns)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3 (lkTcDefEqExtFns)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (kBudget)
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermClose

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcBudgetStepMemSafeBase leaked arch imports: {arch.toList}"

local macro "mlistC" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem mem_l2_of_engineOwn {f : Fn} (hmem : f ∈ lkTcEngineOwn_fns)
    (h1 : (f.name != "lk_tc_set_err") = true)
    (h2 : (f.name == "lk_tc_unfold_definition") = false) :
    f ∈ lkSfTcEngineSccMod.fns := by
  refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hmem, h1⟩, ?_⟩)
  simp [h2]

private theorem list_all_mem_cons.{u} {α : Type u} {P : α → Prop} {x : α} {xs : List α}
    (hx : P x) (hxs : ∀ y ∈ xs, P y) : ∀ y ∈ x :: xs, P y := by
  intro y hy; rcases List.mem_cons.mp hy with rfl | h; exact hx; exact hxs y h

private theorem mem_rec_fn {f : Fn}
    (h : f ∈ lkTcRecursorSrc_fns := by dsimp only [lkTcRecursorSrc_fns]; mlistC)
    (h1 : (f.name != "lk_tc_set_err") = true := by rfl)
    (h2 : (f.name == "lk_tc_unfold_definition") = false := by rfl) :
    f ∈ lkSfTcEngineSccMod.fns :=
  mem_l2_of_engineOwn
    (by simp only [lkTcEngineOwn_fns, List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr (by dsimp only [lkTcRecursor_fns]; exact h)))))
    h1 h2

private theorem mem_whnf_fn {f : Fn}
    (h : f ∈ lkTcWhnfSrc_fns := by dsimp only [lkTcWhnfSrc_fns]; mlistC)
    (h1 : (f.name != "lk_tc_set_err") = true := by rfl)
    (h2 : (f.name == "lk_tc_unfold_definition") = false := by rfl) :
    f ∈ lkSfTcEngineSccMod.fns :=
  mem_l2_of_engineOwn
    (by simp only [lkTcEngineOwn_fns, List.mem_append]
        exact Or.inl (Or.inl (Or.inr (by dsimp only [lkTcWhnf_fns]; exact h))))
    h1 h2

private theorem mem_infer_fn {f : Fn}
    (h : f ∈ lkTcInferSrc_fns := by dsimp only [lkTcInferSrc_fns]; mlistC)
    (h1 : (f.name != "lk_tc_set_err") = true := by rfl)
    (h2 : (f.name == "lk_tc_unfold_definition") = false := by rfl) :
    f ∈ lkSfTcEngineSccMod.fns :=
  mem_l2_of_engineOwn
    (by simp only [lkTcEngineOwn_fns, List.mem_append]
        exact Or.inl (Or.inr (by dsimp only [lkTcInfer_fns]; exact h)))
    h1 h2

private theorem mem_defEq_fn {f : Fn}
    (h : f ∈ lkTcDefEqSrc_fns := by dsimp only [lkTcDefEqSrc_fns]; mlistC)
    (h1 : (f.name != "lk_tc_set_err") = true := by rfl)
    (h2 : (f.name == "lk_tc_unfold_definition") = false := by rfl) :
    f ∈ lkSfTcEngineSccMod.fns :=
  mem_l2_of_engineOwn
    (by simp only [lkTcEngineOwn_fns, List.mem_append]
        exact Or.inr (by dsimp only [lkTcDefEq_fns]; exact h))
    h1 h2

public section

/-! ## 1. Verified DAG-Depth Constants & Module Inclusion -/

/-- Exact verified DAG-depth multiplier between `ScopedRecDepth` fuel decrements in `MR 80`'s
`kBudget M fl rk md = fl * (13 * (M + 2)) + rk * (M + 2) + md + 1` (equals `26` at `M = 0`). -/
@[expose] def tcMemSafeDagConst (M : Nat) : Nat :=
  13 * (M + 2)

/-- Exact verified Layer-2 acyclic helper call depth for all `23` externs of `lkTcFullRecMod`
implemented inside `lkSfTcEngineSccMod.fns` (`lk_tc_unfold_definition` →
`lk_sf_tc_unfold_app_spine` → `lk_tc_unfold_definition_core` → `lk_tc_sync_env` →
`lk_tc_state_clear_caches` → Layer 1). -/
@[expose] def tcMemSafeL2ExtDepth : Nat :=
  5

/-- Every top-7 TC entry rank (`rk ≤ 6`, `md = 0`) plus `dExt ≤ 5` Layer-2 helper steps fits
strictly within `tcMemSafeDagConst M * (fl + 1)` for EVERY `M : Nat` (including `M = 0`). -/
theorem kBudget_add_dExt_le_dagConst {M fl rk dExt : Nat} (hrk : rk ≤ 6)
    (hd : dExt ≤ tcMemSafeL2ExtDepth) :
    kBudget M fl rk 0 + dExt ≤ tcMemSafeDagConst M * (fl + 1) := by
  unfold kBudget tcMemSafeDagConst tcMemSafeL2ExtDepth at *
  have h1 : rk * (M + 2) ≤ 6 * (M + 2) := Nat.mul_le_mul_right (M + 2) hrk
  have h2 : 13 * (M + 2) * (fl + 1) = fl * (13 * (M + 2)) + 13 * (M + 2) := by
    rw [Nat.mul_succ, Nat.mul_comm fl (13 * (M + 2))]
  omega

/-- Every rank (`rk ≤ 11`, `md ≤ M`) in `TcMemSafeAt` fits within
`tcMemSafeDagConst M * (fl + 1)` for EVERY `M : Nat`. -/
theorem kBudget_le_dagConst {M fl rk md : Nat} (hrk : rk ≤ 11) (hmd : md ≤ M) :
    kBudget M fl rk md ≤ tcMemSafeDagConst M * (fl + 1) := by
  unfold kBudget tcMemSafeDagConst
  have h1 : rk * (M + 2) ≤ 11 * (M + 2) := Nat.mul_le_mul_right (M + 2) hrk
  have h2 : 13 * (M + 2) * (fl + 1) = fl * (13 * (M + 2)) + 13 * (M + 2) := by
    rw [Nat.mul_succ, Nat.mul_comm fl (13 * (M + 2))]
  omega

/-- Exact `Fn`-level inclusion: ALL `102/102` cyclic functions of `lkTcFullRecMod.fns` are literal
members of Layer-2 `lkSfTcEngineSccMod.fns`. -/
theorem lkTcFullRecMod_fns_sub_lkSfTcEngineSccMod :
    ∀ f ∈ lkTcFullRecMod.fns, f ∈ lkSfTcEngineSccMod.fns := by
  let c := @list_all_mem_cons Fn (fun f => f ∈ lkSfTcEngineSccMod.fns)
  have hCore : ∀ f ∈ lkTcCoreRecFns, f ∈ lkSfTcEngineSccMod.fns := by
    dsimp only [lkTcCoreRecFns]
    exact c mem_whnf_fn <| c mem_whnf_fn <| c mem_whnf_fn <| c mem_whnf_fn <|
      c mem_whnf_fn <| c mem_whnf_fn <| c mem_whnf_fn <| c mem_whnf_fn <|
      c mem_whnf_fn <| c mem_whnf_fn <|
      c mem_whnf_fn <| c mem_whnf_fn <| c mem_whnf_fn <| c mem_whnf_fn <|
      c mem_whnf_fn <| c mem_whnf_fn <| c mem_whnf_fn <| c mem_whnf_fn <|
      c mem_whnf_fn <| c mem_whnf_fn <|
      c mem_infer_fn <| c mem_infer_fn <| c mem_infer_fn <| c mem_infer_fn <|
      c mem_infer_fn <| c mem_infer_fn <|
      c mem_infer_fn <| c mem_infer_fn <| c mem_infer_fn <| c mem_infer_fn <|
      c mem_infer_fn <| c mem_infer_fn <|
      c mem_rec_fn <| c mem_rec_fn <| c mem_rec_fn <|
      c mem_rec_fn <| c mem_rec_fn <| c mem_rec_fn <|
      c mem_defEq_fn <| c mem_defEq_fn <| c mem_defEq_fn <|
      c mem_defEq_fn <| c mem_defEq_fn <| c mem_defEq_fn <| c mem_defEq_fn <| c mem_defEq_fn <|
      c mem_defEq_fn <| c mem_defEq_fn <| c mem_defEq_fn <|
      c mem_defEq_fn <| c mem_defEq_fn <| c mem_defEq_fn <| c mem_defEq_fn <| c mem_defEq_fn <|
      fun _ h => False.elim (List.not_mem_nil h)
  have hInf : ∀ f ∈ lkTcInferRemFns, f ∈ lkSfTcEngineSccMod.fns := by
    dsimp only [lkTcInferRemFns]
    exact c mem_infer_fn <| c mem_infer_fn <| c mem_infer_fn <| c mem_infer_fn <|
      c mem_infer_fn <| c mem_infer_fn <| c mem_infer_fn <| c mem_infer_fn <|
      c mem_infer_fn <| c mem_infer_fn <| fun _ h => False.elim (List.not_mem_nil h)
  have hWhnf : ∀ f ∈ lkTcWhnfRemFns, f ∈ lkSfTcEngineSccMod.fns := by
    dsimp only [lkTcWhnfRemFns]
    exact c mem_whnf_fn <| c mem_whnf_fn <| c mem_whnf_fn <| c mem_whnf_fn <|
      c mem_whnf_fn <| c mem_whnf_fn <| c mem_whnf_fn <| c mem_whnf_fn <|
      c mem_whnf_fn <| c mem_whnf_fn <| fun _ h => False.elim (List.not_mem_nil h)
  have hRec : ∀ f ∈ lkTcRecursorRemFns, f ∈ lkSfTcEngineSccMod.fns := by
    dsimp only [lkTcRecursorRemFns]
    exact c mem_rec_fn <| c mem_rec_fn <| c mem_rec_fn <| c mem_rec_fn <|
      c mem_rec_fn <| c mem_rec_fn <| c mem_rec_fn <| c mem_rec_fn <|
      fun _ h => False.elim (List.not_mem_nil h)
  have hDef : ∀ f ∈ lkTcDefEqExtFns, f ∈ lkSfTcEngineSccMod.fns := by
    dsimp only [lkTcDefEqExtFns]
    exact c mem_defEq_fn <| c mem_defEq_fn <| c mem_defEq_fn <| c mem_defEq_fn <|
      c mem_defEq_fn <| c mem_defEq_fn <| c mem_defEq_fn <| c mem_defEq_fn <|
      c mem_defEq_fn <| c mem_defEq_fn <| c mem_defEq_fn <| c mem_defEq_fn <|
      c mem_defEq_fn <| c mem_defEq_fn <| c mem_defEq_fn <| c mem_defEq_fn <|
      c mem_defEq_fn <| c mem_defEq_fn <| c mem_defEq_fn <| c mem_defEq_fn <|
      fun _ h => False.elim (List.not_mem_nil h)
  intro f hf
  dsimp only [lkTcFullRecMod, lkTcFullRecFns] at hf
  simp only [List.mem_append] at hf
  rcases hf with (((h1 | h2) | h3) | h4) | h5
  · exact hCore f h1
  · exact hInf f h2
  · exact hWhnf f h3
  · exact hRec f h4
  · exact hDef f h5

/-! ## 2. Step-Indexed `SfL2BudgetApi` Lifting (`lkTcFullRecEnv` → `semAt` → `semL2`) -/

/-- **Finite-Budget Step-Index Embedding (`lkTcFullRecEnv_le_semAt_of_budgetApi`):**
for any `SfL2BudgetApi` over `L2Mod` containing `lkTcFullRecMod.fns`, base budget
`minFloor ≤ kBase`, and extern lift `Γext → semAt Γ₀ k` for `kBase ≤ k ≤ maxB`, every `j`-step
derivation in `lkTcFullRecEnv Γext j` embeds directly into `semAt Γ₀ (kBase + j * stepCost)`
whenever `kBase + j * stepCost ≤ maxB`. -/
theorem lkTcFullRecEnv_le_semAt_of_budgetApi
    {semL2 : Env → Env} {L2Mod : Module} {extSigs : List SigEntry}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 L2Mod extSigs stepCost minFloor maxB semAt)
    (hFnsSub : ∀ f ∈ lkTcFullRecMod.fns, f ∈ L2Mod.fns)
    {Γext Γ₀ : Env} {kBase : Nat} (hkBase : minFloor ≤ kBase)
    (hExtLift : ∀ (k : Nat), kBase ≤ k → k ≤ maxB →
      ∀ ex ∈ lkTcFullRecMod.externs, ∀ xs m Q X,
        Γext ex.name ex.as ex.rs xs m Q X → semAt Γ₀ k ex.name ex.as ex.rs xs m Q X) :
    ∀ (j : Nat), kBase + j * stepCost ≤ maxB →
      ∀ fn ∈ lkTcFullRecMod.fns, ∀ xs m Q X,
        lkTcFullRecEnv Γext j fn.name fn.as fn.rs xs m Q X →
        semAt Γ₀ (kBase + j * stepCost) fn.name fn.as fn.rs xs m Q X := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hle fn hfn xs m Q X hspec
    cases j with
    | zero => exact False.elim hspec
    | succ n =>
      have hnb : kBase + n * stepCost ≤ maxB := by
        have hstep : n * stepCost ≤ (n + 1) * stepCost := by rw [Nat.succ_mul]; omega
        omega
      have hs : EnvSub (lkTcFullStepPrev Γext n) (semAt Γ₀ (kBase + n * stepCost)) := by
        rintro f as bs xs' m' Q' X' (⟨hsig, hbel⟩ | ⟨hsig, hge⟩)
        · obtain ⟨g, hgmem, hgeq⟩ := List.mem_map.mp hsig
          cases hgeq
          obtain ⟨j', hj'lt, hj'⟩ := (lkTcFullRecBelow_iff Γext (n + 1) _ _ _ _ _ _ _).mp hbel
          have hj'le : j' ≤ n := Nat.lt_succ_iff.mp hj'lt
          have hmul : j' * stepCost ≤ n * stepCost := Nat.mul_le_mul_right stepCost hj'le
          exact api.hbmono Γ₀ (kBase + j' * stepCost) (kBase + n * stepCost)
            (Nat.add_le_add_left hmul kBase) g.name g.as g.rs xs' m' Q' X'
            (ih j' hj'lt (by omega) g hgmem xs' m' Q' X' hj')
        · obtain ⟨ex, hexm, heeq⟩ := List.mem_map.mp hsig
          cases heeq
          exact hExtLift (kBase + n * stepCost) (Nat.le_add_right _ _) hnb ex hexm xs' m' Q' X' hge
      have hwp : Func.wp (semAt Γ₀ (kBase + n * stepCost)) fn.body xs m Q X :=
        lkTcFullRecMod_step_wp _ (lkTcFullStepPrev Γext n) hs fn hfn xs m Q X hspec
      have hsub : kBase + (n + 1) * stepCost - stepCost = kBase + n * stepCost := by
        rw [Nat.succ_mul]; omega
      exact api.hstep Γ₀ (kBase + (n + 1) * stepCost) fn (hFnsSub fn hfn)
        (Nat.le_trans hkBase (Nat.le_add_right _ _))
        (by rw [Nat.succ_mul]; omega) hle xs m Q X (hsub ▸ hwp)

/-- Lift any `j`-step `lkTcFullRecEnv Γext j` derivation directly into compiled Layer-2 `semL2 Γ₀`
via `lkTcFullRecEnv_le_semAt_of_budgetApi`, `api.hbmono`, and `api.hsem`. -/
theorem lkTcFullRecEnv_le_semL2_of_budgetApi
    {semL2 : Env → Env} {L2Mod : Module} {extSigs : List SigEntry}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 L2Mod extSigs stepCost minFloor maxB semAt)
    (hFnsSub : ∀ f ∈ lkTcFullRecMod.fns, f ∈ L2Mod.fns)
    {Γext Γ₀ : Env} {kBase : Nat} (hkBase : minFloor ≤ kBase)
    (hExtLift : ∀ (k : Nat), kBase ≤ k → k ≤ maxB →
      ∀ ex ∈ lkTcFullRecMod.externs, ∀ xs m Q X,
        Γext ex.name ex.as ex.rs xs m Q X → semAt Γ₀ k ex.name ex.as ex.rs xs m Q X)
    {j : Nat} (hle : kBase + j * stepCost ≤ maxB)
    {fn : Fn} (hfn : fn ∈ lkTcFullRecMod.fns) {xs m Q X}
    (hspec : lkTcFullRecEnv Γext j fn.name fn.as fn.rs xs m Q X) :
    semL2 Γ₀ fn.name fn.as fn.rs xs m Q X :=
  api.hsem Γ₀ fn.name fn.as fn.rs xs m Q X
    (api.hbmono Γ₀ (kBase + j * stepCost) maxB hle fn.name fn.as fn.rs xs m Q X
      (lkTcFullRecEnv_le_semAt_of_budgetApi api hFnsSub hkBase hExtLift j hle fn hfn
        xs m Q X hspec))

/-! ## 3. Parametric Master Theorem (`lkTcFullMemSafe_budgetApi`) -/

/-- **Parametric `semAt` 7-Entry Total Memory-Safety Theorem (`lkTcFullMemSafe_budgetApi_semAt`):**
lifts `MR 80`'s `lkTcFullMemSafe_ind` onto ANY `SfL2BudgetApi` over `L2Mod ⊇ lkTcFullRecMod.fns`
at budget `minFloor + tcMemSafeDagConst M * (fl + 1) * stepCost ≤ maxB` (absorbing `dExt ≤ 5`
Layer-2 helper steps directly inside `tcMemSafeDagConst M = 13 * (M + 2)`). -/
theorem lkTcFullMemSafe_budgetApi_semAt
    {semL2 : Env → Env} {L2Mod : Module} {extSigs : List SigEntry}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 L2Mod extSigs stepCost minFloor maxB semAt)
    (hFnsSub : ∀ f ∈ lkTcFullRecMod.fns, f ∈ L2Mod.fns)
    {R_env rt pool st tc M invMs Γext Γ₀}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {dExt : Nat} (hdExt : dExt ≤ tcMemSafeL2ExtDepth)
    (hExtLift : ∀ (k : Nat), minFloor + dExt * stepCost ≤ k → k ≤ maxB →
      ∀ ex ∈ lkTcFullRecMod.externs, ∀ xs m Q X,
        Γext ex.name ex.as ex.rs xs m Q X → semAt Γ₀ k ex.name ex.as ex.rs xs m Q X)
    {fl : Nat} (hB : minFloor + tcMemSafeDagConst M * (fl + 1) * stepCost ≤ maxB) :
    let Γ := semAt Γ₀ (minFloor + tcMemSafeDagConst M * (fl + 1) * stepCost)
    (∀ {H R A F d k e lp eE lps m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
      LiveLpsIn H lp lps → HeapReach H (rcSupp R_env) lp →
      (∀ r H' m', MsStep R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      Γ "lk_tc_check" t3 t1 (tc, e, lp, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs R_env R H s) →
      (∀ r H' m', MsStep R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      Γ "lk_tc_ensure_sort" t3 t1 (tc, e, s, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
      (∀ res H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
        (res ≠ 2#32 → ∃ k' < k, invMs H' R A F d k' m') → Q (res, ()) m') →
      Γ "lk_tc_is_prop" t2 [i32] (tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H t tE → RcReachMs R_env R H t →
      LiveExprIn H s sE → RcReachMs R_env R H s →
      (∀ res H' m', MsStep R_env R H H' → invMs H' R A F d k m' → Q (res, ()) m') →
      Γ "lk_tc_is_def_eq" t3 [i32] (tc, t, s, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
      (∀ r H' m', MsStep R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      Γ "lk_tc_whnf" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
      (∀ r H' m', MsStep R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧
          ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      Γ "lk_tc_infer" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs R_env R H s) →
      (∀ r H' m', MsStep R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      Γ "lk_tc_ensure_sort_core" t3 t1 (tc, e, s, ()) m Q (fun _ _ _ _ => False)) := by
  have hAt := lkTcFullMemSafe_ind hs fl
  have hLift : ∀ {k rk : Nat} (hk : k ≤ fl) (hrk : rk ≤ 6) {fn : Fn}
      (hfn : fn ∈ lkTcFullRecMod.fns) {xs m Q X},
      lkTcFullRecEnv Γext (kBudget M k rk 0) fn.name fn.as fn.rs xs m Q X →
      semAt Γ₀ (minFloor + tcMemSafeDagConst M * (fl + 1) * stepCost)
        fn.name fn.as fn.rs xs m Q X := by
    intro k rk hk hrk fn hfn xs m Q X hspec
    have hkB : kBudget M k rk 0 + dExt ≤ tcMemSafeDagConst M * (fl + 1) := by
      have h1 : kBudget M k rk 0 ≤ kBudget M fl rk 0 := by
        unfold kBudget
        have := Nat.mul_le_mul_right (13 * (M + 2)) hk
        omega
      exact Nat.le_trans (Nat.add_le_add_right h1 dExt) (kBudget_add_dExt_le_dagConst hrk hdExt)
    have hMul : minFloor + dExt * stepCost + kBudget M k rk 0 * stepCost ≤
        minFloor + tcMemSafeDagConst M * (fl + 1) * stepCost := by
      have hdist : dExt * stepCost + kBudget M k rk 0 * stepCost =
          (kBudget M k rk 0 + dExt) * stepCost := by
        rw [Nat.add_mul, Nat.add_comm]
      have hle := Nat.mul_le_mul_right stepCost hkB
      omega
    exact api.hbmono Γ₀ _ _ hMul fn.name fn.as fn.rs xs m Q X
      (lkTcFullRecEnv_le_semAt_of_budgetApi api hFnsSub (Nat.le_add_right _ _) hExtLift
        (kBudget M k rk 0) (Nat.le_trans hMul hB) fn hfn xs m Q X hspec)
  have mCheck : lk_tc_check ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  have mEnsSort : lk_tc_ensure_sort ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  have mIsProp : lk_tc_is_prop ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  have mDefEq : lk_tc_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  have mWhnf : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  have mInfer : lk_tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  have mEnsCore : lk_tc_ensure_sort_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ hk hm he hRe hlp hRlp hQ
    exact hLift hk (by decide) (fn := lk_tc_check) mCheck (hAt.lkCheck_ok hk hm he hRe hlp hRlp hQ)
  · intro _ _ _ _ _ _ _ _ _ _ _ hk hm he hRe hs0 hRs hQ
    exact hLift hk (by decide) (fn := lk_tc_ensure_sort) mEnsSort
      (hAt.lkEnsureSort_ok hk hm he hRe hs0 hRs hQ)
  · intro _ _ _ _ _ _ _ _ _ _ hk hm he hRe hQ
    exact hLift hk (by decide) (fn := lk_tc_is_prop) mIsProp (hAt.lkIsProp_ok hk hm he hRe hQ)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ hk hm ht hRt hs0 hRs hQ
    exact hLift hk (by decide) (fn := lk_tc_is_def_eq) mDefEq
      (hAt.lkIsDefEq_ok hk hm ht hRt hs0 hRs hQ)
  · intro _ _ _ _ _ _ _ _ _ _ hk hm he hRe hQ
    exact hLift hk (by decide) (fn := lk_tc_whnf) mWhnf (hAt.lkWhnf_ok hk hm he hRe hQ)
  · intro _ _ _ _ _ _ _ _ _ _ hk hm he hRe hQ
    exact hLift hk (by decide) (fn := lk_tc_infer) mInfer (hAt.lkInfer_ok hk hm he hRe hQ)
  · intro _ _ _ _ _ _ _ _ _ _ _ hk hm he hRe hs0 hRs hQ
    exact hLift hk (by decide) (fn := lk_tc_ensure_sort_core) mEnsCore
      (hAt.lkEnsureSortCore_ok hk hm he hRe hs0 hRs hQ)

/-- **Master Parametric `SfL2BudgetApi` Total Memory-Safety Theorem (`lkTcFullMemSafe_budgetApi`):**
for ANY `hs : TcMemSafeLower` and ANY `api : SfL2BudgetApi` covering `lkTcFullRecMod.fns` with
`minFloor + tcMemSafeDagConst M * (fl + 1) * stepCost ≤ maxB` (`dExt ≤ 5`), ALL `7` top-level TC
entry points (`lk_tc_check`, `lk_tc_ensure_sort`, `lk_tc_is_prop`, `lk_tc_is_def_eq`, `lk_tc_whnf`,
`lk_tc_infer`, `lk_tc_ensure_sort_core`) hold **DIRECTLY IN `semL2 Γ₀`** with ZERO `Env.ofModuleRec`
and ZERO open hypothesis structures! -/
theorem lkTcFullMemSafe_budgetApi
    {semL2 : Env → Env} {L2Mod : Module} {extSigs : List SigEntry}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 L2Mod extSigs stepCost minFloor maxB semAt)
    (hFnsSub : ∀ f ∈ lkTcFullRecMod.fns, f ∈ L2Mod.fns)
    {R_env rt pool st tc M invMs Γext Γ₀}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {dExt : Nat} (hdExt : dExt ≤ tcMemSafeL2ExtDepth)
    (hExtLift : ∀ (k : Nat), minFloor + dExt * stepCost ≤ k → k ≤ maxB →
      ∀ ex ∈ lkTcFullRecMod.externs, ∀ xs m Q X,
        Γext ex.name ex.as ex.rs xs m Q X → semAt Γ₀ k ex.name ex.as ex.rs xs m Q X)
    {fl : Nat} (hB : minFloor + tcMemSafeDagConst M * (fl + 1) * stepCost ≤ maxB) :
    (∀ {H R A F d k e lp eE lps m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
      LiveLpsIn H lp lps → HeapReach H (rcSupp R_env) lp →
      (∀ r H' m', MsStep R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      semL2 Γ₀ "lk_tc_check" t3 t1 (tc, e, lp, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs R_env R H s) →
      (∀ r H' m', MsStep R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      semL2 Γ₀ "lk_tc_ensure_sort" t3 t1 (tc, e, s, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
      (∀ res H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
        (res ≠ 2#32 → ∃ k' < k, invMs H' R A F d k' m') → Q (res, ()) m') →
      semL2 Γ₀ "lk_tc_is_prop" t2 [i32] (tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H t tE → RcReachMs R_env R H t →
      LiveExprIn H s sE → RcReachMs R_env R H s →
      (∀ res H' m', MsStep R_env R H H' → invMs H' R A F d k m' → Q (res, ()) m') →
      semL2 Γ₀ "lk_tc_is_def_eq" t3 [i32] (tc, t, s, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
      (∀ r H' m', MsStep R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      semL2 Γ₀ "lk_tc_whnf" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
      (∀ r H' m', MsStep R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧
          ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      semL2 Γ₀ "lk_tc_infer" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs R_env R H s) →
      (∀ r H' m', MsStep R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      semL2 Γ₀ "lk_tc_ensure_sort_core" t3 t1 (tc, e, s, ()) m Q (fun _ _ _ _ => False)) := by
  have hS := lkTcFullMemSafe_budgetApi_semAt api hFnsSub hs hdExt hExtLift hB
  have hToL2 : ∀ {nm as bs xs m Q X},
      semAt Γ₀ (minFloor + tcMemSafeDagConst M * (fl + 1) * stepCost) nm as bs xs m Q X →
      semL2 Γ₀ nm as bs xs m Q X := fun h =>
    api.hsem Γ₀ _ _ _ _ _ _ _ (api.hbmono Γ₀ _ maxB hB _ _ _ _ _ _ _ h)
  exact ⟨fun hk hm he hRe hlp hRlp hQ => hToL2 (hS.1 hk hm he hRe hlp hRlp hQ),
    fun hk hm he hRe hs0 hRs hQ => hToL2 (hS.2.1 hk hm he hRe hs0 hRs hQ),
    fun hk hm he hRe hQ => hToL2 (hS.2.2.1 hk hm he hRe hQ),
    fun hk hm ht hRt hs0 hRs hQ => hToL2 (hS.2.2.2.1 hk hm ht hRt hs0 hRs hQ),
    fun hk hm he hRe hQ => hToL2 (hS.2.2.2.2.1 hk hm he hRe hQ),
    fun hk hm he hRe hQ => hToL2 (hS.2.2.2.2.2.1 hk hm he hRe hQ),
    fun hk hm he hRe hs0 hRs hQ => hToL2 (hS.2.2.2.2.2.2 hk hm he hRe hs0 hRs hQ)⟩

end

/-! ## 4. Covariant `TcMemSafeLower` Environment Transport -/

private theorem lift_ext_idx {Γ₁ Γ₂ : Env}
    (hExt : ∀ ex ∈ lkTcFullRecMod.externs, ex.name ≠ "lk_tc_unfold_definition" →
      ∀ xs m Q X, Γ₁ ex.name ex.as ex.rs xs m Q X → Γ₂ ex.name ex.as ex.rs xs m Q X)
    {nm : Sym} {as bs : List Ty} {xs m Q X} (idx : Nat)
    (hget : lkTcFullRecExterns[idx]? = some (Extern.mk nm as bs))
    (hne : (nm != "lk_tc_unfold_definition") = true) (h : Γ₁ nm as bs xs m Q X) :
    Γ₂ nm as bs xs m Q X :=
  hExt ⟨nm, as, bs⟩ (List.mem_of_getElem? hget)
    (fun heq => by dsimp only at heq; rw [heq] at hne; cases hne) xs m Q X h

local macro "lmap" idx:num h:term : tactic =>
  `(tactic| (intros; refine lift_ext_idx ‹_› $idx rfl rfl ?_; apply $h <;> assumption))

private theorem cCall1_env_imp {Γ₁ Γ₂ : Env} {nm : Sym} {as : List Ty} {t : Ty}
    {xs : Tup Val as} {k : Val t → Mem 64 → Prop} {m : Mem 64}
    (hΓ : ∀ m0 P, Γ₁ nm as [t] xs m0 P (fun _ _ _ _ => False) →
      Γ₂ nm as [t] xs m0 P (fun _ _ _ _ => False))
    (h : cCall1 Γ₁ nm as t xs k m) : cCall1 Γ₂ nm as t xs k m := by
  rcases h with ⟨P, h1, h2⟩
  exact ⟨P, hΓ m P h1, h2⟩

private theorem cCall1_post_imp {Γ : Env} {nm : Sym} {as : List Ty} {t : Ty}
    {xs : Tup Val as} {k₁ k₂ : Val t → Mem 64 → Prop} {m : Mem 64}
    (hk : ∀ v m', k₁ v m' → k₂ v m') (h : cCall1 Γ nm as t xs k₁ m) :
    cCall1 Γ nm as t xs k₂ m := by
  rcases h with ⟨P, h1, h2⟩
  exact ⟨P, h1, fun r m' hr => hk r.1 m' (h2 r m' hr)⟩

private theorem cDec_env_imp {Γ₁ Γ₂ : Env} {rt x : BitVec 64} {k : Mem 64 → Prop} {m : Mem 64}
    (hΓ : ∀ m0 P, Γ₁ "lk_dec" [i64, i64] [i32] (rt, x, ()) m0 P (fun _ _ _ _ => False) →
      Γ₂ "lk_dec" [i64, i64] [i32] (rt, x, ()) m0 P (fun _ _ _ _ => False))
    (h : cDec Γ₁ rt x k m) : cDec Γ₂ rt x k m := by
  rcases h with ⟨P, h1, h2⟩
  exact ⟨P, hΓ m P h1, h2⟩

private theorem cGet_env_imp {Γ₁ Γ₂ : Env} {p : BitVec 64} {idx : BitVec 32}
    {k : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hΓ : ∀ m0 P, Γ₁ "lk_ctor_get" [i64, i32] [i64] (p, idx, ()) m0 P (fun _ _ _ _ => False) →
      Γ₂ "lk_ctor_get" [i64, i32] [i64] (p, idx, ()) m0 P (fun _ _ _ _ => False))
    (h : cGet Γ₁ p idx k m) : cGet Γ₂ p idx k m :=
  cCall1_env_imp hΓ h

private theorem cGet_post_imp {Γ : Env} {p : BitVec 64} {idx : BitVec 32}
    {k₁ k₂ : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hk : ∀ v m', k₁ v m' → k₂ v m') (h : cGet Γ p idx k₁ m) :
    cGet Γ p idx k₂ m :=
  cCall1_post_imp hk h

public section

/-- **Covariant `TcMemSafeLower` Transport (`tcMemSafeLower_map_env`):**
lifts ALL `153/153` fields of `TcMemSafeLower ... Γ₁` into `TcMemSafeLower ... Γ₂` given extern
lifting on `lkTcFullRecMod.externs` excluding `"lk_tc_unfold_definition"`, plus a target
`"lk_tc_unfold_definition"` proof directly in `Γ₂` (needed because Layer-2 `lkSfTcEngineSccMod`
binds `"lk_tc_unfold_definition"` to Mode-V-aware `lk_sf_tc_unfold_definition`). -/
theorem tcMemSafeLower_map_env {R_env rt pool st tc M invMs Γ₁ Γ₂}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γ₁)
    (hExt : ∀ ex ∈ lkTcFullRecMod.externs, ex.name ≠ "lk_tc_unfold_definition" →
      ∀ xs m Q X, Γ₁ ex.name ex.as ex.rs xs m Q X → Γ₂ ex.name ex.as ex.rs xs m Q X)
    (hUnfold : ∀ {H R A F d k e eE m} {Q : Post t1}, invMs H R A F d k m →
      LiveExprIn H e eE → RcReachMs R_env R H e →
      (∀ r H' m', MsStep R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      Γ₂ "lk_tc_unfold_definition" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)) :
    TcMemSafeLower R_env rt pool st tc M invMs Γ₂ where
  inv :=
    { inv_mono := hs.inv.inv_mono, inv_wf := hs.inv.inv_wf
      inv_noDangling := hs.inv.inv_noDangling, inv_live_R := hs.inv.inv_live_R
      inv_mdata_le := hs.inv.inv_mdata_le, inv_ptrs := hs.inv.inv_ptrs
      inv_err := hs.inv.inv_err, inv_natDepth := hs.inv.inv_natDepth
      inv_defSafety := hs.inv.inv_defSafety, inv_natMax := hs.inv.inv_natMax
      inv_hooks := hs.inv.inv_hooks, inv_eager := hs.inv.inv_eager
      inv_lparams := hs.inv.inv_lparams, inv_fuel := hs.inv.inv_fuel
      inv_rec := hs.inv.inv_rec, inv_rec_exit := hs.inv.inv_rec_exit
      inv_lctx_le := hs.inv.inv_lctx_le, inv_lctx_save := hs.inv.inv_lctx_save
      inv_bufF_rd64 := hs.inv.inv_bufF_rd64, inv_objVec_rd64 := hs.inv.inv_objVec_rd64
      inv_objVec_wr64 := hs.inv.inv_objVec_wr64, inv_buf_swap := hs.inv.inv_buf_swap
      inv_objVec_swap := hs.inv.inv_objVec_swap, inv_R_eq := hs.inv.inv_R_eq
      inv_rcAdd1_scalar := hs.inv.inv_rcAdd1_scalar
      inc_ok := by lmap 1 hs.inv.inc_ok
      dec_scalar_ok := by lmap 3 hs.inv.dec_scalar_ok
      dec_ok := by lmap 3 hs.inv.dec_ok
      setErr_ok := by lmap 2 hs.inv.setErr_ok
      syncEnv_ok := by lmap 9 hs.inv.syncEnv_ok
      box_ok := by lmap 69 hs.inv.box_ok
      tag_expr_ok := by lmap 0 hs.inv.tag_expr_ok
      tag_lit_ok := by lmap 0 hs.inv.tag_lit_ok
      ctorGet_expr_ok := by lmap 4 hs.inv.ctorGet_expr_ok
      ctorGet_litNat_ok := by lmap 4 hs.inv.ctorGet_litNat_ok
      ctorGet_fvar_ok := by lmap 4 hs.inv.ctorGet_fvar_ok
      ctorGet_lctxType_ok := by lmap 4 hs.inv.ctorGet_lctxType_ok
      mapFind_ok := by lmap 10 hs.inv.mapFind_ok
      mapInsert_ok := by lmap 12 hs.inv.mapInsert_ok
      psetContains_ok := by lmap 49 hs.inv.psetContains_ok
      psetInsert_ok := by lmap 52 hs.inv.psetInsert_ok }
  vl :=
    { vecNextCap_ok := by lmap 57 hs.vl.vecNextCap_ok
      u64VecAlloc_fresh_ok := by lmap 37 hs.vl.u64VecAlloc_fresh_ok
      u64VecAlloc_objVec_ok := by lmap 37 hs.vl.u64VecAlloc_objVec_ok
      u64VecFillFwd_ok := by lmap 38 hs.vl.u64VecFillFwd_ok
      u64VecFillRev_ok := by lmap 75 hs.vl.u64VecFillRev_ok
      u64VecFree_ok := by lmap 39 hs.vl.u64VecFree_ok
      objVecFree_ok := by lmap 54 hs.vl.objVecFree_ok
      lctxIsLetFvar_ok := by lmap 8 hs.vl.lctxIsLetFvar_ok
      lctxFindDeclFvar_ok := by lmap 14 hs.vl.lctxFindDeclFvar_ok
      lctxWhnfFvar_ok := by lmap 6 hs.vl.lctxWhnfFvar_ok
      lctxMkCdeclFresh_ok := by lmap 56 hs.vl.lctxMkCdeclFresh_ok
      lctxMkLdeclFresh_ok := by lmap 64 hs.vl.lctxMkLdeclFresh_ok
      lctxValidateFvars_ok := by lmap 60 hs.vl.lctxValidateFvars_ok
      lctxMkPi_ok := by lmap 59 hs.vl.lctxMkPi_ok
      lctxMkLambda_ok := by lmap 105 hs.vl.lctxMkLambda_ok }
  expr :=
    { accelDispatch_ok := by lmap 11 hs.expr.accelDispatch_ok
      unfoldDef_ok := fun hm he hRe hQ => hUnfold hm he hRe hQ
      hasLooseBvars_ok := by lmap 30 hs.expr.hasLooseBvars_ok
      hasFvar_ok := by lmap 112 hs.expr.hasFvar_ok
      binderInfo_ok := by lmap 55 hs.expr.binderInfo_ok
      exprEqv_ok := by lmap 46 hs.expr.exprEqv_ok
      getAppFn_ok := by lmap 34 hs.expr.getAppFn_ok
      getAppNumArgs_ok := by lmap 36 hs.expr.getAppNumArgs_ok
      normZero_ok := by lmap 5 hs.expr.normZero_ok
      levelEquiv_ok := by lmap 50 hs.expr.levelEquiv_ok
      levelListEquiv_ok := by lmap 111 hs.expr.levelListEquiv_ok
      checkLevel_ok := by lmap 26 hs.expr.checkLevel_ok
      levelMkSucc_ok := by lmap 31 hs.expr.levelMkSucc_ok
      levelMkIMax_ok := by lmap 61 hs.expr.levelMkIMax_ok
      exprMkSort_ok := by lmap 32 hs.expr.exprMkSort_ok
      exprMkApp_ok := by lmap 40 hs.expr.exprMkApp_ok
      exprMkConst_ok := by lmap 43 hs.expr.exprMkConst_ok
      exprMkBVar_ok := by lmap 102 hs.expr.exprMkBVar_ok
      exprMkLam_ok := by lmap 103 hs.expr.exprMkLam_ok
      exprMkProj_ok := by lmap 70 hs.expr.exprMkProj_ok
      litMkNat_ok := by lmap 83 hs.expr.litMkNat_ok
      exprMkLit_ok := by lmap 84 hs.expr.exprMkLit_ok
      litType_ok := by lmap 17 hs.expr.litType_ok
      litEq_ok := by lmap 51 hs.expr.litEq_ok
      mkDontCare_ok := by lmap 104 hs.expr.mkDontCare_ok
      instLParams_ok := by lmap 29 hs.expr.instLParams_ok
      inst1_ok := by lmap 63 hs.expr.inst1_ok
      inst_buf_ok := by lmap 76 hs.expr.inst_buf_ok
      instRev_buf_ok := by lmap 53 hs.expr.instRev_buf_ok
      instRev_objVec_ok := by lmap 53 hs.expr.instRev_objVec_ok
      cheapBeta_ok := by lmap 58 hs.expr.cheapBeta_ok
      applyRevArgs_ok := by lmap 77 hs.expr.applyRevArgs_ok
      mkAppSlice_buf_ok := by lmap 41 hs.expr.mkAppSlice_buf_ok
      mkAppSlice_objVec_ok := by lmap 41 hs.expr.mkAppSlice_objVec_ok
      toProjIdx_ok := by lmap 7 hs.expr.toProjIdx_ok
      natSizeInBytes_ok := by lmap 15 hs.expr.natSizeInBytes_ok
      checkNatSize_ok := by lmap 16 hs.expr.checkNatSize_ok
      natToU64Sat_ok := by lmap 74 hs.expr.natToU64Sat_ok
      natBeq_ok := by lmap 114 hs.expr.natBeq_ok
      exprToNatVal_ok := by lmap 78 hs.expr.exprToNatVal_ok
      natSucc_ok := fun hm hv hRv hQ =>
        lift_ext_idx hExt 82 rfl rfl (hs.expr.natSucc_ok hm hv hRv fun r H' m' hst hbr =>
          hQ r H' m' hst (hbr.imp id fun ⟨hr0, hOv⟩ => ⟨hr0, fun {Γ' cont onOk} hΓ' hCont => by
            let Γ'' : Env := fun f as bs xs m0 P E =>
              if f = "lk_tc_unfold_definition" then Γ₁ f as bs xs m0 P E else Γ' f as bs xs m0 P E
            have hΓ'' : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs → ∀ x m0 P,
                Γ₁ ex.name ex.as ex.rs x m0 P (fun _ _ _ _ => False) →
                Γ'' ex.name ex.as ex.rs x m0 P (fun _ _ _ _ => False) := by
              intro ex hex x m0 P h1; dsimp only [Γ'']
              by_cases hu : ex.name = "lk_tc_unfold_definition"
              · rw [ite_eq_left hu]; exact h1
              · rw [ite_eq_right hu]; exact hΓ' hex x m0 P (hExt ex hex hu x m0 P _ h1)
            have h0 := hOv (Γ' := Γ'') (cont := cont) (onOk := onOk) hΓ'' hCont
            have hNe : ∀ {nm as bs xs m0 P}, nm ≠ "lk_tc_unfold_definition" →
                Γ'' nm as bs xs m0 P (fun _ _ _ _ => False) →
                Γ' nm as bs xs m0 P (fun _ _ _ _ => False) := by
              intro nm _ _ _ _ _ hne h; dsimp only [Γ''] at h; rwa [ite_eq_right hne] at h
            refine cCall1_env_imp (fun _ _ h => hNe (by decide) h)
              (cCall1_post_imp (fun nb m1 h1 => ?_) h0)
            refine cCall1_env_imp (fun _ _ h => hNe (by decide) h)
              (cCall1_post_imp (fun okS m2 h2 => ?_) h1)
            by_cases hok : okS = 0#32
            · rw [ite_eq_left hok] at h2 ⊢
              rcases h2 with ⟨ec, Re, hme, hdec⟩
              exact ⟨ec, Re, hme, cDec_env_imp (fun _ _ h => hNe (by decide) h) hdec⟩
            · rw [ite_eq_right hok] at h2 ⊢; exact h2⟩))
      reduceNatBinop_strict_ok := by lmap 79 hs.expr.reduceNatBinop_strict_ok
      reduceNatBinop_checked_ok := fun hm hv1 hRv1 hv2 hRv2 h24 hQ =>
        lift_ext_idx hExt 79 rfl rfl (hs.expr.reduceNatBinop_checked_ok hm hv1 hRv1 hv2 hRv2 h24
          fun r H' m' hst hbr =>
          hQ r H' m' hst (hbr.imp id fun ⟨hr0, hOv⟩ => ⟨hr0, fun {Γ' cont onOk} hΓ' hCont => by
            let Γ'' : Env := fun f as bs xs m0 P E =>
              if f = "lk_tc_unfold_definition" then Γ₁ f as bs xs m0 P E else Γ' f as bs xs m0 P E
            have hΓ'' : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs → ∀ x m0 P,
                Γ₁ ex.name ex.as ex.rs x m0 P (fun _ _ _ _ => False) →
                Γ'' ex.name ex.as ex.rs x m0 P (fun _ _ _ _ => False) := by
              intro ex hex x m0 P h1; dsimp only [Γ'']
              by_cases hu : ex.name = "lk_tc_unfold_definition"
              · rw [ite_eq_left hu]; exact h1
              · rw [ite_eq_right hu]; exact hΓ' hex x m0 P (hExt ex hex hu x m0 P _ h1)
            have h0 := hOv (Γ' := Γ'') (cont := cont) (onOk := onOk) hΓ'' hCont
            have hNe : ∀ {nm as bs xs m0 P}, nm ≠ "lk_tc_unfold_definition" →
                Γ'' nm as bs xs m0 P (fun _ _ _ _ => False) →
                Γ' nm as bs xs m0 P (fun _ _ _ _ => False) := by
              intro nm _ _ _ _ _ hne h; dsimp only [Γ''] at h; rwa [ite_eq_right hne] at h
            refine cGet_env_imp (fun _ _ h => hNe (by decide) h)
              (cGet_post_imp (fun lit m1 h1 => ?_) h0)
            refine cGet_env_imp (fun _ _ h => hNe (by decide) h)
              (cGet_post_imp (fun rnat m2 h2 => ?_) h1)
            refine cCall1_env_imp (fun _ _ h => hNe (by decide) h)
              (cCall1_post_imp (fun nb m3 h3 => ?_) h2)
            refine cCall1_env_imp (fun _ _ h => hNe (by decide) h)
              (cCall1_post_imp (fun okS m4 h4 => ?_) h3)
            by_cases hok : okS = 0#32
            · rw [ite_eq_left hok] at h4 ⊢
              rcases h4 with ⟨ec, Re, hme, hdec⟩
              exact ⟨ec, Re, hme, cDec_env_imp (fun _ _ h => hNe (by decide) h) hdec⟩
            · rw [ite_eq_right hok] at h4 ⊢; exact h4⟩))
      getCountArg_ok := by lmap 80 hs.expr.getCountArg_ok
      nameIsNatOp_ok := by lmap 81 hs.expr.nameIsNatOp_ok
      isNatZero_ok := by lmap 44 hs.expr.isNatZero_ok
      isNatSucc_ok := by lmap 45 hs.expr.isNatSucc_ok
      natLitToCtor_ok := by lmap 96 hs.expr.natLitToCtor_ok
      isStrOfList_ok := by lmap 47 hs.expr.isStrOfList_ok
      strLitToCtor_ok := by lmap 48 hs.expr.strLitToCtor_ok
      isEagerReduce_ok := by lmap 62 hs.expr.isEagerReduce_ok
      isBoolTrue_ok := by lmap 113 hs.expr.isBoolTrue_ok
      isQuotName_ok := by lmap 35 hs.expr.isQuotName_ok
      isCtorApp_ok := by lmap 88 hs.expr.isCtorApp_ok
      isDelta_ok := by lmap 106 hs.expr.isDelta_ok
      nameEq_ok := by lmap 65 hs.expr.nameEq_ok }
  env :=
    { envFind_ok := by lmap 18 hs.env.envFind_ok
      isQuotInit_ok := by lmap 33 hs.env.isQuotInit_ok
      listLength_lps_ok := by lmap 20 hs.env.listLength_lps_ok
      listLength_lvls_ok := by lmap 20 hs.env.listLength_lvls_ok
      listHead_lps_ok := by lmap 25 hs.env.listHead_lps_ok
      listTail_lps_ok := by lmap 27 hs.env.listTail_lps_ok
      listHead_lvls_ok := by lmap 25 hs.env.listHead_lvls_ok
      listTail_lvls_ok := by lmap 27 hs.env.listTail_lvls_ok
      cinfoLparams_ok := by lmap 19 hs.env.cinfoLparams_ok
      cinfoType_ok := by lmap 28 hs.env.cinfoType_ok
      cinfoName_ok := by lmap 109 hs.env.cinfoName_ok
      cinfoHints_ok := by lmap 107 hs.env.cinfoHints_ok
      cinfoIsUnsafe_ok := by lmap 21 hs.env.cinfoIsUnsafe_ok
      cinfoIsDefn_ok := by lmap 22 hs.env.cinfoIsDefn_ok
      cinfoIsInduct_ok := by lmap 66 hs.env.cinfoIsInduct_ok
      cinfoIsCtor_ok := by lmap 71 hs.env.cinfoIsCtor_ok
      cinfoIsRec_ok := by lmap 89 hs.env.cinfoIsRec_ok
      cinfoVal_ok := by lmap 23 hs.env.cinfoVal_ok
      defnValSafety_ok := by lmap 24 hs.env.defnValSafety_ok
      inductValCtors_ok := by lmap 42 hs.env.inductValCtors_ok
      inductValHasProj_ok := by lmap 67 hs.env.inductValHasProj_ok
      inductValNparams_ok := by lmap 68 hs.env.inductValNparams_ok
      inductValHasEta_ok := by lmap 87 hs.env.inductValHasEta_ok
      inductValHasLargeElim_ok := by lmap 92 hs.env.inductValHasLargeElim_ok
      ctorValInduct_ok := by lmap 72 hs.env.ctorValInduct_ok
      ctorValNparams_ok := by lmap 73 hs.env.ctorValNparams_ok
      ctorValNfields_ok := by lmap 86 hs.env.ctorValNfields_ok
      ctorGet_inductCval_ok := by lmap 4 hs.env.ctorGet_inductCval_ok
      cvalName_ok := by lmap 85 hs.env.cvalName_ok
      recValRules_ok := by lmap 90 hs.env.recValRules_ok
      recValMajorInduct_ok := by lmap 91 hs.env.recValMajorInduct_ok
      recValMajorIdx_ok := by lmap 93 hs.env.recValMajorIdx_ok
      recValK_ok := by lmap 94 hs.env.recValK_ok
      recValNparams_ok := by lmap 95 hs.env.recValNparams_ok
      recValNmotives_ok := by lmap 100 hs.env.recValNmotives_ok
      recValNminors_ok := by lmap 101 hs.env.recValNminors_ok
      getRecRuleFor_ok := by lmap 97 hs.env.getRecRuleFor_ok
      recRuleNfields_ok := by lmap 98 hs.env.recRuleNfields_ok
      recRuleRhs_ok := by lmap 99 hs.env.recRuleRhs_ok
      rhCompare_ok := by lmap 108 hs.env.rhCompare_ok
      rhIsRegular_ok := by lmap 110 hs.env.rhIsRegular_ok }

/-! ## 5. Direct `cCall` WPs for SingleFile's Layer-2 `unfold_app_spine` & `unfold_definition` -/

/-- Determinism of `LeanObjHdr.tag` at the same pointer in a single memory `m`. -/
theorem leanObjHdr_tag_det {p : BitVec 64} {h1 h2 : LeanObjHdr} {R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (hm1 : (LeanObjHdr.bytesRep.atPtr p h1 ⋆ R1) m)
    (hm2 : (LeanObjHdr.bytesRep.atPtr p h2 ⋆ R2) m) : h1.tag = h2.tag := by
  have hl : ∀ {h : LeanObjHdr} {R : Mem 64 → Prop},
      (LeanObjHdr.bytesRep.atPtr p h ⋆ R) m → loadVal m i64 p = some h.toWord := fun hm => by
    rw [LeanObjHdr.bytesRep_atPtr_eq_cell64] at hm
    exact loadVal_cell64 hm
  have hw := Option.some.inj ((hl hm1).symm.trans (hl hm2))
  have hfw := congrArg (fun (w : BitVec 64) => (w >>> 56).setWidth 8) hw
  have htag : ∀ h : LeanObjHdr, (h.toWord >>> 56).setWidth 8 = h.tag := fun h =>
    congrArg LeanObjHdr.tag (LeanObjHdr.fromWord_toWord h)
  rwa [htag h1, htag h2] at hfw

/-- Direct `cCall` WP for SingleFile Layer-2 `lk_sf_tc_unfold_app_spine.body`. -/
theorem lk_sf_tc_unfold_app_spine_cCall_wp (Γ : Env) {tc st rt e : BitVec 64}
    {R0 : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hm0 : (cell64 tc st ⋆ cell64 st rt ⋆ R0) m)
    (hspec : cCall Γ "lk_expr_get_app_fn" t1 t1 (e, ()) (fun (f0, ()) =>
      cCall Γ "lk_tc_unfold_definition_core" t2 t1 (tc, f0, ()) (fun (f, ()) m2 =>
        if f = 0#64 then Q (0#64, ()) m2
        else cCall Γ "lk_expr_get_app_num_args" t1 t1 (e, ()) (fun (n, ()) m3 =>
          let cont (data sz ret : BitVec 64) (m4 : Mem 64) : Prop :=
            if ret = 0#64 then
              cCall Γ "lk_tc_set_err" [i64, i32, i64, i64, i64] []
                (tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
                cCall Γ "lk_tc_u64_vec_free" t2 [] (rt, data, ()) (fun () =>
                  cCall Γ "lk_dec" t2 [i32] (rt, f, ()) (fun _ m7 => Q (0#64, ()) m7))) m4
            else
              cCall Γ "lk_apply_rev_args" [i64, i64, i64, i64] t1 (rt, f, data, sz, ())
                (fun (out, ()) m5 =>
                  if out = 0#64 then
                    cCall Γ "lk_tc_set_err" [i64, i32, i64, i64, i64] []
                      (tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
                      cCall Γ "lk_tc_u64_vec_free" t2 [] (rt, data, ()) (fun () =>
                        cCall Γ "lk_dec" t2 [i32] (rt, 1#64, ()) (fun _ m8 =>
                          Q (0#64, ()) m8))) m5
                  else
                    cCall Γ "lk_tc_u64_vec_free" t2 [] (rt, data, ()) (fun () =>
                      cCall Γ "lk_dec" t2 [i32] (rt, 1#64, ()) (fun _ m7 =>
                        Q (out, ()) m7)) m5) m4
          if n = 0#64 then cont 0#64 0#64 e m3
          else cCall Γ "lk_tc_u64_vec_alloc" t3 t1 (rt, 0#64, n, ()) (fun (raw, ()) m4 =>
            if raw = 0#64 then cont 0#64 0#64 0#64 m4
            else cCall Γ "lk_tc_u64_vec_fill_rev" t3 t1 (e, raw, n, ()) (fun (hd, ()) m5 =>
              cont raw n hd m5) m4) m3) m2)) m) :
    Func.wp Γ lk_sf_tc_unfold_app_spine.body (tc, e, ()) m Q X := by
  have hSub : EnvSub Γ Γ := fun _ _ _ _ _ _ _ h => h
  dsimp [lk_sf_tc_unfold_app_spine]; unfold Func.wp lk_sf_tc_unfold_app_spine_body
  sym => fsteps_nogrp; ftactic =>
    refine wp_cCall hSub hspec fun (f0, ()) _ h1 => ?_
    refine wp_cCall hSub h1 fun (f, ()) _ h2 => ?_; dsimp only at h2
    by_cases hf0 : f = 0#64
    · rw [ite_eq_left hf0] at h2; subst hf0; sym => fsteps
    · rw [ite_eq_right hf0] at h2
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_Jc, ⟨⟩⟩ ⟨hJc, _⟩; dsimp only [Blocks.get] at hJc
        have hCont : ∀ data sz cap ret m4,
            (if ret = 0#64 then
              cCall Γ "lk_tc_set_err" [i64, i32, i64, i64, i64] []
                (tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
                cCall Γ "lk_tc_u64_vec_free" t2 [] (rt, data, ()) (fun () =>
                  cCall Γ "lk_dec" t2 [i32] (rt, f, ()) (fun _ m7 => Q (0#64, ()) m7))) m4
            else
              cCall Γ "lk_apply_rev_args" [i64, i64, i64, i64] t1 (rt, f, data, sz, ())
                (fun (out, ()) m5 =>
                  if out = 0#64 then
                    cCall Γ "lk_tc_set_err" [i64, i32, i64, i64, i64] []
                      (tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
                      cCall Γ "lk_tc_u64_vec_free" t2 [] (rt, data, ()) (fun () =>
                        cCall Γ "lk_dec" t2 [i32] (rt, 1#64, ()) (fun _ m8 =>
                          Q (0#64, ()) m8))) m5
                  else
                    cCall Γ "lk_tc_u64_vec_free" t2 [] (rt, data, ()) (fun () =>
                      cCall Γ "lk_dec" t2 [i32] (rt, 1#64, ()) (fun _ m7 =>
                        Q (out, ()) m7)) m5) m4) →
            _Jc (rt, data, sz, cap, ret, ()) m4 := by
          intro data sz cap ret m4 hC; apply hJc
          by_cases hr0 : ret = 0#64
          · rw [ite_eq_left hr0] at hC; subst hr0
            sym => fsteps_nogrp; ftactic =>
              refine wp_cCall hSub hC fun () _ h => ?_
              refine wp_cCall hSub h fun () _ h => ?_
              exact wp_cCall hSub h fun _ _ h => by sym => fsteps
          · rw [ite_eq_right hr0] at hC
            sym => fsteps_nogrp; ftactic =>
              refine wp_cCall hSub hC fun (out, ()) _ h => ?_; dsimp only at h
              by_cases ho0 : out = 0#64
              · rw [ite_eq_left ho0] at h; subst ho0
                sym => fsteps_nogrp; ftactic =>
                  refine wp_cCall hSub h fun () _ h => ?_
                  refine wp_cCall hSub h fun () _ h => ?_
                  exact wp_cCall hSub h fun _ _ h => h
              · rw [ite_eq_right ho0] at h
                sym => fsteps_nogrp; ftactic =>
                  refine wp_cCall hSub h fun () _ h => ?_
                  exact wp_cCall hSub h fun _ _ h => h
        clear hJc
        refine wp_cCall hSub h2 fun (n, ()) m3 h3 => ?_; dsimp only at h3
        by_cases hn0 : n = 0#64
        · rw [ite_eq_left hn0] at h3; subst hn0
          have hg := hCont 0#64 0#64 0#64 e m3 h3; clear hCont; sym => fsteps
        · rw [ite_eq_right hn0] at h3
          have hgt0 : (0#64 : BitVec 64).ult n = true := by
            unfold BitVec.ult; simp only [BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq]
            cases h : n.toNat with
            | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hn0
            | succ _ => exact Nat.succ_pos _
          sym => fsteps_nogrp; ftactic =>
            rintro ⟨_Jf, ⟨⟩⟩ ⟨hJf, _⟩; dsimp only [Blocks.get] at hJf
            sym => fsteps; ftactic =>
              refine wp_cCall hSub h3 fun (raw, ()) m4 h4 => ?_; dsimp only at h4
              by_cases hraw0 : raw = 0#64
              · rw [ite_eq_left hraw0] at h4; subst hraw0
                have hg := hCont 0#64 0#64 0#64 0#64 m4 h4; clear hCont hJf; sym => fsteps
              · rw [ite_eq_right hraw0] at h4
                have hg : _Jf (raw, n, ()) m4 := by
                  apply hJf
                  refine wp_cCall hSub h4 fun (hd, ()) m5 h5 => ?_
                  exact hCont raw n n hd m5 h5
                clear hCont hJf; sym => fsteps

/-- Direct `cCall` WP for SingleFile Layer-2 `lk_sf_tc_unfold_definition.body`. -/
theorem lk_sf_tc_unfold_definition_cCall_wp (Γ : Env) {tc st rt hooks e : BitVec 64}
    {R0 : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hm0 : (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (tc + 104#64) hooks ⋆ R0) m)
    (hspec :
      let afterAccel (m1 : Mem 64) : Prop :=
        cCall Γ "lk_obj_tag" t1 [i32] (e, ()) (fun (t, ()) m2 =>
          if t = 5#32 then cCall Γ "lk_sf_tc_unfold_app_spine" t2 t1 (tc, e, ()) Q m2
          else cCall Γ "lk_tc_unfold_definition_core" t2 t1 (tc, e, ()) Q m2) m1
      if hooks = 0#64 then afterAccel m
      else cCall Γ "lk_tc_accel_dispatch" t2 t1 (tc, e, ()) (fun (ar, ()) m1 =>
        ∃ (err : BitVec 32) (Re : Mem 64 → Prop),
          (cell (t := i32) (tc + 72#64) err ⋆ Re) m1 ∧
          if err ≠ 0#32 then
            if ar ≠ 0#64 then
              cCall Γ "lk_dec" t2 [i32] (rt, ar, ()) (fun _ m2 => Q (0#64, ()) m2) m1
            else Q (0#64, ()) m1
          else if ar ≠ 0#64 then Q (ar, ()) m1
          else afterAccel m1) m) :
    Func.wp Γ lk_sf_tc_unfold_definition.body (tc, e, ()) m Q X := by
  have hSub : EnvSub Γ Γ := fun _ _ _ _ _ _ _ h => h
  dsimp [lk_sf_tc_unfold_definition]; unfold Func.wp lk_sf_tc_unfold_definition_body
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_Ja, ⟨⟩⟩ ⟨hJa, _⟩; dsimp only [Blocks.get] at hJa
    have hAfter : ∀ m1,
        cCall Γ "lk_obj_tag" t1 [i32] (e, ()) (fun (t, ()) m2 =>
          if t = 5#32 then cCall Γ "lk_sf_tc_unfold_app_spine" t2 t1 (tc, e, ()) Q m2
          else cCall Γ "lk_tc_unfold_definition_core" t2 t1 (tc, e, ()) Q m2) m1 →
        _Ja () m1 := fun m1 hA => by
      apply hJa
      refine wp_cCall hSub hA fun (t, ()) m2 h2 => ?_; dsimp only at h2
      by_cases ht5 : t = 5#32
      · rw [ite_eq_left ht5] at h2; subst ht5
        sym => fsteps_nogrp; ftactic => exact wp_cCall hSub h2 fun _ _ h => h
      · rw [ite_eq_right ht5] at h2
        sym => fsteps_nogrp; ftactic => exact wp_cCall hSub h2 fun _ _ h => h
    clear hJa
    by_cases hh0 : hooks = 0#64
    · rw [ite_eq_left hh0] at hspec; subst hh0
      have hg := hAfter m hspec; clear hAfter; sym => fsteps
    · rw [ite_eq_right hh0] at hspec
      sym => fsteps_nogrp; ftactic =>
        refine wp_cCall hSub hspec fun (ar, ()) m1 ⟨err, Re, hme, hbr⟩ => ?_
        by_cases herr : err ≠ 0#32
        · rw [ite_eq_left herr] at hbr; clear hAfter
          by_cases har0 : ar ≠ 0#64
          · rw [ite_eq_left har0] at hbr
            sym => fsteps; ftactic => exact wp_cCall hSub hbr fun _ _ h => by sym => fsteps
          · rw [ite_eq_right har0] at hbr
            have haEq : ar = 0#64 := Decidable.of_not_not har0; subst haEq
            sym => fsteps
        · rw [ite_eq_right herr] at hbr
          have he0 : err = 0#32 := Decidable.of_not_not herr; subst he0
          by_cases har0 : ar ≠ 0#64
          · rw [ite_eq_left har0] at hbr; clear hAfter; sym => fsteps
          · rw [ite_eq_right har0] at hbr
            have haEq : ar = 0#64 := Decidable.of_not_not har0; subst haEq
            have hg := hAfter m1 hbr; clear hAfter; sym => fsteps

end

-- 100% direct `#assert_std3` on EVERY public declaration:
#assert_std3 tcMemSafeDagConst
#assert_std3 tcMemSafeL2ExtDepth
#assert_std3 kBudget_add_dExt_le_dagConst
#assert_std3 kBudget_le_dagConst
#assert_std3 lkTcFullRecMod_fns_sub_lkSfTcEngineSccMod
#assert_std3 lkTcFullRecEnv_le_semAt_of_budgetApi
#assert_std3 lkTcFullRecEnv_le_semL2_of_budgetApi
#assert_std3 lkTcFullMemSafe_budgetApi_semAt
#assert_std3 lkTcFullMemSafe_budgetApi
#assert_std3 tcMemSafeLower_map_env
#assert_std3 leanObjHdr_tag_det
#assert_std3 lk_sf_tc_unfold_app_spine_cCall_wp
#assert_std3 lk_sf_tc_unfold_definition_cCall_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeBase
