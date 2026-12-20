/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp5
public import LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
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
# Wave-E6 Phase-1 Inductive Core Soundness Foundation (`SingleFile/UnivAddIndCoreSoundBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) foundational layer for
discharging `core_phase1_sound` of real compiled **`lk_env_add_inductive`** (`allowNested := false`)
inside the closed `609`-fn `lkAddDeclIndFullMod`:

1. **Zero-Shadowing Unwrap & Enter Lemmas on `lkAddDeclIndFullEnv` (`609` fns):**
   - Exact unwrap/enter for `"lk_env_add_inductive"` ↔ `lkEnvAddInductiveSpec`,
   - `"lean__env_add_inductive"` ↔ `lkLeanEnvAddInductiveSpec`,
   - `"lean__add_inductive_core"` ↔ `lkAddInductiveCoreSpec`,
   - `"lk_ind_add_core"` ↔ `lkIndAddCoreSpec`,
   - `"lean__add_inductive_fn__run"` ↔ `lkAddIndRunSpec`,
   - plus direct step-unwrap lemmas for ALL internal stages of `lkIndSteps (Ψ ro)`
     (`lk_ind_state_new`, `lk_ind_check_dup_lparams`, `check_inductive_types`, `init_projs_eta`,
     `lk_ind_init_k_target`, `lk_ind_check_large_elim`, `lk_ind_init_elim_level`,
     `check_constructors`, `declare_inductive_types`, `declare_constructors`, `mk_rec_infos`,
     `declare_recursors`, `check_recursors`, `lk_ind_check_positivity`, and all 6
     `lean__add_inductive_fn__*` TC wrappers)!
2. **Exact Phase-1 Post-Guards Specification (`lkPhase1PostGuardsSpec`):**
   - Isolates the exact Phase-1 (`nnested = 0#64`) post-guards execution of `lk_env_add_inductive`
     after null/scalar/decl-kind=6/nparams-scalar/`precheck`/`lk_nested_state_new`/
     `elim_nested_inductive_fn__run` guards, proving exact factorization
     `lkEnvAddInductive_phase1_postGuards_split`.
3. **Pure Phase-1 Stage-to-CIC Refinement Bridges (`LkIndPhase1RunFacts`):**
   - Connects the semantic facts checked by the 12 stages of `add_inductive_fn::run()` directly to
     `VInductDecl.WF`, `InductWFB InBound` (`InBound8`, headroom-7 `InBound7`, and unbounded
     `fun _ => True`), `AddInduct`, `AddInductDomainClosed`, `RespectsStdHooks`,
     `WFStd3CastB (fun k => k ≤ 8)`, **`WFStd3CastB7`** (`AddDeclCastB7`), `TrEnvCastB`,
     `EnvFreshAligned`, and **`DeclAddOutcomeCastB`**!
4. **Honest `0`-Hypothesis Sharpness Obstructions:**
   - `obstruct_flag_largeElim_false_vs_wf`: Lean 4.38.0 explicit-flag `hasLargeElim = false` on
     `False : Prop` vs `VInductDecl.WF.largeElim_iff`,
   - `obstruct_reflexive_inductVal_realizes`: `LkInductiveVal.Realizes` pins `isReflexive = false`,
     ruling out reflexive inductives in `AddInduct` over Lean 4.38.0 binary layout.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.FullCert
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5 (lkIndStateNewSpec lkAddIndCheckTypesSpec
  lkAddIndDeclareTypesSpec lkAddIndDeclareCtorsSpec lkAddIndDeclareAxiomsSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp6 (lkAddIndRunSpec lkAddIndChkCtorsSpec
  lkAddIndMkRecInfosSpec lkAddIndDeclRecsSpec lkAddIndChkRecsSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7 (lkIndOwnNames lkIndSteps lkIndBaseEnv
  lkIndFullEnv lkIndFullFns lkIndDecl6_fns lkIndRem37_fns)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp3 (lkNestedRunSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp4 (lkLeanEnvAddInductiveSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp5 (lkIndNestedAllSteps lkIndNestedAllEnv
  lkIndNestedBaseEnv)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndCoreSoundBase leaked arch imports: {arch.toList}"

/-! ## 0. Private `envFold` & `ofTable` Disjointness Helpers -/

private theorem ofTable_mem_names_b :
    ∀ (tbl : List SpecEntry) {f as bs xs m Q X},
      Env.ofTable tbl f as bs xs m Q X → f ∈ tbl.map SpecEntry.name
  | [], _, _, _, _, _, _, _, h => False.elim h
  | _ :: es, _, _, _, _, _, _, _, h => by
    dsimp only [Env.ofTable] at h
    rcases h with ⟨heq, _⟩ | ⟨_, h'⟩
    · rw [← heq.1]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ofTable_mem_names_b es h')

private theorem not_in_ofTable_b {M : LeanQbe.T.Module} {specs : List SpecEntry}
    (hsigs : specs.map SpecEntry.sig = M.fns.map Fn.sig) {nm : Sym}
    (hni : nm ∉ M.fns.map Fn.name) {as bs xs m Q X}
    (h : Env.ofTable specs nm as bs xs m Q X) : False := by
  have hm := ofTable_mem_names_b specs h
  have hnames : specs.map SpecEntry.name = M.fns.map Fn.name := by
    have h' := congrArg (List.map Prod.fst) hsigs
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h'
  rw [hnames] at hm; exact hni hm

private theorem indNested_disj_base0_bool :
    (lkIndNested_fns.all fun f =>
      !(lkCoreFullCertMod.fns.any fun g => g.name == f.name) &&
      !(Env.Std3CleanCacheWp.lkStd3CleanFlagsCertMod.fns.any fun g => g.name == f.name) &&
      !(TypeChecker.LocalCtxProofs.lkLocalCtxValidateCertMod.fns.any fun g => g.name == f.name) &&
      !(lkQuotBuildCertMod.fns.any fun g => g.name == f.name) &&
      !(lkAddDeclChecksCertMod.fns.any fun g => g.name == f.name) &&
      !(lkIndWp4CertMod.fns.any fun g => g.name == f.name) &&
      !(lkIndOwnNames.any fun n => n == f.name) &&
      !(lkQuotAddDeclTailFns.any fun g => g.name == f.name)) = true := by
  t_kernel_rfl

private theorem indRem37_disj_base0_bool :
    (lkIndRem37_fns.all fun f =>
      !(lkCoreFullCertMod.fns.any fun g => g.name == f.name) &&
      !(Env.Std3CleanCacheWp.lkStd3CleanFlagsCertMod.fns.any fun g => g.name == f.name) &&
      !(TypeChecker.LocalCtxProofs.lkLocalCtxValidateCertMod.fns.any fun g => g.name == f.name) &&
      !(lkQuotBuildCertMod.fns.any fun g => g.name == f.name) &&
      !(lkAddDeclChecksCertMod.fns.any fun g => g.name == f.name) &&
      !(lkIndWp4CertMod.fns.any fun g => g.name == f.name) &&
      !(lkIndNested_fns.any fun g => g.name == f.name) &&
      !(lkQuotAddDeclTailFns.any fun g => g.name == f.name)) = true := by
  t_kernel_rfl

private theorem list_not_mem_of_any_false {fs : List Fn} {nm : Sym}
    (h : (fs.any fun g => g.name == nm) = false) : nm ∉ fs.map Fn.name := by
  intro hm; obtain ⟨g, hg, hEq⟩ := List.mem_map.mp hm
  have ht : (fs.any fun x => x.name == nm) = true :=
    List.any_eq_true.mpr ⟨g, hg, beq_iff_eq.mpr hEq⟩
  rw [ht] at h; cases h

private theorem sym_not_mem_of_any_false {ns : List Sym} {nm : Sym}
    (h : (ns.any fun x => x == nm) = false) : nm ∉ ns := by
  intro hm
  have ht : (ns.any fun x => x == nm) = true := List.any_eq_true.mpr ⟨nm, hm, beq_self_eq_true _⟩
  rw [ht] at h; cases h

private theorem base0_empty_on_indNested {Γext : Env} {nm : Sym}
    (hnm : nm ∈ lkIndNested_fns.map Fn.name) {as bs xs m Q X}
    (h : lkFullBase0Env Γext nm as bs xs m Q X) : False := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hnm
  have hb := List.all_eq_true.mp indNested_disj_base0_bool f hf
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
  rcases hb with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩, _⟩
  rcases h with hc | hs | hl | hq | ha | hi | ⟨hni, _⟩
  · exact not_in_ofTable_b Core.FullCert.lkCoreFullCertSpecs_sigs (list_not_mem_of_any_false h1) hc
  · exact not_in_ofTable_b Env.Std3CleanCacheWp.lkStd3CleanFlagsCertSpecs_sigs
      (list_not_mem_of_any_false h2) hs
  · exact not_in_ofTable_b TypeChecker.LocalCtxProofs.lkLocalCtxValidateCertSpecs_sigs
      (list_not_mem_of_any_false h3) hl
  · exact not_in_ofTable_b lkQuotBuildCertSpecs_sigs (list_not_mem_of_any_false h4) hq
  · exact not_in_ofTable_b lkAddDeclChecksCertSpecs_sigs (list_not_mem_of_any_false h5) ha
  · exact not_in_ofTable_b lkIndWp4CertSpecs_sigs (list_not_mem_of_any_false h6) hi
  · exact hni (List.mem_map_of_mem (lkIndNested_fns_sub_lkAddDeclIndFullMod f hf))

private theorem base0_empty_on_indRem37 {Γext : Env} {nm : Sym}
    (hnm : nm ∈ lkIndRem37_fns.map Fn.name) {as bs xs m Q X}
    (h : lkFullBase0Env Γext nm as bs xs m Q X) : False := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hnm
  have hb := List.all_eq_true.mp indRem37_disj_base0_bool f hf
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
  rcases hb with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩, _⟩
  rcases h with hc | hs | hl | hq | ha | hi | ⟨hni, _⟩
  · exact not_in_ofTable_b Core.FullCert.lkCoreFullCertSpecs_sigs (list_not_mem_of_any_false h1) hc
  · exact not_in_ofTable_b Env.Std3CleanCacheWp.lkStd3CleanFlagsCertSpecs_sigs
      (list_not_mem_of_any_false h2) hs
  · exact not_in_ofTable_b TypeChecker.LocalCtxProofs.lkLocalCtxValidateCertSpecs_sigs
      (list_not_mem_of_any_false h3) hl
  · exact not_in_ofTable_b lkQuotBuildCertSpecs_sigs (list_not_mem_of_any_false h4) hq
  · exact not_in_ofTable_b lkAddDeclChecksCertSpecs_sigs (list_not_mem_of_any_false h5) ha
  · exact not_in_ofTable_b lkIndWp4CertSpecs_sigs (list_not_mem_of_any_false h6) hi
  · have hin : f ∈ lkAddDeclIndFullFns :=
      List.mem_append_left _ (by
        simp only [lkAddDeclIndPrefixFns, List.mem_append]
        left; left; left; right; exact hf)
    exact hni (List.mem_map_of_mem hin)

private theorem layer1_empty_on_indNested {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {nm : Sym} (hnm : nm ∈ lkIndNested_fns.map Fn.name) {as bs xs m Q X}
    (h : lkFullLayer1Env Γext Ψ ro nm as bs xs m Q X) : False := by
  rcases h with hb0 | hI
  · exact base0_empty_on_indNested hnm hb0
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hnm
    have hb := List.all_eq_true.mp indNested_disj_base0_bool f hf
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
    rcases hb with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, h6⟩, hOwn⟩, _⟩
    have hniOwn : f.name ∉ lkIndOwnNames := sym_not_mem_of_any_false hOwn
    have hniSteps : f.name ∉ (lkIndSteps (Ψ ro)).map (·.fn.name) := by
      have hEq : (lkIndSteps (Ψ ro)).map (·.fn.name) = lkIndOwnNames := by
        change (lkIndSteps (Ψ ro)).map (Fn.name ∘ Env.InductiveWp5.EnvStep.fn) = _
        rw [← List.map_map]; rfl
      rw [hEq]; exact hniOwn
    dsimp only [lkIndFullEnv] at hI
    rw [Env.InductiveWp5.envFold_notin _ _ f.name as bs hniSteps] at hI
    dsimp only [lkIndBaseEnv] at hI
    rw [ite_eq_right hniOwn, ite_eq_right (list_not_mem_of_any_false h6)] at hI
    rcases hI with ⟨_, hb0, _⟩
    exact base0_empty_on_indNested (List.mem_map_of_mem hf) hb0

private theorem lkIndSteps_map_fn (Ψ : CodeSpecEnv) :
    (lkIndSteps Ψ).map (·.fn) = lkIndDecl6_fns ++ lkIndRem37_fns := rfl

private theorem lkIndSteps_drop_take_names (Ψ : CodeSpecEnv) (d t : Nat) :
    (((lkIndSteps Ψ).take t).drop d).map (·.fn.name) =
      (((lkIndDecl6_fns ++ lkIndRem37_fns).take t).drop d).map Fn.name := by
  change (((lkIndSteps Ψ).take t).drop d).map (Fn.name ∘ Env.InductiveWp5.EnvStep.fn) = _
  rw [← List.map_map, List.map_drop, List.map_take, lkIndSteps_map_fn]

private theorem lkIndSteps_take_names (Ψ : CodeSpecEnv) (t : Nat) :
    ((lkIndSteps Ψ).take t).map (·.fn.name) =
      ((lkIndDecl6_fns ++ lkIndRem37_fns).take t).map Fn.name := by
  simpa using lkIndSteps_drop_take_names Ψ 0 t

private theorem envFoldI_append_cons (Γ₀ : Env) (pre : List Env.InductiveWp5.EnvStep)
    (s : Env.InductiveWp5.EnvStep) (post : List Env.InductiveWp5.EnvStep) :
    Env.InductiveWp5.envFold Γ₀ (pre ++ s :: post) =
      Env.InductiveWp5.envFold
        (Env.InductiveWp5.envBind (Env.InductiveWp5.envFold Γ₀ pre)
          s.fn.name s.fn.as s.fn.rs (s.mkSpec (Env.InductiveWp5.envFold Γ₀ pre)))
        post := by
  induction pre generalizing Γ₀ with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem envFold_extract_n {Γ₀ : Env} {pre post : List Env.InductiveNestedWp2.EnvStep}
    {s : Env.InductiveNestedWp2.EnvStep}
    (hni : s.fn.name ∉ post.map (·.fn.name))
    {xs : Tup Val s.fn.as} {m : Mem 64} {Q : Post s.fn.rs} {X : XPost}
    (h : Env.InductiveNestedWp2.envFold Γ₀ (pre ++ s :: post) s.fn.name s.fn.as s.fn.rs xs m Q X) :
    ∃ Q' : Post s.fn.rs,
      s.mkSpec (Env.InductiveNestedWp2.envFold Γ₀ pre) xs m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  envFold_extract_at hni h

private theorem envFold_enter_n {Γ₀ : Env} {pre post : List Env.InductiveNestedWp2.EnvStep}
    {s : Env.InductiveNestedWp2.EnvStep}
    (hni : s.fn.name ∉ post.map (·.fn.name))
    {xs : Tup Val s.fn.as} {m : Mem 64} {Q : Post s.fn.rs} {X : XPost}
    (h : s.mkSpec (Env.InductiveNestedWp2.envFold Γ₀ pre) xs m Q (fun _ _ _ _ => False)) :
    Env.InductiveNestedWp2.envFold Γ₀ (pre ++ s :: post) s.fn.name s.fn.as s.fn.rs xs m Q X :=
  envFold_bind_at hni h

private theorem envFold_extract_i {Γ₀ : Env} {pre post : List Env.InductiveWp5.EnvStep}
    {s : Env.InductiveWp5.EnvStep}
    (hni : s.fn.name ∉ post.map (·.fn.name))
    {xs : Tup Val s.fn.as} {m : Mem 64} {Q : Post s.fn.rs} {X : XPost}
    (h : Env.InductiveWp5.envFold Γ₀ (pre ++ s :: post) s.fn.name s.fn.as s.fn.rs xs m Q X) :
    ∃ Q' : Post s.fn.rs,
      s.mkSpec (Env.InductiveWp5.envFold Γ₀ pre) xs m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  rw [envFoldI_append_cons,
    Env.InductiveWp5.envFold_notin _ post s.fn.name s.fn.as s.fn.rs hni] at h
  dsimp only [Env.InductiveWp5.envBind] at h
  simp only [and_self, ↓reduceDIte] at h
  exact h

private theorem envFold_enter_i {Γ₀ : Env} {pre post : List Env.InductiveWp5.EnvStep}
    {s : Env.InductiveWp5.EnvStep}
    (hni : s.fn.name ∉ post.map (·.fn.name))
    {xs : Tup Val s.fn.as} {m : Mem 64} {Q : Post s.fn.rs} {X : XPost}
    (h : s.mkSpec (Env.InductiveWp5.envFold Γ₀ pre) xs m Q (fun _ _ _ _ => False)) :
    Env.InductiveWp5.envFold Γ₀ (pre ++ s :: post) s.fn.name s.fn.as s.fn.rs xs m Q X := by
  rw [envFoldI_append_cons,
    Env.InductiveWp5.envFold_notin _ post s.fn.name s.fn.as s.fn.rs hni]
  dsimp only [Env.InductiveWp5.envBind]
  simp only [and_self, ↓reduceDIte]
  exact ⟨Q, h, fun _ _ hx => hx⟩

public section

/-! ## 1. Real Compiled `lkAddDeclIndFullEnv` Prefix Environments & Exact Unwrap/Enter -/

/-- Exact `24`-step prefix of `lkIndNestedAllEnv` (just before `lk_env_add_inductive`). -/
@[expose] def lkIndNestedPre24 (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) : Env :=
  Env.InductiveNestedWp2.envFold (lkIndNestedBaseEnv (lkFullLayer1Env Γext Ψ ro))
    ((lkIndNestedAllSteps (Ψ ro)).take 24)

/-- Exact `23`-step prefix of `lkIndNestedAllEnv` (just before `lean__env_add_inductive`). -/
@[expose] def lkIndNestedPre23 (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) : Env :=
  Env.InductiveNestedWp2.envFold (lkIndNestedBaseEnv (lkFullLayer1Env Γext Ψ ro))
    ((lkIndNestedAllSteps (Ψ ro)).take 23)

/-- Exact `k`-step prefix of `lkIndFullEnv` inside `lkFullLayer1Env` (`k ≤ 43`). -/
@[expose] def lkIndPreK (k : Nat) (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) : Env :=
  Env.InductiveWp5.envFold (lkIndBaseEnv (lkFullBase0Env Γext)) ((lkIndSteps (Ψ ro)).take k)

/-- Unwrap `"lk_env_add_inductive"` from real compiled `609`-fn `lkAddDeclIndFullEnv` directly to
`lkEnvAddInductiveSpec (cSpec (lkIndNestedPre24 ...) "lean__env_add_inductive" t5 tExpV)`. -/
theorem lkAddDeclIndFullEnv_unwrap_env_add_inductive {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (h : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive"
      [i64, i64, i64, i64, i64] [i32]
      (rt, pool, envPtr, declPtr, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post [i32],
      lkEnvAddInductiveSpec
        (cSpec (lkIndNestedPre24 Γext Ψ ro) "lean__env_add_inductive" t5 tExpV)
        (rt, pool, envPtr, declPtr, opsPtr, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hniTail : "lk_env_add_inductive" ∉
      (lkQuotAddDeclCoreSteps (lkFullLayer3Base Γext Ψ ro) (Ψ ro)).map (·.fn.name) := by
    have hEq : (lkQuotAddDeclCoreSteps (lkFullLayer3Base Γext Ψ ro) (Ψ ro)).map (·.fn.name) =
        lkQuotAddDeclTailFns.map Fn.name := by
      change (lkQuotAddDeclCoreSteps _ _).map (Fn.name ∘ Env.InductiveNestedWp2.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; decide
  dsimp only [lkAddDeclIndFullEnv] at h
  rw [Env.InductiveNestedWp2.envFold_notin _ _ "lk_env_add_inductive" _ _ hniTail] at h
  rcases h with ⟨Q1, X1, hL2, hQ1, hX1⟩
  have hL2N : lkIndNestedAllEnv (lkFullLayer1Env Γext Ψ ro) Ψ ro "lk_env_add_inductive"
      [i64, i64, i64, i64, i64] [i32] (rt, pool, envPtr, declPtr, opsPtr, ()) m Q1 X1 := by
    rcases hL2 with hL1 | hN
    · exact False.elim (layer1_empty_on_indNested (by decide) hL1)
    · exact hN
  have hsp : lkIndNestedAllSteps (Ψ ro) =
      (lkIndNestedAllSteps (Ψ ro)).take 24 ++
      [⟨lk_env_add_inductive, fun Γc =>
        lkEnvAddInductiveSpec (cSpec Γc "lean__env_add_inductive" t5 tExpV)⟩] := rfl
  dsimp only [lkIndNestedAllEnv] at hL2N
  rw [hsp] at hL2N
  obtain ⟨Q', hSpec, hQ'⟩ := envFold_extract_n (by decide) hL2N
  exact ⟨Q', hSpec, fun r m' hq => hQ1 r m' (hQ' r m' hq)⟩

/-- Enter `"lk_env_add_inductive"` in real compiled `609`-fn `lkAddDeclIndFullEnv` directly from
`lkEnvAddInductiveSpec (cSpec (lkIndNestedPre24 ...) "lean__env_add_inductive" t5 tExpV)`. -/
theorem lkAddDeclIndFullEnv_enter_env_add_inductive {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkEnvAddInductiveSpec
      (cSpec (lkIndNestedPre24 Γext Ψ ro) "lean__env_add_inductive" t5 tExpV)
      (rt, pool, envPtr, declPtr, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive"
      [i64, i64, i64, i64, i64] [i32]
      (rt, pool, envPtr, declPtr, opsPtr, ()) m Q X := by
  have hniTail : "lk_env_add_inductive" ∉
      (lkQuotAddDeclCoreSteps (lkFullLayer3Base Γext Ψ ro) (Ψ ro)).map (·.fn.name) := by
    have hEq : (lkQuotAddDeclCoreSteps (lkFullLayer3Base Γext Ψ ro) (Ψ ro)).map (·.fn.name) =
        lkQuotAddDeclTailFns.map Fn.name := by
      change (lkQuotAddDeclCoreSteps _ _).map (Fn.name ∘ Env.InductiveNestedWp2.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; decide
  dsimp only [lkAddDeclIndFullEnv]
  rw [Env.InductiveNestedWp2.envFold_notin _ _ "lk_env_add_inductive" _ _ hniTail]
  refine ⟨Q, fun _ _ _ _ => False, Or.inr ?_, fun _ _ hq => hq, fun _ _ _ _ hf => False.elim hf⟩
  have hsp : lkIndNestedAllSteps (Ψ ro) =
      (lkIndNestedAllSteps (Ψ ro)).take 24 ++
      [⟨lk_env_add_inductive, fun Γc =>
        lkEnvAddInductiveSpec (cSpec Γc "lean__env_add_inductive" t5 tExpV)⟩] := rfl
  dsimp only [lkIndNestedAllEnv]; rw [hsp]
  exact envFold_enter_n (by decide) h

/-- Unwrap `"lean__env_add_inductive"` inside `lkIndNestedPre24` directly to
`lkLeanEnvAddInductiveSpec (lkIndNestedPre23 Γext Ψ ro)`. -/
theorem lkIndNestedPre24_unwrap_lean_env_add_inductive {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {m : Mem 64} {Q : Post tExpV} {X : XPost}
    (h : lkIndNestedPre24 Γext Ψ ro "lean__env_add_inductive" t5 tExpV
      (rt, pool, envPtr, declPtr, opsPtr, ()) m Q X) :
    ∃ Q' : Post tExpV,
      lkLeanEnvAddInductiveSpec (lkIndNestedPre23 Γext Ψ ro)
        (rt, pool, envPtr, declPtr, opsPtr, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp : (lkIndNestedAllSteps (Ψ ro)).take 24 =
      (lkIndNestedAllSteps (Ψ ro)).take 23 ++
      [⟨lean__env_add_inductive, lkLeanEnvAddInductiveSpec⟩] := rfl
  dsimp only [lkIndNestedPre24] at h; rw [hsp] at h
  exact envFold_extract_n (by decide) h

/-- Enter `"lean__env_add_inductive"` inside `lkIndNestedPre24` directly from
`lkLeanEnvAddInductiveSpec (lkIndNestedPre23 Γext Ψ ro)`. -/
theorem lkIndNestedPre24_enter_lean_env_add_inductive {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {m : Mem 64} {Q : Post tExpV} {X : XPost}
    (h : lkLeanEnvAddInductiveSpec (lkIndNestedPre23 Γext Ψ ro)
      (rt, pool, envPtr, declPtr, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkIndNestedPre24 Γext Ψ ro "lean__env_add_inductive" t5 tExpV
      (rt, pool, envPtr, declPtr, opsPtr, ()) m Q X := by
  have hsp : (lkIndNestedAllSteps (Ψ ro)).take 24 =
      (lkIndNestedAllSteps (Ψ ro)).take 23 ++
      [⟨lean__env_add_inductive, lkLeanEnvAddInductiveSpec⟩] := rfl
  dsimp only [lkIndNestedPre24]; rw [hsp]
  exact envFold_enter_n (by decide) h

/-- Unwrap `"lean__add_inductive_core"` inside `lkIndNestedPre23` directly to
`lkAddInductiveCoreSpec` over real compiled `lkIndPreK 41` (`lk_ind_state_new` +
`lean__add_inductive_fn__run`)! -/
theorem lkIndNestedPre23_unwrap_add_inductive_core {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr declPtr nnested opsPtr : BitVec 64} {m : Mem 64} {Q : Post tExpV}
    (h : lkIndNestedPre23 Γext Ψ ro "lean__add_inductive_core" t6 tExpV
      (rt, pool, envPtr, declPtr, nnested, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post tExpV,
      lkAddInductiveCoreSpec
        (cSpec (lkIndPreK 41 Γext Ψ ro) "lk_ind_state_new" t6 t1)
        (cSpec (lkIndPreK 41 Γext Ψ ro) "lean__add_inductive_fn__run" t2 tExpV)
        (rt, pool, envPtr, declPtr, nnested, opsPtr, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hni23 : "lean__add_inductive_core" ∉
      ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) := by
    have hEq : ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) =
        (lkIndNested_fns.take 23).map Fn.name := by
      change ((lkIndNestedAllSteps (Ψ ro)).take 23).map
        (Fn.name ∘ Env.InductiveNestedWp2.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; decide
  dsimp only [lkIndNestedPre23] at h
  rw [Env.InductiveNestedWp2.envFold_notin _ _ "lean__add_inductive_core" t6 tExpV hni23] at h
  rcases h with ⟨Q1, ⟨_, hL1⟩, hQ1⟩
  have hI : lkIndFullEnv (lkFullBase0Env Γext) Ψ ro "lean__add_inductive_core" t6 tExpV
      (rt, pool, envPtr, declPtr, nnested, opsPtr, ()) m Q1 (fun _ _ _ _ => False) := by
    rcases hL1 with hb0 | hI'
    · exact False.elim (base0_empty_on_indRem37 (by decide) hb0)
    · exact hI'
  have hsp : lkIndSteps (Ψ ro) =
      (lkIndSteps (Ψ ro)).take 41 ++
      ⟨lean__add_inductive_core, fun Γ =>
        lkAddInductiveCoreSpec (cSpec Γ "lk_ind_state_new" t6 t1)
          (cSpec Γ "lean__add_inductive_fn__run" t2 tExpV)⟩ ::
      [⟨lk_ind_add_core, fun Γ =>
        lkIndAddCoreSpec (cSpec Γ "lean__add_inductive_core" t6 tExpV)⟩] := rfl
  dsimp only [lkIndFullEnv] at hI; rw [hsp] at hI
  obtain ⟨Q', hSpec, hQ'⟩ := envFold_extract_i (by decide) hI
  exact ⟨Q', hSpec, fun r m' hq => hQ1 r m' (hQ' r m' hq)⟩

/-- Enter `"lean__add_inductive_core"` inside `lkIndNestedPre23` directly from
`lkAddInductiveCoreSpec` over `lkIndPreK 41`! -/
theorem lkIndNestedPre23_enter_add_inductive_core {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr declPtr nnested opsPtr : BitVec 64} {m : Mem 64} {Q : Post tExpV} {X : XPost}
    (h : lkAddInductiveCoreSpec
      (cSpec (lkIndPreK 41 Γext Ψ ro) "lk_ind_state_new" t6 t1)
      (cSpec (lkIndPreK 41 Γext Ψ ro) "lean__add_inductive_fn__run" t2 tExpV)
      (rt, pool, envPtr, declPtr, nnested, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkIndNestedPre23 Γext Ψ ro "lean__add_inductive_core" t6 tExpV
      (rt, pool, envPtr, declPtr, nnested, opsPtr, ()) m Q X := by
  have hni23 : "lean__add_inductive_core" ∉
      ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) := by
    have hEq : ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) =
        (lkIndNested_fns.take 23).map Fn.name := by
      change ((lkIndNestedAllSteps (Ψ ro)).take 23).map
        (Fn.name ∘ Env.InductiveNestedWp2.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; decide
  dsimp only [lkIndNestedPre23]
  rw [Env.InductiveNestedWp2.envFold_notin _ _ "lean__add_inductive_core" t6 tExpV hni23]
  refine ⟨Q, ⟨by decide, Or.inr ?_⟩, fun _ _ hq => hq⟩
  have hsp : lkIndSteps (Ψ ro) =
      (lkIndSteps (Ψ ro)).take 41 ++
      ⟨lean__add_inductive_core, fun Γ =>
        lkAddInductiveCoreSpec (cSpec Γ "lk_ind_state_new" t6 t1)
          (cSpec Γ "lean__add_inductive_fn__run" t2 tExpV)⟩ ::
      [⟨lk_ind_add_core, fun Γ =>
        lkIndAddCoreSpec (cSpec Γ "lean__add_inductive_core" t6 tExpV)⟩] := rfl
  dsimp only [lkIndFullEnv]; rw [hsp]
  exact envFold_enter_i (by decide) h

/-- Unwrap `"lean__add_inductive_fn__run"` inside `lkIndPreK 41` directly to
`lkAddIndRunSpec (lkIndPreK 40 Γext Ψ ro)` (ALL 13 stages of `add_inductive_fn::run()`!). -/
theorem lkIndPre41_unwrap_add_ind_run {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt self : BitVec 64} {m : Mem 64} {Q : Post tExpV} {X : XPost}
    (h : lkIndPreK 41 Γext Ψ ro "lean__add_inductive_fn__run" t2 tExpV (rt, self, ()) m Q X) :
    ∃ Q' : Post tExpV,
      lkAddIndRunSpec (lkIndPreK 40 Γext Ψ ro) (rt, self, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp : (lkIndSteps (Ψ ro)).take 41 =
      (lkIndSteps (Ψ ro)).take 40 ++ [⟨lean__add_inductive_fn__run, lkAddIndRunSpec⟩] := rfl
  dsimp only [lkIndPreK] at h; rw [hsp] at h
  exact envFold_extract_i (by decide) h

/-- Enter `"lean__add_inductive_fn__run"` inside `lkIndPreK 41` directly from
`lkAddIndRunSpec (lkIndPreK 40 Γext Ψ ro)`. -/
theorem lkIndPre41_enter_add_ind_run {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt self : BitVec 64} {m : Mem 64} {Q : Post tExpV} {X : XPost}
    (h : lkAddIndRunSpec (lkIndPreK 40 Γext Ψ ro) (rt, self, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 41 Γext Ψ ro "lean__add_inductive_fn__run" t2 tExpV (rt, self, ()) m Q X := by
  have hsp : (lkIndSteps (Ψ ro)).take 41 =
      (lkIndSteps (Ψ ro)).take 40 ++ [⟨lean__add_inductive_fn__run, lkAddIndRunSpec⟩] := rfl
  dsimp only [lkIndPreK]; rw [hsp]
  exact envFold_enter_i (by decide) h

/-- Generic `lkIndPreK` postcondition monotonicity (preserving any `X`). -/
theorem lkIndPreK_post_mono (k : Nat) (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    {f : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q1 Q2 : Post bs} {X : XPost}
    (h : lkIndPreK k Γext Ψ ro f as bs xs m Q1 X) (hi : ∀ r m', Q1 r m' → Q2 r m') :
    lkIndPreK k Γext Ψ ro f as bs xs m Q2 X := by
  have hfold : ∀ (ss : List Env.InductiveWp5.EnvStep) (Γ0 : Env),
      (∀ g a b y m0 Qa Qb X0, Γ0 g a b y m0 Qa X0 →
        (∀ r m', Qa r m' → Qb r m') → Γ0 g a b y m0 Qb X0) →
      ∀ g a b y m0 Qa Qb X0, Env.InductiveWp5.envFold Γ0 ss g a b y m0 Qa X0 →
        (∀ r m', Qa r m' → Qb r m') → Env.InductiveWp5.envFold Γ0 ss g a b y m0 Qb X0 := by
    intro ss; induction ss with
    | nil => intro Γ0 h0; exact h0
    | cons s rest ih =>
      intro Γ0 h0
      refine ih _ fun g a b y m0 Qa Qb X0 hg hq => ?_
      dsimp only [Env.InductiveWp5.envBind] at hg ⊢
      by_cases hc : g = s.fn.name ∧ a = s.fn.as ∧ b = s.fn.rs
      · rcases hc with ⟨rfl, rfl, rfl⟩
        simp only [and_self, ↓reduceDIte] at hg ⊢
        rcases hg with ⟨Q', hs', hQ'⟩
        exact ⟨Q', hs', fun r m' hx => hq r m' (hQ' r m' hx)⟩
      · rw [dite_eq_right hc] at hg ⊢
        exact h0 g a b y m0 Qa Qb X0 hg hq
  refine hfold ((lkIndSteps (Ψ ro)).take k) (lkIndBaseEnv (lkFullBase0Env Γext))
    (fun g a b y m0 Qa Qb X0 hg hq => ?_) f as bs xs m Q1 Q2 X h hi
  dsimp only [lkIndBaseEnv] at hg ⊢
  by_cases h1 : g ∈ lkIndOwnNames
  · rw [ite_eq_left h1] at hg; exact False.elim hg
  rw [ite_eq_right h1] at hg ⊢
  by_cases h2 : g ∈ lkIndWp4CertMod.fns.map Fn.name
  · rw [ite_eq_left h2] at hg ⊢
    rcases hg with ⟨Q', X', h', hQ', hX'⟩
    exact ⟨Q', X', h', fun r m' hx => hq r m' (hQ' r m' hx), hX'⟩
  · rw [ite_eq_right h2] at hg ⊢
    rcases hg with ⟨Q', h', hQ'⟩
    exact ⟨Q', h', fun r m' hx => hq r m' (hQ' r m' hx)⟩

/-- Direct step extraction for `"lk_ind_state_new"` (step 13) inside `lkIndPreK 41`. -/
theorem lkIndPre41_unwrap_state_new {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr declPtr nnested opsPtr : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : lkIndPreK 41 Γext Ψ ro "lk_ind_state_new" t6 [i64]
      (rt, pool, envPtr, declPtr, nnested, opsPtr, ()) m Q X) :
    ∃ Q' : Post [i64],
      lkIndStateNewSpec (lkIndPreK 13 Γext Ψ ro)
        (rt, pool, envPtr, declPtr, nnested, opsPtr, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp : (lkIndSteps (Ψ ro)).take 41 =
      (lkIndSteps (Ψ ro)).take 13 ++
      ⟨lk_ind_state_new, lkIndStateNewSpec⟩ :: ((lkIndSteps (Ψ ro)).take 41).drop 14 := rfl
  dsimp only [lkIndPreK] at h; rw [hsp] at h
  exact envFold_extract_i (by rw [lkIndSteps_drop_take_names]; decide) h

/-- Direct step extraction for `"lk_ind_check_dup_lparams"` (in `lkIndWp4CertEnv`) from
`lkIndPreK 40`. -/
theorem lkIndPre40_unwrap_check_dup_lparams {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {pool lpsPtr : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkIndPreK 40 Γext Ψ ro "lk_ind_check_dup_lparams" t2 [i32] (pool, lpsPtr, ()) m Q X) :
    ∃ Q' : Post [i32],
      lkIndCheckDupLParamsSpec (pool, lpsPtr, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hni40 : "lk_ind_check_dup_lparams" ∉ ((lkIndSteps (Ψ ro)).take 40).map (·.fn.name) := by
    rw [lkIndSteps_take_names]; decide
  dsimp only [lkIndPreK] at h
  rw [Env.InductiveWp5.envFold_notin _ _ "lk_ind_check_dup_lparams" t2 [i32] hni40] at h
  dsimp only [lkIndBaseEnv] at h
  rw [ite_eq_right (by decide), ite_eq_left (by decide)] at h
  rcases h with ⟨Q1, X1, hW4, hQ1, _⟩
  have hAt : ∀ {pre post : List SpecEntry} {e : SpecEntry} {xs : Tup Val e.as} {m0 : Mem 64}
      {Q0 : Post e.rs} {X0 : XPost}, e.name ∉ pre.map (·.name) →
      Env.ofTable (pre ++ e :: post) e.name e.as e.rs xs m0 Q0 X0 → e.eff xs m0 Q0 X0 := by
    intro pre; induction pre with
    | nil =>
      intro post e xs m0 Q0 X0 _ ht
      rcases ht with ⟨⟨_, _, _⟩, hc⟩ | ⟨hne, _⟩
      · exact hc
      · exact False.elim (hne ⟨rfl, rfl, rfl⟩)
    | cons a as ih =>
      intro post e xs m0 Q0 X0 hni ht
      rcases ht with ⟨⟨h1, _, _⟩, _⟩ | ⟨_, h2⟩
      · exact False.elim (hni (by simp [h1]))
      · exact ih (fun hm => hni (List.mem_cons_of_mem _ hm)) h2
  have hNotin : ∀ {tbl : List SpecEntry} {f : Sym} {as bs : List Ty} {xs : Tup Val as}
      {m0 : Mem 64} {Q0 : Post bs} {X0 : XPost},
      f ∉ tbl.map (·.name) → Env.ofTable tbl f as bs xs m0 Q0 X0 → False := by
    intro tbl; induction tbl with
    | nil => intro _ _ _ _ _ _ _ _ ht; exact ht
    | cons e es ih =>
      intro f as bs xs m0 Q0 X0 hni ht
      rcases ht with ⟨⟨h1, _, _⟩, _⟩ | ⟨_, h2⟩
      · exact hni (by simp [h1])
      · exact ih (fun hm => hni (List.mem_cons_of_mem _ hm)) h2
  have hApp : ∀ {t1 t2 : List SpecEntry} {f : Sym} {as bs : List Ty} {xs : Tup Val as} {m0 : Mem 64}
      {Q0 : Post bs} {X0 : XPost}, Env.ofTable (t1 ++ t2) f as bs xs m0 Q0 X0 →
      Env.ofTable t1 f as bs xs m0 Q0 X0 ∨ Env.ofTable t2 f as bs xs m0 Q0 X0 := by
    intro t1; induction t1 with
    | nil => intro _ _ _ _ _ _ _ _ ht; exact Or.inr ht
    | cons e es ih =>
      intro t2 f as bs xs m0 Q0 X0 ht
      rcases ht with h1 | ⟨hne, h2⟩
      · exact Or.inl (Or.inl h1)
      · rcases ih h2 with h1' | h2'
        · exact Or.inl (Or.inr ⟨hne, h1'⟩)
        · exact Or.inr h2'
  dsimp only [lkIndWp4CertEnv, lkIndWp4CertSpecs, lkIndWpCertSpecs, lkIndCoreCertSpecs] at hW4
  rcases hApp hW4 with hW3 | hO4
  · rcases hApp hW3 with hW2 | hO3
    · rcases hApp hW2 with hW1 | hDeps
      · rcases hApp hW1 with hCore | hIC
        · exact False.elim (hNotin (by decide) hCore)
        · have hsp : lkIndCoreOwnSpecs = lkIndCoreOwnSpecs.take 4 ++
              [⟨"lk_ind_check_dup_lparams", [i64, i64], [i32], lkIndCheckDupLParamsSpec, false⟩] :=
            rfl
          rw [hsp] at hIC
          exact ⟨Q1, hAt (by decide) hIC, hQ1⟩
      · exact False.elim (hNotin (by decide) hDeps)
    · exact False.elim (hNotin (by decide) hO3)
  · exact False.elim (hNotin (by decide) hO4)

/-- Direct step extraction for all 6 `lean__add_inductive_fn__*` TC indirect-call wrappers inside
`lkIndPreK 40` (indices `16..21` of `lkIndSteps (Ψ ro)`): exposes exact `lkIndTcExpr5Spec`,
`lkIndTcCheckSpec`, and `lkIndTcIsDefEqSpec` calls into `Ψ ro`! -/
theorem lkIndPre40_unwrap_tc_ops {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} :
    (∀ {rt st t m Q X},
      lkIndPreK 40 Γext Ψ ro "lean__add_inductive_fn__whnf" t3 tExpE (rt, st, t, ()) m Q X →
      ∃ Q', lkIndTcExpr5Spec (Ψ ro) 0#64 14#32 (rt, st, t, ()) m Q' (fun _ _ _ _ => False) ∧
        ∀ r m', Q' r m' → Q r m') ∧
    (∀ {rt st t m Q X},
      lkIndPreK 40 Γext Ψ ro "lean__add_inductive_fn__infer_type" t3 tExpE (rt, st, t, ()) m Q X →
      ∃ Q', lkIndTcExpr5Spec (Ψ ro) 8#64 14#32 (rt, st, t, ()) m Q' (fun _ _ _ _ => False) ∧
        ∀ r m', Q' r m' → Q r m') ∧
    (∀ {rt st t lps m Q X},
      lkIndPreK 40 Γext Ψ ro "lean__add_inductive_fn__tc_check" t4 tExpE
        (rt, st, t, lps, ()) m Q X →
      ∃ Q', lkIndTcCheckSpec (Ψ ro) (rt, st, t, lps, ()) m Q' (fun _ _ _ _ => False) ∧
        ∀ r m', Q' r m' → Q r m') ∧
    (∀ {rt st t m Q X},
      lkIndPreK 40 Γext Ψ ro "lean__add_inductive_fn__ensure_sort" t3 tExpE
        (rt, st, t, ()) m Q X →
      ∃ Q', lkIndTcExpr5Spec (Ψ ro) 24#64 9#32 (rt, st, t, ()) m Q' (fun _ _ _ _ => False) ∧
        ∀ r m', Q' r m' → Q r m') ∧
    (∀ {rt st t m Q X},
      lkIndPreK 40 Γext Ψ ro "lean__add_inductive_fn__ensure_type" t3 tExpE
        (rt, st, t, ()) m Q X →
      ∃ Q', lkIndTcExpr5Spec (Ψ ro) 32#64 9#32 (rt, st, t, ()) m Q' (fun _ _ _ _ => False) ∧
        ∀ r m', Q' r m' → Q r m') ∧
    (∀ {rt st t1 t2 m Q X},
      lkIndPreK 40 Γext Ψ ro "lean__add_inductive_fn__is_def_eq" t4 [.bool, .bool, i32]
        (rt, st, t1, t2, ()) m Q X →
      ∃ Q', lkIndTcIsDefEqSpec (Ψ ro) (rt, st, t1, t2, ()) m Q' (fun _ _ _ _ => False) ∧
        ∀ r m', Q' r m' → Q r m') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro rt st t m Q X h
    have hsp : (lkIndSteps (Ψ ro)).take 40 = (lkIndSteps (Ψ ro)).take 16 ++
        ⟨lean__add_inductive_fn__whnf, fun _ => lkIndTcExpr5Spec (Ψ ro) 0#64 14#32⟩ ::
        ((lkIndSteps (Ψ ro)).take 40).drop 17 := rfl
    dsimp only [lkIndPreK] at h; rw [hsp] at h
    exact envFold_extract_i (by rw [lkIndSteps_drop_take_names]; dsimp only; decide) h
  · intro rt st t m Q X h
    have hsp : (lkIndSteps (Ψ ro)).take 40 = (lkIndSteps (Ψ ro)).take 17 ++
        ⟨lean__add_inductive_fn__infer_type, fun _ => lkIndTcExpr5Spec (Ψ ro) 8#64 14#32⟩ ::
        ((lkIndSteps (Ψ ro)).take 40).drop 18 := rfl
    dsimp only [lkIndPreK] at h; rw [hsp] at h
    exact envFold_extract_i (by rw [lkIndSteps_drop_take_names]; dsimp only; decide) h
  · intro rt st t lps m Q X h
    have hsp : (lkIndSteps (Ψ ro)).take 40 = (lkIndSteps (Ψ ro)).take 18 ++
        ⟨lean__add_inductive_fn__tc_check, fun _ => lkIndTcCheckSpec (Ψ ro)⟩ ::
        ((lkIndSteps (Ψ ro)).take 40).drop 19 := rfl
    dsimp only [lkIndPreK] at h; rw [hsp] at h
    exact envFold_extract_i (by rw [lkIndSteps_drop_take_names]; dsimp only; decide) h
  · intro rt st t m Q X h
    have hsp : (lkIndSteps (Ψ ro)).take 40 = (lkIndSteps (Ψ ro)).take 19 ++
        ⟨lean__add_inductive_fn__ensure_sort, fun _ => lkIndTcExpr5Spec (Ψ ro) 24#64 9#32⟩ ::
        ((lkIndSteps (Ψ ro)).take 40).drop 20 := rfl
    dsimp only [lkIndPreK] at h; rw [hsp] at h
    exact envFold_extract_i (by rw [lkIndSteps_drop_take_names]; dsimp only; decide) h
  · intro rt st t m Q X h
    have hsp : (lkIndSteps (Ψ ro)).take 40 = (lkIndSteps (Ψ ro)).take 20 ++
        ⟨lean__add_inductive_fn__ensure_type, fun _ => lkIndTcExpr5Spec (Ψ ro) 32#64 9#32⟩ ::
        ((lkIndSteps (Ψ ro)).take 40).drop 21 := rfl
    dsimp only [lkIndPreK] at h; rw [hsp] at h
    exact envFold_extract_i (by rw [lkIndSteps_drop_take_names]; dsimp only; decide) h
  · intro rt st t1 t2 m Q X h
    have hsp : (lkIndSteps (Ψ ro)).take 40 = (lkIndSteps (Ψ ro)).take 21 ++
        ⟨lean__add_inductive_fn__is_def_eq, fun _ => lkIndTcIsDefEqSpec (Ψ ro)⟩ ::
        ((lkIndSteps (Ψ ro)).take 40).drop 22 := rfl
    dsimp only [lkIndPreK] at h; rw [hsp] at h
    exact envFold_extract_i (by rw [lkIndSteps_drop_take_names]; dsimp only; decide) h

/-- Direct step extraction for `"lk_env_update_clean_induct_block"` (in `Γext`) from
`lkIndPreK 40`. -/
theorem lkIndPre40_unwrap_update_clean_block {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {rt pool envPtr addD addSz : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    {X : XPost}
    (h : lkIndPreK 40 Γext Ψ ro "lk_env_update_clean_induct_block" t5 [i32]
      (rt, pool, envPtr, addD, addSz, ()) m Q X) :
    ∃ Q' : Post [i32],
      Γext "lk_env_update_clean_induct_block" t5 [i32]
        (rt, pool, envPtr, addD, addSz, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hni40 : "lk_env_update_clean_induct_block" ∉
      ((lkIndSteps (Ψ ro)).take 40).map (·.fn.name) := by
    rw [lkIndSteps_take_names]; decide
  dsimp only [lkIndPreK] at h
  rw [Env.InductiveWp5.envFold_notin _ _ "lk_env_update_clean_induct_block" t5 [i32] hni40] at h
  dsimp only [lkIndBaseEnv] at h
  rw [ite_eq_right (by decide), ite_eq_right (by decide)] at h
  rcases h with ⟨Q1, hb0, hQ1⟩
  rcases hb0 with hc | hs | hl | hq | ha | hi | ⟨_, hext⟩
  · exact False.elim (not_in_ofTable_b Core.FullCert.lkCoreFullCertSpecs_sigs (by decide) hc)
  · exact False.elim
      (not_in_ofTable_b Env.Std3CleanCacheWp.lkStd3CleanFlagsCertSpecs_sigs (by decide) hs)
  · exact False.elim
      (not_in_ofTable_b TypeChecker.LocalCtxProofs.lkLocalCtxValidateCertSpecs_sigs (by decide) hl)
  · exact False.elim (not_in_ofTable_b lkQuotBuildCertSpecs_sigs (by decide) hq)
  · exact False.elim (not_in_ofTable_b lkAddDeclChecksCertSpecs_sigs (by decide) ha)
  · exact False.elim (not_in_ofTable_b lkIndWp4CertSpecs_sigs (by decide) hi)
  · exact ⟨Q1, hext, hQ1⟩

/-! ## 2. Exact Phase-1 Post-Guards Specification (`lkPhase1PostGuardsSpec`) -/

/-- **Exact Phase-1 Post-Guards Specification (`lkPhase1PostGuardsSpec`)**:
the exact CPS continuation of `lk_env_add_inductive` / `lean__env_add_inductive` after passing all
Phase-1 entry guards (`rt/env/ops/decl ≠ 0`, non-scalar `decl`, `kind = 6`, scalar `nparams`,
`lean__precheck_decl` ok, `lk_nested_state_new` non-null `st`, `elim_nested_inductive_fn__run`
succeeding with `decl'` and `*(st + 184#64) = 0#64`!): runs `lean__add_inductive_core` at
`nnested = 0#64`, followed by `lk_dec(rt, decl')` and `lk_nested_state_destroy(st, 0#32)`. -/
@[expose] def lkPhase1PostGuardsSpec (Γc : Env)
    (rt pool envPtr st decl' opsPtr : BitVec 64) (m : Mem 64) (Q : Post [i32]) : Prop :=
  cCall Γc "lean__add_inductive_core" t6 tExpV
    (rt, pool, envPtr, decl', 0#64, opsPtr, ())
    (fun (okC, errC, ()) m8 =>
      cDec Γc rt decl' (cCall0 Γc "lk_nested_state_destroy" [i64, i32] (st, 0#32, ())
        (fun m9 => Q (if okC = false then errC else 0#32, ()) m9)) m8) m

theorem lkPhase1PostGuardsSpec_mono {Γc : Env}
    {rt pool envPtr st decl' opsPtr : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i32]}
    (h : lkPhase1PostGuardsSpec Γc rt pool envPtr st decl' opsPtr m Q1)
    (hi : ∀ r m', Q1 r m' → Q2 r m') :
    lkPhase1PostGuardsSpec Γc rt pool envPtr st decl' opsPtr m Q2 :=
  cCall_mono h fun ⟨_, _, ⟨⟩⟩ _ h8 =>
    cCall_mono h8 fun _ _ h9 =>
      cCall_mono h9 fun _ m10 hq => hi _ m10 hq

/-- **Phase-1 Guards-to-PostGuards Factorization (`lkEnvAddInductive_phase1_postGuards_split`)**:
walks `lkEnvAddInductiveSpec (lkLeanEnvAddInductiveSpec Γc)` through every Phase-1 guard branch
using `LkIndPhase1NestedWrapFaithful`: every guard failure returns `rc ≠ 0#32`, and the sole
`nnested = 0#64` success branch enters `lkPhase1PostGuardsSpec Γc` directly! -/
theorem lkEnvAddInductive_phase1_postGuards_split {Γc : Env} {den : LkHeapDen}
    {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {NestedStateFor : BitVec 64 → Mem 64 → Prop}
    {OwnedDeclFor : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {rt pool envPtr declPtr indOpsPtr : BitVec 64} {lkenv : LkEnv}
    {tys : List LkInductiveType} {m : Mem 64} {Q Q' : Post [i32]}
    (hWrap : LkIndPhase1NestedWrapFaithful Γc den DenIndDecl NestedStateFor OwnedDeclFor
      rt pool envPtr declPtr indOpsPtr lkenv tys)
    (hDen : den.denEnv m envPtr lkenv)
    (hDecl : DenIndDecl m declPtr)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hErr : ∀ e m', e ≠ 0#32 → Q (e, ()) m' → Q' (e, ()) m')
    (hPost : ∀ {st decl' : BitVec 64} {m7 : Mem 64},
      den.denEnv m7 envPtr lkenv →
      DenIndDecl m7 decl' →
      OwnedDeclFor st decl' m7 →
      lkPhase1PostGuardsSpec Γc rt pool envPtr st decl' indOpsPtr m7 Q →
      lkPhase1PostGuardsSpec Γc rt pool envPtr st decl' indOpsPtr m7 Q')
    (hSpec : lkEnvAddInductiveSpec (lkLeanEnvAddInductiveSpec Γc)
      (rt, pool, envPtr, declPtr, indOpsPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkEnvAddInductiveSpec (lkLeanEnvAddInductiveSpec Γc)
      (rt, pool, envPtr, declPtr, indOpsPtr, ()) m Q' (fun _ _ _ _ => False) := by
  dsimp only [lkEnvAddInductiveSpec, lkCps] at hSpec ⊢
  by_cases hrt : rt = 0#64
  · rw [ite_eq_left hrt] at hSpec ⊢; exact hErr 2#32 m (by decide) hSpec
  rw [ite_eq_right hrt] at hSpec ⊢
  dsimp only [lkLeanEnvAddInductiveSpec] at hSpec ⊢
  by_cases hnull : envPtr = 0#64 ∨ indOpsPtr = 0#64 ∨ declPtr = 0#64
  · rw [ite_eq_left hnull] at hSpec ⊢; exact hErr 2#32 m (by decide) hSpec
  rw [ite_eq_right hnull] at hSpec ⊢
  refine cCall_mono (hWrap.is_scalar_pres hDen hDecl hSpec)
    fun ⟨isSc, ⟨⟩⟩ m1 ⟨h1, hD1, hDc1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases hsc : isSc ≠ 0#32
  · rw [ite_eq_left hsc] at h1 ⊢; exact hErr 2#32 m1 (by decide) h1
  rw [ite_eq_right hsc] at h1 ⊢
  refine cCall_mono (hWrap.decl_kind_pres hD1 hDc1 h1)
    fun ⟨dk, ⟨⟩⟩ m2 ⟨h2, hD2, hDc2⟩ => ?_
  dsimp only at h2 ⊢
  by_cases hdk : dk ≠ 6#32
  · rw [ite_eq_left hdk] at h2 ⊢; exact hErr 2#32 m2 (by decide) h2
  rw [ite_eq_right hdk] at h2 ⊢
  refine cCall_mono (hWrap.decl_nparams_pres hD2 hDc2 h2)
    fun ⟨npP, ⟨⟩⟩ m2b ⟨h2b, hD2b, hDc2b⟩ => ?_
  refine cCall_mono (hWrap.is_scalar_pres hD2b hDc2b h2b)
    fun ⟨npSc, ⟨⟩⟩ m3 ⟨h3, hD3, hDc3⟩ => ?_
  dsimp only at h3 ⊢
  by_cases hnp : npSc = 0#32
  · rw [ite_eq_left hnp] at h3 ⊢; exact hErr 2#32 m3 (by decide) h3
  rw [ite_eq_right hnp] at h3 ⊢
  refine cCall_mono (hWrap.precheck_pres hD3 hDc3 h3)
    fun ⟨okPre, errPre, ⟨⟩⟩ m4 ⟨h4, hPreE, hD4, hDc4⟩ => ?_
  dsimp only at h4 ⊢
  by_cases hop : okPre = false
  · rw [ite_eq_left hop] at h4 ⊢; exact hErr errPre m4 (hPreE hop) h4
  rw [ite_eq_right hop] at h4 ⊢
  refine cCall_mono (hWrap.state_new_pres hD4 hDc4 h4)
    fun ⟨st, ⟨⟩⟩ m5 ⟨h5, hSt5⟩ => ?_
  dsimp only at h5 ⊢
  by_cases hst : st = 0#64
  · rw [ite_eq_left hst] at h5 ⊢; exact hErr 1#32 m5 (by decide) h5
  rw [ite_eq_right hst] at h5 ⊢
  obtain ⟨hD5, hNst5⟩ := hSt5 hst
  refine cCall_mono (hWrap.elim_run_phase1 hD5 hNst5 hNonNest h5)
    fun ⟨okR, decl', errR, ⟨⟩⟩ m6 ⟨h6, hRunE, hRunOk⟩ => ?_
  dsimp only at h6 ⊢
  by_cases hor : okR = false
  · rw [ite_eq_left hor] at h6 ⊢
    exact cCall_mono h6 fun _ m7 hq => hErr errR m7 (hRunE hor) hq
  rw [ite_eq_right hor] at h6 ⊢
  have horT : okR = true := by cases okR with | false => exact absurd rfl hor | true => rfl
  obtain ⟨hD6, hDecl', hOwn6, hNn0⟩ := hRunOk horT
  rcases h6 with ⟨nn, Rnn, hmNn, h7⟩
  refine ⟨nn, Rnn, hmNn, ?_⟩
  have hnnEq : nn = 0#64 := hNn0 nn Rnn hmNn
  dsimp only at h7 ⊢
  rw [ite_eq_left hnnEq] at h7 ⊢
  have hConv : ∀ (K : Post [i32]),
      cCall Γc "lean__add_inductive_core" t6 tExpV (rt, pool, envPtr, decl', 0#64, indOpsPtr, ())
        (fun (okC, errC, ()) m8 =>
          cDec Γc rt decl' (cCall0 Γc "lk_nested_state_destroy" [i64, i32] (st, 0#32, ())
            (fun m9 => if okC = false then K (errC, ()) m9 else K (0#32, ()) m9)) m8) m6 ↔
      lkPhase1PostGuardsSpec Γc rt pool envPtr st decl' indOpsPtr m6 K := by
    intro K; constructor <;> intro hK <;>
    exact cCall_mono hK fun ⟨okC, errC, ⟨⟩⟩ _ h8 =>
      cCall_mono h8 fun _ _ h9 =>
        cCall_mono h9 fun _ m10 hq => by
          cases okC <;> simpa using hq
  exact (hConv Q').mpr (hPost hD6 hDecl' hOwn6 ((hConv Q).mp h7))

/-! ## 3. Pure Phase-1 Stage-to-CIC Bridges (`LkIndPhase1RunFacts`) & `WFStd3CastB[7]` -/

/-- **Pure Semantic Evidence Produced by the 12 Stages of `add_inductive_fn::run()`**:
bundles the exact declarative facts established stage-by-stage by `lk_ind_check_dup_lparams`
(Stage 1), `check_inductive_types` (Stage 2), `init_projs_eta` (Stage 3), `lk_ind_init_k_target`
(Stage 4), `lk_ind_check_large_elim` (Stage 5), `lk_ind_init_elim_level` (Stage 6),
`check_constructors` (Stage 7), `declare_inductive_types` (Stage 8), `declare_constructors`
(Stage 9), `mk_rec_infos` (Stage 10), `declare_recursors` (Stage 11), and `check_recursors`
(Stage 12)! -/
structure LkIndPhase1RunFacts (InBound : Nat → Prop) (budSub : VBudget)
    (lkenv lkenv' : LkEnv) (env : Spec.VEnv) (lps : List LkName) (np : Nat)
    (tys : List LkInductiveType) (vd : VInductDecl) (okInd : List Nat → Prop) : Prop where
  /-- Stage 0: `ind_types.size ≠ 0`. -/
  nonempty : vd.types ≠ []
  /-- Stage 1 (`lk_ind_check_dup_lparams`): duplicate-free universe parameters. -/
  lps_nodup : lps.Nodup
  /-- Shape alignment with input `LkDecl.inductDecl lps np tys false`. -/
  uvars_eq : vd.uvars = lps.length
  nparams_eq : vd.numParams = np
  types_len : vd.types.length = tys.length
  /-- Stage 2 + 7 + 11: all declared names (`I`, `c`, `I.rec`) are pairwise distinct & fresh. -/
  level_wf : vd.level.WF vd.uvars
  names_nodup : vd.allDeclaredNames.Nodup
  names_fresh : ∀ nm ∈ vd.allDeclaredNames, env.constants nm = none
  names_match : vd.allDeclaredNames = lkInductDeclaredNames tys
  /-- Stage 2 (`check_inductive_types`): param & index telescopes well-formed. -/
  params_wf : VTelescopeWF env vd.uvars [] vd.params
  indices_wf : ∀ it ∈ vd.types, VTelescopeWF env vd.uvars vd.params.reverse it.indices
  /-- Stage 4 + 5 (`lk_ind_init_k_target`, `lk_ind_check_large_elim`): flag soundness. -/
  largeElim_iff : vd.largeElim = true ↔ vd.CanLargeElim
  isK_iff : vd.isK = true ↔ vd.IsKTarget
  /-- Stage 7 (`check_constructors`): constructor fields, universe bump, strict positivity,
  return-index typing, and no inductive occs in return indices. -/
  ctors_wf : ∀ it ∈ vd.types, ∀ c ∈ it.ctors,
    VCtorFieldsWF vd (vd.addIndTypes env) 0 vd.params.reverse c.fields c.fieldSorts ∧
    (∀ idx ∈ c.indices, vd.hasIndOcc idx = false) ∧
    VIndexArgsWF (vd.addIndTypes env) vd.uvars vd.numParams c.fields.length
      (c.fields.reverse ++ vd.params.reverse) [] c.indices it.indices
  /-- Stage 10 + 11 + 12: synthesized recursor & `VDefEq` closure. -/
  synth_closed : vd.SynthClosed
  /-- Bounded (`InBound`, e.g. `· ≤ 8`, `· ≤ 7`, or `fun _ => True`) universe-level validity. -/
  ok_valid : ∀ us, us.length = vd.uvars → okInd us →
    let v := fun i => us.getD i 0
    let budInd := addIndTypesBudget budSub vd okInd
    InBound (vd.level.eval v) ∧
    VTelescopeWFB InBound budSub env vd.uvars v [] vd.params ∧
    (∀ it ∈ vd.types, VTelescopeWFB InBound budSub env vd.uvars v vd.params.reverse it.indices) ∧
    (∀ it ∈ vd.types, ∀ c ∈ it.ctors,
      VCtorFieldsWFB InBound budInd vd (vd.addIndTypes env) v 0 vd.params.reverse
        c.fields c.fieldSorts ∧
      VIndexArgsWFB InBound budInd (vd.addIndTypes env) vd.uvars vd.numParams c.fields.length
        v (c.fields.reverse ++ vd.params.reverse) [] c.indices it.indices)
  /-- Stage 8 + 9 + 11 + 12 (`declare_*` + `check_recursors` + `add_const_tracked`):
  exact `LkEnv` metadata, preservation of existing constants, domain closure, and `TrConstVal`. -/
  quotInit_eq : lkenv'.quotInit = lkenv.quotInit
  trustLevel_eq : lkenv'.trustLevel = lkenv.trustLevel
  preserves_old : ∀ nm ci, lkenv.find? nm = some ci → lkenv'.find? nm = some ci
  domain_closed : AddInductDomainClosed lkenv lkenv' tys
  entries_ok : ∀ (d : Nat) (lkIt : LkInductiveType) (vIt : VInductType),
    tys[d]? = some lkIt → vd.types[d]? = some vIt →
    lkNameToVName lkIt.name = vIt.name ∧
    lkIt.ctors.length = vIt.ctors.length ∧
    (∃ ty' u,
      TrExprS env lkenv lps .empty lkIt.type ty' ∧
      env.IsDefEq vd.uvars [] ty' (vd.indTypeExpr vIt) (.sort u)) ∧
    (∃ iv : LkInductiveVal,
      lkenv'.find? lkIt.name = some (.inductInfo iv) ∧
      iv.toConstantVal.name = lkIt.name ∧
      iv.toConstantVal.levelParams = lps ∧
      iv.numParams = np ∧
      iv.numIndices = vIt.indices.length ∧
      iv.all = tys.map LkInductiveType.name ∧
      iv.ctors = lkIt.ctors.map LkConstructor.name ∧
      iv.numNested = 0 ∧
      iv.isRec = vd.isRec ∧
      iv.isUnsafe = false ∧
      iv.isReflexive = vd.isReflexive ∧
      TrConstVal (vd.addInduct env) lkenv' iv.toConstantVal ⟨vd.uvars, vd.indTypeExpr vIt⟩) ∧
    (∀ (ci : Nat) (lkC : LkConstructor) (vC : VInductCtor),
      lkIt.ctors[ci]? = some lkC → vIt.ctors[ci]? = some vC →
      lkNameToVName lkC.name = vC.name ∧
      (∃ cty' u,
        TrExprS (vd.addIndTypes env) lkenv' lps .empty lkC.type cty' ∧
        (vd.addIndTypes env).IsDefEq vd.uvars [] cty' (vd.ctorTypeExpr vIt vC) (.sort u)) ∧
      (∃ cv : LkConstructorVal,
        lkenv'.find? lkC.name = some (.ctorInfo cv) ∧
        cv.toConstantVal.name = lkC.name ∧
        cv.toConstantVal.levelParams = lps ∧
        cv.induct = lkIt.name ∧
        cv.cidx = ci ∧
        cv.numParams = np ∧
        cv.numFields = vC.fields.length ∧
        cv.isUnsafe = false ∧
        TrConstVal (vd.addInduct env) lkenv' cv.toConstantVal ⟨vd.uvars, vd.ctorTypeExpr vIt vC⟩)) ∧
    (∃ rv : LkRecursorVal,
      lkenv'.find? (vNameToLkName vIt.name.mkRec) = some (.recInfo rv) ∧
      rv.all = tys.map LkInductiveType.name ∧
      rv.numParams = np ∧
      rv.numIndices = vIt.indices.length ∧
      rv.numMotives = vd.types.length ∧
      rv.numMinors = vd.allCtors.length ∧
      rv.k = vd.isK ∧
      rv.isUnsafe = false ∧
      rv.rules.length = vIt.ctors.length ∧
      (∀ (ci : Nat) (lkRule : LkRecursorRule) (lkC : LkConstructor) (vC : VInductCtor),
        rv.rules[ci]? = some lkRule →
        lkIt.ctors[ci]? = some lkC →
        vIt.ctors[ci]? = some vC →
        let vRule := vd.mkRecRule (vd.minorIdxOf d ci) vC
        lkRule.ctor = lkC.name ∧
        lkRule.nfields = vRule.nfields ∧
        ∃ (rhs' rhsTy : VExpr),
          TrExprS (vd.addInduct env) lkenv' rv.toConstantVal.levelParams .empty lkRule.rhs rhs' ∧
          (vd.addInduct env).IsDefEq vd.recUvars [] rhs' vRule.rhs rhsTy) ∧
      TrConstVal (vd.addInduct env) lkenv' rv.toConstantVal ⟨vd.recUvars, vd.recTypeExpr d vIt⟩)

/-- Derive `VInductDecl.WF env vd` directly from `LkIndPhase1RunFacts`. -/
theorem lkIndPhase1RunFacts_to_vInductDecl_wf {InBound : Nat → Prop} {budSub : VBudget}
    {lkenv lkenv' : LkEnv} {env : Spec.VEnv} {lps : List LkName} {np : Nat}
    {tys : List LkInductiveType} {vd : VInductDecl} {okInd : List Nat → Prop}
    (h : LkIndPhase1RunFacts InBound budSub lkenv lkenv' env lps np tys vd okInd) :
    vd.WF env :=
  { nonempty := h.nonempty
  , level_wf := h.level_wf
  , names_nodup := h.names_nodup
  , names_fresh := h.names_fresh
  , params_wf := h.params_wf
  , indices_wf := h.indices_wf
  , ctors_wf := h.ctors_wf
  , largeElim_iff := h.largeElim_iff
  , isK_iff := h.isK_iff
  , synth_closed := h.synth_closed }

/-- Derive `InductWFB InBound budSub env vd okInd` directly from `LkIndPhase1RunFacts`. -/
theorem lkIndPhase1RunFacts_to_inductWFB {InBound : Nat → Prop} {budSub : VBudget}
    {lkenv lkenv' : LkEnv} {env : Spec.VEnv} {lps : List LkName} {np : Nat}
    {tys : List LkInductiveType} {vd : VInductDecl} {okInd : List Nat → Prop}
    (h : LkIndPhase1RunFacts InBound budSub lkenv lkenv' env lps np tys vd okInd) :
    InductWFB InBound budSub env vd okInd :=
  ⟨lkIndPhase1RunFacts_to_vInductDecl_wf h, h.ok_valid⟩

/-- Derive `AddInduct` + `AddInductDomainClosed` directly from `LkIndPhase1RunFacts`. -/
theorem lkIndPhase1RunFacts_to_addInduct {InBound : Nat → Prop} {budSub : VBudget}
    {lkenv lkenv' : LkEnv} {env : Spec.VEnv} {lps : List LkName} {np : Nat}
    {tys : List LkInductiveType} {vd : VInductDecl} {okInd : List Nat → Prop}
    (h : LkIndPhase1RunFacts InBound budSub lkenv lkenv' env lps np tys vd okInd) :
    AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
    AddInductDomainClosed lkenv lkenv' tys :=
  ⟨⟨rfl, h.lps_nodup, vd, h.uvars_eq, h.nparams_eq, h.types_len,
    .induct (lkIndPhase1RunFacts_to_vInductDecl_wf h),
    h.quotInit_eq, h.trustLevel_eq, h.preserves_old, h.entries_ok⟩,
   h.domain_closed⟩

/-- Unconditional `RespectsStdHooks` for any inductive declaration whose declared names match
`LkInductNoHookShadow tys`. -/
theorem respectsStdHooks_of_noHookShadow {tys : List LkInductiveType} {vd : VInductDecl}
    (hNoSh : LkInductNoHookShadow tys)
    (hNms : vd.allDeclaredNames = lkInductDeclaredNames tys) :
    RespectsStdHooks (.induct vd) := by
  have hNot : ∀ nm ∈ lkStdHookNames, nm ∉ declDeclaredNames (.induct vd) := fun nm hnm hm => by
    simp only [declDeclaredNames, hNms] at hm
    exact hNoSh nm hnm hm
  refine ⟨fun hm => False.elim (hNot vNameEq (by simp [lkStdHookNames]) hm),
          fun hm => False.elim (hNot vNameIff (by simp [lkStdHookNames]) hm),
          fun hm => False.elim (hNot vNameNonempty (by simp [lkStdHookNames]) hm),
          fun hm => False.elim (hNot vNameQuot (by simp [lkStdHookNames]) hm),
          fun hm => False.elim (hNot vNameQuotMk (by simp [lkStdHookNames]) hm),
          fun hm => False.elim (hNot stdFalseName (by simp [lkStdHookNames]) hm)⟩

/-- Unconditional `RespectsStdHooks` for all 4 canonical prelude inductives (`Eq`, `Iff`,
`Nonempty`, `False`). -/
theorem respectsStdHooks_canon_induct {vd : VInductDecl}
    (hmem : vd ∈ [canonEqDecl, canonIffDecl, canonNonemptyDecl, canonFalseDecl]) :
    RespectsStdHooks (.induct vd) := by
  let root : VName → Option (List UInt8) := fun n =>
    match n with
    | .anonymous => none
    | .str .anonymous s => some s
    | .str (.str .anonymous s) _ => some s
    | _ => none
  have hne : ∀ (d : VInductDecl) (t : String),
      (∀ nm ∈ declDeclaredNames (.induct d), root nm = some t.toUTF8.toList) →
      ∀ s, s ≠ t → ∀ nm ∈ declDeclaredNames (.induct d),
      root nm = some s.toUTF8.toList → False := fun d t hrt s hs nm hnm h1 => by
    rw [hrt nm hnm] at h1; injection h1 with heq
    exact hs (String.toUTF8_toList_inj heq).symm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · have hr : ∀ nm ∈ declDeclaredNames (.induct canonEqDecl),
        root nm = some "Eq".toUTF8.toList := by
      intro nm hnm
      simp only [declDeclaredNames, VInductDecl.allDeclaredNames, canonEqDecl, List.map_cons,
        List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl <;> rfl
    exact ⟨fun _ => rfl,
      fun hm => False.elim (hne _ "Eq" hr "Iff" (by decide) _ hm rfl),
      fun hm => False.elim (hne _ "Eq" hr "Nonempty" (by decide) _ hm rfl),
      fun hm => False.elim (hne _ "Eq" hr "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne _ "Eq" hr "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne _ "Eq" hr "False" (by decide) _ hm rfl)⟩
  · have hr : ∀ nm ∈ declDeclaredNames (.induct canonIffDecl),
        root nm = some "Iff".toUTF8.toList := by
      intro nm hnm
      simp only [declDeclaredNames, VInductDecl.allDeclaredNames, canonIffDecl, List.map_cons,
        List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl <;> rfl
    exact ⟨fun hm => False.elim (hne _ "Iff" hr "Eq" (by decide) _ hm rfl),
      fun _ => rfl,
      fun hm => False.elim (hne _ "Iff" hr "Nonempty" (by decide) _ hm rfl),
      fun hm => False.elim (hne _ "Iff" hr "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne _ "Iff" hr "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne _ "Iff" hr "False" (by decide) _ hm rfl)⟩
  · have hr : ∀ nm ∈ declDeclaredNames (.induct canonNonemptyDecl),
        root nm = some "Nonempty".toUTF8.toList := by
      intro nm hnm
      simp only [declDeclaredNames, VInductDecl.allDeclaredNames, canonNonemptyDecl, List.map_cons,
        List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl <;> rfl
    exact ⟨fun hm => False.elim (hne _ "Nonempty" hr "Eq" (by decide) _ hm rfl),
      fun hm => False.elim (hne _ "Nonempty" hr "Iff" (by decide) _ hm rfl),
      fun _ => rfl,
      fun hm => False.elim (hne _ "Nonempty" hr "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne _ "Nonempty" hr "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne _ "Nonempty" hr "False" (by decide) _ hm rfl)⟩
  · have hr : ∀ nm ∈ declDeclaredNames (.induct canonFalseDecl),
        root nm = some "False".toUTF8.toList := by
      intro nm hnm
      simp only [declDeclaredNames, VInductDecl.allDeclaredNames, canonFalseDecl, List.map_cons,
        List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl <;> rfl
    exact ⟨fun hm => False.elim (hne _ "False" hr "Eq" (by decide) _ hm rfl),
      fun hm => False.elim (hne _ "False" hr "Iff" (by decide) _ hm rfl),
      fun hm => False.elim (hne _ "False" hr "Nonempty" (by decide) _ hm rfl),
      fun hm => False.elim (hne _ "False" hr "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne _ "False" hr "Quot" (by decide) _ hm rfl),
      fun _ => rfl⟩

/-- Derive `RespectsStdHooks (.induct vd)` from `LkInductHookSafe` whenever `vd` either has no
hook-name collision or coincides with the canonical prelude declaration! -/
theorem lkInductHookSafe_to_respectsStdHooks {lkenv : LkEnv} {env : Spec.VEnv}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {vd : VInductDecl}
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hNms : vd.allDeclaredNames = lkInductDeclaredNames tys)
    (hCanon : ∀ vdC ∈ [canonEqDecl, canonIffDecl, canonNonemptyDecl, canonFalseDecl],
      vdC.allDeclaredNames = vd.allDeclaredNames → vd = vdC) :
    RespectsStdHooks (.induct vd) := by
  rcases hHook with hNoSh | ⟨vdC, hmem, _, _, hEqNms, _⟩
  · exact respectsStdHooks_of_noHookShadow hNoSh hNms
  · have hEq : vd = vdC := hCanon vdC hmem (hEqNms.trans hNms.symm)
    subst hEq; exact respectsStdHooks_canon_induct hmem

/-- Lift `InductWFB InBound7` directly to `InductWFB InBound8` (`fun k => k ≤ 8`). -/
theorem inductWFB_inBound7_to_inBound8 {bud : VBudget} {env : Spec.VEnv}
    {vd : VInductDecl} {okInd : List Nat → Prop}
    (h : InductWFB InBound7 bud env vd okInd) :
    InductWFB (fun k => k ≤ 8) bud env vd okInd := by
  have hIB : ∀ k, InBound7 k → k ≤ 8 := fun _ hk => Nat.le_trans hk (by decide)
  have hEqB : ∀ {b : VBudget} {e : Spec.VEnv} {U v Γ e1 e2 A},
      IsDefEqB InBound7 b e U v Γ e1 e2 A → IsDefEqB (fun k => k ≤ 8) b e U v Γ e1 e2 A := by
    intro b e U v Γ e1 e2 A hd
    induction hd with
    | bvar hl => exact .bvar hl
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
    | sortDF h1 h2 heq hb => exact .sortDF h1 h2 heq (hIB _ hb)
    | constDF hc h1 h2 w1 w2 heq hok => exact .constDF hc h1 h2 w1 w2 heq hok
    | appDF _ _ ih1 ih2 => exact .appDF ih1 ih2
    | lamDF hb _ _ ih1 ih2 => exact .lamDF (hIB _ hb) ih1 ih2
    | forallEDF hb1 hb2 _ _ ih1 ih2 => exact .forallEDF (hIB _ hb1) (hIB _ hb2) ih1 ih2
    | defeq hb _ _ ih1 ih2 => exact .defeq (hIB _ hb) ih1 ih2
    | beta hb _ _ _ ih1 ih2 ih3 => exact .beta (hIB _ hb) ih1 ih2 ih3
    | eta hb _ _ ih1 ih2 => exact .eta (hIB _ hb) ih1 ih2
    | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel ih1 ih2 ih3
    | extra hd hl hw hok => exact .extra hd hl hw hok
  have hTele : ∀ {U v Γ tele}, VTelescopeWFB InBound7 bud env U v Γ tele →
      VTelescopeWFB (fun k => k ≤ 8) bud env U v Γ tele := by
    intro U v Γ tele ht; induction ht with
    | nil => exact .nil
    | cons hb hA _ ih => exact .cons (hIB _ hb) (hEqB hA) ih
  have hFlds : ∀ {v fi Γ fs ss},
      VCtorFieldsWFB InBound7 (addIndTypesBudget bud vd okInd) vd (vd.addIndTypes env)
        v fi Γ fs ss →
      VCtorFieldsWFB (fun k => k ≤ 8) (addIndTypesBudget bud vd okInd) vd (vd.addIndTypes env)
        v fi Γ fs ss := by
    intro v fi Γ fs ss hf; induction hf with
    | nil => exact .nil
    | cons h1 h2 hb hF hpos _ ih => exact .cons h1 h2 (hIB _ hb) (hEqB hF) hpos ih
  have hIdxs : ∀ {U P F v Γ prev args Js},
      VIndexArgsWFB InBound7 (addIndTypesBudget bud vd okInd) (vd.addIndTypes env)
        U P F v Γ prev args Js →
      VIndexArgsWFB (fun k => k ≤ 8) (addIndTypesBudget bud vd okInd) (vd.addIndTypes env)
        U P F v Γ prev args Js := by
    intro U P F v Γ prev args Js hi; induction hi with
    | nil => exact .nil
    | cons ha _ ih => exact .cons (hEqB ha) ih
  refine ⟨h.wf, fun us hlen hok => ?_⟩
  obtain ⟨hL, hP, hI, hC⟩ := h.ok_valid us hlen hok
  exact ⟨hIB _ hL, hTele hP, fun it hit => hTele (hI it hit),
    fun it hit c hc => let ⟨hf, hi⟩ := hC it hit c hc; ⟨hFlds hf, hIdxs hi⟩⟩

/-- **Unified Phase-1 CIC Post-State Derivation (`Sort 0..8` `WFStd3CastB` + `TrEnvCastB` +
`EnvFreshAligned` + `DeclAddOutcomeCastB`)**:
given `AddInduct`, `AddInductDomainClosed`, `InductWFB (fun k => k ≤ 8)`, and `RespectsStdHooks`,
produces the complete 19-rule `DeclAddOutcomeCastB`! -/
theorem lkIndPhase1_to_declAddOutcomeCastB {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv lkenv' : LkEnv} {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    {isU : Bool} {vd : VInductDecl} {okInd : List Nat → Prop}
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hal : EnvFreshAligned lkenv env)
    (hadd : AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env))
    (hdom : AddInductDomainClosed lkenv lkenv' tys)
    (hwfb : InductWFB (fun k => k ≤ 8) budSub env vd okInd)
    (hstd : RespectsStdHooks (.induct vd)) :
    let budSub' := addInductBudget (InBound := fun k => k ≤ 8) budSub vd okInd
    let bud' := addInductBudget (InBound := fun k => k ≤ 8) bud vd okInd
    let env' := vd.addInduct env
    let oc' := fun I np0 ni nf nrecs curIdx =>
      oc I np0 ni nf nrecs curIdx ∨ DeclOneCtorField (.induct vd) I np0 ni nf nrecs curIdx
    DeclAddOutcomeCastB budSub bud lkenv env oc (.inductDecl lps np tys isU)
      budSub' bud' lkenv' env' oc' := by
  obtain ⟨hStep, hTr', hLE⟩ := trEnvCastB_addInduct_pres htr hadd hdom rfl hwfb hstd
  exact ⟨hTr'.wf_cast, hTr', envFreshAligned_addInduct hal hadd, hLE, vd, hadd, hStep⟩

/-- **Headroom-7 (`WFStd3CastB7` + `AddDeclCastB7`) Phase-1 CIC Post-State Derivation**:
given `WFStd3CastB7`, `TrEnvCastB`, `EnvFreshAligned`, `AddInduct`, `AddInductDomainClosed`,
headroom-7 `InductWFB InBound7`, and `RespectsStdHooks`, produces BOTH:
- `AddDeclCastB7` & `WFStd3CastB7` (headroom-7 `Sort 0..8`, `0` `OmegaInaccessible`!), AND
- `TrEnvCastB (fun k => k ≤ 8)` & `EnvFreshAligned` & `DeclAddOutcomeCastB`! -/
theorem lkIndPhase1_to_wfStd3CastB7 {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv lkenv' : LkEnv} {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    {isU : Bool} {vd : VInductDecl} {okInd : List Nat → Prop}
    (hwf7 : WFStd3CastB7 budSub bud env oc)
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hal : EnvFreshAligned lkenv env)
    (hadd : AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env))
    (hdom : AddInductDomainClosed lkenv lkenv' tys)
    (hwfb7 : InductWFB InBound7 budSub env vd okInd)
    (hstd : RespectsStdHooks (.induct vd)) :
    let budSub7' := addInductBudget (InBound := InBound7) budSub vd okInd
    let bud7' := addInductBudget (InBound := InBound7) bud vd okInd
    let budSub8' := addInductBudget (InBound := fun k => k ≤ 8) budSub vd okInd
    let bud8' := addInductBudget (InBound := fun k => k ≤ 8) bud vd okInd
    let env' := vd.addInduct env
    let oc' := fun I np0 ni nf nrecs curIdx =>
      oc I np0 ni nf nrecs curIdx ∨ DeclOneCtorField (.induct vd) I np0 ni nf nrecs curIdx
    AddDeclCastB7 budSub bud env oc (.induct vd) budSub7' bud7' env' ∧
    WFStd3CastB7 budSub7' bud7' env' oc' ∧
    DeclAddOutcomeCastB budSub bud lkenv env oc (.inductDecl lps np tys isU)
      budSub8' bud8' lkenv' env' oc' := by
  have hStep7 : AddDeclCastB7 budSub bud env oc (.induct vd)
      (addInductBudget (InBound := InBound7) budSub vd okInd)
      (addInductBudget (InBound := InBound7) bud vd okInd) (vd.addInduct env) :=
    .induct hwfb7 hstd
  have hwf7' : WFStd3CastB7
      (addInductBudget (InBound := InBound7) budSub vd okInd)
      (addInductBudget (InBound := InBound7) bud vd okInd) (vd.addInduct env) _ :=
    .decl hwf7 hStep7
  have hwfb8 := inductWFB_inBound7_to_inBound8 hwfb7
  exact ⟨hStep7, hwf7', lkIndPhase1_to_declAddOutcomeCastB htr hal hadd hdom hwfb8 hstd⟩

/-! ## 4. Honest `0`-Hypothesis Sharpness Obstructions -/

/-- **Honest Sharpness Obstruction 1 (`obstruct_flag_largeElim_false_vs_wf`, `0` hyps)**:
`Env/Inductive.lean:1825` (`lk_ind_check_large_elim`) accepts `hasLargeElim = false` on ANY
inductive (even `False : Prop`), whereas `Spec/Inductive.lean:637` (`VInductDecl.WF.largeElim_iff`)
requires the biconditional `largeElim = true ↔ CanLargeElim`! Hence `vFalseNoLE` provably refutes
`VInductDecl.WF VEnv.empty`, certifying why Phase-1 soundness requires explicit-flag alignment
(`largeElim_iff` / `isK_iff`). -/
theorem obstruct_flag_largeElim_false_vs_wf :
    let vFalseNoLE : VInductDecl := { vFalseDeclWitness with largeElim := false }
    vFalseNoLE.CanLargeElim ∧ ¬ vFalseNoLE.WF Spec.VEnv.empty := by
  dsimp only
  refine ⟨Or.inr trivial, fun hwf => ?_⟩
  have hT : ({ vFalseDeclWitness with largeElim := false } : VInductDecl).largeElim = true :=
    hwf.largeElim_iff.mpr (Or.inr trivial)
  cases hT

/-- **Honest Sharpness Obstruction 2 (`obstruct_reflexive_inductVal_realizes`, `0` hyps,
`isForall = false`)**:
`Env/Spec.lean:806` (`LkInductiveVal.Realizes`) pins `isReflexive = false` (Lean 4.38.0 binary
layout does not serialize `isReflexive`), so the concrete reflexive `ivRefl` (`isReflexive = true`)
can NEVER be realized on any `(H, P, p)`, ruling out reflexive inductives in `AddInduct`! -/
theorem obstruct_reflexive_inductVal_realizes :
    let nmRefl : LkName := .str .anonymous [82, 101, 102, 108]
    let ivRefl : LkInductiveVal :=
      { toConstantVal := ⟨nmRefl, [], .sort (.succ .zero)⟩
      , numParams := 0, numIndices := 0, all := [nmRefl], ctors := []
      , numNested := 0, isRec := true, isUnsafe := false, isReflexive := true
      , hasLargeElim := true }
    ivRefl.isReflexive = true ∧
    ¬ ∃ (H : LkHeapMap) (P : LkPersistMap) (p : BitVec 64), ivRefl.Realizes H P p := by
  dsimp only
  refine ⟨rfl, fun ⟨_, _, _, hr⟩ => ?_⟩
  exact absurd hr.1 (by decide)

end

-- Compile-time `isForall = false` guard on both `0`-hypothesis sharpness obstructions!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [``obstruct_flag_largeElim_false_vs_wf, ``obstruct_reflexive_inductVal_realizes] do
    match env.find? nm with
    | some ci =>
      let mut t := ci.type
      while t.isLet do
        match t with
        | .letE _ _ _ body _ => t := body
        | _ => break
      if ci.type.isForall || t.isForall then
        throwError "{nm} must be 0-hypothesis (isForall = false), got: {ci.type}"
    | none => throwError "{nm} not found"

/-! ## 5. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 lkIndNestedPre24
#assert_std3 lkIndNestedPre23
#assert_std3 lkIndPreK
#assert_std3 lkAddDeclIndFullEnv_unwrap_env_add_inductive
#assert_std3 lkAddDeclIndFullEnv_enter_env_add_inductive
#assert_std3 lkIndNestedPre24_unwrap_lean_env_add_inductive
#assert_std3 lkIndNestedPre24_enter_lean_env_add_inductive
#assert_std3 lkIndNestedPre23_unwrap_add_inductive_core
#assert_std3 lkIndNestedPre23_enter_add_inductive_core
#assert_std3 lkIndPre41_unwrap_add_ind_run
#assert_std3 lkIndPre41_enter_add_ind_run
#assert_std3 lkIndPreK_post_mono
#assert_std3 lkIndPre41_unwrap_state_new
#assert_std3 lkIndPre40_unwrap_check_dup_lparams
#assert_std3 lkIndPre40_unwrap_tc_ops
#assert_std3 lkIndPre40_unwrap_update_clean_block
#assert_std3 lkPhase1PostGuardsSpec
#assert_std3 lkPhase1PostGuardsSpec_mono
#assert_std3 lkEnvAddInductive_phase1_postGuards_split
#assert_std3 LkIndPhase1RunFacts
#assert_std3 lkIndPhase1RunFacts_to_vInductDecl_wf
#assert_std3 lkIndPhase1RunFacts_to_inductWFB
#assert_std3 lkIndPhase1RunFacts_to_addInduct
#assert_std3 respectsStdHooks_of_noHookShadow
#assert_std3 respectsStdHooks_canon_induct
#assert_std3 lkInductHookSafe_to_respectsStdHooks
#assert_std3 inductWFB_inBound7_to_inBound8
#assert_std3 lkIndPhase1_to_declAddOutcomeCastB
#assert_std3 lkIndPhase1_to_wfStd3CastB7
#assert_std3 obstruct_flag_largeElim_false_vs_wf
#assert_std3 obstruct_reflexive_inductVal_realizes

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
