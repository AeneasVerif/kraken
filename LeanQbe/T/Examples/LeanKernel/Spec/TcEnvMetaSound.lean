/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.TrEnv
public import LeanQbe.T.Examples.LeanKernel.Spec.Consistency
public import LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Soundness & Discharge of `TcEnvMeta` / `TcEnvMetaCastB` / `TcEnvMetaCast` (`Spec/TcEnvMetaSound`)

Architecture-free (`0` ISA imports, `<= std3`, `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`)
soundness foundation discharging declarative CIC metatheory for arbitrary well-formed `WFStd3B` /
`WFStd3StdHooks` environments **without** syntactic Church-Rosser:

1. **Unconditional Layer-1A & Layer-1B Lemmas on Original 13-Rule `VEnv`:**
   - `wf_usesOnlyDeclared`: every `VEnv.WF` environment only references declared constants,
   - `wf_pi_inv`: `env.WF → env.HasType U Γ (.forallE A B) T → ∃ uA, env.HasType U Γ A (.sort uA)`
     by pure structural induction on `VEnv.WF` + `VEnv.IsDefEq` (`0` `Π`-injectivity, `0`
     Church-Rosser),
   - `lkExprNoProj` & `trExprS_eq_of_noProj`: literal syntactic determinism (`e1 = e2`) of
     `TrExprS` on all 10 non-`.proj` constructors (`bvar`, `fvar`, `sort`, `const`, `app`, `lam`,
     `forallE`, `letE`, `lit`, `mdata`),
   - Parameterized bridges `tcEnvMeta_of_trEnvStd3_param`, `tcEnvMeta_of_trEnvStd3_noProj`,
     `tcEnvMeta_of_wfStd3B_param`, and `tcEnvMeta_of_wfStd3StdHooks_param` into
     `TypeChecker.EngineWpFullCic.TcEnvMeta`.
2. **Context Conversion & Compound `TrExprS` Coherence on 19-Rule `IsDefEqCastB`:**
   - Uses `ModelEnv`'s 3-constructor `TypeCompat` (`refl`, `sort`, inhabited 2-domain `sPi`),
     `TcEnvMetaCastCore`'s 19-rule `IsDefEqCastB` (`13` core CIC + `defeq_cast` + `ctx_conv` +
     `lam_congr_dom` + `proj_coherence_prop` + `proj_coherence_sort` + `proj_coherence_eqTy`),
     and `TcEnvMetaCastInv`'s bounded `pi_inv`/`app_inv`/`const_inv` & cumulative budgets,
   - `CtxConvCastB`, `isDefEqCastB_ctxConv`, `VLCtxEntriesDefEqCastB`, `VLCtxDefEqCastB`,
     `trProjFields_extract`, `TrProjCohB`, `trProjCoh_of_trProj_{prop,sort_nonRec,eqTy_nonRec}`,
     `TrExprSCohB`, `trExprSCohB_of_noProj`, and compound `trExprS_castB_coherent` /
     `trExprS_castB_defeq` / `trExprS_cast_defeq` covering all 11 `LkExpr` constructors including
     `.proj` nested inside `app`, `lam`, `forallE`, `letE`, `mdata`, and `.proj` (`Prop`- and
     `Sort`-projections need `0` `projTy1 ≡ projTy2`; general `Type`-valued projections of
     non-recursive fields of 1-type, 1-ctor inductives need `0` partial-app typing and
     `projTy1 ≡ projTy2 : Sort s`, since `ModelEnv`'s polymorphic `H.USetoid` retains `H.sTotal`
     for `0`-edit `ModelInd*` compatibility).
3. **Cast- & Projection-Closed Consistency Theorems:**
   - `isDefEqCastB_consistent`, unconditional bounded `Sort 0..8` `isDefEqCast_consistent_bounded`
     / `isDefEqCast_consistent_bounded_exists`, unbounded `OmegaInaccessible`
     `isDefEqCast_consistent_unbounded` / `isDefEqCast_consistent_unbounded_exists`, and Layer-1B
     `trExpr_cast_consistent_bounded` / `trExpr_cast_consistent_unbounded`.
4. **`TcEnvMetaCastB` (Bounded, `0` `OmegaInaccessible`) & `TcEnvMetaCast` (Unbounded):**
   - Clean `structure TcEnvMetaCastB` (parallel to `EngineWpFullCic.TcEnvMeta`, no unrelated
     `hFalse` parameter!) discharged unconditionally from `WFStd3B` via `tcEnvMetaCastB_of_wfStd3B`
     (and exact-budget `tcEnvMetaCastB_of_wfStd3BOneCtor`),
   - Clean `structure TcEnvMetaCast` discharged unconditionally from `WFStd3StdHooksOneCtor` /
     `WFStd3StdHooks` via `tcEnvMetaCast_of_wfStd3StdHooksOneCtor` /
     `tcEnvMetaCast_of_wfStd3StdHooks`, plus combined bounded `tcEnvMetaCast_of_wfStd3B`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic

-- Architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Spec.TcEnvMetaSound leaked arch imports: {arch.toList}"

public section

/-! ## 1. Unconditional Layer-1A `pi_inv`, `NoProj` Determinism, & Parameterized `TcEnvMeta` -/

/-- Every `VEnv.WF` environment only references declared constants. -/
theorem wf_usesOnlyDeclared {env : VEnv} (hwf : env.WF) : EnvUsesOnlyDeclared env := by
  induction hwf with
  | empty => exact envUsesOnlyDeclared_empty
  | decl _ hadd ih =>
    cases hadd with
    | ax hfresh hty _ =>
      have hu := (isDefEq_usesOnlyDeclared ih (fun _ h => False.elim (List.not_mem_nil h)) hty).1
      exact envUsesOnlyDeclared_addConstRaw ih hfresh
        (hasConst_le_env (VEnv.le_addConstRaw hfresh) hu)
    | @defn name uvars ty val _ hfresh hty hval _ _ =>
      have huT := (isDefEq_usesOnlyDeclared ih (fun _ h => False.elim (List.not_mem_nil h)) hty).1
      have huV := (isDefEq_usesOnlyDeclared ih (fun _ h => False.elim (List.not_mem_nil h)) hval).1
      have hle := VEnv.le_addConstRaw (ci := ⟨uvars, ty⟩) hfresh
      have h1 := envUsesOnlyDeclared_addConstRaw ih hfresh (hasConst_le_env hle huT)
      exact envUsesOnlyDeclared_addDefEq h1
        (by simp [VExpr.hasConst, VEnv.addConstRaw])
        (hasConst_le_env hle huV) (hasConst_le_env hle huT)
    | thm hfresh hty _ _ _ =>
      have huT := (isDefEq_usesOnlyDeclared ih (fun _ h => False.elim (List.not_mem_nil h)) hty).1
      exact envUsesOnlyDeclared_addConstRaw ih hfresh
        (hasConst_le_env (VEnv.le_addConstRaw hfresh) huT)
    | opaq hfresh hty _ _ _ =>
      have huT := (isDefEq_usesOnlyDeclared ih (fun _ h => False.elim (List.not_mem_nil h)) hty).1
      exact envUsesOnlyDeclared_addConstRaw ih hfresh
        (hasConst_le_env (VEnv.le_addConstRaw hfresh) huT)
    | quot hp => exact envUsesOnlyDeclared_addQuot hp ih
    | induct hdwf => exact envUsesOnlyDeclared_addInduct ih hdwf

/-- Side invariant on `env.defeqs`: any `Π`-headed defeq endpoint has a well-typed domain. -/
@[expose] def DefEqsPiInv (env : VEnv) : Prop :=
  ∀ df, env.defeqs df →
    (∀ A B, df.lhs = .forallE A B → ∃ uA, env.HasType df.uvars [] A (.sort uA)) ∧
    (∀ A B, df.rhs = .forallE A B → ∃ uA, env.HasType df.uvars [] A (.sort uA))

/-- Both-endpoint `Π`-domain inversion by pure structural induction on `VEnv.IsDefEq`
(`0` `Π`-injectivity, `0` Church-Rosser). -/
theorem isDefEq_pi_inv_both {env : VEnv} (hcl : env.Closed) (hdf : DefEqsPiInv env)
    {U : Nat} {Γ : List VExpr} {e1 e2 T : VExpr} (h : env.IsDefEq U Γ e1 e2 T) :
    (∀ A B, e1 = .forallE A B → ∃ uA, env.HasType U Γ A (.sort uA)) ∧
    (∀ A B, e2 = .forallE A B → ∃ uA, env.HasType U Γ A (.sort uA)) := by
  induction h with
  | bvar _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | sortDF _ _ _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | constDF _ _ _ _ _ _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | appDF _ _ _ _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | lamDF _ _ _ _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | forallEDF hA _ _ _ =>
    refine ⟨fun _ _ hc => ?_, fun _ _ hc => ?_⟩
    · injection hc with hAeq _; subst hAeq; exact ⟨_, hA.refl_l⟩
    · injection hc with hAeq _; subst hAeq; exact ⟨_, hA.refl_r⟩
  | defeq _ _ _ ihe => exact ihe
  | @beta Γ0 Adom b a _ _ _ _ ha _ ihb iha =>
    refine ⟨(fun _ _ hc => nomatch hc), fun A B hc => ?_⟩
    cases b with
    | bvar j =>
      cases j with
      | zero =>
        simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at hc
        exact iha.1 A B hc
      | succ _ =>
        simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero] at hc; cases hc
    | sort _ | const _ _ | app _ _ | lam _ _ => cases hc
    | forallE A' B' =>
      simp only [VExpr.inst] at hc
      injection hc with hAeq _; subst hAeq
      obtain ⟨uA, hA'⟩ := ihb.1 A' B' rfl
      exact ⟨uA, hA'.subst0 hcl ha⟩
  | eta _ _ ihf _ => exact ⟨(fun _ _ hc => nomatch hc), ihf.1⟩
  | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | @extra Γ0 df ls hdfMem _ hwfL =>
    have hclD := hcl.2 df hdfMem
    have hinv := hdf df hdfMem
    refine ⟨fun A B hc => ?_, fun A B hc => ?_⟩
    · cases hl : df.lhs with
      | forallE A0 B0 =>
        rw [hl] at hc; simp only [VExpr.instL] at hc
        injection hc with hAeq _; subst hAeq
        obtain ⟨uA, hA0⟩ := hinv.1 A0 B0 hl
        have hinst := hA0.instL hwfL
        have hw := hinst.weakenN (Δ := Γ0) hcl
        have hclA0 : A0.ClosedN 0 := (hl ▸ hclD.1.2).1
        have hclA : (A0.instL ls).ClosedN 0 := VExpr.closedN_instL hclA0
        simp only [List.map_nil, List.append_nil, VExpr.instL, VExpr.liftN,
          VExpr.liftN_closed hclA] at hw
        exact ⟨uA.inst ls, hw⟩
      | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ => rw [hl] at hc; cases hc
    · cases hr : df.rhs with
      | forallE A0 B0 =>
        rw [hr] at hc; simp only [VExpr.instL] at hc
        injection hc with hAeq _; subst hAeq
        obtain ⟨uA, hA0⟩ := hinv.2 A0 B0 hr
        have hinst := hA0.instL hwfL
        have hw := hinst.weakenN (Δ := Γ0) hcl
        have hclA0 : A0.ClosedN 0 := (hr ▸ hclD.2.1.2).1
        have hclA : (A0.instL ls).ClosedN 0 := VExpr.closedN_instL hclA0
        simp only [List.map_nil, List.append_nil, VExpr.instL, VExpr.liftN,
          VExpr.liftN_closed hclA] at hw
        exact ⟨uA.inst ls, hw⟩
      | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ => rw [hr] at hc; cases hc

/-- Every `VEnv.WF` environment satisfies `DefEqsPiInv`. -/
theorem wf_defeqs_pi_inv {env : VEnv} (hwf : env.WF) : DefEqsPiInv env := by
  induction hwf with
  | empty => intro _ h; exact False.elim h
  | @decl env0 env' d hwf0 hadd ih =>
    have hle := hadd.le
    cases hadd with
    | ax _ _ _ =>
      intro df hdf
      exact ⟨fun A B h => let ⟨u, hu⟩ := (ih df hdf).1 A B h; ⟨u, hu.mono_env hle⟩,
             fun A B h => let ⟨u, hu⟩ := (ih df hdf).2 A B h; ⟨u, hu.mono_env hle⟩⟩
    | defn _ _ hval _ _ =>
      intro df hdf
      rcases hdf with hdfOld | rfl
      · exact ⟨fun A B h => let ⟨u, hu⟩ := (ih df hdfOld).1 A B h; ⟨u, hu.mono_env hle⟩,
               fun A B h => let ⟨u, hu⟩ := (ih df hdfOld).2 A B h; ⟨u, hu.mono_env hle⟩⟩
      · refine ⟨(fun _ _ hc => nomatch hc), fun A B hc => ?_⟩
        obtain ⟨u, hu⟩ := (isDefEq_pi_inv_both hwf0.closed ih hval).1 A B hc
        exact ⟨u, hu.mono_env hle⟩
    | thm _ _ _ _ _ =>
      intro df hdf
      exact ⟨fun A B h => let ⟨u, hu⟩ := (ih df hdf).1 A B h; ⟨u, hu.mono_env hle⟩,
             fun A B h => let ⟨u, hu⟩ := (ih df hdf).2 A B h; ⟨u, hu.mono_env hle⟩⟩
    | opaq _ _ _ _ _ =>
      intro df hdf
      exact ⟨fun A B h => let ⟨u, hu⟩ := (ih df hdf).1 A B h; ⟨u, hu.mono_env hle⟩,
             fun A B h => let ⟨u, hu⟩ := (ih df hdf).2 A B h; ⟨u, hu.mono_env hle⟩⟩
    | quot _ =>
      intro df hdf
      rcases hdf with hdfOld | hmem
      · exact ⟨fun A B h => let ⟨u, hu⟩ := (ih df hdfOld).1 A B h; ⟨u, hu.mono_env hle⟩,
               fun A B h => let ⟨u, hu⟩ := (ih df hdfOld).2 A B h; ⟨u, hu.mono_env hle⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;>
          exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
    | induct hdwf =>
      rename_i decl
      intro df hdf
      rcases hdf with hdfOld | hmem
      · rw [addInduct_prefix_defeqs] at hdfOld
        exact ⟨fun A B h => let ⟨u, hu⟩ := (ih df hdfOld).1 A B h; ⟨u, hu.mono_env hle⟩,
               fun A B h => let ⟨u, hu⟩ := (ih df hdfOld).2 A B h; ⟨u, hu.mono_env hle⟩⟩
      · obtain ⟨⟨_, _, hL⟩, ⟨_, _, hR⟩⟩ :=
          (allDefEqs_lam_headed_and_fresh (wf_usesOnlyDeclared hwf0) hdwf).1 df hmem
        exact ⟨(fun _ _ hc => by rw [hL] at hc; cases hc),
               (fun _ _ hc => by rw [hR] at hc; cases hc)⟩

/-- **Unconditional `Π`-Domain Inversion (`wf_pi_inv`, `0` Church-Rosser):**
in ANY `VEnv.WF` environment, `Γ ⊢ (∀ x : A, B) : T` implies `∃ uA, Γ ⊢ A : Sort uA`! -/
theorem wf_pi_inv {env : VEnv} (hwf : env.WF) {U : Nat} {Γ : List VExpr}
    {A B T : VExpr} (h : env.HasType U Γ (.forallE A B) T) :
    ∃ uA, env.HasType U Γ A (.sort uA) :=
  (isDefEq_pi_inv_both hwf.closed (wf_defeqs_pi_inv hwf) h).1 A B rfl

/-- Syntactic predicate asserting that a kernel `LkExpr` contains no `.proj` subexpressions
(covers 10 of 11 `TrExprS` constructors). -/
@[expose] def lkExprNoProj : LkExpr → Prop
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => True
  | .app f a => lkExprNoProj f ∧ lkExprNoProj a
  | .lam _ ty body _ => lkExprNoProj ty ∧ lkExprNoProj body
  | .forallE _ ty body _ => lkExprNoProj ty ∧ lkExprNoProj body
  | .letE _ ty val body _ => lkExprNoProj ty ∧ lkExprNoProj val ∧ lkExprNoProj body
  | .mdata _ e => lkExprNoProj e
  | .proj _ _ _ => False

/-- Literal syntactic determinism of `TrExprS` on all `.proj`-free kernel expressions
(`0` Church-Rosser, `0` `defeq_cast`, works for any `env` and `lkenv`). -/
theorem trExprS_eq_of_noProj {env : VEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {e : LkExpr} {e1 e2 : VExpr}
    (hnp : lkExprNoProj e)
    (h1 : TrExprS env lkenv lps Δ e e1) (h2 : TrExprS env lkenv lps Δ e e2) :
    e1 = e2 := by
  induction h1 generalizing e2 with
  | bvar hl1 => cases h2 with | bvar hl2 => rw [hl1] at hl2; injection hl2
  | fvar hl1 => cases h2 with | fvar hl2 => rw [hl1] at hl2; injection hl2
  | sort hl1 => cases h2 with | sort hl2 => rw [hl1] at hl2; injection hl2 with h; rw [h]
  | const hl1 => cases h2 with | const hl2 => rw [hl1] at hl2; injection hl2 with h; rw [h]
  | app _ _ ihf iha =>
    cases h2 with | app hf2 ha2 => rw [ihf hnp.1 hf2, iha hnp.2 ha2]
  | lam _ _ iht ihb =>
    cases h2 with
    | lam ht2 hb2 =>
      have hty := iht hnp.1 ht2; subst hty; rw [ihb hnp.2 hb2]
  | forallE _ _ iht ihb =>
    cases h2 with
    | forallE ht2 hb2 =>
      have hty := iht hnp.1 ht2; subst hty; rw [ihb hnp.2 hb2]
  | letE _ _ _ _ _ iht ihv ihb =>
    cases h2 with
    | letE ht2 hv2 _ _ hb2 =>
      have hty := iht hnp.1 ht2; have hval := ihv hnp.2.1 hv2; subst hty; subst hval
      exact ihb hnp.2.2 hb2
  | lit => cases h2; rfl
  | mdata _ ih => cases h2 with | mdata hm2 => exact ih hnp hm2
  | proj _ _ _ => exact False.elim hnp

/-- Type-casting property for original 13-rule `VEnv.IsDefEq`. -/
@[expose] def DefEqCastProp (env : VEnv) : Prop :=
  ∀ {U Γ e1 e2 T1 T2},
    env.CtxWF U Γ →
    env.IsDefEq U Γ e1 e2 T1 →
    env.HasType U Γ e1 T2 →
    env.IsDefEq U Γ e1 e2 T2

/-- Projection-translation coherence property for original 13-rule `VEnv.IsDefEq`. -/
@[expose] def TrProjCoherent (env : VEnv) (lkenv : LkEnv) : Prop :=
  ∀ {lps Δ e e1 e2 T},
    env.CtxWF lps.length Δ.toVCtx →
    TrExprS env lkenv lps Δ e e1 →
    TrExprS env lkenv lps Δ e e2 →
    env.HasType lps.length Δ.toVCtx e1 T →
    env.IsDefEq lps.length Δ.toVCtx e1 e2 T

/-- Parameterized `TcEnvMeta` constructor on unmodified `VEnv.IsDefEq` from `TrEnvStd3`. -/
theorem tcEnvMeta_of_trEnvStd3_param {env : VEnv} {lkenv : LkEnv}
    {denE : BitVec 64 → LkExpr → Prop}
    (htrenv : TrEnvStd3 lkenv env) (hcast : DefEqCastProp env) (hproj : TrProjCoherent env lkenv) :
    TcEnvMeta env lkenv denE where
  closed := htrenv.env_wf.closed
  defeq_cast := fun hwf _ _ hd ht => hcast hwf hd ht
  pi_inv := fun _ _ h => wf_pi_inv htrenv.env_wf h
  tr_defeq := fun hwf _ h1 h2 ht => hproj hwf h1 h2 ht

/-- Parameterized `TcEnvMeta` constructor on unmodified `VEnv.IsDefEq` for `.proj`-free `denE`. -/
theorem tcEnvMeta_of_trEnvStd3_noProj {env : VEnv} {lkenv : LkEnv}
    {denE : BitVec 64 → LkExpr → Prop}
    (htrenv : TrEnvStd3 lkenv env)
    (hnoProj : ∀ p e, denE p e → lkExprNoProj e) (hcast : DefEqCastProp env) :
    TcEnvMeta env lkenv denE where
  closed := htrenv.env_wf.closed
  defeq_cast := fun hwf _ _ hd ht => hcast hwf hd ht
  pi_inv := fun _ _ h => wf_pi_inv htrenv.env_wf h
  tr_defeq := fun _ hd h1 h2 ht => by
    rw [← trExprS_eq_of_noProj (hnoProj _ _ hd) h1 h2]; exact ht

/-- Parameterized `TcEnvMeta` constructor for `WFStd3B` + `TrEnvStd3`. -/
theorem tcEnvMeta_of_wfStd3B_param {InBound : Nat → Prop} {bud : VBudget}
    {env : VEnv} {lkenv : LkEnv} {denE : BitVec 64 → LkExpr → Prop}
    (_hwf : WFStd3B InBound bud env) (htrenv : TrEnvStd3 lkenv env)
    (hcast : DefEqCastProp env) (hproj : TrProjCoherent env lkenv) :
    TcEnvMeta env lkenv denE :=
  tcEnvMeta_of_trEnvStd3_param htrenv hcast hproj

/-- Parameterized `TcEnvMeta` constructor for `WFStd3StdHooks` + `TrEnvStd3`. -/
theorem tcEnvMeta_of_wfStd3StdHooks_param {env : VEnv} {lkenv : LkEnv}
    {denE : BitVec 64 → LkExpr → Prop}
    (_hwf : WFStd3StdHooks env) (htrenv : TrEnvStd3 lkenv env)
    (hcast : DefEqCastProp env) (hproj : TrProjCoherent env lkenv) :
    TcEnvMeta env lkenv denE :=
  tcEnvMeta_of_trEnvStd3_param htrenv hcast hproj

/-! ## 2. Context Conversion (`CtxConvCastB`, `VLCtxDefEqCastB`) & Compound `TrExprS` Coherence -/

/-- Pointwise context conversion relation for `IsDefEqCastB` (`consEq` makes `refl` require
`0` `CtxWF`!). -/
inductive CtxConvCastB (InBound : Nat → Prop) (bud : VBudget) (env : VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (U : Nat) (v : Nat → Nat) :
    List VExpr → List VExpr → Prop where
  | nil : CtxConvCastB InBound bud env oc U v [] []
  | consEq {A : VExpr} {Γ1 Γ2 : List VExpr} :
      CtxConvCastB InBound bud env oc U v Γ1 Γ2 →
      CtxConvCastB InBound bud env oc U v (A :: Γ1) (A :: Γ2)
  | consConv {A1 A2 : VExpr} {u : VLevel} {Γ1 Γ2 : List VExpr} :
      CtxConvCastB InBound bud env oc U v Γ1 Γ2 →
      InBound (u.eval v) →
      IsDefEqCastB InBound bud env oc U v Γ1 A1 A2 (.sort u) →
      CtxConvCastB InBound bud env oc U v (A1 :: Γ1) (A2 :: Γ2)

theorem CtxConvCastB.refl {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat} :
    ∀ Γ : List VExpr, CtxConvCastB InBound bud env oc U v Γ Γ
  | [] => .nil
  | _ :: rs => .consEq (CtxConvCastB.refl rs)

private theorem isDefEqCastB_ctxConv_prefix {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    {Γ1 Γ2 : List VExpr} (hcc : CtxConvCastB InBound bud env oc U v Γ1 Γ2) :
    ∀ {pre e1 e2 T},
      IsDefEqCastB InBound bud env oc U v (pre ++ Γ1) e1 e2 T →
      IsDefEqCastB InBound bud env oc U v (pre ++ Γ2) e1 e2 T := by
  induction hcc with
  | nil => intro _ _ _ _ h; exact h
  | @consEq A Γ1' Γ2' _ ih =>
    intro pre e1 e2 T h
    have h1 : IsDefEqCastB InBound bud env oc U v ((pre ++ [A]) ++ Γ1') e1 e2 T := by
      simpa [List.append_assoc] using h
    simpa [List.append_assoc] using ih h1
  | @consConv A1 A2 _ Γ1' Γ2' _ hBu hA ih =>
    intro pre e1 e2 T h
    have h1 := IsDefEqCastB.ctx_conv hBu hA h
    have h2 : IsDefEqCastB InBound bud env oc U v ((pre ++ [A2]) ++ Γ1') e1 e2 T := by
      simpa [List.append_assoc] using h1
    simpa [List.append_assoc] using ih h2

/-- Pointwise context conversion on `IsDefEqCastB`. -/
theorem isDefEqCastB_ctxConv {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    {Γ1 Γ2 : List VExpr} {e1 e2 T : VExpr}
    (hcc : CtxConvCastB InBound bud env oc U v Γ1 Γ2)
    (h : IsDefEqCastB InBound bud env oc U v Γ1 e1 e2 T) :
    IsDefEqCastB InBound bud env oc U v Γ2 e1 e2 T :=
  isDefEqCastB_ctxConv_prefix hcc (pre := []) h

theorem CtxConvCastB.symm {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    {Γ1 Γ2 : List VExpr} (hcc : CtxConvCastB InBound bud env oc U v Γ1 Γ2) :
    CtxConvCastB InBound bud env oc U v Γ2 Γ1 := by
  induction hcc with
  | nil => exact .nil
  | consEq _ ih => exact .consEq ih
  | consConv htl hBu hA ih => exact .consConv ih hBu (.symm (isDefEqCastB_ctxConv htl hA))

/-- Pointwise definitional-equality relation on `VLCtx` entries for compound `TrExprS` coherence
(`vlamEq`/`vletEq` make `refl` require `0` `VLCtx.WF`!). -/
inductive VLCtxEntriesDefEqCastB (InBound : Nat → Prop) (bud : VBudget) (env : VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (U : Nat) (v : Nat → Nat) :
    List (Option LkName × VLocalDecl) → List (Option LkName × VLocalDecl) → Prop where
  | nil : VLCtxEntriesDefEqCastB InBound bud env oc U v [] []
  | vlamEq {fv? : Option LkName} {ty : VExpr}
      {r1 r2 : List (Option LkName × VLocalDecl)} :
      VLCtxEntriesDefEqCastB InBound bud env oc U v r1 r2 →
      VLCtxEntriesDefEqCastB InBound bud env oc U v
        ((fv?, .vlam ty) :: r1) ((fv?, .vlam ty) :: r2)
  | vlamConv {fv? : Option LkName} {ty1 ty2 : VExpr} {u : VLevel}
      {r1 r2 : List (Option LkName × VLocalDecl)} :
      VLCtxEntriesDefEqCastB InBound bud env oc U v r1 r2 →
      InBound (u.eval v) →
      IsDefEqCastB InBound bud env oc U v (vLCtxToVCtx r1) ty1 ty2 (.sort u) →
      VLCtxEntriesDefEqCastB InBound bud env oc U v
        ((fv?, .vlam ty1) :: r1) ((fv?, .vlam ty2) :: r2)
  | vletEq {fv? : Option LkName} {ty1 ty2 val : VExpr}
      {r1 r2 : List (Option LkName × VLocalDecl)} :
      VLCtxEntriesDefEqCastB InBound bud env oc U v r1 r2 →
      VLCtxEntriesDefEqCastB InBound bud env oc U v
        ((fv?, .vlet ty1 val) :: r1) ((fv?, .vlet ty2 val) :: r2)
  | vletConv {fv? : Option LkName} {ty1 ty2 val1 val2 : VExpr}
      {r1 r2 : List (Option LkName × VLocalDecl)} :
      VLCtxEntriesDefEqCastB InBound bud env oc U v r1 r2 →
      IsDefEqCastB InBound bud env oc U v (vLCtxToVCtx r1) val1 val2 ty1 →
      VLCtxEntriesDefEqCastB InBound bud env oc U v
        ((fv?, .vlet ty1 val1) :: r1) ((fv?, .vlet ty2 val2) :: r2)

/-- Pointwise definitional-equality relation on `VLCtx` contexts. -/
@[expose] def VLCtxDefEqCastB (InBound : Nat → Prop) (bud : VBudget) (env : VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (U : Nat) (v : Nat → Nat)
    (Δ1 Δ2 : VLCtx) : Prop :=
  VLCtxEntriesDefEqCastB InBound bud env oc U v Δ1.entries Δ2.entries

theorem VLCtxDefEqCastB.refl {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    (Δ : VLCtx) : VLCtxDefEqCastB InBound bud env oc U v Δ Δ := by
  cases Δ with
  | mk es =>
    induction es with
    | nil => exact .nil
    | cons p rs ih =>
      cases p with
      | mk fv? d =>
        cases d with
        | vlam ty => exact .vlamEq ih
        | vlet ty val => exact .vletEq ih

theorem VLCtxDefEqCastB.toCtxConv {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    {Δ1 Δ2 : VLCtx} (h : VLCtxDefEqCastB InBound bud env oc U v Δ1 Δ2) :
    CtxConvCastB InBound bud env oc U v Δ1.toVCtx Δ2.toVCtx := by
  dsimp only [VLCtx.toVCtx]
  induction h with
  | nil => exact .nil
  | vlamEq _ ih => exact .consEq ih
  | vlamConv _ hBu hty ih => exact .consConv ih hBu hty
  | vletEq _ ih => exact ih
  | vletConv _ _ ih => exact ih

private theorem vLCtxEntries_lookupBVar_defeq {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    {r1 r2 : List (Option LkName × VLocalDecl)}
    (h : VLCtxEntriesDefEqCastB InBound bud env oc U v r1 r2) :
    ∀ {i : Nat} {e1 e2 : VExpr},
      vLCtxLookupBVar r1 i = some e1 → vLCtxLookupBVar r2 i = some e2 →
      e1 = e2 ∨ ∃ T0, IsDefEqCastB InBound bud env oc U v (vLCtxToVCtx r1) e1 e2 T0 := by
  induction h with
  | nil => intro _ _ _ h1 _; cases h1
  | @vlamEq _ ty _ _ _ ih =>
    intro i e1 e2 h1 h2
    cases i with
    | zero =>
      simp only [vLCtxLookupBVar, Option.some.injEq] at h1 h2
      exact Or.inl (h1.symm.trans h2)
    | succ j =>
      simp only [vLCtxLookupBVar, Option.map_eq_some_iff] at h1 h2
      obtain ⟨e1', he1', rfl⟩ := h1; obtain ⟨e2', he2', rfl⟩ := h2
      rcases ih he1' he2' with rfl | ⟨T0, hd0⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨T0.liftN 1 0, hd0.liftN hcl hcur (CtxLift.zero (Δ := [ty]) rfl)⟩
  | @vlamConv _ ty1 _ _ _ _ _ _ _ ih =>
    intro i e1 e2 h1 h2
    cases i with
    | zero =>
      simp only [vLCtxLookupBVar, Option.some.injEq] at h1 h2
      exact Or.inl (h1.symm.trans h2)
    | succ j =>
      simp only [vLCtxLookupBVar, Option.map_eq_some_iff] at h1 h2
      obtain ⟨e1', he1', rfl⟩ := h1; obtain ⟨e2', he2', rfl⟩ := h2
      rcases ih he1' he2' with rfl | ⟨T0, hd0⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨T0.liftN 1 0, hd0.liftN hcl hcur (CtxLift.zero (Δ := [ty1]) rfl)⟩
  | vletEq _ ih =>
    intro i e1 e2 h1 h2
    cases i with
    | zero =>
      simp only [vLCtxLookupBVar, Option.some.injEq] at h1 h2
      exact Or.inl (h1.symm.trans h2)
    | succ j => exact ih h1 h2
  | vletConv _ hval ih =>
    intro i e1 e2 h1 h2
    cases i with
    | zero =>
      simp only [vLCtxLookupBVar, Option.some.injEq] at h1 h2
      subst h1; subst h2; exact Or.inr ⟨_, hval⟩
    | succ j => exact ih h1 h2

private theorem vLCtxEntries_lookupFVar_defeq {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    {r1 r2 : List (Option LkName × VLocalDecl)}
    (h : VLCtxEntriesDefEqCastB InBound bud env oc U v r1 r2) :
    ∀ {id : LkName} {e1 e2 : VExpr},
      vLCtxLookupFVar r1 id = some e1 → vLCtxLookupFVar r2 id = some e2 →
      e1 = e2 ∨ ∃ T0, IsDefEqCastB InBound bud env oc U v (vLCtxToVCtx r1) e1 e2 T0 := by
  induction h with
  | nil => intro _ _ _ h1 _; cases h1
  | @vlamEq fv? ty _ _ _ ih =>
    intro id e1 e2 h1 h2
    cases fv? with
    | none =>
      simp only [vLCtxLookupFVar, Option.map_eq_some_iff] at h1 h2
      obtain ⟨e1', he1', rfl⟩ := h1; obtain ⟨e2', he2', rfl⟩ := h2
      rcases ih he1' he2' with rfl | ⟨T0, hd0⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨T0.liftN 1 0, hd0.liftN hcl hcur (CtxLift.zero (Δ := [ty]) rfl)⟩
    | some fv =>
      simp only [vLCtxLookupFVar] at h1 h2
      split at h1 <;> split at h2
      · injection h1 with he1; injection h2 with he2; exact Or.inl (he1.symm.trans he2)
      · contradiction
      · contradiction
      · rw [Option.map_eq_some_iff] at h1 h2
        obtain ⟨e1', he1', rfl⟩ := h1; obtain ⟨e2', he2', rfl⟩ := h2
        rcases ih he1' he2' with rfl | ⟨T0, hd0⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨T0.liftN 1 0, hd0.liftN hcl hcur (CtxLift.zero (Δ := [ty]) rfl)⟩
  | @vlamConv fv? ty1 _ _ _ _ _ _ _ ih =>
    intro id e1 e2 h1 h2
    cases fv? with
    | none =>
      simp only [vLCtxLookupFVar, Option.map_eq_some_iff] at h1 h2
      obtain ⟨e1', he1', rfl⟩ := h1; obtain ⟨e2', he2', rfl⟩ := h2
      rcases ih he1' he2' with rfl | ⟨T0, hd0⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨T0.liftN 1 0, hd0.liftN hcl hcur (CtxLift.zero (Δ := [ty1]) rfl)⟩
    | some fv =>
      simp only [vLCtxLookupFVar] at h1 h2
      split at h1 <;> split at h2
      · injection h1 with he1; injection h2 with he2; exact Or.inl (he1.symm.trans he2)
      · contradiction
      · contradiction
      · rw [Option.map_eq_some_iff] at h1 h2
        obtain ⟨e1', he1', rfl⟩ := h1; obtain ⟨e2', he2', rfl⟩ := h2
        rcases ih he1' he2' with rfl | ⟨T0, hd0⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨T0.liftN 1 0, hd0.liftN hcl hcur (CtxLift.zero (Δ := [ty1]) rfl)⟩
  | @vletEq fv? _ _ _ _ _ _ ih =>
    intro id e1 e2 h1 h2
    cases fv? with
    | none => exact ih h1 h2
    | some fv =>
      simp only [vLCtxLookupFVar] at h1 h2
      split at h1 <;> split at h2
      · injection h1 with he1; injection h2 with he2; exact Or.inl (he1.symm.trans he2)
      · contradiction
      · contradiction
      · exact ih h1 h2
  | @vletConv fv? _ _ _ _ _ _ _ hval ih =>
    intro id e1 e2 h1 h2
    cases fv? with
    | none => exact ih h1 h2
    | some fv =>
      simp only [vLCtxLookupFVar] at h1 h2
      split at h1 <;> split at h2
      · injection h1 with he1; injection h2 with he2; subst he1; subst he2; exact Or.inr ⟨_, hval⟩
      · contradiction
      · contradiction
      · exact ih h1 h2

/-- Extract target field sort, `Prop` guard, and `IsRecProjApp` from `TrProjFields`. -/
theorem trProjFields_extract {env : VEnv} {U : Nat} {Γ : List VExpr}
    {I : VName} {ls : List VLevel} {params idxs : List VExpr} {e' : VExpr}
    {isRec : Bool} {nfields : Nat} {isPropType : Prop}
    {r : VExpr} {curIdx rem : Nat} {projE projTy : VExpr}
    (h : TrProjFields env U Γ I ls params idxs e' isRec nfields isPropType r curIdx rem
      projE projTy) :
    ∃ s : VLevel,
      env.HasType U Γ projTy (.sort s) ∧
      (isPropType → env.HasType U Γ projTy (.sort .zero)) ∧
      IsRecProjApp env U Γ I ls params idxs e' isRec nfields (curIdx + rem) s projE projTy := by
  induction h with
  | done _ hdom hprop hrec => exact ⟨_, hdom, hprop, hrec⟩
  | @stepNonDep _ _ _ c rm _ _ _ _ _ _ ih =>
    have hadd : c + 1 + rm = c + (rm + 1) := by omega
    rw [hadd] at ih; exact ih
  | @stepDep _ _ _ _ c rm _ _ _ _ _ _ _ _ _ _ ih =>
    have hadd : c + 1 + rm = c + (rm + 1) := by omega
    rw [hadd] at ih; exact ih

/-- Coherence witness for a single `.proj sname idx e` translation step under `IsDefEqCastB`
(zero partial-application typing premises; zero constant-lookup/budget premises; exact-arity
`oneCtor` `I.mkRec` projections across all 3 cases `Prop` / `Sort` / `eqTy`!). -/
@[expose] def TrProjCohB (InBound : Nat → Prop) (bud : VBudget) (env : VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (U : Nat) (v : Nat → Nat) (Γ1 Γ2 : List VExpr)
    (sname : LkName) (idx : Nat) (e1' e2' eTy1 projE1 projE2 projTy1 projTy2 : VExpr) : Prop :=
  ∃ (np ni nf nrecs : Nat) (ls1 recLs1 recLs2 : List VLevel)
      (ps1 ps2 idxs1 idxs2 fieldTys1 ihTys1 fieldTys2 ihTys2 : List VExpr)
      (m1 m2 min1 min2 : VExpr) (uTy1 : VLevel),
    let I := lkNameToVName sname
    oc I np ni nf nrecs idx ∧
    ps1.length = np ∧ idxs1.length = ni ∧ ps2.length = np ∧ idxs2.length = ni ∧
    fieldTys1.length = nf ∧ ihTys1.length = nrecs ∧
    fieldTys2.length = nf ∧ ihTys2.length = nrecs ∧
    min1 = VExpr.lams (fieldTys1 ++ ihTys1) (.bvar (ihTys1.length + (nf - 1 - idx))) ∧
    min2 = VExpr.lams (fieldTys2 ++ ihTys2) (.bvar (ihTys2.length + (nf - 1 - idx))) ∧
    projE1 = VExpr.apps (.const I.mkRec recLs1) (ps1 ++ [m1, min1] ++ idxs1 ++ [e1']) ∧
    projE2 = VExpr.apps (.const I.mkRec recLs2) (ps2 ++ [m2, min2] ++ idxs2 ++ [e2']) ∧
    HasTypeCastB InBound bud env oc U v Γ1 e1' eTy1 ∧
    InBound (uTy1.eval v) ∧
    IsDefEqCastB InBound bud env oc U v Γ1 eTy1
      (VExpr.apps (.const I ls1) (ps1 ++ idxs1)) (.sort uTy1) ∧
    HasTypeCastB InBound bud env oc U v Γ1 projE1 projTy1 ∧
    HasTypeCastB InBound bud env oc U v Γ2 projE2 projTy2 ∧
    ((HasTypeCastB InBound bud env oc U v Γ1 projTy1 (.sort .zero) ∧
      HasTypeCastB InBound bud env oc U v Γ2 projTy2 (.sort .zero)) ∨
     (∃ u1 u2 : VLevel, InBound (u1.eval v) ∧ InBound (u2.eval v) ∧
        projTy1 = .sort u1 ∧ projTy2 = .sort u2) ∨
     (∃ s : VLevel, InBound (s.eval v) ∧
        IsDefEqCastB InBound bud env oc U v Γ1 projTy1 projTy2 (.sort s)))

/-- Construct unbounded `TrProjCohB` directly from `TrProj` for any non-recursive 1-ctor structure
projecting a `Prop`-valued field (`0` `projTy1 ≡ projTy2`, `0` partial-app typing). -/
theorem trProjCoh_of_trProj_prop {env : VEnv} {lkenv : LkEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {U : Nat} {Γ1 Γ2 : List VExpr} {sname : LkName} {idx : Nat}
    {e1' e2' eTy1 eTy2 projE1 projE2 projTy1 projTy2 : VExpr}
    (heTy1 : env.HasType U Γ1 e1' eTy1)
    (hp1 : TrProj env lkenv U Γ1 sname idx e1' eTy1 projE1 projTy1)
    (hp2 : TrProj env lkenv U Γ2 sname idx e2' eTy2 projE2 projTy2)
    (h1c : ∀ iv ctorNm cv,
      lkenv.find? sname = some (.inductInfo iv) → iv.ctors = [ctorNm] →
      lkenv.find? ctorNm = some (.ctorInfo cv) →
      iv.isRec = false ∧ oc (lkNameToVName sname) iv.numParams iv.numIndices cv.numFields 0 idx)
    (hPT1 : HasTypeCast env oc U Γ1 projTy1 (.sort .zero))
    (hPT2 : HasTypeCast env oc U Γ2 projTy2 (.sort .zero)) :
    TrProjCohB (fun _ => True) VBudget.top env oc U (fun _ => 0) Γ1 Γ2
      sname idx e1' e2' eTy1 projE1 projE2 projTy1 projTy2 := by
  obtain ⟨iv1, c1, cv1, _, ls1, ps1, idxs1, uTy1, _,
    hFind1, hCtors1, hCFind1, _, _, _, _, _, _, hps1, hidxs1, hEqTy1, _, hFields1⟩ := hp1
  obtain ⟨iv2, c2, cv2, _, _, ps2, idxs2, _, _,
    hFind2, hCtors2, hCFind2, _, _, _, _, _, _, hps2, hidxs2, _, _, hFields2⟩ := hp2
  rw [hFind1] at hFind2; injection hFind2 with hInfo; injection hInfo with hivEq; subst hivEq
  rw [hCtors1] at hCtors2; injection hCtors2 with hcEq; subst hcEq
  rw [hCFind1] at hCFind2; injection hCFind2 with hCInfo; injection hCInfo with hcvEq; subst hcvEq
  obtain ⟨hNonRec, hocMem⟩ := h1c iv1 c1 cv1 hFind1 hCtors1 hCFind1
  obtain ⟨_, _, _, _, recLs1, m1, min1, _, _, fT1, iT1,
    _, _, _, _, _, _, _, _, hf1, hnr1, hmin1, hpe1, hT1⟩ := trProjFields_extract hFields1
  obtain ⟨_, _, _, _, recLs2, m2, min2, _, _, fT2, iT2,
    _, _, _, _, _, _, _, _, hf2, hnr2, hmin2, hpe2, hT2⟩ := trProjFields_extract hFields2
  have hi1Nil : iT1 = [] := hnr1 hNonRec
  have hi2Nil : iT2 = [] := hnr2 hNonRec
  simp only [Nat.zero_add] at hmin1 hmin2
  exact ⟨iv1.numParams, iv1.numIndices, cv1.numFields, 0, ls1, recLs1, recLs2,
    ps1, ps2, idxs1, idxs2, fT1, iT1, fT2, iT2, m1, m2, min1, min2, uTy1,
    hocMem, hps1, hidxs1, hps2, hidxs2, hf1, by simp [hi1Nil], hf2, by simp [hi2Nil],
    hmin1, hmin2, hpe1, hpe2, isDefEq_to_cast heTy1, trivial, isDefEq_to_cast hEqTy1,
    isDefEq_to_cast hT1, isDefEq_to_cast hT2, Or.inl ⟨hPT1, hPT2⟩⟩

/-- Construct unbounded `TrProjCohB` directly from `TrProj` for any non-recursive 1-ctor
structure projecting a `Sort`-valued field (`0` `projTy1 ≡ projTy2`, `0` partial-app typing). -/
theorem trProjCoh_of_trProj_sort_nonRec {env : VEnv} {lkenv : LkEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {U : Nat} {Γ1 Γ2 : List VExpr} {sname : LkName} {idx : Nat}
    {e1' e2' eTy1 eTy2 projE1 projE2 : VExpr} {u1 u2 : VLevel}
    (heTy1 : env.HasType U Γ1 e1' eTy1)
    (hp1 : TrProj env lkenv U Γ1 sname idx e1' eTy1 projE1 (.sort u1))
    (hp2 : TrProj env lkenv U Γ2 sname idx e2' eTy2 projE2 (.sort u2))
    (h1c : ∀ iv ctorNm cv,
      lkenv.find? sname = some (.inductInfo iv) → iv.ctors = [ctorNm] →
      lkenv.find? ctorNm = some (.ctorInfo cv) →
      iv.isRec = false ∧ oc (lkNameToVName sname) iv.numParams iv.numIndices cv.numFields 0 idx) :
    TrProjCohB (fun _ => True) VBudget.top env oc U (fun _ => 0) Γ1 Γ2
      sname idx e1' e2' eTy1 projE1 projE2 (.sort u1) (.sort u2) := by
  obtain ⟨iv1, c1, cv1, cci1, ls1, ps1, idxs1, uTy1, rF1,
    hFind1, hCtors1, hCFind1, _, _, _, _, _, _, hps1, hidxs1, hEqTy1, _, hFields1⟩ := hp1
  obtain ⟨iv2, c2, cv2, cci2, ls2, ps2, idxs2, uTy2, rF2,
    hFind2, hCtors2, hCFind2, _, _, _, _, _, _, hps2, hidxs2, _, _, hFields2⟩ := hp2
  rw [hFind1] at hFind2; injection hFind2 with hInfo; injection hInfo with hivEq; subst hivEq
  rw [hCtors1] at hCtors2; injection hCtors2 with hcEq; subst hcEq
  rw [hCFind1] at hCFind2; injection hCFind2 with hCInfo; injection hCInfo with hcvEq; subst hcvEq
  obtain ⟨hNonRec, hocMem⟩ := h1c iv1 c1 cv1 hFind1 hCtors1 hCFind1
  obtain ⟨_, _, _, rci1, recLs1, m1, min1, _, _, fT1, iT1,
    _, _, _, _, _, _, _, _, hf1, hnr1, hmin1, hpe1, hT1⟩ := trProjFields_extract hFields1
  obtain ⟨_, _, _, rci2, recLs2, m2, min2, _, _, fT2, iT2,
    _, _, _, _, _, _, _, _, hf2, hnr2, hmin2, hpe2, hT2⟩ := trProjFields_extract hFields2
  have hi1Nil : iT1 = [] := hnr1 hNonRec
  have hi2Nil : iT2 = [] := hnr2 hNonRec
  simp only [Nat.zero_add] at hmin1 hmin2
  exact ⟨iv1.numParams, iv1.numIndices, cv1.numFields, 0, ls1, recLs1, recLs2,
    ps1, ps2, idxs1, idxs2, fT1, iT1, fT2, iT2, m1, m2, min1, min2, uTy1,
    hocMem, hps1, hidxs1, hps2, hidxs2, hf1, by simp [hi1Nil], hf2, by simp [hi2Nil],
    hmin1, hmin2, hpe1, hpe2, isDefEq_to_cast heTy1, trivial, isDefEq_to_cast hEqTy1,
    isDefEq_to_cast hT1, isDefEq_to_cast hT2, Or.inr (Or.inl ⟨u1, u2, trivial, trivial, rfl, rfl⟩)⟩

/-- Construct unbounded `TrProjCohB` directly from `TrProj` for any non-recursive 1-ctor
structure projecting a general `Type`-valued field (`0` partial-app typing). -/
theorem trProjCoh_of_trProj_eqTy_nonRec {env : VEnv} {lkenv : LkEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {U : Nat} {Γ1 Γ2 : List VExpr} {sname : LkName} {idx : Nat}
    {e1' e2' eTy1 eTy2 projE1 projE2 projTy1 projTy2 : VExpr} {s : VLevel}
    (heTy1 : env.HasType U Γ1 e1' eTy1)
    (hp1 : TrProj env lkenv U Γ1 sname idx e1' eTy1 projE1 projTy1)
    (hp2 : TrProj env lkenv U Γ2 sname idx e2' eTy2 projE2 projTy2)
    (h1c : ∀ iv ctorNm cv,
      lkenv.find? sname = some (.inductInfo iv) → iv.ctors = [ctorNm] →
      lkenv.find? ctorNm = some (.ctorInfo cv) →
      iv.isRec = false ∧ oc (lkNameToVName sname) iv.numParams iv.numIndices cv.numFields 0 idx)
    (hTyEq : IsDefEqCast env oc U Γ1 projTy1 projTy2 (.sort s)) :
    TrProjCohB (fun _ => True) VBudget.top env oc U (fun _ => 0) Γ1 Γ2
      sname idx e1' e2' eTy1 projE1 projE2 projTy1 projTy2 := by
  obtain ⟨iv1, c1, cv1, cci1, ls1, ps1, idxs1, uTy1, rF1,
    hFind1, hCtors1, hCFind1, _, _, _, _, _, _, hps1, hidxs1, hEqTy1, _, hFields1⟩ := hp1
  obtain ⟨iv2, c2, cv2, cci2, ls2, ps2, idxs2, uTy2, rF2,
    hFind2, hCtors2, hCFind2, _, _, _, _, _, _, hps2, hidxs2, _, _, hFields2⟩ := hp2
  rw [hFind1] at hFind2; injection hFind2 with hInfo; injection hInfo with hivEq; subst hivEq
  rw [hCtors1] at hCtors2; injection hCtors2 with hcEq; subst hcEq
  rw [hCFind1] at hCFind2; injection hCFind2 with hCInfo; injection hCInfo with hcvEq; subst hcvEq
  obtain ⟨hNonRec, hocMem⟩ := h1c iv1 c1 cv1 hFind1 hCtors1 hCFind1
  obtain ⟨_, _, _, rci1, recLs1, m1, min1, _, _, fT1, iT1,
    _, _, _, _, _, _, _, _, hf1, hnr1, hmin1, hpe1, hT1⟩ := trProjFields_extract hFields1
  obtain ⟨_, _, _, rci2, recLs2, m2, min2, _, _, fT2, iT2,
    _, _, _, _, _, _, _, _, hf2, hnr2, hmin2, hpe2, hT2⟩ := trProjFields_extract hFields2
  have hi1Nil : iT1 = [] := hnr1 hNonRec
  have hi2Nil : iT2 = [] := hnr2 hNonRec
  simp only [Nat.zero_add] at hmin1 hmin2
  exact ⟨iv1.numParams, iv1.numIndices, cv1.numFields, 0, ls1, recLs1, recLs2,
    ps1, ps2, idxs1, idxs2, fT1, iT1, fT2, iT2, m1, m2, min1, min2, uTy1,
    hocMem, hps1, hidxs1, hps2, hidxs2, hf1, by simp [hi1Nil], hf2, by simp [hi2Nil],
    hmin1, hmin2, hpe1, hpe2, isDefEq_to_cast heTy1, trivial, isDefEq_to_cast hEqTy1,
    isDefEq_to_cast hT1, isDefEq_to_cast hT2, Or.inr (Or.inr ⟨s, trivial, hTyEq⟩)⟩

/-- Compound structural coherence witness `TrExprSCohB` across ALL 11 `LkExpr` constructors
(including `.proj` nested arbitrarily inside `app`, `lam`, `forallE`, `letE`, `mdata`, and
`.proj`) under pointwise-defeq contexts `VLCtxDefEqCastB`:
- `same`: syntactic equality `e1 = e2` (discharges every `.proj`-free expression at `Δ1 = Δ2`!),
- `bvar`/`fvar`/`sort`/`const`/`lit`/`mdata`/`app`/`forallE`: ZERO typing side-conditions,
- `lamDom`: `.lam` with `.proj` in domain only (uses `lam_congr_dom`, `0` body-typing premise!),
- `lamFull`: `.lam` with `.proj` in domain and/or body (uses `lamDF` + `ctx_conv`),
- `letEq`/`letConv`: `.letE` (`letEq` needs `0` `HasTypeCastB`; `letConv` handles `.proj` in `val`),
- `proj`: arbitrary nested `.proj` via `TrProjCohB` (`0` partial-app typing!). -/
inductive TrExprSCohB (InBound : Nat → Prop) (bud : VBudget) (env : VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (lps : List LkName) (v : Nat → Nat) :
    VLCtx → VLCtx → LkExpr → VExpr → VExpr → Prop where
  | same {Δ1 Δ2 : VLCtx} {e : LkExpr} {e1 : VExpr} :
      TrExprSCohB InBound bud env oc lkenv lps v Δ1 Δ2 e e1 e1
  | bvar {Δ1 Δ2 : VLCtx} {i : Nat} {e1 e2 : VExpr} :
      TrExprSCohB InBound bud env oc lkenv lps v Δ1 Δ2 (.bvar i) e1 e2
  | fvar {Δ1 Δ2 : VLCtx} {id : LkName} {e1 e2 : VExpr} :
      TrExprSCohB InBound bud env oc lkenv lps v Δ1 Δ2 (.fvar id) e1 e2
  | sort {Δ1 Δ2 : VLCtx} {u : LkLevel} {e1 e2 : VExpr} :
      TrExprSCohB InBound bud env oc lkenv lps v Δ1 Δ2 (.sort u) e1 e2
  | const {Δ1 Δ2 : VLCtx} {nm : LkName} {us : List LkLevel} {e1 e2 : VExpr} :
      TrExprSCohB InBound bud env oc lkenv lps v Δ1 Δ2 (.const nm us) e1 e2
  | lit {Δ1 Δ2 : VLCtx} {l : LkLiteral} {e1 e2 : VExpr} :
      TrExprSCohB InBound bud env oc lkenv lps v Δ1 Δ2 (.lit l) e1 e2
  | mdata {Δ1 Δ2 : VLCtx} {md : LkMData} {e : LkExpr} {e1 e2 : VExpr} :
      TrExprSCohB InBound bud env oc lkenv lps v Δ1 Δ2 e e1 e2 →
      TrExprSCohB InBound bud env oc lkenv lps v Δ1 Δ2 (.mdata md e) e1 e2
  | app {Δ1 Δ2 : VLCtx} {f a : LkExpr} {f1 f2 a1 a2 : VExpr} :
      TrExprSCohB InBound bud env oc lkenv lps v Δ1 Δ2 f f1 f2 →
      TrExprSCohB InBound bud env oc lkenv lps v Δ1 Δ2 a a1 a2 →
      TrExprSCohB InBound bud env oc lkenv lps v Δ1 Δ2 (.app f a) (.app f1 a1) (.app f2 a2)
  | forallE {Δ1 Δ2 : VLCtx} {nm : LkName} {ty body : LkExpr} {bi : LkBinderInfo}
      {ty1 ty2 b1 b2 : VExpr} :
      TrExprSCohB InBound bud env oc lkenv lps v Δ1 Δ2 ty ty1 ty2 →
      TrExprSCohB InBound bud env oc lkenv lps v
        (Δ1.pushLam none ty1) (Δ2.pushLam none ty2) body b1 b2 →
      TrExprSCohB InBound bud env oc lkenv lps v Δ1 Δ2
        (.forallE nm ty body bi) (.forallE ty1 b1) (.forallE ty2 b2)
  | lamDom {Δ1 Δ2 : VLCtx} {nm : LkName} {ty body : LkExpr} {bi : LkBinderInfo}
      {ty1 ty2 b : VExpr} {uA : VLevel} :
      InBound (uA.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δ1.toVCtx ty1 (.sort uA) →
      TrExprSCohB InBound bud env oc lkenv lps v Δ1 Δ2 ty ty1 ty2 →
      TrExprSCohB InBound bud env oc lkenv lps v Δ1 Δ2
        (.lam nm ty body bi) (.lam ty1 b) (.lam ty2 b)
  | lamFull {Δ1 Δ2 : VLCtx} {nm : LkName} {ty body : LkExpr} {bi : LkBinderInfo}
      {ty1 ty2 b1 b2 B : VExpr} {uA : VLevel} :
      InBound (uA.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δ1.toVCtx ty1 (.sort uA) →
      HasTypeCastB InBound bud env oc lps.length v (ty1 :: Δ1.toVCtx) b1 B →
      TrExprSCohB InBound bud env oc lkenv lps v Δ1 Δ2 ty ty1 ty2 →
      TrExprSCohB InBound bud env oc lkenv lps v
        (Δ1.pushLam none ty1) (Δ2.pushLam none ty2) body b1 b2 →
      TrExprSCohB InBound bud env oc lkenv lps v Δ1 Δ2
        (.lam nm ty body bi) (.lam ty1 b1) (.lam ty2 b2)
  | letEq {Δ1 Δ2 : VLCtx} {nm : LkName} {ty val body : LkExpr} {nd : Bool} {b1 b2 : VExpr} :
      (∀ ty1 ty2 val1 val2,
        TrExprS env lkenv lps Δ1 val val1 →
        TrExprS env lkenv lps Δ2 val val2 →
        TrExprS env lkenv lps (Δ1.pushLet none ty1 val1) body b1 →
        TrExprS env lkenv lps (Δ2.pushLet none ty2 val2) body b2 →
        val1 = val2) →
      (∀ ty1 ty2 val1,
        TrExprS env lkenv lps Δ1 val val1 →
        TrExprS env lkenv lps (Δ1.pushLet none ty1 val1) body b1 →
        TrExprS env lkenv lps (Δ2.pushLet none ty2 val1) body b2 →
        TrExprSCohB InBound bud env oc lkenv lps v
          (Δ1.pushLet none ty1 val1) (Δ2.pushLet none ty2 val1) body b1 b2) →
      TrExprSCohB InBound bud env oc lkenv lps v Δ1 Δ2 (.letE nm ty val body nd) b1 b2
  | letConv {Δ1 Δ2 : VLCtx} {nm : LkName} {ty val body : LkExpr} {nd : Bool} {b1 b2 : VExpr} :
      (∀ ty1 ty2 val1 val2,
        TrExprS env lkenv lps Δ1 val val1 →
        TrExprS env lkenv lps Δ2 val val2 →
        TrExprS env lkenv lps (Δ1.pushLet none ty1 val1) body b1 →
        TrExprS env lkenv lps (Δ2.pushLet none ty2 val2) body b2 →
        HasTypeCastB InBound bud env oc lps.length v Δ1.toVCtx val1 ty1) →
      (∀ ty1 ty2 val1 val2,
        TrExprS env lkenv lps Δ1 val val1 →
        TrExprS env lkenv lps Δ2 val val2 →
        TrExprS env lkenv lps (Δ1.pushLet none ty1 val1) body b1 →
        TrExprS env lkenv lps (Δ2.pushLet none ty2 val2) body b2 →
        TrExprSCohB InBound bud env oc lkenv lps v Δ1 Δ2 val val1 val2) →
      (∀ ty1 ty2 val1 val2,
        TrExprS env lkenv lps Δ1 val val1 →
        TrExprS env lkenv lps Δ2 val val2 →
        TrExprS env lkenv lps (Δ1.pushLet none ty1 val1) body b1 →
        TrExprS env lkenv lps (Δ2.pushLet none ty2 val2) body b2 →
        TrExprSCohB InBound bud env oc lkenv lps v
          (Δ1.pushLet none ty1 val1) (Δ2.pushLet none ty2 val2) body b1 b2) →
      TrExprSCohB InBound bud env oc lkenv lps v Δ1 Δ2 (.letE nm ty val body nd) b1 b2
  | proj {Δ1 Δ2 : VLCtx} {sname : LkName} {idx : Nat} {e : LkExpr} {projE1 projE2 : VExpr} :
      (∀ e1' e2' eTy1 eTy2 projTy1 projTy2,
        TrExprS env lkenv lps Δ1 e e1' →
        TrExprS env lkenv lps Δ2 e e2' →
        TrProj env lkenv lps.length Δ1.toVCtx sname idx e1' eTy1 projE1 projTy1 →
        TrProj env lkenv lps.length Δ2.toVCtx sname idx e2' eTy2 projE2 projTy2 →
        TrExprSCohB InBound bud env oc lkenv lps v Δ1 Δ2 e e1' e2') →
      (∀ e1' e2' eTy1 eTy2 projTy1 projTy2,
        TrExprS env lkenv lps Δ1 e e1' →
        TrExprS env lkenv lps Δ2 e e2' →
        TrProj env lkenv lps.length Δ1.toVCtx sname idx e1' eTy1 projE1 projTy1 →
        TrProj env lkenv lps.length Δ2.toVCtx sname idx e2' eTy2 projE2 projTy2 →
        TrProjCohB InBound bud env oc lps.length v Δ1.toVCtx Δ2.toVCtx
          sname idx e1' e2' eTy1 projE1 projE2 projTy1 projTy2) →
      TrExprSCohB InBound bud env oc lkenv lps v Δ1 Δ2 (.proj sname idx e) projE1 projE2

/-- Every `.proj`-free `TrExprS` pair over identical contexts satisfies `TrExprSCohB`
unconditionally! -/
theorem trExprSCohB_of_noProj {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {e : LkExpr} {e1 e2 : VExpr}
    (hnp : lkExprNoProj e)
    (h1 : TrExprS env lkenv lps Δ e e1) (h2 : TrExprS env lkenv lps Δ e e2) :
    TrExprSCohB InBound bud env oc lkenv lps v Δ Δ e e1 e2 := by
  rw [← trExprS_eq_of_noProj hnp h1 h2]
  exact .same

/-- **Compound `TrExprS` Coherence Theorem (`trExprS_castB_coherent`):**
for ANY bounded `IsDefEqCastB` judgment satisfying `DefEqsPiInvCastB`, `DefEqsAppInvCastB`, and
`DefEqsConstInvB`, any two `TrExprS` translations of `e` under pointwise-defeq contexts `Δ1 ≡ Δ2`
and `TrExprSCohB` agree definitionally across ALL 11 `LkExpr` constructors (including `.proj`
nested arbitrarily inside `app`, `lam`, `forallE`, `letE`, `mdata`, and `.proj`)! -/
theorem trExprS_castB_coherent {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
    (hcl : env.Closed) (hpi : DefEqsPiInvCastB InBound bud env oc)
    (happ : DefEqsAppInvCastB InBound bud env oc) (hconst : DefEqsConstInvB bud env)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    {Δ1 Δ2 : VLCtx} {e : LkExpr} {e1 e2 T : VExpr}
    (hΔ : VLCtxDefEqCastB InBound bud env oc lps.length v Δ1 Δ2)
    (h1 : TrExprS env lkenv lps Δ1 e e1) (h2 : TrExprS env lkenv lps Δ2 e e2)
    (hcoh : TrExprSCohB InBound bud env oc lkenv lps v Δ1 Δ2 e e1 e2)
    (ht : HasTypeCastB InBound bud env oc lps.length v Δ1.toVCtx e1 T) :
    IsDefEqCastB InBound bud env oc lps.length v Δ1.toVCtx e1 e2 T := by
  induction hcoh generalizing T with
  | same => exact ht
  | bvar =>
    cases h1 with | bvar hl1 =>
    cases h2 with | bvar hl2 =>
      rcases vLCtxEntries_lookupBVar_defeq hcl hcur hΔ hl1 hl2 with rfl | ⟨_, hd⟩
      · exact ht
      · exact .defeq_cast hd ht
  | fvar =>
    cases h1 with | fvar hl1 =>
    cases h2 with | fvar hl2 =>
      rcases vLCtxEntries_lookupFVar_defeq hcl hcur hΔ hl1 hl2 with rfl | ⟨_, hd⟩
      · exact ht
      · exact .defeq_cast hd ht
  | sort =>
    cases h1 with | sort hl1 =>
    cases h2 with | sort hl2 =>
      rw [hl1] at hl2; injection hl2 with hu; subst hu; exact ht
  | const =>
    cases h1 with | const hl1 =>
    cases h2 with | const hl2 =>
      rw [hl1] at hl2; injection hl2 with hus; subst hus; exact ht
  | lit =>
    cases h1; cases h2; exact ht
  | mdata _ ih =>
    cases h1 with | mdata h1' =>
    cases h2 with | mdata h2' =>
      exact ih hΔ h1' h2' ht
  | app _ _ ihf iha =>
    cases h1 with | app hf1 ha1 =>
    cases h2 with | app hf2 ha2 =>
      obtain ⟨A, B, hTf1, hTa1⟩ := isDefEqCastB_app_inv hcl happ hcur ht
      exact .defeq_cast (.appDF (ihf hΔ hf1 hf2 hTf1) (iha hΔ ha1 ha2 hTa1)) ht
  | forallE _ _ ihty ihb =>
    cases h1 with | forallE hty1 hb1 =>
    cases h2 with | forallE hty2 hb2 =>
      obtain ⟨uA, uB, hBuA, hBuB, hTty1, hTb1⟩ :=
        (isDefEqCastB_pi_inv_both hcl hpi hcur ht).1 _ _ rfl
      have hty := ihty hΔ hty1 hty2 hTty1
      have hb := ihb (.vlamConv hΔ hBuA hty) hb1 hb2 hTb1
      exact .defeq_cast (.forallEDF hBuA hBuB hty hb) ht
  | lamDom hBuA hTty1 _ ihty =>
    cases h1 with | lam hty1 _ =>
    cases h2 with | lam hty2 _ =>
      exact .lam_congr_dom hBuA (ihty hΔ hty1 hty2 hTty1) ht
  | lamFull hBuA hTty1 hTb1 _ _ ihty ihb =>
    cases h1 with | lam hty1 hb1 =>
    cases h2 with | lam hty2 hb2 =>
      have hty := ihty hΔ hty1 hty2 hTty1
      have hb := ihb (.vlamConv hΔ hBuA hty) hb1 hb2 hTb1
      exact .defeq_cast (.lamDF hBuA hty hb) ht
  | letEq hveq _ ihb =>
    cases h1 with | letE _ hv1 _ _ hb1 =>
    cases h2 with | letE _ hv2 _ _ hb2 =>
      have hve := hveq _ _ _ _ hv1 hv2 hb1 hb2; subst hve
      exact ihb _ _ _ hv1 hb1 hb2 (.vletEq hΔ) hb1 hb2 ht
  | letConv hvT _ _ ihv ihb =>
    cases h1 with | letE _ hv1 _ _ hb1 =>
    cases h2 with | letE _ hv2 _ _ hb2 =>
      have hval := ihv _ _ _ _ hv1 hv2 hb1 hb2 hΔ hv1 hv2 (hvT _ _ _ _ hv1 hv2 hb1 hb2)
      exact ihb _ _ _ _ hv1 hv2 hb1 hb2 (.vletConv hΔ hval) hb1 hb2 ht
  | proj _ hpc ihE =>
    cases h1 with | proj he1 _ hproj1 =>
    cases h2 with | proj he2 _ hproj2 =>
      have hcc := hΔ.toCtxConv
      obtain ⟨np, ni, nf, nrecs, ls1, recLs1, recLs2, ps1, ps2, idxs1, idxs2, fT1, iT1, fT2, iT2,
        m1, m2, min1, min2, uTy1, h1c, hps1, hidxs1, hps2, hidxs2, hf1, hir1, hf2, hir2,
        hmin1, hmin2, hpe1, hpe2, heTy1, hBu1, hEqTy1, hp1, hp2, hBranch⟩ :=
        hpc _ _ _ _ _ _ he1 he2 hproj1 hproj2
      have he12 := ihE _ _ _ _ _ _ he1 he2 hproj1 hproj2 hΔ he1 he2 heTy1
      have hp2' := isDefEqCastB_ctxConv hcc.symm hp2
      subst hpe1; subst hpe2
      rcases hBranch with ⟨hPT1, hPT2⟩ | ⟨u1, u2, hB1, hB2, rfl, rfl⟩ | ⟨s, hBs, hTyEq⟩
      · exact .defeq_cast
          (.proj_coherence_prop h1c hps1 hidxs1 hps2 hidxs2 hf1 hir1 hf2 hir2 hmin1 hmin2
            he12 hBu1 hEqTy1 hPT1 (isDefEqCastB_ctxConv hcc.symm hPT2) hp1 hp2') ht
      · exact .defeq_cast (proj_coherence_sort_of_hasType hcl happ hconst hcur
          h1c hps1 hidxs1 hps2 hidxs2 hf1 hir1 hf2 hir2 hmin1 hmin2
          he12 hBu1 hB1 hB2 hEqTy1 hp1 hp2') ht
      · exact .defeq_cast (proj_coherence_of_hasType hcl happ hconst hcur
          h1c hps1 hidxs1 hps2 hidxs2 hf1 hir1 hf2 hir2 hmin1 hmin2
          he12 hBu1 hBs hEqTy1 hTyEq hp1 hp2') ht

/-- Single-context bounded `TrExprS` coherence corollary (`Δ1 = Δ2 = Δ`). -/
theorem trExprS_castB_defeq {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
    (hcl : env.Closed) (hpi : DefEqsPiInvCastB InBound bud env oc)
    (happ : DefEqsAppInvCastB InBound bud env oc) (hconst : DefEqsConstInvB bud env)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    {Δ : VLCtx} {e : LkExpr} {e1 e2 T : VExpr}
    (h1 : TrExprS env lkenv lps Δ e e1) (h2 : TrExprS env lkenv lps Δ e e2)
    (hcoh : TrExprSCohB InBound bud env oc lkenv lps v Δ Δ e e1 e2)
    (ht : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e1 T) :
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e1 e2 T :=
  trExprS_castB_coherent hcl hpi happ hconst hcur (VLCtxDefEqCastB.refl Δ) h1 h2 hcoh ht

/-- Unbounded single-context `TrExprS` coherence for any `WFStd3StdHooksOneCtor` environment. -/
theorem trExprS_cast_defeq {env : VEnv} {lkenv : LkEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3StdHooksOneCtor env oc)
    {lps : List LkName} {Δ : VLCtx} {e : LkExpr} {e1 e2 T : VExpr}
    (h1 : TrExprS env lkenv lps Δ e e1) (h2 : TrExprS env lkenv lps Δ e e2)
    (hcoh : TrExprSCohB (fun _ => True) VBudget.top env oc lkenv lps (fun _ => 0) Δ Δ e e1 e2)
    (ht : HasTypeCast env oc lps.length Δ.toVCtx e1 T) :
    IsDefEqCast env oc lps.length Δ.toVCtx e1 e2 T := by
  obtain ⟨hpi, happ, hconst⟩ := wfStd3StdHooksOneCtor_defeqs_inv hwf
  exact trExprS_castB_defeq hwf.closed hpi happ hconst hwf.curIdx_lt h1 h2 hcoh ht

/-! ## 3. Cast- & Projection-Closed Consistency Theorems (Bounded `Sort 0..8` & Unbounded) -/

/-- **Master Cast- & Projection-Closed Semantic Consistency (`isDefEqCastB_consistent`)**:
for ANY `SemHierarchy InBound` and ANY `WFStd3BOneCtor InBound bud env oc` environment containing
`False`, no closed term inhabits `False` even under the 19-rule cast-, context-, and
projection-closed judgment `HasTypeCastB`! -/
theorem isDefEqCastB_consistent {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3BOneCtor InBound bud env oc)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ¬ ∃ t, HasTypeCastB InBound bud env oc 0 (fun _ => 0) [] t (.const stdFalseName []) := by
  obtain ⟨hcl, huses, _, M, hM, _, hhooks, hDef, h1c⟩ := wfStd3BOneCtor_model_exists H hwf
  rintro ⟨t, ht⟩
  have hFalseS : (env.constants stdFalseName).isSome = true := by rw [hFalse]; rfl
  have hSnd := ht.sound hcl huses hM hDef h1c (fun _ h => False.elim (List.not_mem_nil h)) .nil
  have hMem := hSnd.2.1.sEq_mem_left hSnd.2.2.1
  have hFalseVal : evalExpr H M (fun _ => 0) [] (.const stdFalseName []) = H.propFalse := by
    simp only [evalExpr, List.map_nil]
    exact hhooks.2.2.2.2 hFalseS
  rw [hFalseVal, SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at hMem
  exact H.not_mem_empty _ hMem

/-- **Unconditional `<= std3` Bounded-Universe Consistency of `IsDefEqCastB` (`Sort 0..8`)**:
`0` hypotheses, `0` custom axioms, `0` `sorry`, `100% <= std3`! -/
theorem isDefEqCast_consistent_bounded {bud : VBudget} {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3BOneCtor (fun k => k ≤ 8) bud env oc)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] t (.const stdFalseName []) :=
  isDefEqCastB_consistent boundedHierarchy8 hwf hFalse

/-- Existential bounded-universe (`Sort 0..8`) consistency of `IsDefEqCastB` directly on
`WFStd3B`. -/
theorem isDefEqCast_consistent_bounded_exists {bud : VBudget} {env : VEnv}
    (hwf : WFStd3B (fun k => k ≤ 8) bud env)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ∃ oc, WFStd3BOneCtor (fun k => k ≤ 8) bud env oc ∧
      ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] t
        (.const stdFalseName []) := by
  obtain ⟨oc, hoc⟩ := wfStd3B_exists_oneCtor hwf
  exact ⟨oc, hoc, isDefEqCast_consistent_bounded hoc hFalse⟩

/-- **Unbounded-Universe (`∀ u`) Consistency of `IsDefEqCast`** under `H : OmegaInaccessible`. -/
theorem isDefEqCast_consistent_unbounded (H : OmegaInaccessible)
    {env : VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3StdHooksOneCtor env oc)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ¬ ∃ t, HasTypeCast env oc 0 [] t (.const stdFalseName []) := by
  obtain ⟨_, hB⟩ := wfStd3StdHooksOneCtor_to_wfStd3BOneCtor hwf
  exact isDefEqCastB_consistent H hB hFalse

/-- Existential unbounded-universe consistency of `IsDefEqCast` directly on `WFStd3StdHooks`. -/
theorem isDefEqCast_consistent_unbounded_exists (H : OmegaInaccessible)
    {env : VEnv} (hwf : WFStd3StdHooks env)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ∃ oc, WFStd3StdHooksOneCtor env oc ∧
      ¬ ∃ t, HasTypeCast env oc 0 [] t (.const stdFalseName []) := by
  obtain ⟨oc, hoc⟩ := wfStd3StdHooks_exists_oneCtor hwf
  exact ⟨oc, hoc, isDefEqCast_consistent_unbounded H hoc hFalse⟩

/-- Layer-1B `TrExprS` + `HasTypeCastB` bounded-universe (`Sort 0..8`) consistency (`<= std3`). -/
theorem trExpr_cast_consistent_bounded {bud : VBudget} {env : VEnv} {lkenv : LkEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3BOneCtor (fun k => k ≤ 8) bud env oc)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ¬ ∃ (e : LkExpr) (t : VExpr),
      TrExprS env lkenv [] .empty e t ∧
      HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] t (.const stdFalseName []) := by
  rintro ⟨_, t, _, ht⟩
  exact isDefEqCast_consistent_bounded hwf hFalse ⟨t, ht⟩

/-- Layer-1B `TrExprS` + `HasTypeCast` unbounded-universe consistency under `OmegaInaccessible`. -/
theorem trExpr_cast_consistent_unbounded (H : OmegaInaccessible) {env : VEnv} {lkenv : LkEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3StdHooksOneCtor env oc)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ¬ ∃ (e : LkExpr) (t : VExpr),
      TrExprS env lkenv [] .empty e t ∧
      HasTypeCast env oc 0 [] t (.const stdFalseName []) := by
  rintro ⟨_, t, _, ht⟩
  exact isDefEqCast_consistent_unbounded H hwf hFalse ⟨t, ht⟩

/-! ## 4. `TcEnvMetaCastB` (Bounded) & `TcEnvMetaCast` (Unbounded) Structures & Discharges -/

/-- Universe-bounded cast-, context-, and projection-closed metatheory bundle `TcEnvMetaCastB`
parallel to `EngineWpFullCic.TcEnvMeta`, usable directly for `Sort 0..8` (`0` `OmegaInaccessible`,
`0` Church-Rosser, `0` unrelated `hFalse` requirement — consistency is kept separate!). -/
structure TcEnvMetaCastB (InBound : Nat → Prop) (bud : VBudget) (env : VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (denE : BitVec 64 → LkExpr → Prop) : Prop where
  closed : env.Closed
  embed_isDefEqB : ∀ {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr},
    IsDefEqB InBound bud env U v Γ e1 e2 A →
    IsDefEqCastB InBound bud env oc U v Γ e1 e2 A
  defeq_cast : ∀ {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {e1 e2 T1 T2 : VExpr},
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e1 e2 T1 →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e1 T2 →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e1 e2 T2
  ctx_conv : ∀ {U : Nat} {v : Nat → Nat} {Γ1 Γ2 : List VExpr} {e1 e2 T : VExpr},
    CtxConvCastB InBound bud env oc U v Γ1 Γ2 →
    IsDefEqCastB InBound bud env oc U v Γ1 e1 e2 T →
    IsDefEqCastB InBound bud env oc U v Γ2 e1 e2 T
  pi_inv : ∀ {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {A B T : VExpr},
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (.forallE A B) T →
    ∃ uA, InBound (uA.eval v) ∧
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx A (.sort uA)
  pi_inv_cod : ∀ {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {A B T : VExpr},
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (.forallE A B) T →
    ∃ uB, InBound (uB.eval v) ∧
      HasTypeCastB InBound bud env oc lps.length v (A :: Δ.toVCtx) B (.sort uB)
  app_inv : ∀ {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {f a T : VExpr},
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (.app f a) T →
    ∃ A B, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx f (.forallE A B) ∧
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a A
  tr_defeq_noProj : ∀ {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {p : BitVec 64}
      {e : LkExpr} {e1 e2 T : VExpr},
    denE p e → lkExprNoProj e →
    TrExprS env lkenv lps Δ e e1 → TrExprS env lkenv lps Δ e e2 →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e1 T →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e1 e2 T
  tr_defeq : ∀ {lps : List LkName} {v : Nat → Nat} {Δ1 Δ2 : VLCtx} {p : BitVec 64}
      {e : LkExpr} {e1 e2 T : VExpr},
    denE p e →
    VLCtxDefEqCastB InBound bud env oc lps.length v Δ1 Δ2 →
    TrExprS env lkenv lps Δ1 e e1 → TrExprS env lkenv lps Δ2 e e2 →
    TrExprSCohB InBound bud env oc lkenv lps v Δ1 Δ2 e e1 e2 →
    HasTypeCastB InBound bud env oc lps.length v Δ1.toVCtx e1 T →
    IsDefEqCastB InBound bud env oc lps.length v Δ1.toVCtx e1 e2 T
  tr_proj_prop : ∀ {U : Nat} {v : Nat → Nat} {Γ : List VExpr}
      {I : VName} {np ni nf nrecs curIdx : Nat} {ls1 recLs1 recLs2 : List VLevel}
      {ps1 ps2 idxs1 idxs2 fT1 iT1 fT2 iT2 : List VExpr}
      {m1 m2 min1 min2 e1' e2' eTy1 projTy1 projTy2 : VExpr} {uTy1 : VLevel},
    oc I np ni nf nrecs curIdx →
    ps1.length = np → idxs1.length = ni → ps2.length = np → idxs2.length = ni →
    fT1.length = nf → iT1.length = nrecs → fT2.length = nf → iT2.length = nrecs →
    min1 = VExpr.lams (fT1 ++ iT1) (.bvar (iT1.length + (nf - 1 - curIdx))) →
    min2 = VExpr.lams (fT2 ++ iT2) (.bvar (iT2.length + (nf - 1 - curIdx))) →
    IsDefEqCastB InBound bud env oc U v Γ e1' e2' eTy1 →
    InBound (uTy1.eval v) →
    IsDefEqCastB InBound bud env oc U v Γ eTy1
      (VExpr.apps (.const I ls1) (ps1 ++ idxs1)) (.sort uTy1) →
    HasTypeCastB InBound bud env oc U v Γ projTy1 (.sort .zero) →
    HasTypeCastB InBound bud env oc U v Γ projTy2 (.sort .zero) →
    HasTypeCastB InBound bud env oc U v Γ
      (VExpr.apps (.const I.mkRec recLs1) (ps1 ++ [m1, min1] ++ idxs1 ++ [e1'])) projTy1 →
    HasTypeCastB InBound bud env oc U v Γ
      (VExpr.apps (.const I.mkRec recLs2) (ps2 ++ [m2, min2] ++ idxs2 ++ [e2'])) projTy2 →
    IsDefEqCastB InBound bud env oc U v Γ
      (VExpr.apps (.const I.mkRec recLs1) (ps1 ++ [m1, min1] ++ idxs1 ++ [e1']))
      (VExpr.apps (.const I.mkRec recLs2) (ps2 ++ [m2, min2] ++ idxs2 ++ [e2'])) projTy1
  tr_proj_sort : ∀ {U : Nat} {v : Nat → Nat} {Γ : List VExpr}
      {I : VName} {np ni nf nrecs curIdx : Nat} {ls1 recLs1 recLs2 : List VLevel}
      {ps1 ps2 idxs1 idxs2 : List VExpr} {m1 m2 min1 min2 : VExpr}
      {fT1 iT1 fT2 iT2 : List VExpr} {e1' e2' eTy1 : VExpr} {uTy1 u1 u2 : VLevel},
    oc I np ni nf nrecs curIdx →
    ps1.length = np → idxs1.length = ni → ps2.length = np → idxs2.length = ni →
    fT1.length = nf → iT1.length = nrecs → fT2.length = nf → iT2.length = nrecs →
    min1 = VExpr.lams (fT1 ++ iT1) (.bvar (iT1.length + (nf - 1 - curIdx))) →
    min2 = VExpr.lams (fT2 ++ iT2) (.bvar (iT2.length + (nf - 1 - curIdx))) →
    IsDefEqCastB InBound bud env oc U v Γ e1' e2' eTy1 →
    InBound (uTy1.eval v) → InBound (u1.eval v) → InBound (u2.eval v) →
    IsDefEqCastB InBound bud env oc U v Γ eTy1
      (VExpr.apps (.const I ls1) (ps1 ++ idxs1)) (.sort uTy1) →
    HasTypeCastB InBound bud env oc U v Γ
      (VExpr.apps (.const I.mkRec recLs1) (ps1 ++ [m1, min1] ++ idxs1 ++ [e1'])) (.sort u1) →
    HasTypeCastB InBound bud env oc U v Γ
      (VExpr.apps (.const I.mkRec recLs2) (ps2 ++ [m2, min2] ++ idxs2 ++ [e2'])) (.sort u2) →
    IsDefEqCastB InBound bud env oc U v Γ
      (VExpr.apps (.const I.mkRec recLs1) (ps1 ++ [m1, min1] ++ idxs1 ++ [e1']))
      (VExpr.apps (.const I.mkRec recLs2) (ps2 ++ [m2, min2] ++ idxs2 ++ [e2'])) (.sort u1)
  tr_proj_eqTy : ∀ {U : Nat} {v : Nat → Nat} {Γ : List VExpr}
      {I : VName} {np ni nf nrecs curIdx : Nat} {ls1 recLs1 recLs2 : List VLevel}
      {ps1 ps2 idxs1 idxs2 : List VExpr} {m1 m2 min1 min2 : VExpr}
      {fT1 iT1 fT2 iT2 : List VExpr} {e1' e2' eTy1 pTy1 pTy2 : VExpr} {uTy1 s : VLevel},
    oc I np ni nf nrecs curIdx →
    ps1.length = np → idxs1.length = ni → ps2.length = np → idxs2.length = ni →
    fT1.length = nf → iT1.length = nrecs → fT2.length = nf → iT2.length = nrecs →
    min1 = VExpr.lams (fT1 ++ iT1) (.bvar (iT1.length + (nf - 1 - curIdx))) →
    min2 = VExpr.lams (fT2 ++ iT2) (.bvar (iT2.length + (nf - 1 - curIdx))) →
    IsDefEqCastB InBound bud env oc U v Γ e1' e2' eTy1 →
    InBound (uTy1.eval v) → InBound (s.eval v) →
    IsDefEqCastB InBound bud env oc U v Γ eTy1
      (VExpr.apps (.const I ls1) (ps1 ++ idxs1)) (.sort uTy1) →
    IsDefEqCastB InBound bud env oc U v Γ pTy1 pTy2 (.sort s) →
    HasTypeCastB InBound bud env oc U v Γ
      (VExpr.apps (.const I.mkRec recLs1) (ps1 ++ [m1, min1] ++ idxs1 ++ [e1'])) pTy1 →
    HasTypeCastB InBound bud env oc U v Γ
      (VExpr.apps (.const I.mkRec recLs2) (ps2 ++ [m2, min2] ++ idxs2 ++ [e2'])) pTy2 →
    IsDefEqCastB InBound bud env oc U v Γ
      (VExpr.apps (.const I.mkRec recLs1) (ps1 ++ [m1, min1] ++ idxs1 ++ [e1']))
      (VExpr.apps (.const I.mkRec recLs2) (ps2 ++ [m2, min2] ++ idxs2 ++ [e2'])) pTy1

/-- Construct `TcEnvMetaCastB` directly at an exact budget `bud` satisfying `DefEqsPiInvCastB`,
`DefEqsAppInvCastB`, and `DefEqsConstInvB` (`0` `hFalse`, `0` `OmegaInaccessible`!). -/
theorem tcEnvMetaCastB_of_wfStd3BOneCtor {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {denE : BitVec 64 → LkExpr → Prop}
    (hwf : WFStd3BOneCtor InBound bud env oc)
    (hpi : DefEqsPiInvCastB InBound bud env oc)
    (happ : DefEqsAppInvCastB InBound bud env oc)
    (hconst : DefEqsConstInvB bud env) :
    TcEnvMetaCastB InBound bud env oc lkenv denE where
  closed := hwf.closed
  embed_isDefEqB := fun h => isDefEqB_to_castB h
  defeq_cast := fun hd ht => .defeq_cast hd ht
  ctx_conv := fun hcc h => isDefEqCastB_ctxConv hcc h
  pi_inv := fun h => isDefEqCastB_pi_inv hwf.closed hpi hwf.curIdx_lt h
  pi_inv_cod := fun h => isDefEqCastB_pi_inv_cod hwf.closed hpi hwf.curIdx_lt h
  app_inv := fun h => isDefEqCastB_app_inv hwf.closed happ hwf.curIdx_lt h
  tr_defeq_noProj := fun _ hnp h1 h2 ht => by
    rw [← trExprS_eq_of_noProj hnp h1 h2]; exact ht
  tr_defeq := fun _ hΔ h1 h2 hcoh ht =>
    trExprS_castB_coherent hwf.closed hpi happ hconst hwf.curIdx_lt hΔ h1 h2 hcoh ht
  tr_proj_prop := fun h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 heTy ht1 ht2 h1 h2 =>
    .proj_coherence_prop h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 heTy ht1 ht2
      h1 h2
  tr_proj_sort := fun h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 hB1 hB2 heTy h1 h2 =>
    proj_coherence_sort_of_hasType hwf.closed happ hconst hwf.curIdx_lt
      h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 hB1 hB2 heTy h1 h2
  tr_proj_eqTy := fun h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 hBs heTy hTy h1 h2 =>
    proj_coherence_of_hasType hwf.closed happ hconst hwf.curIdx_lt
      h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 hBs heTy hTy h1 h2

/-- **Unconditional Bounded `TcEnvMetaCastB` Discharge from ANY `WFStd3B InBound bud env`:**
produces a cumulative super-budget `budCum ≥ bud` and `DeclOneCtorField` witness `oc` with
`WFStd3BOneCtor InBound budCum env oc` (still sound in `boundedHierarchy8` at `Sort 0..8`!) AND
full `TcEnvMetaCastB InBound budCum env oc lkenv denE` — with `0` extra hypotheses, `0` `hFalse`,
and `0` `OmegaInaccessible`! -/
theorem tcEnvMetaCastB_of_wfStd3B {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {lkenv : LkEnv} {denE : BitVec 64 → LkExpr → Prop}
    (hwf : WFStd3B InBound bud env) :
    ∃ budCum oc,
      (∀ c us, bud.okConst c us → budCum.okConst c us) ∧
      (∀ df us, bud.okDefEq df us → budCum.okDefEq df us) ∧
      WFStd3BOneCtor InBound budCum env oc ∧
      TcEnvMetaCastB InBound budCum env oc lkenv denE := by
  obtain ⟨oc, hoc⟩ := wfStd3B_exists_oneCtor hwf
  obtain ⟨budC, hC, hD, hwfC, _, hpi, happ, hconst⟩ := wfStd3BOneCtor_to_cum hoc
  exact ⟨budC, oc, hC, hD, hwfC, tcEnvMetaCastB_of_wfStd3BOneCtor hwfC hpi happ hconst⟩

/-- Unbounded cast-, context-, and projection-closed metatheory bundle `TcEnvMetaCast`
mirroring `EngineWpFullCic.TcEnvMeta` over `IsDefEqCast`, discharged **with 0 unproved hypotheses
and 0 syntactic Church-Rosser** for EVERY well-formed `WFStd3StdHooksOneCtor` environment! -/
structure TcEnvMetaCast (env : VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (denE : BitVec 64 → LkExpr → Prop) : Prop where
  closed : env.Closed
  embed_isDefEq : ∀ {lps : List LkName} {Δ : VLCtx} {e1 e2 A : VExpr},
    env.IsDefEq lps.length Δ.toVCtx e1 e2 A →
    IsDefEqCast env oc lps.length Δ.toVCtx e1 e2 A
  defeq_cast : ∀ {lps : List LkName} {Δ : VLCtx} {e1 e2 T1 T2 : VExpr},
    IsDefEqCast env oc lps.length Δ.toVCtx e1 e2 T1 →
    HasTypeCast env oc lps.length Δ.toVCtx e1 T2 →
    IsDefEqCast env oc lps.length Δ.toVCtx e1 e2 T2
  ctx_conv : ∀ {U : Nat} {Γ1 Γ2 : List VExpr} {e1 e2 T : VExpr},
    CtxConvCastB (fun _ => True) VBudget.top env oc U (fun _ => 0) Γ1 Γ2 →
    IsDefEqCast env oc U Γ1 e1 e2 T →
    IsDefEqCast env oc U Γ2 e1 e2 T
  pi_inv : ∀ {lps : List LkName} {Δ : VLCtx} {A B u : VExpr},
    HasTypeCast env oc lps.length Δ.toVCtx (.forallE A B) u →
    ∃ uA, HasTypeCast env oc lps.length Δ.toVCtx A (.sort uA)
  pi_inv_cod : ∀ {lps : List LkName} {Δ : VLCtx} {A B u : VExpr},
    HasTypeCast env oc lps.length Δ.toVCtx (.forallE A B) u →
    ∃ uB, HasTypeCast env oc lps.length (A :: Δ.toVCtx) B (.sort uB)
  app_inv : ∀ {lps : List LkName} {Δ : VLCtx} {f a T : VExpr},
    HasTypeCast env oc lps.length Δ.toVCtx (.app f a) T →
    ∃ A B, HasTypeCast env oc lps.length Δ.toVCtx f (.forallE A B) ∧
      HasTypeCast env oc lps.length Δ.toVCtx a A
  tr_defeq_noProj : ∀ {lps : List LkName} {Δ : VLCtx} {p : BitVec 64} {e : LkExpr}
      {e1 e2 T : VExpr},
    denE p e → lkExprNoProj e →
    TrExprS env lkenv lps Δ e e1 → TrExprS env lkenv lps Δ e e2 →
    HasTypeCast env oc lps.length Δ.toVCtx e1 T →
    IsDefEqCast env oc lps.length Δ.toVCtx e1 e2 T
  tr_defeq : ∀ {lps : List LkName} {Δ1 Δ2 : VLCtx} {p : BitVec 64} {e : LkExpr}
      {e1 e2 T : VExpr},
    denE p e →
    VLCtxDefEqCastB (fun _ => True) VBudget.top env oc lps.length (fun _ => 0) Δ1 Δ2 →
    TrExprS env lkenv lps Δ1 e e1 → TrExprS env lkenv lps Δ2 e e2 →
    TrExprSCohB (fun _ => True) VBudget.top env oc lkenv lps (fun _ => 0) Δ1 Δ2 e e1 e2 →
    HasTypeCast env oc lps.length Δ1.toVCtx e1 T →
    IsDefEqCast env oc lps.length Δ1.toVCtx e1 e2 T
  tr_proj_prop : ∀ {lps : List LkName} {Δ : VLCtx}
      {I : VName} {np ni nf nrecs curIdx : Nat} {ls1 recLs1 recLs2 : List VLevel}
      {ps1 ps2 idxs1 idxs2 fT1 iT1 fT2 iT2 : List VExpr}
      {m1 m2 min1 min2 e1' e2' eTy1 projTy1 projTy2 : VExpr} {uTy1 : VLevel},
    oc I np ni nf nrecs curIdx →
    ps1.length = np → idxs1.length = ni → ps2.length = np → idxs2.length = ni →
    fT1.length = nf → iT1.length = nrecs → fT2.length = nf → iT2.length = nrecs →
    min1 = VExpr.lams (fT1 ++ iT1) (.bvar (iT1.length + (nf - 1 - curIdx))) →
    min2 = VExpr.lams (fT2 ++ iT2) (.bvar (iT2.length + (nf - 1 - curIdx))) →
    IsDefEqCast env oc lps.length Δ.toVCtx e1' e2' eTy1 →
    IsDefEqCast env oc lps.length Δ.toVCtx eTy1
      (VExpr.apps (.const I ls1) (ps1 ++ idxs1)) (.sort uTy1) →
    HasTypeCast env oc lps.length Δ.toVCtx projTy1 (.sort .zero) →
    HasTypeCast env oc lps.length Δ.toVCtx projTy2 (.sort .zero) →
    HasTypeCast env oc lps.length Δ.toVCtx
      (VExpr.apps (.const I.mkRec recLs1) (ps1 ++ [m1, min1] ++ idxs1 ++ [e1'])) projTy1 →
    HasTypeCast env oc lps.length Δ.toVCtx
      (VExpr.apps (.const I.mkRec recLs2) (ps2 ++ [m2, min2] ++ idxs2 ++ [e2'])) projTy2 →
    IsDefEqCast env oc lps.length Δ.toVCtx
      (VExpr.apps (.const I.mkRec recLs1) (ps1 ++ [m1, min1] ++ idxs1 ++ [e1']))
      (VExpr.apps (.const I.mkRec recLs2) (ps2 ++ [m2, min2] ++ idxs2 ++ [e2'])) projTy1
  tr_proj_sort : ∀ {lps : List LkName} {Δ : VLCtx}
      {I : VName} {np ni nf nrecs curIdx : Nat} {ls1 recLs1 recLs2 : List VLevel}
      {ps1 ps2 idxs1 idxs2 : List VExpr} {m1 m2 min1 min2 : VExpr}
      {fT1 iT1 fT2 iT2 : List VExpr} {e1' e2' eTy1 : VExpr} {uTy1 u1 u2 : VLevel},
    oc I np ni nf nrecs curIdx →
    ps1.length = np → idxs1.length = ni → ps2.length = np → idxs2.length = ni →
    fT1.length = nf → iT1.length = nrecs → fT2.length = nf → iT2.length = nrecs →
    min1 = VExpr.lams (fT1 ++ iT1) (.bvar (iT1.length + (nf - 1 - curIdx))) →
    min2 = VExpr.lams (fT2 ++ iT2) (.bvar (iT2.length + (nf - 1 - curIdx))) →
    IsDefEqCast env oc lps.length Δ.toVCtx e1' e2' eTy1 →
    IsDefEqCast env oc lps.length Δ.toVCtx eTy1
      (VExpr.apps (.const I ls1) (ps1 ++ idxs1)) (.sort uTy1) →
    HasTypeCast env oc lps.length Δ.toVCtx
      (VExpr.apps (.const I.mkRec recLs1) (ps1 ++ [m1, min1] ++ idxs1 ++ [e1'])) (.sort u1) →
    HasTypeCast env oc lps.length Δ.toVCtx
      (VExpr.apps (.const I.mkRec recLs2) (ps2 ++ [m2, min2] ++ idxs2 ++ [e2'])) (.sort u2) →
    IsDefEqCast env oc lps.length Δ.toVCtx
      (VExpr.apps (.const I.mkRec recLs1) (ps1 ++ [m1, min1] ++ idxs1 ++ [e1']))
      (VExpr.apps (.const I.mkRec recLs2) (ps2 ++ [m2, min2] ++ idxs2 ++ [e2'])) (.sort u1)
  tr_proj_eqTy : ∀ {lps : List LkName} {Δ : VLCtx}
      {I : VName} {np ni nf nrecs curIdx : Nat} {ls1 recLs1 recLs2 : List VLevel}
      {ps1 ps2 idxs1 idxs2 : List VExpr} {m1 m2 min1 min2 : VExpr}
      {fT1 iT1 fT2 iT2 : List VExpr} {e1' e2' eTy1 pTy1 pTy2 : VExpr} {uTy1 s : VLevel},
    oc I np ni nf nrecs curIdx →
    ps1.length = np → idxs1.length = ni → ps2.length = np → idxs2.length = ni →
    fT1.length = nf → iT1.length = nrecs → fT2.length = nf → iT2.length = nrecs →
    min1 = VExpr.lams (fT1 ++ iT1) (.bvar (iT1.length + (nf - 1 - curIdx))) →
    min2 = VExpr.lams (fT2 ++ iT2) (.bvar (iT2.length + (nf - 1 - curIdx))) →
    IsDefEqCast env oc lps.length Δ.toVCtx e1' e2' eTy1 →
    IsDefEqCast env oc lps.length Δ.toVCtx eTy1
      (VExpr.apps (.const I ls1) (ps1 ++ idxs1)) (.sort uTy1) →
    IsDefEqCast env oc lps.length Δ.toVCtx pTy1 pTy2 (.sort s) →
    HasTypeCast env oc lps.length Δ.toVCtx
      (VExpr.apps (.const I.mkRec recLs1) (ps1 ++ [m1, min1] ++ idxs1 ++ [e1'])) pTy1 →
    HasTypeCast env oc lps.length Δ.toVCtx
      (VExpr.apps (.const I.mkRec recLs2) (ps2 ++ [m2, min2] ++ idxs2 ++ [e2'])) pTy2 →
    IsDefEqCast env oc lps.length Δ.toVCtx
      (VExpr.apps (.const I.mkRec recLs1) (ps1 ++ [m1, min1] ++ idxs1 ++ [e1']))
      (VExpr.apps (.const I.mkRec recLs2) (ps2 ++ [m2, min2] ++ idxs2 ++ [e2'])) pTy1

/-- Specialize top-budget `TcEnvMetaCastB` directly to `TcEnvMetaCast`. -/
theorem TcEnvMetaCast.of_tcEnvMetaCastB_top {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {denE : BitVec 64 → LkExpr → Prop}
    (hb : TcEnvMetaCastB (fun _ => True) VBudget.top env oc lkenv denE) :
    TcEnvMetaCast env oc lkenv denE where
  closed := hb.closed
  embed_isDefEq := fun h => hb.embed_isDefEqB (isDefEq_to_isDefEqB_unbounded h)
  defeq_cast := fun hd ht => hb.defeq_cast hd ht
  ctx_conv := fun hcc h => hb.ctx_conv hcc h
  pi_inv := fun h => let ⟨uA, _, hA⟩ := hb.pi_inv h; ⟨uA, hA⟩
  pi_inv_cod := fun h => let ⟨uB, _, hB⟩ := hb.pi_inv_cod h; ⟨uB, hB⟩
  app_inv := fun h => hb.app_inv h
  tr_defeq_noProj := fun hd hnp h1 h2 ht => hb.tr_defeq_noProj hd hnp h1 h2 ht
  tr_defeq := fun hd hΔ h1 h2 hcoh ht => hb.tr_defeq hd hΔ h1 h2 hcoh ht
  tr_proj_prop := fun h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 heTy ht1 ht2 he1 he2 =>
    hb.tr_proj_prop h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 trivial heTy ht1 ht2 he1 he2
  tr_proj_sort := fun h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 heTy h1 h2 =>
    hb.tr_proj_sort h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 trivial trivial trivial
      heTy h1 h2
  tr_proj_eqTy := fun h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 heTy hTy h1 h2 =>
    hb.tr_proj_eqTy h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 trivial trivial
      heTy hTy h1 h2

/-- **Zero-hypothesis discharge of `TcEnvMetaCastB` (top budget)** for ANY
`WFStd3StdHooksOneCtor env oc` environment! -/
theorem tcEnvMetaCastB_of_wfStd3StdHooksOneCtor {env : VEnv} {lkenv : LkEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {denE : BitVec 64 → LkExpr → Prop}
    (hwf : WFStd3StdHooksOneCtor env oc) :
    TcEnvMetaCastB (fun _ => True) VBudget.top env oc lkenv denE := by
  obtain ⟨_, hB⟩ := wfStd3StdHooksOneCtor_to_wfStd3BOneCtor hwf
  obtain ⟨hpi, happ, hconst⟩ := wfStd3StdHooksOneCtor_defeqs_inv hwf
  exact tcEnvMetaCastB_of_wfStd3BOneCtor hB hpi happ hconst

/-- **Zero-hypothesis discharge of `TcEnvMetaCast`** for ANY `WFStd3StdHooksOneCtor env oc`
environment (no Church-Rosser, no `defeq_cast` axiom, no `pi_inv` axiom)! -/
theorem tcEnvMetaCast_of_wfStd3StdHooksOneCtor {env : VEnv} {lkenv : LkEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {denE : BitVec 64 → LkExpr → Prop}
    (hwf : WFStd3StdHooksOneCtor env oc) :
    TcEnvMetaCast env oc lkenv denE :=
  TcEnvMetaCast.of_tcEnvMetaCastB_top (tcEnvMetaCastB_of_wfStd3StdHooksOneCtor hwf)

/-- **Zero-hypothesis discharge of `TcEnvMetaCast`** directly from `WFStd3StdHooks env`! -/
theorem tcEnvMetaCast_of_wfStd3StdHooks {env : VEnv} {lkenv : LkEnv}
    {denE : BitVec 64 → LkExpr → Prop}
    (hwf : WFStd3StdHooks env) :
    ∃ oc, WFStd3StdHooksOneCtor env oc ∧ TcEnvMetaCast env oc lkenv denE := by
  obtain ⟨oc, hoc⟩ := wfStd3StdHooks_exists_oneCtor hwf
  exact ⟨oc, hoc, tcEnvMetaCast_of_wfStd3StdHooksOneCtor hoc⟩

/-- Bounded-universe (`Sort 0..8`) discharge bundling `TcEnvMetaCastB` together with
unconditional `Sort 0..8` consistency of `IsDefEqCastB` (`<= std3`, `0` `OmegaInaccessible`). -/
theorem tcEnvMetaCast_of_wfStd3B {bud : VBudget} {env : VEnv} {lkenv : LkEnv}
    {denE : BitVec 64 → LkExpr → Prop}
    (hwf : WFStd3B (fun k => k ≤ 8) bud env)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ∃ budCum oc,
      (∀ c us, bud.okConst c us → budCum.okConst c us) ∧
      (∀ df us, bud.okDefEq df us → budCum.okDefEq df us) ∧
      WFStd3BOneCtor (fun k => k ≤ 8) budCum env oc ∧
      TcEnvMetaCastB (fun k => k ≤ 8) budCum env oc lkenv denE ∧
      ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) budCum env oc 0 (fun _ => 0) [] t
        (.const stdFalseName []) := by
  obtain ⟨budC, oc, hC, hD, hwfC, hmeta⟩ :=
    tcEnvMetaCastB_of_wfStd3B (lkenv := lkenv) (denE := denE) hwf
  exact ⟨budC, oc, hC, hD, hwfC, hmeta, isDefEqCast_consistent_bounded hwfC hFalse⟩

#assert_std3 wf_usesOnlyDeclared
#assert_std3 DefEqsPiInv
#assert_std3 isDefEq_pi_inv_both
#assert_std3 wf_defeqs_pi_inv
#assert_std3 wf_pi_inv
#assert_std3 lkExprNoProj
#assert_std3 trExprS_eq_of_noProj
#assert_std3 DefEqCastProp
#assert_std3 TrProjCoherent
#assert_std3 tcEnvMeta_of_trEnvStd3_param
#assert_std3 tcEnvMeta_of_trEnvStd3_noProj
#assert_std3 tcEnvMeta_of_wfStd3B_param
#assert_std3 tcEnvMeta_of_wfStd3StdHooks_param
#assert_std3 CtxConvCastB
#assert_std3 CtxConvCastB.refl
#assert_std3 isDefEqCastB_ctxConv
#assert_std3 CtxConvCastB.symm
#assert_std3 VLCtxEntriesDefEqCastB
#assert_std3 VLCtxDefEqCastB
#assert_std3 VLCtxDefEqCastB.refl
#assert_std3 VLCtxDefEqCastB.toCtxConv
#assert_std3 trProjFields_extract
#assert_std3 TrProjCohB
#assert_std3 trProjCoh_of_trProj_prop
#assert_std3 trProjCoh_of_trProj_sort_nonRec
#assert_std3 trProjCoh_of_trProj_eqTy_nonRec
#assert_std3 TrExprSCohB
#assert_std3 trExprSCohB_of_noProj
#assert_std3 trExprS_castB_coherent
#assert_std3 trExprS_castB_defeq
#assert_std3 trExprS_cast_defeq
#assert_std3 isDefEqCastB_consistent
#assert_std3 isDefEqCast_consistent_bounded
#assert_std3 isDefEqCast_consistent_bounded_exists
#assert_std3 isDefEqCast_consistent_unbounded
#assert_std3 isDefEqCast_consistent_unbounded_exists
#assert_std3 trExpr_cast_consistent_bounded
#assert_std3 trExpr_cast_consistent_unbounded
#assert_std3 TcEnvMetaCastB
#assert_std3 tcEnvMetaCastB_of_wfStd3BOneCtor
#assert_std3 tcEnvMetaCastB_of_wfStd3B
#assert_std3 TcEnvMetaCast
#assert_std3 TcEnvMetaCast.of_tcEnvMetaCastB_top
#assert_std3 tcEnvMetaCastB_of_wfStd3StdHooksOneCtor
#assert_std3 tcEnvMetaCast_of_wfStd3StdHooksOneCtor
#assert_std3 tcEnvMetaCast_of_wfStd3StdHooks
#assert_std3 tcEnvMetaCast_of_wfStd3B

end

end LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
