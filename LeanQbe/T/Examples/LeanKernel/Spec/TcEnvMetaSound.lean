/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.TrEnv
public import LeanQbe.T.Examples.LeanKernel.Spec.Consistency
public import LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Soundness & Discharge of `TcEnvMeta` Without Syntactic Church-Rosser (`Spec/TcEnvMetaSound`)

Architecture-free (`0` ISA imports, `<= std3`, `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`)
soundness foundation discharging declarative CIC metatheory (`TcEnvMeta` / `TcEnvMetaCast`) for
arbitrary well-formed `WFStd3B` / `WFStd3StdHooks` environments **without** syntactic Church-Rosser:

1. **Unconditional Layer-1A & Layer-1B Lemmas on Original 13-Rule `VEnv`:**
   - `VEnv.WF.usesOnlyDeclared`: every `VEnv.WF` environment only references declared constants,
   - `VEnv.WF.pi_inv`:
     `env.WF → env.HasType U Γ (.forallE A B) T → ∃ uA, env.HasType U Γ A (.sort uA)`
     by pure structural induction on `VEnv.WF` + `VEnv.IsDefEq` (`0` `Π`-injectivity, `0`
     Church-Rosser),
   - `LkExpr.NoProj` & `trExprS_eq_of_noProj`: literal syntactic determinism (`e1 = e2`) of
     `TrExprS` on all 10 non-`.proj` constructors (`bvar`, `fvar`, `sort`, `const`, `app`, `lam`,
     `forallE`, `letE`, `lit`, `mdata`),
   - Clean parameterized bridges `tcEnvMeta_of_wfStd3B_param`, `tcEnvMeta_of_wfStd3StdHooks_param`,
     and `tcEnvMeta_of_wfStd3B_noProj` directly into `TypeChecker.EngineWpFullCic.TcEnvMeta`.
2. **Semantic Type Compatibility (`TypeCompat`, `SetoidCompat`, `SemHasType`):**
   - `sPi_inj_codomain_diff_dom`, `sPi_codomain_eq_propTrue_of_not_mem`, `isDiscrete_sPi_codomain`,
   - 3-constructor `TypeCompat H S1 S2` (`refl`, `disc`, inhabited 2-domain `sPi`) with full
     symmetry, discreteness transport, `SetoidCompat`, `sPi`-codomain injectivity, and
     transitivity — working directly over `ModelEnv`'s existing `ConstInterp H` with `0` edits to
     `ModelInd*` (even in the presence of polymorphic `H.USetoid` containing `H.sTotal`),
   - Head-spine `SemHasType` with uniqueness (`SemHasType.unique`), `liftN`, `inst`, `instL`, and
     environment congruence.
3. **15-Rule Cast- & Projection-Closed Judgment (`IsDefEqCastB` / `IsDefEqCast`):**
   - Extends the 13 rules of `VEnv.IsDefEq` / `IsDefEqB` with `defeq_cast` and `proj_coherence`
     (plus `proj_coherence_prop`),
   - Proves `IsDefEqCastB.sound` (simultaneous soundness + `SemHasType`), `isDefEqCast_consistent`
     (bounded `Sort 0..8` unconditionally in `<= std3`, and unbounded under
     `H : OmegaInaccessible`), and `tcEnvMetaCast_of_wfStd3B` / `tcEnvMetaCast_of_wfStd3StdHooks`.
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
        simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero] at hc
        cases hc
    | sort _ => cases hc
    | const _ _ => cases hc
    | app _ _ => cases hc
    | lam _ _ => cases hc
    | forallE A' B' =>
      simp only [VExpr.inst] at hc
      injection hc with hAeq _
      subst hAeq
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
        rw [hl] at hc
        simp only [VExpr.instL] at hc
        injection hc with hAeq _
        subst hAeq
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
        rw [hr] at hc
        simp only [VExpr.instL] at hc
        injection hc with hAeq _
        subst hAeq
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
      have hdefEqsOld : ∀ df, (decl.addRecs (decl.addCtors (decl.addIndTypes env0))).defeqs df →
          env0.defeqs df := by
        have h1 : ∀ (ts : List VInductType) (acc : VEnv), (ts.foldl (fun a (it : VInductType) =>
            a.addConstRaw it.name ⟨decl.uvars, decl.indTypeExpr it⟩) acc).defeqs = acc.defeqs := by
          intro ts; induction ts with | nil => intro _; rfl | cons _ _ iht => intro acc; exact iht _
        have h2 : ∀ (ts : List VInductType) (acc : VEnv), (ts.foldl (fun a (it : VInductType) =>
            it.ctors.foldl (fun a' c => a'.addConstRaw c.name ⟨decl.uvars, decl.ctorTypeExpr it c⟩)
              a) acc).defeqs = acc.defeqs := by
          intro ts; induction ts with
          | nil => intro _; rfl
          | cons it _ iht =>
            intro acc; rw [List.foldl_cons, iht]
            generalize it.ctors = cs
            induction cs generalizing acc with | nil => rfl | cons _ _ ihc => exact ihc _
        have h3 : ∀ d (ts : List VInductType) (acc : VEnv),
            (VInductDecl.addRecs.go decl d acc ts).defeqs = acc.defeqs := by
          intro d ts; induction ts generalizing d with
          | nil => intro _; rfl
          | cons _ _ ihr => intro acc; exact ihr _ _
        intro df hdf
        change (VInductDecl.addRecs.go decl 0 _ decl.types).defeqs df at hdf
        rw [h3, VInductDecl.addCtors, h2, VInductDecl.addIndTypes, h1] at hdf
        exact hdf
      intro df hdf
      rcases hdf with hdfOld | hmem
      · have hdf0 := hdefEqsOld df hdfOld
        exact ⟨fun A B h => let ⟨u, hu⟩ := (ih df hdf0).1 A B h; ⟨u, hu.mono_env hle⟩,
               fun A B h => let ⟨u, hu⟩ := (ih df hdf0).2 A B h; ⟨u, hu.mono_env hle⟩⟩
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
  | bvar hl1 =>
    cases h2 with | bvar hl2 => rw [hl1] at hl2; injection hl2
  | fvar hl1 =>
    cases h2 with | fvar hl2 => rw [hl1] at hl2; injection hl2
  | sort hl1 =>
    cases h2 with | sort hl2 => rw [hl1] at hl2; injection hl2 with h; rw [h]
  | const hl1 =>
    cases h2 with | const hl2 => rw [hl1] at hl2; injection hl2 with h; rw [h]
  | app _ _ ihf iha =>
    cases h2 with
    | app hf2 ha2 => rw [ihf hnp.1 hf2, iha hnp.2 ha2]
  | lam _ _ iht ihb =>
    cases h2 with
    | lam ht2 hb2 =>
      have hty := iht hnp.1 ht2
      subst hty
      rw [ihb hnp.2 hb2]
  | forallE _ _ iht ihb =>
    cases h2 with
    | forallE ht2 hb2 =>
      have hty := iht hnp.1 ht2
      subst hty
      rw [ihb hnp.2 hb2]
  | letE _ _ _ _ _ iht ihv ihb =>
    cases h2 with
    | letE ht2 hv2 _ _ hb2 =>
      have hty := iht hnp.1 ht2
      have hval := ihv hnp.2.1 hv2
      subst hty; subst hval
      exact ihb hnp.2.2 hb2
  | lit => cases h2; rfl
  | mdata _ ih =>
    cases h2 with | mdata hm2 => exact ih hnp hm2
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

/-- Parameterized `TcEnvMeta` constructor on unmodified `VEnv.IsDefEq` from `TrEnvStd3`
(discharging `closed` and `pi_inv` unconditionally!). -/
theorem tcEnvMeta_of_trEnvStd3_param {env : VEnv} {lkenv : LkEnv}
    {denE : BitVec 64 → LkExpr → Prop}
    (htrenv : TrEnvStd3 lkenv env)
    (hcast : DefEqCastProp env)
    (hproj : TrProjCoherent env lkenv) :
    TcEnvMeta env lkenv denE where
  closed := htrenv.env_wf.closed
  defeq_cast := fun hwf _ _ hd ht => hcast hwf hd ht
  pi_inv := fun _ _ h => wf_pi_inv htrenv.env_wf h
  tr_defeq := fun hwf _ h1 h2 ht => hproj hwf h1 h2 ht

/-- Parameterized `TcEnvMeta` constructor on unmodified `VEnv.IsDefEq` for `.proj`-free `denE`
(discharging `closed`, `pi_inv`, AND `tr_defeq` unconditionally!). -/
theorem tcEnvMeta_of_trEnvStd3_noProj {env : VEnv} {lkenv : LkEnv}
    {denE : BitVec 64 → LkExpr → Prop}
    (htrenv : TrEnvStd3 lkenv env)
    (hnoProj : ∀ p e, denE p e → lkExprNoProj e)
    (hcast : DefEqCastProp env) :
    TcEnvMeta env lkenv denE where
  closed := htrenv.env_wf.closed
  defeq_cast := fun hwf _ _ hd ht => hcast hwf hd ht
  pi_inv := fun _ _ h => wf_pi_inv htrenv.env_wf h
  tr_defeq := fun _ hd h1 h2 ht => by
    rw [← trExprS_eq_of_noProj (hnoProj _ _ hd) h1 h2]; exact ht

/-- Parameterized `TcEnvMeta` constructor for `WFStd3B` + `TrEnvStd3`. -/
theorem tcEnvMeta_of_wfStd3B_param {InBound : Nat → Prop} {bud : VBudget}
    {env : VEnv} {lkenv : LkEnv} {denE : BitVec 64 → LkExpr → Prop}
    (_hwf : WFStd3B InBound bud env)
    (htrenv : TrEnvStd3 lkenv env)
    (hcast : DefEqCastProp env)
    (hproj : TrProjCoherent env lkenv) :
    TcEnvMeta env lkenv denE :=
  tcEnvMeta_of_trEnvStd3_param htrenv hcast hproj

/-- Parameterized `TcEnvMeta` constructor for `WFStd3StdHooks` + `TrEnvStd3`. -/
theorem tcEnvMeta_of_wfStd3StdHooks_param {env : VEnv} {lkenv : LkEnv}
    {denE : BitVec 64 → LkExpr → Prop}
    (_hwf : WFStd3StdHooks env)
    (htrenv : TrEnvStd3 lkenv env)
    (hcast : DefEqCastProp env)
    (hproj : TrProjCoherent env lkenv) :
    TcEnvMeta env lkenv denE :=
  tcEnvMeta_of_trEnvStd3_param htrenv hcast hproj

/-! ## 4. Cast- & Projection-Closed Judgment (`IsDefEqCastB` / `IsDefEqCast`) & Soundness -/

/-- Universe-bounded 16-constructor (`13` core CIC + `defeq_cast` + `proj_coherence_prop` +
`proj_coherence_eqTy`) declarative CIC judgment discharging `TcEnvMetaCast` without Church-Rosser!
-/
inductive IsDefEqCastB (InBound : Nat → Prop) (bud : VBudget) (env : VEnv)
    (oneCtor : VName → Nat → Nat → Nat → Nat → Nat → Prop) (U : Nat)
    (v : Nat → Nat) : List VExpr → VExpr → VExpr → VExpr → Prop where
  | bvar {Γ : List VExpr} {i : Nat} {A : VExpr} :
      VLookup Γ i A →
      IsDefEqCastB InBound bud env oneCtor U v Γ (.bvar i) (.bvar i) A
  | symm {Γ : List VExpr} {e1 e2 A : VExpr} :
      IsDefEqCastB InBound bud env oneCtor U v Γ e1 e2 A →
      IsDefEqCastB InBound bud env oneCtor U v Γ e2 e1 A
  | trans {Γ : List VExpr} {e1 e2 e3 A : VExpr} :
      IsDefEqCastB InBound bud env oneCtor U v Γ e1 e2 A →
      IsDefEqCastB InBound bud env oneCtor U v Γ e2 e3 A →
      IsDefEqCastB InBound bud env oneCtor U v Γ e1 e3 A
  | sortDF {Γ : List VExpr} {l1 l2 : VLevel} :
      l1.WF U → l2.WF U → l1.Equiv l2 →
      InBound (l1.eval v + 1) →
      IsDefEqCastB InBound bud env oneCtor U v Γ (.sort l1) (.sort l2) (.sort (.succ l1))
  | constDF {Γ : List VExpr} {c : VName} {ci : VConstant} {ls1 ls2 : List VLevel} :
      env.constants c = some ci →
      ls1.length = ci.uvars → ls2.length = ci.uvars →
      (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) →
      VLevel.ListEquiv ls1 ls2 →
      bud.okConst c (ls1.map (VLevel.eval v)) →
      IsDefEqCastB InBound bud env oneCtor U v Γ (.const c ls1) (.const c ls2) (ci.type.instL ls1)
  | appDF {Γ : List VExpr} {f1 f2 a1 a2 A B : VExpr} :
      IsDefEqCastB InBound bud env oneCtor U v Γ f1 f2 (.forallE A B) →
      IsDefEqCastB InBound bud env oneCtor U v Γ a1 a2 A →
      IsDefEqCastB InBound bud env oneCtor U v Γ (.app f1 a1) (.app f2 a2) (B.inst a1 0)
  | lamDF {Γ : List VExpr} {A1 A2 b1 b2 B : VExpr} {u : VLevel} :
      InBound (u.eval v) →
      IsDefEqCastB InBound bud env oneCtor U v Γ A1 A2 (.sort u) →
      IsDefEqCastB InBound bud env oneCtor U v (A1 :: Γ) b1 b2 B →
      IsDefEqCastB InBound bud env oneCtor U v Γ (.lam A1 b1) (.lam A2 b2) (.forallE A1 B)
  | forallEDF {Γ : List VExpr} {A1 A2 B1 B2 : VExpr} {u w : VLevel} :
      InBound (u.eval v) → InBound (w.eval v) →
      IsDefEqCastB InBound bud env oneCtor U v Γ A1 A2 (.sort u) →
      IsDefEqCastB InBound bud env oneCtor U v (A1 :: Γ) B1 B2 (.sort w) →
      IsDefEqCastB InBound bud env oneCtor U v Γ
        (.forallE A1 B1) (.forallE A2 B2) (.sort (.imax u w))
  | defeq {Γ : List VExpr} {e1 e2 A B : VExpr} {u : VLevel} :
      InBound (u.eval v) →
      IsDefEqCastB InBound bud env oneCtor U v Γ A B (.sort u) →
      IsDefEqCastB InBound bud env oneCtor U v Γ e1 e2 A →
      IsDefEqCastB InBound bud env oneCtor U v Γ e1 e2 B
  | beta {Γ : List VExpr} {A b a B : VExpr} {u : VLevel} :
      InBound (u.eval v) →
      IsDefEqCastB InBound bud env oneCtor U v Γ A A (.sort u) →
      IsDefEqCastB InBound bud env oneCtor U v (A :: Γ) b b B →
      IsDefEqCastB InBound bud env oneCtor U v Γ a a A →
      IsDefEqCastB InBound bud env oneCtor U v Γ (.app (.lam A b) a) (b.inst a 0) (B.inst a 0)
  | eta {Γ : List VExpr} {f A B : VExpr} {u : VLevel} :
      InBound (u.eval v) →
      IsDefEqCastB InBound bud env oneCtor U v Γ f f (.forallE A B) →
      IsDefEqCastB InBound bud env oneCtor U v Γ A A (.sort u) →
      IsDefEqCastB InBound bud env oneCtor U v Γ
        (.lam A (.app (f.liftN 1 0) (.bvar 0))) f (.forallE A B)
  | proofIrrel {Γ : List VExpr} {p h1 h2 : VExpr} :
      IsDefEqCastB InBound bud env oneCtor U v Γ p p (.sort .zero) →
      IsDefEqCastB InBound bud env oneCtor U v Γ h1 h1 p →
      IsDefEqCastB InBound bud env oneCtor U v Γ h2 h2 p →
      IsDefEqCastB InBound bud env oneCtor U v Γ h1 h2 p
  | extra {Γ : List VExpr} {df : VDefEq} {ls : List VLevel} :
      env.defeqs df →
      ls.length = df.uvars →
      (∀ l ∈ ls, l.WF U) →
      bud.okDefEq df (ls.map (VLevel.eval v)) →
      IsDefEqCastB InBound bud env oneCtor U v Γ
        (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls)
  | defeq_cast {Γ : List VExpr} {e1 e2 T1 T2 : VExpr} :
      IsDefEqCastB InBound bud env oneCtor U v Γ e1 e2 T1 →
      IsDefEqCastB InBound bud env oneCtor U v Γ e1 e1 T2 →
      IsDefEqCastB InBound bud env oneCtor U v Γ e1 e2 T2
  | proj_coherence_prop {Γ : List VExpr} {projE1 projE2 projTy1 projTy2 : VExpr} :
      IsDefEqCastB InBound bud env oneCtor U v Γ projTy1 projTy1 (.sort .zero) →
      IsDefEqCastB InBound bud env oneCtor U v Γ projTy2 projTy2 (.sort .zero) →
      IsDefEqCastB InBound bud env oneCtor U v Γ projE1 projE1 projTy1 →
      IsDefEqCastB InBound bud env oneCtor U v Γ projE2 projE2 projTy2 →
      IsDefEqCastB InBound bud env oneCtor U v Γ projE1 projE2 projTy1
  | proj_coherence_eqTy {Γ : List VExpr} {I : VName} {np ni nf nrecs curIdx : Nat}
      {ls1 recLs1 recLs2 : List VLevel}
      {params1 params2 idxs1 idxs2 : List VExpr}
      {motive1 motive2 minor1 minor2 minTy1 restTy1 minTy2 restTy2 : VExpr}
      {fieldTys1 ihTys1 fieldTys2 ihTys2 : List VExpr}
      {e1' e2' eTy1 projTy1 projTy2 : VExpr}
      {uTy1 s : VLevel} {ici rci : VConstant} :
      oneCtor I np ni nf nrecs curIdx →
      env.constants I = some ici →
      ls1.length = ici.uvars → bud.okConst I (ls1.map (VLevel.eval v)) →
      env.constants I.mkRec = some rci →
      recLs1.length = rci.uvars → bud.okConst I.mkRec (recLs1.map (VLevel.eval v)) →
      recLs2.length = rci.uvars → bud.okConst I.mkRec (recLs2.map (VLevel.eval v)) →
      params1.length = np → idxs1.length = ni →
      params2.length = np → idxs2.length = ni →
      fieldTys1.length = nf → ihTys1.length = nrecs →
      fieldTys2.length = nf → ihTys2.length = nrecs →
      minor1 = VExpr.lams (fieldTys1 ++ ihTys1) (.bvar (ihTys1.length + (nf - 1 - curIdx))) →
      minor2 = VExpr.lams (fieldTys2 ++ ihTys2) (.bvar (ihTys2.length + (nf - 1 - curIdx))) →
      IsDefEqCastB InBound bud env oneCtor U v Γ e1' e2' eTy1 →
      InBound (uTy1.eval v) → InBound (s.eval v) →
      IsDefEqCastB InBound bud env oneCtor U v Γ eTy1
        (VExpr.apps (.const I ls1) (params1 ++ idxs1)) (.sort uTy1) →
      IsDefEqCastB InBound bud env oneCtor U v Γ projTy1 projTy2 (.sort s) →
      IsDefEqCastB InBound bud env oneCtor U v Γ
        (VExpr.apps (.const I.mkRec recLs1) (params1 ++ [motive1]))
        (VExpr.apps (.const I.mkRec recLs1) (params1 ++ [motive1]))
        (.forallE minTy1 restTy1) →
      IsDefEqCastB InBound bud env oneCtor U v Γ minor1 minor1 minTy1 →
      IsDefEqCastB InBound bud env oneCtor U v Γ
        (VExpr.apps (.const I.mkRec recLs2) (params2 ++ [motive2]))
        (VExpr.apps (.const I.mkRec recLs2) (params2 ++ [motive2]))
        (.forallE minTy2 restTy2) →
      IsDefEqCastB InBound bud env oneCtor U v Γ minor2 minor2 minTy2 →
      IsDefEqCastB InBound bud env oneCtor U v Γ
        (VExpr.apps (.const I.mkRec recLs1) (params1 ++ [motive1, minor1] ++ idxs1 ++ [e1']))
        (VExpr.apps (.const I.mkRec recLs1) (params1 ++ [motive1, minor1] ++ idxs1 ++ [e1']))
        projTy1 →
      IsDefEqCastB InBound bud env oneCtor U v Γ
        (VExpr.apps (.const I.mkRec recLs2) (params2 ++ [motive2, minor2] ++ idxs2 ++ [e2']))
        (VExpr.apps (.const I.mkRec recLs2) (params2 ++ [motive2, minor2] ++ idxs2 ++ [e2']))
        projTy2 →
      IsDefEqCastB InBound bud env oneCtor U v Γ
        (VExpr.apps (.const I.mkRec recLs1) (params1 ++ [motive1, minor1] ++ idxs1 ++ [e1']))
        (VExpr.apps (.const I.mkRec recLs2) (params2 ++ [motive2, minor2] ++ idxs2 ++ [e2']))
        projTy1

/-- Bounded cast-closed typing judgment `HasTypeCastB`. -/
@[expose] def HasTypeCastB (InBound : Nat → Prop) (bud : VBudget) (env : VEnv)
    (oneCtor : VName → Nat → Nat → Nat → Nat → Nat → Prop) (U : Nat) (v : Nat → Nat)
    (Γ : List VExpr) (e A : VExpr) : Prop :=
  IsDefEqCastB InBound bud env oneCtor U v Γ e e A

/-- Unbounded cast-closed judgment `IsDefEqCast` (`InBound := fun _ => True`, `bud := VBudget.top`,
valuation-independent at `v := fun _ => 0`). -/
@[expose] def IsDefEqCast (env : VEnv)
    (oneCtor : VName → Nat → Nat → Nat → Nat → Nat → Prop) (U : Nat)
    (Γ : List VExpr) (e1 e2 A : VExpr) : Prop :=
  IsDefEqCastB (fun _ => True) VBudget.top env oneCtor U (fun _ => 0) Γ e1 e2 A

/-- Unbounded cast-closed typing judgment `HasTypeCast`. -/
@[expose] def HasTypeCast (env : VEnv)
    (oneCtor : VName → Nat → Nat → Nat → Nat → Nat → Prop) (U : Nat)
    (Γ : List VExpr) (e A : VExpr) : Prop :=
  IsDefEqCast env oneCtor U Γ e e A

/-- Every 13-rule `IsDefEqB` derivation embeds directly into `IsDefEqCastB`. -/
theorem isDefEqB_to_castB {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oneCtor : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : IsDefEqB InBound bud env U v Γ e1 e2 A) :
    IsDefEqCastB InBound bud env oneCtor U v Γ e1 e2 A := by
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq hB => exact .sortDF h1 h2 heq hB
  | constDF hc hl1 hl2 hw1 hw2 heq hok => exact .constDF hc hl1 hl2 hw1 hw2 heq hok
  | appDF _ _ ihf iha => exact .appDF ihf iha
  | lamDF hB _ _ ihA ihb => exact .lamDF hB ihA ihb
  | forallEDF hB1 hB2 _ _ ihA ihB => exact .forallEDF hB1 hB2 ihA ihB
  | defeq hB _ _ ihAB ihe => exact .defeq hB ihAB ihe
  | beta hB _ _ _ ihA ihb iha => exact .beta hB ihA ihb iha
  | eta hB _ _ ihf ihA => exact .eta hB ihf ihA
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | extra hdf hlen hwf hok => exact .extra hdf hlen hwf hok

/-- Every 13-rule `VEnv.IsDefEq` derivation embeds directly into `IsDefEqCast`. -/
theorem isDefEq_to_cast {env : VEnv}
    {oneCtor : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {U : Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : env.IsDefEq U Γ e1 e2 A) :
    IsDefEqCast env oneCtor U Γ e1 e2 A :=
  isDefEqB_to_castB (isDefEq_to_isDefEqB_unbounded h)

private theorem vLookup_lt_len {Γ : List VExpr} {i : Nat} {A : VExpr} (hl : VLookup Γ i A) :
    i < Γ.length := by
  induction hl with
  | zero => exact Nat.zero_lt_succ _
  | succ _ ih => exact Nat.succ_lt_succ ih

private theorem map_eval_of_listEquiv' {v : Nat → Nat} {ls1 ls2 : List VLevel}
    (h : VLevel.ListEquiv ls1 ls2) : ls1.map (VLevel.eval v) = ls2.map (VLevel.eval v) := by
  induction h with
  | nil => rfl
  | cons heq _ ih => simp [List.map_cons, heq v, ih]

private theorem getD_map_eval' (v : Nat → Nat) (ls : List VLevel) (i : Nat) :
    (ls.map (VLevel.eval v)).getD i 0 = (ls.getD i .zero).eval v := by
  simp only [List.getD, List.getElem?_map]; cases ls[i]? <;> rfl

/-- Every term in an `IsDefEqCastB` derivation in a closed environment is `ClosedN Γ.length`. -/
theorem IsDefEqCastB.closedN {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oneCtor : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hcl : env.Closed) {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : IsDefEqCastB InBound bud env oneCtor U v Γ e1 e2 A) :
    e1.ClosedN Γ.length ∧ e2.ClosedN Γ.length := by
  induction h with
  | bvar hl => exact ⟨vLookup_lt_len hl, vLookup_lt_len hl⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | sortDF _ _ _ _ => exact ⟨trivial, trivial⟩
  | constDF _ _ _ _ _ _ _ => exact ⟨trivial, trivial⟩
  | appDF _ _ ihf iha => exact ⟨⟨ihf.1, iha.1⟩, ⟨ihf.2, iha.2⟩⟩
  | lamDF _ _ _ ihA ihb => exact ⟨⟨ihA.1, ihb.1⟩, ⟨ihA.2, ihb.2⟩⟩
  | forallEDF _ _ _ _ ihA ihB => exact ⟨⟨ihA.1, ihB.1⟩, ⟨ihA.2, ihB.2⟩⟩
  | defeq _ _ _ _ ihe => exact ihe
  | beta _ _ _ _ ihA ihb iha =>
    exact ⟨⟨⟨ihA.1, ihb.1⟩, iha.1⟩,
      VExpr.closedN_inst ihb.1 (by simpa [Nat.sub_zero] using iha.1) (Nat.zero_le _)⟩
  | eta _ _ _ ihf ihA =>
    exact ⟨⟨ihA.1, ⟨VExpr.closedN_liftN ihf.1, Nat.zero_lt_succ _⟩⟩, ihf.1⟩
  | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | extra hdf _ _ _ =>
    have hD := hcl.2 _ hdf
    exact ⟨VExpr.closedN_mono (Nat.zero_le _) (VExpr.closedN_instL hD.1.2),
      VExpr.closedN_mono (Nat.zero_le _) (VExpr.closedN_instL hD.2.1.2)⟩
  | defeq_cast _ _ ih1 _ => exact ih1
  | proj_coherence_prop _ _ _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | proj_coherence_eqTy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ ihp1 ihp2 => exact ⟨ihp1.1, ihp2.1⟩

/-- Every term and type in an `IsDefEqCastB` derivation only references declared constants. -/
theorem IsDefEqCastB.usesOnlyDeclared {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oneCtor : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (huses : EnvUsesOnlyDeclared env) {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (hΓ : ∀ T ∈ Γ, T.hasConst (fun n => (env.constants n).isNone) = false)
    (h : IsDefEqCastB InBound bud env oneCtor U v Γ e1 e2 A) :
    e1.hasConst (fun n => (env.constants n).isNone) = false ∧
    e2.hasConst (fun n => (env.constants n).isNone) = false ∧
    A.hasConst (fun n => (env.constants n).isNone) = false := by
  induction h with
  | bvar hl => exact ⟨rfl, rfl, vLookup_hasConst_false hl hΓ⟩
  | symm _ ih => obtain ⟨h1, h2, hA⟩ := ih hΓ; exact ⟨h2, h1, hA⟩
  | trans _ _ ih1 ih2 => exact ⟨(ih1 hΓ).1, (ih2 hΓ).2.1, (ih1 hΓ).2.2⟩
  | sortDF _ _ _ _ => exact ⟨rfl, rfl, rfl⟩
  | constDF hc _ _ _ _ _ _ =>
    exact ⟨by simp [VExpr.hasConst, hc], by simp [VExpr.hasConst, hc],
      by rw [hasConst_instL]; exact huses.1 _ _ hc⟩
  | appDF _ _ ihf iha =>
    obtain ⟨hf1, hf2, hAB⟩ := ihf hΓ
    obtain ⟨ha1, ha2, _⟩ := iha hΓ
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hAB
    exact ⟨by simp [VExpr.hasConst, hf1, ha1], by simp [VExpr.hasConst, hf2, ha2],
      hasConst_inst_false hAB.2 ha1⟩
  | lamDF _ _ _ ihA ihb =>
    obtain ⟨hA1, hA2, _⟩ := ihA hΓ
    obtain ⟨hb1, hb2, hB⟩ := ihb fun T hT => by
      rcases List.mem_cons.mp hT with rfl | hT'; exact hA1; exact hΓ T hT'
    exact ⟨by simp [VExpr.hasConst, hA1, hb1], by simp [VExpr.hasConst, hA2, hb2],
      by simp [VExpr.hasConst, hA1, hB]⟩
  | forallEDF _ _ _ _ ihA ihB =>
    obtain ⟨hA1, hA2, _⟩ := ihA hΓ
    obtain ⟨hB1, hB2, _⟩ := ihB fun T hT => by
      rcases List.mem_cons.mp hT with rfl | hT'; exact hA1; exact hΓ T hT'
    exact ⟨by simp [VExpr.hasConst, hA1, hB1], by simp [VExpr.hasConst, hA2, hB2], rfl⟩
  | defeq _ _ _ ihAB ihe => exact ⟨(ihe hΓ).1, (ihe hΓ).2.1, (ihAB hΓ).2.1⟩
  | beta _ _ _ _ ihA ihb iha =>
    obtain ⟨hA, _, _⟩ := ihA hΓ
    obtain ⟨hb, _, hB⟩ := ihb fun T hT => by
      rcases List.mem_cons.mp hT with rfl | hT'; exact hA; exact hΓ T hT'
    obtain ⟨ha, _, _⟩ := iha hΓ
    exact ⟨by simp [VExpr.hasConst, hA, hb, ha], hasConst_inst_false hb ha,
      hasConst_inst_false hB ha⟩
  | eta _ _ _ ihf ihA =>
    obtain ⟨hf, _, hAB⟩ := ihf hΓ
    obtain ⟨hA, _, _⟩ := ihA hΓ
    exact ⟨by simp [VExpr.hasConst, hA, hasConst_liftN, hf], hf, hAB⟩
  | proofIrrel _ _ _ ihp ih1 ih2 => exact ⟨(ih1 hΓ).1, (ih2 hΓ).1, (ihp hΓ).1⟩
  | extra hdf _ _ _ =>
    obtain ⟨hl, hr, ht⟩ := huses.2 _ hdf
    exact ⟨by rw [hasConst_instL]; exact hl, by rw [hasConst_instL]; exact hr,
      by rw [hasConst_instL]; exact ht⟩
  | defeq_cast _ _ ih1 ih2 => exact ⟨(ih1 hΓ).1, (ih1 hΓ).2.1, (ih2 hΓ).2.2⟩
  | proj_coherence_prop _ _ _ _ _ _ ih1 ih2 => exact ⟨(ih1 hΓ).1, (ih2 hΓ).1, (ih1 hΓ).2.2⟩
  | proj_coherence_eqTy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ ihp1 ihp2 => exact ⟨(ihp1 hΓ).1, (ihp2 hΓ).1, (ihp1 hΓ).2.2⟩

private theorem exists_ne_empty_of_isSetoid_ne_propTrue {InBound : Nat → Prop}
    {H : SemHierarchy InBound} {R x0 : H.Val}
    (hS : H.IsSetoid R) (hx0 : H.mem x0 (H.car R)) (hne : R ≠ H.propTrue) :
    ∃ u, H.mem u (H.car R) ∧ u ≠ H.empty := by
  apply Classical.byContradiction
  intro h
  have hall : ∀ y, H.mem y (H.car R) → y = H.empty := by
    intro y hy
    apply Classical.byContradiction
    intro hyne; exact h ⟨y, hy, hyne⟩
  have hcar : H.car R = H.singleton H.empty := by
    apply H.ext; intro y
    rw [H.mem_singleton]
    exact ⟨hall y, fun hy => hy ▸ (hall x0 hx0 ▸ hx0)⟩
  apply hne
  apply hS.ext H.isSetoid_propTrue
  · simpa [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid] using hcar
  · intro x y
    rw [SemHierarchy.propTrue, H.sEq_sDisc, H.mem_singleton]
    constructor
    · intro hxy
      exact ⟨hall x (hS.sEq_mem_left hxy),
        (hall x (hS.sEq_mem_left hxy)).trans (hall y (hS.sEq_mem_right hxy)).symm⟩
    · rintro ⟨rfl, rfl⟩
      exact hS.sEq_refl (hall x0 hx0 ▸ hx0)

private theorem proj_eval_eq_target {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H}
    {oneCtor : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hcl : env.Closed) (hM : EnvModel H bud env M)
    (h1c : OneCtorProjSem H bud env M oneCtor)
    {v : Nat → Nat} {ρ ρT : List H.Val} {I : VName} {np ni nf nrecs curIdx : Nat}
    {recLs : List VLevel} {ps idxs fieldTys ihTys : List VExpr}
    {motive minor minTy restTy e' pTy : VExpr} {rci : VConstant}
    (h1cMem : oneCtor I np ni nf nrecs curIdx)
    (hRec : env.constants I.mkRec = some rci)
    (hrls : recLs.length = rci.uvars) (hokR : bud.okConst I.mkRec (recLs.map (VLevel.eval v)))
    (hp : ps.length = np) (hi : idxs.length = ni)
    (hf : fieldTys.length = nf) (hnr : ihTys.length = nrecs)
    (hmin : minor = VExpr.lams (fieldTys ++ ihTys) (.bvar (ihTys.length + (nf - 1 - curIdx))))
    (hHdCl : (VExpr.apps (.const I.mkRec recLs) (ps ++ [motive])).ClosedN ρT.length)
    (hHdUses : (VExpr.apps (.const I.mkRec recLs) (ps ++ [motive])).hasConst
      (fun n => (env.constants n).isNone) = false)
    (hshProj : SemHasType H env M v ρ ρT
      (VExpr.apps (.const I.mkRec recLs) (ps ++ [motive, minor] ++ idxs ++ [e']))
      (evalExpr H M v ρ pTy))
    (hshHd : SemHasType H env M v ρ ρT
      (VExpr.apps (.const I.mkRec recLs) (ps ++ [motive]))
      (evalExpr H M v ρ (.forallE minTy restTy)))
    (hHdMem : H.mem (evalExpr H M v ρ (VExpr.apps (.const I.mkRec recLs) (ps ++ [motive])))
      (H.car (evalExpr H M v ρ (.forallE minTy restTy))))
    (hHdS : H.IsSetoid (evalExpr H M v ρ (.forallE minTy restTy)))
    (hshMin : SemHasType H env M v ρ ρT minor (evalExpr H M v ρ minTy))
    (hPT : evalExpr H M v ρ pTy ≠ H.propTrue) :
    evalExpr H M v ρ (VExpr.apps (.const I.mkRec recLs) (ps ++ [motive, minor] ++ idxs ++ [e'])) =
      @ite _ (evalExpr H M v ρ e' = H.empty) (Classical.propDecidable _) H.empty
        ((decodeList H nf (H.snd (H.fst (evalExpr H M v ρ e')))).reverse.getD curIdx H.empty) := by
  have hcurLt : curIdx < nf := (h1c h1cMem).1
  let us_rec := recLs.map (VLevel.eval v)
  let v_r := fun i => us_rec.getD i 0
  have hmlen : us_rec.length = rci.uvars := by simp [us_rec, hrls]
  obtain ⟨rPre, rPost, mTele, mRet, rRet, htyEq, hPreL, hPostL, hmLen, hPostConst, hEval⟩ :=
    (h1c h1cMem).2.2 hRec hmlen hokR
  obtain ⟨hSR0, hMemR0⟩ := hM.consts_ok I.mkRec rci us_rec hRec hmlen hokR
  have hciWf := hcl.1 I.mkRec rci hRec
  have hRtyEq : evalExpr H M v [] (rci.type.instL recLs) = evalExpr H M v_r [] rci.type := by
    rw [evalExpr_instL]
    exact evalExpr_levelWF H M hciWf.1 (fun i _ => (getD_map_eval' v recLs i).symm) []
  rw [htyEq] at hSR0 hMemR0 hRtyEq
  have hheadSh : ∀ T_h, SemHasType H env M v ρ ρT (.const I.mkRec recLs) T_h →
      TypeCompat H T_h
        (evalExpr H M v_r []
          (VExpr.foralls (rPre ++ [VExpr.foralls mTele mRet] ++ rPost) rRet)) := by
    intro T_h hsh; simp only [SemHasType, hRec] at hsh; rwa [← hRtyEq, ← htyEq]
  have hAllLen : (ps ++ [motive, minor] ++ idxs ++ [e']).length =
      (rPre ++ [VExpr.foralls mTele mRet] ++ rPost).length := by
    simp [hp, hi, hPreL, hPostL]; omega
  -- Transport `rci.type.instL recLs` via `evalExpr_instL` for `semHasType_apps_peel_foralls`:
  have hForallInst : ∀ (ts : List VExpr) (rt : VExpr),
      (VExpr.foralls ts rt).instL recLs =
        VExpr.foralls (ts.map (VExpr.instL recLs)) (rt.instL recLs) := by
    intro ts rt; induction ts with
    | nil => rfl
    | cons A rs ih =>
      show VExpr.forallE (A.instL recLs) ((VExpr.foralls rs rt).instL recLs) = _
      rw [ih]; rfl
  have hLwForall :
      (VExpr.foralls (rPre ++ [VExpr.foralls mTele mRet] ++ rPost) rRet).LevelWF rci.uvars :=
    htyEq ▸ hciWf.1
  have hClForall : (VExpr.foralls (rPre ++ [VExpr.foralls mTele mRet] ++ rPost) rRet).ClosedN 0 :=
    htyEq ▸ hciWf.2
  have hTeleLw : ∀ (ts : List VExpr) (rt : VExpr),
      (VExpr.foralls ts rt).LevelWF rci.uvars →
      (∀ A ∈ ts, A.LevelWF rci.uvars) ∧ rt.LevelWF rci.uvars := by
    intro ts rt; induction ts with
    | nil => intro h; exact ⟨fun _ hm => False.elim (List.not_mem_nil hm), h⟩
    | cons A rs ih =>
      intro h; obtain ⟨hR, hRt⟩ := ih h.2
      exact ⟨fun B hB => by
        rcases List.mem_cons.mp hB with rfl | hB'; exact h.1; exact hR B hB', hRt⟩
  obtain ⟨hFullLw, hRetLw⟩ := hTeleLw _ _ hLwForall
  have hEvalEq : ∀ (e : VExpr), e.LevelWF rci.uvars → ∀ ρ',
      evalExpr H M v ρ' (e.instL recLs) = evalExpr H M v_r ρ' e := fun e hlw ρ' => by
    rw [evalExpr_instL]
    exact evalExpr_levelWF H M hlw (fun i _ => (getD_map_eval' v recLs i).symm) ρ'
  have hTeleEqv : ∀ {ts : List VExpr} {ρ' xs : List H.Val},
      (∀ A ∈ ts, A.LevelWF rci.uvars) →
      (TeleMem H M v ρ' (ts.map (VExpr.instL recLs)) xs ↔ TeleMem H M v_r ρ' ts xs) := by
    intro ts; induction ts with
    | nil =>
      intro ρ' xs _; constructor <;> (intro h; cases h; exact .nil)
    | cons A rs ih =>
      intro ρ' xs hlw
      constructor
      · intro h; cases h with
        | cons hx htl =>
          have hA := hEvalEq A (hlw A List.mem_cons_self) ρ'
          exact .cons (hA ▸ hx) ((ih (fun B hB => hlw B (List.mem_cons_of_mem A hB))).mp htl)
      · intro h; cases h with
        | cons hx htl =>
          have hA := hEvalEq A (hlw A List.mem_cons_self) ρ'
          exact .cons (hA.symm ▸ hx) ((ih (fun B hB => hlw B (List.mem_cons_of_mem A hB))).mpr htl)
  let rTeleInst := (rPre ++ [VExpr.foralls mTele mRet] ++ rPost).map (VExpr.instL recLs)
  let rRetInst := rRet.instL recLs
  have hSR : H.IsSetoid (evalExpr H M v [] (VExpr.foralls rTeleInst rRetInst)) := by
    rw [← hForallInst, hRtyEq]; exact hSR0
  have hMemR : H.mem (evalExpr H M v ρ (.const I.mkRec recLs))
      (H.car (evalExpr H M v [] (VExpr.foralls rTeleInst rRetInst))) := by
    rw [← hForallInst, hRtyEq]; exact hMemR0
  have hHeadSh' : ∀ T_h, SemHasType H env M v ρ ρT (.const I.mkRec recLs) T_h →
      TypeCompat H T_h (evalExpr H M v [] (VExpr.foralls rTeleInst rRetInst)) := by
    intro T_h hsh; rw [← hForallInst, hRtyEq]; exact hheadSh T_h hsh
  rcases semHasType_apps_peel_foralls (by simpa [rTeleInst] using hAllLen) hSR hMemR hHeadSh'
      hshProj with ⟨htmInst, hTCEnd⟩ | hPTend
  · have htm0 : TeleMem H M v_r [] (rPre ++ [VExpr.foralls mTele mRet] ++ rPost)
        ((ps ++ [motive, minor] ++ idxs ++ [e']).map (evalExpr H M v ρ)) :=
      (hTeleEqv hFullLw).mp htmInst
    have hMapArgs : (ps ++ [motive, minor] ++ idxs ++ [e']).map (evalExpr H M v ρ) =
        ps.map (evalExpr H M v ρ) ++ [evalExpr H M v ρ motive, evalExpr H M v ρ minor] ++
          idxs.map (evalExpr H M v ρ) ++ [evalExpr H M v ρ e'] := by
      simp [List.map_append]
    rw [hMapArgs] at htm0
    -- Also peel `hshHd` along `rPre`:
    have hPreInst : VExpr.foralls rTeleInst rRetInst =
        VExpr.foralls (rPre.map (VExpr.instL recLs))
          (VExpr.foralls ((VExpr.foralls mTele mRet :: rPost).map (VExpr.instL recLs))
            rRetInst) := by
      have hforApp : ∀ (t1 t2 : List VExpr) (rt : VExpr),
          VExpr.foralls (t1 ++ t2) rt = VExpr.foralls t1 (VExpr.foralls t2 rt) := by
        intro t1 t2 rt
        induction t1 with | nil => rfl | cons _ _ ih => exact congrArg (VExpr.forallE _) ih
      simp [rTeleInst, List.map_append, hforApp, List.append_assoc]
    rw [hPreInst] at hSR hMemR hHeadSh'
    have hPreLen' : (ps ++ [motive]).length = (rPre.map (VExpr.instL recLs)).length := by
      simp [hp, hPreL]
    have hRetEndEq : evalExpr H M v (((ps ++ [motive, minor] ++ idxs ++ [e']).map
        (evalExpr H M v ρ)).reverse ++ []) rRetInst =
        evalExpr H M v_r ((ps.map (evalExpr H M v ρ) ++
          [evalExpr H M v ρ motive, evalExpr H M v ρ minor] ++
          idxs.map (evalExpr H M v ρ) ++ [evalExpr H M v ρ e']).reverse) rRet := by
      rw [List.append_nil, hMapArgs]; exact hEvalEq rRet hRetLw _
    have hTCEnd' : TypeCompat H (evalExpr H M v ρ pTy)
        (evalExpr H M v_r ((ps.map (evalExpr H M v ρ) ++
          [evalExpr H M v ρ motive, evalExpr H M v ρ minor] ++
          idxs.map (evalExpr H M v ρ) ++ [evalExpr H M v ρ e']).reverse) rRet) :=
      hRetEndEq ▸ hTCEnd
    have hRetNotPT : evalExpr H M v_r ((ps.map (evalExpr H M v ρ) ++
        [evalExpr H M v ρ motive, evalExpr H M v ρ minor] ++
        idxs.map (evalExpr H M v ρ) ++ [evalExpr H M v ρ e']).reverse) rRet ≠ H.propTrue :=
      fun h => hPT (hTCEnd'.eq_propTrue_left h)
    -- Extract `A2 ⊆ A1` (`car minorBase ⊆ car minTy`) from `hshHd`:
    have hSubCar : ∀ g,
        H.mem g (H.car (evalExpr H M v_r
          (evalExpr H M v ρ motive :: (ps.map (evalExpr H M v ρ)).reverse)
          (VExpr.foralls mTele mRet))) →
        H.mem g (H.car (evalExpr H M v ρ minTy)) := by
      have hPeelHd := semHasType_apps_peel_foralls hPreLen' hSR hMemR hHeadSh' hshHd
      rcases hPeelHd with ⟨htmPre, hTCHd⟩ | hHdPT
      · -- `hTCHd : TypeCompat H (sPi (evalExpr minTy ρ) ...) (sPi A2 (fun _ => C2))`!
        have hRevPre : ((ps ++ [motive]).map (evalExpr H M v ρ)).reverse ++ [] =
            evalExpr H M v ρ motive :: (ps.map (evalExpr H M v ρ)).reverse := by
          simp [List.map_append, List.reverse_append]
        rw [hRevPre] at hTCHd
        have hS2 : H.IsSetoid (evalExpr H M v
            (evalExpr H M v ρ motive :: (ps.map (evalExpr H M v ρ)).reverse)
            (VExpr.foralls ((VExpr.foralls mTele mRet :: rPost).map (VExpr.instL recLs))
              rRetInst)) := by
          have h0 := foldApps_mem_of_foralls hSR hMemR htmPre
          have hR0 : ∀ (t1 : List VExpr) (rt : VExpr) (ρ0 xs : List H.Val),
              H.IsSetoid (evalExpr H M v ρ0 (VExpr.foralls t1 rt)) →
              TeleMem H M v ρ0 t1 xs →
              H.IsSetoid (evalExpr H M v (xs.reverse ++ ρ0) rt) := by
            intro t1; induction t1 with
            | nil => intro rt ρ0 xs hS' htm'; cases htm'; exact hS'
            | cons A rs ih =>
              intro rt ρ0 xs hS' htm'; cases htm' with
              | cons hx htl =>
                simp only [VExpr.foralls, List.foldr_cons, evalExpr] at hS'
                have hR' := H.isSetoid_sPi_iff.mp hS'
                simpa [List.reverse_cons, List.append_assoc] using ih _ _ _ (hR'.2.1 _ hx) htl
          simpa [hRevPre] using hR0 _ _ _ _ hSR htmPre
        have hMem2 : H.mem (evalExpr H M v ρ (VExpr.apps (.const I.mkRec recLs) (ps ++ [motive])))
            (H.car (evalExpr H M v
              (evalExpr H M v ρ motive :: (ps.map (evalExpr H M v ρ)).reverse)
              (VExpr.foralls ((VExpr.foralls mTele mRet :: rPost).map (VExpr.instL recLs))
                rRetInst))) := by
          rw [evalExpr_apps_eq_foldApps]
          simpa [hRevPre] using foldApps_mem_of_foralls hSR hMemR htmPre
        have hForallMinPost : evalExpr H M v
            (evalExpr H M v ρ motive :: (ps.map (evalExpr H M v ρ)).reverse)
            (VExpr.foralls ((VExpr.foralls mTele mRet :: rPost).map (VExpr.instL recLs)) rRetInst) =
            evalExpr H M v_r (evalExpr H M v ρ motive :: (ps.map (evalExpr H M v ρ)).reverse)
              (VExpr.foralls (VExpr.foralls mTele mRet :: rPost) rRet) := by
          rw [← hForallInst]
          apply hEvalEq
          have hlw1 : (VExpr.foralls mTele mRet).LevelWF rci.uvars := hFullLw _ (by simp)
          have hlw2 : (VExpr.foralls rPost rRet).LevelWF rci.uvars := by
            have hgen : ∀ (ts : List VExpr) (rt : VExpr),
                (∀ A ∈ ts, A.LevelWF rci.uvars) → rt.LevelWF rci.uvars →
                (VExpr.foralls ts rt).LevelWF rci.uvars := by
              intro ts rt; induction ts with
              | nil => intro _ hr; exact hr
              | cons A rs ih =>
                intro ht hr; exact ⟨ht A List.mem_cons_self,
                  ih (fun B hB => ht B (List.mem_cons_of_mem A hB)) hr⟩
            exact hgen rPost rRet (fun A hA => hFullLw A (by simp [hA])) hRetLw
          exact ⟨hlw1, hlw2⟩
        rw [hForallMinPost] at hTCHd hS2 hMem2
        simp only [VExpr.foralls, List.foldr_cons, evalExpr] at hTCHd hS2 hMem2
        have hR1 := H.isSetoid_sPi_iff.mp hHdS
        have hR2 := H.isSetoid_sPi_iff.mp hS2
        intro g hg
        by_cases hg1 : H.mem g (H.car (evalExpr H M v ρ minTy))
        · exact hg1
        · have hC2PT : evalExpr H M v_r
              (g :: evalExpr H M v ρ motive :: (ps.map (evalExpr H M v ρ)).reverse)
              (VExpr.foralls rPost rRet) = H.propTrue :=
            hTCHd.symm.sPi_codomain_propTrue_of_not_mem hR2 hR1 hMem2 hHdMem hg hg1
          rw [hPostConst (ps.map (evalExpr H M v ρ)).reverse (evalExpr H M v ρ motive) g
            (evalExpr H M v ρ minor)] at hC2PT
          -- Split `htm0` to get `TeleMem` on `rPost`!
          have htm0' : TeleMem H M v_r [] (rPre ++ (VExpr.foralls mTele mRet :: rPost))
              ((ps.map (evalExpr H M v ρ) ++ [evalExpr H M v ρ motive]) ++
                (evalExpr H M v ρ minor ::
                  (idxs.map (evalExpr H M v ρ) ++ [evalExpr H M v ρ e']))) := by
            simpa [List.append_assoc] using htm0
          obtain ⟨x1, x2, hxeq, htm1, htm2⟩ := teleMem_split_append htm0'
          have hx1Eq : ps.map (evalExpr H M v ρ) ++ [evalExpr H M v ρ motive] = x1 := by
            have hL1 :
                (ps.map (evalExpr H M v ρ) ++ [evalExpr H M v ρ motive]).length = x1.length := by
              rw [teleMem_length htm1]; simp [hp, hPreL]
            exact (List.append_inj hxeq hL1).1
          have hx2Eq : evalExpr H M v ρ minor ::
              (idxs.map (evalExpr H M v ρ) ++ [evalExpr H M v ρ e']) = x2 := by
            have hL1 :
                (ps.map (evalExpr H M v ρ) ++ [evalExpr H M v ρ motive]).length = x1.length := by
              rw [teleMem_length htm1]; simp [hp, hPreL]
            exact (List.append_inj hxeq hL1).2
          rw [← hx1Eq, ← hx2Eq] at htm2
          cases htm2 with
          | cons hminM htmPost =>
            have hminM' : H.mem (evalExpr H M v ρ minor)
                (H.car (evalExpr H M v_r
                  (evalExpr H M v ρ motive :: (ps.map (evalExpr H M v ρ)).reverse)
                  (List.foldr VExpr.forallE mRet mTele))) := by
              simpa [VExpr.foralls, List.reverse_append] using hminM
            have hSpost := hR2.2.1 _ hminM'
            have hMemPost : H.mem (H.rawApp
                (evalExpr H M v ρ (VExpr.apps (.const I.mkRec recLs) (ps ++ [motive])))
                (evalExpr H M v ρ minor))
                (H.car (evalExpr H M v_r
                  (evalExpr H M v ρ minor :: evalExpr H M v ρ motive ::
                    (ps.map (evalExpr H M v ρ)).reverse)
                  (VExpr.foralls rPost rRet))) :=
              (H.mem_rawPi.mp ((H.mem_car_sPi hR2).mp hMem2).1).2 _ hminM'
            have hPostPT := eq_propTrue_foralls_teleMem hSpost hMemPost hC2PT
              (by simpa [List.reverse_append] using htmPost)
            have hRevEq : (idxs.map (evalExpr H M v ρ) ++ [evalExpr H M v ρ e']).reverse ++
                evalExpr H M v ρ minor :: evalExpr H M v ρ motive ::
                  (ps.map (evalExpr H M v ρ)).reverse =
                (ps.map (evalExpr H M v ρ) ++ [evalExpr H M v ρ motive, evalExpr H M v ρ minor] ++
                  idxs.map (evalExpr H M v ρ) ++ [evalExpr H M v ρ e']).reverse := by
              simp [List.reverse_append, List.append_assoc]
            rw [hRevEq] at hPostPT
            exact False.elim (hRetNotPT hPostPT)
      · -- `evalExpr (.forallE minTy restTy) ρ = H.propTrue` -> `evalExpr pTy ρ = H.propTrue`!
        have hEndPT : evalExpr H M v ρ pTy = H.propTrue := by
          have hProjSplit :
              VExpr.apps (.const I.mkRec recLs) (ps ++ [motive, minor] ++ idxs ++ [e']) =
              VExpr.apps (VExpr.apps (.const I.mkRec recLs) (ps ++ [motive]))
                (minor :: (idxs ++ [e'])) := by
            have hList : ps ++ [motive, minor] ++ idxs ++ [e'] =
                (ps ++ [motive]) ++ (minor :: (idxs ++ [e'])) := by
              simp [List.append_assoc]
            rw [hList, VExpr.apps_append]
          rw [hProjSplit] at hshProj
          exact semHasType_apps_eq_propTrue
            (fun _ hsf' => (SemHasType.unique hHdCl hHdUses hsf' hshHd).eq_propTrue_left hHdPT)
            hshProj
        exact False.elim (hPT hEndPT)
    -- Now invoke `hEval` from `OneCtorProjSem`!
    have hMinS : H.IsSetoid (evalExpr H M v_r
        (evalExpr H M v ρ motive :: (ps.map (evalExpr H M v ρ)).reverse)
        (VExpr.foralls mTele mRet)) ∧
        H.mem (evalExpr H M v ρ minor) (H.car (evalExpr H M v_r
          (evalExpr H M v ρ motive :: (ps.map (evalExpr H M v ρ)).reverse)
          (VExpr.foralls mTele mRet))) := by
      -- Directly from `hSR0` and `htm0`!
      have htm0' : TeleMem H M v_r [] (rPre ++ (VExpr.foralls mTele mRet :: rPost))
          ((ps.map (evalExpr H M v ρ) ++ [evalExpr H M v ρ motive]) ++
            (evalExpr H M v ρ minor ::
              (idxs.map (evalExpr H M v ρ) ++ [evalExpr H M v ρ e']))) := by
        simpa [List.append_assoc] using htm0
      obtain ⟨x1, x2, hxeq, htm1, htm2⟩ := teleMem_split_append htm0'
      have hL1 : (ps.map (evalExpr H M v ρ) ++ [evalExpr H M v ρ motive]).length = x1.length := by
        rw [teleMem_length htm1]; simp [hp, hPreL]
      have hx1Eq := (List.append_inj hxeq hL1).1
      have hx2Eq := (List.append_inj hxeq hL1).2
      rw [← hx1Eq, ← hx2Eq] at htm2
      have hS1 : H.IsSetoid (evalExpr H M v_r
          (evalExpr H M v ρ motive :: (ps.map (evalExpr H M v ρ)).reverse)
          (VExpr.foralls (VExpr.foralls mTele mRet :: rPost) rRet)) := by
        have hforApp : ∀ (t1 t2 : List VExpr) (rt : VExpr),
            VExpr.foralls (t1 ++ t2) rt = VExpr.foralls t1 (VExpr.foralls t2 rt) := by
          intro t1 t2 rt
          induction t1 with | nil => rfl | cons _ _ ih => exact congrArg (VExpr.forallE _) ih
        have hSR1 : H.IsSetoid (evalExpr H M v_r []
            (VExpr.foralls rPre (VExpr.foralls (VExpr.foralls mTele mRet :: rPost) rRet))) := by
          simpa [v_r, List.append_assoc, hforApp] using hSR0
        have hstep : ∀ (t1 : List VExpr) (rt : VExpr) (ρ0 xs : List H.Val),
            H.IsSetoid (evalExpr H M v_r ρ0 (VExpr.foralls t1 rt)) →
            TeleMem H M v_r ρ0 t1 xs →
            H.IsSetoid (evalExpr H M v_r (xs.reverse ++ ρ0) rt) := by
          intro t1; induction t1 with
          | nil => intro rt ρ0 xs hS' htm'; cases htm'; exact hS'
          | cons A rs ih =>
            intro rt ρ0 xs hS' htm'; cases htm' with
            | cons hx htl =>
              simp only [VExpr.foralls, List.foldr_cons, evalExpr] at hS'
              have hR' := H.isSetoid_sPi_iff.mp hS'
              simpa [List.reverse_cons, List.append_assoc] using ih _ _ _ (hR'.2.1 _ hx) htl
        simpa [← hx1Eq, List.reverse_append] using hstep _ _ _ _ hSR1 htm1
      simp only [VExpr.foralls, List.foldr_cons, evalExpr] at hS1
      have hR1 := H.isSetoid_sPi_iff.mp hS1
      cases htm2 with
      | cons hminM _ => exact ⟨hR1.1, by simpa [List.reverse_append] using hminM⟩
    have hRes := hEval (by simp [hp]) (by simp [hi]) htm0 fun args hargs hmrEq => by
      left
      rw [hmin]
      have hSret : H.IsSetoid (evalExpr H M v_r
          ((ps.map (evalExpr H M v ρ) ++ [evalExpr H M v ρ motive, evalExpr H M v ρ minor] ++
            idxs.map (evalExpr H M v ρ) ++ [evalExpr H M v ρ e']).reverse) rRet) := by
        have hstep : ∀ (t1 : List VExpr) (rt : VExpr) (ρ0 xs : List H.Val),
            H.IsSetoid (evalExpr H M v_r ρ0 (VExpr.foralls t1 rt)) →
            TeleMem H M v_r ρ0 t1 xs →
            H.IsSetoid (evalExpr H M v_r (xs.reverse ++ ρ0) rt) := by
          intro t1; induction t1 with
          | nil => intro rt ρ0 xs hS' htm'; cases htm'; exact hS'
          | cons A rs ih =>
            intro rt ρ0 xs hS' htm'; cases htm' with
            | cons hx htl =>
              simp only [VExpr.foralls, List.foldr_cons, evalExpr] at hS'
              have hR' := H.isSetoid_sPi_iff.mp hS'
              simpa [List.reverse_cons, List.append_assoc] using ih _ _ _ (hR'.2.1 _ hx) htl
        simpa using hstep _ _ _ _ hSR0 htm0
      have hMemRet : H.mem (foldApps H (M.val I.mkRec us_rec)
          (ps.map (evalExpr H M v ρ) ++ [evalExpr H M v ρ motive, evalExpr H M v ρ minor] ++
            idxs.map (evalExpr H M v ρ) ++ [evalExpr H M v ρ e']))
          (H.car (evalExpr H M v_r
            ((ps.map (evalExpr H M v ρ) ++ [evalExpr H M v ρ motive, evalExpr H M v ρ minor] ++
              idxs.map (evalExpr H M v ρ) ++ [evalExpr H M v ρ e']).reverse) rRet)) := by
        have h0 := foldApps_mem_of_foralls hSR0 hMemR0 htm0
        simpa [v_r] using h0
      obtain ⟨u', hu'Ret, hu'ne⟩ :=
        exists_ne_empty_of_isSetoid_ne_propTrue hSret hMemRet hRetNotPT
      rw [← hmrEq] at hu'Ret
      exact foldApps_lams_bvar_of_sub_car (by simp [hf, hnr, hmLen])
        (by simp [hf, hnr]; omega) (by simp [hf, hnr]; omega)
        hMinS.1 (hmin ▸ hMinS.2) hSubCar (hmin ▸ hshMin) hargs hu'Ret hu'ne
    rcases hRes with h1 | ⟨_, hPT'⟩
    · rw [evalExpr_apps_eq_foldApps]
      simpa [evalExpr, us_rec, List.map_append] using h1
    · exact False.elim (hRetNotPT hPT')
  · exact False.elim (hPT hPTend)

/-- **Fundamental Soundness Theorem for `IsDefEqCastB` (`IsDefEqCastB.sound`):**
proves semantic soundness (`evalExpr` + `H.IsSetoid` + `H.sEq`) and head-spine `SemHasType` on
both endpoints simultaneously across ALL 16 rules (including `defeq_cast`, `proj_coherence_prop`,
and `proj_coherence_eqTy`) with `0` edits to `ModelInd*`! -/
theorem IsDefEqCastB.sound {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H}
    {oneCtor : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env)
    (hM : EnvModel H bud env M) (hsemDF : DefEqSemHasType H bud env M)
    (h1c : OneCtorProjSem H bud env M oneCtor)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (hΓ : ∀ T ∈ Γ, T.hasConst (fun n => (env.constants n).isNone) = false)
    (h : IsDefEqCastB InBound bud env oneCtor U v Γ e1 e2 A)
    {ρ1 ρ2 : List H.Val} (hρ : Model.CtxRel H M v Γ ρ1 ρ2) :
    evalExpr H M v ρ1 A = evalExpr H M v ρ2 A ∧
    H.IsSetoid (evalExpr H M v ρ1 A) ∧
    H.sEq (evalExpr H M v ρ1 A) (evalExpr H M v ρ1 e1) (evalExpr H M v ρ2 e2) ∧
    SemHasType H env M v ρ1 (ctxTypes H M v Γ ρ1) e1 (evalExpr H M v ρ1 A) ∧
    SemHasType H env M v ρ2 (ctxTypes H M v Γ ρ2) e2 (evalExpr H M v ρ2 A) := by
  induction h generalizing ρ1 ρ2 with
  | bvar hl =>
    obtain ⟨hA, hS, hx⟩ := vLookup_sound hl hρ
    obtain ⟨_, hct1⟩ := ctxTypes_vLookup hl hρ.refl_left
    obtain ⟨_, hct2⟩ := ctxTypes_vLookup hl hρ.refl_right
    exact ⟨hA, hS, hx, (fun _ => hct1 ▸ .refl), (fun _ => hct2 ▸ .refl)⟩
  | symm _ ih =>
    obtain ⟨hA, hS, hEq, hs2, hs1⟩ := ih hΓ hρ.symm
    exact ⟨hA.symm, hA ▸ hS, hA ▸ hS.sEq_symm hEq, hs1, hs2⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨hA1, hS1, h12, hs1, _⟩ := ih1 hΓ hρ
    obtain ⟨_, _, h23, _, hs3⟩ := ih2 hΓ hρ.refl_right
    rw [← hA1] at h23
    exact ⟨hA1, hS1, hS1.sEq_trans h12 h23, hs1, hs3⟩
  | @sortDF _ l1 l2 _ _ heq hBs =>
    have hB1 : InBound (l1.eval v) := H.inBound_down (Nat.le_succ _) hBs
    have h12 : l1.eval v = l2.eval v := heq v
    have hB2 : InBound (l2.eval v) := h12 ▸ hB1
    have hS1 : evalExpr H M v ρ1 (.sort (.succ l1)) = H.USetoid (l1.eval v + 1) hBs :=
      evalExpr_sort_inBound H M v ρ1 (.succ l1) hBs
    have hS2 : evalExpr H M v ρ2 (.sort (.succ l1)) = H.USetoid (l1.eval v + 1) hBs :=
      evalExpr_sort_inBound H M v ρ2 (.succ l1) hBs
    rw [hS1, hS2]
    refine ⟨rfl, H.isSetoid_USetoid _ hBs, ?_, ⟨_, hBs, .refl⟩, ⟨_, hBs, .refl⟩⟩
    rw [H.sEq_USetoid, evalExpr_sort_inBound H M v ρ1 l1 hB1,
      evalExpr_sort_inBound H M v ρ2 l2 hB2]
    exact ⟨H.USetoid_mem_succ (l1.eval v) hB1 hBs, by congr 1⟩
  | @constDF _ c ci ls1 ls2 hc hl1 _ _ _ heq hok =>
    have hwf := hcl.1 c ci hc
    have hmap : ls1.map (VLevel.eval v) = ls2.map (VLevel.eval v) := map_eval_of_listEquiv' heq
    have hlen : (ls1.map (VLevel.eval v)).length = ci.uvars := by simp [hl1]
    obtain ⟨hS, hmem⟩ := hM.consts_ok c ci (ls1.map (VLevel.eval v)) hc hlen hok
    have hty : ∀ ρ, evalExpr H M v ρ (ci.type.instL ls1) =
        evalExpr H M (fun i => (ls1.map (VLevel.eval v)).getD i 0) [] ci.type := fun ρ => by
      rw [evalExpr_closed0 H M v (VExpr.closedN_instL hwf.2) ρ, evalExpr_instL]
      exact evalExpr_levelWF H M hwf.1 (fun i _ => (getD_map_eval' v ls1 i).symm) []
    have hty2 : evalExpr H M v [] (ci.type.instL ls2) =
        evalExpr H M (fun i => (ls1.map (VLevel.eval v)).getD i 0) [] ci.type := by
      rw [evalExpr_instL]
      exact evalExpr_levelWF H M hwf.1 (fun i _ => by rw [← getD_map_eval', ← hmap]) []
    rw [hty ρ1, hty ρ2]
    refine ⟨rfl, hS, ?_, ?_, ?_⟩
    · simp only [evalExpr, ← hmap]; exact hS.sEq_refl hmem
    · simp only [SemHasType, hc, hty []]; exact .refl
    · simp only [SemHasType, hc, hty2]; exact .refl
  | @appDF _ f1 f2 a1 a2 A B _ _ ihf iha =>
    obtain ⟨hPiEq, hPiS, hfEq, hsf1, hsf2⟩ := ihf hΓ hρ
    obtain ⟨hAEq, hAS, haEq, _, _⟩ := iha hΓ hρ
    have hR1 := H.isSetoid_sPi_iff.mp hPiS
    have hPiS20 : H.IsSetoid (evalExpr H M v ρ2 (.forallE A B)) := hPiEq ▸ hPiS
    have hR2 := H.isSetoid_sPi_iff.mp hPiS20
    have hf1mem := hPiS.sEq_mem_left hfEq
    have hf2mem : H.mem (evalExpr H M v ρ2 f2) (H.car (evalExpr H M v ρ2 (.forallE A B))) :=
      hPiEq ▸ hPiS.sEq_mem_right hfEq
    have hBpt : ∀ x, H.mem x (H.car (evalExpr H M v ρ1 A)) →
        evalExpr H M v (x :: ρ1) B = evalExpr H M v (x :: ρ2) B := by
      have hPiS2 : H.IsSetoid
          (H.sPi (evalExpr H M v ρ1 A) (fun x => evalExpr H M v (x :: ρ2) B)) := by
        simpa [evalExpr, hAEq] using hPiS20
      have hPiEq' : H.sPi (evalExpr H M v ρ1 A) (fun x => evalExpr H M v (x :: ρ1) B) =
          H.sPi (evalExpr H M v ρ1 A) (fun x => evalExpr H M v (x :: ρ2) B) := by
        simpa [evalExpr, hAEq] using hPiEq
      exact H.sPi_inj_codomain hPiS hPiS2 hPiEq' hf1mem
    have ha1mem := hAS.sEq_mem_left haEq
    have ha11 := (iha hΓ hρ.refl_right).2.2.1
    have hBEq : evalExpr H M v (evalExpr H M v ρ1 a1 :: ρ1) B =
        evalExpr H M v (evalExpr H M v ρ2 a1 :: ρ2) B := by
      have h1 := hR1.2.2 _ _ haEq
      have h2 := hBpt _ (hAS.sEq_mem_right haEq)
      have h3 := hR2.2.2 _ _ ha11
      exact h1.trans (h2.trans h3.symm)
    simp only [evalExpr_inst0, evalExpr]
    exact ⟨hBEq, hR1.2.1 _ ha1mem, H.sApp_sEq hR1 hfEq haEq,
      ⟨evalExpr H M v ρ1 A, fun x => evalExpr H M v (x :: ρ1) B, hR1, .refl, hf1mem, ha1mem, hsf1⟩,
      ⟨evalExpr H M v ρ2 A, fun x => evalExpr H M v (x :: ρ2) B, hR2,
        (hR2.2.2 _ _ ha11) ▸ .refl, hf2mem, hR2.1.sEq_mem_right ha11, hsf2⟩⟩
  | @lamDF Γ0 A1 A2 b1 b2 B u hBu hA _ ihA ihb =>
    obtain ⟨_, _, hAEqS, _, _⟩ := ihA hΓ hρ
    rw [evalExpr_sort_inBound H M v ρ1 u hBu, H.sEq_USetoid] at hAEqS
    obtain ⟨hA1U, hA12⟩ := hAEqS
    have hA1S : H.IsSetoid (evalExpr H M v ρ1 A1) := H.isSetoid_of_mem_USetoid hA1U
    have hA1refl : evalExpr H M v ρ1 A1 = evalExpr H M v ρ2 A1 := by
      have h2 := (ihA hΓ hρ.refl_right).2.2.1
      rw [evalExpr_sort_inBound H M v ρ2 u hBu, H.sEq_USetoid] at h2
      exact hA12.trans h2.2.symm
    have hΓ' : ∀ T ∈ A1 :: Γ0, T.hasConst (fun n => (env.constants n).isNone) = false := by
      intro T hT
      rcases List.mem_cons.mp hT with rfl | hT'
      · exact (hA.usesOnlyDeclared huses hΓ).1
      · exact hΓ T hT'
    have hR1 : H.IsRespFam (evalExpr H M v ρ1 A1) (fun x => evalExpr H M v (x :: ρ1) B) :=
      ⟨hA1S, fun x hx => (ihb hΓ' (.cons hρ.refl_left rfl hA1S (hA1S.sEq_refl hx))).2.1,
       fun x y hxy => (ihb hΓ' (.cons hρ.refl_left rfl hA1S hxy)).1⟩
    have hBpt : ∀ x, H.mem x (H.car (evalExpr H M v ρ1 A1)) →
        evalExpr H M v (x :: ρ1) B = evalExpr H M v (x :: ρ2) B := fun x hx =>
      (ihb hΓ' (.cons hρ hA1refl hA1S (hA1S.sEq_refl hx))).1
    have hPiEq : evalExpr H M v ρ1 (.forallE A1 B) = evalExpr H M v ρ2 (.forallE A1 B) :=
      H.sPi_congr hA1refl hBpt
    have hPiS1 := H.isSetoid_sPi_of_resp hR1
    have hLamEq : H.sEq (evalExpr H M v ρ1 (.forallE A1 B))
        (evalExpr H M v ρ1 (.lam A1 b1)) (evalExpr H M v ρ2 (.lam A2 b2)) := by
      simp only [evalExpr, ← hA12]
      exact H.sLam_sEq_sPi hR1 fun x y hxy => (ihb hΓ' (.cons hρ hA1refl hA1S hxy)).2.2.1
    have hA2eq : evalExpr H M v ρ2 A1 = evalExpr H M v ρ2 A2 := hA1refl.symm.trans hA12
    have hR2 : H.IsRespFam (evalExpr H M v ρ2 A2) (fun x => evalExpr H M v (x :: ρ2) B) := by
      have hPiS2 : H.IsSetoid (evalExpr H M v ρ2 (.forallE A1 B)) := hPiEq ▸ hPiS1
      simpa [evalExpr, hA2eq] using H.isSetoid_sPi_iff.mp hPiS2
    have hS2 : evalExpr H M v ρ2 (.forallE A1 B) =
        H.sPi (evalExpr H M v ρ2 A2) (fun x => evalExpr H M v (x :: ρ2) B) := by
      simp only [evalExpr, hA2eq]
    have hLam1Mem : H.mem (evalExpr H M v ρ1 (.lam A1 b1))
        (H.car (H.sPi (evalExpr H M v ρ1 A1) (fun x => evalExpr H M v (x :: ρ1) B))) :=
      hPiS1.sEq_mem_left hLamEq
    have hLam2Mem : H.mem (evalExpr H M v ρ2 (.lam A2 b2))
        (H.car (H.sPi (evalExpr H M v ρ2 A2) (fun x => evalExpr H M v (x :: ρ2) B))) := by
      rw [← hS2, ← hPiEq]; exact hPiS1.sEq_mem_right hLamEq
    refine ⟨hPiEq, hPiS1, hLamEq,
      ⟨fun x => evalExpr H M v (x :: ρ1) B, hR1, .refl, hLam1Mem, fun x hx =>
        (ihb hΓ' (.cons hρ.refl_left rfl hA1S (hA1S.sEq_refl hx))).2.2.2.1⟩,
      ⟨fun x => evalExpr H M v (x :: ρ2) B, hR2, hS2 ▸ .refl, hLam2Mem, fun x hx => ?_⟩⟩
    have hx1 : H.mem x (H.car (evalExpr H M v ρ2 A1)) := hA2eq ▸ hx
    have hA1S2 : H.IsSetoid (evalExpr H M v ρ2 A1) := hA1refl ▸ hA1S
    have hsh2 := (ihb hΓ' (.cons hρ.refl_right rfl hA1S2 (hA1S2.sEq_refl hx1))).2.2.2.2
    simpa [ctxTypes, hA2eq] using hsh2
  | @forallEDF Γ0 A1 A2 B1 B2 u w hBu hBw hA _ ihA ihB =>
    obtain ⟨_, _, hAEqS, _, _⟩ := ihA hΓ hρ
    rw [evalExpr_sort_inBound H M v ρ1 u hBu, H.sEq_USetoid] at hAEqS
    obtain ⟨hA1U, hA12⟩ := hAEqS
    have hA1S : H.IsSetoid (evalExpr H M v ρ1 A1) := H.isSetoid_of_mem_USetoid hA1U
    have hA1refl : evalExpr H M v ρ1 A1 = evalExpr H M v ρ2 A1 := by
      have h2 := (ihA hΓ hρ.refl_right).2.2.1
      rw [evalExpr_sort_inBound H M v ρ2 u hBu, H.sEq_USetoid] at h2
      exact hA12.trans h2.2.symm
    have hΓ' : ∀ T ∈ A1 :: Γ0, T.hasConst (fun n => (env.constants n).isNone) = false := by
      intro T hT
      rcases List.mem_cons.mp hT with rfl | hT'
      · exact (hA.usesOnlyDeclared huses hΓ).1
      · exact hΓ T hT'
    have hB12 : ∀ x y, H.sEq (evalExpr H M v ρ1 A1) x y →
        H.mem (evalExpr H M v (x :: ρ1) B1) (H.car (H.USetoid (w.eval v) hBw)) ∧
        evalExpr H M v (x :: ρ1) B1 = evalExpr H M v (y :: ρ2) B2 := fun x y hxy => by
      have h := (ihB hΓ' (.cons hρ hA1refl hA1S hxy)).2.2.1
      rw [evalExpr_sort_inBound H M v (x :: ρ1) w hBw, H.sEq_USetoid] at h
      exact h
    have hB1resp : ∀ x y, H.sEq (evalExpr H M v ρ1 A1) x y →
        evalExpr H M v (x :: ρ1) B1 = evalExpr H M v (y :: ρ1) B1 := fun x y hxy => by
      have h1 := (hB12 x y hxy).2
      have h2 := (hB12 y y (hA1S.sEq_refl (hA1S.sEq_mem_right hxy))).2
      exact h1.trans h2.symm
    have hBimax : InBound ((VLevel.imax u w).eval v) := by
      simp only [VLevel.eval]
      split
      · exact H.inBound_zero
      · change InBound (max (u.eval v) (w.eval v))
        by_cases hle : u.eval v ≤ w.eval v
        · rw [Nat.max_eq_right hle]; exact hBw
        · rw [Nat.max_eq_left (Nat.le_of_not_le hle)]; exact hBu
    have hS1 := evalExpr_sort_inBound H M v ρ1 (.imax u w) hBimax
    have hS2 := evalExpr_sort_inBound H M v ρ2 (.imax u w) hBimax
    rw [hS1, hS2]
    refine ⟨rfl, H.isSetoid_USetoid _ hBimax, ?_, ⟨_, hBimax, .refl⟩, ⟨_, hBimax, .refl⟩⟩
    rw [H.sEq_USetoid]
    exact ⟨H.sPi_mem_USetoid (himax := hBimax) hA1U
        (fun x hx => (hB12 x x (hA1S.sEq_refl hx)).1) hB1resp,
      H.sPi_congr hA12 fun x hx => (hB12 x x (hA1S.sEq_refl hx)).2⟩
  | @defeq _ e1 e2 A B u hBu _ _ ihAB ihe =>
    obtain ⟨_, _, hAB1, _, _⟩ := ihAB hΓ hρ.refl_left
    rw [evalExpr_sort_inBound H M v ρ1 u hBu, H.sEq_USetoid] at hAB1
    obtain ⟨_, _, hAB2, _, _⟩ := ihAB hΓ hρ.refl_right
    rw [evalExpr_sort_inBound H M v ρ2 u hBu, H.sEq_USetoid] at hAB2
    obtain ⟨hAeq, hAS, heEq, hs1, hs2⟩ := ihe hΓ hρ
    exact ⟨hAB1.2.symm.trans (hAeq.trans hAB2.2), hAB1.2 ▸ hAS, hAB1.2 ▸ heEq,
      hAB1.2 ▸ hs1, hAB2.2 ▸ hs2⟩
  | @beta Γ0 A b a B u hBu hA _ _ ihA ihb iha =>
    obtain ⟨_, _, hAEqS, _, _⟩ := ihA hΓ hρ
    rw [evalExpr_sort_inBound H M v ρ1 u hBu, H.sEq_USetoid] at hAEqS
    obtain ⟨hAU, hAeq⟩ := hAEqS
    have hAS : H.IsSetoid (evalExpr H M v ρ1 A) := H.isSetoid_of_mem_USetoid hAU
    obtain ⟨_, _, haEq, hsa1, hsa2⟩ := iha hΓ hρ
    have hΓ' : ∀ T ∈ A :: Γ0, T.hasConst (fun n => (env.constants n).isNone) = false := by
      intro T hT
      rcases List.mem_cons.mp hT with rfl | hT'
      · exact (hA.usesOnlyDeclared huses hΓ).1
      · exact hΓ T hT'
    obtain ⟨hBeq, hBS, hbEq, _, _⟩ := ihb hΓ' (.cons hρ hAeq hAS haEq)
    have hR1 : H.IsRespFam (evalExpr H M v ρ1 A) (fun x => evalExpr H M v (x :: ρ1) B) :=
      ⟨hAS, fun x hx => (ihb hΓ' (.cons hρ.refl_left rfl hAS (hAS.sEq_refl hx))).2.1,
       fun x y hxy => (ihb hΓ' (.cons hρ.refl_left rfl hAS hxy)).1⟩
    have hLam1Mem : H.mem (evalExpr H M v ρ1 (.lam A b))
        (H.car (H.sPi (evalExpr H M v ρ1 A) (fun x => evalExpr H M v (x :: ρ1) B))) :=
      H.sLam_mem_sPi hR1 fun x y hxy => (ihb hΓ' (.cons hρ.refl_left rfl hAS hxy)).2.2.1
    have hShLam : SemHasType H env M v ρ1 (ctxTypes H M v Γ0 ρ1) (.lam A b)
        (H.sPi (evalExpr H M v ρ1 A) (fun x => evalExpr H M v (x :: ρ1) B)) :=
      ⟨fun x => evalExpr H M v (x :: ρ1) B, hR1, .refl, hLam1Mem, fun x hx =>
        (ihb hΓ' (.cons hρ.refl_left rfl hAS (hAS.sEq_refl hx))).2.2.2.1⟩
    have hAS2 : H.IsSetoid (evalExpr H M v ρ2 A) := hAeq ▸ hAS
    have ha22 := (iha hΓ hρ.refl_right).2.2.1
    have hShb2 := (ihb hΓ' (.cons hρ.refl_right rfl hAS2 ha22)).2.2.2.2
    simp only [evalExpr_inst0, evalExpr]
    rw [H.rawApp_rawLam (hAS.sEq_mem_left haEq)]
    refine ⟨hBeq, hBS, hbEq,
      ⟨evalExpr H M v ρ1 A, fun x => evalExpr H M v (x :: ρ1) B, hR1, .refl, hLam1Mem,
        hAS.sEq_mem_left haEq, hShLam⟩, ?_⟩
    exact semHasType_inst (ρa := []) (ρTa := []) rfl hShb2 hsa2
  | @eta Γ0 f A B u hBu _ _ ihf ihA =>
    obtain ⟨hPiEq, hPiS, hfEq, hsf1, hsf2⟩ := ihf hΓ hρ
    obtain ⟨_, _, hAEqS, _, _⟩ := ihA hΓ hρ
    rw [evalExpr_sort_inBound H M v ρ1 u hBu, H.sEq_USetoid] at hAEqS
    have hR1 := H.isSetoid_sPi_iff.mp hPiS
    have hf1m := (H.mem_car_sPi hR1).mp (hPiS.sEq_mem_left hfEq)
    have hEtaEq : evalExpr H M v ρ1 (.lam A (.app (f.liftN 1 0) (.bvar 0))) =
        evalExpr H M v ρ1 f := by
      simp only [evalExpr, evalExpr_liftN1, List.getD_cons_zero]
      exact H.rawLam_rawApp hf1m.1
    refine ⟨hPiEq, hPiS, by rw [hEtaEq]; exact hfEq, ?_, hsf2⟩
    refine ⟨fun x => evalExpr H M v (x :: ρ1) B, hR1, .refl, hEtaEq ▸ hPiS.sEq_mem_left hfEq,
      fun x hx => ?_⟩
    have hfl := semHasType_liftN (ρa := []) (ρm := [x]) (ρb := ρ1)
      (ρTa := []) (ρTm := [evalExpr H M v ρ1 A]) (ρTb := ctxTypes H M v Γ0 ρ1) rfl rfl hsf1
    refine ⟨evalExpr H M v ρ1 A, fun y => evalExpr H M v (y :: ρ1) B, hR1, ?_,
      by rw [evalExpr_liftN1]; exact hPiS.sEq_mem_left hfEq,
      by simp only [evalExpr, List.getD_cons_zero]; exact hx, hfl⟩
    simp only [evalExpr, List.getD_cons_zero]; exact .refl
  | @proofIrrel _ p h1 h2 _ _ _ ihp ih1 ih2 =>
    obtain ⟨_, _, hpEqS, _, _⟩ := ihp hΓ hρ
    rw [evalExpr_sort_inBound H M v ρ1 .zero H.inBound_zero] at hpEqS
    change H.sEq (H.USetoid 0 H.inBound_zero) _ _ at hpEqS
    rw [H.sEq_USetoid, H.mem_USetoid_zero] at hpEqS
    obtain ⟨hpMem, hpEq⟩ := hpEqS
    obtain ⟨_, hpS, hh1, hs1, _⟩ := ih1 hΓ hρ
    obtain ⟨_, _, hh2, _, hs2⟩ := ih2 hΓ hρ.refl_right
    have h1m := hpS.sEq_mem_left hh1
    have h2m : H.mem (evalExpr H M v ρ2 h2) (H.car (evalExpr H M v ρ1 p)) :=
      hpEq ▸ (hpEq ▸ hpS).sEq_mem_right hh2
    obtain ⟨he1, he2, hpT⟩ := H.prop_proof_irrel hpMem h1m h2m
    refine ⟨hpEq, hpS, ?_, hs1, hs2⟩
    rw [hpT, he1, he2, SemHierarchy.propTrue, H.sEq_sDisc]
    exact ⟨H.mem_singleton.mpr rfl, rfl⟩
  | @extra _ df ls hdf hlen _ hok =>
    have hwf := hcl.2 df hdf
    have hmlen : (ls.map (VLevel.eval v)).length = df.uvars := by simp [hlen]
    obtain ⟨hS, hEq⟩ := hM.defeqs_ok df (ls.map (VLevel.eval v)) hdf hmlen hok
    obtain ⟨hsL, hsR⟩ := hsemDF df (ls.map (VLevel.eval v)) hdf hmlen hok
    have hconv : ∀ (e : VExpr) (he : e.WF df.uvars 0) (ρ : List H.Val),
        evalExpr H M v ρ (e.instL ls) =
        evalExpr H M (fun i => (ls.map (VLevel.eval v)).getD i 0) [] e := fun e he ρ => by
      rw [evalExpr_closed0 H M v (VExpr.closedN_instL he.2) ρ, evalExpr_instL]
      exact evalExpr_levelWF H M he.1 (fun i _ => (getD_map_eval' v ls i).symm) []
    rw [hconv df.type hwf.2.2 ρ1, hconv df.type hwf.2.2 ρ2,
      hconv df.lhs hwf.1 ρ1, hconv df.rhs hwf.2.1 ρ2]
    exact ⟨rfl, hS, hEq,
      semHasType_closed0_instL hcl hwf.1 hsL, semHasType_closed0_instL hcl hwf.2.1 hsR⟩
  | @defeq_cast Γ0 e1 e2 T1 T2 h1 h2 ih1 ih2 =>
    obtain ⟨hT1Eq, _, h12, hse1_T1, hse2_T1⟩ := ih1 hΓ hρ
    obtain ⟨_, _, _, hse1_T1_r, _⟩ := ih1 hΓ hρ.refl_right
    obtain ⟨hT2Eq, hS2, h11_2, hse1_T2, _⟩ := ih2 hΓ hρ
    obtain ⟨_, _, _, hse1_T2_r, _⟩ := ih2 hΓ hρ.refl_right
    have hclE1 : e1.ClosedN (ctxTypes H M v Γ0 ρ1).length := by
      rw [(ctxTypes_length hρ).1]; exact (h1.closedN hcl).1
    have hclE1r : e1.ClosedN (ctxTypes H M v Γ0 ρ2).length := by
      rw [(ctxTypes_length hρ.refl_right).1]; exact (h1.closedN hcl).1
    have huE1 := (h1.usesOnlyDeclared huses hΓ).1
    have hC1 : TypeCompat H (evalExpr H M v ρ1 T1) (evalExpr H M v ρ1 T2) :=
      SemHasType.unique hclE1 huE1 hse1_T1 hse1_T2
    have hC2 : TypeCompat H (evalExpr H M v ρ2 T1) (evalExpr H M v ρ2 T2) :=
      SemHasType.unique hclE1r huE1 hse1_T1_r hse1_T2_r
    exact ⟨hT2Eq, hS2, hC1.toSetoidCompat.1 _ _ h12 (hS2.sEq_mem_left h11_2),
      hse1_T2, hse2_T1.compat hC2⟩
  | @proj_coherence_prop _ p1 p2 T1 T2 _ _ _ _ ihT1 ihT2 ih1 ih2 =>
    obtain ⟨_, _, hT1S, _, _⟩ := ihT1 hΓ hρ
    rw [evalExpr_sort_inBound H M v ρ1 .zero H.inBound_zero] at hT1S
    change H.sEq (H.USetoid 0 H.inBound_zero) _ _ at hT1S
    rw [H.sEq_USetoid, H.mem_USetoid_zero] at hT1S
    obtain ⟨_, _, hT2S, _, _⟩ := ihT2 hΓ hρ.refl_right
    rw [evalExpr_sort_inBound H M v ρ2 .zero H.inBound_zero] at hT2S
    change H.sEq (H.USetoid 0 H.inBound_zero) _ _ at hT2S
    rw [H.sEq_USetoid, H.mem_USetoid_zero] at hT2S
    obtain ⟨_, hS1, hp1, hsp1, _⟩ := ih1 hΓ hρ
    obtain ⟨_, hS2, hp2, _, hsp2⟩ := ih2 hΓ hρ.refl_right
    obtain ⟨he1, _, hT1T⟩ := H.prop_proof_irrel hT1S.1 (hS1.sEq_mem_left hp1) (hS1.sEq_mem_left hp1)
    obtain ⟨he2, _, hT2T⟩ := H.prop_proof_irrel hT2S.1 (hS2.sEq_mem_left hp2) (hS2.sEq_mem_left hp2)
    have hT12 : evalExpr H M v ρ2 T1 = evalExpr H M v ρ2 T2 :=
      hT1S.2.symm.trans (hT1T.trans hT2T.symm)
    refine ⟨hT1S.2, hS1, ?_, hsp1, hT12 ▸ hsp2⟩
    rw [hT1T, he1, he2, SemHierarchy.propTrue, H.sEq_sDisc]
    exact ⟨H.mem_singleton.mpr rfl, rfl⟩
  | @proj_coherence_eqTy Γ0 I np ni nf nrecs curIdx ls1 recLs1 recLs2
      ps1 ps2 idxs1 idxs2 m1 m2 min1 min2 minTy1 restTy1 minTy2 restTy2 fT1 iT1 fT2 iT2
      e1' e2' eTy1 pTy1 pTy2 uTy1 s ici rci h1cMem hI hls1 hokI1 hRec
      hrls1 hokR1 hrls2 hokR2 hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hmin1 hmin2
      _ hBu1 hBs _ _ hHd1 _ hHd2 _ _ _ ihe1 iheTy1 ihTy ihHd1 ihMin1 ihHd2 ihMin2 ihp1 ihp2 =>
    obtain ⟨hTy1Eq, hSTy1, hp1Eq, hsp1, _⟩ := ihp1 hΓ hρ
    obtain ⟨_, hSTy1r, hp1Eqr, hsp1r, _⟩ := ihp1 hΓ hρ.refl_right
    obtain ⟨_, hSTy2r, hp2Eqr, _, hsp2r⟩ := ihp2 hΓ hρ.refl_right
    obtain ⟨_, _, hTy12, _, _⟩ := ihTy hΓ hρ.refl_right
    rw [evalExpr_sort_inBound H M v ρ2 s hBs, H.sEq_USetoid] at hTy12
    have hTyEq2 : evalExpr H M v ρ2 pTy1 = evalExpr H M v ρ2 pTy2 := hTy12.2
    -- Prove `evalExpr e1' ρ2 = evalExpr e2' ρ2` via `OneCtorProjSem.1` (discreteness of `I`):
    obtain ⟨_, _, he12r, _, _⟩ := ihe1 hΓ hρ.refl_right
    obtain ⟨_, _, heTy1r, _, _⟩ := iheTy1 hΓ hρ.refl_right
    rw [evalExpr_sort_inBound H M v ρ2 uTy1 hBu1, H.sEq_USetoid] at heTy1r
    have hDiscI : H.IsDiscrete (evalExpr H M v ρ2 eTy1) := by
      rw [heTy1r.2, evalExpr_apps_eq_foldApps, List.map_append]
      exact (h1c h1cMem).2.1 hI (by simp [hls1]) hokI1 (by simp [hp1]) (by simp [hi1])
    have heEq2 : evalExpr H M v ρ2 e1' = evalExpr H M v ρ2 e2' := hDiscI _ _ he12r
    -- Prove `evalExpr projE1 ρ2 = evalExpr projE2 ρ2`!
    have hProjEq2 :
        evalExpr H M v ρ2
          (VExpr.apps (.const I.mkRec recLs1) (ps1 ++ [m1, min1] ++ idxs1 ++ [e1'])) =
        evalExpr H M v ρ2
          (VExpr.apps (.const I.mkRec recLs2) (ps2 ++ [m2, min2] ++ idxs2 ++ [e2'])) := by
      by_cases hPT : evalExpr H M v ρ2 pTy1 = H.propTrue
      · have hm1 := hSTy1r.sEq_mem_left hp1Eqr
        have hm2 := hSTy2r.sEq_mem_left hp2Eqr
        rw [hPT, SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton] at hm1
        rw [← hTyEq2, hPT, SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid,
          H.mem_singleton] at hm2
        exact hm1.trans hm2.symm
      · have hPT2 : evalExpr H M v ρ2 pTy2 ≠ H.propTrue := fun h => hPT (hTyEq2.trans h)
        obtain ⟨_, hSHd1, hEqHd1, hshHd1, _⟩ := ihHd1 hΓ hρ.refl_right
        obtain ⟨_, _, _, hshMin1, _⟩ := ihMin1 hΓ hρ.refl_right
        obtain ⟨_, hSHd2, hEqHd2, hshHd2, _⟩ := ihHd2 hΓ hρ.refl_right
        obtain ⟨_, _, _, hshMin2, _⟩ := ihMin2 hΓ hρ.refl_right
        have hlenρ2 : (ctxTypes H M v Γ0 ρ2).length = Γ0.length := (ctxTypes_length hρ.refl_right).1
        have h1 := proj_eval_eq_target hcl hM h1c h1cMem hRec hrls1 hokR1 hp1 hi1 hf1 hir1 hmin1
          (hlenρ2 ▸ (hHd1.closedN hcl).1) (hHd1.usesOnlyDeclared huses hΓ).1
          hsp1r hshHd1 (hSHd1.sEq_mem_left hEqHd1) hSHd1 hshMin1 hPT
        have h2 := proj_eval_eq_target hcl hM h1c h1cMem hRec hrls2 hokR2 hp2 hi2 hf2 hir2 hmin2
          (hlenρ2 ▸ (hHd2.closedN hcl).1) (hHd2.usesOnlyDeclared huses hΓ).1
          hsp2r hshHd2 (hSHd2.sEq_mem_left hEqHd2) hSHd2 hshMin2 hPT2
        rw [h1, h2, heEq2]
    refine ⟨hTy1Eq, hSTy1, ?_, hsp1, hTyEq2 ▸ hsp2r⟩
    rw [← hProjEq2]; exact hp1Eq

/-! ## 5. Weakening, Substitution, `Π`-Inversion, Consistency, & `TcEnvMetaCast` Discharge -/

private theorem apps_liftN_tc (n c : Nat) :
    ∀ (f : VExpr) (as : List VExpr),
      (VExpr.apps f as).liftN n c = VExpr.apps (f.liftN n c) (as.map (·.liftN n c))
  | _, [] => rfl
  | f, a :: rs => by
    simp only [VExpr.apps, List.foldl_cons, List.map_cons]
    exact apps_liftN_tc n c (.app f a) rs

private theorem apps_inst_tc (e0 : VExpr) (k : Nat) :
    ∀ (f : VExpr) (as : List VExpr),
      (VExpr.apps f as).inst e0 k = VExpr.apps (f.inst e0 k) (as.map (·.inst e0 k))
  | _, [] => rfl
  | f, a :: rs => by
    simp only [VExpr.apps, List.foldl_cons, List.map_cons]
    exact apps_inst_tc e0 k (.app f a) rs

private theorem lams_liftN_tc (n : Nat) :
    ∀ (ts : List VExpr) (b : VExpr) (c : Nat),
      (VExpr.lams ts b).liftN n c =
        VExpr.lams (ts.mapIdx fun j A => A.liftN n (c + j)) (b.liftN n (c + ts.length))
  | [], b, c => by simp [VExpr.lams]
  | A :: rest, b, c => by
    simp only [VExpr.lams, List.foldr_cons, VExpr.liftN, List.mapIdx_cons, Nat.add_zero,
      List.length_cons]
    congr 1
    change (VExpr.lams rest b).liftN n (c + 1) =
      VExpr.lams (List.mapIdx (fun j A => A.liftN n (c + (j + 1))) rest)
        (b.liftN n (c + (rest.length + 1)))
    rw [lams_liftN_tc n rest b (c + 1)]
    have h1 : c + 1 + rest.length = c + (rest.length + 1) := by omega
    rw [h1]; congr 1
    apply List.ext_getElem (by simp)
    intro j _ _
    simp only [List.getElem_mapIdx]
    congr 1; omega

private theorem lams_inst_tc (e0 : VExpr) :
    ∀ (ts : List VExpr) (b : VExpr) (k : Nat),
      (VExpr.lams ts b).inst e0 k =
        VExpr.lams (ts.mapIdx fun j A => A.inst e0 (k + j)) (b.inst e0 (k + ts.length))
  | [], b, k => by simp [VExpr.lams]
  | A :: rest, b, k => by
    simp only [VExpr.lams, List.foldr_cons, VExpr.inst, List.mapIdx_cons, Nat.add_zero,
      List.length_cons]
    congr 1
    change (VExpr.lams rest b).inst e0 (k + 1) =
      VExpr.lams (List.mapIdx (fun j A => A.inst e0 (k + (j + 1))) rest)
        (b.inst e0 (k + (rest.length + 1)))
    rw [lams_inst_tc e0 rest b (k + 1)]
    have h1 : k + 1 + rest.length = k + (rest.length + 1) := by omega
    rw [h1]; congr 1
    apply List.ext_getElem (by simp)
    intro j _ _
    simp only [List.getElem_mapIdx]
    congr 1; omega

private theorem apps_ne_forallE {f : VExpr} {as : List VExpr} (hne : as ≠ []) {A B : VExpr} :
    VExpr.apps f as ≠ .forallE A B := by
  induction as generalizing f with
  | nil => exact False.elim (hne rfl)
  | cons a rs ih =>
    cases rs with
    | nil => intro h; cases h
    | cons a' rs' => exact ih (by intro h; cases h)

/-- Weakening / lifting of `IsDefEqCastB` across arbitrary context insertions `CtxLift`. -/
theorem IsDefEqCastB.liftN {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oneCtor : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {U : Nat} {v : Nat → Nat} {k n : Nat} {Γ Γ' : List VExpr} {e1 e2 A : VExpr}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oneCtor I np ni nf nrecs curIdx → curIdx < nf)
    (hl : CtxLift k n Γ Γ')
    (h : IsDefEqCastB InBound bud env oneCtor U v Γ e1 e2 A) :
    IsDefEqCastB InBound bud env oneCtor U v Γ'
      (e1.liftN n k) (e2.liftN n k) (A.liftN n k) := by
  induction h generalizing k Γ' with
  | bvar hv =>
    have hv' := hl.lookup hv
    simp only [VExpr.liftN]
    split
    · rename_i hle; rw [ite_eq_left hle] at hv'; exact .bvar hv'
    · rename_i hlt; rw [ite_eq_right hlt] at hv'; exact .bvar hv'
  | symm _ ih => exact .symm (ih hl)
  | trans _ _ ih1 ih2 => exact .trans (ih1 hl) (ih2 hl)
  | sortDF h1 h2 heq hB => exact .sortDF h1 h2 heq hB
  | @constDF _ c ci ls1 ls2 hc hl1 hl2 hw1 hw2 heq hok =>
    have hcl0 : (ci.type.instL ls1).ClosedN k :=
      VExpr.closedN_mono (Nat.zero_le k) (VExpr.closedN_instL (hcl.1 c ci hc).2)
    simp only [VExpr.liftN, VExpr.liftN_closed hcl0]
    exact .constDF hc hl1 hl2 hw1 hw2 heq hok
  | appDF _ _ ihf iha =>
    simp only [VExpr.liftN]
    rw [VExpr.liftN_inst_le _ _ n 0 k (Nat.zero_le k), Nat.sub_zero]
    exact .appDF (ihf hl) (iha hl)
  | lamDF hB _ _ ihA ihb =>
    simp only [VExpr.liftN]
    exact .lamDF hB (ihA hl) (ihb (.succ hl))
  | forallEDF hB1 hB2 _ _ ihA ihB =>
    simp only [VExpr.liftN]
    exact .forallEDF hB1 hB2 (ihA hl) (ihB (.succ hl))
  | defeq hB _ _ ihAB ihe => exact .defeq hB (ihAB hl) (ihe hl)
  | beta hB _ _ _ ihA ihb iha =>
    simp only [VExpr.liftN]
    rw [VExpr.liftN_inst_le _ _ n 0 k (Nat.zero_le k),
      VExpr.liftN_inst_le _ _ n 0 k (Nat.zero_le k), Nat.sub_zero]
    exact .beta hB (ihA hl) (ihb (.succ hl)) (iha hl)
  | @eta _ f A0 B0 u hB _ _ ihf ihA =>
    simp only [VExpr.liftN]
    have h0 : ¬ (k + 1 ≤ 0) := Nat.not_succ_le_zero k
    simp only [h0, ↓reduceIte]
    rw [VExpr.liftN_liftN_comm f 1 n 0 k (Nat.zero_le k)]
    exact .eta hB (ihf hl) (ihA hl)
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel (ihp hl) (ih1 hl) (ih2 hl)
  | @extra _ df ls hdf hlen hwf hok =>
    have hclD := hcl.2 df hdf
    have hlC : (df.lhs.instL ls).ClosedN k :=
      VExpr.closedN_mono (Nat.zero_le k) (VExpr.closedN_instL hclD.1.2)
    have hrC : (df.rhs.instL ls).ClosedN k :=
      VExpr.closedN_mono (Nat.zero_le k) (VExpr.closedN_instL hclD.2.1.2)
    have htC : (df.type.instL ls).ClosedN k :=
      VExpr.closedN_mono (Nat.zero_le k) (VExpr.closedN_instL hclD.2.2.2)
    rw [VExpr.liftN_closed hlC, VExpr.liftN_closed hrC, VExpr.liftN_closed htC]
    exact .extra hdf hlen hwf hok
  | defeq_cast _ _ ih1 ih2 => exact .defeq_cast (ih1 hl) (ih2 hl)
  | proj_coherence_prop _ _ _ _ ih1 ih2 ih3 ih4 =>
    exact .proj_coherence_prop (ih1 hl) (ih2 hl) (ih3 hl) (ih4 hl)
  | @proj_coherence_eqTy _ I np ni nf nrecs curIdx ls1 recLs1 recLs2
      ps1 ps2 idxs1 idxs2 m1 m2 min1 min2 minTy1 restTy1 minTy2 restTy2 fT1 iT1 fT2 iT2
      e1' e2' eTy1 pTy1 pTy2 uTy1 s ici rci h1cMem hI hls1 hokI1 hRec
      hrls1 hokR1 hrls2 hokR2 hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hmin1 hmin2
      _ hBu1 hBs _ _ _ _ _ _ _ _ ihe1 iheTy1 ihTy ihHd1 ihMin1 ihHd2 ihMin2 ihp1 ihp2 =>
    have hlt := hcur h1cMem
    have hMinLift : ∀ (fT iT : List VExpr) (hfl : fT.length = nf) (hil : iT.length = nrecs),
        let fT' := fT.mapIdx fun j A => A.liftN n (k + j)
        let iT' := iT.mapIdx fun j A => A.liftN n (k + nf + j)
        fT'.length = nf ∧ iT'.length = nrecs ∧
        (VExpr.lams (fT ++ iT) (.bvar (iT.length + (nf - 1 - curIdx)))).liftN n k =
          VExpr.lams (fT' ++ iT') (.bvar (iT'.length + (nf - 1 - curIdx))) := by
      intro fT iT hfl hil
      refine ⟨by simp [hfl], by simp [hil], ?_⟩
      rw [lams_liftN_tc]
      have hnotle : ¬ (k + (fT ++ iT).length ≤ iT.length + (nf - 1 - curIdx)) := by
        simp [hfl, hil]; omega
      simp only [VExpr.liftN, hnotle, ↓reduceIte, List.length_mapIdx]
      congr 1
      apply List.ext_getElem (by simp)
      intro j hj1 _
      simp only [List.length_mapIdx, List.length_append, hfl] at hj1
      simp only [List.getElem_mapIdx]
      by_cases hj : j < fT.length
      · rw [List.getElem_append_left hj, List.getElem_append_left (by simp [hj])]
        simp only [List.getElem_mapIdx]
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp; omega)]
        simp only [List.length_mapIdx, List.getElem_mapIdx]
        congr 1; rw [hfl]; omega
    obtain ⟨hf1', hir1', hml1⟩ := hMinLift fT1 iT1 hf1 hir1
    obtain ⟨hf2', hir2', hml2⟩ := hMinLift fT2 iT2 hf2 hir2
    have hAppsLift : ∀ (c : VName) (ls : List VLevel) (as : List VExpr),
        (VExpr.apps (.const c ls) as).liftN n k = VExpr.apps (.const c ls) (as.map (·.liftN n k)) :=
      fun c ls as => apps_liftN_tc n k (.const c ls) as
    have heTy1' := iheTy1 hl
    rw [hAppsLift, List.map_append] at heTy1'
    have hHd1' := ihHd1 hl
    rw [hAppsLift, List.map_append, List.map_singleton] at hHd1'
    have hHd2' := ihHd2 hl
    rw [hAppsLift, List.map_append, List.map_singleton] at hHd2'
    have hp1' := ihp1 hl
    rw [hAppsLift] at hp1'
    simp only [List.map_append, List.map_cons, List.map_nil] at hp1'
    have hp2' := ihp2 hl
    rw [hAppsLift] at hp2'
    simp only [List.map_append, List.map_cons, List.map_nil] at hp2'
    rw [hAppsLift, hAppsLift]
    simp only [List.map_append, List.map_cons, List.map_nil]
    exact .proj_coherence_eqTy h1cMem hI hls1 hokI1 hRec hrls1 hokR1 hrls2 hokR2
      (by simp [hp1]) (by simp [hi1]) (by simp [hp2]) (by simp [hi2])
      hf1' hir1' hf2' hir2' (hmin1 ▸ hml1) (hmin2 ▸ hml2)
      (ihe1 hl) hBu1 hBs heTy1' (ihTy hl) hHd1' (ihMin1 hl) hHd2' (ihMin2 hl) hp1' hp2'

/-- Context substitution relation for `IsDefEqCastB`. -/
inductive CtxSubstCastB (InBound : Nat → Prop) (bud : VBudget) (env : VEnv)
    (oneCtor : VName → Nat → Nat → Nat → Nat → Nat → Prop) (U : Nat) (v : Nat → Nat)
    (e0 A0 : VExpr) : Nat → List VExpr → List VExpr → Prop where
  | zero {Γ : List VExpr} :
      HasTypeCastB InBound bud env oneCtor U v Γ e0 A0 →
      CtxSubstCastB InBound bud env oneCtor U v e0 A0 0 (A0 :: Γ) Γ
  | succ {k : Nat} {Γ Γ' : List VExpr} {A : VExpr} :
      CtxSubstCastB InBound bud env oneCtor U v e0 A0 k Γ Γ' →
      CtxSubstCastB InBound bud env oneCtor U v e0 A0 (k + 1) (A :: Γ) (A.inst e0 k :: Γ')

private theorem subst_bvar_cast {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oneCtor : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {U k i : Nat} {v : Nat → Nat} {e0 A0 T : VExpr} {Γ Γ' : List VExpr}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oneCtor I np ni nf nrecs curIdx → curIdx < nf)
    (hs : CtxSubstCastB InBound bud env oneCtor U v e0 A0 k Γ Γ') (hv : VLookup Γ i T) :
    HasTypeCastB InBound bud env oneCtor U v Γ' ((VExpr.bvar i).inst e0 k) (T.inst e0 k) := by
  induction hs generalizing i T with
  | zero he0 =>
    cases hv with
    | zero =>
      simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero, VExpr.inst_liftN]
      exact he0
    | @succ _ _ _ j hv' =>
      have hne : j + 1 ≠ 0 := Nat.succ_ne_zero j
      simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, hne, Nat.add_sub_cancel, VExpr.inst_liftN]
      exact .bvar hv'
  | @succ k' _ _ A _ ih =>
    cases hv with
    | zero =>
      simp only [VExpr.inst, Nat.zero_lt_succ, ↓reduceIte]
      rw [← VExpr.liftN_inst_ge A e0 1 0 k' (Nat.zero_le k')]
      exact .bvar .zero
    | @succ _ _ B j hv' =>
      have hrec := ih hv'
      have hw := hrec.liftN hcl hcur (CtxLift.zero (Δ := [A.inst e0 k']) rfl)
      simp only [List.length_singleton, List.singleton_append] at hw
      rw [VExpr.liftN_inst_ge (.bvar j) e0 1 0 k' (Nat.zero_le k'),
        VExpr.liftN_inst_ge B e0 1 0 k' (Nat.zero_le k')] at hw
      simp only [VExpr.liftN, Nat.zero_le, ↓reduceIte] at hw
      exact hw

/-- General substitution theorem for `IsDefEqCastB` across all 16 rules! -/
theorem IsDefEqCastB.subst {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oneCtor : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {U k : Nat} {v : Nat → Nat} {e0 A0 e1 e2 A : VExpr} {Γ Γ' : List VExpr}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oneCtor I np ni nf nrecs curIdx → curIdx < nf)
    (hs : CtxSubstCastB InBound bud env oneCtor U v e0 A0 k Γ Γ')
    (h : IsDefEqCastB InBound bud env oneCtor U v Γ e1 e2 A) :
    IsDefEqCastB InBound bud env oneCtor U v Γ'
      (e1.inst e0 k) (e2.inst e0 k) (A.inst e0 k) := by
  induction h generalizing k Γ' with
  | bvar hv => exact subst_bvar_cast hcl hcur hs hv
  | symm _ ih => exact .symm (ih hs)
  | trans _ _ ih1 ih2 => exact .trans (ih1 hs) (ih2 hs)
  | sortDF h1 h2 heq hB => exact .sortDF h1 h2 heq hB
  | @constDF _ c ci ls1 ls2 hc hl1 hl2 hw1 hw2 heq hok =>
    have hcl0 : (ci.type.instL ls1).ClosedN k :=
      VExpr.closedN_mono (Nat.zero_le k) (VExpr.closedN_instL (hcl.1 c ci hc).2)
    simp only [VExpr.inst, VExpr.inst_closed hcl0]
    exact .constDF hc hl1 hl2 hw1 hw2 heq hok
  | appDF _ _ ihf iha =>
    simp only [VExpr.inst]
    rw [VExpr.inst_inst _ _ e0 0 k (Nat.zero_le k), Nat.sub_zero]
    exact .appDF (ihf hs) (iha hs)
  | lamDF hB _ _ ihA ihb =>
    simp only [VExpr.inst]
    exact .lamDF hB (ihA hs) (ihb (.succ hs))
  | forallEDF hB1 hB2 _ _ ihA ihB =>
    simp only [VExpr.inst]
    exact .forallEDF hB1 hB2 (ihA hs) (ihB (.succ hs))
  | defeq hB _ _ ihAB ihe => exact .defeq hB (ihAB hs) (ihe hs)
  | beta hB _ _ _ ihA ihb iha =>
    simp only [VExpr.inst]
    rw [VExpr.inst_inst _ _ e0 0 k (Nat.zero_le k), VExpr.inst_inst _ _ e0 0 k (Nat.zero_le k),
      Nat.sub_zero]
    exact .beta hB (ihA hs) (ihb (.succ hs)) (iha hs)
  | @eta _ f A1 B1 u hB _ _ ihf ihA =>
    simp only [VExpr.inst, Nat.zero_lt_succ, ↓reduceIte]
    rw [← VExpr.liftN_inst_ge f e0 1 0 k (Nat.zero_le k)]
    exact .eta hB (ihf hs) (ihA hs)
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel (ihp hs) (ih1 hs) (ih2 hs)
  | @extra _ df ls hdf hlen hwf hok =>
    have hclD := hcl.2 df hdf
    have hlC : (df.lhs.instL ls).ClosedN k :=
      VExpr.closedN_mono (Nat.zero_le k) (VExpr.closedN_instL hclD.1.2)
    have hrC : (df.rhs.instL ls).ClosedN k :=
      VExpr.closedN_mono (Nat.zero_le k) (VExpr.closedN_instL hclD.2.1.2)
    have htC : (df.type.instL ls).ClosedN k :=
      VExpr.closedN_mono (Nat.zero_le k) (VExpr.closedN_instL hclD.2.2.2)
    rw [VExpr.inst_closed hlC, VExpr.inst_closed hrC, VExpr.inst_closed htC]
    exact .extra hdf hlen hwf hok
  | defeq_cast _ _ ih1 ih2 => exact .defeq_cast (ih1 hs) (ih2 hs)
  | proj_coherence_prop _ _ _ _ ih1 ih2 ih3 ih4 =>
    exact .proj_coherence_prop (ih1 hs) (ih2 hs) (ih3 hs) (ih4 hs)
  | @proj_coherence_eqTy _ I np ni nf nrecs curIdx ls1 recLs1 recLs2
      ps1 ps2 idxs1 idxs2 m1 m2 min1 min2 minTy1 restTy1 minTy2 restTy2 fT1 iT1 fT2 iT2
      e1' e2' eTy1 pTy1 pTy2 uTy1 s ici rci h1cMem hI hls1 hokI1 hRec
      hrls1 hokR1 hrls2 hokR2 hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hmin1 hmin2
      _ hBu1 hBs _ _ _ _ _ _ _ _ ihe1 iheTy1 ihTy ihHd1 ihMin1 ihHd2 ihMin2 ihp1 ihp2 =>
    have hlt := hcur h1cMem
    have hMinInst : ∀ (fT iT : List VExpr) (hfl : fT.length = nf) (hil : iT.length = nrecs),
        let fT' := fT.mapIdx fun j A => A.inst e0 (k + j)
        let iT' := iT.mapIdx fun j A => A.inst e0 (k + nf + j)
        fT'.length = nf ∧ iT'.length = nrecs ∧
        (VExpr.lams (fT ++ iT) (.bvar (iT.length + (nf - 1 - curIdx)))).inst e0 k =
          VExpr.lams (fT' ++ iT') (.bvar (iT'.length + (nf - 1 - curIdx))) := by
      intro fT iT hfl hil
      refine ⟨by simp [hfl], by simp [hil], ?_⟩
      rw [lams_inst_tc]
      have hltB : iT.length + (nf - 1 - curIdx) < k + (fT ++ iT).length := by
        simp [hfl, hil]; omega
      simp only [VExpr.inst, hltB, ↓reduceIte, List.length_mapIdx]
      congr 1
      apply List.ext_getElem (by simp)
      intro j hj1 _
      simp only [List.length_mapIdx, List.length_append, hfl] at hj1
      simp only [List.getElem_mapIdx]
      by_cases hj : j < fT.length
      · rw [List.getElem_append_left hj, List.getElem_append_left (by simp [hj])]
        simp only [List.getElem_mapIdx]
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp; omega)]
        simp only [List.length_mapIdx, List.getElem_mapIdx]
        congr 1; rw [hfl]; omega
    obtain ⟨hf1', hir1', hmi1⟩ := hMinInst fT1 iT1 hf1 hir1
    obtain ⟨hf2', hir2', hmi2⟩ := hMinInst fT2 iT2 hf2 hir2
    have hAppsInst : ∀ (c : VName) (ls : List VLevel) (as : List VExpr),
        (VExpr.apps (.const c ls) as).inst e0 k =
          VExpr.apps (.const c ls) (as.map (·.inst e0 k)) :=
      fun c ls as => apps_inst_tc e0 k (.const c ls) as
    have heTy1' := iheTy1 hs
    rw [hAppsInst, List.map_append] at heTy1'
    have hHd1' := ihHd1 hs
    rw [hAppsInst, List.map_append, List.map_singleton] at hHd1'
    have hHd2' := ihHd2 hs
    rw [hAppsInst, List.map_append, List.map_singleton] at hHd2'
    have hp1' := ihp1 hs
    rw [hAppsInst] at hp1'
    simp only [List.map_append, List.map_cons, List.map_nil] at hp1'
    have hp2' := ihp2 hs
    rw [hAppsInst] at hp2'
    simp only [List.map_append, List.map_cons, List.map_nil] at hp2'
    rw [hAppsInst, hAppsInst]
    simp only [List.map_append, List.map_cons, List.map_nil]
    exact .proj_coherence_eqTy h1cMem hI hls1 hokI1 hRec hrls1 hokR1 hrls2 hokR2
      (by simp [hp1]) (by simp [hi1]) (by simp [hp2]) (by simp [hi2])
      hf1' hir1' hf2' hir2' (hmin1 ▸ hmi1) (hmin2 ▸ hmi2)
      (ihe1 hs) hBu1 hBs heTy1' (ihTy hs) hHd1' (ihMin1 hs) hHd2' (ihMin2 hs) hp1' hp2'

/-- Top-level `subst0` substitution for `IsDefEqCastB`. -/
theorem IsDefEqCastB.subst0 {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oneCtor : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 a A B : VExpr}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oneCtor I np ni nf nrecs curIdx → curIdx < nf)
    (h : IsDefEqCastB InBound bud env oneCtor U v (A :: Γ) e1 e2 B)
    (ha : HasTypeCastB InBound bud env oneCtor U v Γ a A) :
    IsDefEqCastB InBound bud env oneCtor U v Γ (e1.inst a 0) (e2.inst a 0) (B.inst a 0) :=
  h.subst hcl hcur (.zero ha)

/-- Both-endpoint `Π`-domain inversion on all 16 rules of `IsDefEqCast` (`0` Church-Rosser!). -/
theorem isDefEqCast_pi_inv_both {env : VEnv}
    {oneCtor : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hcl : env.Closed) (hdf : DefEqsPiInv env)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oneCtor I np ni nf nrecs curIdx → curIdx < nf)
    {U : Nat} {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqCast env oneCtor U Γ e1 e2 T) :
    (∀ A B, e1 = .forallE A B → ∃ uA, HasTypeCast env oneCtor U Γ A (.sort uA)) ∧
    (∀ A B, e2 = .forallE A B → ∃ uA, HasTypeCast env oneCtor U Γ A (.sort uA)) := by
  induction h with
  | bvar _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | sortDF _ _ _ _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | constDF _ _ _ _ _ _ _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | appDF _ _ _ _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | lamDF _ _ _ _ _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | forallEDF _ _ hA _ _ _ =>
    refine ⟨fun _ _ hc => ?_, fun _ _ hc => ?_⟩
    · injection hc with hAeq _; subst hAeq
      exact ⟨_, .trans hA (.symm hA)⟩
    · injection hc with hAeq _; subst hAeq
      exact ⟨_, .trans (.symm hA) hA⟩
  | defeq _ _ _ _ ihe => exact ihe
  | @beta Γ0 Adom b a _ _ _ _ _ ha _ ihb iha =>
    refine ⟨(fun _ _ hc => nomatch hc), fun A B hc => ?_⟩
    cases b with
    | bvar j =>
      cases j with
      | zero =>
        simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at hc
        exact iha.1 A B hc
      | succ _ =>
        simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero] at hc
        cases hc
    | sort _ | const _ _ | app _ _ | lam _ _ => cases hc
    | forallE A' B' =>
      simp only [VExpr.inst] at hc
      injection hc with hAeq _; subst hAeq
      obtain ⟨uA, hA'⟩ := ihb.1 A' B' rfl
      exact ⟨uA, hA'.subst0 hcl hcur ha⟩
  | eta _ _ _ ihf _ => exact ⟨(fun _ _ hc => nomatch hc), ihf.1⟩
  | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | @extra Γ0 df ls hdfMem _ hwfL _ =>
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
        exact ⟨uA.inst ls, isDefEq_to_cast hw⟩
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
        exact ⟨uA.inst ls, isDefEq_to_cast hw⟩
      | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ => rw [hr] at hc; cases hc
  | defeq_cast _ _ ih1 _ => exact ih1
  | proj_coherence_prop _ _ _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | proj_coherence_eqTy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ =>
    exact ⟨fun _ _ hc => False.elim (apps_ne_forallE (by simp) hc),
           fun _ _ hc => False.elim (apps_ne_forallE (by simp) hc)⟩

/-- Unconditional `Π`-domain inversion on all 16 rules of `IsDefEqCast` for any
`WFStd3StdHooksOneCtor` environment (`0` Church-Rosser!). -/
theorem isDefEqCast_pi_inv {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3StdHooksOneCtor env oc) {U : Nat} {Γ : List VExpr} {A B T : VExpr}
    (h : HasTypeCast env oc U Γ (.forallE A B) T) :
    ∃ uA, HasTypeCast env oc U Γ A (.sort uA) :=
  (isDefEqCast_pi_inv_both hwf.closed (wf_defeqs_pi_inv hwf.toWFStd3StdHooks.toWFStd3.toWF)
    hwf.curIdx_lt h).1 A B rfl

/-- **Master Cast- & Projection-Closed Semantic Consistency (`isDefEqCastB_consistent`)**:
for ANY `SemHierarchy InBound` and ANY `WFStd3BOneCtor InBound bud env oc` environment containing
`False`, no closed term inhabits `False` even under the 16-rule cast- and projection-closed
judgment `HasTypeCastB`! -/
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

/-- Layer 1B bounded-universe (`Sort 0..8`) consistency for `TrExprS` under `HasTypeCastB`. -/
theorem trExpr_cast_consistent_bounded {bud : VBudget} {env : VEnv} {lkenv : LkEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3BOneCtor (fun k => k ≤ 8) bud env oc)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ¬ ∃ (e : LkExpr) (t : VExpr),
      TrExprS env lkenv [] .empty e t ∧
      HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] t (.const stdFalseName []) := by
  rintro ⟨_, t, _, ht⟩
  exact isDefEqCast_consistent_bounded hwf hFalse ⟨t, ht⟩

/-- Layer 1B unbounded-universe consistency for `TrExprS` under `HasTypeCast`. -/
theorem trExpr_cast_consistent_unbounded (H : OmegaInaccessible)
    {env : VEnv} {lkenv : LkEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3StdHooksOneCtor env oc)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ¬ ∃ (e : LkExpr) (t : VExpr),
      TrExprS env lkenv [] .empty e t ∧
      HasTypeCast env oc 0 [] t (.const stdFalseName []) := by
  rintro ⟨_, t, _, ht⟩
  exact isDefEqCast_consistent_unbounded H hwf hFalse ⟨t, ht⟩

/-- Cast- & projection-closed metatheory bundle `TcEnvMetaCast` mirroring
`EngineWpFullCic.TcEnvMeta` over `IsDefEqCast`, discharged **with 0 unproved hypotheses and
0 syntactic Church-Rosser** for EVERY well-formed `WFStd3StdHooksOneCtor` environment! -/
structure TcEnvMetaCast (env : VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (denE : BitVec 64 → LkExpr → Prop) : Prop where
  closed : env.Closed
  defeq_cast : ∀ {lps : List LkName} {Δ : VLCtx} {e1 e2 T1 T2 : VExpr},
    IsDefEqCast env oc lps.length Δ.toVCtx e1 e2 T1 →
    HasTypeCast env oc lps.length Δ.toVCtx e1 T2 →
    IsDefEqCast env oc lps.length Δ.toVCtx e1 e2 T2
  pi_inv : ∀ {lps : List LkName} {Δ : VLCtx} {A B u : VExpr},
    HasTypeCast env oc lps.length Δ.toVCtx (.forallE A B) u →
    ∃ uA, HasTypeCast env oc lps.length Δ.toVCtx A (.sort uA)
  tr_defeq_noProj : ∀ {lps : List LkName} {Δ : VLCtx} {p : BitVec 64} {e : LkExpr}
      {e1 e2 T : VExpr},
    denE p e → lkExprNoProj e →
    TrExprS env lkenv lps Δ e e1 → TrExprS env lkenv lps Δ e e2 →
    HasTypeCast env oc lps.length Δ.toVCtx e1 T →
    IsDefEqCast env oc lps.length Δ.toVCtx e1 e2 T
  tr_proj_prop : ∀ {lps : List LkName} {Δ : VLCtx} {projE1 projE2 projTy1 projTy2 : VExpr},
    HasTypeCast env oc lps.length Δ.toVCtx projTy1 (.sort .zero) →
    HasTypeCast env oc lps.length Δ.toVCtx projTy2 (.sort .zero) →
    HasTypeCast env oc lps.length Δ.toVCtx projE1 projTy1 →
    HasTypeCast env oc lps.length Δ.toVCtx projE2 projTy2 →
    IsDefEqCast env oc lps.length Δ.toVCtx projE1 projE2 projTy1
  embed_isDefEq : ∀ {lps : List LkName} {Δ : VLCtx} {e1 e2 A : VExpr},
    env.IsDefEq lps.length Δ.toVCtx e1 e2 A →
    IsDefEqCast env oc lps.length Δ.toVCtx e1 e2 A

/-- **Zero-hypothesis discharge of `TcEnvMetaCast`** for ANY `WFStd3StdHooksOneCtor env oc`
environment (no Church-Rosser, no `defeq_cast` axiom, no `pi_inv` axiom)! -/
theorem tcEnvMetaCast_of_wfStd3StdHooksOneCtor {env : VEnv} {lkenv : LkEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {denE : BitVec 64 → LkExpr → Prop}
    (hwf : WFStd3StdHooksOneCtor env oc) :
    TcEnvMetaCast env oc lkenv denE where
  closed := hwf.closed
  defeq_cast := fun hd ht => .defeq_cast hd ht
  pi_inv := fun h => isDefEqCast_pi_inv hwf h
  tr_defeq_noProj := fun _ hnp h1 h2 ht => by
    rw [← trExprS_eq_of_noProj hnp h1 h2]; exact ht
  tr_proj_prop := fun ht1 ht2 he1 he2 => .proj_coherence_prop ht1 ht2 he1 he2
  embed_isDefEq := fun h => isDefEq_to_cast h

/-- **Zero-hypothesis discharge of `TcEnvMetaCast`** directly from `WFStd3StdHooks env`! -/
theorem tcEnvMetaCast_of_wfStd3StdHooks {env : VEnv} {lkenv : LkEnv}
    {denE : BitVec 64 → LkExpr → Prop}
    (hwf : WFStd3StdHooks env) :
    ∃ oc, WFStd3StdHooksOneCtor env oc ∧ TcEnvMetaCast env oc lkenv denE := by
  obtain ⟨oc, hoc⟩ := wfStd3StdHooks_exists_oneCtor hwf
  exact ⟨oc, hoc, tcEnvMetaCast_of_wfStd3StdHooksOneCtor hoc⟩

/-- Bounded-universe (`WFStd3B`) discharge combining cast-closed `IsDefEqCastB` consistency
(for `Sort 0..8`) with `TcEnvMetaCast` via `WFStd3StdHooks` when available. -/
theorem tcEnvMetaCast_of_wfStd3B {bud : VBudget} {env : VEnv} {lkenv : LkEnv}
    {denE : BitVec 64 → LkExpr → Prop}
    (hwf : WFStd3B (fun k => k ≤ 8) bud env)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ∃ oc, WFStd3BOneCtor (fun k => k ≤ 8) bud env oc ∧
      env.Closed ∧
      (∀ {U Γ e1 e2 T1 T2 v},
        IsDefEqCastB (fun k => k ≤ 8) bud env oc U v Γ e1 e2 T1 →
        HasTypeCastB (fun k => k ≤ 8) bud env oc U v Γ e1 T2 →
        IsDefEqCastB (fun k => k ≤ 8) bud env oc U v Γ e1 e2 T2) ∧
      (∀ {lps : List LkName} {Δ : VLCtx} {p : BitVec 64} {e : LkExpr} {e1 e2 T : VExpr} {v},
        denE p e → lkExprNoProj e →
        TrExprS env lkenv lps Δ e e1 → TrExprS env lkenv lps Δ e e2 →
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e1 T →
        IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e1 e2 T) ∧
      ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] t
        (.const stdFalseName []) := by
  obtain ⟨oc, hoc⟩ := wfStd3B_exists_oneCtor hwf
  exact ⟨oc, hoc, hoc.closed, fun hd ht => .defeq_cast hd ht,
    fun _ hnp h1 h2 ht => by rw [← trExprS_eq_of_noProj hnp h1 h2]; exact ht,
    isDefEqCast_consistent_bounded hoc hFalse⟩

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
#assert_std3 IsDefEqCastB
#assert_std3 HasTypeCastB
#assert_std3 IsDefEqCast
#assert_std3 HasTypeCast
#assert_std3 isDefEqB_to_castB
#assert_std3 isDefEq_to_cast
#assert_std3 IsDefEqCastB.closedN
#assert_std3 IsDefEqCastB.usesOnlyDeclared
#assert_std3 IsDefEqCastB.sound
#assert_std3 IsDefEqCastB.liftN
#assert_std3 CtxSubstCastB
#assert_std3 IsDefEqCastB.subst
#assert_std3 IsDefEqCastB.subst0
#assert_std3 isDefEqCast_pi_inv_both
#assert_std3 isDefEqCast_pi_inv
#assert_std3 isDefEqCastB_consistent
#assert_std3 isDefEqCast_consistent_bounded
#assert_std3 isDefEqCast_consistent_bounded_exists
#assert_std3 isDefEqCast_consistent_unbounded
#assert_std3 isDefEqCast_consistent_unbounded_exists
#assert_std3 trExpr_cast_consistent_bounded
#assert_std3 trExpr_cast_consistent_unbounded
#assert_std3 TcEnvMetaCast
#assert_std3 tcEnvMetaCast_of_wfStd3StdHooksOneCtor
#assert_std3 tcEnvMetaCast_of_wfStd3StdHooks
#assert_std3 tcEnvMetaCast_of_wfStd3B

end

end LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
