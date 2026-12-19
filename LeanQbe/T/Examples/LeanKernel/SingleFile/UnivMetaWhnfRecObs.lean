/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRec
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Zero-Hypothesis Honest Obstructions (`SingleFile/UnivMetaWhnfRecObs`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) catalog of **0-hypothesis** honest
counterexamples pinpointing the genuine mathematical and specification boundaries in WHNF/Recursor
meta-theory (see `UnivMetaWhnfRecObsSort8` for the `Sort 8` `Quot` pure-set countermodel refuting
both `BetaOneSoundCastB` and `quot_lift_red_sound` at `Sort 8`):

1. **Ill-Formed-Context (`IsDefEqCastB.bvar`) & `Prop`-Collapse Obstructions**:
   - `obstruct_piDomEqCastB_unsat` & `obstruct_piDomEqCastB_empty`: `PiDomEqCastB` is provably
     `→ False` on EVERY `env.Closed` (`SF-E1-Aud` counterexample: `Γ := [.forallE (.bvar 0) Prop]`),
   - `obstruct_untyped_quot_inj_unsat` & `obstruct_untyped_ind_inj_unsat`: untyped `quot_inj` and
     `ind_inj` (without arg-typing premises) are also `→ False` via `IsDefEqCastB.bvar`,
   - `obstruct_semHierarchy_pi_dom_collapse_prop`: in ANY `SemHierarchy InBound`, `sPi` collapses
     distinct domains (`propFalse ≠ propTrue`) to `propTrue` on `Prop` codomains.
2. **Verbatim `WhnfRecCicRulesCastB` Spec-Bug Obstructions**:
   - `obstruct_whnfRecCicRulesCastB_k_target_unlinked` &
     `obstruct_whnfRecCicRulesCastB_eta_struct_unlinked`: on `Cert.envPrelude`, verbatim
     `k_target_rule` and `eta_struct_rule` omit any link between `decl` and `ivVal`, forcing
     `Nat.ctors` to be a singleton (`2 = 1 → False`),
   - `obstruct_whnfRecCicRulesCastB_eta_struct_illformed_ctx`: even WITH `decl` linked to `Prod`,
     verbatim `eta_struct_rule` lacks a well-typedness premise on `Prod.{0,0}`, allowing
     `Δ := [.const Prod [0, 0]]`, `argVs := []` (`2 ≤ 0 → False`).
3. **`NatOps` Spoofing & `LkEnvRecWf` Honesty Obstructions (`0` hypotheses)**:
   - `obstruct_natOps_spoofed_natAdd`: `envPrelude` extended with `def Nat.add := fun _ _ => 0`
     satisfies `WFStd3CastB (fun k => k ≤ 8)` + `TrEnvCastB`, yet refutes `NatOpsDefEqSoundCastB`,
   - `obstruct_trEnvCastB_not_recWf`: `WFStd3CastB + TrEnvCastB` alone does not imply `LkEnvRecWf`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecObs

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecHelpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRec

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaWhnfRecObs leaked arch imports: {arch.toList}"

public section

/-- Exact `defeqs` membership characterization for `VInductDecl.addInduct`. -/
theorem addInduct_defeqs_iff (decl : VInductDecl) (env0 : Spec.VEnv) (df : VDefEq) :
    (decl.addInduct env0).defeqs df ↔ env0.defeqs df ∨ df ∈ decl.allDefEqs := by
  unfold VInductDecl.addInduct Spec.VEnv.addDefEqList
  simp [addInduct_prefix_defeqs]

/-! ## 1. Ill-Formed-Context (`IsDefEqCastB.bvar`) & `Prop`-Collapse Obstructions -/

/-- **Honest Obstruction (`SF-E1-Aud` counterexample):** `PiDomEqCastB` is provably `→ False` for
EVERY `env.Closed` (independent of `InBound`, `bud`, `v`!), because `IsDefEqCastB.bvar` does not
enforce `CtxWf Γ`: on `Γ := [.forallE (.bvar 0) (.sort .zero)]`, `(.bvar 0)` derives type
`.forallE (.bvar 1) (.sort .zero)`, forcing `(.bvar 1).ClosedN 1` (`1 < 1`). -/
theorem obstruct_piDomEqCastB_unsat {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat}
    (hcl : env.Closed) :
    ¬ PiDomEqCastB InBound bud env oc v := by
  intro hPi
  let Γ : List VExpr := [.forallE (.bvar 0) (.sort .zero)]
  have hb : HasTypeCastB InBound bud env oc 0 v Γ (.bvar 0) (.forallE (.bvar 1) (.sort .zero)) :=
    .bvar .zero
  obtain ⟨_, _, hdom⟩ := hPi hb hb
  have hclN := (IsDefEqCastB.closedN hcl hdom).1
  exact Nat.lt_irrefl 1 hclN

/-- Concrete **0-hypothesis** specialization of `obstruct_piDomEqCastB_unsat` on `VEnv.empty`. -/
theorem obstruct_piDomEqCastB_empty :
    ¬ PiDomEqCastB (fun k => k ≤ 8) VBudget.top Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) (fun _ => 0) :=
  obstruct_piDomEqCastB_unsat ⟨(fun _ _ h => by cases h), (fun _ h => False.elim h)⟩

/-- **Honest Obstruction (Untyped `quot_inj → False`):** naive `quot_inj` without arg-typing
premises (`α1 : Sort u1`, `r1 : ...`, `α2 : Sort u2`, `r2 : ...`) is provably `→ False` on EVERY
`env.Closed` via `IsDefEqCastB.bvar` on `Γ := [Quot.{0} (.bvar 0) (.bvar 0)]`! -/
theorem obstruct_untyped_quot_inj_unsat {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat}
    (hcl : env.Closed) :
    ¬ (∀ {U Γ e u1 u2 α1 r1 α2 r2},
        HasTypeCastB InBound bud env oc U v Γ e (VExpr.apps (.const vNameQuot [u1]) [α1, r1]) →
        HasTypeCastB InBound bud env oc U v Γ e (VExpr.apps (.const vNameQuot [u2]) [α2, r2]) →
        IsDefEqCastB InBound bud env oc U v Γ α1 α2 (.sort u1)) := by
  intro hQ
  let Γ : List VExpr := [VExpr.apps (.const vNameQuot [.zero]) [.bvar 0, .bvar 0]]
  have hb : HasTypeCastB InBound bud env oc 0 v Γ (.bvar 0)
      (VExpr.apps (.const vNameQuot [.zero]) [.bvar 1, .bvar 1]) := .bvar .zero
  have h1 := hQ hb hb
  exact Nat.lt_irrefl 1 (IsDefEqCastB.closedN hcl h1).1

/-- **Honest Obstruction (Untyped `ind_inj → False`):** naive `ind_inj` without parameter/index
typing premises is provably `→ False` on EVERY `env.Closed` via `IsDefEqCastB.bvar` on
`Γ := [Eq.{0} (.bvar 0) (.bvar 0) (.bvar 0)]`! -/
theorem obstruct_untyped_ind_inj_unsat {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat}
    (hcl : env.Closed) :
    ¬ (∀ {U Γ e u1 u2 p1 a1 b1 p2 a2 b2},
        HasTypeCastB InBound bud env oc U v Γ e (VExpr.apps (.const vNameEq [u1]) [p1, a1, b1]) →
        HasTypeCastB InBound bud env oc U v Γ e (VExpr.apps (.const vNameEq [u2]) [p2, a2, b2]) →
        IsDefEqCastB InBound bud env oc U v Γ p1 p2 (.sort u1)) := by
  intro hI
  let Γ : List VExpr := [VExpr.apps (.const vNameEq [.zero]) [.bvar 0, .bvar 0, .bvar 0]]
  have hb : HasTypeCastB InBound bud env oc 0 v Γ (.bvar 0)
      (VExpr.apps (.const vNameEq [.zero]) [.bvar 1, .bvar 1, .bvar 1]) := .bvar .zero
  have h1 := hI hb hb
  exact Nat.lt_irrefl 1 (IsDefEqCastB.closedN hcl h1).1

/-- **Zero-Hypothesis `SemHierarchy` `Prop`-Collapse Obstruction:** in ANY `SemHierarchy InBound`,
dependent product `sPi` collapses distinct domains (`propFalse ≠ propTrue`) to the exact same
semantic setoid `propTrue` whenever the codomain is `propTrue` (`Prop`). -/
theorem obstruct_semHierarchy_pi_dom_collapse_prop {InBound : Nat → Prop}
    (H : SemHierarchy InBound) :
    H.sPi H.propFalse (fun _ => H.propTrue) = H.propTrue ∧
    H.sPi H.propTrue (fun _ => H.propTrue) = H.propTrue ∧
    H.propFalse ≠ H.propTrue :=
  ⟨sPi_eq_propTrue_of_all H.isSetoid_propFalse (fun _ _ => rfl),
   sPi_eq_propTrue_of_all H.isSetoid_propTrue (fun _ _ => rfl),
   H.propFalse_ne_propTrue⟩

/-! ## 2. Verbatim `WhnfRecCicRulesCastB` Spec-Bug Obstructions (`0` Hypotheses!) -/

@[expose] def obsNatIndVal : LkInductiveVal :=
  { toConstantVal := { name := lkStrName1 "Nat", levelParams := [], type := .sort (.succ .zero) }
  , numParams := 0
  , numIndices := 0
  , all := [lkStrName1 "Nat"]
  , ctors := [lkStrName2 "Nat" "zero", lkStrName2 "Nat" "succ"]
  , numNested := 0
  , isRec := true
  , isUnsafe := false
  , hasLargeElim := true }

@[expose] def obsLkEnvNat : LkEnv :=
  { constants := [(lkStrName1 "Nat", .inductInfo obsNatIndVal)]
  , quotInit := false
  , trustLevel := 0 }

@[expose] def obsProdIndVal : LkInductiveVal :=
  { toConstantVal :=
      { name := lkStrName1 "Prod"
      , levelParams := [lkStrName1 "u", lkStrName1 "v"]
      , type := .forallE (lkStrName1 "a") (.sort (.succ (.param (lkStrName1 "u"))))
          (.forallE (lkStrName1 "b") (.sort (.succ (.param (lkStrName1 "v"))))
            (.sort (.succ (.max (.param (lkStrName1 "u")) (.param (lkStrName1 "v"))))) .default)
          .default }
  , numParams := 2
  , numIndices := 0
  , all := [lkStrName1 "Prod"]
  , ctors := [lkStrName2 "Prod" "mk"]
  , numNested := 0
  , isRec := false
  , isUnsafe := false
  , hasProjections := true
  , hasEta := true
  , hasLargeElim := true }

@[expose] def obsLkEnvProd : LkEnv :=
  { constants := [(lkStrName1 "Prod", .inductInfo obsProdIndVal)]
  , quotInit := false
  , trustLevel := 0 }

private theorem envPrelude_wf_and_le_obs :
    envNat.LE envPrelude ∧ envProd.LE envPrelude ∧ envTrue.LE envPrelude :=
  ⟨VEnv.le_trans (VInductDecl.le_addInduct vBoolDecl_wf)
    (VEnv.le_trans (VInductDecl.le_addInduct vProdDecl_wf)
      (VEnv.le_trans (VInductDecl.le_addInduct vPUnitDecl_wf)
        (VEnv.le_trans (VInductDecl.le_addInduct vFalseDecl_wf)
          (VEnv.le_trans (VInductDecl.le_addInduct vTrueDecl_wf)
            (VEnv.le_trans nv_id_addDecl.le nv_id_rfl_addDecl.le))))),
   VEnv.le_trans (VInductDecl.le_addInduct vPUnitDecl_wf)
    (VEnv.le_trans (VInductDecl.le_addInduct vFalseDecl_wf)
      (VEnv.le_trans (VInductDecl.le_addInduct vTrueDecl_wf)
        (VEnv.le_trans nv_id_addDecl.le nv_id_rfl_addDecl.le))),
   VEnv.le_trans nv_id_addDecl.le nv_id_rfl_addDecl.le⟩

private theorem envPrelude_trEnvCastB_nat_obs :
    ∃ oc, TrEnvCastB (fun k => k ≤ 8) budPrelude8 budPrelude8 envPrelude oc obsLkEnvNat := by
  obtain ⟨oc, hwf⟩ := wfStd3B_to_wfStd3CastB nv_prelude_wfStd3B8
  refine ⟨oc, hwf, ?_, (fun h => by simp [obsLkEnvNat] at h),
    (fun _ _ h => by simp [LkEnv.findDefn?, LkEnv.find?, obsLkEnvNat] at h)⟩
  intro nm ci hf
  simp only [LkEnv.find?, obsLkEnvNat, List.find?_cons, List.find?_nil] at hf
  by_cases hnm : lkStrName1 "Nat" = nm
  · subst hnm; simp only [beq_self_eq_true, Option.map_some, Option.some.injEq] at hf; subst hf
    have hNat0 : envNat.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ := by
      simpa [envNat, vNatDecl, VInductDecl.indTypeExpr, VExpr.foralls] using
        (addInduct_const_lookup vNatDecl_wf).1 0 (by simp [vNatDecl])
    exact ⟨⟨0, .sort (.succ .zero)⟩, envPrelude_wf_and_le_obs.1.1 _ _ hNat0,
      List.nodup_nil, rfl, .sort rfl⟩
  · simp [beq_eq_false_iff_ne.mpr hnm] at hf

private theorem envPrelude_trEnvCastB_prod_obs :
    ∃ oc, TrEnvCastB (fun k => k ≤ 8) budPrelude8 budPrelude8 envPrelude oc obsLkEnvProd := by
  obtain ⟨oc, hwf⟩ := wfStd3B_to_wfStd3CastB nv_prelude_wfStd3B8
  refine ⟨oc, hwf, ?_, (fun h => by simp [obsLkEnvProd] at h),
    (fun _ _ h => by simp [LkEnv.findDefn?, LkEnv.find?, obsLkEnvProd] at h)⟩
  intro nm ci hf
  simp only [LkEnv.find?, obsLkEnvProd, List.find?_cons, List.find?_nil] at hf
  by_cases hnm : lkStrName1 "Prod" = nm
  · subst hnm; simp only [beq_self_eq_true, Option.map_some, Option.some.injEq] at hf; subst hf
    have hP0 : envProd.constants vNameProd =
        some ⟨2, vProdDecl.indTypeExpr (vProdDecl.types[0]'(by simp [vProdDecl]))⟩ :=
      (addInduct_const_lookup vProdDecl_wf).1 0 (by simp [vProdDecl])
    have huvNe : lkStrName1 "u" ≠ lkStrName1 "v" := fun h =>
      VName.mkStr1_ne_of_ne (by decide : "u" ≠ "v") (congrArg lkNameToVName h)
    have hnd : ([lkStrName1 "u", lkStrName1 "v"] : List LkName).Nodup :=
      List.nodup_cons.mpr ⟨by simp [huvNe], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
    have hlU : lkLevelToVLevel [lkStrName1 "u", lkStrName1 "v"] (.param (lkStrName1 "u")) =
        some (.param 0) := by simp [lkLevelToVLevel, lkLookupParamIdx]
    have hlV : lkLevelToVLevel [lkStrName1 "u", lkStrName1 "v"] (.param (lkStrName1 "v")) =
        some (.param 1) := by simp [lkLevelToVLevel, lkLookupParamIdx, huvNe]
    have htr : TrExprS envPrelude obsLkEnvProd [lkStrName1 "u", lkStrName1 "v"] .empty
        obsProdIndVal.toConstantVal.type
        (vProdDecl.indTypeExpr (vProdDecl.types[0]'(by simp [vProdDecl]))) := by
      unfold obsProdIndVal; dsimp only
      refine .forallE (.sort ?_) (.forallE (.sort ?_) (.sort ?_))
      · simp [lkLevelToVLevel, lkLookupParamIdx]
      · simp [lkLevelToVLevel, lkLookupParamIdx, huvNe]
      · simp [lkLevelToVLevel, lkLookupParamIdx, huvNe, vProdDecl]
    exact ⟨⟨2, vProdDecl.indTypeExpr (vProdDecl.types[0]'(by simp [vProdDecl]))⟩,
      envPrelude_wf_and_le_obs.2.1.1 _ _ hP0, hnd, rfl, htr⟩
  · simp [beq_eq_false_iff_ne.mpr hnm] at hf

/-- **Zero-Hypothesis Obstruction (`k_target_rule` unlinked-`decl` bug):** on `Cert.envPrelude`
with `TrEnvCastB (fun k => k ≤ 8)`, verbatim `WhnfRecCicRulesCastB.k_target_rule` fails to link
`decl` to `ivVal.toConstantVal.name`, so passing `ivVal := Nat` (`2` ctors) and `decl := vTrueDecl`
(`kDefEq? = some _`, `numParams = 0`) derives `2 = 1 → False`! -/
theorem obstruct_whnfRecCicRulesCastB_k_target_unlinked :
    ∃ oc, TrEnvCastB (fun k => k ≤ 8) budPrelude8 budPrelude8 envPrelude oc obsLkEnvNat ∧
      ∀ v, ¬ WhnfRecCicRulesCastB (fun k => k ≤ 8) budPrelude8 envPrelude oc obsLkEnvNat v := by
  obtain ⟨oc, htr⟩ := envPrelude_trEnvCastB_nat_obs
  refine ⟨oc, htr, fun v hr => ?_⟩
  have hDF : ∀ d ∈ vTrueDecl.allDefEqs, envPrelude.defeqs d := fun d hd =>
    envPrelude_wf_and_le_obs.2.2.2 d ((addInduct_defeqs_iff vTrueDecl envFalse d).mpr (Or.inr hd))
  have hK : ∃ df, vTrueDecl.kDefEq? = some df := ⟨_, rfl⟩
  obtain ⟨df, hKdf⟩ := hK
  obtain ⟨ctorNm, hCtors, _⟩ := hr.k_target_rule (ivVal := obsNatIndVal) (decl := vTrueDecl)
    (df := df) (by simp [LkEnv.find?, obsLkEnvNat, obsNatIndVal]) rfl hDF hKdf
  have hlen := congrArg List.length hCtors
  simp [obsNatIndVal] at hlen

/-- **Zero-Hypothesis Obstruction (`eta_struct_rule` unlinked-`decl` bug):** on the exact same
`Cert.envPrelude` `TrEnvCastB` environment, passing `ivVal := Nat` and `decl := vProdDecl`
(`structEtaDefEq? = some _`) to verbatim `WhnfRecCicRulesCastB.eta_struct_rule` derives
`2 = 1 → False`! -/
theorem obstruct_whnfRecCicRulesCastB_eta_struct_unlinked :
    ∃ oc, TrEnvCastB (fun k => k ≤ 8) budPrelude8 budPrelude8 envPrelude oc obsLkEnvNat ∧
      ∀ v, ¬ WhnfRecCicRulesCastB (fun k => k ≤ 8) budPrelude8 envPrelude oc obsLkEnvNat v := by
  obtain ⟨oc, htr⟩ := envPrelude_trEnvCastB_nat_obs
  refine ⟨oc, htr, fun v hr => ?_⟩
  have hDF : ∀ d ∈ vProdDecl.allDefEqs, envPrelude.defeqs d := fun d hd =>
    envPrelude_wf_and_le_obs.2.1.2 d ((addInduct_defeqs_iff vProdDecl envBool d).mpr (Or.inr hd))
  have hEta : ∃ df, vProdDecl.structEtaDefEq? = some df := ⟨_, rfl⟩
  obtain ⟨df, hEdf⟩ := hEta
  obtain ⟨ctorNm, _, hCtors, _⟩ := hr.eta_struct_rule (ivVal := obsNatIndVal) (decl := vProdDecl)
    (df := df) (by simp [LkEnv.find?, obsLkEnvNat, obsNatIndVal]) hDF hEdf
  have hlen := congrArg List.length hCtors
  simp [obsNatIndVal] at hlen

/-- **Zero-Hypothesis Obstruction (`eta_struct_rule` ill-formed-context bug even WITH linked
`decl`!):** on `Cert.envPrelude` + `obsLkEnvProd` (`Prod`, `numParams = 2`, `decl := vProdDecl`
linked to `ivVal := obsProdIndVal`), verbatim `eta_struct_rule` lacks a well-typedness premise on
`I.{us'} argVs`; on `Δ := ⟨[(none, .vlam (.const vNameProd [.zero, .zero]))]⟩`, `argVs := []`,
`eE := .bvar 0`, `IsDefEqCastB.bvar .zero` discharges every premise yet forces `2 ≤ 0 → False`! -/
theorem obstruct_whnfRecCicRulesCastB_eta_struct_illformed_ctx :
    ∃ oc, TrEnvCastB (fun k => k ≤ 8) budPrelude8 budPrelude8 envPrelude oc obsLkEnvProd ∧
      ∀ v, ¬ WhnfRecCicRulesCastB (fun k => k ≤ 8) budPrelude8 envPrelude oc obsLkEnvProd v := by
  obtain ⟨oc, htr⟩ := envPrelude_trEnvCastB_prod_obs
  refine ⟨oc, htr, fun v hr => ?_⟩
  have hDF : ∀ d ∈ vProdDecl.allDefEqs, envPrelude.defeqs d := fun d hd =>
    envPrelude_wf_and_le_obs.2.1.2 d ((addInduct_defeqs_iff vProdDecl envBool d).mpr (Or.inr hd))
  have hEta : ∃ df, vProdDecl.structEtaDefEq? = some df := ⟨_, rfl⟩
  obtain ⟨df, hEdf⟩ := hEta
  obtain ⟨_, cv, _, _, _, hCvP, _, hRule⟩ := hr.eta_struct_rule (ivVal := obsProdIndVal)
    (decl := vProdDecl) (df := df) (by simp [LkEnv.find?, obsLkEnvProd, obsProdIndVal]) hDF hEdf
  let Δ : VLCtx := ⟨[(none, .vlam (.const vNameProd [.zero, .zero]))]⟩
  have hTy : HasTypeCastB (fun k => k ≤ 8) budPrelude8 envPrelude oc 0 v Δ.toVCtx (.bvar 0)
      (VExpr.apps (.const (lkNameToVName obsProdIndVal.toConstantVal.name) [.zero, .zero]) []) :=
    .bvar .zero
  have hLe := (hRule (lps := []) (Δ := Δ) (us := [.zero, .zero]) (us' := [.zero, .zero])
    (argVs := []) (eE := .bvar 0) (e' := .bvar 0) rfl (trExprCohSub_of_noProj trivial)
    (.bvar rfl) hTy).1
  rw [hCvP] at hLe
  simp [obsProdIndVal] at hLe

/-! ## 3. `NatOps` Spoofing & `TrEnvCastB`-vs-`LkEnvRecWf` Honesty Obstructions (`0` Hypotheses!) -/

@[expose] def vNameNatAdd : VName := VName.mkStr2 "Nat" "add"
@[expose] def vNatAddTy : VExpr :=
  .forallE (.const vNameNat []) (.forallE (.const vNameNat []) (.const vNameNat []))
@[expose] def vNatAddSpoofVal : VExpr :=
  .lam (.const vNameNat []) (.lam (.const vNameNat []) (.const vNameNatZero []))
@[expose] def vNatAddSpoofDf : VDefEq :=
  ⟨0, .const vNameNatAdd [], vNatAddSpoofVal, vNatAddTy⟩
private def obsL1 : VLevel := .succ .zero

/-- Concrete `envPrelude` extended with spoofed `def Nat.add : Nat → Nat → Nat := fun _ _ => 0`. -/
@[expose] def envSpoofNatAdd : Spec.VEnv :=
  (envPrelude.addConstRaw vNameNatAdd ⟨0, vNatAddTy⟩).addDefEq vNatAddSpoofDf

/-- Concrete `Sort 0..8` budget extending `budPrelude8` with spoofed `Nat.add`. -/
@[expose] def budSpoofNatAdd8 : VBudget where
  okConst := fun c us => if c = vNameNatAdd then True else budPrelude8.okConst c us
  okDefEq := fun df us => if df = vNatAddSpoofDf then True else budPrelude8.okDefEq df us

@[expose] def lkNatAddSpoofVal : LkDefinitionVal :=
  { toConstantVal :=
      { name := lkStrName2 "Nat" "add"
      , levelParams := []
      , type := .forallE (lkStrName1 "a") (.const (lkStrName1 "Nat") [])
          (.forallE (lkStrName1 "b") (.const (lkStrName1 "Nat") [])
            (.const (lkStrName1 "Nat") []) .default) .default }
  , value := .lam (lkStrName1 "a") (.const (lkStrName1 "Nat") [])
      (.lam (lkStrName1 "b") (.const (lkStrName1 "Nat") [])
        (.const (lkStrName2 "Nat" "zero") []) .default) .default
  , hints := .regularHint 1#32
  , safety := .safeDef
  , all := [lkStrName2 "Nat" "add"] }

@[expose] def lkEnvSpoofNatAdd : LkEnv :=
  { constants := [(lkStrName2 "Nat" "add", .defnInfo lkNatAddSpoofVal)]
  , quotInit := false
  , trustLevel := 0 }

private theorem envPrelude_natAdd_fresh_obs : envPrelude.constants vNameNatAdd = none := by
  have hne : ∀ (nm : VName) (r : String), vNameRoot nm = some r.toUTF8.toList → r ≠ "Nat" →
      vNameNatAdd ≠ nm := fun nm r hr hne' heq => by
    subst heq; have h : vNameRoot vNameNatAdd = some "Nat".toUTF8.toList := rfl
    rw [h] at hr; injection hr with hs; exact hne' (String.toUTF8_toList_inj hs).symm
  have hNatNone : envNat.constants vNameNatAdd = none := by
    have hnot : vNameNatAdd ∉ vNatDecl.allDeclaredNames := by
      intro hm
      simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h
      · exact VName.mkStr2_ne_mkStr1 "Nat" "add" "Nat" h
      · exact VName.mkStr2_ne_of_snd_ne (by decide) h
      · exact VName.mkStr2_ne_of_snd_ne (by decide) h
      · exact VName.mkStr2_ne_of_snd_ne (by decide) h
    rw [show envNat = vNatDecl.addInduct envQuot from rfl, addInduct_lookup_old hnot]
    simp only [envQuot, VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw,
      hne vNameQuot "Quot" rfl (by decide), hne vNameQuotMk "Quot" rfl (by decide),
      hne vNameQuotLift "Quot" rfl (by decide), hne vNameQuotInd "Quot" rfl (by decide),
      ↓reduceIte]
    have hnotEq : vNameNatAdd ∉ vEqDecl.allDeclaredNames := by
      intro hm
      simp only [VInductDecl.allDeclaredNames, vEqDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h
      · exact hne vNameEq "Eq" rfl (by decide) h
      · exact hne vNameEqRefl "Eq" rfl (by decide) h
      · exact hne vNameEq.mkRec "Eq" rfl (by decide) h
    rw [show envEq = vEqDecl.addInduct VEnv.empty from rfl, addInduct_lookup_old hnotEq]; rfl
  have hStep : ∀ {e : Spec.VEnv} {decl : VInductDecl} {r : String},
      e.constants vNameNatAdd = none →
      (∀ nm ∈ decl.allDeclaredNames, vNameRoot nm = some r.toUTF8.toList) → r ≠ "Nat" →
      (decl.addInduct e).constants vNameNatAdd = none := fun {e decl r} h0 hr hne' => by
    rw [addInduct_lookup_old (fun hm => hne _ r (hr _ hm) hne' rfl)]; exact h0
  have hR : ∀ {decl : VInductDecl} {r : String},
      (∀ it ∈ decl.types, vNameRoot it.name = some r.toUTF8.toList ∧
        ∀ c ∈ it.ctors, vNameRoot c.name = some r.toUTF8.toList) →
      ∀ nm ∈ decl.allDeclaredNames, vNameRoot nm = some r.toUTF8.toList := by
    intro decl r h nm hnm
    simp only [VInductDecl.allDeclaredNames, List.mem_append, List.mem_map, List.mem_flatMap] at hnm
    rcases hnm with (⟨it, hit, rfl⟩ | ⟨it, hit, c, hc, rfl⟩) | ⟨it, hit, rfl⟩
    · exact (h it hit).1
    · exact (h it hit).2 c hc
    · have h1 := (h it hit).1
      cases hnm' : it.name with
      | anonymous => rw [hnm'] at h1; cases h1
      | str _ _ | num _ _ => simpa [VName.mkRec, VName.appendStr, vNameRoot, hnm'] using h1
  have hBoolNone : envBool.constants vNameNatAdd = none :=
    hStep hNatNone (hR (r := "Bool") fun it hit => by
      simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun c hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                                 rcases hc with rfl | rfl <;> rfl⟩) (by decide)
  have hProdNone : envProd.constants vNameNatAdd = none :=
    hStep hBoolNone (hR (r := "Prod") fun it hit => by
      simp only [vProdDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun c hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                                 subst hc; rfl⟩) (by decide)
  have hPUnitNone : envPUnit.constants vNameNatAdd = none :=
    hStep hProdNone (hR (r := "PUnit") fun it hit => by
      simp only [vPUnitDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun c hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                                 subst hc; rfl⟩) (by decide)
  have hFalseNone : envFalse.constants vNameNatAdd = none :=
    hStep hPUnitNone (hR (r := "False") fun it hit => by
      simp only [vFalseDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun c hc => by cases hc⟩) (by decide)
  have hTrueNone : envTrue.constants vNameNatAdd = none :=
    hStep hFalseNone (hR (r := "True") fun it hit => by
      simp only [vTrueDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun c hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                                 subst hc; rfl⟩) (by decide)
  have hIdNone : envId.constants vNameNatAdd = none := by
    simp [envId, VEnv.addDefEq, VEnv.addConstRaw, hne vNameId "id" rfl (by decide), hTrueNone]
  simp [envPrelude, VEnv.addConstRaw, hne vNameIdRfl "id_rfl" rfl (by decide), hIdNone]

private theorem budPrelude8_nat_consts_obs :
    budPrelude8.okConst vNameNat [] ∧ budPrelude8.okConst vNameNatZero [] ∧
    budPrelude8.okConst vNameNatSucc [] ∧ budPrelude8.okConst vNameNat.mkRec [1] ∧
    budPrelude8.okConst vNameTrue [] ∧ budPrelude8.okConst vNameTrueIntro [] ∧
    budPrelude8.okConst vNameFalse [] := by
  have hNeRoot : ∀ {c : VName} {r : String}, vNameRoot c = some r.toUTF8.toList →
      ∀ {decl : VInductDecl} {rd : String},
      (∀ it ∈ decl.types, vNameRoot it.name = some rd.toUTF8.toList ∧
        ∀ ct ∈ it.ctors, vNameRoot ct.name = some rd.toUTF8.toList) →
      r ≠ rd → c ∉ decl.allDeclaredNames := by
    intro c r hr decl rd hd hne hm
    simp only [VInductDecl.allDeclaredNames, List.mem_append, List.mem_map, List.mem_flatMap] at hm
    have hEqR : vNameRoot c = some rd.toUTF8.toList := by
      rcases hm with (⟨it, hit, rfl⟩ | ⟨it, hit, ct, hct, rfl⟩) | ⟨it, hit, rfl⟩
      · exact (hd it hit).1
      · exact (hd it hit).2 ct hct
      · have h1 := (hd it hit).1
        cases hnm : it.name with
        | anonymous => rw [hnm] at h1; cases h1
        | str _ _ | num _ _ => simpa [VName.mkRec, VName.appendStr, vNameRoot, hnm] using h1
    rw [hr] at hEqR; injection hEqR with hs; exact hne (String.toUTF8_toList_inj hs)
  have hIndStep : ∀ {bud : VBudget} {decl : VInductDecl} {okI : List Nat → Prop}
      {c : VName} {us : List Nat}, c ∉ decl.allDeclaredNames → bud.okConst c us →
      (addInductBudget (InBound := fun k => k ≤ 8) bud decl okI).okConst c us := by
    intro bud decl okI c us hnm hok
    have h1 : decl.indNames.contains c = false := by
      cases h : decl.indNames.contains c with
      | false => rfl
      | true =>
        exact False.elim
          (hnm (List.mem_append_left _ (List.mem_append_left _ (List.elem_iff.mp h))))
    have h2 : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c = false := by
      cases h : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c with
      | false => rfl
      | true =>
        exact False.elim
          (hnm (List.mem_append_left _ (List.mem_append_right _ (List.elem_iff.mp h))))
    have h3 : (decl.types.map fun it => it.name.mkRec).contains c = false := by
      cases h : (decl.types.map fun it => it.name.mkRec).contains c with
      | false => rfl
      | true => exact False.elim (hnm (List.mem_append_right _ (List.elem_iff.mp h)))
    dsimp only [addInductBudget]; rw [h1, h2, h3]; exact hok
  have hLiftNat : ∀ {c us}, vNameRoot c = some "Nat".toUTF8.toList → budNat8.okConst c us →
      budPrelude8.okConst c us := fun {c us} hr h0 => by
    have h1 : budBool8.okConst c us := hIndStep (hNeRoot hr (rd := "Bool") (fun it hit => by
      simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun ct hct => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hct
                                   rcases hct with rfl | rfl <;> rfl⟩) (by decide)) h0
    have h2 : budProd8.okConst c us := hIndStep (hNeRoot hr (rd := "Prod") (fun it hit => by
      simp only [vProdDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun ct hct => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hct
                                   subst hct; rfl⟩) (by decide)) h1
    have h3 : budPUnit8.okConst c us := hIndStep (hNeRoot hr (rd := "PUnit") (fun it hit => by
      simp only [vPUnitDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun ct hct => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hct
                                   subst hct; rfl⟩) (by decide)) h2
    have h4 : budFalse8.okConst c us := hIndStep (hNeRoot hr (rd := "False") (fun it hit => by
      simp only [vFalseDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun ct hct => by cases hct⟩) (by decide)) h3
    have h5 : budTrue8.okConst c us := hIndStep (hNeRoot hr (rd := "True") (fun it hit => by
      simp only [vTrueDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun ct hct => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hct
                                   subst hct; rfl⟩) (by decide)) h4
    have hneId : c ≠ vNameId := fun heq => by
      subst heq; have h : vNameRoot vNameId = some "id".toUTF8.toList := rfl
      rw [h] at hr; injection hr with hs
      exact (by decide : "id" ≠ "Nat") (String.toUTF8_toList_inj hs)
    have hneRfl : c ≠ vNameIdRfl := fun heq => by
      subst heq; have h : vNameRoot vNameIdRfl = some "id_rfl".toUTF8.toList := rfl
      rw [h] at hr; injection hr with hs
      exact (by decide : "id_rfl" ≠ "Nat") (String.toUTF8_toList_inj hs)
    simp [budPrelude8, budId8, hneId, hneRfl, h5]
  refine ⟨hLiftNat rfl (by simp [budNat8, addInductBudget, VInductDecl.indNames, vNatDecl]),
    hLiftNat rfl (by simp [budNat8, addInductBudget, VInductDecl.indNames, vNatDecl]),
    hLiftNat rfl (by simp [budNat8, addInductBudget, VInductDecl.indNames, vNatDecl]),
    hLiftNat rfl
      (by simp [budNat8, addInductBudget, VInductDecl.indNames, vNatDecl, elimUnivOfRec]),
    ?_, ?_, ?_⟩
  · have hneId : vNameTrue ≠ vNameId := VName.mkStr1_ne_of_ne (by decide)
    have hneRfl : vNameTrue ≠ vNameIdRfl := VName.mkStr1_ne_of_ne (by decide)
    simp [budPrelude8, budId8, hneId, hneRfl, budTrue8, addInductBudget,
      VInductDecl.indNames, vTrueDecl]
  · have hneId : vNameTrueIntro ≠ vNameId := VName.mkStr2_ne_mkStr1 "True" "intro" "id"
    have hneRfl : vNameTrueIntro ≠ vNameIdRfl := VName.mkStr2_ne_mkStr1 "True" "intro" "id_rfl"
    simp [budPrelude8, budId8, hneId, hneRfl, budTrue8, addInductBudget,
      VInductDecl.indNames, vTrueDecl]
  · have hneId : vNameFalse ≠ vNameId := VName.mkStr1_ne_of_ne (by decide)
    have hneRfl : vNameFalse ≠ vNameIdRfl := VName.mkStr1_ne_of_ne (by decide)
    have hF : budFalse8.okConst vNameFalse [] := by
      simp [budFalse8, addInductBudget, VInductDecl.indNames, vFalseDecl]
    have hFT : budTrue8.okConst vNameFalse [] := hIndStep (hNeRoot (r := "False") rfl (rd := "True")
      (fun it hit => by
        simp only [vTrueDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        exact ⟨rfl, fun ct hct => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hct
                                     subst hct; rfl⟩) (by decide)) hF
    simp [budPrelude8, budId8, hneId, hneRfl, hFT]

private theorem budPrelude8_nat_defeqs_obs {df : VDefEq} (hdf : df ∈ vNatDecl.allDefEqs) :
    budPrelude8.okDefEq df [1] := by
  have hIota : df ∈ vNatDecl.iotaDefEqs := by
    have hEq : vNatDecl.allDefEqs = vNatDecl.iotaDefEqs := by
      simp [VInductDecl.allDefEqs, VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct,
        VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct, VInductDecl.kDefEq?,
        VInductDecl.projRedDefEqs, vNatDecl]
    rwa [← hEq]
  have hNatOk : budNat8.okDefEq df [1] := by
    dsimp only [budNat8, addInductBudget]
    rw [ite_eq_left (Or.inl hIota)]
    exact ⟨trivial, by simp [elimUnivOfRec, vNatDecl]⟩
  have hStepOk : ∀ {bud : VBudget} {decl : VInductDecl} {okI : List Nat → Prop},
      (∀ u ∈ [1], okI [u]) → (okI []) → bud.okDefEq df [1] →
      (addInductBudget (InBound := fun k => k ≤ 8) bud decl okI).okDefEq df [1] := by
    intro bud decl okI h1 h0 hok
    dsimp only [addInductBudget]
    split
    · refine ⟨?_, ?_⟩
      · unfold usIndOfRec; cases decl.largeElim <;> simp [h0, h1 1 List.mem_cons_self]
      · unfold elimUnivOfRec; cases decl.largeElim <;> simp
    · split
      · exact h1 1 List.mem_cons_self
      · exact hok
  have h1 : budBool8.okDefEq df [1] := hStepOk (fun _ _ => trivial) trivial hNatOk
  have h2 : budProd8.okDefEq df [1] :=
    hStepOk (fun u hu => by simp only [List.mem_singleton] at hu; subst hu; simp [okLe6])
      (fun _ h => nomatch h) h1
  have h3 : budPUnit8.okDefEq df [1] :=
    hStepOk (fun u hu => by simp only [List.mem_singleton] at hu; subst hu; simp [okLe6])
      (fun _ h => nomatch h) h2
  have h4 : budFalse8.okDefEq df [1] := hStepOk (fun _ _ => trivial) trivial h3
  have h5 : budTrue8.okDefEq df [1] := hStepOk (fun _ _ => trivial) trivial h4
  dsimp only [budPrelude8, budId8]
  split
  · intro u hu; simp only [List.mem_singleton] at hu; omega
  · exact h5

private theorem nat_zero_ne_one_elim_obs {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hle : envPrelude.LE env)
    (hBudC : ∀ c us, budPrelude8.okConst c us → bud.okConst c us)
    (hBudD : ∀ df us, budPrelude8.okDefEq df us → bud.okDefEq df us)
    (h01 : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 v []
      (trNatLit 0) (trNatLit 1) (.const vNameNat [])) :
    HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v []
      (.const vNameTrueIntro []) (.const vNameFalse []) := by
  have hNatC : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ :=
    hle.1 _ _ (envPrelude_wf_and_le_obs.1.1 _ _
      ((addInduct_const_lookup vNatDecl_wf).1 0 (by decide)))
  have hZeroC : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ :=
    hle.1 _ _ (envPrelude_wf_and_le_obs.1.1 _ _
      ((addInduct_const_lookup vNatDecl_wf).2.1 0 (by decide) 0 (by decide)))
  have hSuccC : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ :=
    hle.1 _ _ (envPrelude_wf_and_le_obs.1.1 _ _
      ((addInduct_const_lookup vNatDecl_wf).2.1 0 (by decide) 1 (by decide)))
  have hRecC : env.constants vNameNat.mkRec =
      some ⟨1, vNatDecl.recTypeExpr 0 (vNatDecl.types[0]'(by decide))⟩ :=
    hle.1 _ _ (envPrelude_wf_and_le_obs.1.1 _ _
      ((addInduct_const_lookup vNatDecl_wf).2.2 0 (by decide)))
  have hTrueC : env.constants vNameTrue = some ⟨0, .sort .zero⟩ :=
    hle.1 _ _ (envPrelude_wf_and_le_obs.2.2.1 _ _
      ((addInduct_const_lookup vTrueDecl_wf).1 0 (by decide)))
  have hTrueIC : env.constants vNameTrueIntro = some ⟨0, .const vNameTrue []⟩ :=
    hle.1 _ _ (envPrelude_wf_and_le_obs.2.2.1 _ _
      ((addInduct_const_lookup vTrueDecl_wf).2.1 0 (by decide) 0 (by decide)))
  have hFalseC := hle.1 _ _ envPrelude_has_false
  obtain ⟨hOkN, hOkZ, hOkS, hOkR, hOkT, hOkTI, hOkF⟩ := budPrelude8_nat_consts_obs
  have hB0 : (VLevel.zero).eval v ≤ 8 := by simp [VLevel.eval]
  have hB1 : obsL1.eval v ≤ 8 := by simp [obsL1, VLevel.eval]
  have hB2 : (VLevel.succ obsL1).eval v ≤ 8 := by simp [obsL1, VLevel.eval]
  have hBim : (VLevel.imax obsL1 obsL1).eval v ≤ 8 := by simp [obsL1, VLevel.eval]
  have hS0 : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v Γ (.sort .zero) (.sort obsL1) :=
    fun Γ => .sortDF (l1 := .zero) (l2 := .zero) trivial trivial (fun _ => rfl)
      (by simp [VLevel.eval])
  have hS1 : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v Γ (.sort obsL1)
      (.sort (.succ obsL1)) := fun Γ =>
    .sortDF (l1 := obsL1) (l2 := obsL1) trivial trivial (fun _ => rfl)
      (by simp [obsL1, VLevel.eval])
  have hN : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v Γ (.const vNameNat [])
      (.sort (.succ .zero)) := fun Γ =>
    .constDF hNatC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil (hBudC _ _ hOkN)
  have hZ : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v Γ (.const vNameNatZero [])
      (.const vNameNat []) := fun Γ =>
    .constDF hZeroC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil (hBudC _ _ hOkZ)
  have hS : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v Γ (.const vNameNatSucc [])
      (.forallE (.const vNameNat []) (.const vNameNat [])) := fun Γ =>
    .constDF hSuccC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil (hBudC _ _ hOkS)
  let tele3 : List VExpr :=
    [.forallE (.const vNameNat []) (.sort obsL1),
     .app (.bvar 0) (.const vNameNatZero []),
     .forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
       (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))))]
  have hRecTyEq : (vNatDecl.recTypeExpr 0 (vNatDecl.types[0]'(by decide))).instL [obsL1] =
      VExpr.foralls tele3 (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0))) := by
    simp [vNatDecl, VInductDecl.recTypeExpr, VInductDecl.elimLevel, VInductDecl.motiveTele,
      VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.allCtors, VInductDecl.allCtors.go,
      VInductDecl.minorBase, VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
      VInductDecl.hasIndOcc, VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
      VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
      VInductDecl.indNames, VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.indLvls,
      VInductDecl.numParams, VInductDecl.ihBase, VExpr.hasConst, VExpr.getAppFn, VExpr.getAppArgs,
      VExpr.getAppArgsAcc, VExpr.foralls, VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL,
      VLevel.params, VLevel.inst, tele3]
  have hRec1 : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v Γ
      (.const vNameNat.mkRec [obsL1])
      (VExpr.foralls tele3 (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0)))) := fun Γ =>
    hRecTyEq ▸ .constDF hRecC rfl rfl
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (VLevel.listEquiv_refl _) (by simpa [obsL1, VLevel.eval] using hBudC _ _ hOkR)
  have hTr : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v Γ (.const vNameTrue [])
      (.sort .zero) := fun Γ =>
    .constDF hTrueC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil (hBudC _ _ hOkT)
  have hFa : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v Γ (.const vNameFalse [])
      (.sort .zero) := fun Γ =>
    .constDF hFalseC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil (hBudC _ _ hOkF)
  let mExpr : VExpr := .lam (.const vNameNat []) (.sort .zero)
  let sExpr : VExpr := .lam (.const vNameNat []) (.lam (.sort .zero) (.const vNameFalse []))
  have hM : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v Γ mExpr
      (.forallE (.const vNameNat []) (.sort obsL1)) := fun Γ => .lamDF hB1 (hN Γ) (hS0 _)
  have hMnZ : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v [] (.const vNameTrue [])
      (.app mExpr (.const vNameNatZero [])) :=
    .defeq hB1 (.symm (.beta hB1 (hN []) (hS0 _) (hZ []))) (hTr [])
  have hMnS : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v [] sExpr
      (.forallE (.const vNameNat []) (.forallE (.app mExpr (.bvar 0))
        (.app mExpr (.app (.const vNameNatSucc []) (.bvar 1))))) := by
    refine .lamDF hB1 (hN []) ?_
    have hmB0 : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 v [.const vNameNat []]
        (.app mExpr (.bvar 0)) (.sort .zero) (.sort obsL1) :=
      .beta hB1 (hN _) (hS0 _) (.bvar .zero)
    have hmSB0 : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 v [.sort .zero, .const vNameNat []]
        (.app mExpr (.app (.const vNameNatSucc []) (.bvar 1))) (.sort .zero) (.sort obsL1) :=
      .beta hB1 (hN _) (hS0 _) (.appDF (hS _) (.bvar (.succ .zero)))
    have h1' : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v [.const vNameNat []]
        (.lam (.sort .zero) (.const vNameFalse []))
        (.forallE (.sort .zero) (.app mExpr (.app (.const vNameNatSucc []) (.bvar 1)))) :=
      .lamDF hB1 (hS0 _) (.defeq hB1 (.symm hmSB0) (hFa _))
    have hPiC : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 v [.const vNameNat []]
        (.forallE (.sort .zero) (.app mExpr (.app (.const vNameNatSucc []) (.bvar 1))))
        (.forallE (.app mExpr (.bvar 0)) (.app mExpr (.app (.const vNameNatSucc []) (.bvar 1))))
        (.sort (.imax obsL1 obsL1)) :=
      .forallEDF hB1 hB1 (.symm hmB0) (.appDF (hM _) (.appDF (hS _) (.bvar (.succ .zero))))
    exact .defeq hBim hPiC h1'
  have hP01 : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 v []
      (VExpr.apps (.const vNameNat.mkRec [obsL1]) [mExpr, .const vNameTrue [], sExpr, trNatLit 0])
      (VExpr.apps (.const vNameNat.mkRec [obsL1]) [mExpr, .const vNameTrue [], sExpr, trNatLit 1])
      (.sort .zero) :=
    .defeq hB1 (.beta hB1 (hN []) (hS0 _) (hZ []))
      (.appDF (.appDF (.appDF (.appDF (hRec1 []) (hM [])) hMnZ) hMnS) h01)
  have hM_T : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v []
      (.forallE (.const vNameNat []) (.sort obsL1)) (.sort (.imax obsL1 (.succ obsL1))) :=
    .forallEDF hB1 hB2 (hN []) (hS1 _)
  have hBim12 : (VLevel.imax obsL1 (.succ obsL1)).eval v ≤ 8 := by simp [obsL1, VLevel.eval]
  have hBim111 : (VLevel.imax obsL1 (.imax obsL1 obsL1)).eval v ≤ 8 := by simp [obsL1, VLevel.eval]
  have hVT3 : VTelescopeCastB (fun k => k ≤ 8) bud env oc 0 v [] tele3 :=
    .cons hBim12 hM_T
      (.cons hB1 (.appDF (A := .const vNameNat []) (B := .sort obsL1) (.bvar .zero) (hZ _))
        (.cons hBim111 (.forallEDF hB1 hBim (hN _)
          (.forallEDF hB1 hB1
            (.appDF (A := .const vNameNat []) (B := .sort obsL1)
              (.bvar (.succ (.succ .zero))) (.bvar .zero))
            (.appDF (A := .const vNameNat []) (B := .sort obsL1)
              (.bvar (.succ (.succ (.succ .zero)))) (.appDF (hS _) (.bvar (.succ .zero))))))
          .nil))
  have hTT3 : TeleTypedCastB (fun k => k ≤ 8) bud env oc 0 v [] tele3
      [mExpr, .const vNameTrue [], sExpr] :=
    .cons (hM []) (.cons hMnZ (.cons hMnS .nil))
  have hIota0 : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 v []
      (VExpr.apps (.const vNameNat.mkRec [obsL1]) [mExpr, .const vNameTrue [], sExpr, trNatLit 0])
      (.const vNameTrue []) (.sort .zero) := by
    let df0 := vNatDecl.mkIotaDefEq 0 0 (vNatDecl.types[0]'(by decide))
      ((vNatDecl.types[0]'(by decide)).ctors[0]'(by decide))
    have hMem0 : df0 ∈ vNatDecl.allDefEqs := by
      simp only [VInductDecl.allDefEqs, List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl
        (mkIotaDefEq_mem_iotaDefEqs (decl := vNatDecl) (d := 0) (ci := 0)
          (by decide) (by decide)))))
    have hEx0Raw := IsDefEqCastB.extra (InBound := fun k => k ≤ 8) (bud := bud) (env := env)
      (oneCtor := oc) (U := 0) (v := v) (Γ := []) (df := df0) (ls := [obsL1])
      (hle.2 _ (envPrelude_wf_and_le_obs.1.2 _
        ((addInduct_defeqs_iff vNatDecl envQuot df0).mpr (Or.inr hMem0))))
      rfl (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (by simpa [obsL1, VLevel.eval] using hBudD _ _ (budPrelude8_nat_defeqs_obs hMem0))
    have hDf0Simp : df0.lhs.instL [obsL1] = VExpr.lams tele3
        (VExpr.apps (.const vNameNat.mkRec [obsL1])
          [.bvar 2, .bvar 1, .bvar 0, .const vNameNatZero []]) ∧
        df0.rhs.instL [obsL1] = VExpr.lams tele3 (.bvar 1) ∧
        df0.type.instL [obsL1] = VExpr.foralls tele3 (.app (.bvar 2) (.const vNameNatZero [])) := by
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [df0, vNatDecl, VInductDecl.mkIotaDefEq, VInductDecl.recUvars, VInductDecl.elimLevel,
          VInductDecl.motiveTele, VInductDecl.motiveBase, VInductDecl.minorTele,
          VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.minorBase,
          VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc,
          VInductDecl.parseRecField, VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp,
          VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, VInductDecl.indNames,
          VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.indLvls,
          VInductDecl.numParams, VInductDecl.ihBase, VExpr.hasConst, VExpr.getAppFn,
          VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.foralls, VExpr.lams, VExpr.apps,
          VExpr.bvars, VExpr.liftN, VExpr.instL, VLevel.params, VLevel.inst, tele3]
    rw [hDf0Simp.1, hDf0Simp.2.1, hDf0Simp.2.2] at hEx0Raw
    have hApp0 := isDefEqCastB_apps_of_teleTyped hTT3 hEx0Raw
    have hBL := isDefEqCastB_beta_lams_tele hcl hcur hVT3
      (.appDF (.appDF (.appDF (.appDF (hRec1 _) (.bvar (.succ (.succ .zero))))
        (.bvar (.succ .zero))) (.bvar .zero)) (hZ _)) hTT3
    have hBR := isDefEqCastB_beta_lams_tele hcl hcur hVT3 (.bvar (.succ .zero)) hTT3
    have hStep : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 v []
        (VExpr.apps (.const vNameNat.mkRec [obsL1]) [mExpr, .const vNameTrue [], sExpr, trNatLit 0])
        (.const vNameTrue []) (.app mExpr (.const vNameNatZero [])) := by
      have h := IsDefEqCastB.trans (.symm hBL) (.trans hApp0 hBR)
      simpa [VExpr.instList, VExpr.inst, VExpr.liftN, VExpr.apps, trNatLit, vNatZero,
        mExpr, sExpr] using h
    exact .defeq hB1 (.beta hB1 (hN []) (hS0 _) (hZ [])) hStep
  have hIota1 : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 v []
      (VExpr.apps (.const vNameNat.mkRec [obsL1]) [mExpr, .const vNameTrue [], sExpr, trNatLit 1])
      (.const vNameFalse []) (.sort .zero) := by
    let df1 := vNatDecl.mkIotaDefEq 0 1 (vNatDecl.types[0]'(by decide))
      ((vNatDecl.types[0]'(by decide)).ctors[1]'(by decide))
    have hMem1 : df1 ∈ vNatDecl.allDefEqs := by
      simp only [VInductDecl.allDefEqs, List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl
        (mkIotaDefEq_mem_iotaDefEqs (decl := vNatDecl) (d := 0) (ci := 1)
          (by decide) (by decide)))))
    have hEx1Raw := IsDefEqCastB.extra (InBound := fun k => k ≤ 8) (bud := bud) (env := env)
      (oneCtor := oc) (U := 0) (v := v) (Γ := []) (df := df1) (ls := [obsL1])
      (hle.2 _ (envPrelude_wf_and_le_obs.1.2 _
        ((addInduct_defeqs_iff vNatDecl envQuot df1).mpr (Or.inr hMem1))))
      rfl (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (by simpa [obsL1, VLevel.eval] using hBudD _ _ (budPrelude8_nat_defeqs_obs hMem1))
    let tele4 : List VExpr := tele3 ++ [.const vNameNat []]
    have hDf1Simp : df1.lhs.instL [obsL1] = VExpr.lams tele4
        (VExpr.apps (.const vNameNat.mkRec [obsL1])
          [.bvar 3, .bvar 2, .bvar 1, .app (.const vNameNatSucc []) (.bvar 0)]) ∧
        df1.rhs.instL [obsL1] = VExpr.lams tele4
          (.app (.app (.bvar 1) (.bvar 0))
            (VExpr.apps (.const vNameNat.mkRec [obsL1]) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])) ∧
        df1.type.instL [obsL1] = VExpr.foralls tele4
          (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 0))) := by
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [df1, vNatDecl, VInductDecl.mkIotaDefEq, VInductDecl.recUvars,
          VInductDecl.mkRecCall, VInductDecl.elimLevel,
          VInductDecl.motiveTele, VInductDecl.motiveBase, VInductDecl.minorTele,
          VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.minorBase,
          VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc,
          VInductDecl.parseRecField, VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp,
          VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, VInductDecl.indNames,
          VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.indLvls,
          VInductDecl.numParams, VInductDecl.ihBase, VExpr.hasConst, VExpr.getAppFn,
          VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.foralls, VExpr.lams, VExpr.apps,
          VExpr.bvars, VExpr.liftN, VExpr.instL, VLevel.params, VLevel.inst, tele4, tele3]
    rw [hDf1Simp.1, hDf1Simp.2.1, hDf1Simp.2.2] at hEx1Raw
    have hVT4 : VTelescopeCastB (fun k => k ≤ 8) bud env oc 0 v [] tele4 :=
      .cons hBim12 hM_T
        (.cons hB1 (.appDF (A := .const vNameNat []) (B := .sort obsL1) (.bvar .zero) (hZ _))
          (.cons hBim111 (.forallEDF hB1 hBim (hN _)
            (.forallEDF hB1 hB1
              (.appDF (A := .const vNameNat []) (B := .sort obsL1)
                (.bvar (.succ (.succ .zero))) (.bvar .zero))
              (.appDF (A := .const vNameNat []) (B := .sort obsL1)
                (.bvar (.succ (.succ (.succ .zero)))) (.appDF (hS _) (.bvar (.succ .zero))))))
            (.cons hB1 (hN _) .nil)))
    have hTT4 : TeleTypedCastB (fun k => k ≤ 8) bud env oc 0 v [] tele4
        [mExpr, .const vNameTrue [], sExpr, trNatLit 0] :=
      .cons (hM []) (.cons hMnZ (.cons hMnS (.cons (hZ []) .nil)))
    have hApp1 := isDefEqCastB_apps_of_teleTyped hTT4 hEx1Raw
    have hBLBody : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v (tele4.reverse ++ [])
        (VExpr.apps (.const vNameNat.mkRec [obsL1])
          [.bvar 3, .bvar 2, .bvar 1, .app (.const vNameNatSucc []) (.bvar 0)])
        (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 0))) := by
      dsimp only [tele4, tele3, List.append_nil, List.reverse_append, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.cons_append]
      exact .appDF (.appDF (.appDF (.appDF (hRec1 _) (.bvar (.succ (.succ (.succ .zero)))))
        (.bvar (.succ (.succ .zero)))) (.bvar (.succ .zero))) (.appDF (hS _) (.bvar .zero))
    have hBL := isDefEqCastB_beta_lams_tele hcl hcur hVT4 hBLBody hTT4
    have hRecApp : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v (tele4.reverse ++ [])
        (VExpr.apps (.const vNameNat.mkRec [obsL1]) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
        (.app (.bvar 3) (.bvar 0)) := by
      dsimp only [tele4, tele3, List.append_nil, List.reverse_append, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.cons_append]
      exact .appDF (.appDF (.appDF (.appDF (hRec1 _) (.bvar (.succ (.succ (.succ .zero)))))
        (.bvar (.succ (.succ .zero)))) (.bvar (.succ .zero))) (.bvar .zero)
    have hSn : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v (tele4.reverse ++ [])
        (.app (.bvar 1) (.bvar 0))
        (.forallE (.app (.bvar 3) (.bvar 0))
          (.app (.bvar 4) (.app (.const vNameNatSucc []) (.bvar 1)))) := by
      have hS1 : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v (tele4.reverse ++ []) (.bvar 1)
          (.forallE (.const vNameNat []) (.forallE (.app (.bvar 4) (.bvar 0))
            (.app (.bvar 5) (.app (.const vNameNatSucc []) (.bvar 1))))) := by
        dsimp only [tele4, tele3, List.append_nil, List.reverse_append, List.reverse_cons,
          List.reverse_nil, List.nil_append, List.cons_append]
        exact .bvar (.succ .zero)
      have hB0 : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v (tele4.reverse ++ []) (.bvar 0)
          (.const vNameNat []) := by
        dsimp only [tele4, tele3, List.append_nil, List.reverse_append, List.reverse_cons,
          List.reverse_nil, List.nil_append, List.cons_append]
        exact .bvar .zero
      exact .appDF hS1 hB0
    have hBR := isDefEqCastB_beta_lams_tele hcl hcur hVT4 (.appDF hSn hRecApp) hTT4
    have h1T : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v []
        (trNatLit 1) (.const vNameNat []) := .appDF (hS []) (hZ [])
    have hStep1 : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 v []
        (VExpr.apps (.const vNameNat.mkRec [obsL1]) [mExpr, .const vNameTrue [], sExpr, trNatLit 1])
        (.app (.app sExpr (trNatLit 0))
          (VExpr.apps (.const vNameNat.mkRec [obsL1])
            [mExpr, .const vNameTrue [], sExpr, trNatLit 0]))
        (.sort .zero) := by
      have h := IsDefEqCastB.trans (.symm hBL) (.trans hApp1 hBR)
      have h' : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 v []
          (VExpr.apps (.const vNameNat.mkRec [obsL1])
            [mExpr, .const vNameTrue [], sExpr, trNatLit 1])
          (.app (.app sExpr (trNatLit 0))
            (VExpr.apps (.const vNameNat.mkRec [obsL1])
              [mExpr, .const vNameTrue [], sExpr, trNatLit 0]))
          (.app mExpr (trNatLit 1)) := by
        simpa [VExpr.instList, VExpr.inst, VExpr.liftN, VExpr.apps, trNatLit, vNatZero, vNatSucc,
          mExpr, sExpr] using h
      exact .defeq hB1 (.beta hB1 (hN []) (hS0 _) h1T) h'
    have hSB1 : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 v []
        (.app sExpr (trNatLit 0)) (.lam (.sort .zero) (.const vNameFalse []))
        (.forallE (.sort .zero) (.sort .zero)) :=
      .beta hB1 (hN []) (.lamDF hB1 (hS0 _) (hFa _)) (hZ [])
    have hRec0T : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v []
        (VExpr.apps (.const vNameNat.mkRec [obsL1]) [mExpr, .const vNameTrue [], sExpr, trNatLit 0])
        (.sort .zero) := .trans hIota0 (.symm hIota0)
    have hSB2 : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 v []
        (.app (.lam (.sort .zero) (.const vNameFalse []))
          (VExpr.apps (.const vNameNat.mkRec [obsL1])
            [mExpr, .const vNameTrue [], sExpr, trNatLit 0]))
        (.const vNameFalse []) (.sort .zero) :=
      .beta hB1 (hS0 _) (hFa _) hRec0T
    exact .trans hStep1 (.trans (.appDF hSB1 hRec0T) hSB2)
  have hTF : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 v []
      (.const vNameTrue []) (.const vNameFalse []) (.sort .zero) :=
    .trans (.symm hIota0) (.trans hP01 hIota1)
  exact .defeq hB0 hTF (.constDF hTrueIC rfl rfl (fun _ h => nomatch h)
    (fun _ h => nomatch h) .nil (hBudC _ _ hOkTI))

/-- **Zero-Hypothesis Obstruction (`obstruct_natOps_spoofed_natAdd`):**
Extending `Cert.envPrelude` with `def Nat.add : Nat → Nat → Nat := fun _ _ => Nat.zero` yields a
valid `WFStd3CastB (fun k => k ≤ 8)` + `TrEnvCastB` environment (`Std3DeclPolicy`-compliant!),
YET refutes `NatOpsDefEqSoundCastB`: if `Nat.add 1 0 ≡ 1`, then `0 ≡ 1`, so eliminating `Nat` into
`Prop` (`0 ↦ True`, `succ _ ↦ False`) derives `True.intro : False`, contradicting
`wfStd3CastB_consistent_bounded`! -/
theorem obstruct_natOps_spoofed_natAdd :
    ∃ oc, TrEnvCastB (fun k => k ≤ 8) budSpoofNatAdd8 budSpoofNatAdd8 envSpoofNatAdd oc
        lkEnvSpoofNatAdd ∧
      ∀ v, ¬ NatOpsDefEqSoundCastB (fun k => k ≤ 8) budSpoofNatAdd8 envSpoofNatAdd oc v := by
  obtain ⟨oc, hwfPre⟩ := wfStd3B_to_wfStd3CastB nv_prelude_wfStd3B8
  have hNatC : envPrelude.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ :=
    envPrelude_wf_and_le_obs.1.1 _ _ ((addInduct_const_lookup vNatDecl_wf).1 0 (by decide))
  have hZeroC : envPrelude.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ :=
    envPrelude_wf_and_le_obs.1.1 _ _
      ((addInduct_const_lookup vNatDecl_wf).2.1 0 (by decide) 0 (by decide))
  have hSuccC : envPrelude.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ :=
    envPrelude_wf_and_le_obs.1.1 _ _
      ((addInduct_const_lookup vNatDecl_wf).2.1 0 (by decide) 1 (by decide))
  obtain ⟨hOkN, hOkZ, hOkS, _, _, _, _⟩ := budPrelude8_nat_consts_obs
  have hValB : HasTypeB (fun k => k ≤ 8) budPrelude8 envPrelude 0 (fun _ => 0) []
      vNatAddSpoofVal vNatAddTy :=
    .lamDF (by decide)
      (.constDF hNatC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hOkN)
      (.lamDF (by decide)
        (.constDF hNatC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hOkN)
        (.constDF hZeroC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hOkZ))
  have hValC : HasTypeCastB (fun k => k ≤ 8) budPrelude8 envPrelude oc 0 (fun _ => 0) []
      vNatAddSpoofVal vNatAddTy :=
    .lamDF (by decide)
      (.constDF hNatC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hOkN)
      (.lamDF (by decide)
        (.constDF hNatC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hOkN)
        (.constDF hZeroC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hOkZ))
  have hHooks : RespectsStdHooks (.defn vNameNatAdd 0 vNatAddTy vNatAddSpoofVal) :=
    ⟨fun hm => by simp [declDeclaredNames] at hm
                  exact False.elim (VName.mkStr2_ne_mkStr1 "Nat" "add" "Eq" hm.symm),
     fun hm => by simp [declDeclaredNames] at hm
                  exact False.elim (VName.mkStr2_ne_mkStr1 "Nat" "add" "Iff" hm.symm),
     fun hm => by simp [declDeclaredNames] at hm
                  exact False.elim (VName.mkStr2_ne_mkStr1 "Nat" "add" "Nonempty" hm.symm),
     fun hm => by simp [declDeclaredNames] at hm
                  exact False.elim (VName.mkStr2_ne_mkStr1 "Nat" "add" "Quot" hm.symm),
     fun hm => by simp [declDeclaredNames] at hm
                  exact False.elim (VName.mkStr2_ne_of_fst_ne (by decide) hm.symm),
     fun hm => by simp [declDeclaredNames] at hm
                  exact False.elim (VName.mkStr2_ne_mkStr1 "Nat" "add" "False" hm.symm)⟩
  have hAddCast : AddDeclCastB (fun k => k ≤ 8) budPrelude8 budPrelude8 envPrelude oc
      (.defn vNameNatAdd 0 vNatAddTy vNatAddSpoofVal) budSpoofNatAdd8 budSpoofNatAdd8
      envSpoofNatAdd :=
    .defn envPrelude_natAdd_fresh_obs hHooks (VExpr.wf_of_wfBool (by decide))
      (VExpr.wf_of_wfBool (by decide))
      (by simp [vNatAddTy, VExpr.hasConst, hNatC])
      (by simp [vNatAddSpoofVal, VExpr.hasConst, hNatC, hZeroC])
      rfl (fun _ _ h => h)
      (fun c us hne h => by simpa [budSpoofNatAdd8, hne] using h)
      (fun df us hne h => by
        have hne' : df ≠ vNatAddSpoofDf := by simpa [vNatAddSpoofDf, VLevel.params] using hne
        simpa [budSpoofNatAdd8, hne'] using h)
      (fun df us hne h => by
        have hne' : df ≠ vNatAddSpoofDf := by simpa [vNatAddSpoofDf, VLevel.params] using hne
        simpa [budSpoofNatAdd8, hne'] using h)
      (fun us hlen _ => by
        have hnil := List.eq_nil_of_length_eq_zero hlen; subst hnil; simpa using hValC)
      (fun us hlen _ => by
        have hnil := List.eq_nil_of_length_eq_zero hlen; subst hnil; simpa using hValB)
  have hocEq : (fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨
        DeclOneCtorField (.defn vNameNatAdd 0 vNatAddTy vNatAddSpoofVal) I np ni nf nrecs curIdx) =
      oc := by funext I np ni nf nrecs curIdx; apply propext; simp [DeclOneCtorField]
  have hwfSp : WFStd3CastB (fun k => k ≤ 8) budSpoofNatAdd8 budSpoofNatAdd8 envSpoofNatAdd oc := by
    rw [← hocEq]; exact .decl hwfPre hAddCast
  have hle : envPrelude.LE envSpoofNatAdd :=
    ⟨(VEnv.le_addConstRaw envPrelude_natAdd_fresh_obs).1, fun df hd => Or.inl hd⟩
  have htrSp : TrEnvCastB (fun k => k ≤ 8) budSpoofNatAdd8 budSpoofNatAdd8 envSpoofNatAdd oc
      lkEnvSpoofNatAdd := by
    refine ⟨hwfSp, ?_, (fun h => by simp [lkEnvSpoofNatAdd] at h), ?_⟩
    · intro nm ci hf
      simp only [LkEnv.find?, lkEnvSpoofNatAdd, List.find?_cons, List.find?_nil] at hf
      by_cases hnm : lkStrName2 "Nat" "add" = nm
      · subst hnm; simp only [beq_self_eq_true, Option.map_some, Option.some.injEq] at hf; subst hf
        have hV : lkNameToVName (lkStrName2 "Nat" "add") = vNameNatAdd := rfl
        rw [hV]
        exact ⟨⟨0, vNatAddTy⟩, by simp [envSpoofNatAdd, VEnv.addDefEq, VEnv.addConstRaw],
          List.nodup_nil, rfl, .forallE (.const rfl) (.forallE (.const rfl) (.const rfl))⟩
      · simp [beq_eq_false_iff_ne.mpr hnm] at hf
    · intro nm dv hf _
      simp only [LkEnv.findDefn?, LkEnv.find?, lkEnvSpoofNatAdd, List.find?_cons,
        List.find?_nil] at hf
      by_cases hnm : lkStrName2 "Nat" "add" = nm
      · subst hnm; simp only [beq_self_eq_true, Option.map_some, Option.some.injEq] at hf; subst hf
        have hV : lkNameToVName (lkStrName2 "Nat" "add") = vNameNatAdd := rfl
        rw [hV]
        exact ⟨⟨0, vNatAddTy⟩, vNatAddSpoofVal,
          by simp [envSpoofNatAdd, VEnv.addDefEq, VEnv.addConstRaw],
          .lam (.const rfl) (.lam (.const rfl) (.const rfl)), Or.inr rfl⟩
      · simp [beq_eq_false_iff_ne.mpr hnm] at hf
  refine ⟨oc, htrSp, fun v hNatOps => ?_⟩
  have hBudC : ∀ c us, budPrelude8.okConst c us → budSpoofNatAdd8.okConst c us := fun c us h => by
    by_cases hc : c = vNameNatAdd
    · subst hc; simp [budSpoofNatAdd8]
    · simp [budSpoofNatAdd8, hc, h]
  have hBudD : ∀ df us, budPrelude8.okDefEq df us → budSpoofNatAdd8.okDefEq df us :=
    fun df us h => by
    by_cases hd : df = vNatAddSpoofDf
    · subst hd; simp [budSpoofNatAdd8]
    · simp [budSpoofNatAdd8, hd, h]
  have hN : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) budSpoofNatAdd8 envSpoofNatAdd oc 0 v Γ
      (.const vNameNat []) (.sort (.succ .zero)) := fun Γ =>
    .constDF (hle.1 _ _ hNatC) rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      (hBudC _ _ hOkN)
  have hZ : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) budSpoofNatAdd8 envSpoofNatAdd oc 0 v Γ
      (.const vNameNatZero []) (.const vNameNat []) := fun Γ =>
    .constDF (hle.1 _ _ hZeroC) rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      (hBudC _ _ hOkZ)
  have hS : HasTypeCastB (fun k => k ≤ 8) budSpoofNatAdd8 envSpoofNatAdd oc 0 v []
      (.const vNameNatSucc []) (.forallE (.const vNameNat []) (.const vNameNat [])) :=
    .constDF (hle.1 _ _ hSuccC) rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      (hBudC _ _ hOkS)
  have hAddC : HasTypeCastB (fun k => k ≤ 8) budSpoofNatAdd8 envSpoofNatAdd oc 0 v []
      (.const vNameNatAdd []) vNatAddTy := by
    have h := IsDefEqCastB.constDF (InBound := fun k => k ≤ 8) (bud := budSpoofNatAdd8)
      (env := envSpoofNatAdd) (oneCtor := oc) (U := 0) (v := v) (Γ := [])
      (c := vNameNatAdd) (ci := ⟨0, vNatAddTy⟩) (ls1 := []) (ls2 := [])
      (by simp [envSpoofNatAdd, VEnv.addDefEq, VEnv.addConstRaw]) rfl rfl
      (fun _ h => nomatch h) (fun _ h => nomatch h) .nil (by simp [budSpoofNatAdd8])
    simpa [HasTypeCastB, vNatAddTy, VExpr.instL] using h
  have h1 : HasTypeCastB (fun k => k ≤ 8) budSpoofNatAdd8 envSpoofNatAdd oc 0 v []
      (trNatLit 1) (.const vNameNat []) := .appDF hS (hZ [])
  have hAppT : HasTypeCastB (fun k => k ≤ 8) budSpoofNatAdd8 envSpoofNatAdd oc 0 v []
      (.app (.app (.const vNameNatAdd []) (trNatLit 1)) (trNatLit 0)) (.const vNameNat []) :=
    .appDF (.appDF hAddC h1) (hZ [])
  have hTo1 := hNatOps.nat_binop (lps := []) (Δ := .empty) (op := 2#32)
    (fnm := lkStrName2 "Nat" "add") (a := 1) (b := 0) (Or.inl (Or.inl ⟨rfl, rfl⟩)) hAppT
  have hTo0 : IsDefEqCastB (fun k => k ≤ 8) budSpoofNatAdd8 envSpoofNatAdd oc 0 v []
      (.app (.app (.const vNameNatAdd []) (trNatLit 1)) (trNatLit 0)) (trNatLit 0)
      (.const vNameNat []) := by
    have hUnf : IsDefEqCastB (fun k => k ≤ 8) budSpoofNatAdd8 envSpoofNatAdd oc 0 v []
        (.const vNameNatAdd []) vNatAddSpoofVal vNatAddTy := by
      have h := IsDefEqCastB.extra (InBound := fun k => k ≤ 8) (bud := budSpoofNatAdd8)
        (env := envSpoofNatAdd) (oneCtor := oc) (U := 0) (v := v) (Γ := []) (df := vNatAddSpoofDf)
        (ls := []) (Or.inr rfl) rfl (fun _ h => nomatch h) (by simp [budSpoofNatAdd8])
      simpa [vNatAddSpoofDf, vNatAddSpoofVal, vNatAddTy, VExpr.instL] using h
    have hb1 : IsDefEqCastB (fun k => k ≤ 8) budSpoofNatAdd8 envSpoofNatAdd oc 0 v []
        (.app vNatAddSpoofVal (trNatLit 1)) (.lam (.const vNameNat []) (.const vNameNatZero []))
        (.forallE (.const vNameNat []) (.const vNameNat [])) :=
      .beta (by simp [VLevel.eval]) (hN []) (.lamDF (by simp [VLevel.eval]) (hN _) (hZ _)) h1
    have hb2 : IsDefEqCastB (fun k => k ≤ 8) budSpoofNatAdd8 envSpoofNatAdd oc 0 v []
        (.app (.lam (.const vNameNat []) (.const vNameNatZero [])) (trNatLit 0))
        (trNatLit 0) (.const vNameNat []) :=
      .beta (by simp [VLevel.eval]) (hN []) (hZ _) (hZ [])
    exact .trans (.appDF (.trans (.appDF hUnf h1) hb1) (hZ [])) hb2
  have hInhabF := nat_zero_ne_one_elim_obs hwfSp.closed hwfSp.curIdx_lt hle hBudC hBudD
    (.trans (.symm hTo0) hTo1)
  obtain ⟨hclSp, husesSp, _, M, hM, _, hhooks, hDef, h1c⟩ :=
    wfStd3CastB_model_exists_cast boundedHierarchy8 hwfSp
  have hs := (IsDefEqCastB.sound hclSp husesSp hM hDef h1c
    (fun _ h => False.elim (List.not_mem_nil h)) hInhabF .nil).2.2.1
  have hFHook : M.val vNameFalse [] = boundedHierarchy8.propFalse :=
    hhooks.2.2.2.2 (by simp [hle.1 _ _ envPrelude_has_false])
  have hmem := (boundedHierarchy8.isSetoid_propFalse).sEq_mem_left
    (by simpa [evalExpr, hFHook] using hs)
  simp [SemHierarchy.propFalse, SemHierarchy.sDisc, boundedHierarchy8.car_mkSetoid] at hmem
  exact boundedHierarchy8.not_mem_empty _ hmem

/-- **Zero-Hypothesis Obstruction (`obstruct_trEnvCastB_not_recWf`):**
`WFStd3CastB + TrEnvCastB` alone does NOT force `LkEnvRecWf` (nor syntactic `WhnfRecCicRulesCastB`
fields `rec_idx_lt`, `rec_rule_rhs_lc`, `rec_rule_rhs_noProj`, `rec_k_target`, `ind_has_eta`): on
`Cert.envPrelude`, adding `True.rec` with matching `type` but bogus `numParams = 2 ^ 64`,
loose/proj `rule.rhs`, and `Nat` with `hasEta = true` still satisfies `TrEnvCastB` while refuting
`WhnfRecCicRulesCastB`! -/
theorem obstruct_trEnvCastB_not_recWf :
    let badRule : LkRecursorRule :=
      { ctor := lkStrName2 "True" "intro"
      , nfields := 0
      , rhs := .proj (lkStrName1 "Nat") 0 (.bvar 0) }
    let badRecVal : LkRecursorVal :=
      { toConstantVal :=
          { name := lkStrName2 "True" "rec"
          , levelParams := [lkStrName1 "u"]
          , type := .forallE (lkStrName1 "m")
              (.forallE (lkStrName1 "x") (.const (lkStrName1 "True") [])
                (.sort (.param (lkStrName1 "u"))) .default)
              (.forallE (lkStrName1 "h") (.app (.bvar 0) (.const (lkStrName2 "True" "intro") []))
                (.forallE (lkStrName1 "t") (.const (lkStrName1 "True") [])
                  (.app (.bvar 2) (.bvar 0)) .default) .default) .default }
      , all := [lkStrName1 "True"]
      , numParams := 2 ^ 64
      , numIndices := 0
      , numMotives := 1
      , numMinors := 1
      , rules := [badRule]
      , k := true
      , isUnsafe := false }
    let badIndVal : LkInductiveVal := { obsNatIndVal with hasEta := true }
    let badLkEnv : LkEnv :=
      { constants := [(lkStrName2 "True" "rec", .recInfo badRecVal),
          (lkStrName1 "Nat", .inductInfo badIndVal)]
      , quotInit := false
      , trustLevel := 0 }
    ∃ oc, TrEnvCastB (fun k => k ≤ 8) budPrelude8 budPrelude8 envPrelude oc badLkEnv ∧
      ¬ (badRecVal.numParams + badRecVal.numMotives + badRecVal.numMinors +
          badRecVal.numIndices < 2 ^ 64 - 1) ∧
      ¬ lkExprLC badRule.rhs ∧
      ¬ lkExprNoProj badRule.rhs ∧
      (∀ v, ¬ WhnfRecCicRulesCastB (fun k => k ≤ 8) budPrelude8 envPrelude oc badLkEnv v) := by
  intro badRule badRecVal badIndVal badLkEnv
  obtain ⟨oc, hwf⟩ := wfStd3B_to_wfStd3CastB nv_prelude_wfStd3B8
  have htr : TrEnvCastB (fun k => k ≤ 8) budPrelude8 budPrelude8 envPrelude oc badLkEnv := by
    refine ⟨hwf, ?_, (fun h => by simp [badLkEnv] at h),
      (fun _ _ h => by simp [LkEnv.findDefn?, LkEnv.find?, badLkEnv] at h)⟩
    intro nm ci hf
    simp only [LkEnv.find?, badLkEnv, List.find?_cons, List.find?_nil] at hf
    by_cases h1 : lkStrName2 "True" "rec" = nm
    · subst h1; simp only [beq_self_eq_true, Option.map_some, Option.some.injEq] at hf; subst hf
      have hRec0 := envPrelude_wf_and_le_obs.2.2.1 _ _
        ((addInduct_const_lookup vTrueDecl_wf).2.2 0 (by simp [vTrueDecl]))
      have hlU : lkLevelToVLevel [lkStrName1 "u"] (.param (lkStrName1 "u")) = some (.param 0) := by
        simp [lkLevelToVLevel, lkLookupParamIdx]
      refine ⟨⟨1, vTrueDecl.recTypeExpr 0 (vTrueDecl.types[0]'(by simp [vTrueDecl]))⟩, hRec0,
        List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, rfl, ?_⟩
      refine .forallE (.forallE (.const rfl) (.sort hlU))
        (.forallE (.app (.bvar rfl) (.const rfl))
          (.forallE (.const rfl) (.app (.bvar rfl) (.bvar rfl))))
    · simp only [beq_eq_false_iff_ne.mpr h1] at hf
      by_cases h2 : lkStrName1 "Nat" = nm
      · subst h2; simp only [beq_self_eq_true, Option.map_some, Option.some.injEq] at hf; subst hf
        have hNat0 := envPrelude_wf_and_le_obs.1.1 _ _
          (by simpa [envNat, vNatDecl, VInductDecl.indTypeExpr, VExpr.foralls] using
            (addInduct_const_lookup vNatDecl_wf).1 0 (by simp [vNatDecl]))
        exact ⟨⟨0, .sort (.succ .zero)⟩, hNat0, List.nodup_nil, rfl, .sort rfl⟩
      · simp [beq_eq_false_iff_ne.mpr h2] at hf
  refine ⟨oc, htr, by simp [badRecVal],
    by simp [badRule, lkExprLC, LkExpr.structLooseBVarRange],
    by simp [badRule, lkExprNoProj], fun v hr => ?_⟩
  have hlt := hr.rec_idx_lt (recNm := lkStrName2 "True" "rec") (rv := badRecVal)
    (by simp [LkEnv.find?, badLkEnv])
  simp [badRecVal] at hlt

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 addInduct_defeqs_iff
#assert_std3 obstruct_piDomEqCastB_unsat
#assert_std3 obstruct_piDomEqCastB_empty
#assert_std3 obstruct_untyped_quot_inj_unsat
#assert_std3 obstruct_untyped_ind_inj_unsat
#assert_std3 obstruct_semHierarchy_pi_dom_collapse_prop
#assert_std3 obsNatIndVal
#assert_std3 obsLkEnvNat
#assert_std3 obsProdIndVal
#assert_std3 obsLkEnvProd
#assert_std3 obstruct_whnfRecCicRulesCastB_k_target_unlinked
#assert_std3 obstruct_whnfRecCicRulesCastB_eta_struct_unlinked
#assert_std3 obstruct_whnfRecCicRulesCastB_eta_struct_illformed_ctx
#assert_std3 vNameNatAdd
#assert_std3 vNatAddTy
#assert_std3 vNatAddSpoofVal
#assert_std3 vNatAddSpoofDf
#assert_std3 lkNatAddSpoofVal
#assert_std3 envSpoofNatAdd
#assert_std3 budSpoofNatAdd8
#assert_std3 lkEnvSpoofNatAdd
#assert_std3 obstruct_natOps_spoofed_natAdd
#assert_std3 obstruct_trEnvCastB_not_recWf

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecObs
