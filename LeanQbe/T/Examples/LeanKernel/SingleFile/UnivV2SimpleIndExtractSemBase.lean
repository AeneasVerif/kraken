/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractMonoRel
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Per-Valuation `CanLargeElimSem` Core Model Preservation
(`SingleFile/UnivV2SimpleIndExtractSemBase`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`maxHeartbeats`, ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`) core `SemHierarchy`
preservation theorems for per-valuation `v2CanLargeElimSem` inductives (keeping `0` `SimpleInductV2`
C0 IR imports so compilation stays light and fast):

1. `v2InductWFSem_le_addInduct`, `v2InductWFSem_closed_addInduct`,
   `v2InductWFSem_usesOnlyDeclared_addInduct`, `v2InductWFSem_allDefEqs_fresh`.
2. `envModel_addInduct_canLargeElimSem`, `defEqSubtermOk_addInduct_canLargeElimSem`,
   `hasAllStdHooks_addInduct_canLargeElimSem`, `defEqSemHasType_addInduct_canLargeElimSem`,
   `oneCtorProjSem_addInduct_canLargeElimSem`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractSemBase

open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastInd
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractMono
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractMonoRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractMonoRel

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SimpleIndExtractSemBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. Lookup, `LE`, `Closed`, & `EnvUsesOnlyDeclared` for `v2InductWFSem` -/

theorem v2Single_decl_names_ne {decl : VInductDecl} {it : VInductType} {c : VInductCtor}
    (hnd : decl.allDeclaredNames.Nodup) (hts : decl.types = [it]) (hcs : it.ctors = [c]) :
    it.name ≠ c.name ∧ it.name ≠ it.name.mkRec ∧ c.name ≠ it.name.mkRec := by
  simp only [VInductDecl.allDeclaredNames, hts, hcs, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  exact ⟨hnd.1.1, hnd.1.2, hnd.2.1⟩

theorem v2AddInduct_single_lookup {env : Spec.VEnv} {decl : VInductDecl}
    {it : VInductType} {c : VInductCtor}
    (hnd : decl.allDeclaredNames.Nodup) (hts : decl.types = [it]) (hcs : it.ctors = [c]) :
    (decl.addInduct env).constants it.name = some ⟨decl.uvars, decl.indTypeExpr it⟩ ∧
    (decl.addInduct env).constants c.name = some ⟨decl.uvars, decl.ctorTypeExpr it c⟩ ∧
    (decl.addInduct env).constants it.name.mkRec = some ⟨decl.recUvars, decl.recTypeExpr 0 it⟩ := by
  obtain ⟨hIC, hIR, hCR⟩ := v2Single_decl_names_ne hnd hts hcs
  simp only [VInductDecl.addInduct, VEnv.addDefEqList, VInductDecl.addRecs, VInductDecl.addRecs.go,
    VInductDecl.addCtors, VInductDecl.addIndTypes, hts, hcs, List.foldl_cons, List.foldl_nil,
    Spec.VEnv.addConstRaw, ↓reduceIte, hIR, hIC, hCR, and_self]

private theorem addInduct_single_allDeclaredNames {decl : VInductDecl}
    {it : VInductType} {c : VInductCtor} (hts : decl.types = [it]) (hcs : it.ctors = [c]) :
    decl.allDeclaredNames = [it.name, c.name, it.name.mkRec] := by
  simp [VInductDecl.allDeclaredNames, hts, hcs]

private theorem single_addInduct_prefix_defeqs {env : Spec.VEnv} {decl : VInductDecl}
    {it : VInductType} {c : VInductCtor} (hts : decl.types = [it]) (hcs : it.ctors = [c]) :
    (decl.addRecs (decl.addCtors (decl.addIndTypes env))).defeqs = env.defeqs := by
  simp [VInductDecl.addRecs, VInductDecl.addRecs.go, VInductDecl.addCtors,
    VInductDecl.addIndTypes, hts, hcs, Spec.VEnv.addConstRaw]

private theorem single_iotaDefEqs {decl : VInductDecl} {it : VInductType} {c : VInductCtor}
    (hts : decl.types = [it]) (hcs : it.ctors = [c]) :
    decl.iotaDefEqs = [decl.mkIotaDefEq 0 0 it c] := by
  simp [VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go, VInductDecl.allCtors,
    VInductDecl.allCtors.go, hts, hcs]

private theorem addInduct_single_le {env : Spec.VEnv} {decl : VInductDecl}
    {it : VInductType} {c : VInductCtor}
    (hfresh : ∀ nm ∈ decl.allDeclaredNames, env.constants nm = none)
    (hts : decl.types = [it]) (hcs : it.ctors = [c]) :
    env.LE (decl.addInduct env) := by
  refine ⟨fun nm ci hc => ?_, fun df hd => ?_⟩
  · have hNotIn : nm ∉ decl.allDeclaredNames := fun hm => by
      rw [hfresh nm hm] at hc; cases hc
    rw [addInduct_lookup_old hNotIn]; exact hc
  · simp only [VInductDecl.addInduct, VEnv.addDefEqList]
    left; rw [single_addInduct_prefix_defeqs hts hcs]; exact hd

private theorem single_isK_false {env : Spec.VEnv} {decl : VInductDecl}
    (hwfSem : v2InductWFSem env decl) (hLE : decl.largeElim = true) (hNo : ¬ decl.CanLargeElim) :
    decl.isK = false ∧ decl.kDefEq? = none ∧ decl.unitEqDefEq? = none := by
  obtain ⟨it, c, hts, hcs, hFne, hNotK⟩ := v2NotCanLargeElim_shape (hwfSem.2.2.2.2.2.2.2.1 hLE) hNo
  have hIsK : decl.isK = false := by
    cases hk : decl.isK with
    | false => rfl
    | true => exact False.elim (hNotK (hwfSem.2.2.2.2.2.2.2.2.1.mp hk))
  have hKNone : decl.kDefEq? = none := by simp [VInductDecl.kDefEq?, hIsK]
  have hUNone : decl.unitEqDefEq? = none := by
    have hUnit : decl.isUnitStruct = false := by
      unfold VInductDecl.isUnitStruct; simp only [hts, hcs]
      cases hcf : c.fields with
      | nil => exact False.elim (hFne hcf)
      | cons _ _ => simp
    simp [VInductDecl.unitEqDefEq?, hUnit]
  exact ⟨hIsK, hKNone, hUNone⟩

private theorem single_allDefEqs_lam_and_fresh {env : Spec.VEnv} {decl : VInductDecl}
    {it : VInductType} {c : VInductCtor}
    (huses : EnvUsesOnlyDeclared env) (hwfSem : v2InductWFSem env decl)
    (hLE : decl.largeElim = true) (hNo : ¬ decl.CanLargeElim)
    (hts : decl.types = [it]) (hcs : it.ctors = [c]) :
    (∀ df ∈ decl.allDefEqs, (∃ A b, df.lhs = .lam A b) ∧ (∃ A b, df.rhs = .lam A b)) ∧
    (∀ df, env.defeqs df → df ∉ decl.allDefEqs) := by
  obtain ⟨_, hKNone, hUNone⟩ := single_isK_false hwfSem hLE hNo
  have hfresh := hwfSem.2.2.2.1
  have hmemAll : ∀ nm, nm ∈ [it.name, c.name, it.name.mkRec] → env.constants nm = none := by
    intro nm hm; exact hfresh nm (by rw [addInduct_single_allDeclaredNames hts hcs]; exact hm)
  have hHasLams : ∀ (ts : List VExpr) (b : VExpr) (p : VName → Bool),
      b.hasConst p = true → (VExpr.lams ts b).hasConst p = true := by
    intro ts; induction ts with
    | nil => intro _ _ h; exact h
    | cons _ _ ih =>
      intro b p h; simp [VExpr.lams, List.foldr_cons, VExpr.hasConst, Bool.or_eq_true]
      exact Or.inr (ih b p h)
  have hHasApps : ∀ (f : VExpr) (as : List VExpr) (p : VName → Bool),
      f.hasConst p = true → (VExpr.apps f as).hasConst p = true := by
    intro f as p hf; induction as generalizing f with
    | nil => exact hf
    | cons a _ ih => exact ih (.app f a) (by simp [VExpr.hasConst, hf])
  have hLamsNE : ∀ (ts : List VExpr) (b : VExpr), ts ≠ [] →
      ∃ A body, VExpr.lams ts b = .lam A body := by
    intro ts b hne; cases ts with
    | nil => exact False.elim (hne rfl)
    | cons a rest => exact ⟨a, VExpr.lams rest b, rfl⟩
  have hIota := single_iotaDefEqs hts hcs
  constructor
  · intro df hdf
    simp only [VInductDecl.allDefEqs, hIota, hKNone, hUNone, Option.toList_none, List.append_nil,
      List.mem_append, List.mem_singleton, Option.mem_toList] at hdf
    rcases hdf with ((rfl | hEta) | hProj)
    · have hne : (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
          c.fields.mapIdx (fun i fi => (decl.shiftRec fi).liftN (decl.types.length +
            decl.allCtors.length) i)) ≠ [] := by
        intro h; have h1 := congrArg List.length h
        simp [VInductDecl.motiveTele, hts] at h1
      exact ⟨hLamsNE _ _ hne, hLamsNE _ _ hne⟩
    · unfold VInductDecl.structEtaDefEq? at hEta
      split at hEta
      · cases hEta
      · simp only [hts, hcs] at hEta; injection hEta with hEq; subst hEq
        have hne : decl.params ++ [VExpr.apps (.const it.name decl.indLvls)
            (VExpr.bvars decl.numParams 0)] ≠ [] := by simp
        exact ⟨hLamsNE _ _ hne, hLamsNE _ _ hne⟩
    · unfold VInductDecl.projRedDefEqs at hProj
      split at hProj
      · cases hProj
      · simp only [hts, hcs, List.mem_map] at hProj
        obtain ⟨i, hi, rfl⟩ := hProj
        have hiLt : i < c.fields.length := List.mem_range.mp hi
        have hne : decl.params ++ c.fields ≠ [] := by
          intro h; cases hcf : c.fields <;> simp [hcf] at hiLt h
        exact ⟨hLamsNE _ _ hne, hLamsNE _ _ hne⟩
  · intro df hdf hmem
    simp only [VInductDecl.allDefEqs, hIota, hKNone, hUNone, Option.toList_none, List.append_nil,
      List.mem_append, List.mem_singleton, Option.mem_toList] at hmem
    rcases hmem with ((rfl | hEta) | hProj)
    · have hRecNone : env.constants it.name.mkRec = none := hmemAll _ (by simp)
      have hT : (decl.mkIotaDefEq 0 0 it c).lhs.hasConst (fun n => (env.constants n).isNone) =
          true := hHasLams _ _ _ (hHasApps _ _ _ (by simp [VExpr.hasConst, hRecNone]))
      rw [(huses.2 _ hdf).1] at hT; cases hT
    · unfold VInductDecl.structEtaDefEq? at hEta
      split at hEta
      · cases hEta
      · simp only [hts, hcs] at hEta; injection hEta with hEq; subst hEq
        have hCNone : env.constants c.name = none := hmemAll _ (by simp)
        have hT : (VExpr.lams (decl.params ++ [VExpr.apps (.const it.name decl.indLvls)
            (VExpr.bvars decl.numParams 0)]) (VExpr.apps (.const c.name decl.indLvls)
            (VExpr.bvars decl.numParams 1 ++ mkStructProjs it.name c.fields c.fieldSorts
              (VExpr.bvars decl.numParams 1) decl.indLvls (.bvar 0) c.fields.length))).hasConst
            (fun n => (env.constants n).isNone) = true :=
          hHasLams _ _ _ (hHasApps _ _ _ (by simp [VExpr.hasConst, hCNone]))
        rw [(huses.2 _ hdf).2.1] at hT; cases hT
    · unfold VInductDecl.projRedDefEqs at hProj
      split at hProj
      · cases hProj
      · simp only [hts, hcs, List.mem_map] at hProj
        obtain ⟨i, _, rfl⟩ := hProj
        have hRecNone : env.constants it.name.mkRec = none := hmemAll _ (by simp)
        have hT : (VExpr.lams (decl.params ++ c.fields) (mkStructProj it.name c.fields c.fieldSorts
            (VExpr.bvars decl.numParams c.fields.length) decl.indLvls
            (VExpr.apps (.const c.name decl.indLvls)
              (VExpr.bvars decl.numParams c.fields.length ++ VExpr.bvars c.fields.length 0))
            i)).hasConst (fun n => (env.constants n).isNone) = true :=
          hHasLams _ _ _ (hHasApps _ _ _ (by simp [VExpr.hasConst, hRecNone]))
        rw [(huses.2 _ hdf).1] at hT; cases hT

theorem v2InductWFSem_allDefEqs_fresh {env : Spec.VEnv} {decl : VInductDecl}
    (huses : EnvUsesOnlyDeclared env) (hwfSem : v2InductWFSem env decl)
    (hCases : (decl.largeElim = true ↔ decl.CanLargeElim) ∨ decl.largeElim = true) :
    ∀ df, env.defeqs df → df ∉ decl.allDefEqs := by
  by_cases hIff : decl.largeElim = true ↔ decl.CanLargeElim
  · exact (allDefEqs_lam_headed_and_fresh huses ⟨hwfSem.1, hwfSem.2.1, hwfSem.2.2.1,
      hwfSem.2.2.2.1, hwfSem.2.2.2.2.1, hwfSem.2.2.2.2.2.1, hwfSem.2.2.2.2.2.2.1, hIff,
      hwfSem.2.2.2.2.2.2.2.2.1, hwfSem.2.2.2.2.2.2.2.2.2⟩).2
  · have hLE : decl.largeElim = true := by
      rcases hCases with h | h; exact False.elim (hIff h); exact h
    have hNo : ¬ decl.CanLargeElim := fun hC => hIff ⟨fun _ => hC, fun _ => hLE⟩
    obtain ⟨it, c, hts, hcs, _, _⟩ := v2NotCanLargeElim_shape (hwfSem.2.2.2.2.2.2.2.1 hLE) hNo
    exact (single_allDefEqs_lam_and_fresh huses hwfSem hLE hNo hts hcs).2

theorem v2InductWFSem_le_addInduct {env : Spec.VEnv} {decl : VInductDecl}
    (hwfSem : v2InductWFSem env decl)
    (hCases : (decl.largeElim = true ↔ decl.CanLargeElim) ∨ decl.largeElim = true) :
    env.LE (decl.addInduct env) := by
  by_cases hIff : decl.largeElim = true ↔ decl.CanLargeElim
  · exact VInductDecl.le_addInduct ⟨hwfSem.1, hwfSem.2.1, hwfSem.2.2.1, hwfSem.2.2.2.1,
      hwfSem.2.2.2.2.1, hwfSem.2.2.2.2.2.1, hwfSem.2.2.2.2.2.2.1, hIff,
      hwfSem.2.2.2.2.2.2.2.2.1, hwfSem.2.2.2.2.2.2.2.2.2⟩
  · have hLE : decl.largeElim = true := by
      rcases hCases with h | h; exact False.elim (hIff h); exact h
    have hNo : ¬ decl.CanLargeElim := fun hC => hIff ⟨fun _ => hC, fun _ => hLE⟩
    obtain ⟨it, c, hts, hcs, _, _⟩ := v2NotCanLargeElim_shape (hwfSem.2.2.2.2.2.2.2.1 hLE) hNo
    exact addInduct_single_le hwfSem.2.2.2.1 hts hcs

theorem v2InductWFSem_closed_addInduct {env : Spec.VEnv} {decl : VInductDecl}
    (hcl : env.Closed) (hwfSem : v2InductWFSem env decl)
    (hCases : (decl.largeElim = true ↔ decl.CanLargeElim) ∨ decl.largeElim = true) :
    (decl.addInduct env).Closed := by
  by_cases hIff : decl.largeElim = true ↔ decl.CanLargeElim
  · exact VInductDecl.closed_addInduct hcl ⟨hwfSem.1, hwfSem.2.1, hwfSem.2.2.1, hwfSem.2.2.2.1,
      hwfSem.2.2.2.2.1, hwfSem.2.2.2.2.2.1, hwfSem.2.2.2.2.2.2.1, hIff,
      hwfSem.2.2.2.2.2.2.2.2.1, hwfSem.2.2.2.2.2.2.2.2.2⟩
  · have hLE : decl.largeElim = true := by
      rcases hCases with h | h; exact False.elim (hIff h); exact h
    have hNo : ¬ decl.CanLargeElim := fun hC => hIff ⟨fun _ => hC, fun _ => hLE⟩
    obtain ⟨it, c, hts, hcs, _, _⟩ := v2NotCanLargeElim_shape (hwfSem.2.2.2.2.2.2.2.1 hLE) hNo
    obtain ⟨hLInd, hLCtor, hLRec⟩ := v2AddInduct_single_lookup hwfSem.2.2.1 hts hcs
    have hSC := hwfSem.2.2.2.2.2.2.2.2.2
    refine ⟨fun nm ci hc => ?_, fun df hdf => ?_⟩
    · by_cases h1 : nm = it.name
      · subst h1; rw [hLInd] at hc; injection hc with hEq; subst hEq
        exact hSC.1 it (by rw [hts]; exact List.mem_cons_self)
      · by_cases h2 : nm = c.name
        · subst h2; rw [hLCtor] at hc; injection hc with hEq; subst hEq
          exact hSC.2.1 it (by rw [hts]; exact List.mem_cons_self) c
            (by rw [hcs]; exact List.mem_cons_self)
        · by_cases h3 : nm = it.name.mkRec
          · subst h3; rw [hLRec] at hc; injection hc with hEq; subst hEq
            have hR := hSC.2.2.1 0 (by simp [hts]); simpa [hts] using hR
          · have hNotIn : nm ∉ decl.allDeclaredNames := by
              rw [addInduct_single_allDeclaredNames hts hcs]; simp [h1, h2, h3]
            rw [addInduct_lookup_old hNotIn] at hc; exact hcl.1 nm ci hc
    · rcases hdf with hdfOld | hdfNew
      · rw [single_addInduct_prefix_defeqs hts hcs] at hdfOld; exact hcl.2 df hdfOld
      · exact hSC.2.2.2 df hdfNew

private theorem hasConst_isNone_mono {env1 env2 : Spec.VEnv}
    (hdom : ∀ nm, (env1.constants nm).isNone = false → (env2.constants nm).isNone = false) :
    ∀ {e : VExpr}, e.hasConst (fun n => (env1.constants n).isNone) = false →
      e.hasConst (fun n => (env2.constants n).isNone) = false
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .const nm _, h => hdom nm h
  | .app _ _, h | .lam _ _, h | .forallE _ _, h => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at h ⊢
    exact ⟨hasConst_isNone_mono hdom h.1, hasConst_isNone_mono hdom h.2⟩

private theorem hasConst_foralls_decomp {p : VName → Bool} :
    ∀ {ts : List VExpr} {r : VExpr},
      (VExpr.foralls ts r).hasConst p = false →
      (∀ t ∈ ts, t.hasConst p = false) ∧ r.hasConst p = false
  | [], _, hr => ⟨fun _ h => False.elim (List.not_mem_nil h), hr⟩
  | _ :: _, _, h => by
    simp only [VExpr.foralls, List.foldr_cons, VExpr.hasConst, Bool.or_eq_false_iff] at h
    obtain ⟨h1, h2⟩ := hasConst_foralls_decomp h.2
    exact ⟨fun a ha => by
      rcases List.mem_cons.mp ha with rfl | ha'; exact h.1; exact h1 a ha', h2⟩

private theorem hasConst_apps_decomp {p : VName → Bool} :
    ∀ {f : VExpr} {as : List VExpr},
      (VExpr.apps f as).hasConst p = false →
      f.hasConst p = false ∧ ∀ a ∈ as, a.hasConst p = false
  | _, [], hf => ⟨hf, fun _ h => False.elim (List.not_mem_nil h)⟩
  | f, a :: as, h => by
    obtain ⟨hfa, has⟩ := hasConst_apps_decomp (f := .app f a) (as := as) h
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hfa
    exact ⟨hfa.1, fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'; exact hfa.2; exact has x hx'⟩

private theorem hasConst_liftN_iff {p : VName → Bool} {n k : Nat} :
    ∀ {e : VExpr}, (e.liftN n k).hasConst p = e.hasConst p
  | .bvar _ => by unfold VExpr.liftN; split <;> rfl
  | .sort _ => rfl
  | .const _ _ => rfl
  | .app _ _ | .lam _ _ | .forallE _ _ => by
    simp only [VExpr.liftN, VExpr.hasConst, hasConst_liftN_iff]

private theorem hasConst_instL_iff {p : VName → Bool} {ls : List VLevel} :
    ∀ {e : VExpr}, (e.instL ls).hasConst p = e.hasConst p
  | .bvar _ => rfl
  | .sort _ => rfl
  | .const _ _ => rfl
  | .app _ _ | .lam _ _ | .forallE _ _ => by
    simp only [VExpr.instL, VExpr.hasConst, hasConst_instL_iff]

private theorem hasConst_inst_false {p : VName → Bool} {a : VExpr}
    (ha : a.hasConst p = false) :
    ∀ {e : VExpr} {k : Nat}, e.hasConst p = false → (e.inst a k).hasConst p = false
  | .bvar i, k, _ => by
    unfold VExpr.inst; split
    · rfl
    · split
      · rw [hasConst_liftN_iff]; exact ha
      · rfl
  | .sort _, _, _ => rfl
  | .const _ _, _, h => h
  | .app _ _, _, h | .lam _ _, _, h | .forallE _ _, _, h => by
    simp only [VExpr.inst, VExpr.hasConst, Bool.or_eq_false_iff] at h ⊢
    exact ⟨hasConst_inst_false ha h.1, hasConst_inst_false ha h.2⟩

private theorem hasConst_instList_false {p : VName → Bool} :
    ∀ {es : List VExpr} {e : VExpr}, (∀ a ∈ es, a.hasConst p = false) →
      e.hasConst p = false → (e.instList es).hasConst p = false
  | [], _, _, he => he
  | a :: as, _, hes, he =>
    hasConst_instList_false (es := as) (fun x hx => hes x (List.mem_cons_of_mem a hx))
      (hasConst_inst_false (hes a List.mem_cons_self) he)

private theorem hasConst_mkStructProjs_f {p : VName → Bool} {I : VName}
    {flds : List VExpr} {fs : List VLevel} {lvls : List VLevel}
    (hI : p I = false) (hRec : p I.mkRec = false) (hF : ∀ f ∈ flds, f.hasConst p = false) :
    ∀ (i : Nat), i ≤ flds.length →
      ∀ (ps : List VExpr) (s : VExpr),
        (∀ a ∈ ps, a.hasConst p = false) → s.hasConst p = false →
        ∀ a ∈ mkStructProjs I flds fs ps lvls s i, a.hasConst p = false := by
  intro i; induction i with
  | zero => intro _ _ _ _ _ _ ha; cases ha
  | succ i ih =>
    intro hi ps s hps hs a ha
    have hlt : i < flds.length := Nat.lt_of_succ_le hi
    simp only [mkStructProjs, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact ih (Nat.le_of_lt hlt) ps s hps hs a ha
    · apply hasConst_apps (by simp [VExpr.hasConst, hRec])
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | rfl | rfl | rfl
      · exact hps x hx
      · simp only [VExpr.hasConst, Bool.or_eq_false_iff]
        refine ⟨hasConst_apps (by simp [VExpr.hasConst, hI]) hps, ?_⟩
        apply hasConst_instList_false
        · intro y hy; rcases List.mem_append.mp hy with hy | hy
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
            rw [hasConst_liftN_iff]; exact hps q hq
          · exact ih (Nat.le_of_lt hlt) _ (.bvar 0)
              (fun z hz => by
                obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
                rw [hasConst_liftN_iff]; exact hps q hq) rfl y hy
        · rw [hasConst_instL_iff, List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact hF _ (List.getElem_mem hlt)
      · apply hasConst_lams _ rfl
        intro y hy
        obtain ⟨k, hkl, rfl⟩ := List.mem_iff_getElem.mp hy
        simp only [List.length_mapIdx] at hkl; simp only [List.getElem_mapIdx]
        apply hasConst_instList_false
        · intro z hz; rcases List.mem_append.mp hz with hz | hz
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
            rw [hasConst_liftN_iff]; exact hps q hq
          · exact hasConst_bvars p _ _ z hz
        · rw [hasConst_instL_iff]; exact hF _ (List.getElem_mem hkl)
      · exact hs

theorem v2InductWFSem_usesOnlyDeclared_addInduct {env : Spec.VEnv} {decl : VInductDecl}
    (huses : EnvUsesOnlyDeclared env) (hwfSem : v2InductWFSem env decl)
    (hCases : (decl.largeElim = true ↔ decl.CanLargeElim) ∨
      (decl.largeElim = true ∧ decl.isRec = false)) :
    EnvUsesOnlyDeclared (decl.addInduct env) := by
  by_cases hIff : decl.largeElim = true ↔ decl.CanLargeElim
  · exact envUsesOnlyDeclared_addInduct huses ⟨hwfSem.1, hwfSem.2.1, hwfSem.2.2.1, hwfSem.2.2.2.1,
      hwfSem.2.2.2.2.1, hwfSem.2.2.2.2.2.1, hwfSem.2.2.2.2.2.2.1, hIff,
      hwfSem.2.2.2.2.2.2.2.2.1, hwfSem.2.2.2.2.2.2.2.2.2⟩
  · have ⟨hLE, hNR⟩ : decl.largeElim = true ∧ decl.isRec = false := by
      rcases hCases with h | h; exact False.elim (hIff h); exact h
    have hNo : ¬ decl.CanLargeElim := fun hC => hIff ⟨fun _ => hC, fun _ => hLE⟩
    obtain ⟨it, c, hts, hcs, _, _⟩ := v2NotCanLargeElim_shape (hwfSem.2.2.2.2.2.2.2.1 hLE) hNo
    obtain ⟨_, hKNone, hUNone⟩ := single_isK_false hwfSem hLE hNo
    obtain ⟨hLInd, hLCtor, hLRec⟩ := v2AddInduct_single_lookup hwfSem.2.2.1 hts hcs
    have hle := addInduct_single_le hwfSem.2.2.2.1 hts hcs
    let env' := decl.addInduct env
    let p : VName → Bool := fun n => (env'.constants n).isNone
    have hpI : p it.name = false := by dsimp only [p, env']; rw [hLInd]; rfl
    have hpC : p c.name = false := by dsimp only [p, env']; rw [hLCtor]; rfl
    have hpR : p it.name.mkRec = false := by dsimp only [p, env']; rw [hLRec]; rfl
    have hDomEnv : ∀ nm, (env.constants nm).isNone = false → p nm = false := by
      intro nm h; cases h0 : env.constants nm with
      | none => simp [h0] at h
      | some ci => dsimp only [p, env']; rw [hle.1 nm ci h0]; rfl
    have hS0 : ({ decl with largeElim := false } : VInductDecl).WF env :=
      (v2InductWFBSem_to_small_inductWFB (InBound := fun _ => True) (bud := VBudget.empty)
        (okInd := fun _ => False) ⟨hwfSem, fun _ _ h => False.elim h⟩ hNo).2.wf
    have hUS := envUsesOnlyDeclared_addInduct huses hS0
    have hDomS : ∀ nm, (({ decl with largeElim := false }.addInduct env).constants
        nm).isNone = false → p nm = false := by
      intro nm h
      by_cases h1 : nm = it.name
      · subst h1; exact hpI
      · by_cases h2 : nm = c.name
        · subst h2; exact hpC
        · by_cases h3 : nm = it.name.mkRec
          · subst h3; exact hpR
          · have hNotIn : nm ∉ ({ decl with largeElim := false } :
                VInductDecl).allDeclaredNames := by
              rw [addInduct_single_allDeclaredNames (decl := { decl with largeElim := false })
                hts hcs]; simp [h1, h2, h3]
            rw [addInduct_lookup_old hNotIn] at h; exact hDomEnv nm h
    have hP : ∀ e ∈ decl.params, e.hasConst p = false := fun e he => by
      have h1 := (hasConst_foralls_decomp (hUS.1 it.name _ (by
        have hl := (addInduct_const_lookup hS0).1 0 (by simp [hts]); simpa [hts] using hl))).1
        e (List.mem_append_left _ he)
      exact hasConst_isNone_mono hDomS h1
    have hI : ∀ e ∈ it.indices, e.hasConst p = false := fun e he => by
      have h1 := (hasConst_foralls_decomp (hUS.1 it.name _ (by
        have hl := (addInduct_const_lookup hS0).1 0 (by simp [hts]); simpa [hts] using hl))).1
        e (List.mem_append_right _ he)
      exact hasConst_isNone_mono hDomS h1
    have hF : ∀ e ∈ c.fields, e.hasConst p = false := fun e he => by
      have h1 := (hasConst_foralls_decomp (hUS.1 c.name _ (by
        have hl := (addInduct_const_lookup hS0).2.1 0 (by simp [hts]) 0 (by simp [hts, hcs])
        simpa [hts, hcs] using hl))).1 e (List.mem_append_right _ he)
      exact hasConst_isNone_mono hDomS h1
    have hCI : ∀ e ∈ c.indices, e.hasConst p = false := fun e he => by
      have h1 := (hasConst_foralls_decomp (hUS.1 c.name _ (by
        have hl := (addInduct_const_lookup hS0).2.1 0 (by simp [hts]) 0 (by simp [hts, hcs])
        simpa [hts, hcs] using hl))).2
      exact hasConst_isNone_mono hDomS ((hasConst_apps_decomp h1).2 e (List.mem_append_right _ he))
    have hShift : ∀ e, e.hasConst p = false → (decl.shiftRec e).hasConst p = false := fun e he => by
      unfold VInductDecl.shiftRec; split <;> simp [hasConst_instL_iff, he]
    have hMot : ∀ e ∈ decl.motiveTele, e.hasConst p = false := by
      intro e he
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
      simp only [VInductDecl.motiveTele, hts, List.length_mapIdx, List.length_singleton] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [VInductDecl.motiveTele, hts, List.getElem_mapIdx, List.getElem_cons_zero]
      rw [hasConst_liftN_iff]; unfold VInductDecl.motiveBase
      apply hasConst_foralls (fun a ha => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; exact hShift x (hI x hx))
      simp only [VExpr.hasConst, Bool.or_eq_false_iff, and_true]
      exact hasConst_apps hpI (fun a ha => by
        rcases List.mem_append.mp ha with h | h <;> exact hasConst_bvars p _ _ a h)
    have hrf := (nonRec_fields_noOcc hNR (by rw [hts]; exact List.mem_cons_self)
      (by rw [hcs]; exact List.mem_cons_self)).2
    have hMin : ∀ e ∈ decl.minorTele, e.hasConst p = false := by
      intro e he
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
      simp [VInductDecl.minorTele, VInductDecl.allCtors, VInductDecl.allCtors.go, hts, hcs] at hk
      subst hk
      simp only [VInductDecl.minorTele, VInductDecl.allCtors, VInductDecl.allCtors.go, hts, hcs,
        List.map_cons, List.map_nil, List.append_nil,
        List.getElem_mapIdx, List.getElem_cons_zero, VExpr.liftN_zero]
      dsimp only [VInductDecl.minorBase]; simp only [hrf, List.mapIdx_nil, List.append_nil]
      apply hasConst_foralls (fun a ha => by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
        simp only [List.length_mapIdx] at hk; simp only [List.getElem_mapIdx]
        rw [hasConst_liftN_iff]; exact hShift _ (hF _ (List.getElem_mem hk)))
      apply hasConst_apps rfl
      intro a ha; simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        simp only [hasConst_liftN_iff]; exact hShift x (hCI x hx)
      · exact hasConst_apps hpC (fun b hb => by
          rcases List.mem_append.mp hb with h | h <;> exact hasConst_bvars p _ _ b h)
    have hPre : ∀ e ∈ decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele,
        e.hasConst p = false := by
      intro e he; simp only [List.mem_append] at he
      rcases he with (he | he) | he
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he; exact hShift x (hP x hx)
      · exact hMot e he
      · exact hMin e he
    refine ⟨fun nm ci hc => ?_, fun df hdf => ?_⟩
    · by_cases h1 : nm = it.name
      · subst h1; rw [hLInd] at hc; injection hc with hEq; subst hEq
        exact hasConst_foralls (fun a ha => by
          rcases List.mem_append.mp ha with h | h; exact hP a h; exact hI a h) rfl
      · by_cases h2 : nm = c.name
        · subst h2; rw [hLCtor] at hc; injection hc with hEq; subst hEq
          exact hasConst_foralls (fun a ha => by
            rcases List.mem_append.mp ha with h | h; exact hP a h; exact hF a h)
            (hasConst_apps hpI (fun a ha => by
              rcases List.mem_append.mp ha with
                h | h; exact hasConst_bvars p _ _ a h; exact hCI a h))
        · by_cases h3 : nm = it.name.mkRec
          · subst h3; rw [hLRec] at hc; injection hc with hEq; subst hEq
            dsimp only [VInductDecl.recTypeExpr]
            apply hasConst_foralls
            · intro a ha; simp only [List.mem_append, List.mem_singleton] at ha
              rcases ha with ((((ha | ha) | ha) | ha) | rfl)
              · exact hPre a (List.mem_append_left _ (List.mem_append_left _ ha))
              · exact hPre a (List.mem_append_left _ (List.mem_append_right _ ha))
              · exact hPre a (List.mem_append_right _ ha)
              · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
                simp only [List.length_mapIdx] at hk; simp only [List.getElem_mapIdx]
                rw [hasConst_liftN_iff]; exact hShift _ (hI _ (List.getElem_mem hk))
              · exact hasConst_apps hpI (fun b hb => by
                  rcases List.mem_append.mp hb with h | h <;> exact hasConst_bvars p _ _ b h)
            · exact hasConst_apps rfl (fun b hb => by
                simp only [List.mem_append, List.mem_singleton] at hb
                rcases hb with h | rfl; exact hasConst_bvars p _ _ b h; rfl)
          · have hNotIn : nm ∉ decl.allDeclaredNames := by
              rw [addInduct_single_allDeclaredNames hts hcs]; simp [h1, h2, h3]
            rw [addInduct_lookup_old hNotIn] at hc
            exact hasConst_isNone_mono hDomEnv (huses.1 nm ci hc)
    · rcases hdf with hdfOld | hdfNew
      · rw [single_addInduct_prefix_defeqs hts hcs] at hdfOld
        have hu := huses.2 df hdfOld
        exact ⟨hasConst_isNone_mono hDomEnv hu.1, hasConst_isNone_mono hDomEnv hu.2.1,
          hasConst_isNone_mono hDomEnv hu.2.2⟩
      · have hIota := single_iotaDefEqs hts hcs
        simp only [VInductDecl.allDefEqs, hIota, hKNone, hUNone, Option.toList_none,
          List.append_nil, List.mem_append, List.mem_singleton, Option.mem_toList] at hdfNew
        rcases hdfNew with ((rfl | hEta) | hProj)
        · dsimp only [VInductDecl.mkIotaDefEq]; rw [hrf]; simp only [List.map_nil, List.append_nil]
          have hTele : ∀ a ∈ decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
              c.fields.mapIdx (fun i fi => (decl.shiftRec fi).liftN (decl.types.length +
                decl.allCtors.length) i), a.hasConst p = false := by
            intro a ha; simp only [List.mem_append] at ha
            rcases ha with ((h | h) | h) | h
            · exact hPre a (List.mem_append_left _ (List.mem_append_left _ h))
            · exact hPre a (List.mem_append_left _ (List.mem_append_right _ h))
            · exact hPre a (List.mem_append_right _ h)
            · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h
              simp only [List.length_mapIdx] at hk; simp only [List.getElem_mapIdx]
              rw [hasConst_liftN_iff]; exact hShift _ (hF _ (List.getElem_mem hk))
          have hCApp : (VExpr.apps (.const c.name decl.indLvlsInRec)
              (VExpr.bvars decl.numParams (c.fields.length + decl.allCtors.length +
                decl.types.length) ++ VExpr.bvars c.fields.length 0)).hasConst p = false :=
            hasConst_apps hpC (fun a ha => by
              rcases List.mem_append.mp ha with h | h <;> exact hasConst_bvars p _ _ a h)
          have hCIdx : ∀ a ∈ c.indices.map (fun idx => (decl.shiftRec idx).liftN
              (decl.types.length + decl.allCtors.length) c.fields.length), a.hasConst p = false :=
                by
            intro a ha; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
            rw [hasConst_liftN_iff]; exact hShift x (hCI x hx)
          refine ⟨hasConst_lams hTele (hasConst_apps hpR
              (fun a ha => by
                simp only [List.mem_append, List.mem_singleton] at ha
                rcases ha with (((h | h) | h) | h) | rfl
                · exact hasConst_bvars p _ _ a h
                · exact hasConst_bvars p _ _ a h
                · exact hasConst_bvars p _ _ a h
                · exact hCIdx a h
                · exact hCApp)),
            hasConst_lams hTele (hasConst_apps rfl (hasConst_bvars p _ _)),
            hasConst_foralls hTele (hasConst_apps rfl (fun a ha => by
              simp only [List.mem_append, List.mem_singleton] at ha
              rcases ha with h | rfl; exact hCIdx a h; exact hCApp))⟩
        · unfold VInductDecl.structEtaDefEq? at hEta
          split at hEta
          · cases hEta
          · simp only [hts, hcs] at hEta; injection hEta with hEq; subst hEq
            have hTele : ∀ a ∈ decl.params ++ [VExpr.apps (.const it.name decl.indLvls)
                (VExpr.bvars decl.numParams 0)], a.hasConst p = false := by
              intro a ha; simp only [List.mem_append, List.mem_singleton] at ha
              rcases ha with h | rfl
              · exact hP a h
              · exact hasConst_apps hpI (hasConst_bvars p _ _)
            refine ⟨hasConst_lams hTele rfl,
              hasConst_lams hTele (hasConst_apps hpC
                (fun a ha => by
                  rcases List.mem_append.mp ha with h | h
                  · exact hasConst_bvars p _ _ a h
                  · exact hasConst_mkStructProjs_f hpI hpR hF c.fields.length (Nat.le_refl _)
                      _ (.bvar 0) (hasConst_bvars p _ _) rfl a h)),
              hasConst_foralls hTele (hasConst_apps hpI
                (hasConst_bvars p _ _))⟩
        · unfold VInductDecl.projRedDefEqs at hProj
          split at hProj
          · cases hProj
          · simp only [hts, hcs, List.mem_map] at hProj
            obtain ⟨i, hi, rfl⟩ := hProj
            have hiLt : i < c.fields.length := List.mem_range.mp hi
            have hTele : ∀ a ∈ decl.params ++ c.fields, a.hasConst p = false := by
              intro a ha; rcases List.mem_append.mp ha with h | h; exact hP a h; exact hF a h
            have hCApp : (VExpr.apps (.const c.name decl.indLvls)
                (VExpr.bvars decl.numParams c.fields.length ++
                  VExpr.bvars c.fields.length 0)).hasConst p = false :=
              hasConst_apps hpC (fun a ha => by
                rcases List.mem_append.mp ha with h | h <;> exact hasConst_bvars p _ _ a h)
            have hPr := hasConst_mkStructProjs_f hpI hpR hF (i + 1) hiLt
              (VExpr.bvars decl.numParams c.fields.length) _ (hasConst_bvars p _ _) hCApp
              (mkStructProj it.name c.fields c.fieldSorts
                (VExpr.bvars decl.numParams c.fields.length) decl.indLvls _ i)
              (by simp only [mkStructProjs, List.mem_append, List.mem_singleton]; exact Or.inr rfl)
            refine ⟨hasConst_lams hTele hPr, hasConst_lams hTele rfl,
              hasConst_foralls hTele ?_⟩
            rw [hasConst_liftN_iff, List.getD, List.getElem?_eq_getElem hiLt, Option.getD_some]
            exact hF _ (List.getElem_mem hiLt)

/-! ## 2. Full 5-Invariant `CanLargeElimSem` Model Preservation -/

private theorem mono_level_val_eq {v1 v2 : Nat → Nat} {ls1 ls2 : List VLevel}
    (hLs : ls1.map (VLevel.eval v1) = ls2.map (VLevel.eval v2)) :
    (fun i => (ls1.getD i .zero).eval v1) = fun i => (ls2.getD i .zero).eval v2 := by
  funext i
  by_cases hi : i < ls1.length
  · have hi2 : i < ls2.length := by
      have hl := congrArg List.length hLs; simp only [List.length_map] at hl; omega
    have hAt := congrArg (fun l => l[i]?) hLs
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2,
      Option.map_some, Option.some.injEq] at hAt
    simp only [List.getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2,
      Option.getD_some, hAt]
  · have hi2 : ¬ i < ls2.length := by
      have hl := congrArg List.length hLs; simp only [List.length_map] at hl; omega
    simp only [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
      List.getElem?_eq_none (Nat.le_of_not_lt hi2), Option.getD_none, VLevel.eval]

private theorem mono_level_list_val_eq {v : Nat → Nat} {ls : List VLevel} {us : List Nat}
    (hLs : ls.map (VLevel.eval v) = us) :
    (fun i => (ls.getD i .zero).eval v) = fun i => us.getD i 0 := by
  funext i
  by_cases hi : i < ls.length
  · have hiU : i < us.length := by
      have hl := congrArg List.length hLs; simp only [List.length_map] at hl; omega
    have hAt := congrArg (fun l => l[i]?) hLs
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hiU,
      Option.map_some, Option.some.injEq] at hAt
    simp only [List.getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hiU,
      Option.getD_some, hAt]
  · have hiU : ¬ i < us.length := by
      have hl := congrArg List.length hLs; simp only [List.length_map] at hl; omega
    simp only [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
      List.getElem?_eq_none (Nat.le_of_not_lt hiU), Option.getD_none, VLevel.eval]

private theorem monoConstTy_eq {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : Spec.VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat} {it : VInductType} {c : VInductCtor}
    {v_m v_d : Nat → Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hwfbSem : v2InductWFBSem InBound bud env decl okInd)
    (hNR : v2NonRecEnvTyped InBound bud env decl okInd)
    (hLE : decl.largeElim = true) (hNo : ¬ decl.CanLargeElim)
    (hts : decl.types = [it]) (hcs : it.ctors = [c])
    (hlen : us.length = decl.uvars) (hok : okInd us) :
    ∀ nm ls1 ls2,
      v2MonoExprRel decl us v_m v_d (.const nm ls1) (.const nm ls2) →
      match ((v2DeclMono decl us).addInduct env).constants nm,
        (decl.addInduct env).constants nm with
      | some ci1, some ci2 =>
        evalExpr H (addInductInterp H M (v2DeclMono decl us)) v_m [] (ci1.type.instL ls1) =
        evalExpr H (addInductInterp H M decl) v_d [] (ci2.type.instL ls2)
      | none, none => True
      | _, _ => False := by
  let dm := v2DeclMono decl us
  let ls := us.map v2LevelOfNat
  let cM : VInductCtor := ⟨c.name, c.fields.map (·.instL ls), c.fieldSorts.map (·.inst ls),
    c.indices.map (·.instL ls)⟩
  let itM : VInductType := ⟨it.name, it.indices.map (·.instL ls), [cM]⟩
  have htsM : dm.types = [itM] := by simp [dm, v2DeclMono, itM, cM, ls, hts, hcs]
  have hnd := hwfbSem.1.2.2.1
  have hndM : dm.allDeclaredNames.Nodup := by rw [v2DeclMono_allDeclaredNames]; exact hnd
  have hfresh := hwfbSem.1.2.2.2.1
  obtain ⟨hLInd, hLCtor, hLRec⟩ := v2AddInduct_single_lookup hnd hts hcs
  obtain ⟨hLIndM, hLCtorM, hLRecM⟩ := v2AddInduct_single_lookup hndM htsM rfl
  obtain ⟨hIndEq, hCtorEq, hRecEq⟩ := v2Decl_allInterp_mono_eq hcl huses hM hwfbSem hNR
    hLE hNo hlen hok
  obtain ⟨hTyI, hTyC, hTyR⟩ := v2Mono_types_rel huses hwfbSem.1 hNR.1 hLE hts hcs hlen
  intro nm ls1 ls2 hrel
  rcases hrel with ⟨_, hcases⟩
  rcases hcases with ⟨hNotIn, hLs⟩ | ⟨hInI, rfl, hLs⟩ | ⟨hInC, rfl, hLs⟩ |
      ⟨hInR, u_m, hL1, hL2⟩
  · have hNotInM : nm ∉ dm.allDeclaredNames := by
      rw [v2DeclMono_allDeclaredNames]; exact hNotIn
    rw [addInduct_lookup_old hNotInM, addInduct_lookup_old hNotIn]
    cases h0 : env.constants nm with
    | none => trivial
    | some ci =>
      dsimp only
      have hAgD : ∀ n vs, (env.constants n).isNone = false →
          (addInductInterp H M decl).val n vs = M.val n vs := fun n vs hn =>
        addInductInterp_old fun hm => by rw [hfresh n hm] at hn; cases hn
      have hAgM : ∀ n vs, (env.constants n).isNone = false →
          (addInductInterp H M dm).val n vs = M.val n vs := fun n vs hn =>
        addInductInterp_old fun hm => by
          rw [v2DeclMono_allDeclaredNames] at hm; rw [hfresh n hm] at hn; cases hn
      rw [evalExpr_instL H _ _ _ _ [], evalExpr_instL H _ _ _ _ [],
        evalExpr_hasConst_false H _ (huses.1 nm ci h0) hAgM [],
        evalExpr_hasConst_false H _ (huses.1 nm ci h0) hAgD [], mono_level_val_eq hLs]
  · simp only [VInductDecl.indNames, hts, List.map_cons, List.map_nil, List.mem_singleton] at hInI
    subst hInI; rw [hLIndM, hLInd]; dsimp only
    rw [evalExpr_instL H _ _ _ _ [], evalExpr_instL H _ _ _ _ []]
    have hV1 : (fun i => (([] : List VLevel).getD i .zero).eval v_m) = fun _ => 0 := by
      funext i; rfl
    rw [hV1, mono_level_list_val_eq hLs]
    exact v2MonoExprRel_eval_eq hIndEq hCtorEq hRecEq hTyI
  · simp only [hts, hcs, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.append_nil, List.mem_singleton] at hInC
    subst hInC; rw [hLCtorM, hLCtor]; dsimp only
    rw [evalExpr_instL H _ _ _ _ [], evalExpr_instL H _ _ _ _ []]
    have hV1 : (fun i => (([] : List VLevel).getD i .zero).eval v_m) = fun _ => 0 := by
      funext i; rfl
    rw [hV1, mono_level_list_val_eq hLs]
    exact v2MonoExprRel_eval_eq hIndEq hCtorEq hRecEq hTyC
  · simp only [hts, List.map_cons, List.map_nil, List.mem_singleton] at hInR
    subst hInR; rw [hLRecM, hLRec]; dsimp only
    rw [evalExpr_instL H _ _ _ _ [], evalExpr_instL H _ _ _ _ [],
      mono_level_list_val_eq hL1, mono_level_list_val_eq hL2]
    exact v2MonoExprRel_eval_eq hIndEq hCtorEq hRecEq (hTyR u_m)

private theorem mono_structDefEq_budget_ok {InBound : Nat → Prop} {bud : VBudget}
    {env : Spec.VEnv} {decl : VInductDecl} {us : List Nat} {it : VInductType} {c : VInductCtor}
    {dfm : VDefEq} (hwfSem : v2InductWFSem env decl)
    (hLE : decl.largeElim = true) (hNo : ¬ decl.CanLargeElim)
    (hts : decl.types = [it]) (hcs : it.ctors = [c])
    (hMem : (v2DeclMono decl us).structEtaDefEq? = some dfm ∨
      dfm ∈ (v2DeclMono decl us).projRedDefEqs) :
    dfm.uvars = 0 ∧
    ((v2DeclMono decl us).addInduct env).defeqs dfm ∧
    (addInductBudget (InBound := InBound) bud (v2DeclMono decl us) (fun ws => ws = [])).okDefEq
      dfm [] := by
  have htsM : (v2DeclMono decl us).types = [⟨it.name, it.indices.map (·.instL
      (us.map v2LevelOfNat)), [⟨c.name, c.fields.map (·.instL (us.map v2LevelOfNat)),
        c.fieldSorts.map (·.inst (us.map v2LevelOfNat)),
        c.indices.map (·.instL (us.map v2LevelOfNat))⟩]⟩] := by simp [v2DeclMono, hts, hcs]
  have hU0 : dfm.uvars = 0 := by
    rcases hMem with hEtaM | hProjM
    · unfold VInductDecl.structEtaDefEq? at hEtaM; split at hEtaM
      · cases hEtaM
      · simp only [v2DeclMono, hts, hcs, List.map_cons, List.map_nil] at hEtaM
        injection hEtaM with hEq; subst hEq; rfl
    · unfold VInductDecl.projRedDefEqs at hProjM; split at hProjM
      · cases hProjM
      · simp only [v2DeclMono, hts, hcs, List.map_cons, List.map_nil, List.mem_map] at hProjM
        obtain ⟨_, _, rfl⟩ := hProjM; rfl
  have hNotIotaM : dfm ∉ (v2DeclMono decl us).iotaDefEqs := fun hm => by
    rw [single_iotaDefEqs htsM rfl, List.mem_singleton] at hm
    rw [hm] at hU0; simp [VInductDecl.mkIotaDefEq, VInductDecl.recUvars, v2DeclMono, hLE] at hU0
  have hKNoneM : (v2DeclMono decl us).kDefEq? = none := by
    simp [VInductDecl.kDefEq?, v2DeclMono, (single_isK_false hwfSem hLE hNo).1]
  refine ⟨hU0, Or.inr ?_, ?_⟩
  · rcases hMem with h | h <;> simp [VInductDecl.allDefEqs, h]
  · rcases hMem with h | h <;> simp [addInductBudget, hNotIotaM, hKNoneM, h]

theorem envModel_addInduct_canLargeElimSem {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : Spec.VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfbSem : v2InductWFBSem InBound bud env decl okInd)
    (hElim : (decl.largeElim = true ↔ decl.CanLargeElim) ∨
      (decl.largeElim = true ∧ v2NonRecEnvTyped InBound bud env decl okInd)) :
    EnvModel H (addInductBudget (InBound := InBound) bud decl okInd)
      (decl.addInduct env) (addInductInterp H M decl) := by
  by_cases hIff : decl.largeElim = true ↔ decl.CanLargeElim
  · exact envModel_addInduct hcl huses hM hsub (v2InductWFBSem_to_inductWFB hwfbSem hIff)
  · have ⟨hLE, hNR⟩ : decl.largeElim = true ∧ v2NonRecEnvTyped InBound bud env decl okInd := by
      rcases hElim with h | h; exact False.elim (hIff h); exact h
    have hNo : ¬ decl.CanLargeElim := fun hC => hIff ⟨fun _ => hC, fun _ => hLE⟩
    obtain ⟨it, c, hts, hcs, _, _⟩ := v2NotCanLargeElim_shape (hwfbSem.1.2.2.2.2.2.2.2.1 hLE) hNo
    obtain ⟨_, hKNone, hUNone⟩ := single_isK_false hwfbSem.1 hLE hNo
    obtain ⟨hIC, hIR, hCR⟩ := v2Single_decl_names_ne hwfbSem.1.2.2.1 hts hcs
    obtain ⟨hLInd, hLCtor, hLRec⟩ := v2AddInduct_single_lookup hwfbSem.1.2.2.1 hts hcs
    obtain ⟨_, hFreshDF⟩ := single_allDefEqs_lam_and_fresh huses hwfbSem.1 hLE hNo hts hcs
    have hfresh := hwfbSem.1.2.2.2.1
    have hAgN : ∀ nm vs, (env.constants nm).isNone = false →
        (addInductInterp H M decl).val nm vs = M.val nm vs := fun nm vs hn =>
      addInductInterp_old fun hm => by rw [hfresh nm hm] at hn; cases hn
    have hIota := single_iotaDefEqs hts hcs
    refine ⟨fun nm ci us hc hlen hok => ?_, fun df us hdf hlen hok => ?_⟩
    · by_cases h1 : nm = it.name
      · subst h1; rw [hLInd] at hc; injection hc with hEq; subst hEq
        have hokI : okInd us := by simpa [addInductBudget, VInductDecl.indNames, hts] using hok
        have hwfbM := v2DeclMono_inductWFB hwfbSem hNR hLE hNo hlen hokI
        have hMm := envModel_addInduct hcl huses hM hsub hwfbM
        obtain ⟨hIndEq, hCtorEq, hRecEq⟩ := v2Decl_allInterp_mono_eq hcl huses hM hwfbSem hNR
          hLE hNo hlen hokI
        obtain ⟨hTyI, _, _⟩ := v2Mono_types_rel huses hwfbSem.1 hNR.1 hLE hts hcs hlen
        have hndM : (v2DeclMono decl us).allDeclaredNames.Nodup := by
          rw [v2DeclMono_allDeclaredNames]; exact hwfbSem.1.2.2.1
        have htsM : (v2DeclMono decl us).types = [⟨it.name, it.indices.map (·.instL
            (us.map v2LevelOfNat)), [⟨c.name, c.fields.map (·.instL (us.map v2LevelOfNat)),
              c.fieldSorts.map (·.inst (us.map v2LevelOfNat)),
              c.indices.map (·.instL (us.map v2LevelOfNat))⟩]⟩] := by simp [v2DeclMono, hts, hcs]
        have hRes := hMm.consts_ok it.name _ [] (v2AddInduct_single_lookup hndM htsM rfl).1 rfl
          (by simp [addInductBudget, VInductDecl.indNames, htsM])
        dsimp only at hRes ⊢
        rw [← v2MonoExprRel_eval_eq (ρ := []) hIndEq hCtorEq hRecEq hTyI,
          ← hIndEq it.name (by simp [VInductDecl.indNames, hts])]; exact hRes
      · by_cases h2 : nm = c.name
        · subst h2; rw [hLCtor] at hc; injection hc with hEq; subst hEq
          have hokI : okInd us := by
            simpa [addInductBudget, VInductDecl.indNames, hts, hcs] using hok
          have hwfbM := v2DeclMono_inductWFB hwfbSem hNR hLE hNo hlen hokI
          have hMm := envModel_addInduct hcl huses hM hsub hwfbM
          obtain ⟨hIndEq, hCtorEq, hRecEq⟩ := v2Decl_allInterp_mono_eq hcl huses hM hwfbSem hNR
            hLE hNo hlen hokI
          obtain ⟨_, hTyC, _⟩ := v2Mono_types_rel huses hwfbSem.1 hNR.1 hLE hts hcs hlen
          have hndM : (v2DeclMono decl us).allDeclaredNames.Nodup := by
            rw [v2DeclMono_allDeclaredNames]; exact hwfbSem.1.2.2.1
          have htsM : (v2DeclMono decl us).types = [⟨it.name, it.indices.map (·.instL
              (us.map v2LevelOfNat)), [⟨c.name, c.fields.map (·.instL (us.map v2LevelOfNat)),
                c.fieldSorts.map (·.inst (us.map v2LevelOfNat)),
                c.indices.map (·.instL (us.map v2LevelOfNat))⟩]⟩] := by
            simp [v2DeclMono, hts, hcs]
          have hRes := hMm.consts_ok c.name _ [] (v2AddInduct_single_lookup hndM htsM rfl).2.1 rfl
            (by simp [addInductBudget, VInductDecl.indNames, htsM])
          dsimp only at hRes ⊢
          rw [← v2MonoExprRel_eval_eq (ρ := []) hIndEq hCtorEq hRecEq hTyC,
            ← hCtorEq c.name (by simp [hts, hcs])]; exact hRes
        · by_cases h3 : nm = it.name.mkRec
          · subst h3; rw [hLRec] at hc; injection hc with hEq; subst hEq
            cases us with
            | nil => simp [VInductDecl.recUvars, hLE] at hlen
            | cons u_m us' =>
              have hlen' : us'.length = decl.uvars := by
                simp [VInductDecl.recUvars, hLE] at hlen; omega
              have hNI : ¬ (decl.indNames.contains it.name.mkRec ||
                  (decl.types.flatMap fun t => t.ctors.map VInductCtor.name).contains
                    it.name.mkRec) = true := by
                simp [VInductDecl.indNames, hts, hcs, Ne.symm hIR, Ne.symm hCR]
              have hokR : okInd us' ∧ InBound u_m := by
                dsimp only [addInductBudget] at hok; rw [ite_eq_right hNI] at hok
                simpa [hts, usIndOfRec, elimUnivOfRec, hLE] using hok
              have hwfbM := v2DeclMono_inductWFB hwfbSem hNR hLE hNo hlen' hokR.1
              have hMm := envModel_addInduct hcl huses hM hsub hwfbM
              obtain ⟨hIndEq, hCtorEq, hRecEq⟩ := v2Decl_allInterp_mono_eq hcl huses hM hwfbSem
                hNR hLE hNo hlen' hokR.1
              obtain ⟨_, _, hTyR⟩ := v2Mono_types_rel huses hwfbSem.1 hNR.1 hLE hts hcs hlen'
              have hndM : (v2DeclMono decl us').allDeclaredNames.Nodup := by
                rw [v2DeclMono_allDeclaredNames]; exact hwfbSem.1.2.2.1
              have htsM : (v2DeclMono decl us').types = [⟨it.name, it.indices.map (·.instL
                  (us'.map v2LevelOfNat)), [⟨c.name, c.fields.map (·.instL (us'.map v2LevelOfNat)),
                    c.fieldSorts.map (·.inst (us'.map v2LevelOfNat)),
                    c.indices.map (·.instL (us'.map v2LevelOfNat))⟩]⟩] := by
                simp [v2DeclMono, hts, hcs]
              have hNI' : ¬ ((v2DeclMono decl us').indNames.contains it.name.mkRec ||
                  ((v2DeclMono decl us').types.flatMap fun t => t.ctors.map
                    VInductCtor.name).contains it.name.mkRec) = true := by
                simp [VInductDecl.indNames, htsM, Ne.symm hIR, Ne.symm hCR]
              have hRes := hMm.consts_ok it.name.mkRec _ [u_m]
                (v2AddInduct_single_lookup hndM htsM rfl).2.2
                (by simp [VInductDecl.recUvars, v2DeclMono, hLE])
                (by
                  dsimp only [addInductBudget]; rw [ite_eq_right hNI', htsM]
                  simp [usIndOfRec, elimUnivOfRec, v2DeclMono, hLE, hokR.2])
              dsimp only at hRes ⊢
              rw [← v2MonoExprRel_eval_eq (ρ := []) hIndEq hCtorEq hRecEq (hTyR u_m),
                ← hRecEq it.name.mkRec (by simp [hts]) u_m]; exact hRes
          · have hNotIn : nm ∉ decl.allDeclaredNames := by
              rw [addInduct_single_allDeclaredNames hts hcs]; simp [h1, h2, h3]
            rw [addInduct_lookup_old hNotIn] at hc
            have hokO : bud.okConst nm us := by
              have h1' : ¬ (decl.indNames.contains nm ||
                  (decl.types.flatMap fun t => t.ctors.map VInductCtor.name).contains nm) =
                    true := by simp [VInductDecl.indNames, hts, hcs, h1, h2]
              have h2' : ¬ (decl.types.map fun t => t.name.mkRec).contains nm = true := by
                simp [hts, h3]
              dsimp only [addInductBudget] at hok
              rw [ite_eq_right h1', ite_eq_right h2'] at hok; exact hok
            dsimp only
            rw [addInductInterp_old hNotIn, evalExpr_hasConst_false H _ (huses.1 nm ci hc) hAgN []]
            exact hM.consts_ok nm ci us hc hlen hokO
    · rcases hdf with hdfOld | hdfNew
      · rw [single_addInduct_prefix_defeqs hts hcs] at hdfOld
        have hnf := hFreshDF df hdfOld
        simp only [VInductDecl.allDefEqs, List.mem_append, not_or] at hnf
        have hokO : bud.okDefEq df us := by
          dsimp only [addInductBudget] at hok
          rw [ite_eq_right (by rintro (h | h); exact hnf.1.1.1.1 h; exact hnf.1.1.1.2 h),
            ite_eq_right (by
              rintro (h | h | h); exact hnf.1.1.2 h; exact hnf.1.2 h; exact hnf.2 h)] at hok
          exact hok
        have hu := huses.2 df hdfOld
        dsimp only
        rw [evalExpr_hasConst_false H _ hu.1 hAgN [], evalExpr_hasConst_false H _ hu.2.1 hAgN [],
          evalExpr_hasConst_false H _ hu.2.2 hAgN []]
        exact hM.defeqs_ok df us hdfOld hlen hokO
      · simp only [VInductDecl.allDefEqs, hIota, hKNone, hUNone, Option.toList_none,
          List.append_nil, List.mem_append, List.mem_singleton, Option.mem_toList] at hdfNew
        rcases hdfNew with ((rfl | hEta) | hProj)
        · cases us with
          | nil => simp [VInductDecl.mkIotaDefEq, VInductDecl.recUvars, hLE] at hlen
          | cons u_m us' =>
            have hlen' : us'.length = decl.uvars := by
              simp [VInductDecl.mkIotaDefEq, VInductDecl.recUvars, hLE] at hlen; omega
            have hokR : okInd us' ∧ InBound u_m := by
              simpa [addInductBudget, hIota, usIndOfRec, elimUnivOfRec, hLE] using hok
            have hwfbM := v2DeclMono_inductWFB hwfbSem hNR hLE hNo hlen' hokR.1
            have hMm := envModel_addInduct hcl huses hM hsub hwfbM
            obtain ⟨hIndEq, hCtorEq, hRecEq⟩ := v2Decl_allInterp_mono_eq hcl huses hM hwfbSem hNR
              hLE hNo hlen' hokR.1
            obtain ⟨hL, hR, hT⟩ := v2Mono_iota_rel u_m huses hwfbSem.1 hNR.1 hLE hts hcs hlen'
            let ls := us'.map v2LevelOfNat
            let cM : VInductCtor := ⟨c.name, c.fields.map (·.instL ls),
              c.fieldSorts.map (·.inst ls), c.indices.map (·.instL ls)⟩
            let itM : VInductType := ⟨it.name, it.indices.map (·.instL ls), [cM]⟩
            have htsM : (v2DeclMono decl us').types = [itM] := by
              simp [v2DeclMono, itM, cM, ls, hts, hcs]
            have hIotaM := single_iotaDefEqs htsM rfl
            have hRes := hMm.defeqs_ok ((v2DeclMono decl us').mkIotaDefEq 0 0 itM cM) [u_m]
              (Or.inr (by simp [VInductDecl.allDefEqs, hIotaM]))
              (by simp [VInductDecl.mkIotaDefEq, VInductDecl.recUvars, v2DeclMono, hLE])
              (by
                dsimp only [addInductBudget]; rw [hIotaM]
                simp [usIndOfRec, elimUnivOfRec, v2DeclMono, hLE, hokR.2])
            dsimp only at hRes ⊢
            rw [← v2MonoExprRel_eval_eq (ρ := []) hIndEq hCtorEq hRecEq hL,
              ← v2MonoExprRel_eval_eq (ρ := []) hIndEq hCtorEq hRecEq hR,
              ← v2MonoExprRel_eval_eq (ρ := []) hIndEq hCtorEq hRecEq hT]
            exact hRes
        · have hUeq : df.uvars = decl.uvars := by
            unfold VInductDecl.structEtaDefEq? at hEta; split at hEta
            · cases hEta
            · simp only [hts, hcs] at hEta; injection hEta with hEq; subst hEq; rfl
          have hNotIota : df ∉ decl.iotaDefEqs := fun hm => by
            rw [hIota, List.mem_singleton] at hm; rw [hm] at hUeq
            simp [VInductDecl.mkIotaDefEq, VInductDecl.recUvars, hLE] at hUeq
          have hokI : okInd us := by simpa [addInductBudget, hNotIota, hKNone, hEta] using hok
          have hlen' : us.length = decl.uvars := hUeq ▸ hlen
          have hwfbM := v2DeclMono_inductWFB hwfbSem hNR hLE hNo hlen' hokI
          have hMm := envModel_addInduct hcl huses hM hsub hwfbM
          obtain ⟨hIndEq, hCtorEq, hRecEq⟩ := v2Decl_allInterp_mono_eq hcl huses hM hwfbSem hNR
            hLE hNo hlen' hokI
          obtain ⟨dfm, hEtaM, hL, hR, hT⟩ :=
            (v2Mono_struct_defeqs_rel huses hwfbSem.1 hNR.1 hts hcs hlen').1 df hEta
          obtain ⟨hU0, hDefM, hOkM⟩ := mono_structDefEq_budget_ok (InBound := InBound) (bud := bud)
            hwfbSem.1 hLE hNo hts hcs (Or.inl hEtaM)
          have hRes := hMm.defeqs_ok dfm [] hDefM (by simp [hU0]) hOkM
          dsimp only at hRes ⊢
          rw [← v2MonoExprRel_eval_eq (ρ := []) hIndEq hCtorEq hRecEq hL,
            ← v2MonoExprRel_eval_eq (ρ := []) hIndEq hCtorEq hRecEq hR,
            ← v2MonoExprRel_eval_eq (ρ := []) hIndEq hCtorEq hRecEq hT]
          exact hRes
        · have hUeq : df.uvars = decl.uvars := by
            unfold VInductDecl.projRedDefEqs at hProj; split at hProj
            · cases hProj
            · simp only [hts, hcs, List.mem_map] at hProj; obtain ⟨_, _, rfl⟩ := hProj; rfl
          have hNotIota : df ∉ decl.iotaDefEqs := fun hm => by
            rw [hIota, List.mem_singleton] at hm; rw [hm] at hUeq
            simp [VInductDecl.mkIotaDefEq, VInductDecl.recUvars, hLE] at hUeq
          have hokI : okInd us := by simpa [addInductBudget, hNotIota, hKNone, hProj] using hok
          have hlen' : us.length = decl.uvars := hUeq ▸ hlen
          have hwfbM := v2DeclMono_inductWFB hwfbSem hNR hLE hNo hlen' hokI
          have hMm := envModel_addInduct hcl huses hM hsub hwfbM
          obtain ⟨hIndEq, hCtorEq, hRecEq⟩ := v2Decl_allInterp_mono_eq hcl huses hM hwfbSem hNR
            hLE hNo hlen' hokI
          obtain ⟨dfm, hProjM, hL, hR, hT⟩ :=
            (v2Mono_struct_defeqs_rel huses hwfbSem.1 hNR.1 hts hcs hlen').2 df hProj
          obtain ⟨hU0, hDefM, hOkM⟩ := mono_structDefEq_budget_ok (InBound := InBound) (bud := bud)
            hwfbSem.1 hLE hNo hts hcs (Or.inr hProjM)
          have hRes := hMm.defeqs_ok dfm [] hDefM (by simp [hU0]) hOkM
          dsimp only at hRes ⊢
          rw [← v2MonoExprRel_eval_eq (ρ := []) hIndEq hCtorEq hRecEq hL,
            ← v2MonoExprRel_eval_eq (ρ := []) hIndEq hCtorEq hRecEq hR,
            ← v2MonoExprRel_eval_eq (ρ := []) hIndEq hCtorEq hRecEq hT]
          exact hRes

theorem defEqSubtermOk_addInduct_canLargeElimSem {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : Spec.VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop}
    (huses : EnvUsesOnlyDeclared env) (hwfbSem : v2InductWFBSem InBound bud env decl okInd)
    (hElim : (decl.largeElim = true ↔ decl.CanLargeElim) ∨ decl.largeElim = true)
    (hsub : DefEqSubtermOk H bud env M) :
    DefEqSubtermOk H (addInductBudget (InBound := InBound) bud decl okInd)
      (decl.addInduct env) (addInductInterp H M decl) := by
  by_cases hIff : decl.largeElim = true ↔ decl.CanLargeElim
  · exact defEqSubtermOk_addInduct huses (v2InductWFBSem_to_inductWFB hwfbSem hIff).wf hsub
  · have hLE : decl.largeElim = true := by
      rcases hElim with h | h; exact False.elim (hIff h); exact h
    have hNo : ¬ decl.CanLargeElim := fun hC => hIff ⟨fun _ => hC, fun _ => hLE⟩
    obtain ⟨it, c, hts, hcs, _, _⟩ := v2NotCanLargeElim_shape (hwfbSem.1.2.2.2.2.2.2.2.1 hLE) hNo
    obtain ⟨hLam, hFreshDF⟩ := single_allDefEqs_lam_and_fresh huses hwfbSem.1 hLE hNo hts hcs
    have hle := addInduct_single_le hwfbSem.1.2.2.2.1 hts hcs
    have hAgN : ∀ nm vs, (env.constants nm).isNone = false →
        (addInductInterp H M decl).val nm vs = M.val nm vs := fun nm vs hn =>
      addInductInterp_old fun hm => by rw [hwfbSem.1.2.2.2.1 nm hm] at hn; cases hn
    have hleC : ∀ nm, (env.constants nm).isSome = true →
        (decl.addInduct env).constants nm = env.constants nm := fun nm hc => by
      cases h0 : env.constants nm with
      | none => simp [h0] at hc
      | some ci => exact hle.1 nm ci h0
    have hAgS : ∀ nm vs, (env.constants nm).isSome = true →
        (addInductInterp H M decl).val nm vs = M.val nm vs := fun nm vs hc => by
      cases h0 : env.constants nm with
      | none => simp [h0] at hc
      | some _ => exact hAgN nm vs (by simp [h0])
    intro df us hdf hlen hok
    rcases hdf with hdfOld | hdfNew
    · rw [single_addInduct_prefix_defeqs hts hcs] at hdfOld
      have hnf := hFreshDF df hdfOld
      simp only [VInductDecl.allDefEqs, List.mem_append, not_or] at hnf
      have hokO : bud.okDefEq df us := by
        dsimp only [addInductBudget] at hok
        rw [ite_eq_right (by rintro (h | h); exact hnf.1.1.1.1 h; exact hnf.1.1.1.2 h),
          ite_eq_right (by
            rintro (h | h | h); exact hnf.1.1.2 h; exact hnf.1.2 h; exact hnf.2 h)] at hok
        exact hok
      obtain ⟨hL, hR⟩ := hsub df us hdfOld hlen hokO
      have hu := huses.2 df hdfOld
      dsimp only; rw [evalExpr_hasConst_false H _ hu.2.2 hAgN []]
      exact ⟨semTyped_congr_env_const hleC hAgS huses hu.1 hL,
        semTyped_congr_env_const hleC hAgS huses hu.2.1 hR⟩
    · obtain ⟨⟨A1, b1, hL⟩, ⟨A2, b2, hR⟩⟩ := hLam df hdfNew
      rw [hL, hR]; exact ⟨trivial, trivial⟩

theorem hasAllStdHooks_addInduct_canLargeElimSem {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {env : Spec.VEnv} {M : ConstInterp H} {decl : VInductDecl}
    (hhooks : HasAllStdHooks H env M) (hstd : RespectsStdHooks (.induct decl)) :
    HasAllStdHooks H (decl.addInduct env) (addInductInterp H M decl) := by
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
  · by_cases hmem : vNameEq ∈ decl.allDeclaredNames
    · have heq := hstd.1 hmem; cases heq; exact addInductInterp_hasCanonicalEq M
    · rw [addInduct_lookup_old hmem] at hc; obtain ⟨heq, heq0⟩ := hhooks.1 hc
      exact ⟨fun u hU S a b hS ha hb => by
          rw [addInductInterp_old hmem]; exact heq u hU S a b hS ha hb,
        by rw [addInductInterp_old hmem]; exact heq0⟩
  · by_cases hmem : vNameIff ∈ decl.allDeclaredNames
    · have heq := hstd.2.1 hmem; cases heq; exact addInductInterp_hasCanonicalIff M
    · rw [addInduct_lookup_old hmem] at hc
      intro a b ha hb; rw [addInductInterp_old hmem]; exact hhooks.2.1 hc a b ha hb
  · by_cases hmem : vNameNonempty ∈ decl.allDeclaredNames
    · have heq := hstd.2.2.1 hmem; cases heq; exact addInductInterp_hasCanonicalNonempty M
    · rw [addInduct_lookup_old hmem] at hc
      intro u hU S hS; rw [addInductInterp_old hmem]; exact hhooks.2.2.1 hc u hU S hS
  · have hnotQ : vNameQuot ∉ decl.allDeclaredNames := fun h => by
      have h0 := hstd.2.2.2.1 h; cases h0
    have hnotQMk : vNameQuotMk ∉ decl.allDeclaredNames := fun h => by
      have h0 := hstd.2.2.2.2.1 h; cases h0
    rw [addInduct_lookup_old hnotQ] at hc; obtain ⟨hq1, hq2⟩ := hhooks.2.2.2.1 hc
    exact ⟨fun u hU S r hS hr => by rw [addInductInterp_old hnotQ]; exact hq1 u hU S r hS hr,
      fun u hU S r a hS hr ha => by
        rw [addInductInterp_old hnotQMk]; exact hq2 u hU S r a hS hr ha⟩
  · by_cases hmem : stdFalseName ∈ decl.allDeclaredNames
    · have heq := hstd.2.2.2.2.2 hmem; cases heq; exact addInductInterp_hasCanonicalFalse M
    · rw [addInduct_lookup_old hmem] at hc
      dsimp only [HasCanonicalFalse]; rw [addInductInterp_old hmem]; exact hhooks.2.2.2.2 hc

theorem defEqSemHasType_addInduct_canLargeElimSem {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : Spec.VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M) (hDef : DefEqSemHasType H bud env M)
    (hwfbSem : v2InductWFBSem InBound bud env decl okInd)
    (hElim : (decl.largeElim = true ↔ decl.CanLargeElim) ∨
      (decl.largeElim = true ∧ v2NonRecEnvTyped InBound bud env decl okInd)) :
    DefEqSemHasType H (addInductBudget (InBound := InBound) bud decl okInd)
      (decl.addInduct env) (addInductInterp H M decl) := by
  by_cases hIff : decl.largeElim = true ↔ decl.CanLargeElim
  · exact defEqSemHasType_addInduct hcl huses hM hsub hDef
      (v2InductWFBSem_to_inductWFB hwfbSem hIff)
  · have ⟨hLE, hNR⟩ : decl.largeElim = true ∧ v2NonRecEnvTyped InBound bud env decl okInd := by
      rcases hElim with h | h; exact False.elim (hIff h); exact h
    have hNo : ¬ decl.CanLargeElim := fun hC => hIff ⟨fun _ => hC, fun _ => hLE⟩
    obtain ⟨it, c, hts, hcs, _, _⟩ := v2NotCanLargeElim_shape (hwfbSem.1.2.2.2.2.2.2.2.1 hLE) hNo
    obtain ⟨_, hKNone, hUNone⟩ := single_isK_false hwfbSem.1 hLE hNo
    obtain ⟨_, hFreshDF⟩ := single_allDefEqs_lam_and_fresh huses hwfbSem.1 hLE hNo hts hcs
    have hle := addInduct_single_le hwfbSem.1.2.2.2.1 hts hcs
    have hAgN : ∀ nm vs, (env.constants nm).isNone = false →
        (addInductInterp H M decl).val nm vs = M.val nm vs := fun nm vs hn =>
      addInductInterp_old fun hm => by rw [hwfbSem.1.2.2.2.1 nm hm] at hn; cases hn
    have hleC : ∀ nm, (env.constants nm).isSome = true →
        (decl.addInduct env).constants nm = env.constants nm := fun nm hc => by
      cases h0 : env.constants nm with
      | none => simp [h0] at hc
      | some ci => exact hle.1 nm ci h0
    have hAgS : ∀ nm vs, (env.constants nm).isSome = true →
        (addInductInterp H M decl).val nm vs = M.val nm vs := fun nm vs hc => by
      cases h0 : env.constants nm with
      | none => simp [h0] at hc
      | some _ => exact hAgN nm vs (by simp [h0])
    have hIota := single_iotaDefEqs hts hcs
    intro df us hdf hlen hok
    rcases hdf with hdfOld | hdfNew
    · rw [single_addInduct_prefix_defeqs hts hcs] at hdfOld
      have hnf := hFreshDF df hdfOld
      simp only [VInductDecl.allDefEqs, List.mem_append, not_or] at hnf
      have hokO : bud.okDefEq df us := by
        dsimp only [addInductBudget] at hok
        rw [ite_eq_right (by rintro (h | h); exact hnf.1.1.1.1 h; exact hnf.1.1.1.2 h),
          ite_eq_right (by
            rintro (h | h | h); exact hnf.1.1.2 h; exact hnf.1.2 h; exact hnf.2 h)] at hok
        exact hok
      obtain ⟨hsL, hsR⟩ := hDef df us hdfOld hlen hokO
      have hu := huses.2 df hdfOld
      dsimp only; rw [evalExpr_hasConst_false H _ hu.2.2 hAgN []]
      exact ⟨semHasType_congr_env hleC hAgS huses hu.1 hsL,
        semHasType_congr_env hleC hAgS huses hu.2.1 hsR⟩
    · simp only [VInductDecl.allDefEqs, hIota, hKNone, hUNone, Option.toList_none,
        List.append_nil, List.mem_append, List.mem_singleton, Option.mem_toList] at hdfNew
      rcases hdfNew with ((rfl | hEta) | hProj)
      · cases us with
        | nil => simp [VInductDecl.mkIotaDefEq, VInductDecl.recUvars, hLE] at hlen
        | cons u_m us' =>
          have hlen' : us'.length = decl.uvars := by
            simp [VInductDecl.mkIotaDefEq, VInductDecl.recUvars, hLE] at hlen; omega
          have hokR : okInd us' ∧ InBound u_m := by
            simpa [addInductBudget, hIota, usIndOfRec, elimUnivOfRec, hLE] using hok
          have hwfbM := v2DeclMono_inductWFB hwfbSem hNR hLE hNo hlen' hokR.1
          have hDefm := defEqSemHasType_addInduct hcl huses hM hsub hDef hwfbM
          obtain ⟨hIndEq, hCtorEq, hRecEq⟩ := v2Decl_allInterp_mono_eq hcl huses hM hwfbSem hNR
            hLE hNo hlen' hokR.1
          have hCT := monoConstTy_eq (v_m := fun i => ([u_m] : List Nat).getD i 0)
            (v_d := fun i => (u_m :: us').getD i 0)
            hcl huses hM hwfbSem hNR hLE hNo hts hcs hlen' hokR.1
          obtain ⟨hL, hR, hT⟩ := v2Mono_iota_rel u_m huses hwfbSem.1 hNR.1 hLE hts hcs hlen'
          let ls := us'.map v2LevelOfNat
          let cM : VInductCtor := ⟨c.name, c.fields.map (·.instL ls),
            c.fieldSorts.map (·.inst ls), c.indices.map (·.instL ls)⟩
          let itM : VInductType := ⟨it.name, it.indices.map (·.instL ls), [cM]⟩
          have htsM : (v2DeclMono decl us').types = [itM] := by
            simp [v2DeclMono, itM, cM, ls, hts, hcs]
          have hIotaM := single_iotaDefEqs htsM rfl
          obtain ⟨hSL, hSR⟩ := hDefm ((v2DeclMono decl us').mkIotaDefEq 0 0 itM cM) [u_m]
            (Or.inr (by simp [VInductDecl.allDefEqs, hIotaM]))
            (by simp [VInductDecl.mkIotaDefEq, VInductDecl.recUvars, v2DeclMono, hLE])
            (by
              dsimp only [addInductBudget]; rw [hIotaM]
              simp [usIndOfRec, elimUnivOfRec, v2DeclMono, hLE, hokR.2])
          dsimp only at hSL hSR ⊢
          rw [← v2MonoExprRel_eval_eq (ρ := []) hIndEq hCtorEq hRecEq hT]
          exact ⟨v2MonoExprRel_semHasType hIndEq hCtorEq hRecEq hCT hL hSL,
            v2MonoExprRel_semHasType hIndEq hCtorEq hRecEq hCT hR hSR⟩
      · have hUeq : df.uvars = decl.uvars := by
          unfold VInductDecl.structEtaDefEq? at hEta; split at hEta
          · cases hEta
          · simp only [hts, hcs] at hEta; injection hEta with hEq; subst hEq; rfl
        have hNotIota : df ∉ decl.iotaDefEqs := fun hm => by
          rw [hIota, List.mem_singleton] at hm; rw [hm] at hUeq
          simp [VInductDecl.mkIotaDefEq, VInductDecl.recUvars, hLE] at hUeq
        have hokI : okInd us := by simpa [addInductBudget, hNotIota, hKNone, hEta] using hok
        have hlen' : us.length = decl.uvars := hUeq ▸ hlen
        have hwfbM := v2DeclMono_inductWFB hwfbSem hNR hLE hNo hlen' hokI
        have hDefm := defEqSemHasType_addInduct hcl huses hM hsub hDef hwfbM
        obtain ⟨hIndEq, hCtorEq, hRecEq⟩ := v2Decl_allInterp_mono_eq hcl huses hM hwfbSem hNR
          hLE hNo hlen' hokI
        have hCT := monoConstTy_eq (v_m := fun _ => 0) (v_d := fun i => us.getD i 0)
          hcl huses hM hwfbSem hNR hLE hNo hts hcs hlen' hokI
        obtain ⟨dfm, hEtaM, hL, hR, hT⟩ :=
          (v2Mono_struct_defeqs_rel huses hwfbSem.1 hNR.1 hts hcs hlen').1 df hEta
        obtain ⟨hU0, hDefM, hOkM⟩ := mono_structDefEq_budget_ok (InBound := InBound) (bud := bud)
          hwfbSem.1 hLE hNo hts hcs (Or.inl hEtaM)
        obtain ⟨hSL, hSR⟩ := hDefm dfm [] hDefM (by simp [hU0]) hOkM
        dsimp only at hSL hSR ⊢
        rw [← v2MonoExprRel_eval_eq (ρ := []) hIndEq hCtorEq hRecEq hT]
        exact ⟨v2MonoExprRel_semHasType hIndEq hCtorEq hRecEq hCT hL hSL,
          v2MonoExprRel_semHasType hIndEq hCtorEq hRecEq hCT hR hSR⟩
      · have hUeq : df.uvars = decl.uvars := by
          unfold VInductDecl.projRedDefEqs at hProj; split at hProj
          · cases hProj
          · simp only [hts, hcs, List.mem_map] at hProj; obtain ⟨_, _, rfl⟩ := hProj; rfl
        have hNotIota : df ∉ decl.iotaDefEqs := fun hm => by
          rw [hIota, List.mem_singleton] at hm; rw [hm] at hUeq
          simp [VInductDecl.mkIotaDefEq, VInductDecl.recUvars, hLE] at hUeq
        have hokI : okInd us := by simpa [addInductBudget, hNotIota, hKNone, hProj] using hok
        have hlen' : us.length = decl.uvars := hUeq ▸ hlen
        have hwfbM := v2DeclMono_inductWFB hwfbSem hNR hLE hNo hlen' hokI
        have hDefm := defEqSemHasType_addInduct hcl huses hM hsub hDef hwfbM
        obtain ⟨hIndEq, hCtorEq, hRecEq⟩ := v2Decl_allInterp_mono_eq hcl huses hM hwfbSem hNR
          hLE hNo hlen' hokI
        have hCT := monoConstTy_eq (v_m := fun _ => 0) (v_d := fun i => us.getD i 0)
          hcl huses hM hwfbSem hNR hLE hNo hts hcs hlen' hokI
        obtain ⟨dfm, hProjM, hL, hR, hT⟩ :=
          (v2Mono_struct_defeqs_rel huses hwfbSem.1 hNR.1 hts hcs hlen').2 df hProj
        obtain ⟨hU0, hDefM, hOkM⟩ := mono_structDefEq_budget_ok (InBound := InBound) (bud := bud)
          hwfbSem.1 hLE hNo hts hcs (Or.inr hProjM)
        obtain ⟨hSL, hSR⟩ := hDefm dfm [] hDefM (by simp [hU0]) hOkM
        dsimp only at hSL hSR ⊢
        rw [← v2MonoExprRel_eval_eq (ρ := []) hIndEq hCtorEq hRecEq hT]
        exact ⟨v2MonoExprRel_semHasType hIndEq hCtorEq hRecEq hCT hL hSL,
          v2MonoExprRel_semHasType hIndEq hCtorEq hRecEq hCT hR hSR⟩

private theorem monoExprRel_foralls_inv {decl : VInductDecl} {us : List Nat} {v_m v_d : Nat → Nat} :
    ∀ {ts1 ts2 : List VExpr} {r1 r2 : VExpr}, ts1.length = ts2.length →
      v2MonoExprRel decl us v_m v_d (VExpr.foralls ts1 r1) (VExpr.foralls ts2 r2) →
      (∀ (k : Nat) (h1 : k < ts1.length) (h2 : k < ts2.length),
        v2MonoExprRel decl us v_m v_d (ts1[k]'h1) (ts2[k]'h2)) ∧
      v2MonoExprRel decl us v_m v_d r1 r2
  | [], [], _, _, _, h => ⟨fun _ h1 => False.elim (Nat.not_lt_zero _ h1), h⟩
  | _ :: _, _ :: _, _, _, hlen, ⟨hA, hB⟩ => by
    have ⟨hRest, hR⟩ := monoExprRel_foralls_inv (Nat.succ.inj hlen) hB
    refine ⟨fun k h1 h2 => ?_, hR⟩
    cases k with
    | zero => exact hA
    | succ j => exact hRest j (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

private theorem monoExprRel_teleMem_iff {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {decl : VInductDecl} {us : List Nat} {v_m v_d : Nat → Nat}
    (hInd : ∀ nm ∈ decl.indNames,
      (addInductInterp H M (v2DeclMono decl us)).val nm [] = (addInductInterp H M decl).val nm us)
    (hCtor : ∀ nm ∈ (decl.types.flatMap fun it => it.ctors.map VInductCtor.name),
      (addInductInterp H M (v2DeclMono decl us)).val nm [] = (addInductInterp H M decl).val nm us)
    (hRec : ∀ nm ∈ (decl.types.map fun it => it.name.mkRec), ∀ u_m,
      (addInductInterp H M (v2DeclMono decl us)).val nm [u_m] =
      (addInductInterp H M decl).val nm (u_m :: us)) :
    ∀ {ts1 ts2 : List VExpr} {ρ xs : List H.Val}, ts1.length = ts2.length →
      (∀ (k : Nat) (h1 : k < ts1.length) (h2 : k < ts2.length),
        v2MonoExprRel decl us v_m v_d (ts1[k]'h1) (ts2[k]'h2)) →
      (TeleMem H (addInductInterp H M (v2DeclMono decl us)) v_m ρ ts1 xs ↔
        TeleMem H (addInductInterp H M decl) v_d ρ ts2 xs)
  | [], [], _, xs, _, _ => by
    cases xs with
    | nil => exact ⟨fun _ => .nil, fun _ => .nil⟩
    | cons _ _ => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | _ :: _, _ :: _, ρ, xs, hlen, hrel => by
    cases xs with
    | nil => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    | cons x xs =>
      have hT0 := v2MonoExprRel_eval_eq (ρ := ρ) hInd hCtor hRec (hrel 0 (by simp) (by simp))
      have hRest := monoExprRel_teleMem_iff hInd hCtor hRec (ρ := x :: ρ) (xs := xs)
        (Nat.succ.inj hlen) (fun k h1 h2 =>
          hrel (k + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
      constructor
      · intro h; cases h with | cons hx hxs => exact .cons (hT0 ▸ hx) (hRest.mp hxs)
      · intro h; cases h with | cons hx hxs => exact .cons (hT0.symm ▸ hx) (hRest.mpr hxs)

private theorem monoExprRel_foralls_of_parts {decl : VInductDecl} {us : List Nat}
    {v_m v_d : Nat → Nat} :
    ∀ {ts1 ts2 : List VExpr} {r1 r2 : VExpr}, ts1.length = ts2.length →
      (∀ (k : Nat) (h1 : k < ts1.length) (h2 : k < ts2.length),
        v2MonoExprRel decl us v_m v_d (ts1[k]'h1) (ts2[k]'h2)) →
      v2MonoExprRel decl us v_m v_d r1 r2 →
      v2MonoExprRel decl us v_m v_d (VExpr.foralls ts1 r1) (VExpr.foralls ts2 r2)
  | [], [], _, _, _, _, hr => hr
  | _ :: _, _ :: _, _, _, hlen, hts, hr =>
    ⟨hts 0 (by simp) (by simp), monoExprRel_foralls_of_parts (Nat.succ.inj hlen)
      (fun k h1 h2 => hts (k + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)) hr⟩

private theorem mono_declOneCtorField {decl : VInductDecl} {us : List Nat}
    {it : VInductType} {c : VInductCtor} {curIdx : Nat}
    (hNR : decl.isRec = false) (hts : decl.types = [it]) (hcs : it.ctors = [c])
    (hlt : curIdx < c.fields.length)
    (hNoOcc : decl.hasIndOcc (c.fields[curIdx]'hlt) = false)
    (hFZero : ∀ v : Nat → Nat, decl.level.eval v = 0 →
      decl.largeElim = false ∨ (c.fieldSorts.getD curIdx .zero).eval v = 0) :
    DeclOneCtorField (.induct (v2DeclMono decl us)) it.name decl.numParams it.indices.length
      c.fields.length (decl.recFieldsOf c).length curIdx := by
  let ls := us.map v2LevelOfNat
  let cM : VInductCtor := ⟨c.name, c.fields.map (·.instL ls),
    c.fieldSorts.map (·.inst ls), c.indices.map (·.instL ls)⟩
  let itM : VInductType := ⟨it.name, it.indices.map (·.instL ls), [cM]⟩
  have htsM : (v2DeclMono decl us).types = [itM] := by simp [v2DeclMono, itM, cM, ls, hts, hcs]
  have hrfM := (nonRec_fields_noOcc (v2DeclMono_isRec_false us hNR)
    (by rw [htsM]; exact List.mem_cons_self) List.mem_cons_self).2
  have hrfD := (nonRec_fields_noOcc hNR (by rw [hts]; exact List.mem_cons_self)
    (by rw [hcs]; exact List.mem_cons_self)).2
  refine ⟨itM, cM, htsM, rfl, rfl, by simp [v2DeclMono, VInductDecl.numParams],
    by simp [itM], by simp [cM], by rw [hrfM, hrfD], by simpa [cM] using hlt, ?_, ?_⟩
  · simp only [cM, List.getElem_map]; rw [v2DeclMono_hasIndOcc]; exact hNoOcc
  · by_cases h0 : decl.level.eval (fun i => us.getD i 0) = 0
    · rcases hFZero (fun i => us.getD i 0) h0 with hLEf | hF0
      · exact Or.inr (Or.inl hLEf)
      · refine Or.inr (Or.inr fun w => ?_)
        by_cases hiS : curIdx < c.fieldSorts.length
        · simp only [cM, ls, List.getD, List.getElem?_map, List.getElem?_eq_getElem hiS,
            Option.map_some, Option.getD_some, v2Level_inst_ofNat_eval]
          simpa only [List.getD, List.getElem?_eq_getElem hiS, Option.getD_some] using hF0
        · simp [cM, List.getD, List.getElem?_map, List.getElem?_eq_none (Nat.le_of_not_lt hiS),
            VLevel.eval]
    · refine Or.inl fun w => ?_
      simp only [v2DeclMono, v2Level_inst_ofNat_eval]; omega

theorem oneCtorProjSem_addInduct_canLargeElimSem {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : Spec.VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfbSem : v2InductWFBSem InBound bud env decl okInd)
    (hElim : (decl.largeElim = true ↔ decl.CanLargeElim) ∨
      (decl.largeElim = true ∧ v2NonRecEnvTyped InBound bud env decl okInd))
    (h1c : OneCtorProjSem H bud env M oc)
    (hdom : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx →
      (env.constants I).isSome = true ∧ (env.constants I.mkRec).isSome = true) :
    OneCtorProjSem H (addInductBudget (InBound := InBound) bud decl okInd)
      (decl.addInduct env) (addInductInterp H M decl)
      (fun I np ni nf nrecs curIdx =>
        oc I np ni nf nrecs curIdx ∨
        DeclOneCtorField (.induct decl) I np ni nf nrecs curIdx ∨
        (¬ decl.CanLargeElim ∧ v2DeclOneCtorFieldSem decl I np ni nf nrecs curIdx)) :=
  fun {I np ni nf nrecs curIdx} hOc => by
  by_cases hIff : decl.largeElim = true ↔ decl.CanLargeElim
  · have h1cNew : OneCtorProjSem H (addInductBudget (InBound := InBound) bud decl okInd)
        (decl.addInduct env) (addInductInterp H M decl)
        (fun I np ni nf nrecs curIdx =>
          oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct decl) I np ni nf nrecs curIdx) :=
      oneCtorProjSem_addInduct hcl huses hM hsub
        (v2InductWFBSem_to_inductWFB hwfbSem hIff) h1c hdom
    rcases hOc with hOld | hDecl1c | ⟨hNo, hSem⟩
    · exact h1cNew (Or.inl hOld)
    · exact h1cNew (Or.inr hDecl1c)
    · have hLEf : decl.largeElim = false := by
        cases hle : decl.largeElim with
        | false => rfl | true => exact False.elim (hNo (hIff.mp hle))
      rcases hSem with ⟨it, c, hts, hcs, hI, hnp, hni, hnf, hnrecs, hlt, hNoOcc, _⟩
      exact h1cNew (Or.inr ⟨it, c, hts, hcs, hI, hnp, hni, hnf, hnrecs, hlt, hNoOcc,
        Or.inr (Or.inl hLEf)⟩)
  · have ⟨hLE, hNR⟩ : decl.largeElim = true ∧ v2NonRecEnvTyped InBound bud env decl okInd := by
      rcases hElim with h | h; exact False.elim (hIff h); exact h
    have hNo : ¬ decl.CanLargeElim := fun hC => hIff ⟨fun _ => hC, fun _ => hLE⟩
    obtain ⟨it, c, hts, hcs, _, _⟩ := v2NotCanLargeElim_shape (hwfbSem.1.2.2.2.2.2.2.2.1 hLE) hNo
    obtain ⟨hIC, hIR, hCR⟩ := v2Single_decl_names_ne hwfbSem.1.2.2.1 hts hcs
    obtain ⟨hLInd, _, hLRec⟩ := v2AddInduct_single_lookup hwfbSem.1.2.2.1 hts hcs
    have hfresh := hwfbSem.1.2.2.2.1
    have hAgN : ∀ nm vs, (env.constants nm).isNone = false →
        (addInductInterp H M decl).val nm vs = M.val nm vs := fun nm vs hn =>
      addInductInterp_old fun hm => by rw [hfresh nm hm] at hn; cases hn
    rcases hOc with hOld | hNew0
    · have hNotInI : I ∉ decl.allDeclaredNames := fun hm => by
        have h0 := (hdom hOld).1; rw [hfresh I hm] at h0; cases h0
      have hNotInR : I.mkRec ∉ decl.allDeclaredNames := fun hm => by
        have h0 := (hdom hOld).2; rw [hfresh I.mkRec hm] at h0; cases h0
      have hOkC : ∀ nm us, nm ∉ decl.allDeclaredNames →
          (addInductBudget (InBound := InBound) bud decl okInd).okConst nm us →
          bud.okConst nm us := by
        intro nm us hni hok
        rw [addInduct_single_allDeclaredNames hts hcs] at hni
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hni
        have h1' : ¬ (decl.indNames.contains nm ||
            (decl.types.flatMap fun t => t.ctors.map VInductCtor.name).contains nm) = true := by
          simp [VInductDecl.indNames, hts, hcs, hni.1, hni.2.1]
        have h2' : ¬ (decl.types.map fun t => t.name.mkRec).contains nm = true := by
          simp [hts, hni.2.2]
        dsimp only [addInductBudget] at hok; rw [ite_eq_right h1',
          ite_eq_right h2'] at hok; exact hok
      obtain ⟨hcur, hDisc, hRec⟩ := h1c hOld
      refine ⟨hcur, ?_, ?_⟩
      · intro us ps idxs ici hc hlen hok hps hidxs
        rw [addInduct_lookup_old hNotInI] at hc; rw [addInductInterp_old hNotInI]
        exact hDisc hc hlen (hOkC I us hNotInI hok) hps hidxs
      · intro us_rec rci hrc hlen hok
        rw [addInduct_lookup_old hNotInR] at hrc
        obtain ⟨rPre, rPost, mTele, mRet, rRet, hty, hPreL, hPostL, hML, hIndep, hEval⟩ :=
          hRec hrc hlen (hOkC I.mkRec us_rec hNotInR hok)
        have huR : rci.type.hasConst (fun n => (env.constants n).isNone) = false :=
          huses.1 I.mkRec rci hrc
        rw [hty] at huR
        obtain ⟨hAllU, hRetU⟩ := hasConst_foralls_decomp huR
        have hPostU : ∀ t ∈ rPost, t.hasConst (fun n => (env.constants n).isNone) = false :=
          fun t ht => hAllU t (by simp [ht])
        have hMU : (VExpr.foralls mTele mRet).hasConst (fun n => (env.constants n).isNone) =
            false := hAllU _ (by simp)
        have hTeleAg : ∀ (ts : List VExpr) (ρ xs : List H.Val),
            (∀ t ∈ ts, t.hasConst (fun n => (env.constants n).isNone) = false) →
            (TeleMem H (addInductInterp H M decl) (fun i => us_rec.getD i 0) ρ ts xs ↔
              TeleMem H M (fun i => us_rec.getD i 0) ρ ts xs) := by
          intro ts; induction ts with
          | nil =>
            intro _ xs _; cases xs with
            | nil => exact ⟨fun _ => .nil, fun _ => .nil⟩
            | cons _ _ => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
          | cons t ts ih =>
            intro ρ xs htu; cases xs with
            | nil => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
            | cons x xs =>
              have hEq := evalExpr_hasConst_false H (fun i => us_rec.getD i 0)
                (htu t List.mem_cons_self) hAgN ρ
              have hR' := ih (x :: ρ) xs (fun a ha => htu a (List.mem_cons_of_mem _ ha))
              constructor
              · intro h; cases h with | cons h1 h2 => exact .cons (hEq ▸ h1) (hR'.mp h2)
              · intro h; cases h with | cons h1 h2 => exact .cons (hEq.symm ▸ h1) (hR'.mpr h2)
        refine ⟨rPre, rPost, mTele, mRet, rRet, hty, hPreL, hPostL, hML, ?_, ?_⟩
        · intro ps motive x y
          have hPF : (VExpr.foralls rPost rRet).hasConst (fun n => (env.constants n).isNone) =
              false := hasConst_foralls hPostU hRetU
          rw [evalExpr_hasConst_false H _ hPF hAgN _, evalExpr_hasConst_false H _ hPF hAgN _]
          exact hIndep ps motive x y
        · intro ps idxs motive minor major hps hidxs hTM hMin
          rw [addInductInterp_old hNotInR]
          have hTM0 := (hTeleAg _ [] _ hAllU).mp hTM
          have hMin0 : ∀ args, TeleMem H M (fun i => us_rec.getD i 0) (motive :: ps.reverse)
              mTele args →
              evalExpr H M (fun i => us_rec.getD i 0) (args.reverse ++ motive :: ps.reverse) mRet =
                evalExpr H M (fun i => us_rec.getD i 0)
                  ((ps ++ [motive, minor] ++ idxs ++ [major]).reverse) rRet →
              foldApps H minor args = args.getD curIdx H.empty ∨
                (foldApps H minor args = H.empty ∧
                  evalExpr H M (fun i => us_rec.getD i 0)
                    (args.reverse ++ motive :: ps.reverse) mRet = H.propTrue) := by
            intro args ha heq
            have ha' := (hTeleAg mTele (motive :: ps.reverse) args
              (hasConst_foralls_decomp hMU).1).mpr ha
            have hmEq := evalExpr_hasConst_false H (fun i => us_rec.getD i 0)
              (hasConst_foralls_decomp hMU).2 hAgN (args.reverse ++ motive :: ps.reverse)
            have hrEq := evalExpr_hasConst_false H (fun i => us_rec.getD i 0) hRetU hAgN
              (ps ++ [motive, minor] ++ idxs ++ [major]).reverse
            have hres := hMin args ha' (by rw [hmEq, hrEq]; exact heq)
            simpa only [hmEq] using hres
          have hres := hEval hps hidxs hTM0 hMin0
          have hrEq := evalExpr_hasConst_false H (fun i => us_rec.getD i 0) hRetU hAgN
            (ps ++ [motive, minor] ++ idxs ++ [major]).reverse
          simpa only [hrEq] using hres
    · have hNew : v2DeclOneCtorFieldSem decl I np ni nf nrecs curIdx := by
        rcases hNew0 with hDecl1c | ⟨_, hSem⟩
        · exact v2DeclOneCtorFieldSem_of_declOneCtorField hDecl1c
        · exact hSem
      rcases hNew with ⟨it', c', hts', hcs', rfl, rfl, rfl, rfl, rfl, hcur, hNoOcc, hFZero⟩
      rw [hts] at hts'; injection hts' with hItEq; subst hItEq
      rw [hcs] at hcs'; injection hcs' with hCEq; subst hCEq
      refine ⟨hcur, ?_, ?_⟩
      · intro us ps idxs ici hc hlen hok hps hidxs
        rw [hLInd] at hc; injection hc with hEq; subst hEq
        have hokI : okInd us := by simpa [addInductBudget, VInductDecl.indNames, hts] using hok
        have hwfbM := v2DeclMono_inductWFB hwfbSem hNR hLE hNo hlen hokI
        have h1cm : OneCtorProjSem H (addInductBudget (InBound := InBound) bud (v2DeclMono decl us)
            (fun ws => ws = [])) ((v2DeclMono decl us).addInduct env)
            (addInductInterp H M (v2DeclMono decl us)) (fun I np ni nf nrecs curIdx =>
              oc I np ni nf nrecs curIdx ∨
              DeclOneCtorField (.induct (v2DeclMono decl us)) I np ni nf nrecs curIdx) :=
          oneCtorProjSem_addInduct hcl huses hM hsub hwfbM h1c hdom
        obtain ⟨hIndEq, _, _⟩ := v2Decl_allInterp_mono_eq hcl huses hM hwfbSem hNR
          hLE hNo hlen hokI
        have hndM : (v2DeclMono decl us).allDeclaredNames.Nodup := by
          rw [v2DeclMono_allDeclaredNames]; exact hwfbSem.1.2.2.1
        let ls := us.map v2LevelOfNat
        let cM : VInductCtor := ⟨c.name, c.fields.map (·.instL ls), c.fieldSorts.map (·.inst ls),
          c.indices.map (·.instL ls)⟩
        let itM : VInductType := ⟨it.name, it.indices.map (·.instL ls), [cM]⟩
        have htsM : (v2DeclMono decl us).types = [itM] := by
          simp [v2DeclMono, itM, cM, ls, hts, hcs]
        have hDecl1cM := mono_declOneCtorField (us := us) hNR.1 hts hcs hcur hNoOcc hFZero
        have hDiscM := (h1cm (Or.inr hDecl1cM)).2.1 (us := [])
          (v2AddInduct_single_lookup hndM htsM rfl).1 rfl
          (by dsimp only [addInductBudget]; rw [VInductDecl.indNames, htsM]; simp [itM]) hps hidxs
        rw [← hIndEq it.name (by simp [VInductDecl.indNames, hts])]; exact hDiscM
      · intro us_rec rci hrc hlen hok
        rw [hLRec] at hrc; injection hrc with hEq; subst hEq
        cases us_rec with
        | nil => simp [VInductDecl.recUvars, hLE] at hlen
        | cons u_m us' =>
          have hlen' : us'.length = decl.uvars := by
            simp [VInductDecl.recUvars, hLE] at hlen; omega
          have hNI : ¬ (decl.indNames.contains it.name.mkRec ||
              (decl.types.flatMap fun t => t.ctors.map VInductCtor.name).contains
                it.name.mkRec) = true := by
            simp [VInductDecl.indNames, hts, hcs, Ne.symm hIR, Ne.symm hCR]
          have hokR : okInd us' ∧ InBound u_m := by
            dsimp only [addInductBudget] at hok; rw [ite_eq_right hNI] at hok
            simpa [hts, usIndOfRec, elimUnivOfRec, hLE] using hok
          have hwfbM := v2DeclMono_inductWFB hwfbSem hNR hLE hNo hlen' hokR.1
          have h1cm : OneCtorProjSem H (addInductBudget (InBound := InBound) bud
              (v2DeclMono decl us') (fun ws => ws = [])) ((v2DeclMono decl us').addInduct env)
              (addInductInterp H M (v2DeclMono decl us')) (fun I np ni nf nrecs curIdx =>
                oc I np ni nf nrecs curIdx ∨
                DeclOneCtorField (.induct (v2DeclMono decl us')) I np ni nf nrecs curIdx) :=
            oneCtorProjSem_addInduct hcl huses hM hsub hwfbM h1c hdom
          obtain ⟨hIndEq, hCtorEq, hRecEq⟩ := v2Decl_allInterp_mono_eq hcl huses hM hwfbSem hNR
            hLE hNo hlen' hokR.1
          obtain ⟨_, _, hTyR⟩ := v2Mono_types_rel huses hwfbSem.1 hNR.1 hLE hts hcs hlen'
          have hndM : (v2DeclMono decl us').allDeclaredNames.Nodup := by
            rw [v2DeclMono_allDeclaredNames]; exact hwfbSem.1.2.2.1
          let ls := us'.map v2LevelOfNat
          let cM : VInductCtor := ⟨c.name, c.fields.map (·.instL ls),
            c.fieldSorts.map (·.inst ls), c.indices.map (·.instL ls)⟩
          let itM : VInductType := ⟨it.name, it.indices.map (·.instL ls), [cM]⟩
          have htsM : (v2DeclMono decl us').types = [itM] := by
            simp [v2DeclMono, itM, cM, ls, hts, hcs]
          have hDecl1cM := mono_declOneCtorField (us := us') hNR.1 hts hcs hcur hNoOcc hFZero
          have hNIM : ¬ ((v2DeclMono decl us').indNames.contains it.name.mkRec ||
              ((v2DeclMono decl us').types.flatMap fun t => t.ctors.map
                VInductCtor.name).contains it.name.mkRec) = true := by
            simp [VInductDecl.indNames, htsM, itM, cM, Ne.symm hIR, Ne.symm hCR]
          obtain ⟨rPreM, rPostM, mTeleM, mRetM, rRetM, htyM, hPreLM, hPostLM, hMLM, hIndepM,
              hEvalM⟩ := (h1cm (Or.inr hDecl1cM)).2.2 (us_rec := [u_m])
            (v2AddInduct_single_lookup hndM htsM rfl).2.2
            (by simp [VInductDecl.recUvars, v2DeclMono, hLE])
            (by
              dsimp only [addInductBudget]; rw [ite_eq_right hNIM, htsM]
              simp [itM, usIndOfRec, elimUnivOfRec, v2DeclMono, hLE, hokR.2])
          have hrfD := (nonRec_fields_noOcc hNR.1 (by rw [hts]; exact List.mem_cons_self)
            (by rw [hcs]; exact List.mem_cons_self)).2
          let rPre := decl.params.map decl.shiftRec ++ decl.motiveTele
          let mTele := c.fields.mapIdx (fun i fi =>
            (decl.shiftRec fi).liftN decl.types.length i)
          let mRet := VExpr.apps (.bvar (c.fields.length + (decl.types.length - 1 - 0)))
            (c.indices.map (fun idx =>
              (decl.shiftRec idx).liftN decl.types.length c.fields.length) ++
              [VExpr.apps (.const c.name decl.indLvlsInRec)
                (VExpr.bvars decl.numParams (0 + c.fields.length + decl.types.length) ++
                  VExpr.bvars c.fields.length 0)])
          let rPost := it.indices.mapIdx (fun j idx =>
              (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j) ++
            [VExpr.apps (.const it.name decl.indLvlsInRec)
              (VExpr.bvars decl.numParams (it.indices.length + decl.types.length +
                decl.allCtors.length) ++ VExpr.bvars it.indices.length 0)]
          let rRet := VExpr.apps (.bvar (1 + it.indices.length + decl.allCtors.length +
              (decl.types.length - 1 - 0))) (VExpr.bvars it.indices.length 1 ++ [.bvar 0])
          have htyD : decl.recTypeExpr 0 it =
              VExpr.foralls (rPre ++ [VExpr.foralls mTele mRet] ++ rPost) rRet := by
            dsimp only [VInductDecl.recTypeExpr, rPre, mTele, mRet, rPost, rRet]
            have hMinEq : decl.minorTele = [VExpr.foralls mTele mRet] := by
              have hMLen : decl.minorTele.length = 1 := by
                simp [VInductDecl.minorTele, VInductDecl.allCtors, VInductDecl.allCtors.go, hts,
                  hcs]
              apply List.ext_getElem (by simp [hMLen])
              intro k hk _; have hk0 : k = 0 := by omega
              subst hk0
              simp only [VInductDecl.minorTele, VInductDecl.allCtors, VInductDecl.allCtors.go,
                hts, hcs, List.map_cons, List.map_nil, List.append_nil,
                List.getElem_mapIdx, List.getElem_cons_zero, VExpr.liftN_zero]
              dsimp only [VInductDecl.minorBase]; rw [hrfD]
              simp [mTele, mRet, VExpr.liftN_zero]
            rw [hMinEq]; simp [List.append_assoc, mTele, mRet]
          have hPreL : rPre.length = decl.numParams + 1 := by
            simp [rPre, VInductDecl.motiveTele, VInductDecl.numParams, hts]
          have hPostL : rPost.length = it.indices.length + 1 := by simp [rPost]
          have hML : mTele.length = c.fields.length + (decl.recFieldsOf c).length := by
            rw [hrfD]; simp [mTele]
          have hRelF := hTyR u_m
          dsimp only at htyM; change v2MonoExprRel decl us' _ _ ((v2DeclMono decl us').recTypeExpr
            0 itM)
            (decl.recTypeExpr 0 it) at hRelF
          rw [htyM, htyD] at hRelF
          obtain ⟨hAllRel, hRRetRel⟩ := monoExprRel_foralls_inv
            (by simp [hPreLM, hPostLM, hPreL, hPostL]) hRelF
          have hMinIdx : rPreM.length = rPre.length := by omega
          have hMinRel : v2MonoExprRel decl us' (fun i => ([u_m] : List Nat).getD i 0)
              (fun i => (u_m :: us').getD i 0)
              (VExpr.foralls mTeleM mRetM) (VExpr.foralls mTele mRet) := by
            have hAt := hAllRel rPre.length (by simp [hPreLM, hPreL]) (by simp)
            have hE1 : (rPreM ++ [VExpr.foralls mTeleM mRetM] ++ rPostM)[rPre.length]'(by
                simp [hPreLM, hPreL]) = VExpr.foralls mTeleM mRetM := by
              rw [List.getElem_append_left (by simp [hPreLM, hPreL]),
                List.getElem_append_right (Nat.le_of_eq hMinIdx)]
              simp [hMinIdx]
            have hE2 : (rPre ++ [VExpr.foralls mTele mRet] ++ rPost)[rPre.length]'(by simp) =
                VExpr.foralls mTele mRet := by
              rw [List.getElem_append_left (by simp),
                List.getElem_append_right (Nat.le_refl rPre.length)]
              simp
            rw [hE1, hE2] at hAt; exact hAt
          obtain ⟨hMTeleRel, hMRetRel⟩ := monoExprRel_foralls_inv (by omega) hMinRel
          have hPostRel : ∀ (k : Nat) (h1 : k < rPostM.length) (h2 : k < rPost.length),
              v2MonoExprRel decl us' (fun i => ([u_m] : List Nat).getD i 0)
                (fun i => (u_m :: us').getD i 0) (rPostM[k]'h1) (rPost[k]'h2) := by
            intro k h1 h2
            have hAt := hAllRel (rPre.length + 1 + k) (by simp; omega) (by simp; omega)
            have hS1 : rPre.length + 1 + k - (rPreM ++ [VExpr.foralls mTeleM mRetM]).length = k :=
              by
              simp [hMinIdx]
            have hS2 : rPre.length + 1 + k - (rPre ++ [VExpr.foralls mTele mRet]).length = k := by
              simp
            have hE1 : (rPreM ++ [VExpr.foralls mTeleM mRetM] ++ rPostM)[rPre.length + 1 + k]'(by
                simp [hMinIdx]; omega) = rPostM[k]'h1 := by
              rw [List.getElem_append_right (by simp [hMinIdx])]; simp [hMinIdx]
            have hE2 : (rPre ++ [VExpr.foralls mTele mRet] ++ rPost)[rPre.length + 1 + k]'(by
                simp; omega) = rPost[k]'h2 := by
              rw [List.getElem_append_right (by simp)]; simp
            rw [hE1, hE2] at hAt; exact hAt
          have hPostFRel : v2MonoExprRel decl us' (fun i => ([u_m] : List Nat).getD i 0)
              (fun i => (u_m :: us').getD i 0)
              (VExpr.foralls rPostM rRetM) (VExpr.foralls rPost rRet) :=
            monoExprRel_foralls_of_parts (by omega) hPostRel hRRetRel
          refine ⟨rPre, rPost, mTele, mRet, rRet, htyD, hPreL, hPostL, hML, ?_, ?_⟩
          · intro ps motive x y
            rw [← v2MonoExprRel_eval_eq (ρ := x :: motive :: ps) hIndEq hCtorEq hRecEq hPostFRel,
              ← v2MonoExprRel_eval_eq (ρ := y :: motive :: ps) hIndEq hCtorEq hRecEq hPostFRel]
            exact hIndepM ps motive x y
          · intro ps idxs motive minor major hps hidxs hTM hMin
            have hTMIff := monoExprRel_teleMem_iff hIndEq hCtorEq hRecEq
              (ρ := []) (xs := ps ++ [motive, minor] ++ idxs ++ [major])
              (by simp [hPreLM, hPostLM, hPreL, hPostL]) hAllRel
            have hMinM : ∀ args, TeleMem H (addInductInterp H M (v2DeclMono decl us'))
                (fun i => ([u_m] : List Nat).getD i 0) (motive :: ps.reverse) mTeleM args →
                evalExpr H (addInductInterp H M (v2DeclMono decl us'))
                  (fun i => ([u_m] : List Nat).getD i 0) (args.reverse ++ motive :: ps.reverse)
                  mRetM = evalExpr H (addInductInterp H M (v2DeclMono decl us'))
                    (fun i => ([u_m] : List Nat).getD i 0)
                    ((ps ++ [motive, minor] ++ idxs ++ [major]).reverse) rRetM →
                foldApps H minor args = args.getD curIdx H.empty ∨
                  (foldApps H minor args = H.empty ∧
                    evalExpr H (addInductInterp H M (v2DeclMono decl us'))
                      (fun i => ([u_m] : List Nat).getD i 0)
                      (args.reverse ++ motive :: ps.reverse) mRetM = H.propTrue) := by
              intro args ha heq
              have haD := (monoExprRel_teleMem_iff hIndEq hCtorEq hRecEq
                (ρ := motive :: ps.reverse) (xs := args) (by omega) hMTeleRel).mp ha
              have hmEq := v2MonoExprRel_eval_eq (ρ := args.reverse ++ motive :: ps.reverse)
                hIndEq hCtorEq hRecEq hMRetRel
              have hrEq := v2MonoExprRel_eval_eq
                (ρ := (ps ++ [motive, minor] ++ idxs ++ [major]).reverse)
                hIndEq hCtorEq hRecEq hRRetRel
              have hres := hMin args haD (by rw [← hmEq, ← hrEq]; exact heq)
              simpa only [← hmEq] using hres
            have hres := hEvalM hps hidxs (hTMIff.mpr hTM) hMinM
            have hrEq := v2MonoExprRel_eval_eq
              (ρ := (ps ++ [motive, minor] ++ idxs ++ [major]).reverse)
              hIndEq hCtorEq hRecEq hRRetRel
            rw [← hRecEq it.name.mkRec (by simp [hts]) u_m, ← hrEq]
            exact hres

end

#assert_std3 v2Single_decl_names_ne
#assert_std3 v2AddInduct_single_lookup
#assert_std3 v2InductWFSem_allDefEqs_fresh
#assert_std3 v2InductWFSem_le_addInduct
#assert_std3 v2InductWFSem_closed_addInduct
#assert_std3 v2InductWFSem_usesOnlyDeclared_addInduct
#assert_std3 envModel_addInduct_canLargeElimSem
#assert_std3 defEqSubtermOk_addInduct_canLargeElimSem
#assert_std3 hasAllStdHooks_addInduct_canLargeElimSem
#assert_std3 defEqSemHasType_addInduct_canLargeElimSem
#assert_std3 oneCtorProjSem_addInduct_canLargeElimSem

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractSemBase
