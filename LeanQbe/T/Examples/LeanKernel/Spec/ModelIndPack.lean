/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.ModelIndCtor

/-!
# Constructor Packing, Unpacking, & Typing Soundness (`LeanKernel/Spec/ModelIndPack`)

Bridges `M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)` with constructor packing,
unpacking, and typing soundness (`0` `sorry`, `<= std3`):
- `vIndOfRec` and `evalExpr_shiftRec` unifying `largeElim = true/false`,
- `addInduct_const_lookup` and `envUsesOnlyDeclared_addInduct`,
- `packNR`, `packBranch`, `packNode` (`level ≥ 1`), `unpackFields`,
- Recursive-field independence (`ctor_fields_indep`) relating `M_ind` and `M_tot`,
- `addCtorsInterp` and constructor typing soundness `ctor_typing_ok`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.Model

open LeanQbe.T.Examples.LeanKernel.Spec

public section

/-! ## 1. `shiftRec` Evaluation & Declared-Constant Lookup Helpers -/

/-- Extract the inductive universe valuation from a recursor valuation `vRec`. -/
@[expose] def vIndOfRec (decl : VInductDecl) (vRec : Nat → Nat) : Nat → Nat :=
  if decl.largeElim then fun i => vRec (i + 1) else vRec

theorem eval_indLvlsInRec (decl : VInductDecl) (vRec : Nat → Nat) (i : Nat)
    (hi : i < decl.uvars) :
    (decl.indLvlsInRec.getD i .zero).eval vRec = vIndOfRec decl vRec i := by
  unfold VInductDecl.indLvlsInRec vIndOfRec
  split
  · simp only [VLevel.params, List.map_map, List.getD, List.getElem?_map,
      List.getElem?_range hi, Option.map_some, Option.getD_some, Function.comp_apply,
      VLevel.shift, VLevel.eval]
  · simp only [VLevel.params_getD decl.uvars i hi, VLevel.eval]

theorem evalExpr_shiftRec {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (decl : VInductDecl) (vRec : Nat → Nat) (ρ : List H.Val)
    {e : VExpr} (hw : e.LevelWF decl.uvars) :
    evalExpr H M vRec ρ (decl.shiftRec e) = evalExpr H M (vIndOfRec decl vRec) ρ e := by
  unfold VInductDecl.shiftRec
  by_cases hle : decl.largeElim = true
  · simp only [hle, ↓reduceIte, evalExpr_instL]
    exact evalExpr_levelWF H M hw (fun i hi => eval_indLvlsInRec decl vRec i hi) ρ
  · have hf : decl.largeElim = false := by
      cases h0 : decl.largeElim with | false => rfl | true => exact False.elim (hle h0)
    simp only [hf, Bool.false_eq_true, ↓reduceIte, vIndOfRec]

theorem map_eval_indLvlsInRec (decl : VInductDecl) (vRec : Nat → Nat) :
    decl.indLvlsInRec.map (VLevel.eval vRec) =
    (List.range decl.uvars).map (vIndOfRec decl vRec) := by
  apply List.ext_getElem
  · unfold VInductDecl.indLvlsInRec; split <;> simp [VLevel.params_length]
  · intro i hi1 hi2
    have hi : i < decl.uvars := by simpa using hi2
    have hi' : i < decl.indLvlsInRec.length := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range]
    have h1 := eval_indLvlsInRec decl vRec i hi
    have hget : decl.indLvlsInRec.getD i .zero = decl.indLvlsInRec[i] := by
      simp [List.getD, List.getElem?_eq_getElem hi']
    rwa [hget] at h1

theorem hasConst_foralls {p : VName → Bool} {ts : List VExpr} {body : VExpr}
    (hts : ∀ t ∈ ts, t.hasConst p = false) (hb : body.hasConst p = false) :
    (VExpr.foralls ts body).hasConst p = false := by
  induction ts with
  | nil => exact hb
  | cons t rest ih =>
    simp only [VExpr.foralls, List.foldr_cons, VExpr.hasConst, Bool.or_eq_false_iff]
    exact ⟨hts t List.mem_cons_self, ih fun x hx => hts x (List.mem_cons_of_mem t hx)⟩

theorem hasConst_lams {p : VName → Bool} {ts : List VExpr} {body : VExpr}
    (hts : ∀ t ∈ ts, t.hasConst p = false) (hb : body.hasConst p = false) :
    (VExpr.lams ts body).hasConst p = false := by
  induction ts with
  | nil => exact hb
  | cons t rest ih =>
    simp only [VExpr.lams, List.foldr_cons, VExpr.hasConst, Bool.or_eq_false_iff]
    exact ⟨hts t List.mem_cons_self, ih fun x hx => hts x (List.mem_cons_of_mem t hx)⟩

theorem hasConst_apps {p : VName → Bool} {f : VExpr} {args : List VExpr}
    (hf : f.hasConst p = false) (hargs : ∀ a ∈ args, a.hasConst p = false) :
    (VExpr.apps f args).hasConst p = false := by
  induction args generalizing f with
  | nil => exact hf
  | cons a as ih =>
    apply ih (f := .app f a)
    · simp [VExpr.hasConst, hf, hargs a List.mem_cons_self]
    · intro x hx; exact hargs x (List.mem_cons_of_mem a hx)

theorem hasConst_bvars (p : VName → Bool) (n off : Nat) :
    ∀ e ∈ VExpr.bvars n off, e.hasConst p = false := by
  induction n with
  | zero => intro _ h; cases h
  | succ k ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he'
    · rfl
    · exact ih e he'

theorem hasConst_instList_false {p : VName → Bool} {e : VExpr} {es : List VExpr}
    (he : e.hasConst p = false) (hes : ∀ a ∈ es, a.hasConst p = false) :
    (e.instList es).hasConst p = false := by
  induction es generalizing e with
  | nil => exact he
  | cons a as ih =>
    exact ih (hasConst_inst_false he (hes a List.mem_cons_self))
      fun x hx => hes x (List.mem_cons_of_mem a hx)

theorem hasConst_shiftRec (p : VName → Bool) (decl : VInductDecl) (e : VExpr) :
    (decl.shiftRec e).hasConst p = e.hasConst p := by
  unfold VInductDecl.shiftRec
  split
  · exact hasConst_instL p _ e
  · rfl

theorem addIndTypes_lookup_getElem {env : VEnv} {decl : VInductDecl} (hwf : decl.WF env)
    {d : Nat} (hd : d < decl.types.length) :
    (decl.addIndTypes env).constants decl.types[d].name =
      some ⟨decl.uvars, decl.indTypeExpr decl.types[d]⟩ := by
  have hnd := hwf.names_nodup
  simp only [VInductDecl.allDeclaredNames, List.nodup_append] at hnd
  unfold VInductDecl.addIndTypes
  suffices ∀ (acc : VEnv) (ts : List VInductType), (ts.map VInductType.name).Nodup →
      ∀ k (hk : k < ts.length),
      (ts.foldl (fun a it => a.addConstRaw it.name ⟨decl.uvars, decl.indTypeExpr it⟩)
        acc).constants ts[k].name = some ⟨decl.uvars, decl.indTypeExpr ts[k]⟩ from
    this env decl.types hnd.1.1 d hd
  intro acc ts hnd'
  induction ts generalizing acc with
  | nil => intro k hk; cases hk
  | cons it rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd'
    intro k hk; simp only [List.foldl_cons]
    cases k with
    | zero =>
      suffices ∀ (e : VEnv) (rs : List VInductType), it.name ∉ rs.map VInductType.name →
          e.constants it.name = some ⟨decl.uvars, decl.indTypeExpr it⟩ →
          (rs.foldl (fun a x => a.addConstRaw x.name ⟨decl.uvars, decl.indTypeExpr x⟩)
            e).constants it.name = some ⟨decl.uvars, decl.indTypeExpr it⟩ from
        this _ rest hnd'.1 (by simp [VEnv.addConstRaw])
      intro e rs hn he
      induction rs generalizing e with
      | nil => exact he
      | cons r rs' ihr =>
        simp only [List.map_cons, List.mem_cons, not_or] at hn
        simp only [List.foldl_cons]
        exact ihr _ hn.2 (by simp [VEnv.addConstRaw, hn.1, he])
    | succ j => exact ih _ hnd'.2 j (Nat.lt_of_succ_lt_succ hk)

theorem vTelescopeWF_usesOnlyDeclared {env : VEnv} {U : Nat}
    (huses : EnvUsesOnlyDeclared env) {Γ tele : List VExpr}
    (hΓ : ∀ T ∈ Γ, T.hasConst (fun n => (env.constants n).isNone) = false)
    (ht : VTelescopeWF env U Γ tele) :
    ∀ A ∈ tele, A.hasConst (fun n => (env.constants n).isNone) = false := by
  induction ht with
  | nil => intro _ h; cases h
  | cons hA _ ih =>
    have hAu := (isDefEq_usesOnlyDeclared huses hΓ hA).1
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hB'
    · exact hAu
    · exact ih (fun T hT => by
        rcases List.mem_cons.mp hT with rfl | hT'
        · exact hAu
        · exact hΓ T hT') B hB'

theorem addInduct_const_lookup {env : VEnv} {decl : VInductDecl} (hwf : decl.WF env) :
    (∀ d (hd : d < decl.types.length),
      (decl.addInduct env).constants decl.types[d].name =
        some ⟨decl.uvars, decl.indTypeExpr decl.types[d]⟩) ∧
    (∀ d (hd : d < decl.types.length) ci (hci : ci < decl.types[d].ctors.length),
      (decl.addInduct env).constants decl.types[d].ctors[ci].name =
        some ⟨decl.uvars, decl.ctorTypeExpr decl.types[d] decl.types[d].ctors[ci]⟩) ∧
    (∀ d (hd : d < decl.types.length),
      (decl.addInduct env).constants decl.types[d].name.mkRec =
        some ⟨decl.recUvars, decl.recTypeExpr d decl.types[d]⟩) := by
  have hnd := hwf.names_nodup
  simp only [VInductDecl.allDeclaredNames, List.nodup_append] at hnd
  obtain ⟨⟨_, hndCtor, hdisjIC⟩, hndRec, hdisjICR⟩ := hnd
  have hneRec : ∀ (nm : VName), nm ∈ (decl.types.map VInductType.name ++
      decl.types.flatMap fun it => it.ctors.map VInductCtor.name) →
      ∀ it ∈ decl.types, nm ≠ it.name.mkRec := fun nm hnm it hit =>
    hdisjICR nm hnm it.name.mkRec (List.mem_map.mpr ⟨it, hit, rfl⟩)
  have hpresRec : ∀ (e : VEnv) (nm : VName) (ci : VConstant),
      (∀ it ∈ decl.types, nm ≠ it.name.mkRec) → e.constants nm = some ci →
      (decl.addRecs e).constants nm = some ci := by
    intro e nm ci hne he
    unfold VInductDecl.addRecs
    suffices ∀ (d : Nat) (acc : VEnv) (ts : List VInductType),
        (∀ it ∈ ts, nm ≠ it.name.mkRec) → acc.constants nm = some ci →
        (VInductDecl.addRecs.go decl d acc ts).constants nm = some ci from
      this 0 e decl.types hne he
    intro d acc ts
    induction ts generalizing d acc with
    | nil => intro _ ha; exact ha
    | cons it rest ih =>
      intro hf ha
      exact ih (d + 1) _ (fun x hx => hf x (List.mem_cons_of_mem it hx))
        (by simp [VEnv.addConstRaw, hf it List.mem_cons_self, ha])
  have hpresCtor : ∀ (e : VEnv) (nm : VName) (ci : VConstant),
      (∀ it ∈ decl.types, ∀ c ∈ it.ctors, nm ≠ c.name) → e.constants nm = some ci →
      (decl.addCtors e).constants nm = some ci := by
    intro e nm ci hne he
    unfold VInductDecl.addCtors
    generalize decl.types = ts at hne ⊢
    induction ts generalizing e with
    | nil => exact he
    | cons it rest ih =>
      simp only [List.foldl_cons]
      apply ih _ _ (fun x hx => hne x (List.mem_cons_of_mem it hx))
      have hct := hne it List.mem_cons_self
      generalize it.ctors = cs at hct ⊢
      induction cs generalizing e with
      | nil => exact he
      | cons c cs' ihc =>
        simp only [List.foldl_cons]
        exact ihc _ (by simp [VEnv.addConstRaw, hct c List.mem_cons_self, he])
          (fun x hx => hct x (List.mem_cons_of_mem c hx))
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    have h1 := addIndTypes_lookup_getElem hwf hd
    have h2 := hpresCtor (decl.addIndTypes env) _ _ (fun it hit c hc =>
      hdisjIC decl.types[d].name (List.mem_map.mpr ⟨decl.types[d], List.getElem_mem hd, rfl⟩)
        c.name (List.mem_flatMap.mpr ⟨it, hit, List.mem_map.mpr ⟨c, hc, rfl⟩⟩)) h1
    exact hpresRec _ _ _ (hneRec _ (List.mem_append_left _
      (List.mem_map.mpr ⟨_, List.getElem_mem hd, rfl⟩))) h2
  · intro d hd ci hci
    have h1 : (decl.addCtors (decl.addIndTypes env)).constants decl.types[d].ctors[ci].name =
        some ⟨decl.uvars, decl.ctorTypeExpr decl.types[d] decl.types[d].ctors[ci]⟩ := by
      unfold VInductDecl.addCtors
      suffices ∀ (acc : VEnv) (ts : List VInductType),
          (ts.flatMap fun it => it.ctors.map VInductCtor.name).Nodup →
          ∀ k (hk : k < ts.length) j (hj : j < ts[k].ctors.length),
          (ts.foldl (fun a it => it.ctors.foldl (fun a' c =>
            a'.addConstRaw c.name ⟨decl.uvars, decl.ctorTypeExpr it c⟩) a) acc).constants
            ts[k].ctors[j].name = some ⟨decl.uvars, decl.ctorTypeExpr ts[k] ts[k].ctors[j]⟩ from
        this (decl.addIndTypes env) decl.types hndCtor d hd ci hci
      intro acc ts hnd'
      induction ts generalizing acc with
      | nil => intro k hk; cases hk
      | cons it rest ih =>
        simp only [List.flatMap_cons, List.nodup_append] at hnd'
        intro k hk j hj; simp only [List.foldl_cons]
        cases k with
        | zero =>
          have hstep1 : (it.ctors.foldl (fun a' c =>
              a'.addConstRaw c.name ⟨decl.uvars, decl.ctorTypeExpr it c⟩) acc).constants
              it.ctors[j].name = some ⟨decl.uvars, decl.ctorTypeExpr it it.ctors[j]⟩ := by
            suffices ∀ (cs : List VInductCtor) (e : VEnv),
                (cs.map VInductCtor.name).Nodup → ∀ m (hm : m < cs.length),
                (cs.foldl (fun a' c => a'.addConstRaw c.name ⟨decl.uvars, decl.ctorTypeExpr it c⟩)
                  e).constants cs[m].name = some ⟨decl.uvars, decl.ctorTypeExpr it cs[m]⟩ from
              this it.ctors acc hnd'.1 j hj
            intro cs
            induction cs with
            | nil => intro _ _ _ hm; cases hm
            | cons c cs' ihc =>
              intro e hndC m hm
              rw [List.map_cons, List.nodup_cons] at hndC
              simp only [List.foldl_cons]
              cases m with
              | zero =>
                suffices ∀ (e' : VEnv) (rs : List VInductCtor), c.name ∉ rs.map VInductCtor.name →
                    e'.constants c.name = some ⟨decl.uvars, decl.ctorTypeExpr it c⟩ →
                    (rs.foldl (fun a' x =>
                      a'.addConstRaw x.name ⟨decl.uvars, decl.ctorTypeExpr it x⟩)
                      e').constants c.name = some ⟨decl.uvars, decl.ctorTypeExpr it c⟩ from
                  this _ cs' hndC.1 (by simp [VEnv.addConstRaw])
                intro e' rs hn he
                induction rs generalizing e' with
                | nil => exact he
                | cons r rs' ihr =>
                  simp only [List.map_cons, List.mem_cons, not_or] at hn
                  simp only [List.foldl_cons]
                  exact ihr _ hn.2 (by simp [VEnv.addConstRaw, hn.1, he])
              | succ m' => exact ihc _ hndC.2 m' (Nat.lt_of_succ_lt_succ hm)
          have hdisj : ∀ r ∈ rest, ∀ c ∈ r.ctors, it.ctors[j].name ≠ c.name := fun r hr c hc =>
            hnd'.2.2 it.ctors[j].name (List.mem_map.mpr ⟨_, List.getElem_mem hj, rfl⟩)
              c.name (List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨c, hc, rfl⟩⟩)
          suffices ∀ (rs : List VInductType) (e0 : VEnv),
              (∀ r ∈ rs, ∀ c ∈ r.ctors, it.ctors[j].name ≠ c.name) →
              e0.constants it.ctors[j].name = some ⟨decl.uvars, decl.ctorTypeExpr it it.ctors[j]⟩ →
              (rs.foldl (fun a r => r.ctors.foldl (fun a' c =>
                a'.addConstRaw c.name ⟨decl.uvars, decl.ctorTypeExpr r c⟩) a) e0).constants
                it.ctors[j].name = some ⟨decl.uvars, decl.ctorTypeExpr it it.ctors[j]⟩ from
            this rest _ hdisj hstep1
          intro rs
          induction rs with
          | nil => intro e0 _ he0; exact he0
          | cons r rs' ihr =>
            intro e0 hd' he0
            simp only [List.foldl_cons]
            apply ihr _ (fun x hx => hd' x (List.mem_cons_of_mem r hx))
            have hct := hd' r List.mem_cons_self
            suffices ∀ (cs : List VInductCtor) (e1 : VEnv),
                (∀ c ∈ cs, it.ctors[j].name ≠ c.name) →
                e1.constants it.ctors[j].name = some ⟨decl.uvars,
                  decl.ctorTypeExpr it it.ctors[j]⟩ →
                (cs.foldl (fun a' c => a'.addConstRaw c.name ⟨decl.uvars, decl.ctorTypeExpr r c⟩)
                  e1).constants it.ctors[j].name =
                  some ⟨decl.uvars, decl.ctorTypeExpr it it.ctors[j]⟩ from
              this r.ctors e0 hct he0
            intro cs
            induction cs with
            | nil => intro e1 _ he1; exact he1
            | cons c cs' ihc =>
              intro e1 hct' he1
              simp only [List.foldl_cons]
              exact ihc _ (fun x hx => hct' x (List.mem_cons_of_mem c hx))
                (by simp [VEnv.addConstRaw, hct' c List.mem_cons_self, he1])
        | succ m => exact ih _ hnd'.2.1 m (Nat.lt_of_succ_lt_succ hk) j hj
    exact hpresRec _ _ _ (hneRec _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨decl.types[d], List.getElem_mem hd,
        List.mem_map.mpr ⟨_, List.getElem_mem hci, rfl⟩⟩))) h1
  · intro d hd
    unfold VInductDecl.addInduct VEnv.addDefEqList VInductDecl.addRecs
    suffices ∀ (base : Nat) (acc : VEnv) (ts : List VInductType),
        (ts.map fun it => it.name.mkRec).Nodup → ∀ k (hk : k < ts.length),
        (VInductDecl.addRecs.go decl base acc ts).constants ts[k].name.mkRec =
          some ⟨decl.recUvars, decl.recTypeExpr (base + k) ts[k]⟩ by
      simpa using this 0 (decl.addCtors (decl.addIndTypes env)) decl.types hndRec d hd
    intro base acc ts hnd'
    induction ts generalizing base acc with
    | nil => intro k hk; cases hk
    | cons it rest ih =>
      rw [List.map_cons, List.nodup_cons] at hnd'
      intro k hk
      simp only [VInductDecl.addRecs.go]
      cases k with
      | zero =>
        suffices ∀ (b : Nat) (e : VEnv) (rs : List VInductType),
            it.name.mkRec ∉ rs.map (fun x => x.name.mkRec) →
            e.constants it.name.mkRec = some ⟨decl.recUvars, decl.recTypeExpr base it⟩ →
            (VInductDecl.addRecs.go decl b e rs).constants it.name.mkRec =
              some ⟨decl.recUvars, decl.recTypeExpr base it⟩ from
          this (base + 1) _ rest hnd'.1 (by simp [VEnv.addConstRaw])
        intro b e rs hn he
        induction rs generalizing b e with
        | nil => exact he
        | cons r rs' ihr =>
          simp only [List.map_cons, List.mem_cons, not_or] at hn
          exact ihr (b + 1) _ hn.2 (by simp [VEnv.addConstRaw, hn.1, he])
      | succ m =>
        have hrec := ih (base + 1) (acc.addConstRaw it.name.mkRec
          ⟨decl.recUvars, decl.recTypeExpr base it⟩) hnd'.2 m (Nat.lt_of_succ_lt_succ hk)
        simpa [Nat.add_assoc, Nat.add_comm 1] using hrec

theorem addInduct_lookup_old {env : VEnv} {decl : VInductDecl} {nm : VName}
    (hnot : nm ∉ decl.allDeclaredNames) :
    (decl.addInduct env).constants nm = env.constants nm := by
  simp only [VInductDecl.allDeclaredNames, List.mem_append, List.mem_map, List.mem_flatMap,
    not_or, not_exists, not_and] at hnot
  obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
  have ha : (decl.addIndTypes env).constants nm = env.constants nm := by
    unfold VInductDecl.addIndTypes
    have h1' : ∀ it ∈ decl.types, nm ≠ it.name := fun it hit he => h1 it hit he.symm
    generalize decl.types = ts at h1' ⊢
    induction ts generalizing env with
    | nil => rfl
    | cons it rest ih =>
      simp only [List.foldl_cons]
      rw [ih (fun x hx => h1' x (List.mem_cons_of_mem it hx))]
      simp [VEnv.addConstRaw, h1' it List.mem_cons_self]
  have hb : (decl.addCtors (decl.addIndTypes env)).constants nm =
      (decl.addIndTypes env).constants nm := by
    unfold VInductDecl.addCtors
    have h2' : ∀ it ∈ decl.types, ∀ c ∈ it.ctors, nm ≠ c.name :=
      fun it hit c hc he => h2 it hit c hc he.symm
    generalize decl.addIndTypes env = e
    generalize decl.types = ts at h2' ⊢
    induction ts generalizing e with
    | nil => rfl
    | cons it rest ih =>
      simp only [List.foldl_cons]
      rw [ih _ (fun x hx => h2' x (List.mem_cons_of_mem it hx))]
      have hct := h2' it List.mem_cons_self
      generalize it.ctors = cs at hct ⊢
      induction cs generalizing e with
      | nil => rfl
      | cons c cs' ihc =>
        simp only [List.foldl_cons]
        rw [ihc _ (fun x hx => hct x (List.mem_cons_of_mem c hx))]
        simp [VEnv.addConstRaw, hct c List.mem_cons_self]
  have hc : (decl.addRecs (decl.addCtors (decl.addIndTypes env))).constants nm =
      (decl.addCtors (decl.addIndTypes env)).constants nm := by
    unfold VInductDecl.addRecs
    have h3' : ∀ it ∈ decl.types, nm ≠ it.name.mkRec := fun it hit he => h3 it hit he.symm
    suffices ∀ (d : Nat) (acc : VEnv) (ts : List VInductType),
        (∀ it ∈ ts, nm ≠ it.name.mkRec) →
        (VInductDecl.addRecs.go decl d acc ts).constants nm = acc.constants nm from
      this 0 _ decl.types h3'
    intro d acc ts
    induction ts generalizing d acc with
    | nil => intro _; rfl
    | cons it rest ih =>
      intro hf
      rw [VInductDecl.addRecs.go, ih (d + 1) _ (fun x hx => hf x (List.mem_cons_of_mem it hx))]
      simp [VEnv.addConstRaw, hf it List.mem_cons_self]
  exact hc.trans (hb.trans ha)

/-! ## 2. Constructor Field Packing (`packNR`, `packBranch`, `packNode`) & Unpacking -/

/-- Pack outermost-first field values `vals` into canonical reversed `nrRev` (putting `H.empty`
in recursive field positions and `H.canon T x` in non-recursive field positions). -/
@[expose] noncomputable def packNRAux {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (decl : VInductDecl) (v : Nat → Nat) (psRev : List H.Val) :
    List VExpr → List H.Val → List H.Val → List H.Val
  | [], _, acc => acc
  | _ :: _, [], acc => acc
  | F :: rest, x :: xs, acc =>
    let y := if decl.hasIndOcc F then H.empty
      else H.canon (evalExpr H M v (acc ++ psRev) F) x
    packNRAux H M decl v psRev rest xs (y :: acc)

@[expose] noncomputable def packNR {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (decl : VInductDecl) (v : Nat → Nat) (psRev : List H.Val)
    (c : VInductCtor) (vals : List H.Val) : List H.Val :=
  packNRAux H M decl v psRev c.fields vals []

theorem packNRAux_length {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (decl : VInductDecl) (v : Nat → Nat) (psRev : List H.Val) :
    ∀ (fs : List VExpr) (vals acc : List H.Val),
      vals.length = fs.length → (packNRAux H M decl v psRev fs vals acc).length = acc.length +
        fs.length
  | [], [], acc, _ => by simp [packNRAux]
  | F :: rest, x :: xs, acc, h => by
    simp only [packNRAux, List.length_cons]
    have ih := packNRAux_length H M decl v psRev rest xs
      ((if decl.hasIndOcc F then H.empty else H.canon (evalExpr H M v (acc ++ psRev) F) x) :: acc)
      (Nat.succ.inj h)
    simp only [List.length_cons] at ih
    omega

theorem packNR_length {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (decl : VInductDecl) (v : Nat → Nat) (psRev : List H.Val)
    (c : VInductCtor) (vals : List H.Val) (h : vals.length = c.fields.length) :
    (packNR H M decl v psRev c vals).length = c.fields.length := by
  unfold packNR
  simpa using packNRAux_length H M decl v psRev c.fields vals [] h

/-- Pack recursive field values from `vals` into a branch map `f` over `branchSetOfCtor`
(used when `decl.level.eval v ≥ 1`). -/
@[expose] noncomputable def packBranch {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (decl : VInductDecl) (v : Nat → Nat) (psCanonRev : List H.Val)
    (c : VInductCtor) (vals : List H.Val) : H.Val :=
  let nrRev := packNR H M decl v psCanonRev c vals
  let B := branchSetOfCtor H M decl v psCanonRev c nrRev
  H.rawLam B fun b =>
    @dite _ (∃ (t : Nat) (ht : t < (decl.recFieldsOf c).length) (xs : List H.Val),
        let entry := (decl.recFieldsOf c)[t]
        let prevRev := nrRev.drop (c.fields.length - entry.1)
        IsCanonTuple H M v (prevRev ++ psCanonRev) entry.2.1 xs ∧
        b = H.pair (H.natVal t) (tupleIndicator H M v (prevRev ++ psCanonRev) entry.2.1 xs))
      (Classical.propDecidable _)
      (fun h =>
        let t := Classical.choose h
        let h1 := Classical.choose_spec h
        let ht := Classical.choose h1
        let h2 := Classical.choose_spec h1
        let xs := Classical.choose h2
        let entry := (decl.recFieldsOf c)[t]
        foldApps H (vals.getD entry.1 H.empty) xs)
      (fun _ => H.empty)

/-- Pack a complete W-type node `pair shape (packBranch ...)` for constructor `ci` of `I_d`
(`level ≥ 1`). -/
@[expose] noncomputable def packNode {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (decl : VInductDecl) (v : Nat → Nat) (psCanonRev : List H.Val)
    (d ci : Nat) (c : VInductCtor) (vals : List H.Val) : H.Val :=
  let nrRev := packNR H M decl v psCanonRev c vals
  H.pair (H.pair (H.pair (H.natVal d) (H.natVal ci)) (encodeList H nrRev))
    (packBranch H M decl v psCanonRev c vals)

/-- Key lookup equation for `packBranch`: reading branch `(t, tupleIndicator xs)` recovers
`foldApps vals[r] xs`! -/
theorem rawApp_packBranch {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {decl : VInductDecl} {v : Nat → Nat} {psCanonRev : List H.Val}
    {c : VInductCtor} {vals : List H.Val}
    {t : Nat} (ht : t < (decl.recFieldsOf c).length)
    {xs : List H.Val}
    (hxs : IsCanonTuple H M v
      ((packNR H M decl v psCanonRev c vals).drop (c.fields.length - (decl.recFieldsOf c)[t].1) ++
        psCanonRev) (decl.recFieldsOf c)[t].2.1 xs)
    (hdom : H.mem (tupleIndicator H M v
      ((packNR H M decl v psCanonRev c vals).drop (c.fields.length - (decl.recFieldsOf c)[t].1) ++
        psCanonRev) (decl.recFieldsOf c)[t].2.1 xs)
      (branchDom H M v
        ((packNR H M decl v psCanonRev c vals).drop (c.fields.length - (decl.recFieldsOf c)[t].1) ++
          psCanonRev) (decl.recFieldsOf c)[t].2.1)) :
    H.rawApp (packBranch H M decl v psCanonRev c vals)
      (H.pair (H.natVal t) (tupleIndicator H M v
        ((packNR H M decl v psCanonRev c vals).drop (c.fields.length - (decl.recFieldsOf c)[t].1) ++
          psCanonRev) (decl.recFieldsOf c)[t].2.1 xs)) =
    foldApps H (vals.getD (decl.recFieldsOf c)[t].1 H.empty) xs := by
  let nrRev := packNR H M decl v psCanonRev c vals
  let entry := (decl.recFieldsOf c)[t]
  let prevRev := nrRev.drop (c.fields.length - entry.1)
  let b := H.pair (H.natVal t) (tupleIndicator H M v (prevRev ++ psCanonRev) entry.2.1 xs)
  have hbMem : H.mem b (branchSetOfCtor H M decl v psCanonRev c nrRev) := by
    rw [branchSetOfCtor, mem_listUnion]
    refine ⟨_, List.mem_mapIdx.mpr ⟨t, ht, rfl⟩, H.mem_image.mpr ⟨_, hdom, rfl⟩⟩
  have hex : ∃ (t' : Nat) (ht' : t' < (decl.recFieldsOf c).length) (xs' : List H.Val),
      let e' := (decl.recFieldsOf c)[t']
      let pr' := nrRev.drop (c.fields.length - e'.1)
      IsCanonTuple H M v (pr' ++ psCanonRev) e'.2.1 xs' ∧
      b = H.pair (H.natVal t') (tupleIndicator H M v (pr' ++ psCanonRev) e'.2.1 xs') :=
    ⟨t, ht, xs, hxs, rfl⟩
  unfold packBranch
  rw [H.rawApp_rawLam hbMem, dite_eq_left hex]
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
  obtain ⟨htEqN, hIndEq⟩ := H.pair_inj hspec.2
  have htEq : t = Classical.choose hex := H.natVal_inj htEqN
  have hxsEq : ∀ (t' : Nat) (ht' : t' < (decl.recFieldsOf c).length) (xs' : List H.Val),
      t = t' →
      IsCanonTuple H M v (nrRev.drop (c.fields.length - (decl.recFieldsOf c)[t'].1) ++ psCanonRev)
        (decl.recFieldsOf c)[t'].2.1 xs' →
      tupleIndicator H M v (prevRev ++ psCanonRev) entry.2.1 xs =
        tupleIndicator H M v
          (nrRev.drop (c.fields.length - (decl.recFieldsOf c)[t'].1) ++ psCanonRev)
          (decl.recFieldsOf c)[t'].2.1 xs' →
      foldApps H (vals.getD (decl.recFieldsOf c)[t'].1 H.empty) xs' =
        foldApps H (vals.getD entry.1 H.empty) xs := by
    rintro t' ht' xs' rfl hxs' hIE
    have hxe := tupleIndicator_inj hxs hxs' hIE
    rw [hxe]
  exact hxsEq _ _ _ htEq hspec.1 hIndEq

/-- Find the index `t` in `decl.recFieldsOf c` whose field index equals `fi`. -/
@[expose] def findRecFieldIdx (decl : VInductDecl) (c : VInductCtor) (fi : Nat) : Option Nat :=
  let rec go (t : Nat) : List (Nat × List VExpr × Nat × List VExpr) → Option Nat
    | [] => none
    | entry :: rest => if entry.1 == fi then some t else go (t + 1) rest
  go 0 (decl.recFieldsOf c)

/-- Unpack full outermost-first field list `[f_0, ..., f_{F-1}]` from `(nrRev, childFn)`:
non-recursive fields come from `nrRev`, recursive fields rebuild curried lambdas calling
`childFn t ht xs*`! -/
@[expose] noncomputable def unpackFields {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (decl : VInductDecl) (v : Nat → Nat) (psCanonRev : List H.Val)
    (c : VInductCtor) (nrRev : List H.Val)
    (childFn : ∀ (t : Nat), t < (decl.recFieldsOf c).length → List H.Val → H.Val) :
    List H.Val :=
  let F := c.fields.length
  (List.range F).map fun i =>
    let fiExpr := c.fields.getD i (.sort .zero)
    if decl.hasIndOcc fiExpr then
      if decl.level.eval v = 0 then H.empty
      else
        match findRecFieldIdx decl c i with
        | some t =>
          if ht : t < (decl.recFieldsOf c).length then
            let entry := (decl.recFieldsOf c)[t]
            let prevRev := nrRev.drop (F - entry.1)
            curriedLam H M v (prevRev ++ psCanonRev) entry.2.1 fun ρ' =>
              let xs := canonTele H M v (prevRev ++ psCanonRev) entry.2.1
                (ρ'.take entry.2.1.length).reverse
              childFn t ht xs
          else H.empty
        | none => H.empty
    else
      nrRev.getD (F - 1 - i) H.empty

/-- Extend `M_ind` with semantic interpretations of all constructors of `decl`. -/
@[expose] noncomputable def addCtorsInterp {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M M_ind : ConstInterp H) (decl : VInductDecl) : ConstInterp H :=
  let findCtor (nm : VName) : Option (Nat × Nat) :=
    let rec goT (d : Nat) : List VInductType → Option (Nat × Nat)
      | [] => none
      | it :: rest =>
        let rec goC (ci : Nat) : List VInductCtor → Option (Nat × Nat)
          | [] => goT (d + 1) rest
          | c :: cs => if c.name == nm then some (d, ci) else goC (ci + 1) cs
        goC 0 it.ctors
    goT 0 decl.types
  ⟨fun nm us =>
    match findCtor nm with
    | some (d, ci) =>
      match decl.types[d]? with
      | some it =>
        match it.ctors[ci]? with
        | some c =>
          let v := fun i => us.getD i 0
          curriedLam H M_ind v [] (decl.params ++ c.fields) fun fullRev =>
            if decl.level.eval v = 0 then H.empty
            else
              let psRev := fullRev.drop c.fields.length
              let psCanon := canonTele H M v [] decl.params psRev.reverse
              let vals := (fullRev.take c.fields.length).reverse
              packNode H M decl v psCanon.reverse d ci c vals
        | none => M_ind.val nm us
      | none => M_ind.val nm us
    | none => M_ind.val nm us⟩

end

end LeanQbe.T.Examples.LeanKernel.Spec.Model
