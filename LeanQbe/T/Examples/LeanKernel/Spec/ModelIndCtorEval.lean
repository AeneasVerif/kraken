/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.ModelIndCtorTyping

/-!
# Constructor Packing Soundness & `addCtorsInterp` Model Preservation (`Spec/ModelIndCtorEval`)

Proves (`0` `sorry`, `<= std3`):
1. `semTyped_congr_env_const`, `defEqSubtermOk_addConstRaw_fresh`, `defEqSubtermOk_addIndTypes`:
   `DefEqSubtermOk` transfers across fresh constant extensions and `decl.addIndTypes`.
2. `recFieldsOf_spec`, `vCtorFieldsWFB_getElem`, `validNR_recField_w2_isSetoid`:
   exact lookup and `W2` branch-domain lemmas for recursive fields.
3. `ctor_pack_sound`: for any constructor `c` of `decl` and equivalent parameter/field tuples,
   - `packNR` is invariant and satisfies `ValidNR`,
   - `c.indices` canonicalize identically to the `nrRev`-evaluated indices,
   - for `level ≥ 1`: `packNode` is invariant, satisfies `ValidNode`, and lies in `indFamilyX`,
   - for `level = 0`: `Nonempty (PropNode ...)` holds and `indFamilyX = H.propTrue`.
4. `ctor_typing_ok`: every constructor in `addCtorsInterp` satisfies its semantic type!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.Model

open LeanQbe.T.Examples.LeanKernel.Spec

public section

/-! ## 1. `DefEqSubtermOk` Monotonicity & Helper Lemmas -/

theorem semTyped_congr_env_const {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {env env' : VEnv} {M M' : ConstInterp H} {v : Nat → Nat}
    (hconst : ∀ c, (env.constants c).isSome = true → env'.constants c = env.constants c)
    (hM : ∀ c us, (env.constants c).isSome = true → M'.val c us = M.val c us)
    (huses : EnvUsesOnlyDeclared env) :
    ∀ {e : VExpr} {ρ1 ρ2 ρT : List H.Val} {T : H.Val},
      e.hasConst (fun n => (env.constants n).isNone) = false →
      SemTyped H env M v ρ1 ρ2 ρT e T →
      SemTyped H env' M' v ρ1 ρ2 ρT e T := by
  have heval : ∀ (x : VExpr) (ρ : List H.Val),
      x.hasConst (fun n => (env.constants n).isNone) = false →
      evalExpr H M' v ρ x = evalExpr H M v ρ x := fun x ρ hno =>
    evalExpr_hasConst_false H v hno (fun c us hc => by
      have h1 : (env.constants c).isSome = true := by
        cases h0 : env.constants c <;> simp_all
      exact hM c us h1) ρ
  intro e
  induction e with
  | bvar _ => intro _ _ _ _ _ h; exact h
  | sort _ => intros; trivial
  | const c ls =>
    intro _ _ _ T hno h
    simp only [VExpr.hasConst] at hno
    have hsome : (env.constants c).isSome = true := by
      cases h0 : env.constants c <;> simp_all
    simp only [SemTyped] at h ⊢
    rw [hconst c hsome]
    cases hc : env.constants c with
    | none => rw [hc] at hsome; cases hsome
    | some ci =>
      rw [hc] at h
      dsimp only at h ⊢
      have hciNo : (ci.type.instL ls).hasConst (fun n => (env.constants n).isNone) = false := by
        rw [hasConst_instL]; exact huses.1 c ci hc
      rw [heval _ [] hciNo]
      exact h
  | lam _ _ => intros; trivial
  | forallE A B _ ihB =>
    intro ρ1 ρ2 ρT _ hno ⟨hA, hAS, hB⟩
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hno
    simp only [SemTyped]
    rw [heval A ρ1 hno.1, heval A ρ2 hno.1]
    refine ⟨hA, hAS, fun x1 x2 hx12 => ?_⟩
    obtain ⟨T_B, h2B, hTB⟩ := hB x1 x2 hx12
    exact ⟨T_B, h2B, ihB hno.2 hTB⟩
  | app f a ihf iha =>
    intro ρ1 ρ2 ρT _ hno ⟨A, B, hR, hT, hf, ha, hsf, hsa⟩
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hno
    simp only [SemTyped]
    rw [heval f ρ1 hno.1, heval f ρ2 hno.1, heval a ρ1 hno.2, heval a ρ2 hno.2]
    exact ⟨A, B, hR, hT, hf, ha, ihf hno.1 hsf, iha hno.2 hsa⟩

theorem defEqSubtermOk_addConstRaw_fresh {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env : VEnv} {M M' : ConstInterp H}
    {name : VName} {ci : VConstant}
    (huses : EnvUsesOnlyDeclared env) (hfresh : env.constants name = none)
    (hbud : ∀ df us, env.defeqs df → bud'.okDefEq df us → bud.okDefEq df us)
    (hM : ∀ c us, (env.constants c).isSome = true → M'.val c us = M.val c us)
    (hsub : DefEqSubtermOk H bud env M) :
    DefEqSubtermOk H bud' (env.addConstRaw name ci) M' := by
  intro df us hdf hlen hok
  have hconst : ∀ c, (env.constants c).isSome = true →
      (env.addConstRaw name ci).constants c = env.constants c := fun c hc => by
    have hne : c ≠ name := fun heq => by rw [heq, hfresh] at hc; cases hc
    simp [VEnv.addConstRaw, hne]
  have ⟨hl, hr⟩ := hsub df us hdf hlen (hbud df us hdf hok)
  have ⟨hnl, hnr, hnt⟩ := huses.2 df hdf
  have hTeq : evalExpr H M' (fun i => us.getD i 0) [] df.type =
      evalExpr H M (fun i => us.getD i 0) [] df.type :=
    evalExpr_hasConst_false H _ hnt (fun c us' hc =>
      hM c us' (by cases h0 : env.constants c <;> simp_all)) []
  dsimp only
  rw [hTeq]
  exact ⟨semTyped_congr_env_const hconst hM huses hnl hl,
    semTyped_congr_env_const hconst hM huses hnr hr⟩

theorem defEqSubtermOk_addIndTypes {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop}
    {X : Nat → List Nat → List H.Val → List H.Val → H.Val}
    (huses : EnvUsesOnlyDeclared env) (hwf : decl.WF env)
    (hsub : DefEqSubtermOk H bud env M) :
    DefEqSubtermOk H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env)
      (addIndTypesInterp H M decl X) := by
  intro df us hdf hlen hok
  have hconst : ∀ c, (env.constants c).isSome = true →
      (decl.addIndTypes env).constants c = env.constants c := fun c hc => by
    have hno : decl.indNames.contains c = false := by
      cases h0 : decl.indNames.contains c with
      | false => rfl
      | true =>
        have hmem : c ∈ decl.allDeclaredNames := by
          simp only [VInductDecl.allDeclaredNames, List.mem_append]
          exact Or.inl (Or.inl (List.contains_iff_mem.mp h0))
        rw [hwf.names_fresh c hmem] at hc; cases hc
    exact addIndTypes_lookup_none_of_not_ind hno
  have hMeq : ∀ c us', (env.constants c).isSome = true →
      (addIndTypesInterp H M decl X).val c us' = M.val c us' := fun c us' hc => by
    have hno : decl.indNames.contains c = false := by
      cases h0 : decl.indNames.contains c with
      | false => rfl
      | true =>
        have hmem : c ∈ decl.allDeclaredNames := by
          simp only [VInductDecl.allDeclaredNames, List.mem_append]
          exact Or.inl (Or.inl (List.contains_iff_mem.mp h0))
        rw [hwf.names_fresh c hmem] at hc; cases hc
    exact addIndTypesInterp_old hno
  have hdf' : env.defeqs df := by
    unfold VInductDecl.addIndTypes at hdf
    suffices ∀ (ts : List VInductType) (acc : VEnv),
        (ts.foldl (fun a it => a.addConstRaw it.name ⟨decl.uvars, decl.indTypeExpr it⟩)
          acc).defeqs df → acc.defeqs df from this decl.types env hdf
    intro ts
    induction ts with
    | nil => intro _ h; exact h
    | cons _ _ ih => intro acc h; exact ih (acc.addConstRaw _ _) h
  have hok' : bud.okDefEq df us := hok
  have ⟨hl, hr⟩ := hsub df us hdf' hlen hok'
  have ⟨hnl, hnr, hnt⟩ := huses.2 df hdf'
  have hTeq : evalExpr H (addIndTypesInterp H M decl X) (fun i => us.getD i 0) [] df.type =
      evalExpr H M (fun i => us.getD i 0) [] df.type :=
    evalExpr_hasConst_false H _ hnt (fun c us' hc =>
      hMeq c us' (by cases h0 : env.constants c <;> simp_all)) []
  dsimp only
  rw [hTeq]
  exact ⟨semTyped_congr_env_const hconst hMeq huses hnl hl,
    semTyped_congr_env_const hconst hMeq huses hnr hr⟩

theorem ctxRel_drop {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {n : Nat} {Γ : List VExpr} {ρ1 ρ2 : List H.Val},
      CtxRel H M v Γ ρ1 ρ2 →
      CtxRel H M v (Γ.drop n) (ρ1.drop n) (ρ2.drop n)
  | 0, _, _, _, h => h
  | _ + 1, [], _, _, .nil => .nil
  | n + 1, _ :: _, _ :: _, _ :: _, .cons htl _ _ _ => ctxRel_drop (n := n) htl

theorem teleRel_getElem_sEq {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {ρ1 ρ2 : List H.Val} {tele : List VExpr} {xs ys : List H.Val},
      TeleRel H M v ρ1 ρ2 tele xs ys →
      ∀ (i : Nat) (hi : i < tele.length),
        H.IsSetoid (evalExpr H M v ((xs.take i).reverse ++ ρ1) tele[i]) ∧
        H.sEq (evalExpr H M v ((xs.take i).reverse ++ ρ1) tele[i])
          (xs.getD i H.empty) (ys.getD i H.empty) := by
  intro ρ1 ρ2 tele xs ys h
  induction h with
  | nil => intro i hi; cases hi
  | @cons ρ1 ρ2 A rest x y xs ys hAeq hAS hx _ ih =>
    intro i hi
    cases i with
    | zero => exact ⟨hAS, by simpa [List.getD] using hx⟩
    | succ k =>
      have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
      have h1 := ih k hk
      simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc, List.getD] using h1

theorem bvars_length (n k : Nat) : (VExpr.bvars n k).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ m ih => simp [VExpr.bvars, ih]

theorem evalExpr_apps_foldApps {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) (ρ : List H.Val) (f : VExpr) (args : List VExpr) :
    evalExpr H M v ρ (VExpr.apps f args) =
      foldApps H (evalExpr H M v ρ f) (args.map (evalExpr H M v ρ)) := by
  rw [evalExpr_apps]
  suffices ∀ (acc : H.Val) (as : List VExpr),
      as.foldl (fun a e => H.rawApp a (evalExpr H M v ρ e)) acc =
      foldApps H acc (as.map (evalExpr H M v ρ)) from this _ args
  intro acc as
  induction as generalizing acc with
  | nil => rfl
  | cons a rest ih => simp [List.foldl_cons, List.map_cons, foldApps_cons, ih]

theorem rawLam_congr_dom {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {A1 A2 : H.Val} {f1 f2 : H.Val → H.Val}
    (hA : A1 = A2) (hf : ∀ x, H.mem x A1 → f1 x = f2 x) :
    H.rawLam A1 f1 = H.rawLam A2 f2 := by
  subst hA; exact H.rawLam_congr hf

theorem recFieldsOf_spec (decl : VInductDecl) (c : VInductCtor) :
    ∀ (t : Nat) (ht : t < (decl.recFieldsOf c).length),
      let entry := (decl.recFieldsOf c)[t]
      ∃ hfi : entry.1 < c.fields.length,
        decl.hasIndOcc c.fields[entry.1] = true ∧
        decl.parseRecField entry.1 c.fields[entry.1] = some (entry.2.1, entry.2.2.1, entry.2.2.2) :=
          by
  unfold VInductDecl.recFieldsOf
  suffices ∀ (base : Nat) (fs : List VExpr) (e : Nat × List VExpr × Nat × List VExpr),
      e ∈ VInductDecl.recFieldsOf.go decl base fs →
      base ≤ e.1 ∧ ∃ hrel : e.1 - base < fs.length,
        decl.hasIndOcc fs[e.1 - base] = true ∧
        decl.parseRecField e.1 fs[e.1 - base] = some (e.2.1, e.2.2.1, e.2.2.2) by
    intro t ht
    obtain ⟨_, hrel, hocc, hparse⟩ := this 0 c.fields _ (List.getElem_mem ht)
    exact ⟨by simpa using hrel, by simpa using hocc, by simpa using hparse⟩
  intro base fs
  induction fs generalizing base with
  | nil => intro _ h; cases h
  | cons f rest ih =>
    intro e he
    simp only [VInductDecl.recFieldsOf.go] at he
    have hfromRest : e ∈ VInductDecl.recFieldsOf.go decl (base + 1) rest →
        base ≤ e.1 ∧ ∃ hrel : e.1 - base < (f :: rest).length,
          decl.hasIndOcc (f :: rest)[e.1 - base] = true ∧
          decl.parseRecField e.1 (f :: rest)[e.1 - base] = some (e.2.1, e.2.2.1, e.2.2.2) := by
      intro hmem
      obtain ⟨hle, hrel, ho, hpr⟩ := ih (base + 1) e hmem
      have hrel' : e.1 - base < (f :: rest).length := by simp only [List.length_cons]; omega
      have hs : e.1 - base = (e.1 - (base + 1)) + 1 := by omega
      refine ⟨by omega, hrel', ?_, ?_⟩
      · simp only [hs, List.getElem_cons_succ]; exact ho
      · simp only [hs, List.getElem_cons_succ]; exact hpr
    by_cases hocc : decl.hasIndOcc f = true
    · simp only [hocc, ↓reduceIte] at he
      cases hp : decl.parseRecField base f with
      | none => rw [hp] at he; exact hfromRest he
      | some res =>
        rcases res with ⟨recArgs, j, recIdxs⟩
        rw [hp] at he
        rcases List.mem_cons.mp he with rfl | htl
        · exact ⟨Nat.le_refl _, by simp, by simpa using hocc, by simpa using hp⟩
        · exact hfromRest htl
    · have hno : decl.hasIndOcc f = false := by
        cases h0 : decl.hasIndOcc f with | false => rfl | true => exact False.elim (hocc h0)
      simp only [hno, Bool.false_eq_true, ↓reduceIte] at he
      exact hfromRest he

/-- Extract the exact `HasTypeB` derivation for field `fi` from `VCtorFieldsWFB`. -/
theorem vCtorFieldsWFB_getElem {InBound : Nat → Prop} {bud : VBudget} {decl : VInductDecl}
    {env : VEnv} {v : Nat → Nat} :
    ∀ {fi0 : Nat} {Γ fields : List VExpr} {sorts : List VLevel},
      VCtorFieldsWFB InBound bud decl env v fi0 Γ fields sorts →
      ∀ (k : Nat) (hk : k < fields.length),
        ∃ (hkS : k < sorts.length) (_ : InBound (sorts[k].eval v)),
          HasTypeB InBound bud env decl.uvars v ((fields.take k).reverse ++ Γ)
            fields[k] (.sort sorts[k]) := by
  intro fi0 Γ fields sorts h
  induction h with
  | nil => intro k hk; cases hk
  | @cons fi Γ0 F rest s ss _ _ hBs hF _ _ ih =>
    intro k hk
    cases k with
    | zero => exact ⟨Nat.zero_lt_succ _, hBs, hF⟩
    | succ m =>
      obtain ⟨hmS, hBsm, hFm⟩ := ih m (Nat.lt_of_succ_lt_succ hk)
      refine ⟨Nat.succ_lt_succ hmS, hBsm, ?_⟩
      simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc] using hFm

theorem teleRel_trans {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {ρ1 ρ2 ρ3 : List H.Val} {tele : List VExpr} {xs ys zs : List H.Val},
      TeleRel H M v ρ1 ρ2 tele xs ys →
      TeleRel H M v ρ2 ρ3 tele ys zs →
      TeleRel H M v ρ1 ρ3 tele xs zs
  | _, _, _, [], _, _, _, .nil, .nil => .nil
  | _, _, _, _ :: _, _ :: _, _ :: _, _ :: _, .cons hA1 hS1 hx1 htl1, .cons hA2 _ hx2 htl2 =>
    .cons (hA1.trans hA2) hS1 (hS1.sEq_trans hx1 (hA1.symm ▸ hx2)) (teleRel_trans htl1 htl2)

theorem evalExpr_const_indLvls {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (decl : VInductDecl) {us : List Nat} (hlen : us.length = decl.uvars)
    (ρ : List H.Val) (nm : VName) :
    evalExpr H M (fun i => us.getD i 0) ρ (.const nm decl.indLvls) = M.val nm us := by
  simp only [evalExpr, VInductDecl.indLvls, VLevel.params]
  congr 1
  apply List.ext_getElem (by simp [hlen])
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_range, VLevel.eval, List.getD,
    List.getElem?_eq_getElem hi2, Option.getD_some]

theorem teleRel_congr_M {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M1 M2 : ConstInterp H} {v : Nat → Nat} :
    ∀ {ρ1 ρ2 : List H.Val} {tele : List VExpr} {xs ys : List H.Val},
      (∀ e ∈ tele, ∀ ρ, evalExpr H M1 v ρ e = evalExpr H M2 v ρ e) →
      TeleRel H M1 v ρ1 ρ2 tele xs ys →
      TeleRel H M2 v ρ1 ρ2 tele xs ys
  | _, _, [], _, _, _, .nil => .nil
  | ρ1, ρ2, A :: rest, _ :: _, _ :: _, hM, .cons hA hAS hx htl =>
    .cons (by rw [← hM A (List.mem_cons_self), ← hM A (List.mem_cons_self)]; exact hA)
      (by rw [← hM A (List.mem_cons_self)]; exact hAS)
      (by rw [← hM A (List.mem_cons_self)]; exact hx)
      (teleRel_congr_M (fun e he => hM e (List.mem_cons_of_mem _ he)) htl)

theorem isDefEqB_addIndTypes {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {decl : VInductDecl} {okInd : List Nat → Prop}
    (hwf : decl.WF env) {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqB InBound bud env U v Γ e1 e2 T) :
    IsDefEqB InBound (addIndTypesBudget bud decl okInd) (decl.addIndTypes env) U v Γ e1 e2 T := by
  have hconst : ∀ c ci, env.constants c = some ci →
      (decl.addIndTypes env).constants c = some ci ∧ decl.indNames.contains c = false := by
    intro c ci hc
    have hno : decl.indNames.contains c = false := by
      cases h0 : decl.indNames.contains c with
      | false => rfl
      | true =>
        have hmem : c ∈ decl.allDeclaredNames := by
          simp only [VInductDecl.allDeclaredNames, List.mem_append]
          exact Or.inl (Or.inl (List.contains_iff_mem.mp h0))
        rw [hwf.names_fresh c hmem] at hc; cases hc
    exact ⟨by rw [addIndTypes_lookup_none_of_not_ind hno, hc], hno⟩
  have hdefeq : ∀ df, env.defeqs df → (decl.addIndTypes env).defeqs df := by
    intro df hdf
    unfold VInductDecl.addIndTypes
    suffices ∀ (ts : List VInductType) (acc : VEnv),
        acc.defeqs df →
        (ts.foldl (fun a it =>
          a.addConstRaw it.name ⟨decl.uvars, decl.indTypeExpr it⟩) acc).defeqs df from
      this decl.types env hdf
    intro ts
    induction ts with
    | nil => intro _ h0; exact h0
    | cons _ _ ih => intro acc h0; exact ih (acc.addConstRaw _ _) h0
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF hw1 hw2 heq hBs => exact .sortDF hw1 hw2 heq hBs
  | constDF hc hl1 hl2 hw1 hw2 heq hok =>
    obtain ⟨hc', hno⟩ := hconst _ _ hc
    refine .constDF hc' hl1 hl2 hw1 hw2 heq ?_
    dsimp only [addIndTypesBudget]
    rw [ite_eq_right (fun hmem => by rw [hno] at hmem; cases hmem)]
    exact hok
  | appDF _ _ ihf iha => exact .appDF ihf iha
  | lamDF hBu _ _ ihA ihb => exact .lamDF hBu ihA ihb
  | forallEDF hBu hBw _ _ ihA ihB => exact .forallEDF hBu hBw ihA ihB
  | defeq hBu _ _ ihAB ihe => exact .defeq hBu ihAB ihe
  | beta hBu _ _ _ ihA ihb iha => exact .beta hBu ihA ihb iha
  | eta hBu _ _ ihf ihA => exact .eta hBu ihf ihA
  | proofIrrel _ _ _ ihP ih1 ih2 => exact .proofIrrel ihP ih1 ih2
  | extra hdf hlen hwfL hok => exact .extra (hdefeq _ hdf) hlen hwfL hok

theorem vTelescopeWFB_addIndTypes {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {decl : VInductDecl} {okInd : List Nat → Prop}
    (hwf : decl.WF env) {U : Nat} {v : Nat → Nat} {Γ tele : List VExpr}
    (h : VTelescopeWFB InBound bud env U v Γ tele) :
    VTelescopeWFB InBound (addIndTypesBudget bud decl okInd) (decl.addIndTypes env) U v Γ tele := by
  induction h with
  | nil => exact .nil
  | cons hBu hA _ ih => exact .cons hBu (isDefEqB_addIndTypes hwf hA) ih

/-- Every `tupleIndicator` of a canonical tuple belongs to `branchDom` whenever `curriedPi ...
(sTotal semW2)`
is a setoid. -/
theorem tupleIndicator_mem_branchDom {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} {ρ : List H.Val} {tele : List VExpr} {xs : List H.Val}
    (hPiS : H.IsSetoid (curriedPi H M v ρ tele fun _ => H.sTotal (semW2 H)))
    (hxs : IsCanonTuple H M v ρ tele xs) :
    H.mem (tupleIndicator H M v ρ tele xs) (branchDom H M v ρ tele) := by
  rw [branchDom, H.mem_sep]
  refine ⟨curriedLam_mem_curriedPi_sTotal_of_isSetoid hPiS fun _ => ?_, xs, hxs, rfl⟩
  split
  · exact singleton_empty_mem_semW2 H
  · exact empty_mem_semW2 H

/-- Every `ValidNR` at `level = lev + 1` makes `curriedPi ... recArgs (sTotal semW2)` a setoid
for every recursive field `t` of `c`. -/
theorem validNR_recField_w2_isSetoid {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us.length = decl.uvars) (hok : okInd us)
    {lev : Nat} (hlevEq : decl.level.eval (fun i => us.getD i 0) = lev + 1)
    {d : Nat} (hd : d < decl.types.length)
    {ci : Nat} (hci : ci < decl.types[d].ctors.length)
    {ps nrRev : List H.Val}
    (hps : TeleRel H M (fun i => us.getD i 0) [] [] decl.params ps ps)
    (hnr : ValidNR H M decl (fun i => us.getD i 0) ps.reverse decl.types[d].ctors[ci] nrRev)
    {t : Nat} (ht : t < (decl.recFieldsOf decl.types[d].ctors[ci]).length) :
    let v := fun i => us.getD i 0
    let c := decl.types[d].ctors[ci]
    let entry := (decl.recFieldsOf c)[t]
    H.IsSetoid (curriedPi H M v (nrRev.drop (c.fields.length - entry.1) ++ ps.reverse)
      entry.2.1 fun _ => H.sTotal (semW2 H)) := by
  intro v c entry
  let M_w2 := addIndTypesInterp H M decl (totalFamilyX H decl (semW2 H))
  let env1 := decl.addIndTypes env
  let bud1 := addIndTypesBudget bud decl okInd
  have hlevB : InBound (lev + 1) := hlevEq ▸ (hwfb.ok_valid us hlen hok).1
  have hG := H.groth_U (lev + 1) (Nat.succ_pos lev) hlevB
  have hParamsNo : ∀ A ∈ decl.params, decl.hasIndOcc A = false := fun A hA =>
    hasConst_mono (q := fun n => (env.constants n).isNone) (fun n hn => by
      have hmem : n ∈ decl.allDeclaredNames := by
        simp only [VInductDecl.allDeclaredNames, List.mem_append]
        exact Or.inl (Or.inl (List.contains_iff_mem.mp hn))
      rw [hwfb.wf.names_fresh n hmem]; rfl)
      (vTelescopeWF_usesOnlyDeclared huses (fun _ h => False.elim (List.not_mem_nil h))
        hwfb.wf.params_wf A hA)
  have hM2p : CtxRel H M_w2 v decl.params.reverse ps.reverse ps.reverse := by
    have h1 : CtxRel H M v decl.params.reverse ps.reverse ps.reverse := by
      have h0 := hps.toCtxRel .nil
      simp only [List.append_nil] at h0
      exact h0
    suffices ∀ {Γ : List VExpr} {ρ1 ρ2 : List H.Val},
        (∀ A ∈ Γ, decl.hasIndOcc A = false) →
        CtxRel H M v Γ ρ1 ρ2 → CtxRel H M_w2 v Γ ρ1 ρ2 from
      this (fun A hA => hParamsNo A (List.mem_reverse.mp hA)) h1
    intro Γ ρ1 ρ2 hno hctx
    induction hctx with
    | nil => exact .nil
    | cons _ hA hS hx ih =>
      have hAno := hno _ List.mem_cons_self
      exact .cons (ih fun B hB => hno B (List.mem_cons_of_mem _ hB))
        (by rw [evalExpr_addIndTypesInterp_noOcc _ _ hAno,
          evalExpr_addIndTypesInterp_noOcc _ _ hAno]; exact hA)
        (by rw [evalExpr_addIndTypesInterp_noOcc _ _ hAno]; exact hS)
        (by rw [evalExpr_addIndTypesInterp_noOcc _ _ hAno]; exact hx)
  have hcf := ((hwfb.ok_valid us hlen hok).2.2.2 decl.types[d] (List.getElem_mem hd)
    c (List.getElem_mem hci)).1
  have hsd := ctorFields_w2_sound hcl huses hM hwfb hlen hok hlevEq hps
    0 decl.params.reverse c.fields c.fieldSorts (H.singleton H.empty) (fun _ => True) hcf
    (hG.singleton_mem hG.2.1)
    (fun e => by
      rw [H.mem_singleton]
      constructor
      · rintro rfl; exact ⟨[], rfl, trivial, rfl⟩
      · rintro ⟨pre, h0, _, rfl⟩; cases pre with | nil => rfl | cons _ _ => cases h0)
    (fun pre h0 _ => by cases pre with | nil => exact hM2p | cons _ _ => cases h0)
  have hctxFull := (hsd.2.2 nrRev (by simpa using hnr.1) trivial hnr.2).1
  obtain ⟨hfi, _, hparse⟩ := recFieldsOf_spec decl c t ht
  obtain ⟨hjLt, hRecArgsNo, hFeq, hRecIdxsLen, _⟩ := parseRecField_spec hparse
  obtain ⟨_, hBs, hFty⟩ := vCtorFieldsWFB_getElem hcf entry.1 hfi
  have hdropCtx : (c.fields.reverse ++ decl.params.reverse).drop (c.fields.length - entry.1) =
      (c.fields.take entry.1).reverse ++ decl.params.reverse := by
    rw [List.drop_append_of_le_length (by simp), List.drop_reverse,
      Nat.sub_sub_self (Nat.le_of_lt hfi)]
  have hdropNR : (nrRev ++ ps.reverse).drop (c.fields.length - entry.1) =
      nrRev.drop (c.fields.length - entry.1) ++ ps.reverse :=
    List.drop_append_of_le_length (by rw [hnr.1]; exact Nat.sub_le _ _)
  have hctxFi : CtxRel H M_w2 v ((c.fields.take entry.1).reverse ++ decl.params.reverse)
      (nrRev.drop (c.fields.length - entry.1) ++ ps.reverse)
      (nrRev.drop (c.fields.length - entry.1) ++ ps.reverse) := by
    have h := ctxRel_drop (n := c.fields.length - entry.1) hctxFull
    rwa [hdropCtx, hdropNR] at h
  have hMw2 : EnvModel H bud1 env1 M_w2 :=
    envModel_addIndTypes_total hcl huses hM hwfb fun us' _ _ hpos hb =>
      semW2_mem_groth (H.groth_U _ hpos hb)
  have hFsd := (hFty.sound (VInductDecl.closed_addIndTypes hcl hwfb.wf.synth_closed) hMw2
    hctxFi).2.2
  rw [evalExpr_sort_inBound H M_w2 v _ _ hBs, H.sEq_USetoid] at hFsd
  have hFS := H.isSetoid_of_mem_USetoid hFsd.1
  rw [hFeq, evalExpr_foralls] at hFS
  have hEqPi : curriedPi H M_w2 v (nrRev.drop (c.fields.length - entry.1) ++ ps.reverse) entry.2.1
      (fun ρ' => evalExpr H M_w2 v ρ' (VExpr.apps (.const decl.types[entry.2.2.1].name decl.indLvls)
        (VExpr.bvars decl.numParams (entry.1 + entry.2.1.length) ++ entry.2.2.2))) =
      curriedPi H M v (nrRev.drop (c.fields.length - entry.1) ++ ps.reverse) entry.2.1
        (fun _ => H.sTotal (semW2 H)) := by
    have hret : ∀ ρ',
        H.IsSetoid (evalExpr H M_w2 v ρ' (VExpr.apps (.const decl.types[entry.2.2.1].name
          decl.indLvls)
          (VExpr.bvars decl.numParams (entry.1 + entry.2.1.length) ++ entry.2.2.2))) →
        evalExpr H M_w2 v ρ' (VExpr.apps (.const decl.types[entry.2.2.1].name decl.indLvls)
          (VExpr.bvars decl.numParams (entry.1 + entry.2.1.length) ++ entry.2.2.2)) =
          H.sTotal (semW2 H) := by
      intro ρ' hS'
      rw [evalExpr_apps_foldApps, evalExpr_const_indLvls H M_w2 decl hlen] at hS' ⊢
      have hfindJ : decl.findIndIdx decl.types[entry.2.2.1].name = some entry.2.2.1 :=
        findIndIdx_getElem hwfb.wf hjLt
      have hgetJ : decl.types[entry.2.2.1]? = some decl.types[entry.2.2.1] :=
        List.getElem?_eq_getElem hjLt
      have hHead : M_w2.val decl.types[entry.2.2.1].name us =
          curriedLam H M v [] (decl.params ++ decl.types[entry.2.2.1].indices) (fun fullRev =>
            totalFamilyX H decl (semW2 H) entry.2.2.1 us
              (fullRev.drop decl.types[entry.2.2.1].indices.length)
              (fullRev.take decl.types[entry.2.2.1].indices.length)) := by
        dsimp only [M_w2, addIndTypesInterp]
        rw [hfindJ]; dsimp only; rw [hgetJ]
      rw [hHead] at hS' ⊢
      have hlenA : ((VExpr.bvars decl.numParams (entry.1 + entry.2.1.length) ++ entry.2.2.2).map
          (evalExpr H M_w2 v ρ')).length = (decl.params ++
            decl.types[entry.2.2.1].indices).length := by
        rw [List.length_map, List.length_append, bvars_length, List.length_append]
        exact congrArg (decl.params.length + ·) hRecIdxsLen
      have hPwf := (hwfb.ok_valid us hlen hok).2.1
      have hIwf := (hwfb.ok_valid us hlen hok).2.2.1 decl.types[entry.2.2.1] (List.getElem_mem hjLt)
      have hcomb := vTelescopeWFB_append hPwf (by simpa using hIwf)
      have hinv := isSetoid_foldApps_curriedLam_inv hlenA
        (fun k hk xs hxs => (hcomb.sound hcl hM k hk .nil hxs).2) hS'
      rw [hinv.2]
      dsimp only [totalFamilyX]
      rw [ite_eq_right (by change decl.level.eval (fun i => us.getD i 0) ≠ 0; omega)]
    have hEq1 := curriedPi_eq_const_of_isSetoid hFS hret
    suffices ∀ {ts : List VExpr} {ρ0 : List H.Val} {B : List H.Val → H.Val},
        (∀ e ∈ ts, decl.hasIndOcc e = false) →
        curriedPi H M_w2 v ρ0 ts B = curriedPi H M v ρ0 ts B from
      hEq1.trans (this hRecArgsNo)
    intro ts
    induction ts with
    | nil => intro _ _ _; rfl
    | cons A rs ih =>
      intro ρ0 B hno
      simp only [curriedPi]
      rw [evalExpr_addIndTypesInterp_noOcc v ρ0 (hno A List.mem_cons_self)]
      congr 1; funext x
      exact ih (fun e he => hno e (List.mem_cons_of_mem _ he))
  rwa [← hEqPi]

/-! ## 2. Constructor Packing Soundness (`ctor_pack_sound`) -/

/-- Helper: given a recursive field `t` of `c` and `xs` canonical for `recArgs`, extract
semantic equality `H.sEq (indFamilyX H M decl j us psCanon.reverse idxsCanon.reverse)
(foldApps fs1[fi] xs) (foldApps fs2[fi] xs)` and idempotency of `idxsCanon`. -/
private theorem ctor_recField_step {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us.length = decl.uvars) (hok : okInd us)
    {d : Nat} (hd : d < decl.types.length)
    {ci : Nat} (hci : ci < decl.types[d].ctors.length)
    {ps1 ps2 fs1 fs2 : List H.Val}
    (hps : TeleRel H M (fun i => us.getD i 0) [] [] decl.params ps1 ps2)
    (hfs : TeleRel H (addIndTypesInterp H M decl (indFamilyX H M decl))
      (fun i => us.getD i 0) ps1.reverse ps2.reverse decl.types[d].ctors[ci].fields fs1 fs2)
    (htot1 : CtxRel H (addIndTypesInterp H M decl (totalFamilyXAt H M decl))
      (fun i => us.getD i 0)
      (decl.types[d].ctors[ci].fields.reverse ++ decl.params.reverse)
      (fs1.reverse ++ ps1.reverse)
      (packNR H M decl (fun i => us.getD i 0)
        (canonTele H M (fun i => us.getD i 0) [] decl.params ps1).reverse
        decl.types[d].ctors[ci] fs1 ++
        (canonTele H M (fun i => us.getD i 0) [] decl.params ps1).reverse))
    (htot2 : CtxRel H (addIndTypesInterp H M decl (totalFamilyXAt H M decl))
      (fun i => us.getD i 0)
      (decl.types[d].ctors[ci].fields.reverse ++ decl.params.reverse)
      (fs2.reverse ++ ps2.reverse)
      (packNR H M decl (fun i => us.getD i 0)
        (canonTele H M (fun i => us.getD i 0) [] decl.params ps1).reverse
        decl.types[d].ctors[ci] fs1 ++
        (canonTele H M (fun i => us.getD i 0) [] decl.params ps1).reverse))
    {t : Nat} (ht : t < (decl.recFieldsOf decl.types[d].ctors[ci]).length)
    {xs : List H.Val}
    (hxs : IsCanonTuple H M (fun i => us.getD i 0)
      ((packNR H M decl (fun i => us.getD i 0)
        (canonTele H M (fun i => us.getD i 0) [] decl.params ps1).reverse
        decl.types[d].ctors[ci] fs1).drop
          (decl.types[d].ctors[ci].fields.length -
            (decl.recFieldsOf decl.types[d].ctors[ci])[t].1) ++
        (canonTele H M (fun i => us.getD i 0) [] decl.params ps1).reverse)
      (decl.recFieldsOf decl.types[d].ctors[ci])[t].2.1 xs) :
    let v := fun i => us.getD i 0
    let c := decl.types[d].ctors[ci]
    let psCanon := canonTele H M v [] decl.params ps1
    let nrRev := packNR H M decl v psCanon.reverse c fs1
    let entry := (decl.recFieldsOf c)[t]
    let prevRev := nrRev.drop (c.fields.length - entry.1)
    let j := entry.2.2.1
    let itJ := decl.types.getD j ⟨.anonymous, [], []⟩
    let idxsCanon := canonTele H M v psCanon.reverse itJ.indices
      (entry.2.2.2.map (evalExpr H M v (xs.reverse ++ prevRev ++ psCanon.reverse)))
    H.sEq (indFamilyX H M decl j us psCanon.reverse idxsCanon.reverse)
      (foldApps H (fs1.getD entry.1 H.empty) xs)
      (foldApps H (fs2.getD entry.1 H.empty) xs) ∧
    canonTele H M v psCanon.reverse itJ.indices idxsCanon = idxsCanon := by
  intro v c psCanon nrRev entry prevRev j itJ idxsCanon
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  let M_tot := addIndTypesInterp H M decl (totalFamilyXAt H M decl)
  let env1 := decl.addIndTypes env
  let bud1 := addIndTypesBudget bud decl okInd
  have hcl1 : env1.Closed := VInductDecl.closed_addIndTypes hcl hwfb.wf.synth_closed
  have hMtot : EnvModel H bud1 env1 M_tot :=
    envModel_addIndTypes_totalAt hcl huses hM hwfb
  have hsub1 : DefEqSubtermOk H bud1 env1 M_tot :=
    defEqSubtermOk_addIndTypes huses hwfb.wf hsub
  obtain ⟨hfi, _, hparse⟩ := recFieldsOf_spec decl c t ht
  obtain ⟨hjLt, hRecArgsNo, hFeq, hRecIdxsLen, hRecIdxsNo⟩ := parseRecField_spec hparse
  have hFwf := ((hwfb.ok_valid us hlen hok).2.2.2 decl.types[d] (List.getElem_mem hd)
    c (List.getElem_mem hci)).1
  obtain ⟨_, hBs, hFty⟩ := vCtorFieldsWFB_getElem hFwf entry.1 hfi
  have hdropCtx : (c.fields.reverse ++ decl.params.reverse).drop (c.fields.length - entry.1) =
      (c.fields.take entry.1).reverse ++ decl.params.reverse := by
    rw [List.drop_append_of_le_length (by simp), List.drop_reverse,
      Nat.sub_sub_self (Nat.le_of_lt hfi)]
  have hdrop1 : (fs1.reverse ++ ps1.reverse).drop (c.fields.length - entry.1) =
      (fs1.take entry.1).reverse ++ ps1.reverse := by
    have hfl1 : fs1.length = c.fields.length := hfs.length_left
    rw [List.drop_append_of_le_length (by rw [List.length_reverse, hfl1]; exact Nat.sub_le _ _),
      List.drop_reverse, hfl1, Nat.sub_sub_self (Nat.le_of_lt hfi)]
  have hdrop2 : (fs2.reverse ++ ps2.reverse).drop (c.fields.length - entry.1) =
      (fs2.take entry.1).reverse ++ ps2.reverse := by
    have hfl2 : fs2.length = c.fields.length := hfs.length_right
    rw [List.drop_append_of_le_length (by rw [List.length_reverse, hfl2]; exact Nat.sub_le _ _),
      List.drop_reverse, hfl2, Nat.sub_sub_self (Nat.le_of_lt hfi)]
  have hnrLen : nrRev.length = c.fields.length := by
    simpa [nrRev, packNR] using packNRAux_length H M decl v psCanon.reverse c.fields fs1 []
      hfs.length_left
  have hdropNR : (nrRev ++ psCanon.reverse).drop (c.fields.length - entry.1) =
      prevRev ++ psCanon.reverse :=
    List.drop_append_of_le_length (by rw [hnrLen]; exact Nat.sub_le _ _)
  have htot1_fi : CtxRel H M_tot v ((c.fields.take entry.1).reverse ++ decl.params.reverse)
      ((fs1.take entry.1).reverse ++ ps1.reverse) (prevRev ++ psCanon.reverse) := by
    have h := ctxRel_drop (n := c.fields.length - entry.1) htot1
    rwa [hdropCtx, hdrop1, hdropNR] at h
  have htot2_fi : CtxRel H M_tot v ((c.fields.take entry.1).reverse ++ decl.params.reverse)
      ((fs2.take entry.1).reverse ++ ps2.reverse) (prevRev ++ psCanon.reverse) := by
    have h := ctxRel_drop (n := c.fields.length - entry.1) htot2
    rwa [hdropCtx, hdrop2, hdropNR] at h
  have hsem1 := (hFty.semTyped hcl1 hMtot hsub1 htot1_fi).1
  have hsem2 := (hFty.semTyped hcl1 hMtot hsub1 htot2_fi).1
  rw [evalExpr_sort_inBound H M_tot v _ _ hBs, hFeq] at hsem1 hsem2
  have hxsTot : TeleRel H M_tot v (prevRev ++ psCanon.reverse) (prevRev ++ psCanon.reverse)
      entry.2.1 xs xs :=
    teleRel_congr_M (fun e he ρ => (evalExpr_addIndTypesInterp_noOcc v ρ (hRecArgsNo e he)).symm)
      hxs.1
  obtain ⟨hxs1Tot, ρT1', T_b1, h2b1, hbody1⟩ :=
    semTyped_foralls_teleRel (uSetoid_two_distinct hBs) hsem1 hxsTot
  obtain ⟨hxs2Tot, _, _, _, _⟩ :=
    semTyped_foralls_teleRel (uSetoid_two_distinct hBs) hsem2 hxsTot
  have hxs12Ind : TeleRel H M_ind v ((fs1.take entry.1).reverse ++ ps1.reverse)
      ((fs2.take entry.1).reverse ++ ps2.reverse) entry.2.1 xs xs :=
    teleRel_congr_M (fun e he ρ => by
      dsimp only [M_tot, M_ind]
      rw [evalExpr_addIndTypesInterp_noOcc v ρ (hRecArgsNo e he),
        evalExpr_addIndTypesInterp_noOcc v ρ (hRecArgsNo e he)])
      (teleRel_trans hxs1Tot hxs2Tot.symm)
  have hPwf := (hwfb.ok_valid us hlen hok).2.1
  have hIwfJ := (hwfb.ok_valid us hlen hok).2.2.1 decl.types[j] (List.getElem_mem hjLt)
  have hJwf_comb : VTelescopeWFB InBound bud1 env1 decl.uvars v []
      (decl.params ++ decl.types[j].indices) :=
    vTelescopeWFB_append (vTelescopeWFB_addIndTypes hwfb.wf hPwf)
      (by have h := vTelescopeWFB_addIndTypes (okInd := okInd) hwfb.wf hIwfJ; rwa [List.append_nil])
  have hLookupJ : env1.constants decl.types[j].name =
      some ⟨decl.uvars, decl.indTypeExpr decl.types[j]⟩ :=
    addIndTypes_lookup_getElem hwfb.wf hjLt
  have hlevB : InBound (decl.level.eval v) := (hwfb.ok_valid us hlen hok).1
  have hIndTyEq : ∀ ρ, evalExpr H M_tot v ρ ((decl.indTypeExpr decl.types[j]).instL decl.indLvls) =
      curriedPi H M_tot v [] (decl.params ++ decl.types[j].indices)
        (fun _ => H.USetoid (decl.level.eval v) hlevB) := fun ρ => by
    have hwfInd := hcl1.1 _ _ hLookupJ
    have hcl0 := evalExpr_closedN H M_tot v (ρ := []) (ρ' := ρ)
      (VExpr.closedN_instL (ls := decl.indLvls) hwfInd.2)
    simp only [List.nil_append] at hcl0
    rw [hcl0, evalExpr_instL]
    have hlId : evalExpr H M_tot (fun i => (decl.indLvls.getD i .zero).eval v) []
        (decl.indTypeExpr decl.types[j]) = evalExpr H M_tot v [] (decl.indTypeExpr decl.types[j]) :=
      evalExpr_levelWF H M_tot hwfInd.1 (fun i hi => by
        simp only [VInductDecl.indLvls, VLevel.params, List.getD, List.getElem?_map,
          List.getElem?_range hi, Option.map_some, Option.getD_some, VLevel.eval]) []
    rw [hlId]
    unfold VInductDecl.indTypeExpr
    rw [evalExpr_foralls]
    suffices ∀ (ts : List VExpr) (ρ0 : List H.Val),
        curriedPi H M_tot v ρ0 ts (fun ρ' => evalExpr H M_tot v ρ' (.sort decl.level)) =
        curriedPi H M_tot v ρ0 ts (fun _ => H.USetoid (decl.level.eval v) hlevB) from
      this (decl.params ++ decl.types[j].indices) []
    intro ts
    induction ts with
    | nil => intro ρ0; exact evalExpr_sort_inBound H M_tot v ρ0 decl.level hlevB
    | cons A rs ih =>
      intro ρ0; simp only [curriedPi]; congr 1; funext x; exact ih (x :: ρ0)
  have hcurS : H.IsSetoid (curriedPi H M_tot v [] (decl.params ++ decl.types[j].indices)
      (fun _ => H.USetoid (decl.level.eval v) hlevB)) := by
    have hmemJ : decl.indNames.contains decl.types[j].name = true :=
      List.contains_iff_mem.mpr (List.mem_map.mpr ⟨decl.types[j], List.getElem_mem hjLt, rfl⟩)
    have hokJ : bud1.okConst decl.types[j].name us := by
      dsimp only [bud1, addIndTypesBudget]
      rw [ite_eq_left hmemJ]; exact hok
    obtain ⟨hS, _⟩ := hMtot.consts_ok decl.types[j].name _ us hLookupJ hlen hokJ
    have hTy0 : evalExpr H M_tot v [] (decl.indTypeExpr decl.types[j]) =
        curriedPi H M_tot v [] (decl.params ++ decl.types[j].indices)
          (fun _ => H.USetoid (decl.level.eval v) hlevB) := by
      have h0 := hIndTyEq []
      rw [evalExpr_instL] at h0
      have hlId : evalExpr H M_tot (fun i => (decl.indLvls.getD i .zero).eval v) []
          (decl.indTypeExpr decl.types[j]) =
            evalExpr H M_tot v [] (decl.indTypeExpr decl.types[j]) :=
        evalExpr_levelWF H M_tot (hcl1.1 _ _ hLookupJ).1 (fun i hi => by
          simp only [VInductDecl.indLvls, VLevel.params, List.getD, List.getElem?_map,
            List.getElem?_range hi, Option.map_some, Option.getD_some, VLevel.eval]) []
      rwa [hlId] at h0
    rwa [← hTy0]
  have hfTy : ∀ T_f, SemTyped H env1 M_tot v
      (xs.reverse ++ (fs1.take entry.1).reverse ++ ps1.reverse)
      (xs.reverse ++ prevRev ++ psCanon.reverse) ρT1'
      (.const decl.types[j].name decl.indLvls) T_f →
      T_f = curriedPi H M_tot v [] (decl.params ++ decl.types[j].indices)
        (fun _ => H.USetoid (decl.level.eval v) hlevB) := by
    intro T_f hsf
    simp only [SemTyped, hLookupJ] at hsf
    exact hsf.trans (hIndTyEq [])
  have hargsLen : (VExpr.bvars decl.numParams (entry.1 + entry.2.1.length) ++ entry.2.2.2).length =
      (decl.params ++ decl.types[j].indices).length := by
    rw [List.length_append, bvars_length, List.length_append]
    exact congrArg (decl.params.length + ·) hRecIdxsLen
  have hbody1' : SemTyped H env1 M_tot v
      (xs.reverse ++ (fs1.take entry.1).reverse ++ ps1.reverse)
      (xs.reverse ++ prevRev ++ psCanon.reverse) ρT1'
      (VExpr.apps (.const decl.types[j].name decl.indLvls)
        (VExpr.bvars decl.numParams (entry.1 + entry.2.1.length) ++ entry.2.2.2)) T_b1 := by
    rw [List.append_assoc, List.append_assoc]; exact hbody1
  have hAppsTele := semTyped_apps_teleRel hcl1 hMtot hargsLen hJwf_comb .nil hbody1' hfTy hcurS h2b1
  have htakeFiLen : (fs1.take entry.1).length = entry.1 := by
    have hfl1 : fs1.length = c.fields.length := hfs.length_left
    rw [List.length_take, hfl1]; exact Nat.min_eq_left (Nat.le_of_lt hfi)
  have hprevLen : prevRev.length = entry.1 := by
    dsimp only [prevRev]
    rw [List.length_drop, hnrLen]
    exact Nat.sub_sub_self (Nat.le_of_lt hfi)
  have hpsCanLen : psCanon.length = decl.params.length :=
    canonTele_length H M v [] decl.params ps1 hps.length_left
  have hxsLenL : xs.length = entry.2.1.length := hxs1Tot.length_left
  have hxsLenR : xs.length = entry.2.1.length := hxs1Tot.length_right
  have hbvars1 : (VExpr.bvars decl.numParams (entry.1 + entry.2.1.length)).map
      (evalExpr H M_tot v (xs.reverse ++ (fs1.take entry.1).reverse ++ ps1.reverse)) = ps1 := by
    have htl : (xs.reverse ++ (fs1.take entry.1).reverse).length = entry.1 + entry.2.1.length := by
      rw [List.length_append, List.length_reverse, List.length_reverse, hxsLenL, htakeFiLen,
        Nat.add_comm]
    have htotLen : (xs.reverse ++ (fs1.take entry.1).reverse ++ ps1.reverse).length =
        (entry.1 + entry.2.1.length) + decl.numParams := by
      rw [List.length_append, htl, List.length_reverse, hps.length_left]; rfl
    rw [evalExpr_bvars H M_tot v _ decl.numParams (entry.1 + entry.2.1.length) (by omega)]
    rw [List.drop_left' htl,
      List.take_of_length_le (by rw [List.length_reverse, hps.length_left]; exact Nat.le_refl _),
      List.reverse_reverse]
  have hbvars2 : (VExpr.bvars decl.numParams (entry.1 + entry.2.1.length)).map
      (evalExpr H M_tot v (xs.reverse ++ prevRev ++ psCanon.reverse)) = psCanon := by
    have htl : (xs.reverse ++ prevRev).length = entry.1 + entry.2.1.length := by
      rw [List.length_append, List.length_reverse, hxsLenR, hprevLen, Nat.add_comm]
    have htotLen : (xs.reverse ++ prevRev ++ psCanon.reverse).length =
        (entry.1 + entry.2.1.length) + decl.numParams := by
      rw [List.length_append, htl, List.length_reverse, hpsCanLen]; rfl
    rw [evalExpr_bvars H M_tot v _ decl.numParams (entry.1 + entry.2.1.length) (by omega)]
    rw [List.drop_left' htl,
      List.take_of_length_le (by rw [List.length_reverse, hpsCanLen]; exact Nat.le_refl _),
      List.reverse_reverse]
  rw [List.map_append, List.map_append, hbvars1, hbvars2] at hAppsTele
  obtain ⟨p1, p2, q1, q2, hsp1, hsp2, hp12, hIdxsRelTot⟩ := hAppsTele.split_append
  have hp1eq : p1 = ps1 :=
    (List.append_inj_left hsp1 (by rw [hp12.length_left, hps.length_left])).symm
  have hp2eq : p2 = psCanon :=
    (List.append_inj_left hsp2 (by rw [hp12.length_right, hpsCanLen])).symm
  have hq1eq : q1 = entry.2.2.2.map
      (evalExpr H M_tot v (xs.reverse ++ (fs1.take entry.1).reverse ++ ps1.reverse)) := by
    rw [hp1eq] at hsp1; exact (List.append_cancel_left hsp1).symm
  have hq2eq : q2 = entry.2.2.2.map
      (evalExpr H M_tot v (xs.reverse ++ prevRev ++ psCanon.reverse)) := by
    rw [hp2eq] at hsp2; exact (List.append_cancel_left hsp2).symm
  rw [hp1eq, hp2eq, hq1eq, hq2eq, List.append_nil, List.append_nil] at hIdxsRelTot
  have hItJIndNo : ∀ e ∈ decl.types[j].indices, decl.hasIndOcc e = false := fun e he =>
    hasConst_mono (q := fun n => (env.constants n).isNone) (fun n hn => by
      have hmem : n ∈ decl.allDeclaredNames := by
        simp only [VInductDecl.allDeclaredNames, List.mem_append]
        exact Or.inl (Or.inl (List.contains_iff_mem.mp hn))
      rw [hwfb.wf.names_fresh n hmem]; rfl)
      (vTelescopeWF_usesOnlyDeclared huses (fun T hT =>
        vTelescopeWF_usesOnlyDeclared huses (fun _ h => False.elim (List.not_mem_nil h))
          hwfb.wf.params_wf T (List.mem_reverse.mp hT))
        (hwfb.wf.indices_wf decl.types[j] (List.getElem_mem hjLt)) e he)
  have hIdxsRelM : TeleRel H M v ps1.reverse psCanon.reverse decl.types[j].indices
      (entry.2.2.2.map (evalExpr H M v (xs.reverse ++ (fs1.take entry.1).reverse ++ ps1.reverse)))
      (entry.2.2.2.map (evalExpr H M v (xs.reverse ++ prevRev ++ psCanon.reverse))) := by
    have h1 := teleRel_congr_M (fun e he ρ => evalExpr_addIndTypesInterp_noOcc v ρ (hItJIndNo e he))
      hIdxsRelTot
    have hm1 : entry.2.2.2.map (evalExpr H M_tot v (xs.reverse ++ (fs1.take entry.1).reverse ++
      ps1.reverse)) =
        entry.2.2.2.map (evalExpr H M v (xs.reverse ++ (fs1.take entry.1).reverse ++
          ps1.reverse)) :=
      List.map_congr_left fun e he => evalExpr_addIndTypesInterp_noOcc v _ (hRecIdxsNo e he)
    have hm2 : entry.2.2.2.map (evalExpr H M_tot v (xs.reverse ++ prevRev ++ psCanon.reverse)) =
        entry.2.2.2.map (evalExpr H M v (xs.reverse ++ prevRev ++ psCanon.reverse)) :=
      List.map_congr_left fun e he => evalExpr_addIndTypesInterp_noOcc v _ (hRecIdxsNo e he)
    rwa [hm1, hm2] at h1
  have hItJeq : itJ = decl.types[j] := by
    dsimp only [itJ]; rw [List.getD, List.getElem?_eq_getElem hjLt, Option.getD_some]
  have hCanIdxsEq : canonTele H M v ps1.reverse decl.types[j].indices
      (entry.2.2.2.map (evalExpr H M v (xs.reverse ++ (fs1.take entry.1).reverse ++ ps1.reverse))) =
      idxsCanon := by
    have hEq := canonTele_eq_of_teleRel hIdxsRelM
    dsimp only [idxsCanon]; rw [hItJeq]; exact hEq
  have hpsCanonRel : TeleRel H M v [] [] decl.params ps1 psCanon :=
    teleRel_canonTele (fun i hi ys1 ys2 hys => (hPwf.sound hcl hM i hi .nil hys).1) hps
  have hpsCanCtx : CtxRel H M v decl.params.reverse psCanon.reverse psCanon.reverse := by
    have h0 := hpsCanonRel.symm.refl_left.toCtxRel .nil
    simpa [List.append_nil] using h0
  have hidxsCanIdemp : canonTele H M v psCanon.reverse itJ.indices idxsCanon = idxsCanon := by
    have hrel := teleRel_canonTele (fun i hi ys1 ys2 hys =>
      (hIwfJ.sound hcl hM i hi hpsCanCtx hys).1) hIdxsRelM.symm.refl_left
    have h0 := (canonTele_eq_of_teleRel hrel).symm
    dsimp only [idxsCanon]; rw [hItJeq]; exact h0
  obtain ⟨hfsFiS, hfsFi⟩ := teleRel_getElem_sEq hfs entry.1 hfi
  rw [hFeq, evalExpr_foralls] at hfsFiS hfsFi
  have hAppsEq := foldApps_sEq_curriedPi hfsFiS hfsFi hxs12Ind
  have hIndAppEq : evalExpr H M_ind v (xs.reverse ++ (fs1.take entry.1).reverse ++ ps1.reverse)
      (VExpr.apps (.const decl.types[j].name decl.indLvls)
        (VExpr.bvars decl.numParams (entry.1 + entry.2.1.length) ++ entry.2.2.2)) =
      indFamilyX H M decl j us psCanon.reverse idxsCanon.reverse := by
    rw [evalExpr_apps_foldApps, evalExpr_const_indLvls H M_ind decl hlen]
    have hfindJ : decl.findIndIdx decl.types[j].name = some j :=
      findIndIdx_getElem hwfb.wf hjLt
    have hgetJ : decl.types[j]? = some decl.types[j] := List.getElem?_eq_getElem hjLt
    have hHead : M_ind.val decl.types[j].name us =
        curriedLam H M v [] (decl.params ++ decl.types[j].indices) (fun fullRev =>
          indFamilyX H M decl j us (fullRev.drop decl.types[j].indices.length)
            (fullRev.take decl.types[j].indices.length)) := by
      dsimp only [M_ind, addIndTypesInterp]
      rw [hfindJ]; dsimp only; rw [hgetJ]
    rw [hHead]
    have hvs : (VExpr.bvars decl.numParams (entry.1 + entry.2.1.length) ++ entry.2.2.2).map
        (evalExpr H M_ind v (xs.reverse ++ (fs1.take entry.1).reverse ++ ps1.reverse)) =
        ps1 ++ entry.2.2.2.map (evalExpr H M v (xs.reverse ++ (fs1.take entry.1).reverse ++
          ps1.reverse)) := by
      rw [List.map_append]
      congr 1
      · have htl : (xs.reverse ++ (fs1.take entry.1).reverse).length = entry.1 + entry.2.1.length :=
          by
          rw [List.length_append, List.length_reverse, List.length_reverse, hxsLenL, htakeFiLen,
            Nat.add_comm]
        have htotLen : (xs.reverse ++ (fs1.take entry.1).reverse ++ ps1.reverse).length =
            (entry.1 + entry.2.1.length) + decl.numParams := by
          rw [List.length_append, htl, List.length_reverse, hps.length_left]; rfl
        rw [evalExpr_bvars H M_ind v _ decl.numParams (entry.1 + entry.2.1.length) (by omega)]
        rw [List.drop_left' htl,
          List.take_of_length_le
            (by rw [List.length_reverse, hps.length_left]; exact Nat.le_refl _),
          List.reverse_reverse]
      · exact List.map_congr_left fun e he => evalExpr_addIndTypesInterp_noOcc v _ (hRecIdxsNo e he)
    rw [hvs]
    have hPIndRel : TeleRel H M v [] [] (decl.params ++ decl.types[j].indices)
        (ps1 ++ entry.2.2.2.map (evalExpr H M v (xs.reverse ++ (fs1.take entry.1).reverse ++
          ps1.reverse)))
        (ps1 ++ entry.2.2.2.map (evalExpr H M v (xs.reverse ++ (fs1.take entry.1).reverse ++
          ps1.reverse))) :=
      hps.refl_left.append (by rw [List.append_nil]; exact hIdxsRelM.refl_left)
    rw [foldApps_curriedLam H M v hPIndRel, List.append_nil]
    have hmapLen : (entry.2.2.2.map (evalExpr H M v
        (xs.reverse ++ (fs1.take entry.1).reverse ++ ps1.reverse))).length =
        decl.types[j].indices.length := by rw [List.length_map]; exact hRecIdxsLen
    rw [List.reverse_append, List.drop_left' (by rw [List.length_reverse, hmapLen]),
      List.take_left' (by rw [List.length_reverse, hmapLen])]
    have hpsCanIdemp : canonTele H M v [] decl.params psCanon = psCanon :=
      (canonTele_eq_of_teleRel hpsCanonRel).symm
    dsimp only [indFamilyX]
    rw [List.reverse_reverse, List.reverse_reverse, List.reverse_reverse, List.reverse_reverse]
    have hgetDJ : decl.types.getD j ⟨.anonymous, [], []⟩ = decl.types[j] := hItJeq
    rw [hgetDJ, hpsCanIdemp, hCanIdxsEq]
    have hidxId : canonTele H M v psCanon.reverse decl.types[j].indices idxsCanon = idxsCanon := by
      rwa [hItJeq] at hidxsCanIdemp
    rw [hidxId]
  rw [← List.append_assoc] at hAppsEq
  exact ⟨hIndAppEq ▸ hAppsEq.2, hidxsCanIdemp⟩

/-- Main constructor packing & invariance theorem (`ctor_pack_sound`)! -/
theorem ctor_pack_sound {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us.length = decl.uvars) (hok : okInd us)
    {d : Nat} (hd : d < decl.types.length)
    {ci : Nat} (hci : ci < decl.types[d].ctors.length)
    {ps1 ps2 fs1 fs2 : List H.Val}
    (hps : TeleRel H M (fun i => us.getD i 0) [] [] decl.params ps1 ps2)
    (hfs : TeleRel H (addIndTypesInterp H M decl (indFamilyX H M decl))
      (fun i => us.getD i 0) ps1.reverse ps2.reverse decl.types[d].ctors[ci].fields fs1 fs2) :
    let v := fun i => us.getD i 0
    let c := decl.types[d].ctors[ci]
    let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
    let psCanon := canonTele H M v [] decl.params ps1
    let nrRev := packNR H M decl v psCanon.reverse c fs1
    let idxsCanon := canonTele H M v psCanon.reverse decl.types[d].indices
      (c.indices.map (evalExpr H M v (nrRev ++ psCanon.reverse)))
    let idxs1 := c.indices.map (evalExpr H M_ind v (fs1.reverse ++ ps1.reverse))
    let idxs2 := c.indices.map (evalExpr H M_ind v (fs2.reverse ++ ps2.reverse))
    packNR H M decl v psCanon.reverse c fs1 =
      packNR H M decl v (canonTele H M v [] decl.params ps2).reverse c fs2 ∧
    ValidNR H M decl v psCanon.reverse c nrRev ∧
    canonTele H M v ps1.reverse decl.types[d].indices idxs1 = idxsCanon ∧
    canonTele H M v ps2.reverse decl.types[d].indices idxs2 = idxsCanon ∧
    (if decl.level.eval v = 0 then
      Nonempty (PropNode H M decl v psCanon.reverse d idxsCanon) ∧
      indFamilyX H M decl d us ps1.reverse idxs1.reverse = H.propTrue
    else
      packNode H M decl v psCanon.reverse d ci c fs1 =
        packNode H M decl v (canonTele H M v [] decl.params ps2).reverse d ci c fs2 ∧
      ValidNode H M decl v psCanon.reverse
        (packNode H M decl v psCanon.reverse d ci c fs1) d idxsCanon ∧
      H.mem (packNode H M decl v psCanon.reverse d ci c fs1)
        (H.car (indFamilyX H M decl d us ps1.reverse idxs1.reverse))) := by
  intro v c M_ind psCanon nrRev idxsCanon idxs1 idxs2
  let M_tot := addIndTypesInterp H M decl (totalFamilyXAt H M decl)
  have hpsCanonEq : canonTele H M v [] decl.params ps2 = psCanon :=
    (canonTele_eq_of_teleRel hps).symm
  have hPwf := (hwfb.ok_valid us hlen hok).2.1
  have hpsCanonRel1 : TeleRel H M v [] [] decl.params ps1 psCanon :=
    teleRel_canonTele (fun i hi ys1 ys2 hys => (hPwf.sound hcl hM i hi .nil hys).1) hps
  have hpsCanonRel2 : TeleRel H M v [] [] decl.params ps2 psCanon :=
    hpsCanonEq ▸ teleRel_canonTele (fun i hi ys1 ys2 hys => (hPwf.sound hcl hM i hi .nil hys).1)
      hps.symm
  have hParamsNo : ∀ A ∈ decl.params, decl.hasIndOcc A = false := fun A hA =>
    hasConst_mono (q := fun n => (env.constants n).isNone) (fun n hn => by
      have hmem : n ∈ decl.allDeclaredNames := by
        simp only [VInductDecl.allDeclaredNames, List.mem_append]
        exact Or.inl (Or.inl (List.contains_iff_mem.mp hn))
      rw [hwfb.wf.names_fresh n hmem]; rfl)
      (vTelescopeWF_usesOnlyDeclared huses (fun _ h => False.elim (List.not_mem_nil h))
        hwfb.wf.params_wf A hA)
  have hItDIndNo : ∀ A ∈ decl.types[d].indices, decl.hasIndOcc A = false := fun A hA =>
    hasConst_mono (q := fun n => (env.constants n).isNone) (fun n hn => by
      have hmem : n ∈ decl.allDeclaredNames := by
        simp only [VInductDecl.allDeclaredNames, List.mem_append]
        exact Or.inl (Or.inl (List.contains_iff_mem.mp hn))
      rw [hwfb.wf.names_fresh n hmem]; rfl)
      (vTelescopeWF_usesOnlyDeclared huses (fun T hT =>
        vTelescopeWF_usesOnlyDeclared huses (fun _ h => False.elim (List.not_mem_nil h))
          hwfb.wf.params_wf T (List.mem_reverse.mp hT))
        (hwfb.wf.indices_wf decl.types[d] (List.getElem_mem hd)) A hA)
  have hCIdxsNo : ∀ e ∈ c.indices, decl.hasIndOcc e = false :=
    (hwfb.wf.ctors_wf decl.types[d] (List.getElem_mem hd) c (List.getElem_mem hci)).2.1
  have hctorsWfb := (hwfb.ok_valid us hlen hok).2.2.2 decl.types[d] (List.getElem_mem hd)
    c (List.getElem_mem hci)
  have hctxPInd : CtxRel H M_ind v decl.params.reverse ([] ++ ps1.reverse) ([] ++ ps2.reverse) := by
    have h0 := (teleRel_congr_M (M1 := M) (M2 := M_ind) (fun e he ρ =>
      (evalExpr_addIndTypesInterp_noOcc v ρ (hParamsNo e he)).symm) hps).toCtxRel .nil
    simpa [List.append_nil] using h0
  have hctxPTot1 : CtxRel H M_tot v decl.params.reverse ([] ++ ps1.reverse) ([] ++
    psCanon.reverse) := by
    have h0 := (teleRel_congr_M (M1 := M) (M2 := M_tot) (fun e he ρ =>
      (evalExpr_addIndTypesInterp_noOcc v ρ (hParamsNo e he)).symm) hpsCanonRel1).toCtxRel .nil
    simpa [List.append_nil] using h0
  have hctxPTot2 : CtxRel H M_tot v decl.params.reverse ([] ++ ps2.reverse) ([] ++
    psCanon.reverse) := by
    have h0 := (teleRel_congr_M (M1 := M) (M2 := M_tot) (fun e he ρ =>
      (evalExpr_addIndTypesInterp_noOcc v ρ (hParamsNo e he)).symm) hpsCanonRel2).toCtxRel .nil
    simpa [List.append_nil] using h0
  have hpack := ctorFields_pack_indep hcl huses hM hwfb hlen hok hps
    0 decl.params.reverse c.fields c.fieldSorts hctorsWfb.1
    [] [] [] rfl rfl rfl hctxPInd hctxPTot1 hctxPTot2 fs1 fs2 (by simpa using hfs)
  have hnrEq : packNR H M decl v psCanon.reverse c fs1 =
      packNR H M decl v (canonTele H M v [] decl.params ps2).reverse c fs2 := by
    rw [hpsCanonEq]; exact hpack.1
  have hnrLen : nrRev.length = c.fields.length := by
    have h := packNRAux_length H M decl v psCanon.reverse c.fields fs1 [] hfs.length_left
    simpa [nrRev, packNR] using h
  have hvalidNR : ValidNR H M decl v psCanon.reverse c nrRev := ⟨hnrLen, hpack.2.2.2⟩
  have htot1 : CtxRel H M_tot v (c.fields.reverse ++ decl.params.reverse)
      (fs1.reverse ++ ps1.reverse) (nrRev ++ psCanon.reverse) := by
    have h := hpack.2.1
    rw [List.append_nil] at h
    exact h
  have htot2 : CtxRel H M_tot v (c.fields.reverse ++ decl.params.reverse)
      (fs2.reverse ++ ps2.reverse) (nrRev ++ psCanon.reverse) := by
    have h := hpack.2.2.1
    rw [← hpack.1, List.append_nil] at h
    exact h
  have hcl1 : (decl.addIndTypes env).Closed :=
    VInductDecl.closed_addIndTypes hcl hwfb.wf.synth_closed
  have hMtot : EnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env) M_tot :=
    envModel_addIndTypes_totalAt hcl huses hM hwfb
  have hJcl : ∀ (k : Nat) (hk : k < decl.types[d].indices.length),
      decl.types[d].indices[k].ClosedN (decl.numParams + ([] : List VExpr).length + k) :=
        fun k hk => by
    have h1 := vTelescopeWF_closedN hcl (hwfb.wf.indices_wf decl.types[d] (List.getElem_mem hd)) k
      hk
    simpa [VInductDecl.numParams] using h1
  have hpsCanLen : psCanon.length = decl.numParams := by
    simpa [VInductDecl.numParams] using canonTele_length H M v [] decl.params ps1 hps.length_left
  have hfs1len : fs1.length = c.fields.length := hfs.length_left
  have hfs2len : fs2.length = c.fields.length := hfs.length_right
  have hIdxRel1Tot := vIndexArgsWFB_teleRel hcl1 hMtot htot1
    (by simp [hfs1len, hps.length_left, VInductDecl.numParams])
    (by simp [hnrLen, hpsCanLen])
    (List.drop_left' (by simp [hfs1len]))
    (List.drop_left' (by simp [hnrLen]))
    (by simpa [VInductDecl.numParams] using hps.length_left)
    hpsCanLen hctorsWfb.2 hJcl
  have hIdxRel2Tot := vIndexArgsWFB_teleRel hcl1 hMtot htot2
    (by simp [hfs2len, hps.length_right, VInductDecl.numParams])
    (by simp [hnrLen, hpsCanLen])
    (List.drop_left' (by simp [hfs2len]))
    (List.drop_left' (by simp [hnrLen]))
    (by simpa [VInductDecl.numParams] using hps.length_right)
    hpsCanLen hctorsWfb.2 hJcl
  have hIdxMapEq : ∀ (X' : Nat → List Nat → List H.Val → List H.Val → H.Val) (ρ : List H.Val),
      c.indices.map (evalExpr H (addIndTypesInterp H M decl X') v ρ) =
        c.indices.map (evalExpr H M v ρ) := fun _ ρ =>
    List.map_congr_left fun e he => evalExpr_addIndTypesInterp_noOcc v ρ (hCIdxsNo e he)
  have hIdxRel1 : TeleRel H M v ps1.reverse psCanon.reverse decl.types[d].indices
      idxs1 (c.indices.map (evalExpr H M v (nrRev ++ psCanon.reverse))) := by
    have h1 : TeleRel H M v ((([] : List VExpr).map (evalExpr H M_tot v (fs1.reverse ++
      ps1.reverse))).reverse ++ ps1.reverse)
        ((([] : List VExpr).map (evalExpr H M_tot v (nrRev ++ psCanon.reverse))).reverse ++
          psCanon.reverse)
        decl.types[d].indices
        (c.indices.map (evalExpr H M_tot v (fs1.reverse ++ ps1.reverse)))
        (c.indices.map (evalExpr H M_tot v (nrRev ++ psCanon.reverse))) :=
      teleRel_congr_M (fun e he ρ => evalExpr_addIndTypesInterp_noOcc (X := totalFamilyXAt H M decl)
        v ρ (hItDIndNo e he)) hIdxRel1Tot
    simp only [List.map_nil, List.reverse_nil, List.nil_append] at h1
    rw [hIdxMapEq (totalFamilyXAt H M decl), hIdxMapEq (totalFamilyXAt H M decl)] at h1
    dsimp only [idxs1, M_ind]; rw [hIdxMapEq (indFamilyX H M decl)]; exact h1
  have hIdxRel2 : TeleRel H M v ps2.reverse psCanon.reverse decl.types[d].indices
      idxs2 (c.indices.map (evalExpr H M v (nrRev ++ psCanon.reverse))) := by
    have h1 : TeleRel H M v ((([] : List VExpr).map (evalExpr H M_tot v (fs2.reverse ++
      ps2.reverse))).reverse ++ ps2.reverse)
        ((([] : List VExpr).map (evalExpr H M_tot v (nrRev ++ psCanon.reverse))).reverse ++
          psCanon.reverse)
        decl.types[d].indices
        (c.indices.map (evalExpr H M_tot v (fs2.reverse ++ ps2.reverse)))
        (c.indices.map (evalExpr H M_tot v (nrRev ++ psCanon.reverse))) :=
      teleRel_congr_M (fun e he ρ => evalExpr_addIndTypesInterp_noOcc (X := totalFamilyXAt H M decl)
        v ρ (hItDIndNo e he)) hIdxRel2Tot
    simp only [List.map_nil, List.reverse_nil, List.nil_append] at h1
    rw [hIdxMapEq (totalFamilyXAt H M decl), hIdxMapEq (totalFamilyXAt H M decl)] at h1
    dsimp only [idxs2, M_ind]; rw [hIdxMapEq (indFamilyX H M decl)]; exact h1
  have hIdxs1Eq : canonTele H M v ps1.reverse decl.types[d].indices idxs1 = idxsCanon :=
    canonTele_eq_of_teleRel hIdxRel1
  have hIdxs2Eq : canonTele H M v ps2.reverse decl.types[d].indices idxs2 = idxsCanon :=
    canonTele_eq_of_teleRel hIdxRel2
  refine ⟨hnrEq, hvalidNR, hIdxs1Eq, hIdxs2Eq, ?_⟩
  by_cases hlev0 : decl.level.eval v = 0
  · simp only [hlev0, ↓reduceIte]
    have hch : ∀ (t : Nat) (ht : t < (decl.recFieldsOf c).length),
        let entry := (decl.recFieldsOf c)[t]
        let prevRev := nrRev.drop (c.fields.length - entry.1)
        ∀ (xs : List H.Val), IsCanonTuple H M v (prevRev ++ psCanon.reverse) entry.2.1 xs →
          Nonempty (PropNode H M decl v psCanon.reverse entry.2.2.1
            (canonTele H M v psCanon.reverse
              (decl.types.getD entry.2.2.1 ⟨.anonymous, [], []⟩).indices
              (entry.2.2.2.map (evalExpr H M v (xs.reverse ++ prevRev ++ psCanon.reverse))))) := by
      intro t ht entry prevRev xs hxs
      obtain ⟨hstep, hidem⟩ := ctor_recField_step hcl huses hM hsub hwfb hlen hok hd hci hps hfs
        htot1 htot2 ht hxs
      dsimp only [indFamilyX] at hstep
      rw [List.reverse_reverse, List.reverse_reverse] at hstep
      have hlev0' : decl.level.eval (fun i => us.getD i 0) = 0 := hlev0
      rw [ite_eq_left hlev0'] at hstep
      have hpsCanIdemp : canonTele H M v [] decl.params psCanon = psCanon :=
        (canonTele_eq_of_teleRel hpsCanonRel1).symm
      change H.sEq (propOfPred H (Nonempty (PropNode H M decl v (canonTele H M v [] decl.params
        psCanon).reverse
        entry.2.2.1 (canonTele H M v psCanon.reverse (decl.types.getD entry.2.2.1 ⟨.anonymous, [],
          []⟩).indices
          (canonTele H M v psCanon.reverse (decl.types.getD entry.2.2.1 ⟨.anonymous, [],
            []⟩).indices
            (entry.2.2.2.map (evalExpr H M v (xs.reverse ++ prevRev ++
              psCanon.reverse)))))))) _ _ at hstep
      rw [hpsCanIdemp, hidem] at hstep
      by_cases h : Nonempty (PropNode H M decl v psCanon.reverse entry.2.2.1
          (canonTele H M v psCanon.reverse
            (decl.types.getD entry.2.2.1 ⟨.anonymous, [], []⟩).indices
            (entry.2.2.2.map (evalExpr H M v (xs.reverse ++ prevRev ++ psCanon.reverse)))))
      · exact h
      · rw [propOfPred_neg H h, SemHierarchy.propFalse, H.sEq_sDisc] at hstep
        exact False.elim (H.not_mem_empty _ hstep.1)
    have hpn : Nonempty (PropNode H M decl v psCanon.reverse d idxsCanon) :=
      ⟨PropNode.mk hd hci nrRev hvalidNR (fun t ht xs hxs => Classical.choice (hch t ht xs hxs))⟩
    refine ⟨hpn, ?_⟩
    dsimp only [indFamilyX]
    rw [List.reverse_reverse, List.reverse_reverse]
    change (if decl.level.eval v = 0 then
      propOfPred H (Nonempty (PropNode H M decl v psCanon.reverse d
        (canonTele H M v ps1.reverse (decl.types.getD d ⟨.anonymous, [], []⟩).indices idxs1)))
      else _) = H.propTrue
    rw [ite_eq_left hlev0]
    have hgetD : decl.types.getD d ⟨.anonymous, [], []⟩ = decl.types[d] := by
      rw [List.getD, List.getElem?_eq_getElem hd, Option.getD_some]
    rw [hgetD, hIdxs1Eq]
    exact propOfPred_pos H hpn
  · simp only [hlev0, ↓reduceIte]
    obtain ⟨lev, hlevEq⟩ := Nat.exists_eq_succ_of_ne_zero hlev0
    have hpsCanonRefl : TeleRel H M v [] [] decl.params psCanon psCanon :=
      hpsCanonRel1.symm.refl_left
    have hBranchStep : ∀ (t : Nat) (ht : t < (decl.recFieldsOf c).length),
        let entry := (decl.recFieldsOf c)[t]
        let prevRev := nrRev.drop (c.fields.length - entry.1)
        ∀ (xs : List H.Val), IsCanonTuple H M v (prevRev ++ psCanon.reverse) entry.2.1 xs →
          let j := entry.2.2.1
          let itJ := decl.types.getD j ⟨.anonymous, [], []⟩
          let recIdxsCanon := canonTele H M v psCanon.reverse itJ.indices
            (entry.2.2.2.map (evalExpr H M v (xs.reverse ++ prevRev ++ psCanon.reverse)))
          H.mem (tupleIndicator H M v (prevRev ++ psCanon.reverse) entry.2.1 xs)
            (branchDom H M v (prevRev ++ psCanon.reverse) entry.2.1) ∧
          ValidNode H M decl v psCanon.reverse (foldApps H (fs1.getD entry.1 H.empty) xs) j
            recIdxsCanon ∧
          foldApps H (fs1.getD entry.1 H.empty) xs = foldApps H (fs2.getD entry.1 H.empty) xs := by
      intro t ht entry prevRev xs hxs j itJ recIdxsCanon
      have hPiS := validNR_recField_w2_isSetoid hcl huses hM hwfb hlen hok hlevEq hd hci
        hpsCanonRefl hvalidNR ht
      have hdom := tupleIndicator_mem_branchDom hPiS hxs
      obtain ⟨hstep, hidem⟩ := ctor_recField_step hcl huses hM hsub hwfb hlen hok hd hci hps hfs
        htot1 htot2 ht hxs
      dsimp only [indFamilyX] at hstep
      have hlev0' : ¬ decl.level.eval (fun i => us.getD i 0) = 0 := hlev0
      rw [ite_eq_right hlev0', List.reverse_reverse, List.reverse_reverse, H.sEq_sDisc,
        H.mem_sep] at hstep
      have hpsCanIdemp : canonTele H M v [] decl.params psCanon = psCanon :=
        (canonTele_eq_of_teleRel hpsCanonRel1).symm
      change (H.mem _ _ ∧ ValidNode H M decl v (canonTele H M v [] decl.params psCanon).reverse
        (foldApps H (fs1.getD entry.1 H.empty) xs) j (canonTele H M v psCanon.reverse itJ.indices
          recIdxsCanon)) ∧
        _ at hstep
      rw [hpsCanIdemp, hidem] at hstep
      exact ⟨hdom, hstep.1.2, hstep.2⟩
    have hPackEq : packNode H M decl v psCanon.reverse d ci c fs1 =
        packNode H M decl v (canonTele H M v [] decl.params ps2).reverse d ci c fs2 := by
      rw [hpsCanonEq]
      unfold packNode
      have hnrEq1 : packNR H M decl v psCanon.reverse c fs1 =
          packNR H M decl v psCanon.reverse c fs2 := hpack.1
      have hnr2Eq : packNR H M decl v psCanon.reverse c fs2 = nrRev := hpack.1.symm
      have hBrEq : packBranch H M decl v psCanon.reverse c fs1 =
          packBranch H M decl v psCanon.reverse c fs2 := by
        unfold packBranch
        apply rawLam_congr_dom (congrArg (branchSetOfCtor H M decl v psCanon.reverse c) hnrEq1)
        intro b hb
        rw [branchSetOfCtor, mem_listUnion] at hb
        obtain ⟨s, hs, hbs⟩ := hb
        rw [List.mem_mapIdx] at hs
        obtain ⟨t, ht, rfl⟩ := hs
        obtain ⟨g, hg, hbEq⟩ := H.mem_image.mp hbs
        subst hbEq
        rw [branchDom, H.mem_sep] at hg
        obtain ⟨_, xs, hxs, rfl⟩ := hg
        have hst := hBranchStep t ht xs hxs
        have h1 := rawApp_packBranch (H := H) (M := M) (decl := decl) (v := v)
          (psCanonRev := psCanon.reverse) (c := c) (vals := fs1) ht hxs hst.1
        have h2 := rawApp_packBranch (H := H) (M := M) (decl := decl) (v := v)
          (psCanonRev := psCanon.reverse) (c := c) (vals :=
            fs2) ht (hnr2Eq.symm ▸ hxs) (hnr2Eq.symm ▸ hst.1)
        have hdom1 : H.mem (H.pair (H.natVal t)
            (tupleIndicator H M v (nrRev.drop (c.fields.length - (decl.recFieldsOf c)[t].1) ++
              psCanon.reverse)
              (decl.recFieldsOf c)[t].2.1 xs))
            (branchSetOfCtor H M decl v psCanon.reverse c nrRev) := by
          rw [branchSetOfCtor, mem_listUnion]
          exact ⟨_, List.mem_mapIdx.mpr ⟨t, ht, rfl⟩, H.mem_image.mpr ⟨_, hst.1, rfl⟩⟩
        have he1 := h1
        rw [packBranch, H.rawApp_rawLam hdom1] at he1
        have he2 := h2
        rw [packBranch, H.rawApp_rawLam (hnr2Eq.symm ▸ hdom1)] at he2
        have hbEq2 : H.pair (H.natVal t) (tupleIndicator H M v
            (nrRev.drop (c.fields.length - (decl.recFieldsOf c)[t].1) ++ psCanon.reverse)
            (decl.recFieldsOf c)[t].2.1 xs) =
            H.pair (H.natVal t) (tupleIndicator H M v
              ((packNR H M decl v psCanon.reverse c fs2).drop
                (c.fields.length - (decl.recFieldsOf c)[t].1) ++ psCanon.reverse)
              (decl.recFieldsOf c)[t].2.1 xs) := by rw [hnr2Eq]
        rw [← hbEq2] at he2
        exact (he1.trans hst.2.2).trans he2.symm
      rw [hBrEq, hnrEq1]
    have hValidNode : ValidNode H M decl v psCanon.reverse
        (packNode H M decl v psCanon.reverse d ci c fs1) d idxsCanon := by
      unfold packNode
      refine ValidNode.mk hd hci hvalidNR ?_ ?_
      · dsimp only [packBranch]
        apply H.rawLam_congr
        intro b hb
        exact (H.rawApp_rawLam (f := fun b =>
          @dite _ (∃ (t : Nat) (ht : t < (decl.recFieldsOf c).length) (xs : List H.Val),
            let entry := (decl.recFieldsOf c)[t]
            let prevRev := nrRev.drop (c.fields.length - entry.1)
            IsCanonTuple H M v (prevRev ++ psCanon.reverse) entry.2.1 xs ∧
            b = H.pair (H.natVal t) (tupleIndicator H M v (prevRev ++
              psCanon.reverse) entry.2.1 xs))
          (Classical.propDecidable _)
          (fun h =>
            let t := Classical.choose h
            let h1 := Classical.choose_spec h
            let _ht := Classical.choose h1
            let h2 := Classical.choose_spec h1
            let xs := Classical.choose h2
            let entry := (decl.recFieldsOf c)[t]
            foldApps H (fs1.getD entry.1 H.empty) xs)
          (fun _ => H.empty)) hb).symm
      · intro t ht _ _ _ xs hxs
        have hst := hBranchStep t ht xs hxs
        rw [rawApp_packBranch ht hxs hst.1]
        exact hst.2.1
    have hMemCar : H.mem (packNode H M decl v psCanon.reverse d ci c fs1)
        (H.car (indFamilyX H M decl d us ps1.reverse idxs1.reverse)) := by
      dsimp only [indFamilyX]
      rw [List.reverse_reverse, List.reverse_reverse]
      change H.mem _ (H.car (if decl.level.eval v = 0 then _ else
        H.sDisc (H.sep (fun w => ValidNode H M decl v psCanon.reverse w d
          (canonTele H M v ps1.reverse (decl.types.getD d ⟨.anonymous, [], []⟩).indices idxs1))
          (indW H M decl v psCanon.reverse))))
      rw [ite_eq_right hlev0, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_sep]
      have hgetD : decl.types.getD d ⟨.anonymous, [], []⟩ = decl.types[d] := by
        rw [List.getD, List.getElem?_eq_getElem hd, Option.getD_some]
      rw [hgetD, hIdxs1Eq]
      exact ⟨(indW_spec hcl huses hM hwfb hlen hok hlevEq hpsCanonRefl).2 hValidNode, hValidNode⟩
    exact ⟨hPackEq, hValidNode, hMemCar⟩

/-! ## 3. Constructor Typing Soundness (`ctor_typing_ok`) -/

/-- Helper: `findCtor` inside `addCtorsInterp` finds `(d, ci)` for `decl.types[d].ctors[ci].name`.
-/
theorem addCtorsInterp_ctor_val {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M M_ind : ConstInterp H} {decl : VInductDecl} {env : VEnv}
    (hwf : decl.WF env) {d : Nat} (hd : d < decl.types.length)
    {ci : Nat} (hci : ci < decl.types[d].ctors.length) (us : List Nat) :
    let c := decl.types[d].ctors[ci]
    let v := fun i => us.getD i 0
    (addCtorsInterp H M M_ind decl).val c.name us =
      curriedLam H M_ind v [] (decl.params ++ c.fields) fun fullRev =>
        if decl.level.eval v = 0 then H.empty
        else
          let psRev := fullRev.drop c.fields.length
          let psCanon := canonTele H M v [] decl.params psRev.reverse
          let vals := (fullRev.take c.fields.length).reverse
          packNode H M decl v psCanon.reverse d ci c vals := by
  intro c v
  have hndC : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).Nodup := by
    have h1 := hwf.names_nodup
    simp only [VInductDecl.allDeclaredNames, List.nodup_append] at h1
    exact h1.1.2.1
  have hgoC_hit : ∀ (nm : VName) (d0 : Nat) (rest : List VInductType) (ci0 : Nat)
      (cs : List VInductCtor),
      (cs.map VInductCtor.name).Nodup →
      ∀ (m : Nat) (hm : m < cs.length), cs[m].name = nm →
        addCtorsInterp.goT.goC nm d0 rest ci0 cs = some (d0, ci0 + m) := by
    intro nm d0 rest ci0 cs
    induction cs generalizing ci0 with
    | nil => intro _ m hm; cases hm
    | cons c0 rs ihc =>
      intro hndc m hm hnm
      simp only [List.map_cons, List.nodup_cons] at hndc
      cases m with
      | zero =>
        simp only [List.getElem_cons_zero] at hnm
        simp [addCtorsInterp.goT.goC, hnm]
      | succ m' =>
        have hm' : m' < rs.length := Nat.lt_of_succ_lt_succ hm
        simp only [List.getElem_cons_succ] at hnm
        have hne : c0.name ≠ nm := fun heq =>
          hndc.1 (heq ▸ hnm ▸ List.mem_map.mpr ⟨rs[m'], List.getElem_mem hm', rfl⟩)
        simp only [addCtorsInterp.goT.goC, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true,
          ↓reduceIte]
        have h1 := ihc (ci0 + 1) hndc.2 m' hm' hnm
        simpa [Nat.add_assoc, Nat.add_comm 1] using h1
  have hgoC_miss : ∀ (nm : VName) (d0 : Nat) (rest : List VInductType) (ci0 : Nat)
      (cs : List VInductCtor),
      nm ∉ cs.map VInductCtor.name →
      addCtorsInterp.goT.goC nm d0 rest ci0 cs = addCtorsInterp.goT nm (d0 + 1) rest := by
    intro nm d0 rest ci0 cs
    induction cs generalizing ci0 with
    | nil => intro _; unfold addCtorsInterp.goT.goC; rfl
    | cons c0 rs ihs =>
      intro hnm
      simp only [List.map_cons, List.mem_cons, not_or] at hnm
      simp only [addCtorsInterp.goT.goC, beq_eq_false_iff_ne.mpr (Ne.symm hnm.1),
        Bool.false_eq_true, ↓reduceIte]
      exact ihs (ci0 + 1) hnm.2
  have hfind : ∀ (nm : VName) (d0 : Nat) (ts : List VInductType),
      (ts.flatMap fun it => it.ctors.map VInductCtor.name).Nodup →
      ∀ (k : Nat) (hk : k < ts.length) (j : Nat) (hj : j < ts[k].ctors.length),
        ts[k].ctors[j].name = nm →
        addCtorsInterp.goT nm d0 ts = some (d0 + k, j) := by
    intro nm d0 ts
    induction ts generalizing d0 with
    | nil => intro _ k hk; cases hk
    | cons it rest ih =>
      intro hnd k hk j hj hnm
      simp only [List.flatMap_cons, List.nodup_append] at hnd
      cases k with
      | zero =>
        simp only [addCtorsInterp.goT, Nat.add_zero]
        simpa using hgoC_hit nm d0 rest 0 it.ctors hnd.1 j hj hnm
      | succ k' =>
        have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
        have hj' : j < rest[k'].ctors.length := by simpa using hj
        simp only [List.getElem_cons_succ] at hnm
        have hnotIn : nm ∉ it.ctors.map VInductCtor.name := by
          intro hmem
          have hmemR : nm ∈ rest.flatMap (fun x => x.ctors.map VInductCtor.name) :=
            List.mem_flatMap.mpr ⟨rest[k'], List.getElem_mem hk',
              List.mem_map.mpr ⟨rest[k'].ctors[j], List.getElem_mem hj', hnm⟩⟩
          exact hnd.2.2 _ hmem _ hmemR rfl
        simp only [addCtorsInterp.goT]
        rw [hgoC_miss nm d0 rest 0 it.ctors hnotIn]
        have h2 := ih (d0 + 1) hnd.2.1 k' hk' j hj' hnm
        simpa [Nat.add_assoc, Nat.add_comm 1] using h2
  dsimp only [addCtorsInterp]
  have hf := hfind c.name 0 decl.types hndC d hd ci hci rfl
  simp only [Nat.zero_add] at hf
  rw [hf]
  dsimp only
  rw [List.getElem?_eq_getElem hd]; dsimp only
  rw [List.getElem?_eq_getElem hci]

/-- Every constructor `c` of `decl` is semantically well-typed in `M_ind`! -/
theorem ctor_typing_ok {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us.length = decl.uvars) (hok : okInd us)
    {d : Nat} (hd : d < decl.types.length)
    {ci : Nat} (hci : ci < decl.types[d].ctors.length) :
    let v := fun i => us.getD i 0
    let c := decl.types[d].ctors[ci]
    let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
    let ty := evalExpr H M_ind v [] (decl.ctorTypeExpr decl.types[d] c)
    H.IsSetoid ty ∧ H.mem ((addCtorsInterp H M M_ind decl).val c.name us) (H.car ty) := by
  intro v c M_ind ty
  have hcl1 : (decl.addIndTypes env).Closed :=
    VInductDecl.closed_addIndTypes hcl hwfb.wf.synth_closed
  have hMind : EnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env) M_ind :=
    envModel_addIndTypes_final hcl huses hM hwfb
  have hParamsNo : ∀ A ∈ decl.params, decl.hasIndOcc A = false := fun A hA =>
    hasConst_mono (q := fun n => (env.constants n).isNone) (fun n hn => by
      have hmem : n ∈ decl.allDeclaredNames := by
        simp only [VInductDecl.allDeclaredNames, List.mem_append]
        exact Or.inl (Or.inl (List.contains_iff_mem.mp hn))
      rw [hwfb.wf.names_fresh n hmem]; rfl)
      (vTelescopeWF_usesOnlyDeclared huses (fun _ h => False.elim (List.not_mem_nil h))
        hwfb.wf.params_wf A hA)
  have hCIdxsNo : ∀ e ∈ c.indices, decl.hasIndOcc e = false :=
    (hwfb.wf.ctors_wf decl.types[d] (List.getElem_mem hd) c (List.getElem_mem hci)).2.1
  have hctorsWfb := (hwfb.ok_valid us hlen hok).2.2.2 decl.types[d] (List.getElem_mem hd)
    c (List.getElem_mem hci)
  have hFieldsWfb : VTelescopeWFB InBound (addIndTypesBudget bud decl okInd) (decl.addIndTypes env)
      decl.uvars v decl.params.reverse c.fields := by
    suffices ∀ {fi : Nat} {Γ fs : List VExpr} {ss : List VLevel},
        VCtorFieldsWFB InBound (addIndTypesBudget bud decl okInd) decl (decl.addIndTypes env)
          v fi Γ fs ss →
        VTelescopeWFB InBound (addIndTypesBudget bud decl okInd) (decl.addIndTypes env)
          decl.uvars v Γ fs from this hctorsWfb.1
    intro fi Γ fs ss hcf
    induction hcf with
    | nil => exact .nil
    | cons _ _ hBs hF _ _ ih => exact .cons hBs hF ih
  have hCombWfb : VTelescopeWFB InBound (addIndTypesBudget bud decl okInd) (decl.addIndTypes env)
      decl.uvars v [] (decl.params ++ c.fields) :=
    vTelescopeWFB_append (vTelescopeWFB_addIndTypes hwfb.wf (hwfb.ok_valid us hlen hok).2.1)
      (by rwa [List.append_nil])
  have hfindD : decl.findIndIdx decl.types[d].name = some d :=
    findIndIdx_getElem hwfb.wf hd
  have hCIdxsLen : c.indices.length = decl.types[d].indices.length := by
    suffices ∀ {prev args Js : List VExpr},
        VIndexArgsWFB InBound (addIndTypesBudget bud decl okInd) (decl.addIndTypes env)
          decl.uvars decl.numParams c.fields.length v (c.fields.reverse ++ decl.params.reverse)
          prev args Js → args.length = Js.length from this hctorsWfb.2
    intro prev args Js hiw
    induction hiw with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  -- Simplify `ty` to `curriedPi H M_ind v [] (decl.params ++ c.fields) retBody`!
  have hRetEval : ∀ (xs1 xs2 : List H.Val),
      TeleRel H M_ind v [] [] (decl.params ++ c.fields) xs1 xs2 →
      let ps1 := xs1.take decl.params.length
      let fs1 := xs1.drop decl.params.length
      let ps2 := xs2.take decl.params.length
      let fs2 := xs2.drop decl.params.length
      let idxs1 := c.indices.map (evalExpr H M_ind v (fs1.reverse ++ ps1.reverse))
      let idxs2 := c.indices.map (evalExpr H M_ind v (fs2.reverse ++ ps2.reverse))
      evalExpr H M_ind v xs1.reverse
        (VExpr.apps (.const decl.types[d].name decl.indLvls)
          (VExpr.bvars decl.numParams c.fields.length ++ c.indices)) =
        indFamilyX H M decl d us ps1.reverse idxs1.reverse ∧
      indFamilyX H M decl d us ps1.reverse idxs1.reverse =
        indFamilyX H M decl d us ps2.reverse idxs2.reverse ∧
      H.IsSetoid (indFamilyX H M decl d us ps1.reverse idxs1.reverse) ∧
      H.sEq (indFamilyX H M decl d us ps1.reverse idxs1.reverse)
        (if decl.level.eval v = 0 then H.empty
         else packNode H M decl v (canonTele H M v [] decl.params ps1).reverse d ci c fs1)
        (if decl.level.eval v = 0 then H.empty
         else packNode H M decl v (canonTele H M v [] decl.params ps2).reverse d ci c fs2) := by
    intro xs1 xs2 hxs
    obtain ⟨p1, p2, f1, f2, hsp1, hsp2, hp12, hf12⟩ := hxs.split_append
    have hp1eq : xs1.take decl.params.length = p1 := by
      rw [hsp1, List.take_left' hp12.length_left]
    have hf1eq : xs1.drop decl.params.length = f1 := by
      rw [hsp1, List.drop_left' hp12.length_left]
    have hp2eq : xs2.take decl.params.length = p2 := by
      rw [hsp2, List.take_left' hp12.length_right]
    have hf2eq : xs2.drop decl.params.length = f2 := by
      rw [hsp2, List.drop_left' hp12.length_right]
    rw [hp1eq, hf1eq, hp2eq, hf2eq]
    have hpM : TeleRel H M v [] [] decl.params p1 p2 :=
      teleRel_congr_M (fun e he ρ => evalExpr_addIndTypesInterp_noOcc v ρ (hParamsNo e he)) hp12
    have hf12' : TeleRel H M_ind v p1.reverse p2.reverse c.fields f1 f2 := by
      simpa only [List.append_nil] using hf12
    have hpack := ctor_pack_sound hcl huses hM hsub hwfb hlen hok hd hci hpM hf12'
    have hIndApp : evalExpr H M_ind v (p1 ++ f1).reverse
        (VExpr.apps (.const decl.types[d].name decl.indLvls)
          (VExpr.bvars decl.numParams c.fields.length ++ c.indices)) =
        indFamilyX H M decl d us p1.reverse
          (c.indices.map (evalExpr H M_ind v (f1.reverse ++ p1.reverse))).reverse := by
      rw [evalExpr_apps_foldApps, evalExpr_const_indLvls H M_ind decl hlen]
      have hHeadD : M_ind.val decl.types[d].name us =
          curriedLam H M v [] (decl.params ++ decl.types[d].indices) (fun fullRev =>
            indFamilyX H M decl d us (fullRev.drop decl.types[d].indices.length)
              (fullRev.take decl.types[d].indices.length)) := by
        dsimp only [M_ind, addIndTypesInterp]
        rw [hfindD]; dsimp only; rw [List.getElem?_eq_getElem hd]
      rw [hHeadD, List.reverse_append]
      have hbvs : (VExpr.bvars decl.numParams c.fields.length).map
          (evalExpr H M_ind v (f1.reverse ++ p1.reverse)) = p1 := by
        rw [evalExpr_bvars H M_ind v _ decl.numParams c.fields.length (by
          simp [VInductDecl.numParams, hf12.length_left, hp12.length_left])]
        rw [List.drop_left' (by simp [hf12.length_left]),
          List.take_of_length_le (by simp [VInductDecl.numParams, hp12.length_left]),
          List.reverse_reverse]
      rw [List.map_append, hbvs]
      have hItDIndNo : ∀ A ∈ decl.types[d].indices, decl.hasIndOcc A = false := fun A hA =>
        hasConst_mono (q := fun n => (env.constants n).isNone) (fun n hn => by
          have hmem : n ∈ decl.allDeclaredNames := by
            simp only [VInductDecl.allDeclaredNames, List.mem_append]
            exact Or.inl (Or.inl (List.contains_iff_mem.mp hn))
          rw [hwfb.wf.names_fresh n hmem]; rfl)
          (vTelescopeWF_usesOnlyDeclared huses (fun T hT =>
            vTelescopeWF_usesOnlyDeclared huses (fun _ h => False.elim (List.not_mem_nil h))
              hwfb.wf.params_wf T (List.mem_reverse.mp hT))
            (hwfb.wf.indices_wf decl.types[d] (List.getElem_mem hd)) A hA)
      have hIdxRel1 : TeleRel H M v p1.reverse p1.reverse decl.types[d].indices
          (c.indices.map (evalExpr H M_ind v (f1.reverse ++ p1.reverse)))
          (c.indices.map (evalExpr H M_ind v (f1.reverse ++ p1.reverse))) := by
        have hctx1 : CtxRel H M_ind v (c.fields.reverse ++ decl.params.reverse)
            (f1.reverse ++ p1.reverse) (f1.reverse ++ p1.reverse) := by
          have h0 := hxs.refl_left.toCtxRel .nil
          rw [hsp1] at h0
          simpa [List.reverse_append, List.append_nil] using h0
        have h1 := vIndexArgsWFB_teleRel hcl1 hMind hctx1
          (by simp [hf12.length_left, hp12.length_left, VInductDecl.numParams])
          (by simp [hf12.length_left, hp12.length_left, VInductDecl.numParams])
          (List.drop_left' (by simp [hf12.length_left]))
          (List.drop_left' (by simp [hf12.length_left]))
          (by simpa [VInductDecl.numParams] using hp12.length_left)
          (by simpa [VInductDecl.numParams] using hp12.length_left)
          hctorsWfb.2 (fun k hk => by
            have h0 := vTelescopeWF_closedN hcl (hwfb.wf.indices_wf decl.types[d] (List.getElem_mem
              hd)) k hk
            simpa [VInductDecl.numParams] using h0)
        simpa [List.map_nil, List.reverse_nil, List.nil_append] using
          teleRel_congr_M (fun e he ρ => evalExpr_addIndTypesInterp_noOcc v ρ (hItDIndNo e he)) h1
      rw [foldApps_curriedLam H M v (hpM.refl_left.append
        (by rw [List.append_nil]; exact hIdxRel1)),
        List.append_nil]
      rw [List.reverse_append, List.drop_left'
        (by rw [List.length_reverse, List.length_map, hCIdxsLen]),
        List.take_left' (by rw [List.length_reverse, List.length_map, hCIdxsLen])]
    rw [hsp1]
    refine ⟨hIndApp, ?_, ?_, ?_⟩
    · dsimp only [indFamilyX]
      have hgetD : decl.types.getD d ⟨.anonymous, [], []⟩ = decl.types[d] := by
        simp [List.getD, List.getElem?_eq_getElem hd]
      change (if decl.level.eval v = 0 then
          propOfPred H (Nonempty (PropNode H M decl v (canonTele H M v [] decl.params
            p1.reverse.reverse).reverse d
            (canonTele H M v p1.reverse (decl.types.getD d ⟨.anonymous, [], []⟩).indices
              (c.indices.map (evalExpr H M_ind v (f1.reverse ++ p1.reverse))).reverse.reverse)))
          else
          H.sDisc (H.sep (fun w =>
            ValidNode H M decl v (canonTele H M v [] decl.params p1.reverse.reverse).reverse w d
            (canonTele H M v p1.reverse (decl.types.getD d ⟨.anonymous, [], []⟩).indices
              (c.indices.map (evalExpr H M_ind v (f1.reverse ++ p1.reverse))).reverse.reverse))
            (indW H M decl v (canonTele H M v [] decl.params p1.reverse.reverse).reverse))) =
        (if decl.level.eval v = 0 then
          propOfPred H (Nonempty (PropNode H M decl v (canonTele H M v [] decl.params
            p2.reverse.reverse).reverse d
            (canonTele H M v p2.reverse (decl.types.getD d ⟨.anonymous, [], []⟩).indices
              (c.indices.map (evalExpr H M_ind v (f2.reverse ++ p2.reverse))).reverse.reverse)))
          else
          H.sDisc (H.sep (fun w =>
            ValidNode H M decl v (canonTele H M v [] decl.params p2.reverse.reverse).reverse w d
            (canonTele H M v p2.reverse (decl.types.getD d ⟨.anonymous, [], []⟩).indices
              (c.indices.map (evalExpr H M_ind v (f2.reverse ++ p2.reverse))).reverse.reverse))
            (indW H M decl v (canonTele H M v [] decl.params p2.reverse.reverse).reverse)))
      rw [List.reverse_reverse, List.reverse_reverse, List.reverse_reverse, List.reverse_reverse,
        hgetD,
        canonTele_eq_of_teleRel hpM, hpack.2.2.1, hpack.2.2.2.1]
    · by_cases hlev0 : decl.level.eval v = 0
      · have h2 := hpack.2.2.2.2
        rw [ite_eq_left hlev0] at h2
        rw [h2.2]; exact H.isSetoid_propTrue
      · dsimp only [indFamilyX]
        change H.IsSetoid (if decl.level.eval v = 0 then _ else
          H.sDisc (H.sep _ (indW H M decl v (canonTele H M v [] decl.params
            p1.reverse.reverse).reverse)))
        rw [ite_eq_right hlev0, List.reverse_reverse]
        obtain ⟨lev, hlevEq⟩ := Nat.exists_eq_succ_of_ne_zero hlev0
        have hPwf := (hwfb.ok_valid us hlen hok).2.1
        have hpsCanRefl : TeleRel H M v [] [] decl.params
            (canonTele H M v [] decl.params p1) (canonTele H M v [] decl.params p1) :=
          (teleRel_canonTele (fun i hi ys1 ys2 hys =>
            (hPwf.sound hcl hM i hi .nil hys).1) hpM).symm.refl_left
        have hWU := (indW_spec hcl huses hM hwfb hlen hok hlevEq hpsCanRefl).1
        have hWtop := H.groth_UTop.1 _ _ hWU (H.U_mem_UTop _ _ _)
        exact H.isSetoid_sDisc (H.groth_UTop.2.2.2.2.2.1 _ _ hWtop)
    · by_cases hlev0 : decl.level.eval v = 0
      · have h2 := hpack.2.2.2.2
        rw [ite_eq_left hlev0] at h2
        rw [ite_eq_left hlev0, ite_eq_left hlev0, h2.2]
        exact H.isSetoid_propTrue.sEq_refl (by
          rw [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton])
      · have h2 := hpack.2.2.2.2
        rw [ite_eq_right hlev0] at h2
        rw [ite_eq_right hlev0, ite_eq_right hlev0]
        have hEq := h2.1
        have hMem := h2.2.2
        dsimp only [indFamilyX] at hMem ⊢
        change H.mem _ (H.car (if decl.level.eval v = 0 then _ else H.sDisc _)) at hMem
        change H.sEq (if decl.level.eval v = 0 then _ else H.sDisc _) _ _
        rw [ite_eq_right hlev0, SemHierarchy.sDisc, H.car_mkSetoid] at hMem
        rw [ite_eq_right hlev0, H.sEq_sDisc]
        exact ⟨hMem, hEq⟩
  have hTyEq : ty = curriedPi H M_ind v [] (decl.params ++ c.fields) fun fullRev =>
      evalExpr H M_ind v fullRev
        (VExpr.apps (.const decl.types[d].name decl.indLvls)
          (VExpr.bvars decl.numParams c.fields.length ++ c.indices)) := by
    dsimp only [ty, VInductDecl.ctorTypeExpr]
    exact evalExpr_foralls H M_ind v _ _ []
  rw [hTyEq, addCtorsInterp_ctor_val hwfb.wf hd hci us]
  have hLam := curriedLam_sEq_curriedPi (H := H) (M := M_ind) (v := v) (ρ1 := []) (ρ2 := [])
    (tele := decl.params ++ c.fields)
    (ty := fun fullRev => evalExpr H M_ind v fullRev
      (VExpr.apps (.const decl.types[d].name decl.indLvls)
        (VExpr.bvars decl.numParams c.fields.length ++ c.indices)))
    (body1 := fun fullRev =>
      if decl.level.eval v = 0 then H.empty
      else
        let psRev := fullRev.drop c.fields.length
        let psCanon := canonTele H M v [] decl.params psRev.reverse
        let vals := (fullRev.take c.fields.length).reverse
        packNode H M decl v psCanon.reverse d ci c vals)
    (body2 := fun fullRev =>
      if decl.level.eval v = 0 then H.empty
      else
        let psRev := fullRev.drop c.fields.length
        let psCanon := canonTele H M v [] decl.params psRev.reverse
        let vals := (fullRev.take c.fields.length).reverse
        packNode H M decl v psCanon.reverse d ci c vals)
    (fun xs1 xs2 hxs => by
      obtain ⟨he1, he12, hS, hsEq⟩ := hRetEval xs1 xs2 hxs
      obtain ⟨he2, _, _, _⟩ := hRetEval xs2 xs2 hxs.symm.refl_left
      have hlen1 : xs1.length = decl.params.length + c.fields.length := by
        simpa [List.length_append] using hxs.length_left
      have hlen2 : xs2.length = decl.params.length + c.fields.length := by
        simpa [List.length_append] using hxs.length_right
      have hdrop1 : (xs1.reverse.drop c.fields.length).reverse = xs1.take decl.params.length := by
        rw [List.drop_reverse, List.reverse_reverse, hlen1, Nat.add_sub_cancel]
      have htake1 : (xs1.reverse.take c.fields.length).reverse = xs1.drop decl.params.length := by
        rw [List.take_reverse, List.reverse_reverse, hlen1, Nat.add_sub_cancel]
      have hdrop2 : (xs2.reverse.drop c.fields.length).reverse = xs2.take decl.params.length := by
        rw [List.drop_reverse, List.reverse_reverse, hlen2, Nat.add_sub_cancel]
      have htake2 : (xs2.reverse.take c.fields.length).reverse = xs2.drop decl.params.length := by
        rw [List.take_reverse, List.reverse_reverse, hlen2, Nat.add_sub_cancel]
      simp only [List.append_nil]
      refine ⟨by rw [he1, he2]; exact he12, he1 ▸ hS, ?_⟩
      rw [he1]
      simpa [hdrop1, htake1, hdrop2, htake2] using hsEq)
    (fun k hk xs1 xs2 hxs => hCombWfb.sound hcl1 hMind k hk .nil hxs)
  exact ⟨hLam.2.1, hLam.2.1.sEq_mem_left hLam.2.2⟩

end

end LeanQbe.T.Examples.LeanKernel.Spec.Model
