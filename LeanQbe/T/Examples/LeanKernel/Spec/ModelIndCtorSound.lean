/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.ModelIndPack

/-!
# Variable Type Uniqueness, `addInduct` Declared-Const Invariant, & Constructor Soundness

Provides three clean theorems needed by `Spec/ModelInductive` (`0` `sorry`, `<= std3`):
1. `IsDefEqB.bvar_type_eq`: semantic uniqueness of types for de Bruijn variables (used to justify
   index-revealed fields in `CanLargeElim` subsingleton elimination!),
2. `envUsesOnlyDeclared_addInduct`: every constant and `VDefEq` synthesized by `decl.addInduct env`
   only references constants declared in `decl.addInduct env`,
3. `ctor_pack_sound` & `envModel_addCtors`: recursive-field independence in `M_ind`, packing
   `ValidNode` (`level ≥ 1`) / `PropNode` (`level = 0`), and typing soundness for every constructor
   of `decl`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.Model

open LeanQbe.T.Examples.LeanKernel.Spec

public section

/-! ## 1. Semantic Uniqueness of Variable Types (`IsDefEqB.bvar_type_eq`) -/

theorem vLookup_unique {Γ : List VExpr} {k : Nat} {A B : VExpr}
    (h1 : VLookup Γ k A) (h2 : VLookup Γ k B) : A = B := by
  induction h1 generalizing B with
  | zero => cases h2; rfl
  | succ _ ih =>
    cases h2 with
    | succ h2' => exact congrArg (fun e => e.liftN 1 0) (ih h2')

/-- Semantic uniqueness of types for de Bruijn variables: if `Γ ⊢ e1 ≡ e2 : T` and `e1 = .bvar k`
or `e2 = .bvar k` where `VLookup Γ k A`, then `evalExpr T = evalExpr A`! -/
theorem IsDefEqB.bvar_type_eq {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H}
    (hcl : env.Closed) (hM : EnvModel H bud env M)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqB InBound bud env U v Γ e1 e2 T) :
    ∀ {k : Nat} {A : VExpr} {ρ : List H.Val},
      CtxRel H M v Γ ρ ρ →
      VLookup Γ k A →
      (e1 = .bvar k ∨ e2 = .bvar k) →
      evalExpr H M v ρ T = evalExpr H M v ρ A := by
  induction h with
  | bvar hl =>
    intro k A ρ _ hlk hor
    rcases hor with he | he <;> (injection he with hk; subst hk; rw [vLookup_unique hl hlk])
  | symm _ ih =>
    intro k A ρ hρ hlk hor
    exact ih hρ hlk hor.symm
  | trans _ _ ih1 ih2 =>
    intro k A ρ hρ hlk hor
    rcases hor with h1 | h2
    · exact ih1 hρ hlk (Or.inl h1)
    · exact ih2 hρ hlk (Or.inr h2)
  | sortDF _ _ _ _ =>
    intro _ _ _ _ _ hor; rcases hor with h | h <;> cases h
  | constDF _ _ _ _ _ _ _ =>
    intro _ _ _ _ _ hor; rcases hor with h | h <;> cases h
  | appDF _ _ _ _ =>
    intro _ _ _ _ _ hor; rcases hor with h | h <;> cases h
  | lamDF _ _ _ _ _ =>
    intro _ _ _ _ _ hor; rcases hor with h | h <;> cases h
  | forallEDF _ _ _ _ _ _ =>
    intro _ _ _ _ _ hor; rcases hor with h | h <;> cases h
  | @defeq Γ0 e1 e2 A0 B0 u hBu hAB _ _ ihe =>
    intro k A ρ hρ hlk hor
    have hABsd := (hAB.sound hcl hM hρ).2.2
    rw [evalExpr_sort_inBound H M v ρ u hBu, H.sEq_USetoid] at hABsd
    exact hABsd.2.symm.trans (ihe hρ hlk hor)
  | @beta Γ0 Adom b a B u hBu hA hb ha ihA ihb iha =>
    intro k A ρ hρ hlk hor
    rcases hor with h1 | h2
    · cases h1
    · have hAsd := (hA.sound hcl hM hρ).2.2
      rw [evalExpr_sort_inBound H M v ρ u hBu, H.sEq_USetoid] at hAsd
      have hAS := H.isSetoid_of_mem_USetoid hAsd.1
      have hasd := ha.sound hcl hM hρ
      have hρ' : CtxRel H M v (Adom :: Γ0) (evalExpr H M v ρ a :: ρ) (evalExpr H M v ρ a :: ρ) :=
        .cons hρ rfl hAS hasd.2.2
      rw [evalExpr_inst0]
      cases b with
      | bvar j =>
        cases j with
        | zero =>
          simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at h2
          have hb0 := ihb hρ' (.zero (Γ := Γ0) (A := Adom)) (Or.inl rfl)
          rw [evalExpr_liftN1] at hb0
          have ha0 := iha hρ hlk (Or.inl h2)
          exact hb0.trans ha0
        | succ m =>
          have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
          simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, hne, Nat.add_sub_cancel] at h2
          injection h2 with hm
          subst hm
          have hbm := ihb hρ' (.succ (A := Adom) hlk) (Or.inl rfl)
          rwa [evalExpr_liftN1] at hbm
      | sort _ => cases h2
      | const _ _ => cases h2
      | app _ _ => cases h2
      | lam _ _ => cases h2
      | forallE _ _ => cases h2
  | eta _ _ _ ihf _ =>
    intro k A ρ hρ hlk hor
    rcases hor with h1 | h2
    · cases h1
    · exact ihf hρ hlk (Or.inl h2)
  | proofIrrel _ _ _ _ ih1 ih2 =>
    intro k A ρ hρ hlk hor
    rcases hor with h1 | h2
    · exact ih1 hρ hlk (Or.inl h1)
    · exact ih2 hρ hlk (Or.inl h2)
  | @extra _ df ls hdf _ _ _ =>
    intro k _ _ _ _ hor
    have hclD := hcl.2 df hdf
    rcases hor with h1 | h2
    · have hc := VExpr.closedN_instL (ls := ls) hclD.1.2
      rw [h1] at hc; exact False.elim (Nat.not_lt_zero k hc)
    · have hc := VExpr.closedN_instL (ls := ls) hclD.2.1.2
      rw [h2] at hc; exact False.elim (Nat.not_lt_zero k hc)

/-! ## 2. `EnvUsesOnlyDeclared` Preservation for `decl.addInduct env` -/

private theorem hasConst_mkStructProjs {p : VName → Bool} {itName : VName}
    {fields : List VExpr} {fieldSorts : List VLevel} {params : List VExpr}
    {lvls : List VLevel} {s : VExpr}
    (hit : p itName = false) (hrec : p itName.mkRec = false)
    (hfields : ∀ f ∈ fields, f.hasConst p = false)
    (hparams : ∀ a ∈ params, a.hasConst p = false)
    (hs : s.hasConst p = false) :
    ∀ n, ∀ e ∈ mkStructProjs itName fields fieldSorts params lvls s n, e.hasConst p = false := by
  intro n
  induction n generalizing params s with
  | zero => intro _ h; cases h
  | succ k ih =>
    intro e he
    simp only [mkStructProjs, List.mem_append, List.mem_singleton] at he
    rcases he with hprev | rfl
    · exact ih hparams hs e hprev
    · apply hasConst_apps (by simp [VExpr.hasConst, hrec])
      intro a ha
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with hp | rfl | rfl | rfl
      · exact hparams a hp
      · -- motive
        simp only [VExpr.hasConst, Bool.or_eq_false_iff]
        refine ⟨hasConst_apps (by simp [VExpr.hasConst, hit]) hparams, ?_⟩
        apply hasConst_instList_false
        · rw [hasConst_instL]
          simp only [List.getD]
          cases hget : fields[k]? with
          | none => rfl
          | some fk => exact hfields fk (List.mem_of_getElem? hget)
        · intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h1
            rw [hasConst_liftN]; exact hparams y hy
          · exact ih (fun y hy => by
              obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
              rw [hasConst_liftN]; exact hparams z hz) rfl x h2
      · -- minor
        apply hasConst_lams _ rfl
        intro x hx
        rw [List.mem_mapIdx] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        apply hasConst_instList_false
        · rw [hasConst_instL]; exact hfields _ (List.getElem_mem hj)
        · intro y hy
          rcases List.mem_append.mp hy with h1 | h2
          · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h1
            rw [hasConst_liftN]; exact hparams z hz
          · exact hasConst_bvars p j 0 y h2
      · exact hs

private theorem addIndTypes_defeqs_s (decl : VInductDecl) (env : VEnv) :
    (decl.addIndTypes env).defeqs = env.defeqs := by
  unfold VInductDecl.addIndTypes; generalize decl.types = ts
  induction ts generalizing env with | nil => rfl | cons _ _ ih => exact ih _

private theorem addCtors_defeqs_s (decl : VInductDecl) (env : VEnv) :
    (decl.addCtors env).defeqs = env.defeqs := by
  unfold VInductDecl.addCtors; generalize decl.types = ts
  induction ts generalizing env with
  | nil => rfl
  | cons it _ ih =>
    rw [List.foldl_cons, ih]; generalize it.ctors = cs
    induction cs generalizing env with | nil => rfl | cons _ _ ihc => exact ihc _

private theorem addRecs_defeqs_s (decl : VInductDecl) (env : VEnv) :
    (decl.addRecs env).defeqs = env.defeqs := by
  unfold VInductDecl.addRecs
  suffices ∀ d acc ts, (VInductDecl.addRecs.go decl d acc ts).defeqs = acc.defeqs from
    this 0 env decl.types
  intro d acc ts; induction ts generalizing d acc with | nil => rfl | cons _ _ ih => exact ih _ _

private theorem addInduct_allDefEqs_usesOnlyDeclared {decl : VInductDecl}
    (p : VName → Bool)
    (hindP : ∀ d (hd : d < decl.types.length), p decl.types[d].name = false)
    (hctorP : ∀ d (hd : d < decl.types.length) ci (hci : ci < decl.types[d].ctors.length),
      p decl.types[d].ctors[ci].name = false)
    (hrecP : ∀ d (hd : d < decl.types.length), p decl.types[d].name.mkRec = false)
    (hParamsP : ∀ A ∈ decl.params, A.hasConst p = false)
    (hFieldsAndCtorIdxsP : ∀ it ∈ decl.types, ∀ c ∈ it.ctors,
      (∀ f ∈ c.fields, f.hasConst p = false) ∧ (∀ idx ∈ c.indices, idx.hasConst p = false))
    (hMotiveBaseP : ∀ d (hd : d < decl.types.length),
      (decl.motiveBase decl.types[d]).hasConst p = false)
    (hMotiveTeleP : ∀ m ∈ decl.motiveTele, m.hasConst p = false)
    (hMinorBaseP : ∀ d (hd : d < decl.types.length) ci (hci : ci < decl.types[d].ctors.length),
      (decl.minorBase d decl.types[d].ctors[ci]).hasConst p = false)
    (hAllCtorsMem : ∀ entry ∈ decl.allCtors,
      ∃ (hd : entry.1 < decl.types.length) (ci : Nat)
        (hci : ci < decl.types[entry.1].ctors.length),
        entry.2 = decl.types[entry.1].ctors[ci])
    (hMinorTeleP : ∀ m ∈ decl.minorTele, m.hasConst p = false)
    (hRecCallP : ∀ it ∈ decl.types, ∀ c ∈ it.ctors, ∀ entry ∈ decl.recFieldsOf c,
      (decl.mkRecCall c.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).hasConst p =
        false) :
    ∀ df ∈ decl.allDefEqs,
      df.lhs.hasConst p = false ∧ df.rhs.hasConst p = false ∧ df.type.hasConst p = false := by
  intro df hmem
  simp only [VInductDecl.allDefEqs, List.mem_append] at hmem
  rcases hmem with (((hiota | hk) | heta) | hproj) | hunit
  · have hgo : ∀ (mi : Nat) (cs : List (Nat × VInductCtor)),
        (∀ e ∈ cs, ∃ (hd : e.1 < decl.types.length) (ci : Nat)
          (hci : ci < decl.types[e.1].ctors.length), e.2 = decl.types[e.1].ctors[ci]) →
        df ∈ VInductDecl.iotaDefEqs.go decl mi cs →
        df.lhs.hasConst p = false ∧ df.rhs.hasConst p = false ∧ df.type.hasConst p = false := by
      intro mi cs
      induction cs generalizing mi with
      | nil => intro _ hm; cases hm
      | cons entry rest ih =>
        intro hall hm
        obtain ⟨hd, ci, hci, hce⟩ := hall entry List.mem_cons_self
        simp only [VInductDecl.iotaDefEqs.go, List.getElem?_eq_getElem hd, List.mem_cons] at hm
        rcases hm with rfl | hm'
        · dsimp only [VInductDecl.mkIotaDefEq]
          rw [hce]
          have htele : ∀ A ∈ decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
              decl.types[entry.1].ctors[ci].fields.mapIdx (fun i fi =>
                (decl.shiftRec fi).liftN (decl.types.length + decl.allCtors.length) i),
              A.hasConst p = false := by
            intro A hA
            simp only [List.mem_append] at hA
            rcases hA with ((h1 | h2) | h3) | h4
            · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h1; rw [hasConst_shiftRec]; exact hParamsP y hy
            · exact hMotiveTeleP A h2
            · exact hMinorTeleP A h3
            · rw [List.mem_mapIdx] at h4; obtain ⟨i, hi, rfl⟩ := h4
              rw [hasConst_liftN, hasConst_shiftRec]
              exact (hFieldsAndCtorIdxsP _ (List.getElem_mem hd) _ (List.getElem_mem hci)).1 _
                (List.getElem_mem hi)
          have hctorIdxP : ∀ x ∈ decl.types[entry.1].ctors[ci].indices.map
              (fun idx => (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length)
                decl.types[entry.1].ctors[ci].fields.length), x.hasConst p = false := by
            intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            rw [hasConst_liftN, hasConst_shiftRec]
            exact (hFieldsAndCtorIdxsP _ (List.getElem_mem hd) _ (List.getElem_mem hci)).2 y hy
          have hctorAppP : ∀ n1 n2, (VExpr.apps
              (.const decl.types[entry.1].ctors[ci].name decl.indLvlsInRec)
              (VExpr.bvars decl.numParams n1 ++ VExpr.bvars n2 0)).hasConst p = false :=
                fun n1 n2 => by
            apply hasConst_apps (show (VExpr.const _ _).hasConst p = false from hctorP _ hd ci hci)
            intro x hx; rcases List.mem_append.mp hx with h1 | h2
            · exact hasConst_bvars p _ _ x h1
            · exact hasConst_bvars p _ _ x h2
          refine ⟨hasConst_lams htele ?_, hasConst_lams htele ?_, hasConst_foralls htele ?_⟩
          · apply hasConst_apps (show (VExpr.const _ _).hasConst p = false from hrecP _ hd)
            intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with (((h1 | h2) | h3) | h4) | rfl
            · exact hasConst_bvars p _ _ x h1
            · exact hasConst_bvars p _ _ x h2
            · exact hasConst_bvars p _ _ x h3
            · exact hctorIdxP x h4
            · exact hctorAppP _ _
          · apply hasConst_apps rfl
            intro x hx; rcases List.mem_append.mp hx with h1 | h2
            · exact hasConst_bvars p _ _ x h1
            · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp h2
              exact hRecCallP _ (List.getElem_mem hd) _ (List.getElem_mem hci) e0 he0
          · apply hasConst_apps rfl
            intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with h1 | rfl
            · exact hctorIdxP x h1
            · exact hctorAppP _ _
        · exact ih (mi + 1) (fun x hx => hall x (List.mem_cons_of_mem entry hx)) hm'
    exact hgo 0 decl.allCtors hAllCtorsMem hiota
  · unfold VInductDecl.kDefEq? at hk
    split at hk
    · cases hk
    · cases hts : decl.types with
      | nil => rw [hts] at hk; cases hk
      | cons it rest =>
        cases rest with
        | cons _ _ => rw [hts] at hk; cases hk
        | nil =>
          rw [hts] at hk; dsimp only at hk
          cases hcs : it.ctors with
          | nil => rw [hcs] at hk; cases hk
          | cons c cs' =>
            cases cs' with
            | cons _ _ => rw [hcs] at hk; cases hk
            | nil =>
              rw [hcs] at hk; dsimp only at hk
              simp only [Option.mem_toList, Option.some.injEq] at hk
              subst hk
              have hd0 : 0 < decl.types.length := by simp [hts]
              have hci0 : 0 < decl.types[0].ctors.length := by simp [hts, hcs]
              have hit0 : decl.types[0] = it := by simp [hts]
              have hc0 : decl.types[0].ctors[0] = c := by simp [hts, hcs]
              have hrec0 : p it.name.mkRec = false := by rw [← hit0]; exact hrecP 0 hd0
              have hind0 : p it.name = false := by rw [← hit0]; exact hindP 0 hd0
              have hidx2P : ∀ x ∈ c.indices.map (fun idx => (decl.shiftRec idx).liftN 2 0),
                  x.hasConst p = false := fun x hx => by
                obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                rw [hasConst_liftN, hasConst_shiftRec]
                exact (hFieldsAndCtorIdxsP it (by simp [hts]) c (by simp [hcs])).2 y hy
              have hidx3P : ∀ x ∈ (c.indices.map (fun idx => (decl.shiftRec idx).liftN 2 0)).map
                  (fun idx => idx.liftN 1 0), x.hasConst p = false := fun x hx => by
                obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                rw [hasConst_liftN]; exact hidx2P y hy
              have hteleP : ∀ A ∈ decl.params.map decl.shiftRec ++
                  [decl.motiveBase it, decl.minorBase 0 c,
                    VExpr.apps (.const it.name decl.indLvlsInRec)
                      (VExpr.bvars decl.numParams 2 ++
                        c.indices.map (fun idx => (decl.shiftRec idx).liftN 2 0))],
                  A.hasConst p = false := by
                intro A hA
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hA
                rcases hA with h1 | rfl | rfl | rfl
                · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h1; rw [hasConst_shiftRec];
                    exact hParamsP y hy
                · rw [← hit0]; exact hMotiveBaseP 0 hd0
                · rw [← hc0]; exact hMinorBaseP 0 hd0 0 hci0
                · apply hasConst_apps (show (VExpr.const _ _).hasConst p = false from hind0)
                  intro x hx; rcases List.mem_append.mp hx with h1' | h2'
                  · exact hasConst_bvars p _ _ x h1'
                  · exact hidx2P x h2'
              refine ⟨hasConst_lams hteleP ?_, hasConst_lams hteleP rfl, hasConst_foralls hteleP ?_⟩
              · apply hasConst_apps (show (VExpr.const _ _).hasConst p = false from hrec0)
                intro x hx
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with ((h1 | rfl | rfl) | h3) | rfl
                · exact hasConst_bvars p _ _ x h1
                · rfl
                · rfl
                · exact hidx3P x h3
                · rfl
              · apply hasConst_apps rfl
                intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
                rcases hx with h1 | rfl
                · exact hidx3P x h1
                · rfl
  · unfold VInductDecl.structEtaDefEq? at heta
    split at heta
    · cases heta
    · cases hts : decl.types with
      | nil => rw [hts] at heta; cases heta
      | cons it rest =>
        cases rest with
        | cons _ _ => rw [hts] at heta; cases heta
        | nil =>
          rw [hts] at heta; dsimp only at heta
          cases hcs : it.ctors with
          | nil => rw [hcs] at heta; cases heta
          | cons c cs' =>
            cases cs' with
            | cons _ _ => rw [hcs] at heta; cases heta
            | nil =>
              rw [hcs] at heta; dsimp only at heta
              simp only [Option.mem_toList, Option.some.injEq] at heta
              subst heta
              have hd0 : 0 < decl.types.length := by simp [hts]
              have hci0 : 0 < decl.types[0].ctors.length := by simp [hts, hcs]
              have hit0 : decl.types[0] = it := by simp [hts]
              have hc0 : decl.types[0].ctors[0] = c := by simp [hts, hcs]
              have hind0 : p it.name = false := by rw [← hit0]; exact hindP 0 hd0
              have hrec0 : p it.name.mkRec = false := by rw [← hit0]; exact hrecP 0 hd0
              have hctor0 : p c.name = false := by rw [← hc0]; exact hctorP 0 hd0 0 hci0
              have hteleP : ∀ A ∈ decl.params ++
                  [VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 0)],
                  A.hasConst p = false := by
                intro A hA; simp only [List.mem_append, List.mem_singleton] at hA
                rcases hA with h1 | rfl
                · exact hParamsP A h1
                · exact hasConst_apps (show (VExpr.const _ _).hasConst p = false from hind0)
                    (hasConst_bvars p _ _)
              refine ⟨hasConst_lams hteleP rfl, hasConst_lams hteleP ?_, hasConst_foralls hteleP ?_⟩
              · apply hasConst_apps (show (VExpr.const _ _).hasConst p = false from hctor0)
                intro x hx; rcases List.mem_append.mp hx with h1 | h2
                · exact hasConst_bvars p _ _ x h1
                · exact hasConst_mkStructProjs hind0 hrec0
                    (hFieldsAndCtorIdxsP it (by simp [hts]) c (by simp [hcs])).1
                    (hasConst_bvars p _ _) rfl c.fields.length x h2
              · exact hasConst_apps (show (VExpr.const _ _).hasConst p = false from hind0)
                  (hasConst_bvars p _ _)
  · unfold VInductDecl.projRedDefEqs at hproj
    split at hproj
    · cases hproj
    · cases hts : decl.types with
      | nil => rw [hts] at hproj; cases hproj
      | cons it rest =>
        cases rest with
        | cons _ _ => rw [hts] at hproj; cases hproj
        | nil =>
          rw [hts] at hproj; dsimp only at hproj
          cases hcs : it.ctors with
          | nil => rw [hcs] at hproj; cases hproj
          | cons c cs' =>
            cases cs' with
            | cons _ _ => rw [hcs] at hproj; cases hproj
            | nil =>
              rw [hcs] at hproj; dsimp only at hproj
              obtain ⟨i, _, rfl⟩ := List.mem_map.mp hproj
              have hd0 : 0 < decl.types.length := by simp [hts]
              have hci0 : 0 < decl.types[0].ctors.length := by simp [hts, hcs]
              have hit0 : decl.types[0] = it := by simp [hts]
              have hc0 : decl.types[0].ctors[0] = c := by simp [hts, hcs]
              have hind0 : p it.name = false := by rw [← hit0]; exact hindP 0 hd0
              have hrec0 : p it.name.mkRec = false := by rw [← hit0]; exact hrecP 0 hd0
              have hctor0 : p c.name = false := by rw [← hc0]; exact hctorP 0 hd0 0 hci0
              have hfP := (hFieldsAndCtorIdxsP it (by simp [hts]) c (by simp [hcs])).1
              have hteleP : ∀ A ∈ decl.params ++ c.fields, A.hasConst p = false := fun A hA => by
                rcases List.mem_append.mp hA with h1 | h2
                · exact hParamsP A h1
                · exact hfP A h2
              have hctorApp : (VExpr.apps (.const c.name decl.indLvls)
                  (VExpr.bvars decl.numParams c.fields.length ++
                    VExpr.bvars c.fields.length 0)).hasConst p = false := by
                apply hasConst_apps (show (VExpr.const _ _).hasConst p = false from hctor0)
                intro x hx; rcases List.mem_append.mp hx with h1 | h2
                · exact hasConst_bvars p _ _ x h1
                · exact hasConst_bvars p _ _ x h2
              have hlhsB : (mkStructProj it.name c.fields c.fieldSorts
                  (VExpr.bvars decl.numParams c.fields.length) decl.indLvls
                  (VExpr.apps (.const c.name decl.indLvls)
                    (VExpr.bvars decl.numParams c.fields.length ++ VExpr.bvars c.fields.length 0))
                  i).hasConst p = false := by
                have h1 := hasConst_mkStructProjs (fieldSorts := c.fieldSorts)
                  (lvls := decl.indLvls) hind0 hrec0 hfP
                  (hasConst_bvars p decl.numParams c.fields.length) hctorApp (i + 1)
                exact h1 _ (by simp [mkStructProjs, mkStructProj])
              refine ⟨hasConst_lams hteleP hlhsB, hasConst_lams hteleP rfl,
                hasConst_foralls hteleP ?_⟩
              rw [hasConst_liftN]
              simp only [List.getD]
              cases hget : c.fields[i]? with
              | none => rfl
              | some fi => exact hfP fi (List.mem_of_getElem? hget)
  · unfold VInductDecl.unitEqDefEq? at hunit
    split at hunit
    · cases hunit
    · cases hts : decl.types with
      | nil => rw [hts] at hunit; cases hunit
      | cons it rest =>
        cases rest with
        | cons _ _ => rw [hts] at hunit; cases hunit
        | nil =>
          rw [hts] at hunit
          simp only [Option.mem_toList, Option.some.injEq] at hunit
          subst hunit
          have hd0 : 0 < decl.types.length := by simp [hts]
          have hit0 : decl.types[0] = it := by simp [hts]
          have hind0 : p it.name = false := by rw [← hit0]; exact hindP 0 hd0
          have hteleP : ∀ A ∈ decl.params ++
              [VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 0),
               VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 1)],
              A.hasConst p = false := by
            intro A hA
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hA
            rcases hA with h1 | rfl | rfl
            · exact hParamsP A h1
            · exact hasConst_apps (show (VExpr.const _ _).hasConst p = false from hind0)
                (hasConst_bvars p _ _)
            · exact hasConst_apps (show (VExpr.const _ _).hasConst p = false from hind0)
                (hasConst_bvars p _ _)
          exact ⟨hasConst_lams hteleP rfl, hasConst_lams hteleP rfl,
            hasConst_foralls hteleP
              (hasConst_apps (show (VExpr.const _ _).hasConst p = false from hind0)
                (hasConst_bvars p _ _))⟩

/-- Every constant and `VDefEq` in `decl.addInduct env` only uses constants declared in
`decl.addInduct env`! -/
theorem envUsesOnlyDeclared_addInduct {env : VEnv} {decl : VInductDecl}
    (huses : EnvUsesOnlyDeclared env) (hwf : decl.WF env) :
    EnvUsesOnlyDeclared (decl.addInduct env) := by
  let env' := decl.addInduct env
  let p : VName → Bool := fun n => (env'.constants n).isNone
  have hle : env.LE env' := VInductDecl.le_addInduct hwf
  have hleI : env.LE (decl.addIndTypes env) := VInductDecl.le_addIndTypes hwf
  have hlu := addInduct_const_lookup hwf
  have hindP : ∀ d (hd : d < decl.types.length), p decl.types[d].name = false :=
    fun d hd => by simp only [p, env', hlu.1 d hd, Option.isNone_some]
  have hctorP : ∀ d (hd : d < decl.types.length) ci (hci : ci < decl.types[d].ctors.length),
      p decl.types[d].ctors[ci].name = false :=
    fun d hd ci hci => by simp only [p, env', hlu.2.1 d hd ci hci, Option.isNone_some]
  have hrecP : ∀ d (hd : d < decl.types.length), p decl.types[d].name.mkRec = false :=
    fun d hd => by simp only [p, env', hlu.2.2 d hd, Option.isNone_some]
  have hleInd : (decl.addIndTypes env).LE env' := by
    refine ⟨fun nm ci hc => ?_, fun df hd => ?_⟩
    · by_cases hmem : decl.indNames.contains nm = true
      · cases hf : decl.findIndIdx nm with
        | none => rw [(findIndIdx_none_iff decl nm).mp hf] at hmem; cases hmem
        | some d =>
          obtain ⟨hd, hnm⟩ := findIndIdx_some_getElem decl nm hf
          subst hnm
          rw [addIndTypes_lookup_getElem hwf hd] at hc; cases hc
          exact hlu.1 d hd
      · have hno : decl.indNames.contains nm = false := by
          cases h0 : decl.indNames.contains nm with | false => rfl | true =>
            exact False.elim (hmem h0)
        rw [addIndTypes_lookup_none_of_not_ind hno] at hc
        exact hle.1 nm ci hc
    · rw [addIndTypes_defeqs_s] at hd; exact hle.2 df hd
  have hParamsEnv : ∀ A ∈ decl.params, A.hasConst (fun n => (env.constants n).isNone) = false :=
    vTelescopeWF_usesOnlyDeclared huses (fun _ h => False.elim (List.not_mem_nil h)) hwf.params_wf
  have hIdxsEnv : ∀ it ∈ decl.types, ∀ A ∈ it.indices,
      A.hasConst (fun n => (env.constants n).isNone) = false := fun it hit =>
    vTelescopeWF_usesOnlyDeclared huses
      (fun T hT => hParamsEnv T (List.mem_reverse.mp hT)) (hwf.indices_wf it hit)
  have hIndEnvUses : EnvUsesOnlyDeclared (decl.addIndTypes env) := by
    refine ⟨fun c ci hc => ?_, fun df hdf => ?_⟩
    · by_cases hmem : decl.indNames.contains c = true
      · cases hf : decl.findIndIdx c with
        | none => rw [(findIndIdx_none_iff decl c).mp hf] at hmem; cases hmem
        | some d =>
          obtain ⟨hd, hnm⟩ := findIndIdx_some_getElem decl c hf
          subst hnm
          rw [addIndTypes_lookup_getElem hwf hd] at hc; cases hc
          apply hasConst_foralls _ rfl
          intro A hA
          rcases List.mem_append.mp hA with h1 | h2
          · exact hasConst_le_env hleI (hParamsEnv A h1)
          · exact hasConst_le_env hleI (hIdxsEnv _ (List.getElem_mem hd) A h2)
      · have hno : decl.indNames.contains c = false := by
          cases h0 : decl.indNames.contains c with | false => rfl | true =>
            exact False.elim (hmem h0)
        rw [addIndTypes_lookup_none_of_not_ind hno] at hc
        exact hasConst_le_env hleI (huses.1 c ci hc)
    · rw [addIndTypes_defeqs_s] at hdf
      obtain ⟨h1, h2, h3⟩ := huses.2 df hdf
      exact ⟨hasConst_le_env hleI h1, hasConst_le_env hleI h2, hasConst_le_env hleI h3⟩
  have hParamsP : ∀ A ∈ decl.params, A.hasConst p = false := fun A hA =>
    hasConst_le_env hle (hParamsEnv A hA)
  have hIdxsP : ∀ it ∈ decl.types, ∀ A ∈ it.indices, A.hasConst p = false := fun it hit A hA =>
    hasConst_le_env hle (hIdxsEnv it hit A hA)
  have hFieldsAndCtorIdxsP : ∀ it ∈ decl.types, ∀ c ∈ it.ctors,
      (∀ f ∈ c.fields, f.hasConst p = false) ∧ (∀ idx ∈ c.indices, idx.hasConst p = false) := by
    intro it hit c hc
    obtain ⟨hcf, _, hidxWf⟩ := hwf.ctors_wf it hit c hc
    have hcfUses : ∀ {fi Γ fs us},
        (∀ T ∈ Γ, T.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false) →
        VCtorFieldsWF decl (decl.addIndTypes env) fi Γ fs us →
        ∀ f ∈ fs, f.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false := by
      intro fi Γ fs us hΓ ht
      induction ht with
      | nil => intro _ h; cases h
      | cons _ _ hF _ _ ih =>
        have hFu := (isDefEq_usesOnlyDeclared hIndEnvUses hΓ hF).1
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf'
        · exact hFu
        · exact ih (fun T hT => by
            rcases List.mem_cons.mp hT with rfl | hT'
            · exact hFu
            · exact hΓ T hT') f hf'
    have hΓp : ∀ T ∈ decl.params.reverse,
        T.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false := fun T hT =>
      hasConst_le_env hleI (hParamsEnv T (List.mem_reverse.mp hT))
    have hfInd := hcfUses hΓp hcf
    have hidxUses : ∀ {prev args Js},
        VIndexArgsWF (decl.addIndTypes env) decl.uvars decl.numParams c.fields.length
          (c.fields.reverse ++ decl.params.reverse) prev args Js →
        ∀ a ∈ args, a.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false := by
      intro prev args Js hiw
      induction hiw with
      | nil => intro _ h; cases h
      | cons ha _ ih =>
        have hau := (isDefEq_usesOnlyDeclared hIndEnvUses (fun T hT => by
          rcases List.mem_append.mp hT with h1 | h2
          · exact hfInd T (List.mem_reverse.mp h1)
          · exact hΓp T h2) ha).1
        intro a ha'
        rcases List.mem_cons.mp ha' with rfl | ha''
        · exact hau
        · exact ih a ha''
    exact ⟨fun f hf => hasConst_le_env hleInd (hfInd f hf),
      fun a ha => hasConst_le_env hleInd (hidxUses hidxWf a ha)⟩
  -- Helper: `recArgs` and `recIdxs` of any entry in `recFieldsOf c` only use constants in `env'`!
  have hRecEntryP : ∀ it ∈ decl.types, ∀ c ∈ it.ctors,
      ∀ entry ∈ decl.recFieldsOf c,
        (∀ a ∈ entry.2.1, a.hasConst p = false) ∧
        entry.2.2.1 < decl.types.length ∧
        (∀ idx ∈ entry.2.2.2, idx.hasConst p = false) := by
    intro it hit c hc entry hent
    obtain ⟨k, hk, _, _, hparse⟩ := recFieldsOf_go_mem 0 c.fields entry hent
    obtain ⟨hj, _, hFeq, _, _⟩ := parseRecField_spec hparse
    have hfP := (hFieldsAndCtorIdxsP it hit c hc).1 c.fields[k] (List.getElem_mem hk)
    rw [hFeq] at hfP
    have hfor : ∀ (ts : List VExpr) (body : VExpr),
        (VExpr.foralls ts body).hasConst p = false →
        (∀ a ∈ ts, a.hasConst p = false) ∧ body.hasConst p = false := by
      intro ts body
      induction ts with
      | nil => intro h; exact ⟨fun _ hm => False.elim (List.not_mem_nil hm), h⟩
      | cons a rest ih =>
        intro h
        simp only [VExpr.foralls, List.foldr_cons, VExpr.hasConst, Bool.or_eq_false_iff] at h
        obtain ⟨h1, h2⟩ := ih h.2
        exact ⟨fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact h.1
          · exact h1 x hx', h2⟩
    have happs : ∀ (f : VExpr) (args : List VExpr),
        (VExpr.apps f args).hasConst p = false → ∀ a ∈ args, a.hasConst p = false := by
      intro f args
      induction args generalizing f with
      | nil => intro _ _ hm; cases hm
      | cons a as ih =>
        intro h x hx
        have h1 := ih (.app f a) h
        rcases List.mem_cons.mp hx with rfl | hx'
        · have hfn : ∀ (g : VExpr) (bs : List VExpr),
              (VExpr.apps g bs).hasConst p = false → g.hasConst p = false := by
            intro g bs
            induction bs generalizing g with
            | nil => exact id
            | cons b bs' ihb =>
              intro hb
              have hstep := ihb (.app g b) hb
              simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hstep
              exact hstep.1
          have hfa := hfn (.app f x) as h
          simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hfa
          exact hfa.2
        · exact h1 x hx'
    obtain ⟨hArgsP, hBodyP⟩ := hfor _ _ hfP
    have hIdxsAll := happs _ _ hBodyP
    exact ⟨hArgsP, hj, fun idx hidx => hIdxsAll idx (List.mem_append_right _ hidx)⟩
  -- Helper: `motiveTele`, `minorTele`, `mkRecCall`, `recTypeExpr` all have `hasConst p = false`!
  have hMotiveBaseP : ∀ d (hd : d < decl.types.length),
      (decl.motiveBase decl.types[d]).hasConst p = false := fun d hd => by
    apply hasConst_foralls
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      rw [hasConst_shiftRec]; exact hIdxsP _ (List.getElem_mem hd) y hy
    · simp only [VExpr.hasConst, Bool.or_false]
      apply hasConst_apps (by simp [VExpr.hasConst, hindP d hd])
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hasConst_bvars p _ _ x h1
      · exact hasConst_bvars p _ _ x h2
  have hMotiveTeleP : ∀ m ∈ decl.motiveTele, m.hasConst p = false := by
    intro m hm
    rw [VInductDecl.motiveTele, List.mem_mapIdx] at hm
    obtain ⟨k, hk, rfl⟩ := hm
    rw [hasConst_liftN]; exact hMotiveBaseP k hk
  have hMinorBaseP : ∀ d (hd : d < decl.types.length) ci (hci : ci < decl.types[d].ctors.length),
      (decl.minorBase d decl.types[d].ctors[ci]).hasConst p = false := fun d hd ci hci => by
    let it := decl.types[d]
    let c := it.ctors[ci]
    apply hasConst_foralls
    · intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · rw [List.mem_mapIdx] at h1
        obtain ⟨i, hi, rfl⟩ := h1
        rw [hasConst_liftN, hasConst_shiftRec]
        exact (hFieldsAndCtorIdxsP it (List.getElem_mem hd) c (List.getElem_mem hci)).1 _
          (List.getElem_mem hi)
      · rw [List.mem_mapIdx] at h2
        obtain ⟨t, ht, rfl⟩ := h2
        rw [hasConst_liftN]
        have hre := hRecEntryP it (List.getElem_mem hd) c (List.getElem_mem hci) _ (List.getElem_mem
          ht)
        apply hasConst_foralls
        · intro y hy
          rw [List.mem_mapIdx] at hy
          obtain ⟨a, ha, rfl⟩ := hy
          rw [hasConst_liftN, hasConst_liftN, hasConst_shiftRec]
          exact hre.1 _ (List.getElem_mem ha)
        · apply hasConst_apps rfl
          intro y hy
          rcases List.mem_append.mp hy with h1' | h2'
          · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h1'
            rw [hasConst_liftN, hasConst_liftN, hasConst_shiftRec]; exact hre.2.2 z hz
          · simp only [List.mem_singleton] at h2'; subst h2'
            exact hasConst_apps rfl (hasConst_bvars p _ _)
    · apply hasConst_apps rfl
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h1
        rw [hasConst_liftN, hasConst_liftN, hasConst_shiftRec]
        exact (hFieldsAndCtorIdxsP it (List.getElem_mem hd) c (List.getElem_mem hci)).2 y hy
      · simp only [List.mem_singleton] at h2; subst h2
        apply hasConst_apps (by simp [VExpr.hasConst, hctorP d hd ci hci])
        intro y hy
        rcases List.mem_append.mp hy with h1' | h2'
        · exact hasConst_bvars p _ _ y h1'
        · exact hasConst_bvars p _ _ y h2'
  have hAllCtorsMem : ∀ entry ∈ decl.allCtors,
      ∃ (hd : entry.1 < decl.types.length) (ci : Nat)
        (hci : ci < decl.types[entry.1].ctors.length),
        entry.2 = decl.types[entry.1].ctors[ci] := by
    unfold VInductDecl.allCtors
    suffices ∀ (base : Nat) (ts : List VInductType) (e : Nat × VInductCtor),
        e ∈ VInductDecl.allCtors.go base ts →
        ∃ (k : Nat) (hk : k < ts.length), e.1 = base + k ∧
          ∃ (ci : Nat) (hci : ci < ts[k].ctors.length), e.2 = ts[k].ctors[ci] by
      intro entry hent
      obtain ⟨k, hk, h1, ci, hci, h2⟩ := this 0 decl.types entry hent
      simp only [Nat.zero_add] at h1
      exact ⟨h1 ▸ hk, ci, by simpa [h1] using hci, by simpa [h1] using h2⟩
    intro base ts
    induction ts generalizing base with
    | nil => intro _ hm; cases hm
    | cons it rest ih =>
      intro e hm
      simp only [VInductDecl.allCtors.go, List.mem_append, List.mem_map] at hm
      rcases hm with ⟨c, hc, rfl⟩ | hm'
      · obtain ⟨ci, hci, rfl⟩ := List.mem_iff_getElem.mp hc
        exact ⟨0, Nat.zero_lt_succ _, rfl, ci, hci, rfl⟩
      · obtain ⟨k, hk, h1, ci, hci, h2⟩ := ih (base + 1) e hm'
        exact ⟨k + 1, Nat.succ_lt_succ hk, by omega, ci, hci, h2⟩
  have hMinorTeleP : ∀ m ∈ decl.minorTele, m.hasConst p = false := by
    intro m hm
    rw [VInductDecl.minorTele, List.mem_mapIdx] at hm
    obtain ⟨mi, hmi, rfl⟩ := hm
    rw [hasConst_liftN]
    obtain ⟨hd, ci, hci, hce⟩ := hAllCtorsMem _ (List.getElem_mem hmi)
    rw [hce]; exact hMinorBaseP _ hd ci hci
  have hRecCallP : ∀ it ∈ decl.types, ∀ c ∈ it.ctors, ∀ entry ∈ decl.recFieldsOf c,
      (decl.mkRecCall c.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).hasConst p =
        false := by
    intro it hit c hc entry hent
    have hre := hRecEntryP it hit c hc entry hent
    unfold VInductDecl.mkRecCall
    apply hasConst_lams
    · intro x hx
      rw [List.mem_mapIdx] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      rw [hasConst_liftN, hasConst_liftN, hasConst_shiftRec]
      exact hre.1 _ (List.getElem_mem ha)
    · simp only [List.getElem?_eq_getElem hre.2.1]
      apply hasConst_apps (by simp [VExpr.hasConst, hrecP _ hre.2.1])
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (((h1 | h2) | h3) | h4) | rfl
      · exact hasConst_bvars p _ _ x h1
      · exact hasConst_bvars p _ _ x h2
      · exact hasConst_bvars p _ _ x h3
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h4
        rw [hasConst_liftN, hasConst_liftN, hasConst_shiftRec]; exact hre.2.2 y hy
      · exact hasConst_apps rfl (hasConst_bvars p _ _)
  -- Now prove both conjuncts of `EnvUsesOnlyDeclared env'`!
  refine ⟨fun nm ci hc => ?_, fun df hdf => ?_⟩
  · by_cases hmem : nm ∈ decl.allDeclaredNames
    · simp only [VInductDecl.allDeclaredNames, List.mem_append, List.mem_map, List.mem_flatMap]
        at hmem
      rcases hmem with (⟨it, hit, rfl⟩ | ⟨it, hit, c, hc', rfl⟩) | ⟨it, hit, rfl⟩
      · obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.mp hit
        rw [hlu.1 d hd] at hc; cases hc
        apply hasConst_foralls _ rfl
        intro A hA
        rcases List.mem_append.mp hA with h1 | h2
        · exact hParamsP A h1
        · exact hIdxsP _ (List.getElem_mem hd) A h2
      · obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.mp hit
        obtain ⟨ci', hci', rfl⟩ := List.mem_iff_getElem.mp hc'
        rw [hlu.2.1 d hd ci' hci'] at hc; cases hc
        apply hasConst_foralls
        · intro A hA
          rcases List.mem_append.mp hA with h1 | h2
          · exact hParamsP A h1
          · exact (hFieldsAndCtorIdxsP _ (List.getElem_mem hd) _ (List.getElem_mem hci')).1 A h2
        · apply hasConst_apps (show (VExpr.const _ _).hasConst p = false from hindP d hd)
          intro A hA
          rcases List.mem_append.mp hA with h1 | h2
          · exact hasConst_bvars p _ _ A h1
          · exact (hFieldsAndCtorIdxsP _ (List.getElem_mem hd) _ (List.getElem_mem hci')).2 A h2
      · obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.mp hit
        rw [hlu.2.2 d hd] at hc; cases hc
        apply hasConst_foralls _ (hasConst_apps rfl fun x hx => by
          rcases List.mem_append.mp hx with h1 | h2
          · exact hasConst_bvars p _ _ x h1
          · simp only [List.mem_singleton] at h2; subst h2; rfl)
        intro A hA
        simp only [List.mem_append, List.mem_singleton] at hA
        rcases hA with (((h1 | h2) | h3) | h4) | rfl
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h1
          rw [hasConst_shiftRec]; exact hParamsP y hy
        · exact hMotiveTeleP A h2
        · exact hMinorTeleP A h3
        · rw [List.mem_mapIdx] at h4
          obtain ⟨j, hj, rfl⟩ := h4
          rw [hasConst_liftN, hasConst_shiftRec];
            exact hIdxsP _ (List.getElem_mem hd) _ (List.getElem_mem hj)
        · apply hasConst_apps (show (VExpr.const _ _).hasConst p = false from hindP d hd)
          intro x hx
          rcases List.mem_append.mp hx with h1' | h2'
          · exact hasConst_bvars p _ _ x h1'
          · exact hasConst_bvars p _ _ x h2'
    · rw [addInduct_lookup_old hmem] at hc
      exact hasConst_le_env hle (huses.1 nm ci hc)
  · rcases hdf with hdf | hmem
    · have hdf' : env.defeqs df := by
        rw [addRecs_defeqs_s, addCtors_defeqs_s, addIndTypes_defeqs_s] at hdf
        exact hdf
      obtain ⟨h1, h2, h3⟩ := huses.2 df hdf'
      exact ⟨hasConst_le_env hle h1, hasConst_le_env hle h2, hasConst_le_env hle h3⟩
    · exact addInduct_allDefEqs_usesOnlyDeclared p hindP hctorP hrecP hParamsP
        hFieldsAndCtorIdxsP hMotiveBaseP hMotiveTeleP hMinorBaseP hAllCtorsMem hMinorTeleP
        hRecCallP df hmem

end

end LeanQbe.T.Examples.LeanKernel.Spec.Model
