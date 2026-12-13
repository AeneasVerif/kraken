/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.ModelInductive

/-!
# Inductive $\iota$-Reduction & K-Reduction Soundness (`LeanKernel/Spec/ModelIndIota`)

Proves semantic soundness of the recursor evaluation rules and the synthesized $\iota$-reduction
and K-reduction `VDefEq`s (`0` `sorry`, `<= std3`):
- `addInductInterp_ctor_apply` & `addInductInterp_rec_apply`: exact evaluation of constructors
  and recursors on well-typed argument tuples under `addInductInterp H M decl`,
- `unpackFields_teleRel_orig`: unpacked fields from `packNR`/`packBranch` are `TeleRel`-equivalent
  to the original constructor field tuple `fs`,
- `iotaDefEqs_ok`: every `df ∈ decl.iotaDefEqs` holds semantically in `addInductInterp H M decl`,
- `kDefEq_ok`: if `decl.kDefEq? = some df`, then `df` holds semantically in `addInductInterp H M
decl`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.Model

open LeanQbe.T.Examples.LeanKernel.Spec

public section

/-! ## 1. No-Recursor Evaluation Helpers & Exact Ctor/Rec Evaluation -/

/-- Helper: any expression whose constants are all in `decl.addIndTypes env` has no rec names. -/
theorem hasConst_noRec_of_indOnly {env : VEnv} {decl : VInductDecl} (hwf : decl.WF env)
    {e : VExpr} (h : e.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false) :
    e.hasConst (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false := by
  apply hasConst_mono _ h
  intro nm hrec
  have hmem : nm ∈ decl.types.map fun it => it.name.mkRec := List.contains_iff_mem.mp hrec
  have hmemAll : nm ∈ decl.allDeclaredNames := by
    simp only [VInductDecl.allDeclaredNames, List.mem_append]; exact Or.inr hmem
  have hfresh : env.constants nm = none := hwf.names_fresh nm hmemAll
  have hnd := hwf.names_nodup
  simp only [VInductDecl.allDeclaredNames, List.nodup_append] at hnd
  have hnotInd : ∀ it ∈ decl.types, nm ≠ it.name := by
    intro it hit heq; subst heq
    exact hnd.2.2 it.name (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨it, hit, rfl⟩)))
      it.name hmem rfl
  have hnone : (decl.addIndTypes env).constants nm = none := by
    unfold VInductDecl.addIndTypes
    suffices ∀ (acc : VEnv) (ts : List VInductType),
        acc.constants nm = none → (∀ it ∈ ts, nm ≠ it.name) →
        (ts.foldl (fun a it =>
          a.addConstRaw it.name ⟨decl.uvars, decl.indTypeExpr it⟩) acc).constants nm =
          none from this env decl.types hfresh hnotInd
    intro acc ts
    induction ts generalizing acc with
    | nil => intro ha _; exact ha
    | cons it rest ih =>
      intro ha hnot
      simp only [List.foldl_cons]
      exact ih (acc.addConstRaw it.name ⟨decl.uvars, decl.indTypeExpr it⟩)
        (by simp [VEnv.addConstRaw, hnot it List.mem_cons_self, ha])
        (fun x hx => hnot x (List.mem_cons_of_mem it hx))
  simp [hnone]

/-- Helper: `c.name` is not a recursor name when `decl.WF env`. -/
theorem ctor_not_rec_name {env : VEnv} {decl : VInductDecl} (hwf : decl.WF env)
    {d : Nat} (hd : d < decl.types.length)
    {ci : Nat} (hci : ci < decl.types[d].ctors.length) :
    decl.types[d].ctors[ci].name ∉ decl.types.map fun it => it.name.mkRec := by
  have hnd := hwf.names_nodup
  simp only [VInductDecl.allDeclaredNames, List.nodup_append] at hnd
  intro hrec
  have hmemC : decl.types[d].ctors[ci].name ∈
      decl.types.flatMap fun it => it.ctors.map VInductCtor.name :=
    List.mem_flatMap.mpr ⟨decl.types[d], List.getElem_mem hd,
      List.mem_map.mpr ⟨decl.types[d].ctors[ci], List.getElem_mem hci, rfl⟩⟩
  exact hnd.2.2 _ (List.mem_append.mpr (Or.inr hmemC)) _ hrec rfl

/-- Helper: `it.name` is not a recursor name when `decl.WF env`. -/
theorem ind_not_rec_name {env : VEnv} {decl : VInductDecl} (hwf : decl.WF env)
    {d : Nat} (hd : d < decl.types.length) :
    decl.types[d].name ∉ decl.types.map fun it => it.name.mkRec := by
  have hnd := hwf.names_nodup
  simp only [VInductDecl.allDeclaredNames, List.nodup_append] at hnd
  intro hrec
  exact hnd.2.2 _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨decl.types[d],
    List.getElem_mem hd, rfl⟩)))
    _ hrec rfl

/-- Helper: `decl.motiveBase`, `decl.ihBase`, `decl.minorBase` have no recursor names. -/
theorem motiveBase_noRec {env : VEnv} {decl : VInductDecl} (huses : EnvUsesOnlyDeclared env)
    (hwf : decl.WF env) {d : Nat} (hd : d < decl.types.length) :
    (decl.motiveBase decl.types[d]).hasConst
      (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false := by
  have hI := decl_indices_levelWF_and_indOnly huses hwf hd
  have hIndNo : (decl.types.map fun it => it.name.mkRec).contains decl.types[d].name = false := by
    cases h0 : (decl.types.map fun it => it.name.mkRec).contains decl.types[d].name with
    | false => rfl
    | true => exact False.elim (ind_not_rec_name hwf hd (List.contains_iff_mem.mp h0))
  have hForalls : ∀ (ts : List VExpr) (b : VExpr),
      (∀ t ∈ ts, t.hasConst (fun n => (decl.types.map fun it =>
        it.name.mkRec).contains n) = false) →
      b.hasConst (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false →
      (VExpr.foralls ts b).hasConst
        (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false := by
    intro ts b hts hb
    induction ts with
    | nil => exact hb
    | cons t rs ih =>
      simp only [VExpr.foralls, List.foldr_cons, VExpr.hasConst, Bool.or_eq_false_iff]
      exact ⟨hts t List.mem_cons_self, ih fun x hx => hts x (List.mem_cons_of_mem t hx)⟩
  have hApps : ∀ (f : VExpr) (as : List VExpr),
      f.hasConst (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false →
      (∀ a ∈ as, a.hasConst (fun n => (decl.types.map fun it =>
        it.name.mkRec).contains n) = false) →
      (f.apps as).hasConst
        (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false := by
    intro f as
    induction as generalizing f with
    | nil => intro hf _; exact hf
    | cons a rs ih =>
      intro hf has
      simp only [VExpr.apps, List.foldl_cons]
      exact ih (.app f a)
        (by simp only [VExpr.hasConst, hf, has a List.mem_cons_self, Bool.or_self])
        (fun x hx => has x (List.mem_cons_of_mem a hx))
  have hBvars : ∀ n k a, a ∈ VExpr.bvars n k →
      a.hasConst (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false := by
    intro n
    induction n with
    | zero => intro k a ha; cases ha
    | succ m ih =>
      intro k a ha
      simp only [VExpr.bvars, List.mem_cons] at ha
      rcases ha with rfl | htl
      · rfl
      · exact ih k a htl
  unfold VInductDecl.motiveBase
  apply hForalls
  · intro t ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    rw [hasConst_shiftRec]
    exact hasConst_noRec_of_indOnly hwf (hI e he).2
  · simp only [VExpr.hasConst, Bool.or_eq_false_iff]
    refine ⟨?_, trivial⟩
    apply hApps (.const _ _) _ hIndNo
    intro a ha
    rcases List.mem_append.mp ha with h1 | h2
    · exact hBvars _ _ _ h1
    · exact hBvars _ _ _ h2

theorem minorBase_noRec {env : VEnv} {decl : VInductDecl} (huses : EnvUsesOnlyDeclared env)
    (hwf : decl.WF env) {d : Nat} (hd : d < decl.types.length)
    {ci : Nat} (hci : ci < decl.types[d].ctors.length) :
    (decl.minorBase d decl.types[d].ctors[ci]).hasConst
      (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false := by
  let c := decl.types[d].ctors[ci]
  have hF_meta := decl_ctorFields_levelWF_and_indOnly huses hwf hd hci
  have hCtorNo : (decl.types.map fun it => it.name.mkRec).contains c.name = false := by
    cases h0 : (decl.types.map fun it => it.name.mkRec).contains c.name with
    | false => rfl
    | true => exact False.elim (ctor_not_rec_name hwf hd hci (List.contains_iff_mem.mp h0))
  have hForalls : ∀ (ts : List VExpr) (b : VExpr),
      (∀ t ∈ ts, t.hasConst (fun n => (decl.types.map fun it =>
        it.name.mkRec).contains n) = false) →
      b.hasConst (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false →
      (VExpr.foralls ts b).hasConst
        (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false := by
    intro ts b hts hb
    induction ts with
    | nil => exact hb
    | cons t rs ih =>
      simp only [VExpr.foralls, List.foldr_cons, VExpr.hasConst, Bool.or_eq_false_iff]
      exact ⟨hts t List.mem_cons_self, ih fun x hx => hts x (List.mem_cons_of_mem t hx)⟩
  have hApps : ∀ (f : VExpr) (as : List VExpr),
      f.hasConst (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false →
      (∀ a ∈ as, a.hasConst (fun n => (decl.types.map fun it =>
        it.name.mkRec).contains n) = false) →
      (f.apps as).hasConst
        (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false := by
    intro f as
    induction as generalizing f with
    | nil => intro hf _; exact hf
    | cons a rs ih =>
      intro hf has
      simp only [VExpr.apps, List.foldl_cons]
      exact ih (.app f a)
        (by simp only [VExpr.hasConst, hf, has a List.mem_cons_self, Bool.or_self])
        (fun x hx => has x (List.mem_cons_of_mem a hx))
  have hBvars : ∀ n k a, a ∈ VExpr.bvars n k →
      a.hasConst (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false := by
    intro n
    induction n with
    | zero => intro k a ha; cases ha
    | succ m ih =>
      intro k a ha
      simp only [VExpr.bvars, List.mem_cons] at ha
      rcases ha with rfl | htl
      · rfl
      · exact ih k a htl
  have hIndOnly_foralls : ∀ (ts : List VExpr) (b : VExpr),
      (VExpr.foralls ts b).hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false →
      (∀ t ∈ ts, t.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false) ∧
      b.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false := by
    intro ts b h
    induction ts with
    | nil => exact ⟨(fun _ hx => nomatch hx), h⟩
    | cons t rs ih =>
      simp only [VExpr.foralls, List.foldr_cons, VExpr.hasConst, Bool.or_eq_false_iff] at h
      obtain ⟨h1, h2⟩ := ih h.2
      refine ⟨fun x hx => ?_, h2⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h.1
      · exact h1 x hx'
  have hIndOnly_apps : ∀ (f : VExpr) (as : List VExpr),
      (f.apps as).hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false →
      f.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false ∧
      (∀ a ∈ as, a.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false) := by
    intro f as
    induction as generalizing f with
    | nil => intro h; exact ⟨h, (fun _ hx => nomatch hx)⟩
    | cons a rs ih =>
      intro h
      simp only [VExpr.apps, List.foldl_cons] at h
      obtain ⟨h1, h2⟩ := ih (.app f a) h
      simp only [VExpr.hasConst, Bool.or_eq_false_iff] at h1
      refine ⟨h1.1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h1.2
      · exact h2 x hx'
  unfold VInductDecl.minorBase
  apply hForalls
  · intro t ht
    rcases List.mem_append.mp ht with ht1 | ht2
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht1
      simp only [List.length_mapIdx] at hi
      simp only [List.getElem_mapIdx]
      rw [hasConst_liftN, hasConst_shiftRec]
      exact hasConst_noRec_of_indOnly hwf (hF_meta.1 _ (List.getElem_mem hi)).2
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht2
      simp only [List.length_mapIdx] at hk
      simp only [List.getElem_mapIdx]
      rw [hasConst_liftN]
      obtain ⟨hfi, _, hparse⟩ := recFieldsOf_spec decl c k hk
      obtain ⟨_, _, hFeq, _, _⟩ := parseRecField_spec hparse
      have hFkInd := (hF_meta.1 _ (List.getElem_mem hfi)).2
      rw [hFeq] at hFkInd
      obtain ⟨hArgsInd, hRetInd⟩ := hIndOnly_foralls _ _ hFkInd
      obtain ⟨_, hAppArgsInd⟩ := hIndOnly_apps _ _ hRetInd
      unfold VInductDecl.ihBase
      apply hForalls
      · intro a ha
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
        simp only [List.length_mapIdx] at hj
        simp only [List.getElem_mapIdx]
        rw [hasConst_liftN, hasConst_liftN, hasConst_shiftRec]
        exact hasConst_noRec_of_indOnly hwf (hArgsInd _ (List.getElem_mem hj))
      · apply hApps _ _ rfl
        intro a ha
        rcases List.mem_append.mp ha with h1 | h2
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
          rw [hasConst_liftN, hasConst_liftN, hasConst_shiftRec]
          exact hasConst_noRec_of_indOnly hwf (hAppArgsInd e (List.mem_append.mpr (Or.inr he)))
        · simp only [List.mem_singleton] at h2; subst h2
          exact hApps _ _ rfl (fun x hx => hBvars _ _ _ hx)
  · apply hApps _ _ rfl
    intro a ha
    rcases List.mem_append.mp ha with h1 | h2
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
      rw [hasConst_liftN, hasConst_liftN, hasConst_shiftRec]
      exact hasConst_noRec_of_indOnly hwf (hF_meta.2 e he).2
    · simp only [List.mem_singleton] at h2; subst h2
      apply hApps (.const _ _) _ hCtorNo
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hBvars _ _ _ h1
      · exact hBvars _ _ _ h2

/-- Evaluation of `VExpr.lams` over a telescope with no recursor names agrees with `curriedLam`
over `M_ctors` (while keeping `M_rec` in the body!). -/
theorem evalExpr_lams_noRec {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {decl : VInductDecl} (v : Nat → Nat) (tele : List VExpr) (body : VExpr)
    (hno : ∀ A ∈ tele,
      A.hasConst (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false) :
    ∀ (ρ : List H.Val),
      evalExpr H (addInductInterp H M decl) v ρ (VExpr.lams tele body) =
      curriedLam H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
        v ρ tele (fun ρ' => evalExpr H (addInductInterp H M decl) v ρ' body) := by
  induction tele with
  | nil => intro _; rfl
  | cons A rest ih =>
    intro ρ
    simp only [VExpr.lams, List.foldr_cons, evalExpr, curriedLam]
    rw [evalExpr_addInductInterp_noRec v ρ (hno A List.mem_cons_self)]
    congr 1; funext x
    exact ih (fun B hB => hno B (List.mem_cons_of_mem A hB)) (x :: ρ)

/-- Evaluation of `VExpr.foralls` over a telescope + body with no recursor names agrees with
`curriedPi` over `M_ctors`. -/
theorem evalExpr_foralls_noRec {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {decl : VInductDecl} (v : Nat → Nat) (tele : List VExpr) (body : VExpr)
    (hno : ∀ A ∈ tele,
      A.hasConst (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false)
    (hnoB : body.hasConst (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false) :
    ∀ (ρ : List H.Val),
      evalExpr H (addInductInterp H M decl) v ρ (VExpr.foralls tele body) =
      curriedPi H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
        v ρ tele (fun ρ' => evalExpr H
          (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl) v ρ' body) :=
            by
  induction tele with
  | nil => intro ρ; exact evalExpr_addInductInterp_noRec v ρ hnoB
  | cons A rest ih =>
    intro ρ
    simp only [VExpr.foralls, List.foldr_cons, evalExpr, curriedPi]
    rw [evalExpr_addInductInterp_noRec v ρ (hno A List.mem_cons_self)]
    congr 1; funext x
    exact ih (fun B hB => hno B (List.mem_cons_of_mem A hB)) (x :: ρ)

/-- Exact constructor application under `addInductInterp H M decl`. -/
theorem addInductInterp_ctor_apply {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    (huses : EnvUsesOnlyDeclared env) (hwf : decl.WF env)
    {d : Nat} (hd : d < decl.types.length)
    {ci : Nat} (hci : ci < decl.types[d].ctors.length)
    (us : List Nat) {ps fs : List H.Val}
    (hps : TeleRel H M (fun i => us.getD i 0) [] [] decl.params ps ps)
    (hfs : TeleRel H (addIndTypesInterp H M decl (indFamilyX H M decl))
      (fun i => us.getD i 0) ps.reverse ps.reverse decl.types[d].ctors[ci].fields fs fs) :
    let v := fun i => us.getD i 0
    let c := decl.types[d].ctors[ci]
    let psCanon := canonTele H M v [] decl.params ps
    foldApps H ((addInductInterp H M decl).val c.name us) (ps ++ fs) =
      if decl.level.eval v = 0 then H.empty
      else packNode H M decl v psCanon.reverse d ci c fs := by
  intro v c psCanon
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  have hParamsNo := decl_params_hasIndOcc_false huses hwf
  rw [addInductInterp_not_rec (ctor_not_rec_name hwf hd hci),
    addCtorsInterp_ctor_val hwf hd hci us]
  have hpsInd : TeleRel H M_ind v [] [] decl.params ps ps :=
    teleRel_congr_M (fun e he ρ => (evalExpr_addIndTypesInterp_noOcc v ρ (hParamsNo e he)).symm) hps
  have hall : TeleRel H M_ind v [] [] (decl.params ++ c.fields) (ps ++ fs) (ps ++ fs) :=
    hpsInd.append (by rw [List.append_nil]; exact hfs)
  rw [foldApps_curriedLam H M_ind v hall]
  dsimp only
  have hfl : (ps ++ fs).reverse ++ [] = fs.reverse ++ ps.reverse := by
    rw [List.append_nil, List.reverse_append]
  rw [hfl, List.drop_left' (by rw [List.length_reverse, hfs.length_left]),
    List.take_left' (by rw [List.length_reverse, hfs.length_left]),
    List.reverse_reverse, List.reverse_reverse]

/-- Exact recursor application under `addInductInterp H M decl`! -/
theorem addInductInterp_rec_apply {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us_rec : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us_rec.length = decl.recUvars)
    (hok : okInd (usIndOfRec decl us_rec))
    {d : Nat} (hd : d < decl.types.length)
    {ps ms mns idxs : List H.Val} {major : H.Val}
    (hps : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0) [] [] decl.params ps ps)
    (hms : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) ps.reverse ps.reverse decl.motiveTele ms ms)
    (hmns : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) (ms.reverse ++ ps.reverse) (ms.reverse ++ ps.reverse)
      decl.minorTele mns mns)
    (hidxs : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0)
      ps.reverse ps.reverse decl.types[d].indices idxs idxs)
    (hmaj : H.mem major (H.car (indFamilyX H M decl d (usIndOfRec decl us_rec)
      ps.reverse idxs.reverse))) :
    let us_ind := usIndOfRec decl us_rec
    let v_ind := fun i => us_ind.getD i 0
    let psCanon := canonTele H M v_ind [] decl.params ps
    let idxsCanon := canonTele H M v_ind ps.reverse decl.types[d].indices idxs
    foldApps H ((addInductInterp H M decl).val decl.types[d].name.mkRec us_rec)
      (ps ++ ms ++ mns ++ idxs ++ [major]) =
      if decl.level.eval v_ind = 0 then
        if decl.largeElim = true then
          @dite _ (Nonempty (PropNode H M decl v_ind psCanon.reverse d idxsCanon))
            (Classical.propDecidable _)
            (fun h => recPropNode H M decl v_ind psCanon.reverse mns (Classical.choice h))
            (fun _ => H.empty)
        else H.empty
      else
        @dite _ (ValidNode H M decl v_ind psCanon.reverse major d idxsCanon)
          (Classical.propDecidable _)
          (fun h => recValidNode H M decl v_ind psCanon.reverse mns major h.acc)
          (fun _ => H.empty) := by
  intro us_ind v_ind psCanon idxsCanon
  let v_rec := fun i => us_rec.getD i 0
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  let M_ctors := addCtorsInterp H M M_ind decl
  let it := decl.types[d]
  let P := decl.numParams
  let M_len := decl.types.length
  let N := decl.allCtors.length
  let J := it.indices.length
  let paramsRec := decl.params.map decl.shiftRec
  let motives := decl.motiveTele
  let minors := decl.minorTele
  let shiftedIdxs := it.indices.mapIdx fun j idx => (decl.shiftRec idx).liftN (M_len + N) j
  let majorTy := (VExpr.const it.name decl.indLvlsInRec).apps
    (VExpr.bvars P (J + M_len + N) ++ VExpr.bvars J 0)
  let fullTele := paramsRec ++ motives ++ minors ++ shiftedIdxs ++ [majorTy]
  have hlenInd : us_ind.length = decl.uvars := usIndOfRec_length decl hlen
  have hP_meta := decl_params_levelWF_and_indOnly huses hwfb.wf
  have hI_meta := decl_indices_levelWF_and_indOnly huses hwfb.wf hd
  have hParamsNo := decl_params_hasIndOcc_false huses hwfb.wf
  have hItDNo : ∀ A ∈ it.indices, decl.hasIndOcc A = false :=
    decl_indices_hasIndOcc_false huses hwfb.wf it (List.getElem_mem hd)
  have hNotCtorD : it.name ∉ decl.types.flatMap fun it' => it'.ctors.map VInductCtor.name := by
    have hnd := hwfb.wf.names_nodup
    simp only [VInductDecl.allDeclaredNames, List.nodup_append] at hnd
    intro hm
    exact hnd.1.2.2 it.name (List.mem_map.mpr ⟨it, List.getElem_mem hd, rfl⟩) it.name hm rfl
  have hmLen : ms.length = M_len := by
    rw [hms.length_left]; simp [VInductDecl.motiveTele, M_len]
  have hnLen : mns.length = N := by
    rw [hmns.length_left]; simp [VInductDecl.minorTele, N]
  have hpsLen : ps.length = P := hps.length_left
  have hisLen : idxs.length = J := hidxs.length_left
  have hpsRec : TeleRel H M_ctors v_rec [] [] paramsRec ps ps := by
    have h1 := (teleRel_shiftRec (M := M_ctors) hlen (fun e he => (hP_meta e he).1)).mpr
      (teleRel_congr_M (fun e he ρ =>
        ((evalExpr_addCtorsInterp_indOnly hwfb.wf v_ind ρ (hP_meta e he).2).trans
          (evalExpr_addIndTypesInterp_noOcc v_ind ρ (hParamsNo e he))).symm) hps)
    exact h1
  have hidxsSh : TeleRel H M_ctors v_rec
      (mns.reverse ++ ms.reverse ++ ps.reverse) (mns.reverse ++ ms.reverse ++ ps.reverse)
      shiftedIdxs idxs idxs := by
    have hMidLen : (mns.reverse ++ ms.reverse).length = M_len + N := by
      rw [List.length_append, List.length_reverse, List.length_reverse, hnLen, hmLen, Nat.add_comm]
    have h1 : TeleRel H M_ctors v_rec ps.reverse ps.reverse (it.indices.map decl.shiftRec) idxs
      idxs :=
      (teleRel_shiftRec (M := M_ctors) hlen (fun e he => (hI_meta e he).1)).mpr
        (teleRel_congr_M (fun e he ρ =>
          ((evalExpr_addCtorsInterp_indOnly hwfb.wf v_ind ρ (hI_meta e he).2).trans
            (evalExpr_addIndTypesInterp_noOcc v_ind ρ (hItDNo e he))).symm) hidxs)
    have h2 := (teleRel_mapIdx_liftN_iff (H := H) (M := M_ctors) (v := v_rec)
      (tele := it.indices.map decl.shiftRec)
      (ρ1a := []) (ρ1mid := mns.reverse ++ ms.reverse) (ρ1b := ps.reverse)
      (ρ2a := []) (ρ2mid := mns.reverse ++ ms.reverse) (ρ2b := ps.reverse)
      rfl rfl).mpr (by simpa only [List.nil_append] using h1)
    have hmapEq : (it.indices.map decl.shiftRec).mapIdx
        (fun j A => A.liftN (mns.reverse ++ ms.reverse).length (([] : List H.Val).length + j)) =
        shiftedIdxs := by
      apply List.ext_getElem (by simp [shiftedIdxs])
      intro k hk1 hk2
      simp only [shiftedIdxs, List.getElem_mapIdx, List.getElem_map, List.length_nil, Nat.zero_add,
        hMidLen]
    rw [hmapEq] at h2
    simpa only [List.nil_append, List.append_assoc] using h2
  have hMajorEq : evalExpr H M_ctors v_rec
      (idxs.reverse ++ (mns.reverse ++ ms.reverse ++ ps.reverse)) majorTy =
      indFamilyX H M decl d us_ind ps.reverse idxs.reverse := by
    dsimp only [majorTy]
    rw [evalExpr_apps_foldApps, evalExpr_const_indLvlsInRec hlen, addCtorsInterp_not_ctor hNotCtorD,
      List.map_append]
    have hHead : M_ind.val it.name us_ind =
        curriedLam H M v_ind [] (decl.params ++ it.indices) (fun fullRev =>
          indFamilyX H M decl d us_ind (fullRev.drop J) (fullRev.take J)) := by
      dsimp only [M_ind, addIndTypesInterp]
      rw [findIndIdx_getElem hwfb.wf hd]; dsimp only
      rw [List.getElem?_eq_getElem hd]
    rw [hHead]
    have htotLen : (idxs.reverse ++ (mns.reverse ++ ms.reverse ++ ps.reverse)).length =
        (J + M_len + N) + P := by
      simp only [List.length_append, List.length_reverse, hisLen, hnLen, hmLen, hpsLen, J, M_len, N,
        P,
        VInductDecl.numParams]
      omega
    have hbP : (VExpr.bvars P (J + M_len + N)).map
        (evalExpr H M_ctors v_rec (idxs.reverse ++ (mns.reverse ++ ms.reverse ++ ps.reverse))) =
          ps := by
      rw [evalExpr_bvars H M_ctors v_rec _ _ _ (by omega)]
      have hst : idxs.reverse ++ (mns.reverse ++ ms.reverse ++ ps.reverse) =
          (idxs.reverse ++ mns.reverse ++ ms.reverse) ++ ps.reverse := by
            simp only [List.append_assoc]
      rw [hst, List.drop_left'
        (by simp only [List.length_append, List.length_reverse, hisLen, hnLen, hmLen]; omega),
        List.take_of_length_le (by rw [List.length_reverse, hpsLen]; exact Nat.le_refl _),
        List.reverse_reverse]
    have hbJ : (VExpr.bvars J 0).map
        (evalExpr H M_ctors v_rec (idxs.reverse ++ (mns.reverse ++ ms.reverse ++ ps.reverse))) =
          idxs := by
      rw [evalExpr_bvars H M_ctors v_rec _ _ _ (by omega), List.drop_zero,
        List.take_left' (by rw [List.length_reverse, hisLen]), List.reverse_reverse]
    rw [hbP, hbJ]
    have hComb := hps.append (by rw [List.append_nil]; exact hidxs)
    rw [foldApps_curriedLam H M v_ind hComb, List.append_nil, List.reverse_append,
      List.drop_left' (by rw [List.length_reverse, hisLen]),
      List.take_left' (by rw [List.length_reverse, hisLen])]
  have hMajS : H.IsSetoid (indFamilyX H M decl d us_ind ps.reverse idxs.reverse) :=
    (indFamilyX_eq_and_isSetoid hcl huses hM hwfb hlenInd hok hd hps hidxs).2
  have hfull : TeleRel H M_ctors v_rec [] [] fullTele
      (ps ++ ms ++ mns ++ idxs ++ [major]) (ps ++ ms ++ mns ++ idxs ++ [major]) := by
    have h1 := hpsRec.append (by rw [List.append_nil]; exact hms)
    have h2 := h1.append (by
      rw [List.append_nil, List.reverse_append]; exact hmns)
    have h3 := h2.append (by
      rw [List.append_nil, List.reverse_append, List.reverse_append]
      simpa only [List.append_assoc] using hidxsSh)
    have h4 : TeleRel H M_ctors v_rec
        ((ps ++ ms ++ mns ++ idxs).reverse ++ []) ((ps ++ ms ++ mns ++ idxs).reverse ++ [])
        [majorTy] [major] [major] := by
      have hr : (ps ++ ms ++ mns ++ idxs).reverse ++ [] =
          idxs.reverse ++ (mns.reverse ++ ms.reverse ++ ps.reverse) := by
        simp only [List.append_nil, List.reverse_append, List.append_assoc]
      rw [hr]
      exact .cons rfl (hMajorEq ▸ hMajS) (hMajorEq ▸ hMajS.sEq_refl hmaj) .nil
    exact h3.append h4
  dsimp only [addInductInterp]
  rw [findRecIdx_getElem hwfb.wf hd]
  dsimp only
  rw [List.getElem?_eq_getElem hd]
  dsimp only
  change foldApps H (curriedLam H M_ctors v_rec [] fullTele _) _ = _
  rw [foldApps_curriedLam H M_ctors v_rec hfull]
  have hRev : (ps ++ ms ++ mns ++ idxs ++ [major]).reverse ++ [] =
      major :: (idxs.reverse ++ (mns.reverse ++ (ms.reverse ++ ps.reverse))) := by
    simp only [List.append_nil, List.reverse_append, List.reverse_singleton,
      List.cons_append, List.nil_append, List.append_assoc]
  rw [hRev]
  have h1 : (major :: (idxs.reverse ++ (mns.reverse ++ (ms.reverse ++
    ps.reverse)))).getD 0 H.empty = major := rfl
  have h2 : (((major :: (idxs.reverse ++ (mns.reverse ++ (ms.reverse ++
    ps.reverse)))).drop 1).take J).reverse =
      idxs := by
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [List.take_left' (by rw [List.length_reverse, hisLen]), List.reverse_reverse]
  have h3 : (((major :: (idxs.reverse ++ (mns.reverse ++ (ms.reverse ++ ps.reverse)))).drop (1 +
    J)).take N).reverse =
      mns := by
    have hst : (major :: (idxs.reverse ++ (mns.reverse ++ (ms.reverse ++ ps.reverse)))).drop (1 +
      J) =
        mns.reverse ++ (ms.reverse ++ ps.reverse) := by
      rw [Nat.add_comm 1 J]
      simp only [List.drop_succ_cons]
      rw [List.drop_left' (by rw [List.length_reverse, hisLen])]
    rw [hst, List.take_left' (by rw [List.length_reverse, hnLen]), List.reverse_reverse]
  have h4 : (major :: (idxs.reverse ++ (mns.reverse ++ (ms.reverse ++ ps.reverse)))).drop (1 + J +
    N + M_len) =
      ps.reverse := by
    have hst : major :: (idxs.reverse ++ (mns.reverse ++ (ms.reverse ++ ps.reverse))) =
        ([major] ++ idxs.reverse ++ mns.reverse ++ ms.reverse) ++ ps.reverse := by
      simp only [List.cons_append, List.nil_append, List.append_assoc]
    rw [hst, List.drop_left'
      (by
        simp only [List.length_append, List.length_singleton, List.length_reverse, hisLen, hnLen,
          hmLen])]
  suffices ∀ (m : H.Val) (is0 mns0 ps0 psR : List H.Val),
      m = major → is0 = idxs → mns0 = mns → ps0 = ps → psR = ps.reverse →
      (if decl.level.eval v_ind = 0 then
        if decl.largeElim = true then
          @dite _ (Nonempty (PropNode H M decl v_ind (canonTele H M v_ind [] decl.params
            ps0).reverse d
              (canonTele H M v_ind psR it.indices is0))) (Classical.propDecidable _)
            (fun h => recPropNode H M decl v_ind (canonTele H M v_ind [] decl.params ps0).reverse
              mns0
              (Classical.choice h))
            (fun _ => H.empty)
        else H.empty
      else
        @dite _ (ValidNode H M decl v_ind (canonTele H M v_ind [] decl.params ps0).reverse m d
            (canonTele H M v_ind psR it.indices is0)) (Classical.propDecidable _)
          (fun h => recValidNode H M decl v_ind (canonTele H M v_ind [] decl.params ps0).reverse
            mns0 m h.acc)
          (fun _ => H.empty)) =
      (if decl.level.eval v_ind = 0 then
        if decl.largeElim = true then
          @dite _ (Nonempty (PropNode H M decl v_ind psCanon.reverse d idxsCanon))
            (Classical.propDecidable _)
            (fun h => recPropNode H M decl v_ind psCanon.reverse mns (Classical.choice h))
            (fun _ => H.empty)
        else H.empty
      else
        @dite _ (ValidNode H M decl v_ind psCanon.reverse major d idxsCanon)
          (Classical.propDecidable _)
          (fun h => recValidNode H M decl v_ind psCanon.reverse mns major h.acc)
          (fun _ => H.empty)) from
    this _ _ _ _ _ h1 h2 h3 (by rw [h4, List.reverse_reverse]) h4
  rintro _ _ _ _ _ rfl rfl rfl rfl rfl
  rfl

/-! ## 2. Unpacked Fields vs Original Fields (`unpackFields_teleRel_orig`) -/

/-- Helper: when `decl.level.eval v = 0`, any well-typed field list `fs` constructs a concrete
`PropNode` with `nrRev = packNR ... fs` and `Classical.choice` recursive subtrees! -/
theorem mkPropNode_of_fs {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us.length = decl.uvars) (hok : okInd us)
    (hlev0 : decl.level.eval (fun i => us.getD i 0) = 0)
    {d : Nat} (hd : d < decl.types.length)
    {ci : Nat} (hci : ci < decl.types[d].ctors.length)
    {ps fs : List H.Val}
    (hps : TeleRel H M (fun i => us.getD i 0) [] [] decl.params ps ps)
    (hfs : TeleRel H (addIndTypesInterp H M decl (indFamilyX H M decl))
      (fun i => us.getD i 0) ps.reverse ps.reverse decl.types[d].ctors[ci].fields fs fs) :
    let v := fun i => us.getD i 0
    let c := decl.types[d].ctors[ci]
    let psCanon := canonTele H M v [] decl.params ps
    let nrRev := packNR H M decl v psCanon.reverse c fs
    let idxsCanon := canonTele H M v psCanon.reverse decl.types[d].indices
      (c.indices.map (evalExpr H M v (nrRev ++ psCanon.reverse)))
    ∃ (_hnr : ValidNR H M decl v psCanon.reverse c nrRev)
      (_ch : ∀ (t : Nat) (ht : t < (decl.recFieldsOf c).length) (xs : List H.Val),
        IsCanonTuple H M v (nrRev.drop (c.fields.length - (decl.recFieldsOf c)[t].1) ++
          psCanon.reverse)
          (decl.recFieldsOf c)[t].2.1 xs →
        PropNode H M decl v psCanon.reverse (decl.recFieldsOf c)[t].2.2.1
          (canonTele H M v psCanon.reverse
            (decl.types.getD (decl.recFieldsOf c)[t].2.2.1 ⟨.anonymous, [], []⟩).indices
            ((decl.recFieldsOf c)[t].2.2.2.map
              (evalExpr H M v (xs.reverse ++ nrRev.drop (c.fields.length -
                (decl.recFieldsOf c)[t].1) ++
                psCanon.reverse))))),
      Nonempty (PropNode H M decl v psCanon.reverse d idxsCanon) := by
  intro v c psCanon nrRev idxsCanon
  have hPack := ctor_pack_sound hcl huses hM hsub hwfb hlen hok hd hci hps hfs
  have hnr : ValidNR H M decl v psCanon.reverse c nrRev := hPack.2.1
  have hPwf := (hwfb.ok_valid us hlen hok).2.1
  have hpsCanonRel : TeleRel H M v [] [] decl.params ps psCanon :=
    teleRel_canonTele (fun i hi ys1 ys2 hys => (hPwf.sound hcl hM i hi .nil hys).1) hps
  have hch : ∀ (t : Nat) (ht : t < (decl.recFieldsOf c).length) (xs : List H.Val),
      IsCanonTuple H M v (nrRev.drop (c.fields.length - (decl.recFieldsOf c)[t].1) ++
        psCanon.reverse)
        (decl.recFieldsOf c)[t].2.1 xs →
      Nonempty (PropNode H M decl v psCanon.reverse (decl.recFieldsOf c)[t].2.2.1
        (canonTele H M v psCanon.reverse
          (decl.types.getD (decl.recFieldsOf c)[t].2.2.1 ⟨.anonymous, [], []⟩).indices
          ((decl.recFieldsOf c)[t].2.2.2.map
            (evalExpr H M v (xs.reverse ++ nrRev.drop (c.fields.length -
              (decl.recFieldsOf c)[t].1) ++
              psCanon.reverse))))) := by
    intro t ht xs hxsCan
    have hrec := recField_recArgs_sound hcl huses hM hsub hwfb hlen hok hd hci ht hps hfs
    have hxsTele : TeleRel H M v ((fs.take (decl.recFieldsOf c)[t].1).reverse ++ ps.reverse)
        ((fs.take (decl.recFieldsOf c)[t].1).reverse ++ ps.reverse)
        (decl.recFieldsOf c)[t].2.1 xs xs := by
      have h0 : TeleRel H M v
          (nrRev.drop (c.fields.length - (decl.recFieldsOf c)[t].1) ++ psCanon.reverse)
          (nrRev.drop (c.fields.length - (decl.recFieldsOf c)[t].1) ++ psCanon.reverse)
          (decl.recFieldsOf c)[t].2.1 xs xs := hxsCan.1
      have hconv : ∀ (k : Nat) (hk : k ≤ (decl.recFieldsOf c)[t].2.1.length),
          TeleRel H M v ((fs.take (decl.recFieldsOf c)[t].1).reverse ++ ps.reverse)
            ((fs.take (decl.recFieldsOf c)[t].1).reverse ++ ps.reverse)
            ((decl.recFieldsOf c)[t].2.1.take k) (xs.take k) (xs.take k) := by
        intro k hk
        induction k with
        | zero => simp [TeleRel.nil]
        | succ k' ih =>
          have hk' : k' < (decl.recFieldsOf c)[t].2.1.length := hk
          have hprev := ih (Nat.le_of_lt hk')
          have hStep := hrec.1 k' hk' (xs.take k') (xs.take k') hprev
          have hxsLen : xs.length = (decl.recFieldsOf c)[t].2.1.length := h0.length_left
          have hkx : k' < xs.length := by omega
          have h0k := (teleRel_getElem_sEq h0 k' hk').2
          have hgetX : xs.getD k' H.empty = xs[k'] := by
            rw [List.getD, List.getElem?_eq_getElem hkx, Option.getD_some]
          rw [hgetX] at h0k
          have hDomEq : evalExpr H M v
              ((xs.take k').reverse ++ ((fs.take (decl.recFieldsOf c)[t].1).reverse ++ ps.reverse))
              (decl.recFieldsOf c)[t].2.1[k'] =
              evalExpr H M v ((xs.take k').reverse ++
                (nrRev.drop (c.fields.length - (decl.recFieldsOf c)[t].1) ++ psCanon.reverse))
                (decl.recFieldsOf c)[t].2.1[k'] := by
            simpa only [List.append_assoc] using hStep.2.1
          rw [List.take_succ_eq_append_getElem hk', List.take_succ_eq_append_getElem hkx]
          apply hprev.append
          exact .cons rfl (by simpa only [List.append_assoc] using hStep.2.2)
            (by rw [hDomEq]; exact h0k) .nil
      have hfull := hconv (decl.recFieldsOf c)[t].2.1.length (Nat.le_refl _)
      rw [List.take_length] at hfull
      have htkX : xs.take (decl.recFieldsOf c)[t].2.1.length = xs :=
        List.take_of_length_le (by rw [h0.length_left]; exact Nat.le_refl _)
      rwa [htkX] at hfull
    have hApp := hrec.2 xs xs hxsTele
    have hCanEq : canonTele H M v
        (nrRev.drop (c.fields.length - (decl.recFieldsOf c)[t].1) ++ psCanon.reverse)
        (decl.recFieldsOf c)[t].2.1 xs = xs := hxsCan.2.symm
    have hIdxsRel := hApp.2.2.1
    rw [hCanEq] at hIdxsRel
    have hIdxsCanEq := canonTele_eq_of_teleRel hIdxsRel
    have hMem := hApp.2.2.2.2
    dsimp only [indFamilyX] at hMem
    rw [ite_eq_left hlev0, List.reverse_reverse, List.reverse_reverse, hIdxsCanEq] at hMem
    by_cases hne : Nonempty (PropNode H M decl v psCanon.reverse (decl.recFieldsOf c)[t].2.2.1
        (canonTele H M v psCanon.reverse
          (decl.types.getD (decl.recFieldsOf c)[t].2.2.1 ⟨.anonymous, [], []⟩).indices
          ((decl.recFieldsOf c)[t].2.2.2.map
            (evalExpr H M v (xs.reverse ++ nrRev.drop (c.fields.length -
              (decl.recFieldsOf c)[t].1) ++
              psCanon.reverse)))))
    · exact hne
    · rw [propOfPred_neg H hne, SemHierarchy.propFalse, H.sEq_sDisc] at hMem
      exact False.elim (H.not_mem_empty _ hMem.1)
  refine ⟨hnr, fun t ht xs hxs => Classical.choice (hch t ht xs hxs),
    ⟨PropNode.mk hd hci nrRev hnr (fun t ht xs hxs => Classical.choice (hch t ht xs hxs))⟩⟩

/-- Helper: `packNRAux` suffix/entry characterization at any field index `k`. -/
theorem packNRAux_drop_and_get {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (decl : VInductDecl) (v : Nat → Nat) (psRev : List H.Val) :
    ∀ (fs : List VExpr) (vals acc : List H.Val) (_h : vals.length = fs.length)
      (k : Nat) (hk : k < fs.length),
      let res := packNRAux H M decl v psRev fs vals acc
      res.drop (fs.length - k) = packNRAux H M decl v psRev (fs.take k) (vals.take k) acc ∧
      res.getD (fs.length - 1 - k) H.empty =
        if decl.hasIndOcc fs[k] then H.empty
        else H.canon (evalExpr H M v ((res.drop (fs.length - k)) ++
          psRev) fs[k]) (vals.getD k H.empty) := by
  intro fs
  induction fs with
  | nil => intro _ _ _ k hk; cases hk
  | cons F rest ih =>
    intro vals acc h k hk
    cases vals with
    | nil => cases h
    | cons x xs =>
      have hxs : xs.length = rest.length := Nat.succ.inj h
      let y := if decl.hasIndOcc F then H.empty else H.canon (evalExpr H M v (acc ++ psRev) F) x
      cases k with
      | zero =>
        simp only [packNRAux, List.length_cons, Nat.sub_zero, List.take_zero,
          List.getElem_cons_zero,
          List.getD_cons_zero]
        have hlenR : (packNRAux H M decl v psRev rest xs (y :: acc)).length =
            acc.length + 1 + rest.length := by
          have h1 := packNRAux_length H M decl v psRev rest xs (y :: acc) hxs
          simp only [List.length_cons] at h1; exact h1
        have hdrop : (packNRAux H M decl v psRev rest xs (y :: acc)).drop (rest.length + 1) = acc :=
          by
          have hsub : ∀ (fs' : List VExpr) (vs' ac' : List H.Val), vs'.length = fs'.length →
              (packNRAux H M decl v psRev fs' vs' ac').drop fs'.length = ac' := by
            intro fs'
            induction fs' with
            | nil => intro vs' ac' _h; cases vs' <;> simp [packNRAux]
            | cons F' rs' ih' =>
              intro vs' ac' hv
              cases vs' with
              | nil => cases hv
              | cons x' xs' =>
                simp only [packNRAux, List.length_cons]
                have h1 := ih' xs'
                  ((if decl.hasIndOcc F' then H.empty
                    else H.canon (evalExpr H M v (ac' ++ psRev) F') x') :: ac')
                  (Nat.succ.inj hv)
                have h2 : ∀ (l : List H.Val) (n : Nat), l.drop (n + 1) = (l.drop n).drop 1 := by
                  intro l n; rw [List.drop_drop, Nat.add_comm]
                rw [h2, h1, List.drop_succ_cons, List.drop_zero]
          have h1 := hsub rest xs (y :: acc) hxs
          have h2 : ∀ (l : List H.Val) (n : Nat), l.drop (n + 1) = (l.drop n).drop 1 := by
            intro l n; rw [List.drop_drop, Nat.add_comm]
          rw [h2, h1, List.drop_succ_cons, List.drop_zero]
        have hget : (packNRAux H M decl v psRev rest xs (y :: acc)).getD rest.length H.empty = y :=
          by
          have hsub : ∀ (fs' : List VExpr) (vs' ac' : List H.Val), vs'.length = fs'.length →
              (packNRAux H M decl v psRev fs' vs' ac').drop fs'.length = ac' := by
            intro fs'
            induction fs' with
            | nil => intro vs' ac' _h; cases vs' <;> simp [packNRAux]
            | cons F' rs' ih' =>
              intro vs' ac' hv
              cases vs' with
              | nil => cases hv
              | cons x' xs' =>
                simp only [packNRAux, List.length_cons]
                have h1 := ih' xs'
                  ((if decl.hasIndOcc F' then H.empty
                    else H.canon (evalExpr H M v (ac' ++ psRev) F') x') :: ac')
                  (Nat.succ.inj hv)
                have h2 : ∀ (l : List H.Val) (n : Nat), l.drop (n + 1) = (l.drop n).drop 1 := by
                  intro l n; rw [List.drop_drop, Nat.add_comm]
                rw [h2, h1, List.drop_succ_cons, List.drop_zero]
          have h1 := hsub rest xs (y :: acc) hxs
          have hlt : rest.length < (packNRAux H M decl v psRev rest xs (y :: acc)).length := by
            omega
          rw [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          have h0 : (packNRAux H M decl v psRev rest xs (y :: acc))[rest.length] =
              ((packNRAux H M decl v psRev rest xs (y ::
                acc)).drop rest.length)[0]'(by rw [h1]; simp) := by
            simp [List.getElem_drop]
          rw [h0]; simp [h1]
        refine ⟨hdrop, ?_⟩
        have hsub0 : rest.length + 1 - 1 = rest.length := by omega
        rw [hsub0, hget, hdrop]
      | succ k' =>
        have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
        have hrec := ih xs (y :: acc) hxs k' hk'
        have hsub1 : (F :: rest).length - (k' + 1) = rest.length - k' := by simp
        have hsub2 : (F :: rest).length - 1 - (k' + 1) = rest.length - 1 - k' := by simp; omega
        simp only [packNRAux, List.take_succ_cons, List.getElem_cons_succ, List.getD_cons_succ]
        rw [hsub1, hsub2]
        exact hrec

/-- Helper: evaluation of a recursive constructor field `c.fields[r]` equals `curriedPi` into
`indFamilyX`. -/
theorem evalExpr_recField_eq_curriedPi {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us.length = decl.uvars) (hok : okInd us)
    {d : Nat} (hd : d < decl.types.length)
    {ci : Nat} (hci : ci < decl.types[d].ctors.length)
    {t : Nat} (ht : t < (decl.recFieldsOf decl.types[d].ctors[ci]).length)
    {ps fs : List H.Val}
    (hps : TeleRel H M (fun i => us.getD i 0) [] [] decl.params ps ps)
    (hfs : TeleRel H (addIndTypesInterp H M decl (indFamilyX H M decl))
      (fun i => us.getD i 0) ps.reverse ps.reverse decl.types[d].ctors[ci].fields fs fs) :
    let v := fun i => us.getD i 0
    let c := decl.types[d].ctors[ci]
    let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
    let entry := (decl.recFieldsOf c)[t]
    evalExpr H M_ind v ((fs.take entry.1).reverse ++ ps.reverse)
        (c.fields[entry.1]'((recFieldsOf_spec decl c t ht).1)) =
      curriedPi H M v ((fs.take entry.1).reverse ++ ps.reverse) entry.2.1 fun ρ' =>
        indFamilyX H M decl entry.2.2.1 us ps.reverse
          (entry.2.2.2.map (evalExpr H M v ρ')).reverse := by
  intro v c M_ind entry
  obtain ⟨hfi, _, hparse⟩ := recFieldsOf_spec decl c t ht
  obtain ⟨hjLt, hRecArgsNo, hFeq, hRecIdxsLen, hRecIdxsNo⟩ := parseRecField_spec hparse
  have hrec := recField_recArgs_sound hcl huses hM hsub hwfb hlen hok hd hci ht hps hfs
  have hPwf := (hwfb.ok_valid us hlen hok).2.1
  have hpsLen : ps.length = decl.numParams := hps.length_left
  have hfsLen : fs.length = c.fields.length := hfs.length_left
  have htakeLen : (fs.take entry.1).length = entry.1 := by
    dsimp only [entry]; rw [List.length_take]; omega
  have hFeq' : c.fields[entry.1]'hfi =
      VExpr.foralls entry.2.1
        ((VExpr.const (decl.types.getD entry.2.2.1 ⟨.anonymous, [], []⟩).name decl.indLvls).apps
          (VExpr.bvars decl.numParams (entry.2.1.length + entry.1) ++ entry.2.2.2)) := by
    have hgetDJ : decl.types.getD entry.2.2.1 ⟨.anonymous, [], []⟩ = decl.types[entry.2.2.1] := by
      rw [List.getD, List.getElem?_eq_getElem hjLt, Option.getD_some]
    rw [hgetDJ, Nat.add_comm entry.2.1.length entry.1]
    exact hFeq
  rw [hFeq', evalExpr_foralls]
  have hcur : ∀ (k : Nat) (hk : k ≤ entry.2.1.length) (xs : List H.Val),
      TeleRel H M v ((fs.take entry.1).reverse ++ ps.reverse)
        ((fs.take entry.1).reverse ++ ps.reverse) (entry.2.1.take k) xs xs →
      curriedPi H M_ind v (xs.reverse ++ (fs.take entry.1).reverse ++ ps.reverse) (entry.2.1.drop k)
        (fun ρ' => evalExpr H M_ind v ρ'
          ((VExpr.const (decl.types.getD entry.2.2.1 ⟨.anonymous, [], []⟩).name decl.indLvls).apps
            (VExpr.bvars decl.numParams (entry.2.1.length + entry.1) ++ entry.2.2.2))) =
      curriedPi H M v (xs.reverse ++ (fs.take entry.1).reverse ++ ps.reverse) (entry.2.1.drop k)
        (fun ρ' => indFamilyX H M decl entry.2.2.1 us ps.reverse
          (entry.2.2.2.map (evalExpr H M v ρ')).reverse) := by
    intro k hk
    have hrem : ∀ (m : Nat), m = entry.2.1.length - k →
        ∀ (xs : List H.Val),
          TeleRel H M v ((fs.take entry.1).reverse ++ ps.reverse)
            ((fs.take entry.1).reverse ++ ps.reverse) (entry.2.1.take k) xs xs →
          curriedPi H M_ind v (xs.reverse ++ (fs.take entry.1).reverse ++
            ps.reverse) (entry.2.1.drop k)
            (fun ρ' => evalExpr H M_ind v ρ'
              ((VExpr.const (decl.types.getD entry.2.2.1 ⟨.anonymous, [],
                []⟩).name decl.indLvls).apps
                (VExpr.bvars decl.numParams (entry.2.1.length + entry.1) ++ entry.2.2.2))) =
          curriedPi H M v (xs.reverse ++ (fs.take entry.1).reverse ++ ps.reverse) (entry.2.1.drop k)
            (fun ρ' => indFamilyX H M decl entry.2.2.1 us ps.reverse
              (entry.2.2.2.map (evalExpr H M v ρ')).reverse) := by
      intro m
      induction m generalizing k with
      | zero =>
        intro hm xs hxs
        have hkEq : k = entry.2.1.length := by omega
        subst hkEq
        rw [List.drop_length, curriedPi, curriedPi]
        rw [List.take_length] at hxs
        have hxsLen : xs.length = entry.2.1.length := hxs.length_left
        have hApp := hrec.2 xs xs hxs
        have hgetDJ : decl.types.getD entry.2.2.1 ⟨.anonymous, [], []⟩ = decl.types[entry.2.2.1] :=
          by
          rw [List.getD, List.getElem?_eq_getElem hjLt, Option.getD_some]
        have hEvalHead : evalExpr H M_ind v (xs.reverse ++ (fs.take entry.1).reverse ++ ps.reverse)
            (.const (decl.types.getD entry.2.2.1 ⟨.anonymous, [], []⟩).name decl.indLvls) =
            curriedLam H M v [] (decl.params ++ decl.types[entry.2.2.1].indices) (fun fullRev =>
              indFamilyX H M decl entry.2.2.1 us
                (fullRev.drop decl.types[entry.2.2.1].indices.length)
                (fullRev.take decl.types[entry.2.2.1].indices.length)) := by
          rw [hgetDJ, evalExpr_const_indLvls H M_ind decl hlen]
          dsimp only [M_ind, addIndTypesInterp]
          rw [findIndIdx_getElem hwfb.wf hjLt]; dsimp only
          rw [List.getElem?_eq_getElem hjLt]
        have htotLen : (xs.reverse ++ (fs.take entry.1).reverse ++ ps.reverse).length =
            (entry.2.1.length + entry.1) + decl.numParams := by
          simp only [List.length_append, List.length_reverse, hxsLen, htakeLen, hpsLen,
            VInductDecl.numParams]
        have hArgs : (VExpr.bvars decl.numParams (entry.2.1.length + entry.1) ++ entry.2.2.2).map
            (evalExpr H M_ind v (xs.reverse ++ (fs.take entry.1).reverse ++ ps.reverse)) =
            ps ++ entry.2.2.2.map (evalExpr H M v (xs.reverse ++ (fs.take entry.1).reverse ++
              ps.reverse)) := by
          rw [List.map_append]
          congr 1
          · rw [evalExpr_bvars H M_ind v _ _ _ (by omega)]
            rw [List.drop_left'
              (by
                rw [List.length_append, List.length_reverse, List.length_reverse, hxsLen,
                  htakeLen]),
              List.take_of_length_le (by rw [List.length_reverse, hpsLen]; exact Nat.le_refl _),
              List.reverse_reverse]
          · apply List.map_congr_left
            intro e he
            exact evalExpr_addIndTypesInterp_noOcc v _ (hRecIdxsNo e he)
        rw [evalExpr_apps_foldApps, hEvalHead, hArgs]
        have hIdxsSelf : TeleRel H M v ps.reverse ps.reverse decl.types[entry.2.2.1].indices
            (entry.2.2.2.map (evalExpr H M v (xs.reverse ++ (fs.take entry.1).reverse ++
              ps.reverse)))
            (entry.2.2.2.map (evalExpr H M v (xs.reverse ++ (fs.take entry.1).reverse ++
              ps.reverse))) := by
          dsimp only [entry, c] at hgetDJ ⊢
          have h1 := hApp.2.2.1.refl_left
          rwa [hgetDJ] at h1
        have hLam := foldApps_curriedLam H M v (hps.append
          (by rw [List.append_nil]; exact hIdxsSelf))
          (body := fun fullRev => indFamilyX H M decl entry.2.2.1 us
            (fullRev.drop decl.types[entry.2.2.1].indices.length)
            (fullRev.take decl.types[entry.2.2.1].indices.length))
        have hLenMap : (entry.2.2.2.map (evalExpr H M v (xs.reverse ++ (fs.take entry.1).reverse ++
          ps.reverse))).length =
            decl.types[entry.2.2.1].indices.length := by
          rw [List.length_map, hRecIdxsLen]
        rw [hLam, List.append_nil, List.reverse_append,
          List.drop_left' (by rw [List.length_reverse, hLenMap]),
          List.take_left' (by rw [List.length_reverse, hLenMap])]
      | succ m' ih =>
        intro hm xs hxs
        have hkLt : k < entry.2.1.length := by omega
        rw [List.drop_eq_getElem_cons hkLt, curriedPi, curriedPi]
        have hAeq : evalExpr H M_ind v (xs.reverse ++ (fs.take entry.1).reverse ++ ps.reverse)
            entry.2.1[k] =
            evalExpr H M v (xs.reverse ++ (fs.take entry.1).reverse ++ ps.reverse) entry.2.1[k] :=
          evalExpr_addIndTypesInterp_noOcc v _ (hRecArgsNo _ (List.getElem_mem hkLt))
        have hAS : H.IsSetoid (evalExpr H M v (xs.reverse ++ (fs.take entry.1).reverse ++
          ps.reverse)
            entry.2.1[k]) := (hrec.1 k hkLt xs xs hxs).2.2
        apply H.sPi_congr hAeq
        intro x hx
        have hx' : H.mem x (H.car (evalExpr H M v (xs.reverse ++ (fs.take entry.1).reverse ++
          ps.reverse)
            entry.2.1[k])) := hAeq ▸ hx
        have hxs' : TeleRel H M v ((fs.take entry.1).reverse ++ ps.reverse)
            ((fs.take entry.1).reverse ++ ps.reverse) (entry.2.1.take (k + 1)) (xs ++ [x]) (xs ++
              [x]) := by
          rw [List.take_succ_eq_append_getElem hkLt]
          exact hxs.append (.cons rfl (by simpa only [List.append_assoc] using hAS)
            (by simpa only [List.append_assoc] using hAS.sEq_refl hx') .nil)
        have hnext := ih (k + 1) (by omega) (by omega) (xs ++ [x]) hxs'
        simpa only [List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.cons_append, List.nil_append] using hnext
    exact hrem (entry.2.1.length - k) rfl
  have h0 := hcur 0 (Nat.zero_le _) [] .nil
  simpa only [List.reverse_nil, List.nil_append, List.drop_zero] using h0

/-- Helper: `H.sEq` in `curriedPi` follows from membership + pointwise `foldApps` agreement! -/
theorem sEq_curriedPi_of_pointwise {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {ρ : List H.Val} {tele : List VExpr} {ty : List H.Val → H.Val} {f1 f2 : H.Val},
      H.IsSetoid (curriedPi H M v ρ tele ty) →
      H.mem f1 (H.car (curriedPi H M v ρ tele ty)) →
      H.mem f2 (H.car (curriedPi H M v ρ tele ty)) →
      (∀ xs, TeleRel H M v ρ ρ tele xs xs →
        H.sEq (ty (xs.reverse ++ ρ)) (foldApps H f1 xs) (foldApps H f2 xs)) →
      H.sEq (curriedPi H M v ρ tele ty) f1 f2 := by
  intro ρ tele
  induction tele generalizing ρ with
  | nil =>
    intro ty f1 f2 _ _ _ hpt
    exact hpt [] .nil
  | cons A rest ih =>
    intro ty f1 f2 hPiS hf1 hf2 hpt
    simp only [curriedPi] at hPiS hf1 hf2 ⊢
    have hR := H.isSetoid_sPi_iff.mp hPiS
    refine (H.sEq_sPi hR).mpr ⟨hf1, hf2, fun x hx => ?_⟩
    have hf1x := (H.mem_rawPi.mp ((H.mem_car_sPi hR).mp hf1).1).2 x hx
    have hf2x := (H.mem_rawPi.mp ((H.mem_car_sPi hR).mp hf2).1).2 x hx
    exact ih (hR.2.1 x hx) hf1x hf2x fun xs hxs => by
      have h := hpt (x :: xs) (.cons rfl hR.1 (hR.1.sEq_refl hx) hxs)
      simpa only [foldApps_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using h

/-- Helper for `unpackFields_teleRel_orig`: `level ≥ 1` recursive-field equivalence between
the unpacked branch function and the original constructor field `fs[k']`. -/
private theorem unpackFields_teleRel_orig_rec_pos {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us.length = decl.uvars) (hok : okInd us)
    {d : Nat} (hd : d < decl.types.length)
    {ci : Nat} (hci : ci < decl.types[d].ctors.length)
    {ps fs : List H.Val}
    (hps : TeleRel H M (fun i => us.getD i 0) [] [] decl.params ps ps)
    (hfs : TeleRel H (addIndTypesInterp H M decl (indFamilyX H M decl))
      (fun i => us.getD i 0) ps.reverse ps.reverse decl.types[d].ctors[ci].fields fs fs)
    {t : Nat} (ht : t < (decl.recFieldsOf decl.types[d].ctors[ci]).length)
    (hlev0 : ¬ decl.level.eval (fun i => us.getD i 0) = 0) :
    let v := fun i => us.getD i 0
    let c := decl.types[d].ctors[ci]
    let k' := (decl.recFieldsOf c)[t].1
    let psCanon := canonTele H M v [] decl.params ps
    let nrRev := packNR H M decl v psCanon.reverse c fs
    let childFn : ∀ (t : Nat), t < (decl.recFieldsOf c).length → List H.Val → H.Val :=
      fun t ht xs =>
        if decl.level.eval v = 0 then H.empty
        else
          let entry := (decl.recFieldsOf c)[t]
          let prevRev := nrRev.drop (c.fields.length - entry.1)
          H.rawApp (packBranch H M decl v psCanon.reverse c fs)
            (H.pair (H.natVal t) (tupleIndicator H M v (prevRev ++ psCanon.reverse) entry.2.1 xs))
    H.sEq (curriedPi H M v ((fs.take k').reverse ++ ps.reverse) (decl.recFieldsOf c)[t].2.1
        (fun ρ' => indFamilyX H M decl (decl.recFieldsOf c)[t].2.2.1 us ps.reverse
          ((decl.recFieldsOf c)[t].2.2.2.map (evalExpr H M v ρ')).reverse))
      (curriedLam H M v (nrRev.drop (c.fields.length - k') ++ psCanon.reverse)
        (decl.recFieldsOf c)[t].2.1 fun ρ' =>
          let xs := canonTele H M v (nrRev.drop (c.fields.length - k') ++ psCanon.reverse)
            (decl.recFieldsOf c)[t].2.1 (ρ'.take (decl.recFieldsOf c)[t].2.1.length).reverse
          childFn t ht xs)
      (fs[k']'(by rw [hfs.length_left]; exact (recFieldsOf_spec decl c t ht).1)) := by
  intro v c k' psCanon nrRev childFn
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  have hPwf := (hwfb.ok_valid us hlen hok).2.1
  have hpsCanonRel : TeleRel H M v [] [] decl.params ps psCanon :=
    teleRel_canonTele (fun i hi ys1 ys2 hys => (hPwf.sound hcl hM i hi .nil hys).1) hps
  have hpsCanonSelf : TeleRel H M v [] [] decl.params psCanon psCanon := hpsCanonRel.symm.refl_left
  obtain ⟨hk', _, hparse⟩ := recFieldsOf_spec decl c t ht
  obtain ⟨hjLt, _, _, _, _⟩ := parseRecField_spec hparse
  have hfs_k_lt : k' < fs.length := by rw [hfs.length_left]; exact hk'
  obtain ⟨hDomS, hfk_sEq0⟩ := teleRel_getElem_sEq hfs k' hk'
  have hfk_sEq : H.sEq (evalExpr H M_ind v ((fs.take k').reverse ++ ps.reverse) c.fields[k'])
      fs[k'] fs[k'] := by
    rwa [List.getD, List.getElem?_eq_getElem hfs_k_lt, Option.getD_some] at hfk_sEq0
  have hEntry1 : (decl.recFieldsOf c)[t].1 = k' := rfl
  have hEntry1' : (decl.recFieldsOf c)[t].1 = k' := rfl
  have hEntry1'' : (decl.recFieldsOf decl.types[d].ctors[ci])[t].1 = k' := rfl
  have hrec := recField_recArgs_sound hcl huses hM hsub hwfb hlen hok hd hci ht hps hfs
  have hDomPi := evalExpr_recField_eq_curriedPi hcl huses hM hsub hwfb hlen hok hd hci ht hps hfs
  dsimp only at hDomPi hrec
  let prevRev := nrRev.drop (c.fields.length - k')
  have hPrevToOrig : ∀ (m : Nat) (hm : m ≤ (decl.recFieldsOf c)[t].2.1.length)
      (ys1 ys2 : List H.Val),
      TeleRel H M v (prevRev ++ psCanon.reverse) (prevRev ++ psCanon.reverse)
        ((decl.recFieldsOf c)[t].2.1.take m) ys1 ys2 →
      TeleRel H M v ((fs.take k').reverse ++ ps.reverse)
        ((fs.take k').reverse ++ ps.reverse)
        ((decl.recFieldsOf c)[t].2.1.take m) ys1 ys2 := by
    intro m hm
    induction m with
    | zero =>
      intro ys1 ys2 h; cases h; exact .nil
    | succ m' ihm =>
      intro ys1 ys2 h
      have hm' : m' < (decl.recFieldsOf c)[t].2.1.length := hm
      have hlen1 : ys1.length = m' + 1 := by
        rw [h.length_left, List.length_take]; omega
      have hlen2 : ys2.length = m' + 1 := by
        rw [h.length_right, List.length_take]; omega
      have hprP : TeleRel H M v (prevRev ++ psCanon.reverse) (prevRev ++ psCanon.reverse)
          ((decl.recFieldsOf c)[t].2.1.take m') (ys1.take m') (ys2.take m') := by
        have h0 := teleRel_take (n := m') h
        rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt (Nat.lt_succ_self m'))] at h0
        exact h0
      have hprO := ihm (Nat.le_of_lt hm') _ _ hprP
      have hStep := hrec.1 m' hm' _ _ hprO
      have hStepSelf := hrec.1 m' hm' _ _ hprO.refl_left
      have hkm1 : m' < ys1.length := by omega
      have hkm2 : m' < ys2.length := by omega
      have htk1 : ys1.take m' ++ [ys1[m']] = ys1 := by
        rw [← List.take_succ_eq_append_getElem hkm1, List.take_of_length_le (by omega)]
      have htk2 : ys2.take m' ++ [ys2[m']] = ys2 := by
        rw [← List.take_succ_eq_append_getElem hkm2, List.take_of_length_le (by omega)]
      have htkT : (decl.recFieldsOf c)[t].2.1.take m' ++ [(decl.recFieldsOf c)[t].2.1[m']] =
          (decl.recFieldsOf c)[t].2.1.take (m' + 1) :=
        (List.take_succ_eq_append_getElem hm').symm
      rw [← htkT, ← htk1, ← htk2]
      apply hprO.append
      have hck := (teleRel_getElem_sEq h m' (by rw [List.length_take]; omega)).2
      simp only [List.getElem_take] at hck
      rw [List.getD, List.getElem?_eq_getElem hkm1, Option.getD_some,
        List.getD, List.getElem?_eq_getElem hkm2, Option.getD_some] at hck
      have hEqD : evalExpr H M v ((ys1.take m').reverse ++ ((fs.take k').reverse ++ ps.reverse))
          (decl.recFieldsOf c)[t].2.1[m'] =
          evalExpr H M v ((ys1.take m').reverse ++ (prevRev ++ psCanon.reverse))
            (decl.recFieldsOf c)[t].2.1[m'] := by
        simpa only [List.append_assoc] using hStepSelf.2.1
      exact .cons (by simpa only [List.append_assoc] using hStep.1)
        (by simpa only [List.append_assoc] using hStep.2.2) (by rw [hEqD]; exact hck) .nil
  have hOrigToPrev : ∀ (m : Nat) (hm : m ≤ (decl.recFieldsOf c)[t].2.1.length)
      (ys1 ys2 : List H.Val),
      TeleRel H M v ((fs.take k').reverse ++ ps.reverse)
        ((fs.take k').reverse ++ ps.reverse)
        ((decl.recFieldsOf c)[t].2.1.take m) ys1 ys2 →
      TeleRel H M v (prevRev ++ psCanon.reverse) (prevRev ++ psCanon.reverse)
        ((decl.recFieldsOf c)[t].2.1.take m) ys1 ys2 := by
    intro m hm
    induction m with
    | zero =>
      intro ys1 ys2 h; cases h; exact .nil
    | succ m' ihm =>
      intro ys1 ys2 h
      have hm' : m' < (decl.recFieldsOf c)[t].2.1.length := hm
      have hlen1 : ys1.length = m' + 1 := by
        rw [h.length_left, List.length_take]; omega
      have hlen2 : ys2.length = m' + 1 := by
        rw [h.length_right, List.length_take]; omega
      have hprO : TeleRel H M v ((fs.take k').reverse ++ ps.reverse)
          ((fs.take k').reverse ++ ps.reverse)
          ((decl.recFieldsOf c)[t].2.1.take m') (ys1.take m') (ys2.take m') := by
        have h0 := teleRel_take (n := m') h
        rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt (Nat.lt_succ_self m'))] at h0
        exact h0
      have hprP := ihm (Nat.le_of_lt hm') _ _ hprO
      have hStep := hrec.1 m' hm' _ _ hprO
      have hStep1 := hrec.1 m' hm' _ _ hprO.refl_left
      have hStep2 := hrec.1 m' hm' _ _ hprO.symm.refl_left
      have hkm1 : m' < ys1.length := by omega
      have hkm2 : m' < ys2.length := by omega
      have htk1 : ys1.take m' ++ [ys1[m']] = ys1 := by
        rw [← List.take_succ_eq_append_getElem hkm1, List.take_of_length_le (by omega)]
      have htk2 : ys2.take m' ++ [ys2[m']] = ys2 := by
        rw [← List.take_succ_eq_append_getElem hkm2, List.take_of_length_le (by omega)]
      have htkT : (decl.recFieldsOf c)[t].2.1.take m' ++ [(decl.recFieldsOf c)[t].2.1[m']] =
          (decl.recFieldsOf c)[t].2.1.take (m' + 1) :=
        (List.take_succ_eq_append_getElem hm').symm
      rw [← htkT, ← htk1, ← htk2]
      apply hprP.append
      have hck := (teleRel_getElem_sEq h m' (by rw [List.length_take]; omega)).2
      simp only [List.getElem_take] at hck
      rw [List.getD, List.getElem?_eq_getElem hkm1, Option.getD_some,
        List.getD, List.getElem?_eq_getElem hkm2, Option.getD_some] at hck
      have hEqD1 : evalExpr H M v ((ys1.take m').reverse ++ (prevRev ++ psCanon.reverse))
          (decl.recFieldsOf c)[t].2.1[m'] =
          evalExpr H M v ((ys1.take m').reverse ++ ((fs.take k').reverse ++ ps.reverse))
            (decl.recFieldsOf c)[t].2.1[m'] := by
        simpa only [List.append_assoc] using hStep1.2.1.symm
      have hEqD2 : evalExpr H M v ((ys2.take m').reverse ++ (prevRev ++ psCanon.reverse))
          (decl.recFieldsOf c)[t].2.1[m'] =
          evalExpr H M v ((ys2.take m').reverse ++ ((fs.take k').reverse ++ ps.reverse))
            (decl.recFieldsOf c)[t].2.1[m'] := by
        simpa only [List.append_assoc] using hStep2.2.1.symm
      exact .cons (by rw [hEqD1, hEqD2]; simpa only [List.append_assoc] using hStep.1)
        (by rw [hEqD1]; simpa only [List.append_assoc] using hStep.2.2) (by rw [hEqD1]; exact hck)
          .nil
  have hLamEq : curriedLam H M v (prevRev ++ psCanon.reverse) (decl.recFieldsOf c)[t].2.1
      (fun ρ' =>
        let xs := canonTele H M v (prevRev ++ psCanon.reverse) (decl.recFieldsOf c)[t].2.1
          (ρ'.take (decl.recFieldsOf c)[t].2.1.length).reverse
        childFn t ht xs) =
      curriedLam H M v ((fs.take k').reverse ++ ps.reverse) (decl.recFieldsOf c)[t].2.1
      (fun ρ' =>
        let xs := canonTele H M v (prevRev ++ psCanon.reverse) (decl.recFieldsOf c)[t].2.1
          (ρ'.take (decl.recFieldsOf c)[t].2.1.length).reverse
        childFn t ht xs) := by
    apply curriedLam_congr_tele
    · intro i hi xs hxs
      have h1 := hrec.1 i hi xs xs (hPrevToOrig i (Nat.le_of_lt hi) xs xs hxs)
      simpa only [List.append_assoc] using h1.2.1.symm
    · intro xs hxs
      have hlenX : xs.length = (decl.recFieldsOf c)[t].2.1.length := hxs.length_left
      rw [List.take_left' (by rw [List.length_reverse, hlenX]),
        List.take_left' (by rw [List.length_reverse, hlenX])]
    · intro i hi xs hxs
      have h1 := hrec.1 i hi xs xs (hPrevToOrig i (Nat.le_of_lt hi) xs xs hxs)
      have hEqD : evalExpr H M v (xs.reverse ++ (prevRev ++ psCanon.reverse))
          (decl.recFieldsOf c)[t].2.1[i] =
          evalExpr H M v (xs.reverse ++ ((fs.take k').reverse ++ ps.reverse))
            (decl.recFieldsOf c)[t].2.1[i] := by
        simpa only [List.append_assoc] using h1.2.1.symm
      rw [hEqD]; simpa only [List.append_assoc] using h1.2.2
  rw [hLamEq]
  -- Prove `H.sEq (curriedPi ...) (curriedLam ...) fs[k']` by induction on `entry.2.1`!
  have hfs_k_mem : H.mem fs[k'] (H.car (curriedPi H M v ((fs.take k').reverse ++ ps.reverse)
      (decl.recFieldsOf c)[t].2.1 fun ρ' =>
        indFamilyX H M decl (decl.recFieldsOf c)[t].2.2.1 us ps.reverse
          ((decl.recFieldsOf c)[t].2.2.2.map (evalExpr H M v ρ')).reverse)) := by
    rw [← hDomPi]; exact hDomS.sEq_mem_left hfk_sEq
  have hToCanTele : ∀ (xs : List H.Val),
      TeleRel H M v ((fs.take k').reverse ++ ps.reverse)
        ((fs.take k').reverse ++ ps.reverse) (decl.recFieldsOf c)[t].2.1 xs xs →
      TeleRel H M v ((fs.take k').reverse ++ ps.reverse)
        ((fs.take k').reverse ++ ps.reverse) (decl.recFieldsOf c)[t].2.1
        (canonTele H M v (prevRev ++ psCanon.reverse) (decl.recFieldsOf c)[t].2.1 xs) xs := by
    intro xs hxs
    have hxsP : TeleRel H M v (prevRev ++ psCanon.reverse) (prevRev ++ psCanon.reverse)
        (decl.recFieldsOf c)[t].2.1 xs xs := by
      have h0 := hOrigToPrev (decl.recFieldsOf c)[t].2.1.length (Nat.le_refl _) xs xs
        (by rwa [List.take_length])
      rwa [List.take_length] at h0
    have hcan1 := teleRel_canonTele
      (fun i hi ys1 ys2 hys => by
        have hysO := hPrevToOrig i (Nat.le_of_lt hi) ys1 ys2 hys
        have h1 := hrec.1 i hi ys1 ys2 hysO
        have h1s := hrec.1 i hi ys1 ys1 hysO.refl_left
        have h2s := hrec.1 i hi ys2 ys2 hysO.symm.refl_left
        have hprev_eq := h1s.2.1.symm.trans (h1.1.trans h2s.2.1)
        simpa only [List.append_assoc] using hprev_eq)
      hxsP
    have h0 := hPrevToOrig (decl.recFieldsOf c)[t].2.1.length (Nat.le_refl _) _ _
      (by rw [List.take_length]; exact hcan1.symm)
    rwa [List.take_length] at h0
  have hLamSelf := curriedLam_sEq_curriedPi (H := H) (M := M) (v := v)
    (ρ1 := (fs.take k').reverse ++ ps.reverse) (ρ2 := (fs.take k').reverse ++ ps.reverse)
    (tele := (decl.recFieldsOf c)[t].2.1)
    (body1 := fun ρ' =>
      let xs := canonTele H M v (prevRev ++ psCanon.reverse) (decl.recFieldsOf c)[t].2.1
        (ρ'.take (decl.recFieldsOf c)[t].2.1.length).reverse
      childFn t ht xs)
    (body2 := fun ρ' =>
      let xs := canonTele H M v (prevRev ++ psCanon.reverse) (decl.recFieldsOf c)[t].2.1
        (ρ'.take (decl.recFieldsOf c)[t].2.1.length).reverse
      childFn t ht xs)
    (ty := fun ρ' => indFamilyX H M decl (decl.recFieldsOf c)[t].2.2.1 us ps.reverse
      ((decl.recFieldsOf c)[t].2.2.2.map (evalExpr H M v ρ')).reverse)
    (fun xs1 xs2 hxs => by
      have hApp := hrec.2 xs1 xs2 hxs
      have hgetDJ : decl.types.getD (decl.recFieldsOf c)[t].2.2.1 ⟨.anonymous, [], []⟩ =
          decl.types[(decl.recFieldsOf c)[t].2.2.1] := by
        rw [List.getD, List.getElem?_eq_getElem hjLt, Option.getD_some]
      have hlen1 : xs1.length = (decl.recFieldsOf c)[t].2.1.length := hxs.length_left
      have hlen2 : xs2.length = (decl.recFieldsOf c)[t].2.1.length := hxs.length_right
      rw [List.take_left' (by rw [List.length_reverse, hlen1]),
        List.take_left' (by rw [List.length_reverse, hlen2]),
        List.reverse_reverse, List.reverse_reverse]
      rw [hgetDJ] at hApp
      have hIdxsRel : TeleRel H M v ps.reverse ps.reverse
          decl.types[(decl.recFieldsOf c)[t].2.2.1].indices
          ((decl.recFieldsOf c)[t].2.2.2.map
            (evalExpr H M v (xs1.reverse ++ ((fs.take k').reverse ++ ps.reverse))))
          ((decl.recFieldsOf c)[t].2.2.2.map
            (evalExpr H M v (xs2.reverse ++ ((fs.take k').reverse ++ ps.reverse)))) := by
        have h1 := teleRel_trans hApp.2.2.1 hApp.2.2.2.1.symm
        simpa only [List.append_assoc] using h1
      have hIndEq := indFamilyX_eq_and_isSetoid hcl huses hM hwfb hlen hok hjLt hps hIdxsRel
      refine ⟨hIndEq.1, hIndEq.2, ?_⟩
      dsimp only [childFn]
      rw [ite_eq_right hlev0, ite_eq_right hlev0, ← hApp.2.1]
      obtain ⟨lev, hlevEq⟩ := Nat.exists_eq_succ_of_ne_zero hlev0
      have hPiS := validNR_recField_w2_isSetoid hcl huses hM hwfb hlen hok hlevEq hd hci
        hpsCanonSelf (ctor_pack_sound hcl huses hM hsub hwfb hlen hok hd hci hps hfs).2.1 ht
      dsimp only at hPiS
      rw [hEntry1''] at hPiS
      have hDomMem := tupleIndicator_mem_branchDom hPiS hApp.1
      have hraw := rawApp_packBranch (H := H) (M := M) (decl := decl) (v := v)
        (psCanonRev := psCanon.reverse) (c := c) (vals := fs) ht
        (by simpa only [hEntry1'] using hApp.1) (by simpa only [hEntry1'] using hDomMem)
      simp only [hEntry1'] at hraw
      rw [hEntry1', hraw]
      have hAppCan := hrec.2 _ _ (hToCanTele xs1 hxs.refl_left)
      have hEqF := hAppCan.2.2.2.2
      have hIdxsRelCan : TeleRel H M v ps.reverse ps.reverse
          decl.types[(decl.recFieldsOf c)[t].2.2.1].indices
          ((decl.recFieldsOf c)[t].2.2.2.map
            (evalExpr H M v
              ((canonTele H M v (prevRev ++ psCanon.reverse)
                (decl.recFieldsOf c)[t].2.1 xs1).reverse ++
                ((fs.take k').reverse ++ ps.reverse))))
          ((decl.recFieldsOf c)[t].2.2.2.map
            (evalExpr H M v (xs1.reverse ++ ((fs.take k').reverse ++ ps.reverse)))) := by
        rw [hgetDJ] at hAppCan
        have h1 := teleRel_trans hAppCan.2.2.1 hAppCan.2.2.2.1.symm
        simpa only [List.append_assoc] using h1
      have hIndCanEq := (indFamilyX_eq_and_isSetoid hcl huses hM hwfb hlen hok hjLt
        hps hIdxsRelCan).1
      have hMemCan : H.mem (foldApps H (fs.getD k' H.empty)
          (canonTele H M v (prevRev ++ psCanon.reverse) (decl.recFieldsOf c)[t].2.1 xs1))
          (H.car (indFamilyX H M decl (decl.recFieldsOf c)[t].2.2.1 us ps.reverse
            ((decl.recFieldsOf c)[t].2.2.2.map
              (evalExpr H M v (xs1.reverse ++ ((fs.take k').reverse ++ ps.reverse)))).reverse)) :=
        hIndEq.2.sEq_mem_left (by rw [← hIndCanEq]; simpa only [List.append_assoc] using hEqF)
      exact hIndEq.2.sEq_refl hMemCan)
    (fun i hi xs1 xs2 hxs =>
      ⟨by simpa only [List.append_assoc] using (hrec.1 i hi xs1 xs2 hxs).1,
       by simpa only [List.append_assoc] using (hrec.1 i hi xs1 xs2 hxs).2.2⟩)
  apply sEq_curriedPi_of_pointwise hLamSelf.2.1 (hLamSelf.2.1.sEq_mem_left hLamSelf.2.2) hfs_k_mem
  intro xs hxs
  rw [foldApps_curriedLam H M v hxs]
  have hlenX : xs.length = (decl.recFieldsOf c)[t].2.1.length := hxs.length_left
  rw [List.take_left' (by rw [List.length_reverse, hlenX]), List.reverse_reverse]
  have hApp := hrec.2 xs xs hxs
  have hgetDJ : decl.types.getD (decl.recFieldsOf c)[t].2.2.1 ⟨.anonymous, [], []⟩ =
      decl.types[(decl.recFieldsOf c)[t].2.2.1] := by
    rw [List.getD, List.getElem?_eq_getElem hjLt, Option.getD_some]
  dsimp only [childFn]
  rw [ite_eq_right hlev0]
  obtain ⟨lev, hlevEq⟩ := Nat.exists_eq_succ_of_ne_zero hlev0
  have hPiS := validNR_recField_w2_isSetoid hcl huses hM hwfb hlen hok hlevEq hd hci
    hpsCanonSelf (ctor_pack_sound hcl huses hM hsub hwfb hlen hok hd hci hps hfs).2.1 ht
  dsimp only at hPiS
  rw [hEntry1''] at hPiS
  have hDomMem := tupleIndicator_mem_branchDom hPiS hApp.1
  have hraw := rawApp_packBranch (H := H) (M := M) (decl := decl) (v := v)
    (psCanonRev := psCanon.reverse) (c := c) (vals := fs) ht
    (by simpa only [hEntry1'] using hApp.1) (by simpa only [hEntry1'] using hDomMem)
  simp only [hEntry1'] at hraw
  rw [hEntry1', hraw]
  have hgetDF : fs.getD k' H.empty = fs[k'] := by
    rw [List.getD, List.getElem?_eq_getElem hfs_k_lt, Option.getD_some]
  rw [hgetDF]
  have hAppCan := hrec.2 _ _ (hToCanTele xs hxs)
  have hEqF := hAppCan.2.2.2.2
  rw [hgetDF] at hEqF
  have hIdxsRelCan : TeleRel H M v ps.reverse ps.reverse
      decl.types[(decl.recFieldsOf c)[t].2.2.1].indices
      ((decl.recFieldsOf c)[t].2.2.2.map
        (evalExpr H M v
          ((canonTele H M v (prevRev ++ psCanon.reverse)
            (decl.recFieldsOf c)[t].2.1 xs).reverse ++
            ((fs.take k').reverse ++ ps.reverse))))
      ((decl.recFieldsOf c)[t].2.2.2.map
        (evalExpr H M v (xs.reverse ++ ((fs.take k').reverse ++ ps.reverse)))) := by
    rw [hgetDJ] at hAppCan
    have h1 := teleRel_trans hAppCan.2.2.1 hAppCan.2.2.2.1.symm
    simpa only [List.append_assoc] using h1
  have hIndCanEq := (indFamilyX_eq_and_isSetoid hcl huses hM hwfb hlen hok hjLt
    hps hIdxsRelCan).1
  rw [← hIndCanEq]
  simpa only [List.append_assoc] using hEqF

/-- Key bridge lemma: unpacking the fields from `packNR`/`packBranch` (or `H.empty` at `level = 0`)
produces a field list `TeleRel`-equivalent to the original `fs`! -/
theorem unpackFields_teleRel_orig {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us.length = decl.uvars) (hok : okInd us)
    {d : Nat} (hd : d < decl.types.length)
    {ci : Nat} (hci : ci < decl.types[d].ctors.length)
    {ps fs : List H.Val}
    (hps : TeleRel H M (fun i => us.getD i 0) [] [] decl.params ps ps)
    (hfs : TeleRel H (addIndTypesInterp H M decl (indFamilyX H M decl))
      (fun i => us.getD i 0) ps.reverse ps.reverse decl.types[d].ctors[ci].fields fs fs) :
    let v := fun i => us.getD i 0
    let c := decl.types[d].ctors[ci]
    let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
    let psCanon := canonTele H M v [] decl.params ps
    let nrRev := packNR H M decl v psCanon.reverse c fs
    let childFn : ∀ (t : Nat), t < (decl.recFieldsOf c).length → List H.Val → H.Val :=
      fun t ht xs =>
        if decl.level.eval v = 0 then H.empty
        else
          let entry := (decl.recFieldsOf c)[t]
          let prevRev := nrRev.drop (c.fields.length - entry.1)
          H.rawApp (packBranch H M decl v psCanon.reverse c fs)
            (H.pair (H.natVal t) (tupleIndicator H M v (prevRev ++ psCanon.reverse) entry.2.1 xs))
    TeleRel H M_ind v psCanon.reverse ps.reverse c.fields
      (unpackFields H M decl v psCanon.reverse c nrRev childFn) fs := by
  intro v c M_ind psCanon nrRev childFn
  let M_tot := addIndTypesInterp H M decl (totalFamilyXAt H M decl)
  let env1 := decl.addIndTypes env
  let bud1 := addIndTypesBudget bud decl okInd
  have hcl1 : env1.Closed := VInductDecl.closed_addIndTypes hcl hwfb.wf.synth_closed
  have hMind : EnvModel H bud1 env1 M_ind := envModel_addIndTypes_final hcl huses hM hwfb
  have hMtot : EnvModel H bud1 env1 M_tot := envModel_addIndTypes_totalAt hcl huses hM hwfb
  have hParamsNo := decl_params_hasIndOcc_false huses hwfb.wf
  have hPwf := (hwfb.ok_valid us hlen hok).2.1
  have hpsCanonRel : TeleRel H M v [] [] decl.params ps psCanon :=
    teleRel_canonTele (fun i hi ys1 ys2 hys => (hPwf.sound hcl hM i hi .nil hys).1) hps
  have hpsCanonSelf : TeleRel H M v [] [] decl.params psCanon psCanon := hpsCanonRel.symm.refl_left
  have hctorsWfb := (hwfb.ok_valid us hlen hok).2.2.2 decl.types[d] (List.getElem_mem hd)
    c (List.getElem_mem hci)
  have hCtorTele : VTelescopeWFB InBound bud1 env1 decl.uvars v decl.params.reverse c.fields :=
    vCtorFieldsWFB_to_tele hctorsWfb.1
  have hctxPInd : CtxRel H M_ind v decl.params.reverse psCanon.reverse ps.reverse := by
    have h0 := (teleRel_congr_M (M1 := M) (M2 := M_ind) (fun e he ρ =>
      (evalExpr_addIndTypesInterp_noOcc v ρ (hParamsNo e he)).symm) hpsCanonRel.symm).toCtxRel .nil
    simpa [List.append_nil] using h0
  have hctxPIndSelf : CtxRel H M_ind v decl.params.reverse ([] ++ ps.reverse) ([] ++ ps.reverse) :=
    by
    have h0 := (teleRel_congr_M (M1 := M) (M2 := M_ind) (fun e he ρ =>
      (evalExpr_addIndTypesInterp_noOcc v ρ (hParamsNo e he)).symm) hps).toCtxRel .nil
    simpa [List.append_nil] using h0
  have hctxPTot : CtxRel H M_tot v decl.params.reverse ([] ++ ps.reverse) ([] ++ psCanon.reverse) :=
    by
    have h0 := (teleRel_congr_M (M1 := M) (M2 := M_tot) (fun e he ρ =>
      (evalExpr_addIndTypesInterp_noOcc v ρ (hParamsNo e he)).symm) hpsCanonRel).toCtxRel .nil
    simpa [List.append_nil] using h0
  have hpack := ctorFields_pack_indep hcl huses hM hwfb hlen hok hps
    0 decl.params.reverse c.fields c.fieldSorts hctorsWfb.1
    [] [] [] rfl rfl rfl hctxPIndSelf hctxPTot hctxPTot fs fs (by simpa using hfs)
  have hfsLen : fs.length = c.fields.length := hfs.length_left
  have hnrLen : nrRev.length = c.fields.length :=
    packNR_length H M decl v psCanon.reverse c fs hfsLen
  let ufs := unpackFields H M decl v psCanon.reverse c nrRev childFn
  have hufsLen : ufs.length = c.fields.length :=
    unpackFields_length H M decl v psCanon.reverse c nrRev childFn
  suffices hstep : ∀ (k : Nat) (hk : k ≤ c.fields.length),
      TeleRel H M_ind v psCanon.reverse ps.reverse (c.fields.take k) (ufs.take k) (fs.take k) by
    have hfull := hstep c.fields.length (Nat.le_refl _)
    rwa [List.take_length, List.take_of_length_le (by rw [hufsLen]; exact Nat.le_refl _),
      List.take_of_length_le (by rw [hfsLen]; exact Nat.le_refl _)] at hfull
  intro k hk
  induction k with
  | zero => simp [TeleRel.nil]
  | succ k' ih =>
    have hk' : k' < c.fields.length := hk
    have hprev := ih (Nat.le_of_lt hk')
    have hDom := hCtorTele.sound hcl1 hMind k' hk' hctxPInd hprev
    have hufs_k_lt : k' < ufs.length := by omega
    have hfs_k_lt : k' < fs.length := by omega
    have hfk_sEq : H.sEq (evalExpr H M_ind v ((fs.take k').reverse ++ ps.reverse) c.fields[k'])
        fs[k'] fs[k'] := by
      have h0 := (teleRel_getElem_sEq hfs k' hk').2
      have hget : fs.getD k' H.empty = fs[k'] := by
        rw [List.getD, List.getElem?_eq_getElem hfs_k_lt, Option.getD_some]
      rwa [hget] at h0
    rw [List.take_succ_eq_append_getElem hk', List.take_succ_eq_append_getElem hufs_k_lt,
      List.take_succ_eq_append_getElem hfs_k_lt]
    apply hprev.append
    have hElemEq : H.sEq (evalExpr H M_ind v ((ufs.take k').reverse ++
      psCanon.reverse) c.fields[k'])
        ufs[k'] fs[k'] := by
      rw [hDom.1]
      have hufsGet : ufs[k'] =
          let fiExpr := c.fields.getD k' (.sort .zero)
          if decl.hasIndOcc fiExpr then
            if decl.level.eval v = 0 then H.empty
            else
              match findRecFieldIdx decl c k' with
              | some t =>
                if ht : t < (decl.recFieldsOf c).length then
                  let entry := (decl.recFieldsOf c)[t]
                  let prevRev := nrRev.drop (c.fields.length - entry.1)
                  curriedLam H M v (prevRev ++ psCanon.reverse) entry.2.1 fun ρ' =>
                    let xs := canonTele H M v (prevRev ++ psCanon.reverse) entry.2.1
                      (ρ'.take entry.2.1.length).reverse
                    childFn t ht xs
                else H.empty
              | none => H.empty
          else nrRev.getD (c.fields.length - 1 - k') H.empty := by
        simp only [ufs, unpackFields, List.getElem_map, List.getElem_range]; rfl
      have hgetD : c.fields.getD k' (.sort .zero) = c.fields[k'] := by
        rw [List.getD, List.getElem?_eq_getElem hk', Option.getD_some]
      rw [hufsGet, hgetD]
      by_cases hocc : decl.hasIndOcc c.fields[k'] = true
      · rw [ite_eq_left hocc]
        have hPos_k : decl.IsPosField k' c.fields[k'] := by
          have hgen : ∀ (fi0 : Nat) (Γ fs' : List VExpr) (ss : List VLevel),
              VCtorFieldsWFB InBound bud1 decl env1 v fi0 Γ fs' ss →
              ∀ (m : Nat) (hm : m < fs'.length), decl.IsPosField (fi0 + m) fs'[m] := by
            intro fi0 Γ fs' ss h
            induction h with
            | nil => intro m hm; cases hm
            | @cons fi Γ0 F rest s ss _ _ _ _ hPos _ ih =>
              intro m hm
              cases m with
              | zero => simpa using hPos
              | succ m' =>
                have h1 := ih m' (Nat.lt_of_succ_lt_succ hm)
                simpa [Nat.add_assoc, Nat.add_comm 1] using h1
          simpa using hgen 0 decl.params.reverse c.fields c.fieldSorts hctorsWfb.1 k' hk'
        have hparseEx : ∃ recArgs j recIdxs, decl.parseRecField k' c.fields[k'] = some (recArgs, j,
          recIdxs) := by
          unfold VInductDecl.IsPosField at hPos_k
          rcases hPos_k with hno | hsome
          · rw [hocc] at hno; cases hno
          · cases hp : decl.parseRecField k' c.fields[k'] with
            | none => rw [hp] at hsome; cases hsome
            | some p => exact ⟨p.1, p.2.1, p.2.2, rfl⟩
        obtain ⟨ra0, j0, ri0, hp0⟩ := hparseEx
        obtain ⟨t, ht, hfind, hEntryEq⟩ := findRecFieldIdx_spec decl c k' hk' ra0 j0 ri0 hocc hp0
        have hEntry1 : (decl.recFieldsOf c)[t].1 = k' := by rw [hEntryEq]
        obtain ⟨_, _, hparse⟩ := recFieldsOf_spec decl c t ht
        obtain ⟨hjLt, hRecArgsNo, hFeq, hRecIdxsLen, hRecIdxsNo⟩ := parseRecField_spec hparse
        have hrec := recField_recArgs_sound hcl huses hM hsub hwfb hlen hok hd hci ht hps hfs
        have hDomPi := evalExpr_recField_eq_curriedPi hcl huses hM hsub hwfb hlen hok hd hci ht hps
          hfs
        dsimp only at hDomPi hrec
        have hEntry1' : (decl.recFieldsOf c)[t].1 = k' := hEntry1
        have hEntry1'' : (decl.recFieldsOf decl.types[d].ctors[ci])[t].1 = k' := hEntry1
        simp only [hEntry1''] at hDomPi hrec
        change evalExpr H M_ind v ((fs.take k').reverse ++ ps.reverse) c.fields[k'] =
          curriedPi H M v ((fs.take k').reverse ++ ps.reverse) (decl.recFieldsOf c)[t].2.1
            (fun ρ' => indFamilyX H M decl (decl.recFieldsOf c)[t].2.2.1 us ps.reverse
              ((decl.recFieldsOf c)[t].2.2.2.map (evalExpr H M v ρ')).reverse) at hDomPi
        rw [hDomPi]
        by_cases hlev0 : decl.level.eval v = 0
        · rw [ite_eq_left hlev0]
          have hPiTrue : curriedPi H M v ((fs.take k').reverse ++
            ps.reverse) (decl.recFieldsOf c)[t].2.1
              (fun ρ' => indFamilyX H M decl (decl.recFieldsOf c)[t].2.2.1 us ps.reverse
                ((decl.recFieldsOf c)[t].2.2.2.map (evalExpr H M v ρ')).reverse) = H.propTrue := by
            have hT0 : H.IsSetoid (curriedPi H M v ((fs.take k').reverse ++ ps.reverse)
                (decl.recFieldsOf c)[t].2.1 fun ρ' =>
                  indFamilyX H M decl (decl.recFieldsOf c)[t].2.2.1 us ps.reverse
                    ((decl.recFieldsOf c)[t].2.2.2.map (evalExpr H M v ρ')).reverse) := by
              rw [← hDomPi]; exact hDom.1 ▸ hDom.2
            have hProp : ∀ xs, TeleRel H M v ((fs.take k').reverse ++ ps.reverse)
                ((fs.take k').reverse ++ ps.reverse) (decl.recFieldsOf c)[t].2.1 xs xs →
                indFamilyX H M decl (decl.recFieldsOf c)[t].2.2.1 us ps.reverse
                  ((decl.recFieldsOf c)[t].2.2.2.map
                    (evalExpr H M v (xs.reverse ++ ((fs.take k').reverse ++ ps.reverse)))).reverse =
                  H.propTrue := by
              intro xs hxs
              have hApp := hrec.2 xs xs hxs
              have hMem := hApp.2.2.2.2
              dsimp only [indFamilyX] at hMem ⊢
              rw [ite_eq_left hlev0] at hMem ⊢
              by_cases hne : Nonempty (PropNode H M decl v psCanon.reverse (decl.recFieldsOf
                c)[t].2.2.1
                  (canonTele H M v ps.reverse
                    (decl.types.getD (decl.recFieldsOf c)[t].2.2.1 ⟨.anonymous, [], []⟩).indices
                    ((decl.recFieldsOf c)[t].2.2.2.map
                      (evalExpr H M v (xs.reverse ++ (fs.take k').reverse ++ ps.reverse)))))
              · rw [List.reverse_reverse, List.reverse_reverse, ← List.append_assoc,
                  propOfPred_pos H hne]
              · rw [List.reverse_reverse, List.reverse_reverse, propOfPred_neg H hne,
                  SemHierarchy.propFalse, H.sEq_sDisc] at hMem
                exact False.elim (H.not_mem_empty _ hMem.1)
            have hCong := curriedPi_congr_and_isSetoid2 (H := H) (M := M) (v := v)
              (ρ1 := (fs.take k').reverse ++ ps.reverse) (ρ2 := (fs.take k').reverse ++ ps.reverse)
              (tele := (decl.recFieldsOf c)[t].2.1)
              (ty1 := fun ρ' => indFamilyX H M decl (decl.recFieldsOf c)[t].2.2.1 us ps.reverse
                ((decl.recFieldsOf c)[t].2.2.2.map (evalExpr H M v ρ')).reverse)
              (ty2 := fun _ => H.propTrue)
              (fun xs1 _ hxs => ⟨hProp xs1 hxs.refl_left,
                by rw [hProp xs1 hxs.refl_left]; exact H.isSetoid_propTrue⟩)
              (fun i hi xs1 xs2 hxs =>
                ⟨by simpa only [List.append_assoc] using (hrec.1 i hi xs1 xs2 hxs).1,
                 by simpa only [List.append_assoc] using (hrec.1 i hi xs1 xs2 hxs).2.2⟩)
            rw [hCong.1]
            exact curriedPi_propTrue_eq (hCong.1 ▸ hCong.2)
          rw [hDomPi, hPiTrue] at hfk_sEq
          rw [hPiTrue]
          have hmemF : H.mem fs[k'] (H.car H.propTrue) := H.isSetoid_propTrue.sEq_mem_left hfk_sEq
          rw [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton] at hmemF
          rw [hmemF]
          exact H.isSetoid_propTrue.sEq_refl (by
            rw [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton])
        · rw [ite_eq_right hlev0, hfind]
          dsimp only
          rw [dite_eq_left ht]
          rw [hEntry1']
          have hsub := unpackFields_teleRel_orig_rec_pos hcl huses hM hsub hwfb hlen hok
            hd hci hps hfs ht hlev0
          suffices ∀ (k0 : Nat) (hk0 : k0 < fs.length), (decl.recFieldsOf c)[t].1 = k0 →
              H.sEq (curriedPi H M v ((fs.take k0).reverse ++
                ps.reverse) (decl.recFieldsOf c)[t].2.1
                (fun ρ' => indFamilyX H M decl (decl.recFieldsOf c)[t].2.2.1 us ps.reverse
                  ((decl.recFieldsOf c)[t].2.2.2.map (evalExpr H M v ρ')).reverse))
                (curriedLam H M v (nrRev.drop (c.fields.length - k0) ++ psCanon.reverse)
                  (decl.recFieldsOf c)[t].2.1 fun ρ' =>
                    let xs := canonTele H M v (nrRev.drop (c.fields.length - k0) ++ psCanon.reverse)
                      (decl.recFieldsOf c)[t].2.1 (ρ'.take (decl.recFieldsOf
                        c)[t].2.1.length).reverse
                    childFn t ht xs)
                fs[k0] from this k' hfs_k_lt hEntry1
          rintro _ _ rfl
          exact hsub
      · rw [ite_eq_right hocc]
        have hoccF : decl.hasIndOcc c.fields[k'] = false := Bool.eq_false_iff.mpr hocc
        have hnrP := packNRAux_drop_and_get H M decl v psCanon.reverse c.fields fs [] hfsLen k' hk'
        have hnrVal : nrRev.getD (c.fields.length - 1 - k') H.empty =
            H.canon (evalExpr H M v ((nrRev.drop (c.fields.length - k')) ++
              psCanon.reverse) c.fields[k'])
              fs[k'] := by
          have h2 := hnrP.2
          rw [ite_eq_right hocc] at h2
          have hget : fs.getD k' H.empty = fs[k'] := by
            rw [List.getD, List.getElem?_eq_getElem hfs_k_lt, Option.getD_some]
          rw [hget] at h2
          exact h2
        have hDomEq : evalExpr H M v ((nrRev.drop (c.fields.length - k')) ++
          psCanon.reverse) c.fields[k'] =
            evalExpr H M_ind v ((fs.take k').reverse ++ ps.reverse) c.fields[k'] := by
          obtain ⟨_, hBs_k, hWF_k⟩ := vCtorFieldsWFB_getElem hctorsWfb.1 k' hk'
          have hdropCtx := ctxRel_drop (n := c.fields.length - k') hpack.2.1
          have h1 : (c.fields.reverse ++ decl.params.reverse).drop (c.fields.length - k') =
              (c.fields.take k').reverse ++ decl.params.reverse := by
            rw [List.drop_append_of_le_length (by rw [List.length_reverse]; omega),
              ← List.reverse_take]
          have h2 : (fs.reverse ++ [] ++ ps.reverse).drop (c.fields.length - k') =
              (fs.take k').reverse ++ ps.reverse := by
            rw [List.append_nil, List.drop_append_of_le_length
              (by rw [List.length_reverse, hfsLen]; omega),
              ← hfsLen, ← List.reverse_take]
          have h3 : (packNRAux H M decl v psCanon.reverse c.fields fs [] ++ psCanon.reverse).drop
              (c.fields.length - k') = nrRev.drop (c.fields.length - k') ++ psCanon.reverse := by
            have hpl : (packNRAux H M decl v psCanon.reverse c.fields fs []).length =
              c.fields.length := hnrLen
            rw [List.drop_append_of_le_length (by omega)]
            rfl
          rw [h1, h2, h3] at hdropCtx
          have hsd := hWF_k.sound hcl1 hMtot hdropCtx
          have hseq := hsd.2.2
          rw [evalExpr_sort_inBound H M_tot _ _ _ hBs_k, H.sEq_USetoid] at hseq
          have heq := hseq.2
          rw [evalExpr_addIndTypesInterp_noOcc v _ hoccF,
            evalExpr_addIndTypesInterp_noOcc v _ hoccF] at heq
          rw [evalExpr_addIndTypesInterp_noOcc v _ hoccF]
          exact heq.symm
        rw [hnrVal, hDomEq]
        exact (hDom.1 ▸ hDom.2).sEq_symm (H.canon_sEq (hDom.1 ▸ hDom.2) ((hDom.1 ▸
          hDom.2).sEq_mem_left hfk_sEq))
    exact .cons hDom.1 hDom.2 hElemEq .nil

end

end LeanQbe.T.Examples.LeanKernel.Spec.Model
