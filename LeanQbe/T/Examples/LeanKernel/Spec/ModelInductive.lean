/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.ModelIndRecTyping

/-!
# Recursor Semantics (`addInductInterp`), `rec_typing_ok`, `iotaDefEqs_ok`, & `kDefEq_ok`
(`Spec/ModelInductive`)

Defines the complete inductive semantic interpretation `addInductInterp` (inductive types +
constructors + recursors) and `addInductBudget`, and proves (`0` `sorry`, `<= std3`):
1. `recTele_wellFormed`: every binder of `decl.recTypeExpr d it` is a respectful setoid.
2. `rec_typing_ok`: every synthesized recursor `I_d.rec` satisfies its semantic type.
3. `iotaDefEqs_ok`: every $\iota$-reduction `VDefEq` holds semantically.
4. `kDefEq_ok`: K-reduction `VDefEq` holds semantically whenever `decl.isK = true`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.Model

open LeanQbe.T.Examples.LeanKernel.Spec

public section

/-! ## 1. `addInductInterp`, `addInductBudget`, & Lookup Lemmas -/

/-- Find the index `d` of inductive type `it` whose recursor name `it.name.mkRec` equals `nm`. -/
@[expose] def findRecIdx (decl : VInductDecl) (nm : VName) : Option Nat :=
  let rec go (d : Nat) : List VInductType → Option Nat
    | [] => none
    | it :: rest => if it.name.mkRec == nm then some d else go (d + 1) rest
  go 0 decl.types

/-- Complete semantic interpretation extending `M` with all inductive types, constructors, and
recursors of `decl`! -/
@[expose] noncomputable def addInductInterp {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (decl : VInductDecl) : ConstInterp H :=
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  let M_ctors := addCtorsInterp H M M_ind decl
  ⟨fun nm us =>
    match findRecIdx decl nm with
    | some d =>
      match decl.types[d]? with
      | some it =>
        let v_rec := fun i => us.getD i 0
        let us_ind := usIndOfRec decl us
        let v_ind := fun i => us_ind.getD i 0
        let P := decl.numParams
        let M_len := decl.types.length
        let N := decl.allCtors.length
        let J := it.indices.length
        let paramsRec := decl.params.map decl.shiftRec
        let motives := decl.motiveTele
        let minors := decl.minorTele
        let shiftedIdxs := it.indices.mapIdx (fun j idx => (decl.shiftRec idx).liftN (M_len + N) j)
        let majorTy := VExpr.apps (.const it.name decl.indLvlsInRec)
          (VExpr.bvars P (J + M_len + N) ++ VExpr.bvars J 0)
        curriedLam H M_ctors v_rec [] (paramsRec ++ motives ++ minors ++ shiftedIdxs ++ [majorTy])
          fun fullRev =>
            let major := fullRev.getD 0 H.empty
            let idxsRev := (fullRev.drop 1).take J
            let mns := ((fullRev.drop (1 + J)).take N).reverse
            let psRev := fullRev.drop (1 + J + N + M_len)
            let psCanon := canonTele H M v_ind [] decl.params psRev.reverse
            let idxsCanon := canonTele H M v_ind psRev it.indices idxsRev.reverse
            if decl.level.eval v_ind = 0 then
              if decl.largeElim then
                @dite _ (Nonempty (PropNode H M decl v_ind psCanon.reverse d idxsCanon))
                  (Classical.propDecidable _)
                  (fun h => recPropNode H M decl v_ind psCanon.reverse mns (Classical.choice h))
                  (fun _ => H.empty)
              else H.empty
            else
              @dite _ (ValidNode H M decl v_ind psCanon.reverse major d idxsCanon)
                (Classical.propDecidable _)
                (fun h => recValidNode H M decl v_ind psCanon.reverse mns major h.acc)
                (fun _ => H.empty)
      | none => M_ctors.val nm us
    | none => M_ctors.val nm us⟩

/-- Budget extension for `decl.addInduct env`: accepts `okInd` on inductive types, constructors,
and structure `VDefEq`s, and accepts `okInd (usIndOfRec decl us) ∧ InBound (elimUnivOfRec decl us)`
on recursors, $\iota$-defeqs, and K-defeqs! -/
@[expose] def addInductBudget {InBound : Nat → Prop} (bud : VBudget) (decl : VInductDecl)
    (okInd : List Nat → Prop) : VBudget :=
  let okRec (us_rec : List Nat) : Prop :=
    okInd (usIndOfRec decl us_rec) ∧ InBound (elimUnivOfRec decl us_rec)
  let ctorNames := decl.types.flatMap fun it => it.ctors.map VInductCtor.name
  let recNames := decl.types.map fun it => it.name.mkRec
  { okConst := fun c us =>
      if decl.indNames.contains c || ctorNames.contains c then okInd us
      else if recNames.contains c then okRec us
      else bud.okConst c us
  , okDefEq := fun df us =>
      if df ∈ decl.iotaDefEqs ∨ df ∈ decl.kDefEq?.toList then okRec us
      else if df ∈ decl.structEtaDefEq?.toList ∨ df ∈ decl.projRedDefEqs ∨
              df ∈ decl.unitEqDefEq?.toList then okInd us
      else bud.okDefEq df us }

theorem addInductBudget_top (decl : VInductDecl) :
    addInductBudget (InBound := fun _ => True) VBudget.top decl (fun _ => True) = VBudget.top := by
  simp only [addInductBudget, VBudget.top]
  congr 1
  · funext c us; split
    · rfl
    · split
      · exact propext ⟨fun _ => trivial, fun _ => ⟨trivial, trivial⟩⟩
      · rfl
  · funext df us; split
    · exact propext ⟨fun _ => trivial, fun _ => ⟨trivial, trivial⟩⟩
    · split <;> rfl

theorem findRecIdx_getElem {env : VEnv} {decl : VInductDecl} (hwf : decl.WF env)
    {d : Nat} (hd : d < decl.types.length) :
    findRecIdx decl decl.types[d].name.mkRec = some d := by
  have hnd : (decl.types.map fun it => it.name.mkRec).Nodup := by
    have h1 := hwf.names_nodup
    simp only [VInductDecl.allDeclaredNames, List.nodup_append] at h1
    exact h1.2.1
  unfold findRecIdx
  suffices ∀ (d0 : Nat) (ts : List VInductType),
      (ts.map fun it => it.name.mkRec).Nodup →
      ∀ (k : Nat) (hk : k < ts.length),
        findRecIdx.go ts[k].name.mkRec d0 ts = some (d0 + k) by
    simpa using this 0 decl.types hnd d hd
  intro d0 ts
  induction ts generalizing d0 with
  | nil => intro _ k hk; cases hk
  | cons it rest ih =>
    intro hnd k hk
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases k with
    | zero => simp [findRecIdx.go]
    | succ m =>
      have hm : m < rest.length := Nat.lt_of_succ_lt_succ hk
      have hne : it.name.mkRec ≠ rest[m].name.mkRec := fun heq =>
        hnd.1 (heq ▸ List.mem_map.mpr ⟨rest[m], List.getElem_mem hm, rfl⟩)
      simp only [List.getElem_cons_succ, findRecIdx.go, beq_eq_false_iff_ne.mpr hne,
        Bool.false_eq_true, ↓reduceIte]
      have h1 := ih (d0 + 1) hnd.2 m hm
      simpa [Nat.add_assoc, Nat.add_comm 1] using h1

theorem findRecIdx_none_of_not_rec (decl : VInductDecl) {nm : VName}
    (hnot : nm ∉ decl.types.map fun it => it.name.mkRec) :
    findRecIdx decl nm = none := by
  unfold findRecIdx
  suffices ∀ (d0 : Nat) (ts : List VInductType),
      nm ∉ ts.map (fun it => it.name.mkRec) → findRecIdx.go nm d0 ts = none from
    this 0 decl.types hnot
  intro d0 ts
  induction ts generalizing d0 with
  | nil => intro _; rfl
  | cons it rest ih =>
    intro hnm
    simp only [List.map_cons, List.mem_cons, not_or] at hnm
    simp only [findRecIdx.go, beq_eq_false_iff_ne.mpr (Ne.symm hnm.1), Bool.false_eq_true,
      ↓reduceIte]
    exact ih (d0 + 1) hnm.2

theorem addInductInterp_not_rec {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {decl : VInductDecl} {nm : VName} {us : List Nat}
    (hnot : nm ∉ decl.types.map fun it => it.name.mkRec) :
    (addInductInterp H M decl).val nm us =
      (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl).val nm us := by
  dsimp only [addInductInterp]
  rw [findRecIdx_none_of_not_rec decl hnot]

theorem addInductInterp_old {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {decl : VInductDecl}
    {nm : VName} {us : List Nat} (hnot : nm ∉ decl.allDeclaredNames) :
    (addInductInterp H M decl).val nm us = M.val nm us := by
  simp only [VInductDecl.allDeclaredNames, List.mem_append, not_or] at hnot
  rw [addInductInterp_not_rec hnot.2, addCtorsInterp_not_ctor hnot.1.2]
  have hnoInd : decl.indNames.contains nm = false := by
    cases h0 : decl.indNames.contains nm with
    | false => rfl
    | true => exact False.elim (hnot.1.1 (List.contains_iff_mem.mp h0))
  exact addIndTypesInterp_old hnoInd

/-- Evaluation of any `decl.addIndTypes`-only expression agrees between `addInductInterp` and
`M_ind`. -/
theorem evalExpr_addInductInterp_noRec {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {decl : VInductDecl}
    (v : Nat → Nat) (ρ : List H.Val) {e : VExpr}
    (hno : e.hasConst (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false) :
    evalExpr H (addInductInterp H M decl) v ρ e =
      evalExpr H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl) v ρ
        e := by
  apply evalExpr_hasConst_false H v hno
  intro c us hc
  apply addInductInterp_not_rec
  intro hmem
  rw [List.contains_iff_mem.mpr hmem] at hc; cases hc

/-! ## 2. Recursor Telescope Soundness & `rec_typing_ok` -/

/-- Helper: every entry of `decl.params` is `LevelWF decl.uvars` and uses only `env` constants. -/
theorem decl_params_levelWF_and_indOnly {env : VEnv} {decl : VInductDecl}
    (huses : EnvUsesOnlyDeclared env) (hwf : decl.WF env) :
    ∀ e ∈ decl.params, e.LevelWF decl.uvars ∧
      e.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false := by
  have h0 : 0 < decl.types.length :=
    Nat.pos_of_ne_zero (fun h => hwf.nonempty (List.eq_nil_of_length_eq_zero h))
  have hsc := (hwf.synth_closed.1 decl.types[0] (List.getElem_mem h0)).1
  unfold VInductDecl.indTypeExpr at hsc
  have hForallLwf : ∀ (ts : List VExpr) (body : VExpr), (VExpr.foralls ts body).LevelWF decl.uvars →
      ∀ e ∈ ts, e.LevelWF decl.uvars := by
    intro ts; induction ts with
    | nil => intro _ _ _ h; cases h
    | cons A rs ih =>
      intro body hw e he
      rcases List.mem_cons.mp he with rfl | htl
      · exact hw.1
      · exact ih body hw.2 e htl
  have hP_use := vTelescopeWF_usesOnlyDeclared huses
    (fun _ h => False.elim (List.not_mem_nil h)) hwf.params_wf
  intro e he
  refine ⟨hForallLwf _ _ hsc e (List.mem_append_left _ he), ?_⟩
  apply hasConst_mono (q := fun n => (env.constants n).isNone) _ (hP_use e he)
  intro n hn
  cases h1 : env.constants n with
  | none => rfl
  | some _ =>
    have hnoI : decl.indNames.contains n = false := by
      cases h2 : decl.indNames.contains n with
      | false => rfl
      | true =>
        have hallN : n ∈ decl.allDeclaredNames := by
          simp only [VInductDecl.allDeclaredNames, List.mem_append]
          exact Or.inl (Or.inl (List.contains_iff_mem.mp h2))
        rw [hwf.names_fresh n hallN] at h1; cases h1
    rw [addIndTypes_lookup_none_of_not_ind hnoI, h1] at hn; cases hn

/-- Helper: every entry of `decl.types[d].indices` is `LevelWF decl.uvars` and uses only
`decl.addIndTypes env` constants. -/
theorem decl_indices_levelWF_and_indOnly {env : VEnv} {decl : VInductDecl}
    (huses : EnvUsesOnlyDeclared env) (hwf : decl.WF env)
    {d : Nat} (hd : d < decl.types.length) :
    ∀ e ∈ decl.types[d].indices, e.LevelWF decl.uvars ∧
      e.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false := by
  have hsc := (hwf.synth_closed.1 decl.types[d] (List.getElem_mem hd)).1
  unfold VInductDecl.indTypeExpr at hsc
  have hForallLwf : ∀ (ts : List VExpr) (body : VExpr), (VExpr.foralls ts body).LevelWF decl.uvars →
      ∀ e ∈ ts, e.LevelWF decl.uvars := by
    intro ts; induction ts with
    | nil => intro _ _ _ h; cases h
    | cons A rs ih =>
      intro body hw e he
      rcases List.mem_cons.mp he with rfl | htl
      · exact hw.1
      · exact ih body hw.2 e htl
  have hP_use := vTelescopeWF_usesOnlyDeclared huses
    (fun _ h => False.elim (List.not_mem_nil h)) hwf.params_wf
  have hI_use := vTelescopeWF_usesOnlyDeclared huses
    (fun T hT => hP_use T (List.mem_reverse.mp hT)) (hwf.indices_wf decl.types[d] (List.getElem_mem
      hd))
  intro e he
  refine ⟨hForallLwf _ _ hsc e (List.mem_append_right _ he), ?_⟩
  apply hasConst_mono (q := fun n => (env.constants n).isNone) _ (hI_use e he)
  intro n hn
  cases h1 : env.constants n with
  | none => rfl
  | some _ =>
    have hnoI : decl.indNames.contains n = false := by
      cases h2 : decl.indNames.contains n with
      | false => rfl
      | true =>
        have hallN : n ∈ decl.allDeclaredNames := by
          simp only [VInductDecl.allDeclaredNames, List.mem_append]
          exact Or.inl (Or.inl (List.contains_iff_mem.mp h2))
        rw [hwf.names_fresh n hallN] at h1; cases h1
    rw [addIndTypes_lookup_none_of_not_ind hnoI, h1] at hn; cases hn

/-- Two-codomain `curriedPi` congruence & setoid-ness (no dummy `body` needed!). -/
theorem curriedPi_congr_and_isSetoid2 {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {ρ1 ρ2 : List H.Val} {tele : List VExpr} {ty1 ty2 : List H.Val → H.Val},
      (∀ xs1 xs2, TeleRel H M v ρ1 ρ2 tele xs1 xs2 →
        ty1 (xs1.reverse ++ ρ1) = ty2 (xs2.reverse ++ ρ2) ∧
        H.IsSetoid (ty1 (xs1.reverse ++ ρ1))) →
      (∀ (i : Nat) (hi : i < tele.length) xs1 xs2,
        TeleRel H M v ρ1 ρ2 (tele.take i) xs1 xs2 →
        evalExpr H M v (xs1.reverse ++ ρ1) tele[i] =
          evalExpr H M v (xs2.reverse ++ ρ2) tele[i] ∧
        H.IsSetoid (evalExpr H M v (xs1.reverse ++ ρ1) tele[i])) →
      curriedPi H M v ρ1 tele ty1 = curriedPi H M v ρ2 tele ty2 ∧
      H.IsSetoid (curriedPi H M v ρ1 tele ty1) := by
  intro ρ1 ρ2 tele
  induction tele generalizing ρ1 ρ2 with
  | nil => intro _ _ hty _; exact hty [] [] .nil
  | cons A rest ih =>
    intro ty1 ty2 hty htele
    obtain ⟨hAeq, hAS⟩ := htele 0 (Nat.zero_lt_succ _) [] [] .nil
    change evalExpr H M v ρ1 A = evalExpr H M v ρ2 A at hAeq
    change H.IsSetoid (evalExpr H M v ρ1 A) at hAS
    have hstep : ∀ x1 x2, H.sEq (evalExpr H M v ρ1 A) x1 x2 →
        curriedPi H M v (x1 :: ρ1) rest ty1 = curriedPi H M v (x2 :: ρ2) rest ty2 ∧
        H.IsSetoid (curriedPi H M v (x1 :: ρ1) rest ty1) := by
      intro x1 x2 hx12
      apply ih
      · intro xs1 xs2 hxs
        have h1 := hty (x1 :: xs1) (x2 :: xs2) (.cons hAeq hAS hx12 hxs)
        simpa [List.reverse_cons, List.append_assoc] using h1
      · intro i hi xs1 xs2 hxs
        have h1 := htele (i + 1) (Nat.succ_lt_succ hi) (x1 :: xs1) (x2 :: xs2)
          (.cons hAeq hAS hx12 hxs)
        simpa [List.reverse_cons, List.append_assoc] using h1
    have hstep11 : ∀ x1 x2, H.sEq (evalExpr H M v ρ1 A) x1 x2 →
        curriedPi H M v (x1 :: ρ1) rest ty1 = curriedPi H M v (x2 :: ρ1) rest ty1 :=
          fun x1 x2 hx12 =>
      (hstep x1 x2 hx12).1.trans (hstep x2 x2 (hAS.sEq_refl (hAS.sEq_mem_right hx12))).1.symm
    have hR1 : H.IsRespFam (evalExpr H M v ρ1 A) (fun x => curriedPi H M v (x :: ρ1) rest ty1) :=
      ⟨hAS, fun x hx => (hstep x x (hAS.sEq_refl hx)).2, hstep11⟩
    exact ⟨H.sPi_congr hAeq fun x hx => (hstep x x (hAS.sEq_refl hx)).1,
      H.isSetoid_sPi_of_resp hR1⟩

/-- Every element of `decl.allCtors` corresponds to a valid `(d, ci)` index pair in `decl.types`. -/
theorem allCtors_getElem_spec (decl : VInductDecl) {mi : Nat} (hmi : mi < decl.allCtors.length) :
    ∃ (d : Nat) (hd : d < decl.types.length) (ci : Nat) (hci : ci < decl.types[d].ctors.length),
      decl.allCtors[mi] = (d, decl.types[d].ctors[ci]) := by
  unfold VInductDecl.allCtors at hmi ⊢
  suffices ∀ (d0 : Nat) (ts : List VInductType) (k : Nat)
      (hk : k < (VInductDecl.allCtors.go d0 ts).length),
      ∃ (r : Nat) (hr : r < ts.length) (ci : Nat) (hci : ci < ts[r].ctors.length),
        (VInductDecl.allCtors.go d0 ts)[k] = (d0 + r, ts[r].ctors[ci]) by
    obtain ⟨d, hd, ci, hci, heq⟩ := this 0 decl.types mi hmi
    exact ⟨d, hd, ci, hci, by simpa using heq⟩
  intro d0 ts
  induction ts generalizing d0 with
  | nil => intro k hk; cases hk
  | cons it rest ih =>
    intro k hk
    simp only [VInductDecl.allCtors.go, List.length_append, List.length_map] at hk
    by_cases hlt : k < it.ctors.length
    · refine ⟨0, Nat.zero_lt_succ _, k, hlt, ?_⟩
      simp only [VInductDecl.allCtors.go]
      rw [List.getElem_append_left (by simp [hlt]), List.getElem_map]
      simp
    · obtain ⟨r, hr, ci, hci, heq⟩ := ih (d0 + 1) (k - it.ctors.length) (by omega)
      refine ⟨r + 1, Nat.succ_lt_succ hr, ci, hci, ?_⟩
      simp only [VInductDecl.allCtors.go]
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, heq, List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1]

/-- Helper: `indFamilyX` is a setoid and respects `TeleRel` on `params` and `indices`. -/
theorem indFamilyX_eq_and_isSetoid {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us_ind : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlenInd : us_ind.length = decl.uvars) (hok : okInd us_ind)
    {d : Nat} (hd : d < decl.types.length)
    {ps1 ps2 is1 is2 : List H.Val}
    (hps : TeleRel H M (fun i => us_ind.getD i 0) [] [] decl.params ps1 ps2)
    (his : TeleRel H M (fun i =>
      us_ind.getD i 0) ps1.reverse ps2.reverse decl.types[d].indices is1 is2) :
    indFamilyX H M decl d us_ind ps1.reverse is1.reverse =
      indFamilyX H M decl d us_ind ps2.reverse is2.reverse ∧
    H.IsSetoid (indFamilyX H M decl d us_ind ps1.reverse is1.reverse) := by
  let v_ind := fun i => us_ind.getD i 0
  have hPwf := (hwfb.ok_valid us_ind hlenInd hok).2.1
  refine ⟨?_, ?_⟩
  · dsimp only [indFamilyX]
    rw [List.reverse_reverse, List.reverse_reverse, List.reverse_reverse, List.reverse_reverse]
    have hgetD : decl.types.getD d ⟨.anonymous, [], []⟩ = decl.types[d] := by
      rw [List.getD, List.getElem?_eq_getElem hd, Option.getD_some]
    rw [hgetD, canonTele_eq_of_teleRel hps, canonTele_eq_of_teleRel his]
  · dsimp only [indFamilyX]
    by_cases hlev0 : decl.level.eval v_ind = 0
    · have h0 : decl.level.eval (fun i => us_ind.getD i 0) = 0 := hlev0
      rw [ite_eq_left h0]
      exact H.isSetoid_of_mem_USetoid
        ((H.mem_USetoid_zero (h0 := H.inBound_zero)).mpr (propOfPred_mem_propSet H _))
    · have h0 : ¬ decl.level.eval (fun i => us_ind.getD i 0) = 0 := hlev0
      rw [ite_eq_right h0, List.reverse_reverse]
      obtain ⟨lev, hlevEq⟩ := Nat.exists_eq_succ_of_ne_zero hlev0
      have hpsCanRefl := (teleRel_canonTele (fun i hi ys1 ys2 hys =>
        (hPwf.sound hcl hM i hi .nil hys).1) hps).symm.refl_left
      have hWU := (indW_spec hcl huses hM hwfb hlenInd hok hlevEq hpsCanRefl).1
      exact H.isSetoid_sDisc (H.groth_UTop.2.2.2.2.2.1 _ _
        (H.groth_UTop.1 _ _ hWU (H.U_mem_UTop _ _ _)))

/-- Helper for `recPrefixTele_sound`: evaluation congruence and setoidness of `minorBase d c`. -/
private theorem minorBase_eval_eq_and_isSetoid {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us_rec : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us_rec.length = decl.recUvars)
    (hok : okInd (usIndOfRec decl us_rec))
    (hBelim : InBound (elimUnivOfRec decl us_rec))
    {d : Nat} (hd : d < decl.types.length)
    {ci : Nat} (hci : ci < decl.types[d].ctors.length)
    {ps1 ps2 ms1 ms2 : List H.Val}
    (hpsM : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0) [] [] decl.params ps1 ps2)
    (hms' : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) ps1.reverse ps2.reverse decl.motiveTele ms1 ms2) :
    let v_rec := fun i => us_rec.getD i 0
    let M_ctors := addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl
    let c := decl.types[d].ctors[ci]
    evalExpr H M_ctors v_rec (ms1.reverse ++ ps1.reverse) (decl.minorBase d c) =
      evalExpr H M_ctors v_rec (ms2.reverse ++ ps2.reverse) (decl.minorBase d c) ∧
    H.IsSetoid (evalExpr H M_ctors v_rec (ms1.reverse ++ ps1.reverse) (decl.minorBase d c)) := by
  intro v_rec M_ctors c
  let us_ind := usIndOfRec decl us_rec
  let v_ind := fun i => us_ind.getD i 0
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  have hlenInd : us_ind.length = decl.uvars := usIndOfRec_length decl hlen
  have hParamsNo := decl_params_hasIndOcc_false huses hwfb.wf
  have hcl1 : (decl.addIndTypes env).Closed :=
    VInductDecl.closed_addIndTypes hcl hwfb.wf.synth_closed
  have hMind : EnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env) M_ind :=
    envModel_addIndTypes_final hcl huses hM hwfb
  have hmsLen1 : ms1.length = decl.types.length := by
    simpa [VInductDecl.motiveTele] using hms'.length_left
  have hmsLen2 : ms2.length = decl.types.length := by
    simpa [VInductDecl.motiveTele] using hms'.length_right
  unfold VInductDecl.minorBase
  rw [evalExpr_foralls, evalExpr_foralls]
  obtain ⟨hF_meta, hI_meta⟩ := decl_ctorFields_levelWF_and_indOnly huses hwfb.wf hd hci
  have hctorsWfb := (hwfb.ok_valid us_ind hlenInd hok).2.2.2 decl.types[d] (List.getElem_mem hd)
    c (List.getElem_mem hci)
  have hShiftFields : ∀ {k : Nat} {ys1 ys2 : List H.Val},
      TeleRel H M_ctors v_rec (ms1.reverse ++ ps1.reverse) (ms2.reverse ++ ps2.reverse)
        ((c.fields.mapIdx fun j fi =>
          (decl.shiftRec fi).liftN decl.types.length j).take k) ys1 ys2 →
      TeleRel H M_ind v_ind ps1.reverse ps2.reverse (c.fields.take k) ys1 ys2 := by
    intro k ys1 ys2 h
    have hmapEq : (c.fields.mapIdx fun j fi =>
      (decl.shiftRec fi).liftN decl.types.length j).take k =
        ((c.fields.take k).map decl.shiftRec).mapIdx fun j fi =>
          fi.liftN ms1.reverse.length (([] : List H.Val).length + j) := by
      apply List.ext_getElem (by simp)
      intro j hj1 hj2
      simp only [List.getElem_take, List.getElem_mapIdx, List.getElem_map, List.length_nil,
        Nat.zero_add, List.length_reverse, hmsLen1]
    rw [hmapEq] at h
    have h1 := (teleRel_mapIdx_liftN_iff (H := H) (M := M_ctors) (v := v_rec)
      (tele := (c.fields.take k).map decl.shiftRec) (ρ1a := []) (ρ1mid := ms1.reverse)
      (ρ1b := ps1.reverse) (ρ2a := []) (ρ2mid := ms2.reverse) (ρ2b := ps2.reverse)
      rfl (by simp [hmsLen1, hmsLen2])).mp (by simpa only [List.nil_append] using h)
    rw [List.nil_append, List.nil_append,
      teleRel_shiftRec hlen (fun e he => (hF_meta e (List.mem_of_mem_take he)).1)] at h1
    exact teleRel_congr_M (fun e he ρ => evalExpr_addCtorsInterp_indOnly hwfb.wf v_ind ρ
      (hF_meta e (List.mem_of_mem_take he)).2) h1
  have hpsCtxInd : CtxRel H M_ind v_ind decl.params.reverse ps1.reverse ps2.reverse := by
    have h0 := (teleRel_congr_M (M1 := M) (M2 := M_ind) (fun e he ρ =>
      (evalExpr_addIndTypesInterp_noOcc v_ind ρ (hParamsNo e he)).symm) hpsM).toCtxRel .nil
    rw [List.append_nil, List.append_nil, List.append_nil] at h0; exact h0
  apply curriedPi_congr_and_isSetoid2
  · -- Return type `ret` of `minorBase d c`!
    intro fi1 fi2 hfiRel
    obtain ⟨fs1, fs2, ih1, ih2, hspF1, hspF2, hfsSh, hihSh⟩ := hfiRel.split_append
    have hfs : TeleRel H M_ind v_ind ps1.reverse ps2.reverse c.fields fs1 fs2 := by
      have h := hShiftFields (k := c.fields.length) (ys1 := fs1) (ys2 := fs2)
      rw [List.take_of_length_le (by simp)] at h
      have h' := h hfsSh; rwa [List.take_length] at h'
    have hCIdxsNo := (hwfb.wf.ctors_wf decl.types[d] (List.getElem_mem hd) c (List.getElem_mem
      hci)).2.1
    have hRetEq : ∀ (psX msX fsX ihX : List H.Val),
        TeleRel H M v_ind [] [] decl.params psX psX →
        msX.length = decl.types.length →
        TeleRel H M_ind v_ind psX.reverse psX.reverse c.fields fsX fsX →
        ihX.length = (decl.recFieldsOf c).length →
        evalExpr H M_ctors v_rec ((fsX ++ ihX).reverse ++ (msX.reverse ++ psX.reverse))
          (VExpr.apps (.bvar ((decl.recFieldsOf c).length + c.fields.length + (decl.types.length -
            1 - d)))
            (c.indices.map (fun idx =>
              ((decl.shiftRec idx).liftN decl.types.length c.fields.length).liftN
                (decl.recFieldsOf c).length 0) ++
             [VExpr.apps (.const c.name decl.indLvlsInRec)
               (VExpr.bvars decl.numParams ((decl.recFieldsOf c).length + c.fields.length +
                 decl.types.length) ++
                VExpr.bvars c.fields.length (decl.recFieldsOf c).length)])) =
          foldApps H (msX.getD d H.empty)
            (c.indices.map (evalExpr H M v_ind (fsX.reverse ++ psX.reverse)) ++
             [if decl.level.eval v_ind = 0 then H.empty
              else packNode H M decl v_ind (canonTele H M v_ind [] decl.params psX).reverse d ci c
                fsX]) := by
      intro psX msX fsX ihX hpX hmsXlen hfsX hihXlen
      rw [List.reverse_append, evalExpr_apps_foldApps, List.map_append, List.map_singleton]
      have hStack : ihX.reverse ++ fsX.reverse ++ (msX.reverse ++ psX.reverse) =
          ihX.reverse ++ fsX.reverse ++ msX.reverse ++ psX.reverse := by
            simp only [List.append_assoc]
      rw [hStack]
      have hRlen : ihX.reverse.length = (decl.recFieldsOf c).length := by
        rw [List.length_reverse, hihXlen]
      have hFlen : fsX.reverse.length = c.fields.length := by
        rw [List.length_reverse, hfsX.length_left]
      have hMlen : msX.reverse.length = decl.types.length := by rw [List.length_reverse, hmsXlen]
      have hPlen : psX.reverse.length = decl.numParams := by
        rw [List.length_reverse, hpX.length_left]; rfl
      have hmsD : evalExpr H M_ctors v_rec (ihX.reverse ++ fsX.reverse ++ msX.reverse ++
        psX.reverse)
          (.bvar ((decl.recFieldsOf c).length + c.fields.length + (decl.types.length - 1 - d))) =
          msX.getD d H.empty := by
        have hpos : decl.types.length - 1 - d < msX.reverse.length := by rw [hMlen]; omega
        have hlt1 : (decl.recFieldsOf c).length + c.fields.length + (decl.types.length - 1 - d) <
            (ihX.reverse ++ fsX.reverse ++ msX.reverse).length := by
          simp only [List.length_append, hRlen, hFlen, hMlen]; omega
        simp only [evalExpr, List.getD, List.getElem?_append_left hlt1]
        rw [List.getElem?_append_right (by simp only [List.length_append, hRlen, hFlen]; omega)]
        have hsub : (decl.recFieldsOf c).length + c.fields.length + (decl.types.length - 1 - d) -
            (ihX.reverse ++ fsX.reverse).length = decl.types.length - 1 - d := by
          simp only [List.length_append, hRlen, hFlen]; omega
        rw [hsub, List.getElem?_eq_getElem hpos, List.getElem_reverse,
          List.getElem?_eq_getElem (by rw [hmsXlen]; exact hd)]
        simp only [Option.getD_some]; congr 1; omega
      have hIdxsMap : (c.indices.map (fun idx =>
            ((decl.shiftRec idx).liftN decl.types.length c.fields.length).liftN (decl.recFieldsOf
              c).length 0)).map
          (evalExpr H M_ctors v_rec (ihX.reverse ++ fsX.reverse ++ msX.reverse ++ psX.reverse)) =
          c.indices.map (evalExpr H M v_ind (fsX.reverse ++ psX.reverse)) := by
        rw [List.map_map]; apply List.map_congr_left; intro e he
        have h1 := evalExpr_liftN H M_ctors v_rec ((decl.shiftRec e).liftN decl.types.length
          c.fields.length)
          [] ihX.reverse (fsX.reverse ++ msX.reverse ++ psX.reverse)
        rw [List.nil_append, List.nil_append, List.length_nil, hRlen] at h1
        have h2 := evalExpr_liftN H M_ctors v_rec (decl.shiftRec e) fsX.reverse msX.reverse
          psX.reverse
        rw [hFlen, hMlen] at h2
        have hst : ihX.reverse ++ fsX.reverse ++ msX.reverse ++ psX.reverse =
            ihX.reverse ++ (fsX.reverse ++ msX.reverse ++ psX.reverse) := by
              simp only [List.append_assoc]
        simp only [Function.comp_apply]
        rw [hst, h1, h2, evalExpr_shiftRec_eq hlen (hI_meta e he).1,
          evalExpr_addCtorsInterp_indOnly hwfb.wf v_ind _ (hI_meta e he).2,
          evalExpr_addIndTypesInterp_noOcc v_ind _ (hCIdxsNo e he)]
      have hCtorApp : evalExpr H M_ctors v_rec (ihX.reverse ++ fsX.reverse ++ msX.reverse ++
        psX.reverse)
          (VExpr.apps (.const c.name decl.indLvlsInRec)
            (VExpr.bvars decl.numParams ((decl.recFieldsOf c).length + c.fields.length +
              decl.types.length) ++
             VExpr.bvars c.fields.length (decl.recFieldsOf c).length)) =
          (if decl.level.eval v_ind = 0 then H.empty
           else packNode H M decl v_ind (canonTele H M v_ind [] decl.params psX).reverse d ci c
             fsX) := by
        rw [evalExpr_apps_foldApps, evalExpr_const_indLvlsInRec hlen,
          addCtorsInterp_ctor_val hwfb.wf hd hci us_ind, List.map_append]
        have htotLen : (ihX.reverse ++ fsX.reverse ++ msX.reverse ++ psX.reverse).length =
            ((decl.recFieldsOf c).length + c.fields.length + decl.types.length) + decl.numParams :=
              by
          simp only [List.length_append, hRlen, hFlen, hMlen, hPlen]
        have hbvsP : (VExpr.bvars decl.numParams ((decl.recFieldsOf c).length + c.fields.length +
          decl.types.length)).map
            (evalExpr H M_ctors v_rec (ihX.reverse ++ fsX.reverse ++ msX.reverse ++ psX.reverse)) =
              psX := by
          rw [evalExpr_bvars H M_ctors v_rec _ _ _ (by omega),
            List.drop_left' (by simp only [List.length_append, hRlen, hFlen, hMlen]),
            List.take_of_length_le (by rw [hPlen]; exact Nat.le_refl _), List.reverse_reverse]
        have hbvsF : (VExpr.bvars c.fields.length (decl.recFieldsOf c).length).map
            (evalExpr H M_ctors v_rec (ihX.reverse ++ fsX.reverse ++ msX.reverse ++ psX.reverse)) =
              fsX := by
          rw [evalExpr_bvars H M_ctors v_rec _ _ _ (by omega),
            List.append_assoc, List.append_assoc, List.drop_left' hRlen,
            List.take_left' hFlen, List.reverse_reverse]
        rw [hbvsP, hbvsF]
        have hpInd : TeleRel H M_ind v_ind [] [] decl.params psX psX :=
          teleRel_congr_M (fun e he ρ =>
            (evalExpr_addIndTypesInterp_noOcc v_ind ρ (hParamsNo e he)).symm) hpX
        have hPF := hpInd.append (by rw [List.append_nil]; exact hfsX)
        rw [foldApps_curriedLam H M_ind v_ind hPF, List.append_nil, List.reverse_append,
          List.drop_left' hFlen, List.take_left' hFlen]
        simp only [List.reverse_reverse]; rfl
      rw [hmsD, hIdxsMap, hCtorApp]
    rw [hspF1, hspF2,
      hRetEq ps1 ms1 fs1 ih1 hpsM.refl_left hmsLen1 hfs.refl_left
        (by simpa using hihSh.length_left),
      hRetEq ps2 ms2 fs2 ih2 hpsM.symm.refl_left hmsLen2 hfs.symm.refl_left
        (by simpa using hihSh.length_right)]
    have hPack := ctor_pack_sound hcl huses hM hsub hwfb hlenInd hok hd hci hpsM hfs
    have hItDIndNo := decl_indices_hasIndOcc_false huses hwfb.wf decl.types[d] (List.getElem_mem hd)
    have hctx12 : CtxRel H M_ind v_ind (c.fields.reverse ++ decl.params.reverse)
        (fs1.reverse ++ ps1.reverse) (fs2.reverse ++ ps2.reverse) := by
      have hp12 : TeleRel H M_ind v_ind [] [] decl.params ps1 ps2 :=
        teleRel_congr_M (fun e he ρ =>
          (evalExpr_addIndTypesInterp_noOcc v_ind ρ (hParamsNo e he)).symm) hpsM
      have h0 := (hp12.append (by rw [List.append_nil, List.append_nil]; exact hfs)).toCtxRel .nil
      simpa [List.reverse_append, List.append_nil] using h0
    have hIdxsRel : TeleRel H M v_ind ps1.reverse ps2.reverse decl.types[d].indices
        (c.indices.map (evalExpr H M v_ind (fs1.reverse ++ ps1.reverse)))
        (c.indices.map (evalExpr H M v_ind (fs2.reverse ++ ps2.reverse))) := by
      have h1 := vIndexArgsWFB_teleRel hcl1 hMind hctx12
        (by rw [List.length_append, List.length_reverse, List.length_reverse, hfs.length_left,
          hpsM.length_left]; rfl)
        (by rw [List.length_append, List.length_reverse, List.length_reverse, hfs.length_right,
          hpsM.length_right]; rfl)
        (List.drop_left' (by rw [List.length_reverse, hfs.length_left]))
        (List.drop_left' (by rw [List.length_reverse, hfs.length_right]))
        (by simpa [VInductDecl.numParams] using hpsM.length_left)
        (by simpa [VInductDecl.numParams] using hpsM.length_right)
        hctorsWfb.2 (fun k hk => by
          have h0 := vTelescopeWF_closedN hcl (hwfb.wf.indices_wf decl.types[d] (List.getElem_mem
            hd)) k hk
          simpa [VInductDecl.numParams] using h0)
      have h2 := teleRel_congr_M (fun e he ρ =>
        evalExpr_addIndTypesInterp_noOcc v_ind ρ (hItDIndNo e he)) h1
      simp only [List.map_nil, List.reverse_nil, List.nil_append] at h2
      have hm1 : c.indices.map (evalExpr H M_ind v_ind (fs1.reverse ++ ps1.reverse)) =
          c.indices.map (evalExpr H M v_ind (fs1.reverse ++ ps1.reverse)) :=
        List.map_congr_left fun e he => evalExpr_addIndTypesInterp_noOcc v_ind _ (hCIdxsNo e he)
      have hm2 : c.indices.map (evalExpr H M_ind v_ind (fs2.reverse ++ ps2.reverse)) =
          c.indices.map (evalExpr H M v_ind (fs2.reverse ++ ps2.reverse)) :=
        List.map_congr_left fun e he => evalExpr_addIndTypesInterp_noOcc v_ind _ (hCIdxsNo e he)
      rwa [hm1, hm2] at h2
    have hCtorSEq : H.sEq (indFamilyX H M decl d us_ind ps1.reverse
          (c.indices.map (evalExpr H M v_ind (fs1.reverse ++ ps1.reverse))).reverse)
        (if decl.level.eval v_ind = 0 then H.empty
         else packNode H M decl v_ind (canonTele H M v_ind [] decl.params ps1).reverse d ci c fs1)
        (if decl.level.eval v_ind = 0 then H.empty
         else packNode H M decl v_ind (canonTele H M v_ind [] decl.params ps2).reverse d ci c
           fs2) := by
      have hm1 : c.indices.map (evalExpr H M_ind v_ind (fs1.reverse ++ ps1.reverse)) =
          c.indices.map (evalExpr H M v_ind (fs1.reverse ++ ps1.reverse)) :=
        List.map_congr_left fun e he => evalExpr_addIndTypesInterp_noOcc v_ind _ (hCIdxsNo e he)
      by_cases hlev0 : decl.level.eval v_ind = 0
      · have h2 := hPack.2.2.2.2
        rw [ite_eq_left hlev0] at h2
        rw [ite_eq_left hlev0, ite_eq_left hlev0, ← hm1, h2.2]
        exact H.isSetoid_propTrue.sEq_refl (by
          rw [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton])
      · have h2 := hPack.2.2.2.2
        rw [ite_eq_right hlev0] at h2
        rw [ite_eq_right hlev0, ite_eq_right hlev0, ← hm1]
        have hMem := h2.2.2
        dsimp only [indFamilyX] at hMem ⊢
        have h0 : ¬ decl.level.eval (fun i => us_ind.getD i 0) = 0 := hlev0
        rw [ite_eq_right h0, SemHierarchy.sDisc, H.car_mkSetoid] at hMem
        rw [ite_eq_right h0, H.sEq_sDisc]
        exact ⟨hMem, h2.1⟩
    have hMot := motiveTele_sEq huses hwfb.wf hlen hBelim hpsM hms' hd hIdxsRel hCtorSEq
    exact ⟨hMot.1, hMot.2.2⟩
  · -- Binder domains of `shiftedFields ++ ihs`!
    intro k hk ys1 ys2 hys
    by_cases hk1 : k < c.fields.length
    · have htk : (c.fields.mapIdx (fun j fi => (decl.shiftRec fi).liftN decl.types.length j) ++
          (decl.recFieldsOf c).mapIdx (fun t entry =>
            (decl.ihBase c.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN t 0)).take
              k =
          (c.fields.mapIdx fun j fi => (decl.shiftRec fi).liftN decl.types.length j).take k :=
        List.take_append_of_le_length (by simp; omega)
      rw [htk] at hys
      have hgetK : (c.fields.mapIdx (fun j fi => (decl.shiftRec fi).liftN decl.types.length j) ++
          (decl.recFieldsOf c).mapIdx (fun t entry =>
            (decl.ihBase c.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN t
              0))[k]'hk =
          (decl.shiftRec c.fields[k]).liftN decl.types.length k := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_mapIdx]
      rw [hgetK]
      have hfsK := hShiftFields hys
      have hs1 := evalExpr_liftN H M_ctors v_rec (decl.shiftRec c.fields[k]) ys1.reverse ms1.reverse
        ps1.reverse
      have hs2 := evalExpr_liftN H M_ctors v_rec (decl.shiftRec c.fields[k]) ys2.reverse ms2.reverse
        ps2.reverse
      have hl1 : ys1.reverse.length = k := by
        rw [List.length_reverse, hfsK.length_left, List.length_take]; omega
      have hl2 : ys2.reverse.length = k := by
        rw [List.length_reverse, hfsK.length_right, List.length_take]; omega
      rw [hl1, List.length_reverse, hmsLen1] at hs1
      rw [hl2, List.length_reverse, hmsLen2] at hs2
      rw [← List.append_assoc, ← List.append_assoc, hs1, hs2,
        evalExpr_shiftRec_eq hlen (hF_meta _ (List.getElem_mem hk1)).1,
        evalExpr_shiftRec_eq hlen (hF_meta _ (List.getElem_mem hk1)).1,
        evalExpr_addCtorsInterp_indOnly hwfb.wf v_ind _ (hF_meta _ (List.getElem_mem hk1)).2,
        evalExpr_addCtorsInterp_indOnly hwfb.wf v_ind _ (hF_meta _ (List.getElem_mem hk1)).2]
      exact (vCtorFieldsWFB_to_tele hctorsWfb.1).sound hcl1 hMind k hk1 hpsCtxInd hfsK
    · -- `ihs[t]` where `t = k - c.fields.length`!
      let t := k - c.fields.length
      have ht : t < (decl.recFieldsOf c).length := by
        simp only [List.length_append, List.length_mapIdx] at hk; omega
      have htk : (c.fields.mapIdx (fun j fi => (decl.shiftRec fi).liftN decl.types.length j) ++
          (decl.recFieldsOf c).mapIdx (fun r entry =>
            (decl.ihBase c.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN r 0)).take
              k =
          c.fields.mapIdx (fun j fi => (decl.shiftRec fi).liftN decl.types.length j) ++
          ((decl.recFieldsOf c).mapIdx (fun r entry =>
            (decl.ihBase c.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN r 0)).take
              t := by
        rw [List.take_append, List.length_mapIdx, List.take_of_length_le (by simp; omega)]
      rw [htk] at hys
      obtain ⟨fs1, fs2, ih1, ih2, hspF1, hspF2, hfsSh, hihPre⟩ := hys.split_append
      have hfs : TeleRel H M_ind v_ind ps1.reverse ps2.reverse c.fields fs1 fs2 := by
        have h := hShiftFields (k := c.fields.length) (ys1 := fs1) (ys2 := fs2)
        rw [List.take_of_length_le (by simp)] at h
        have h' := h hfsSh; rwa [List.take_length] at h'
      have hih1Len : ih1.length = t := by
        rw [hihPre.length_left, List.length_take, List.length_mapIdx]; omega
      have hih2Len : ih2.length = t := by
        rw [hihPre.length_right, List.length_take, List.length_mapIdx]; omega
      have hgetK : (c.fields.mapIdx (fun j fi => (decl.shiftRec fi).liftN decl.types.length j) ++
          (decl.recFieldsOf c).mapIdx (fun r entry =>
            (decl.ihBase c.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN r
              0))[k]'hk =
          (decl.ihBase c.fields.length (decl.recFieldsOf c)[t].1 (decl.recFieldsOf c)[t].2.1
            (decl.recFieldsOf c)[t].2.2.1 (decl.recFieldsOf c)[t].2.2.2).liftN t 0 := by
        rw [List.getElem_append_right (by simp; omega), List.getElem_mapIdx]
        simp only [List.length_mapIdx]; rfl
      rw [hgetK, hspF1, hspF2, List.reverse_append, List.reverse_append]
      have hs1 := evalExpr_liftN H M_ctors v_rec
        (decl.ihBase c.fields.length (decl.recFieldsOf c)[t].1 (decl.recFieldsOf c)[t].2.1
          (decl.recFieldsOf c)[t].2.2.1 (decl.recFieldsOf c)[t].2.2.2)
        [] ih1.reverse (fs1.reverse ++ ms1.reverse ++ ps1.reverse)
      have hs2 := evalExpr_liftN H M_ctors v_rec
        (decl.ihBase c.fields.length (decl.recFieldsOf c)[t].1 (decl.recFieldsOf c)[t].2.1
          (decl.recFieldsOf c)[t].2.2.1 (decl.recFieldsOf c)[t].2.2.2)
        [] ih2.reverse (fs2.reverse ++ ms2.reverse ++ ps2.reverse)
      rw [List.nil_append, List.nil_append, List.length_nil, List.length_reverse, hih1Len] at hs1
      rw [List.nil_append, List.nil_append, List.length_nil, List.length_reverse, hih2Len] at hs2
      have hst1 : ih1.reverse ++ fs1.reverse ++ (ms1.reverse ++ ps1.reverse) =
          ih1.reverse ++ (fs1.reverse ++ ms1.reverse ++ ps1.reverse) := by
            simp only [List.append_assoc]
      have hst2 : ih2.reverse ++ fs2.reverse ++ (ms2.reverse ++ ps2.reverse) =
          ih2.reverse ++ (fs2.reverse ++ ms2.reverse ++ ps2.reverse) := by
            simp only [List.append_assoc]
      rw [hst1, hst2, hs1, hs2,
        evalExpr_ihBase huses hwfb.wf hlen hd hci ht hfs.length_left hmsLen1,
        evalExpr_ihBase huses hwfb.wf hlen hd hci ht hfs.length_right hmsLen2]
      obtain ⟨hDom12, hRecStep⟩ :=
        recField_recArgs_sound hcl huses hM hsub hwfb hlenInd hok hd hci ht hpsM hfs
      obtain ⟨_, _, hparse⟩ := recFieldsOf_spec decl c t ht
      obtain ⟨hjLt, _, _, _, _⟩ := parseRecField_spec hparse
      have hgetDJ : decl.types.getD (decl.recFieldsOf c)[t].2.2.1 ⟨.anonymous, [], []⟩ =
          decl.types[(decl.recFieldsOf c)[t].2.2.1] := by
        rw [List.getD, List.getElem?_eq_getElem hjLt, Option.getD_some]
      apply curriedPi_congr_and_isSetoid2
      · intro as1 as2 has
        obtain ⟨_, _, hIdx1, hIdx2, hAppEq⟩ := hRecStep as1 as2 has
        rw [hgetDJ] at hIdx1 hIdx2
        have hIdx12 := teleRel_trans hIdx1 hIdx2.symm
        have htk1 : ((as1.reverse ++ ((fs1.take (decl.recFieldsOf c)[t].1).reverse ++
          ps1.reverse)).take
            (decl.recFieldsOf c)[t].2.1.length).reverse = as1 := by
          rw [← has.length_left, take_reverse_append_len]
        have htk2 : ((as2.reverse ++ ((fs2.take (decl.recFieldsOf c)[t].1).reverse ++
          ps2.reverse)).take
            (decl.recFieldsOf c)[t].2.1.length).reverse = as2 := by
          rw [← has.length_right, take_reverse_append_len]
        have hMot := motiveTele_sEq huses hwfb.wf hlen hBelim hpsM hms' hjLt hIdx12 hAppEq
        dsimp only
        rw [htk1, htk2, ← List.append_assoc, ← List.append_assoc]
        exact ⟨hMot.1, hMot.2.2⟩
      · intro j hj as1 as2 has
        have h := hDom12 j hj as1 as2 has
        rw [← List.append_assoc, ← List.append_assoc]
        exact ⟨h.1, h.2.2⟩

/-- Setoid respectfulness for the prefix telescope `paramsRec ++ decl.motiveTele ++ decl.minorTele`
(reused by `rec_typing_ok`, `iotaDefEqs_ok`, AND `kDefEq_ok`!)! -/
theorem recPrefixTele_sound {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us_rec : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us_rec.length = decl.recUvars)
    (hok : okInd (usIndOfRec decl us_rec))
    (hBelim : InBound (elimUnivOfRec decl us_rec)) :
    let v_rec := fun i => us_rec.getD i 0
    let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
    let M_ctors := addCtorsInterp H M M_ind decl
    let tele := decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele
    ∀ (i : Nat) (hi : i < tele.length) (xs1 xs2 : List H.Val),
      TeleRel H M_ctors v_rec [] [] (tele.take i) xs1 xs2 →
      evalExpr H M_ctors v_rec xs1.reverse tele[i] = evalExpr H M_ctors v_rec xs2.reverse tele[i] ∧
      H.IsSetoid (evalExpr H M_ctors v_rec xs1.reverse tele[i]) := by
  intro v_rec M_ind M_ctors tele i hi xs1 xs2 hxs
  let us_ind := usIndOfRec decl us_rec
  let v_ind := fun i => us_ind.getD i 0
  have hlenInd : us_ind.length = decl.uvars := usIndOfRec_length decl hlen
  have hP_meta := decl_params_levelWF_and_indOnly huses hwfb.wf
  have hParamsNo := decl_params_hasIndOcc_false huses hwfb.wf
  have hPwf := (hwfb.ok_valid us_ind hlenInd hok).2.1
  have hcl1 : (decl.addIndTypes env).Closed :=
    VInductDecl.closed_addIndTypes hcl hwfb.wf.synth_closed
  have hMind : EnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env) M_ind :=
    envModel_addIndTypes_final hcl huses hM hwfb
  have hParamsM : ∀ {k : Nat} {ys1 ys2 : List H.Val},
      TeleRel H M_ctors v_rec [] [] ((decl.params.map decl.shiftRec).take k) ys1 ys2 →
      TeleRel H M v_ind [] [] (decl.params.take k) ys1 ys2 := by
    intro k ys1 ys2 h
    rw [← List.map_take] at h
    rw [teleRel_shiftRec hlen (fun e he => (hP_meta e (List.mem_of_mem_take he)).1)] at h
    exact teleRel_congr_M (fun e he ρ => by
      rw [evalExpr_addCtorsInterp_indOnly hwfb.wf v_ind ρ (hP_meta e (List.mem_of_mem_take he)).2,
        evalExpr_addIndTypesInterp_noOcc v_ind ρ (hParamsNo e (List.mem_of_mem_take he))]) h
  by_cases hi1 : i < decl.params.length
  · have htake : tele.take i = (decl.params.map decl.shiftRec).take i := by
      dsimp only [tele]
      rw [List.append_assoc, List.take_append_of_le_length (by simp; omega)]
    rw [htake] at hxs
    have hget : tele[i] = decl.shiftRec decl.params[i] := by
      dsimp only [tele]
      rw [List.getElem_append_left (by simp [VInductDecl.motiveTele]; omega),
        List.getElem_append_left (by simp; omega), List.getElem_map]
    rw [hget, evalExpr_shiftRec_eq hlen (hP_meta _ (List.getElem_mem hi1)).1,
      evalExpr_shiftRec_eq hlen (hP_meta _ (List.getElem_mem hi1)).1,
      evalExpr_addCtorsInterp_indOnly hwfb.wf v_ind _ (hP_meta _ (List.getElem_mem hi1)).2,
      evalExpr_addCtorsInterp_indOnly hwfb.wf v_ind _ (hP_meta _ (List.getElem_mem hi1)).2,
      evalExpr_addIndTypesInterp_noOcc v_ind _ (hParamsNo _ (List.getElem_mem hi1)),
      evalExpr_addIndTypesInterp_noOcc v_ind _ (hParamsNo _ (List.getElem_mem hi1))]
    have hsd := hPwf.sound hcl hM i hi1 .nil (hParamsM hxs)
    rw [List.append_nil, List.append_nil] at hsd; exact hsd
  · by_cases hi2 : i < decl.params.length + decl.types.length
    · let d := i - decl.params.length
      have hd : d < decl.types.length := by omega
      have htake : tele.take i = decl.params.map decl.shiftRec ++ decl.motiveTele.take d := by
        dsimp only [tele]
        rw [List.append_assoc, List.take_append, List.length_map,
          List.take_of_length_le (by simp; omega),
          List.take_append_of_le_length (by simp [VInductDecl.motiveTele]; omega)]
      rw [htake] at hxs
      obtain ⟨ps1, ps2, ms1, ms2, hsp1, hsp2, hpsRec, hmsPre⟩ := hxs.split_append
      have hpsM : TeleRel H M v_ind [] [] decl.params ps1 ps2 := by
        have h := hParamsM (k := decl.params.length) (ys1 := ps1) (ys2 := ps2)
        rw [List.take_of_length_le (by simp)] at h
        have h' := h hpsRec; rwa [List.take_length] at h'
      have hget : tele[i] = (decl.motiveBase decl.types[d]).liftN d 0 := by
        dsimp only [tele]
        rw [List.getElem_append_left (by simp [VInductDecl.motiveTele]; omega),
          List.getElem_append_right (by simp; omega)]
        simp only [VInductDecl.motiveTele, List.getElem_mapIdx, List.length_map]; rfl
      have hms1Len : ms1.length = d := by
        rw [hmsPre.length_left, List.length_take]; simp [VInductDecl.motiveTele]; omega
      have hms2Len : ms2.length = d := by
        rw [hmsPre.length_right, List.length_take]; simp [VInductDecl.motiveTele]; omega
      rw [hget, hsp1, hsp2, List.reverse_append, List.reverse_append]
      have hs1 := evalExpr_liftN H M_ctors v_rec (decl.motiveBase decl.types[d]) [] ms1.reverse
        ps1.reverse
      have hs2 := evalExpr_liftN H M_ctors v_rec (decl.motiveBase decl.types[d]) [] ms2.reverse
        ps2.reverse
      rw [List.nil_append, List.nil_append, List.length_nil, List.length_reverse, hms1Len] at hs1
      rw [List.nil_append, List.nil_append, List.length_nil, List.length_reverse, hms2Len] at hs2
      rw [hs1, hs2, evalExpr_motiveBase huses hwfb.wf hlen hBelim hd ps1.reverse,
        evalExpr_motiveBase huses hwfb.wf hlen hBelim hd ps2.reverse]
      have hIwfD := (hwfb.ok_valid us_ind hlenInd hok).2.2.1 decl.types[d] (List.getElem_mem hd)
      have hpsCtx : CtxRel H M v_ind decl.params.reverse ps1.reverse ps2.reverse := by
        have h0 := hpsM.toCtxRel .nil; rw [List.append_nil, List.append_nil, List.append_nil] at h0;
          exact h0
      apply curriedPi_congr_and_isSetoid2
      · intro is1 is2 his
        have hIndEval : ∀ (psX isX : List H.Val),
            TeleRel H M v_ind [] [] decl.params psX psX →
            TeleRel H M v_ind psX.reverse psX.reverse decl.types[d].indices isX isX →
            evalExpr H M_ind v_ind (isX.reverse ++ psX.reverse)
              (VExpr.apps (.const decl.types[d].name decl.indLvls)
                (VExpr.bvars decl.numParams decl.types[d].indices.length ++
                  VExpr.bvars decl.types[d].indices.length 0)) =
              indFamilyX H M decl d us_ind psX.reverse isX.reverse := fun psX isX hpX hiX => by
          rw [evalExpr_apps_foldApps, evalExpr_const_indLvls H M_ind decl hlenInd]
          have hfindD := findIndIdx_getElem hwfb.wf hd
          have hHead : M_ind.val decl.types[d].name us_ind =
              curriedLam H M v_ind [] (decl.params ++ decl.types[d].indices) (fun fullRev =>
                indFamilyX H M decl d us_ind (fullRev.drop decl.types[d].indices.length)
                  (fullRev.take decl.types[d].indices.length)) := by
            dsimp only [M_ind, addIndTypesInterp]; rw [hfindD]; dsimp only
            rw [List.getElem?_eq_getElem hd]
          rw [hHead, List.map_append]
          have htotLen : (isX.reverse ++ psX.reverse).length =
              decl.types[d].indices.length + decl.numParams := by
            rw [List.length_append, List.length_reverse, List.length_reverse, hiX.length_left,
              hpX.length_left]; rfl
          have hbP : (VExpr.bvars decl.numParams decl.types[d].indices.length).map
              (evalExpr H M_ind v_ind (isX.reverse ++ psX.reverse)) = psX := by
            rw [evalExpr_bvars H M_ind v_ind _ _ _ (by omega),
              List.drop_left' (by rw [List.length_reverse, hiX.length_left]),
              List.take_of_length_le
                (by rw [List.length_reverse, hpX.length_left]; exact Nat.le_refl _),
              List.reverse_reverse]
          have hbJ : (VExpr.bvars decl.types[d].indices.length 0).map
              (evalExpr H M_ind v_ind (isX.reverse ++ psX.reverse)) = isX := by
            rw [evalExpr_bvars H M_ind v_ind _ _ _ (by omega), List.drop_zero,
              List.take_left' (by rw [List.length_reverse, hiX.length_left]), List.reverse_reverse]
          rw [hbP, hbJ]
          have hComb := hpX.append (by rw [List.append_nil]; exact hiX)
          rw [foldApps_curriedLam H M v_ind hComb, List.append_nil, List.reverse_append,
            List.drop_left' (by rw [List.length_reverse, hiX.length_left]),
            List.take_left' (by rw [List.length_reverse, hiX.length_left])]
        rw [hIndEval ps1 is1 hpsM.refl_left his.refl_left,
          hIndEval ps2 is2 hpsM.symm.refl_left his.symm.refl_left]
        obtain ⟨hIndEq, hIndS⟩ :=
          indFamilyX_eq_and_isSetoid hcl huses hM hwfb hlenInd hok hd hpsM his
        exact ⟨H.sPi_congr hIndEq (fun _ _ => rfl),
          H.isSetoid_sPi_of_resp ⟨hIndS, fun _ _ => H.isSetoid_USetoid _ hBelim, fun _ _ _ => rfl⟩⟩
      · exact fun k hk ys1 ys2 hys => hIwfD.sound hcl hM k hk hpsCtx hys
    · -- Segment 3: `minorTele[mi]` where `mi = i - (decl.params.length + decl.types.length)`!
      let mi := i - (decl.params.length + decl.types.length)
      have hmi : mi < decl.allCtors.length := by
        dsimp only [tele] at hi
        simp only [List.length_append, List.length_map, VInductDecl.motiveTele,
          VInductDecl.minorTele, List.length_mapIdx] at hi
        omega
      obtain ⟨d, hd, ci, hci, hallAt⟩ := allCtors_getElem_spec decl hmi
      let c := decl.types[d].ctors[ci]
      have htake : tele.take i =
          (decl.params.map decl.shiftRec ++ decl.motiveTele) ++ decl.minorTele.take mi := by
        dsimp only [tele]
        rw [List.take_append, List.length_append, List.length_map,
          show decl.motiveTele.length = decl.types.length by simp [VInductDecl.motiveTele],
          List.take_of_length_le (by simp [VInductDecl.motiveTele]; omega)]
      rw [htake] at hxs
      obtain ⟨pm1, pm2, mn1, mn2, hsp1, hsp2, hpm, hmnPre⟩ := hxs.split_append
      obtain ⟨ps1, ps2, ms1, ms2, hsp1', hsp2', hpsRec, hms⟩ := hpm.split_append
      have hpsM : TeleRel H M v_ind [] [] decl.params ps1 ps2 := by
        have h := hParamsM (k := decl.params.length) (ys1 := ps1) (ys2 := ps2)
        rw [List.take_of_length_le (by simp)] at h
        have h' := h hpsRec; rwa [List.take_length] at h'
      have hms' : TeleRel H M_ctors v_rec ps1.reverse ps2.reverse decl.motiveTele ms1 ms2 := by
        rw [List.append_nil, List.append_nil] at hms; exact hms
      have hmsLen1 : ms1.length = decl.types.length := by
        simpa [VInductDecl.motiveTele] using hms'.length_left
      have hmsLen2 : ms2.length = decl.types.length := by
        simpa [VInductDecl.motiveTele] using hms'.length_right
      have hmn1Len : mn1.length = mi := by
        rw [hmnPre.length_left, List.length_take]; simp [VInductDecl.minorTele]; omega
      have hmn2Len : mn2.length = mi := by
        rw [hmnPre.length_right, List.length_take]; simp [VInductDecl.minorTele]; omega
      have hget : tele[i] = (decl.minorBase d c).liftN mi 0 := by
        dsimp only [tele]
        rw [List.getElem_append_right (by simp [VInductDecl.motiveTele]; omega)]
        have hidx : i - (decl.params.map decl.shiftRec ++ decl.motiveTele).length = mi := by
          simp [VInductDecl.motiveTele, mi]
        simp only [VInductDecl.minorTele, List.getElem_mapIdx, hidx, hallAt]; rfl
      rw [hget, hsp1, hsp2, hsp1', hsp2', List.reverse_append, List.reverse_append,
        List.reverse_append, List.reverse_append]
      have hs1 := evalExpr_liftN H M_ctors v_rec (decl.minorBase d c) [] mn1.reverse (ms1.reverse ++
        ps1.reverse)
      have hs2 := evalExpr_liftN H M_ctors v_rec (decl.minorBase d c) [] mn2.reverse (ms2.reverse ++
        ps2.reverse)
      rw [List.nil_append, List.nil_append, List.length_nil, List.length_reverse, hmn1Len] at hs1
      rw [List.nil_append, List.nil_append, List.length_nil, List.length_reverse, hmn2Len] at hs2
      rw [hs1, hs2]
      exact minorBase_eval_eq_and_isSetoid hcl huses hM hsub hwfb hlen hok hBelim hd hci hpsM hms'

/-- Helper for `rec_typing_ok`: evaluates the major-premise type `I_d params idxs` in the
recursor telescope. -/
private theorem rec_typing_ok_major_eval {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {env : VEnv} {M : ConstInterp H} {decl : VInductDecl} {us_rec : List Nat}
    (hwf : decl.WF env) (hlen : us_rec.length = decl.recUvars)
    {d : Nat} (hd : d < decl.types.length)
    {psX msX mnsX isX : List H.Val}
    (hpX : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0) [] [] decl.params psX psX)
    (hmX : msX.length = decl.types.length) (hnX : mnsX.length = decl.allCtors.length)
    (hiX : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0) psX.reverse psX.reverse
      decl.types[d].indices isX isX) :
    let us_ind := usIndOfRec decl us_rec
    let v_rec := fun i => us_rec.getD i 0
    let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
    let M_ctors := addCtorsInterp H M M_ind decl
    let it := decl.types[d]
    let P := decl.numParams
    let M_len := decl.types.length
    let N := decl.allCtors.length
    let J := it.indices.length
    let majorTy := VExpr.apps (.const it.name decl.indLvlsInRec)
      (VExpr.bvars P (J + M_len + N) ++ VExpr.bvars J 0)
    evalExpr H M_ctors v_rec (isX.reverse ++ (mnsX.reverse ++ msX.reverse ++ psX.reverse)) majorTy =
      indFamilyX H M decl d us_ind psX.reverse isX.reverse := by
  intro us_ind v_rec M_ind M_ctors it P M_len N J majorTy
  let v_ind := fun i => us_ind.getD i 0
  have hNotCtorD : it.name ∉ decl.types.flatMap (fun x => x.ctors.map VInductCtor.name) := by
    have hnd := hwf.names_nodup
    simp only [VInductDecl.allDeclaredNames, List.nodup_append] at hnd
    exact fun hc => hnd.1.2.2 it.name (List.mem_map.mpr ⟨it, List.getElem_mem hd, rfl⟩)
      it.name hc rfl
  rw [evalExpr_apps_foldApps, evalExpr_const_indLvlsInRec hlen, addCtorsInterp_not_ctor hNotCtorD,
    List.map_append]
  have hfindD := findIndIdx_getElem hwf hd
  have hHead : M_ind.val it.name us_ind =
      curriedLam H M v_ind [] (decl.params ++ it.indices) (fun fullRev =>
        indFamilyX H M decl d us_ind (fullRev.drop J) (fullRev.take J)) := by
    dsimp only [M_ind, addIndTypesInterp]; rw [hfindD]; dsimp only
    rw [List.getElem?_eq_getElem hd]
  rw [hHead]
  have htotLen : (isX.reverse ++ (mnsX.reverse ++ msX.reverse ++ psX.reverse)).length =
      (J + M_len + N) + P := by
    simp only [List.length_append, List.length_reverse, hiX.length_left, hnX, hmX,
      hpX.length_left, J, M_len, N, P, it, VInductDecl.numParams]
    omega
  have hbP : (VExpr.bvars P (J + M_len + N)).map
      (evalExpr H M_ctors v_rec (isX.reverse ++ (mnsX.reverse ++ msX.reverse ++ psX.reverse))) =
        psX := by
    rw [evalExpr_bvars H M_ctors v_rec _ _ _ (by omega)]
    have hst : isX.reverse ++ (mnsX.reverse ++ msX.reverse ++ psX.reverse) =
        (isX.reverse ++ mnsX.reverse ++ msX.reverse) ++ psX.reverse := by
      simp only [List.append_assoc]
    rw [hst, List.drop_left' (by
        simp only [List.length_append, List.length_reverse, hiX.length_left, hnX, hmX,
          J, M_len, N, it]; omega),
      List.take_of_length_le (by rw [List.length_reverse, hpX.length_left]; exact Nat.le_refl _),
      List.reverse_reverse]
  have hbJ : (VExpr.bvars J 0).map
      (evalExpr H M_ctors v_rec (isX.reverse ++ (mnsX.reverse ++ msX.reverse ++ psX.reverse))) =
        isX := by
    rw [evalExpr_bvars H M_ctors v_rec _ _ _ (by omega), List.drop_zero,
      List.take_left' (by rw [List.length_reverse, hiX.length_left]), List.reverse_reverse]
  rw [hbP, hbJ]
  have hComb := hpX.append (by rw [List.append_nil]; exact hiX)
  rw [foldApps_curriedLam H M v_ind hComb, List.append_nil, List.reverse_append,
    List.drop_left' (by rw [List.length_reverse, hiX.length_left]),
    List.take_left' (by rw [List.length_reverse, hiX.length_left])]

/-- Helper for `rec_typing_ok`: body equivalence step for both `level = 0` and `level ≥ 1`. -/
private theorem rec_typing_ok_eval_step {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us_rec : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us_rec.length = decl.recUvars)
    (hok : okInd (usIndOfRec decl us_rec))
    (hBelim : InBound (elimUnivOfRec decl us_rec))
    {d : Nat} (hd : d < decl.types.length)
    {ps1 ps2 ms1 ms2 mns1 mns2 is1 is2 : List H.Val} {w1 w2 : H.Val}
    (hpsM : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0) [] [] decl.params ps1 ps2)
    (hms : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) ps1.reverse ps2.reverse decl.motiveTele ms1 ms2)
    (hmns : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) (ms1.reverse ++ ps1.reverse) (ms2.reverse ++ ps2.reverse)
      decl.minorTele mns1 mns2)
    (hisM : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0) ps1.reverse ps2.reverse
      decl.types[d].indices is1 is2)
    (hw : H.sEq (indFamilyX H M decl d (usIndOfRec decl us_rec) ps1.reverse is1.reverse) w1 w2) :
    let us_ind := usIndOfRec decl us_rec
    let v_ind := fun i => us_ind.getD i 0
    let it := decl.types[d]
    let psCan1 := canonTele H M v_ind [] decl.params ps1
    let psCan2 := canonTele H M v_ind [] decl.params ps2
    let isCan1 := canonTele H M v_ind ps1.reverse it.indices is1
    let isCan2 := canonTele H M v_ind ps2.reverse it.indices is2
    H.sEq (foldApps H (ms1.getD d H.empty) (is1 ++ [w1]))
      (if decl.level.eval v_ind = 0 then
        if decl.largeElim then
          @dite _ (Nonempty (PropNode H M decl v_ind psCan1.reverse d isCan1))
            (Classical.propDecidable _)
            (fun h => recPropNode H M decl v_ind psCan1.reverse mns1 (Classical.choice h))
            (fun _ => H.empty)
        else H.empty
       else
        @dite _ (ValidNode H M decl v_ind psCan1.reverse w1 d isCan1)
          (Classical.propDecidable _)
          (fun h => recValidNode H M decl v_ind psCan1.reverse mns1 w1 h.acc)
          (fun _ => H.empty))
      (if decl.level.eval v_ind = 0 then
        if decl.largeElim then
          @dite _ (Nonempty (PropNode H M decl v_ind psCan2.reverse d isCan2))
            (Classical.propDecidable _)
            (fun h => recPropNode H M decl v_ind psCan2.reverse mns2 (Classical.choice h))
            (fun _ => H.empty)
        else H.empty
       else
        @dite _ (ValidNode H M decl v_ind psCan2.reverse w2 d isCan2)
          (Classical.propDecidable _)
          (fun h => recValidNode H M decl v_ind psCan2.reverse mns2 w2 h.acc)
          (fun _ => H.empty)) := by
  intro us_ind v_ind it psCan1 psCan2 isCan1 isCan2
  have hpsCanEq : psCan1 = psCan2 := canonTele_eq_of_teleRel hpsM
  have hisCanEq : isCan1 = isCan2 := canonTele_eq_of_teleRel hisM
  rw [← hpsCanEq, ← hisCanEq]
  by_cases hlev0 : decl.level.eval v_ind = 0
  · rw [ite_eq_left hlev0, ite_eq_left hlev0]
    have hpn : Nonempty (PropNode H M decl v_ind psCan1.reverse d isCan1) ∧ w1 = H.empty := by
      dsimp only [indFamilyX] at hw
      have h0 : decl.level.eval (fun i => us_ind.getD i 0) = 0 := hlev0
      rw [ite_eq_left h0, List.reverse_reverse, List.reverse_reverse] at hw
      have hgetD : decl.types.getD d ⟨.anonymous, [], []⟩ = it := by
        rw [List.getD, List.getElem?_eq_getElem hd, Option.getD_some]
      rw [hgetD] at hw
      by_cases hne : Nonempty (PropNode H M decl v_ind psCan1.reverse d isCan1)
      · rw [propOfPred_pos H hne, SemHierarchy.propTrue, H.sEq_sDisc, H.mem_singleton] at hw
        exact ⟨hne, hw.1⟩
      · rw [propOfPred_neg H hne, SemHierarchy.propFalse, H.sEq_sDisc] at hw
        exact False.elim (H.not_mem_empty _ hw.1)
    rw [hpn.2]
    cases hle : decl.largeElim with
    | true =>
      simp only [↓reduceIte]
      rw [dite_eq_left hpn.1, dite_eq_left hpn.1]
      exact recPropNode_sEq hcl huses hM hsub hwfb hlen hok hBelim hlev0 hpsM hms hmns
        (Classical.choice hpn.1) hisM rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [propNode_smallElim_true hcl huses hM hsub hwfb hlen hok hlev0 hle hpsM hms hmns
        (Classical.choice hpn.1) hisM rfl]
      exact H.isSetoid_propTrue.sEq_refl (by
        rw [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton])
  · rw [ite_eq_right hlev0, ite_eq_right hlev0]
    obtain ⟨lev, hlevEq⟩ := Nat.exists_eq_succ_of_ne_zero hlev0
    have hvalW : ValidNode H M decl v_ind psCan1.reverse w1 d isCan1 ∧ w1 = w2 := by
      dsimp only [indFamilyX] at hw
      have h0 : ¬ decl.level.eval (fun i => us_ind.getD i 0) = 0 := hlev0
      rw [ite_eq_right h0, List.reverse_reverse, List.reverse_reverse, H.sEq_sDisc,
        H.mem_sep] at hw
      have hgetD : decl.types.getD d ⟨.anonymous, [], []⟩ = it := by
        rw [List.getD, List.getElem?_eq_getElem hd, Option.getD_some]
      rw [hgetD] at hw
      exact ⟨hw.1.2, hw.2⟩
    rw [← hvalW.2, dite_eq_left hvalW.1, dite_eq_left hvalW.1]
    exact recValidNode_sEq hcl huses hM hsub hwfb hlen hok hBelim hlevEq hpsM hms hmns
      hvalW.1 hisM rfl

/-- Every synthesized recursor `I_d.rec` satisfies its semantic type `decl.recTypeExpr d it`! -/
theorem rec_typing_ok {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us_rec : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us_rec.length = decl.recUvars)
    (hok : okInd (usIndOfRec decl us_rec))
    (hBelim : InBound (elimUnivOfRec decl us_rec))
    {d : Nat} (hd : d < decl.types.length) :
    let v_rec := fun i => us_rec.getD i 0
    let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
    let M_ctors := addCtorsInterp H M M_ind decl
    let ty := evalExpr H M_ctors v_rec [] (decl.recTypeExpr d decl.types[d])
    H.IsSetoid ty ∧
    H.mem ((addInductInterp H M decl).val decl.types[d].name.mkRec us_rec) (H.car ty) := by
  intro v_rec M_ind M_ctors ty
  let us_ind := usIndOfRec decl us_rec
  let v_ind := fun i => us_ind.getD i 0
  have hlenInd : us_ind.length = decl.uvars := usIndOfRec_length decl hlen
  let it := decl.types[d]
  let P := decl.numParams
  let M_len := decl.types.length
  let N := decl.allCtors.length
  let J := it.indices.length
  let paramsRec := decl.params.map decl.shiftRec
  let motives := decl.motiveTele
  let minors := decl.minorTele
  let shiftedIdxs := it.indices.mapIdx (fun j idx => (decl.shiftRec idx).liftN (M_len + N) j)
  let majorTy := VExpr.apps (.const it.name decl.indLvlsInRec)
    (VExpr.bvars P (J + M_len + N) ++ VExpr.bvars J 0)
  let fullTele := paramsRec ++ motives ++ minors ++ shiftedIdxs ++ [majorTy]
  have hP_meta := decl_params_levelWF_and_indOnly huses hwfb.wf
  have hI_meta := decl_indices_levelWF_and_indOnly huses hwfb.wf hd
  have hParamsNo := decl_params_hasIndOcc_false huses hwfb.wf
  have hItDNo := decl_indices_hasIndOcc_false huses hwfb.wf it (List.getElem_mem hd)
  have hPwf := (hwfb.ok_valid us_ind hlenInd hok).2.1
  have hIwfD := (hwfb.ok_valid us_ind hlenInd hok).2.2.1 it (List.getElem_mem hd)
  have hNotCtorD : it.name ∉ decl.types.flatMap (fun x => x.ctors.map VInductCtor.name) := by
    intro hm
    have hnd := hwfb.wf.names_nodup
    simp only [VInductDecl.allDeclaredNames, List.nodup_append] at hnd
    exact hnd.1.2.2 _ (List.mem_map.mpr ⟨it, List.getElem_mem hd, rfl⟩) _ hm rfl
  -- Helper: evaluate `majorTy` and `shiftedIdxs` on any split `(ps, ms, mns, idxs)`!
  have hSplitPrefix : ∀ {xs1 xs2 : List H.Val},
      TeleRel H M_ctors v_rec [] [] (paramsRec ++ motives ++ minors) xs1 xs2 →
      ∃ ps1 ps2 ms1 ms2 mns1 mns2,
        xs1 = ps1 ++ ms1 ++ mns1 ∧ xs2 = ps2 ++ ms2 ++ mns2 ∧
        TeleRel H M v_ind [] [] decl.params ps1 ps2 ∧
        TeleRel H M_ctors v_rec ps1.reverse ps2.reverse motives ms1 ms2 ∧
        TeleRel H M_ctors v_rec (ms1.reverse ++ ps1.reverse) (ms2.reverse ++
          ps2.reverse) minors mns1 mns2 := by
    intro xs1 xs2 h
    obtain ⟨pm1, pm2, mn1, mn2, h1, h2, hpm, hmn⟩ := h.split_append
    obtain ⟨ps1, ps2, ms1, ms2, h1', h2', hps, hms⟩ := hpm.split_append
    rw [List.append_nil, List.append_nil] at hms
    rw [h1', h2', List.reverse_append, List.reverse_append, List.append_nil, List.append_nil] at hmn
    have hpsM : TeleRel H M v_ind [] [] decl.params ps1 ps2 := by
      rw [teleRel_shiftRec hlen (fun e he => (hP_meta e he).1)] at hps
      exact teleRel_congr_M (fun e he ρ => by
        rw [evalExpr_addCtorsInterp_indOnly hwfb.wf v_ind ρ (hP_meta e he).2,
          evalExpr_addIndTypesInterp_noOcc v_ind ρ (hParamsNo e he)]) hps
    exact ⟨ps1, ps2, ms1, ms2, mn1, mn2, by simp [h1, h1'], by simp [h2, h2'], hpsM, hms, hmn⟩
  have hShiftIdxs : ∀ {ps1 ps2 ms1 ms2 mns1 mns2 : List H.Val} {k : Nat} {ys1 ys2 : List H.Val},
      ms1.length = M_len → ms2.length = M_len → mns1.length = N → mns2.length = N →
      TeleRel H M_ctors v_rec (mns1.reverse ++ ms1.reverse ++ ps1.reverse)
        (mns2.reverse ++ ms2.reverse ++ ps2.reverse) (shiftedIdxs.take k) ys1 ys2 →
      TeleRel H M v_ind ps1.reverse ps2.reverse (it.indices.take k) ys1 ys2 := by
    intro ps1 ps2 ms1 ms2 mns1 mns2 k ys1 ys2 hm1 hm2 hn1 hn2 h
    have hmapEq : shiftedIdxs.take k =
        ((it.indices.take k).map decl.shiftRec).mapIdx fun j idx =>
          idx.liftN (mns1.reverse ++ ms1.reverse).length (([] : List H.Val).length + j) := by
      apply List.ext_getElem (by simp [shiftedIdxs])
      intro j hj1 hj2
      simp only [shiftedIdxs, List.getElem_take, List.getElem_mapIdx, List.getElem_map,
        List.length_nil, List.length_append, List.length_reverse, hm1, hn1, Nat.add_comm]
      rw [Nat.add_zero]
    rw [hmapEq] at h
    have h1 := (teleRel_mapIdx_liftN_iff (H := H) (M := M_ctors) (v := v_rec)
      (tele := (it.indices.take k).map decl.shiftRec)
      (ρ1a := []) (ρ1mid := mns1.reverse ++ ms1.reverse) (ρ1b := ps1.reverse)
      (ρ2a := []) (ρ2mid := mns2.reverse ++ ms2.reverse) (ρ2b := ps2.reverse)
      rfl (by simp [hm1, hm2, hn1, hn2])).mp
        (by simpa only [List.nil_append, List.append_assoc] using h)
    rw [List.nil_append, List.nil_append,
      teleRel_shiftRec hlen (fun e he => (hI_meta e (List.mem_of_mem_take he)).1)] at h1
    exact teleRel_congr_M (fun e he ρ => by
      rw [evalExpr_addCtorsInterp_indOnly hwfb.wf v_ind ρ (hI_meta e (List.mem_of_mem_take he)).2,
        evalExpr_addIndTypesInterp_noOcc v_ind ρ (hItDNo e (List.mem_of_mem_take he))]) h1
  have hMajorEval : ∀ {psX msX mnsX isX : List H.Val},
      TeleRel H M v_ind [] [] decl.params psX psX →
      msX.length = M_len → mnsX.length = N →
      TeleRel H M v_ind psX.reverse psX.reverse it.indices isX isX →
      evalExpr H M_ctors v_rec (isX.reverse ++ (mnsX.reverse ++ msX.reverse ++
        psX.reverse)) majorTy =
        indFamilyX H M decl d us_ind psX.reverse isX.reverse :=
    fun hpX hmX hnX hiX => rec_typing_ok_major_eval hwfb.wf hlen hd hpX hmX hnX hiX
  -- Rewrite `addInductInterp.val it.name.mkRec us_rec` and `ty`!
  have hRecVal : (addInductInterp H M decl).val it.name.mkRec us_rec =
      curriedLam H M_ctors v_rec [] fullTele fun fullRev =>
        let major := fullRev.getD 0 H.empty
        let idxsRev := (fullRev.drop 1).take J
        let mns := ((fullRev.drop (1 + J)).take N).reverse
        let psRev := fullRev.drop (1 + J + N + M_len)
        let psCanon := canonTele H M v_ind [] decl.params psRev.reverse
        let idxsCanon := canonTele H M v_ind psRev it.indices idxsRev.reverse
        if decl.level.eval v_ind = 0 then
          if decl.largeElim then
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
    dsimp only [addInductInterp]
    rw [findRecIdx_getElem hwfb.wf hd]; dsimp only
    rw [List.getElem?_eq_getElem hd]
  have hTyEq : ty = curriedPi H M_ctors v_rec [] fullTele fun fullRev =>
      evalExpr H M_ctors v_rec fullRev
        (VExpr.apps (.bvar (1 + J + N + (M_len - 1 - d))) (VExpr.bvars J 1 ++ [.bvar 0])) := by
    dsimp only [ty, VInductDecl.recTypeExpr]
    exact evalExpr_foralls H M_ctors v_rec fullTele _ []
  rw [hTyEq, hRecVal]
  have hLam := curriedLam_sEq_curriedPi (H := H) (M := M_ctors) (v := v_rec) (ρ1 := []) (ρ2 := [])
    (tele := fullTele)
    (ty := fun fullRev => evalExpr H M_ctors v_rec fullRev
      (VExpr.apps (.bvar (1 + J + N + (M_len - 1 - d))) (VExpr.bvars J 1 ++ [.bvar 0])))
    (body1 := fun fullRev =>
      let major := fullRev.getD 0 H.empty
      let idxsRev := (fullRev.drop 1).take J
      let mns := ((fullRev.drop (1 + J)).take N).reverse
      let psRev := fullRev.drop (1 + J + N + M_len)
      let psCanon := canonTele H M v_ind [] decl.params psRev.reverse
      let idxsCanon := canonTele H M v_ind psRev it.indices idxsRev.reverse
      if decl.level.eval v_ind = 0 then
        if decl.largeElim then
          @dite _ (Nonempty (PropNode H M decl v_ind psCanon.reverse d idxsCanon))
            (Classical.propDecidable _)
            (fun h => recPropNode H M decl v_ind psCanon.reverse mns (Classical.choice h))
            (fun _ => H.empty)
        else H.empty
      else
        @dite _ (ValidNode H M decl v_ind psCanon.reverse major d idxsCanon)
          (Classical.propDecidable _)
          (fun h => recValidNode H M decl v_ind psCanon.reverse mns major h.acc)
          (fun _ => H.empty))
    (body2 := fun fullRev =>
      let major := fullRev.getD 0 H.empty
      let idxsRev := (fullRev.drop 1).take J
      let mns := ((fullRev.drop (1 + J)).take N).reverse
      let psRev := fullRev.drop (1 + J + N + M_len)
      let psCanon := canonTele H M v_ind [] decl.params psRev.reverse
      let idxsCanon := canonTele H M v_ind psRev it.indices idxsRev.reverse
      if decl.level.eval v_ind = 0 then
        if decl.largeElim then
          @dite _ (Nonempty (PropNode H M decl v_ind psCanon.reverse d idxsCanon))
            (Classical.propDecidable _)
            (fun h => recPropNode H M decl v_ind psCanon.reverse mns (Classical.choice h))
            (fun _ => H.empty)
        else H.empty
      else
        @dite _ (ValidNode H M decl v_ind psCanon.reverse major d idxsCanon)
          (Classical.propDecidable _)
          (fun h => recValidNode H M decl v_ind psCanon.reverse mns major h.acc)
          (fun _ => H.empty))
    (fun xs1 xs2 hxs => by
      obtain ⟨pre1, pre2, mj1, mj2, hsp1, hsp2, hpre, hmj⟩ := hxs.split_append
      obtain ⟨pmn1, pmn2, is1, is2, hsp1', hsp2', hpmn, hisSh⟩ := hpre.split_append
      obtain ⟨ps1, ps2, ms1, ms2, mns1, mns2, hpmn1, hpmn2, hpsM, hms, hmns⟩ := hSplitPrefix hpmn
      have hm1Len : ms1.length = M_len := by
        rw [hms.length_left]; simp [motives, VInductDecl.motiveTele, M_len]
      have hm2Len : ms2.length = M_len := by
        rw [hms.length_right]; simp [motives, VInductDecl.motiveTele, M_len]
      have hn1Len : mns1.length = N := by
        rw [hmns.length_left]; simp [minors, VInductDecl.minorTele, N]
      have hn2Len : mns2.length = N := by
        rw [hmns.length_right]; simp [minors, VInductDecl.minorTele, N]
      rw [hpmn1, hpmn2, List.reverse_append, List.reverse_append, List.reverse_append,
        List.reverse_append, List.append_nil, List.append_nil] at hisSh
      have hisM : TeleRel H M v_ind ps1.reverse ps2.reverse it.indices is1 is2 := by
        have h := hShiftIdxs (k := J) hm1Len hm2Len hn1Len hn2Len
          (by rw [List.take_of_length_le
            (by simp [shiftedIdxs, J])]; simpa only [List.append_assoc] using hisSh)
        rwa [List.take_length] at h
      cases hmj with
      | @cons _ _ _ _ w1 w2 _ _ _ _ hw hnil =>
        cases hnil
        rw [hsp1', hpmn1, List.reverse_append, List.reverse_append, List.reverse_append,
          List.append_nil] at hw
        have hStack1 : is1.reverse ++ (mns1.reverse ++ ms1.reverse ++ ps1.reverse) =
            is1.reverse ++ (mns1.reverse ++ (ms1.reverse ++ ps1.reverse)) := by
              simp only [List.append_assoc]
        rw [← hStack1, hMajorEval hpsM.refl_left hm1Len hn1Len hisM.refl_left] at hw
        have hFull1 : xs1.reverse ++ [] = w1 :: is1.reverse ++ mns1.reverse ++ ms1.reverse ++
          ps1.reverse := by
          rw [hsp1, hsp1', hpmn1]
          simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.append_assoc, List.append_nil, List.cons_append]
        have hFull2 : xs2.reverse ++ [] = w2 :: is2.reverse ++ mns2.reverse ++ ms2.reverse ++
          ps2.reverse := by
          rw [hsp2, hsp2', hpmn2]
          simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.append_assoc, List.append_nil, List.cons_append]
        have hRetEval : ∀ (psX msX mnsX isX : List H.Val) (wX : H.Val),
            psX.length = P → msX.length = M_len → mnsX.length = N → isX.length = J →
            evalExpr H M_ctors v_rec (wX :: isX.reverse ++ mnsX.reverse ++ msX.reverse ++
              psX.reverse)
              (VExpr.apps (.bvar (1 + J + N + (M_len - 1 - d))) (VExpr.bvars J 1 ++ [.bvar 0])) =
              foldApps H (msX.getD d H.empty) (isX ++ [wX]) := by
          intro psX msX mnsX isX wX hpX hmX hnX hiX
          rw [evalExpr_apps_foldApps, List.map_append, List.map_singleton]
          have hmsD : evalExpr H M_ctors v_rec (wX :: isX.reverse ++ mnsX.reverse ++ msX.reverse ++
            psX.reverse)
              (.bvar (1 + J + N + (M_len - 1 - d))) = msX.getD d H.empty := by
            have hst : wX :: isX.reverse ++ mnsX.reverse ++ msX.reverse ++ psX.reverse =
                ([wX] ++ isX.reverse ++ mnsX.reverse) ++ msX.reverse ++ psX.reverse := by
              simp only [List.cons_append, List.nil_append, List.append_assoc]
            rw [hst]
            have hlt1 : 1 + J + N + (M_len - 1 - d) <
                (([wX] ++ isX.reverse ++ mnsX.reverse) ++ msX.reverse).length := by
              simp only [List.length_append, List.length_singleton, List.length_reverse, hiX, hnX,
                hmX]; omega
            simp only [evalExpr, List.getD, List.getElem?_append_left hlt1]
            rw [List.getElem?_append_right (by
              simp only [List.length_append, List.length_singleton, List.length_reverse, hiX, hnX];
                omega)]
            have hsub : 1 + J + N + (M_len - 1 - d) - ([wX] ++ isX.reverse ++ mnsX.reverse).length =
                M_len - 1 - d := by
              simp only [List.length_append, List.length_singleton, List.length_reverse, hiX, hnX];
                omega
            rw [hsub, List.getElem?_eq_getElem (by rw [List.length_reverse, hmX]; omega),
              List.getElem_reverse, List.getElem?_eq_getElem (by rw [hmX]; exact hd)]
            simp only [Option.getD_some]; congr 1; omega
          have hbJ : (VExpr.bvars J 1).map
              (evalExpr H M_ctors v_rec (wX :: isX.reverse ++ mnsX.reverse ++ msX.reverse ++
                psX.reverse)) = isX := by
            rw [evalExpr_bvars H M_ctors v_rec _ _ _ (by
              simp only [List.length_cons, List.length_append, List.length_reverse, hiX, hnX, hmX,
                hpX]; omega)]
            simp only [List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_assoc]
            rw [List.take_left' (by rw [List.length_reverse, hiX]), List.reverse_reverse]
          rw [hmsD, hbJ]; rfl
        rw [hFull1, hFull2,
          hRetEval ps1 ms1 mns1 is1 w1 hpsM.length_left hm1Len hn1Len hisM.length_left,
          hRetEval ps2 ms2 mns2 is2 w2 hpsM.length_right hm2Len hn2Len hisM.length_right]
        have hMot := motiveTele_sEq huses hwfb.wf hlen hBelim hpsM hms hd hisM hw
        refine ⟨hMot.1, hMot.2.2, ?_⟩
        have hExt : ∀ (psX msX mnsX isX : List H.Val) (wX : H.Val),
            msX.length = M_len → mnsX.length = N → isX.length = J →
            let fl := wX :: isX.reverse ++ mnsX.reverse ++ msX.reverse ++ psX.reverse
            fl.getD 0 H.empty = wX ∧
            ((fl.drop 1).take J).reverse = isX ∧
            ((fl.drop (1 + J)).take N).reverse = mnsX ∧
            fl.drop (1 + J + N + M_len) = psX.reverse := by
          intro psX msX mnsX isX wX hmX hnX hiX
          refine ⟨rfl, ?_, ?_, ?_⟩
          · simp only [List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_assoc]
            rw [List.take_left' (by rw [List.length_reverse, hiX]), List.reverse_reverse]
          · have hst : (wX :: isX.reverse ++ mnsX.reverse ++ msX.reverse ++ psX.reverse).drop (1 +
              J) =
                mnsX.reverse ++ msX.reverse ++ psX.reverse := by
              rw [Nat.add_comm 1 J]
              simp only [List.cons_append, List.drop_succ_cons]
              have h1 : isX.reverse ++ mnsX.reverse ++ msX.reverse ++ psX.reverse =
                  isX.reverse ++ (mnsX.reverse ++ msX.reverse ++ psX.reverse) := by
                    simp only [List.append_assoc]
              rw [h1, List.drop_left' (by rw [List.length_reverse, hiX])]
            rw [hst, List.append_assoc, List.take_left' (by rw [List.length_reverse, hnX]),
              List.reverse_reverse]
          · have hst : wX :: isX.reverse ++ mnsX.reverse ++ msX.reverse ++ psX.reverse =
                ([wX] ++ isX.reverse ++ mnsX.reverse ++ msX.reverse) ++ psX.reverse := by
              simp only [List.cons_append, List.nil_append, List.append_assoc]
            rw [hst, List.drop_left'
              (by
                simp only [List.length_append, List.length_singleton, List.length_reverse, hiX, hnX,
                  hmX])]
        obtain ⟨h1m, h1i, h1mn, h1p⟩ := hExt ps1 ms1 mns1 is1 w1 hm1Len hn1Len hisM.length_left
        obtain ⟨h2m, h2i, h2mn, h2p⟩ := hExt ps2 ms2 mns2 is2 w2 hm2Len hn2Len hisM.length_right
        dsimp only
        rw [h1m, h1i, h1mn, h1p, h2m, h2i, h2mn, h2p, List.reverse_reverse, List.reverse_reverse]
        exact rec_typing_ok_eval_step hcl huses hM hsub hwfb hlen hok hBelim hd
          hpsM hms hmns hisM hw)
    (fun i hi xs1 xs2 hxs => by
      let preTele := paramsRec ++ motives ++ minors
      have hPreEq : preTele = paramsRec ++ motives ++ minors := rfl
      have hPreLen : preTele.length = (paramsRec ++ motives ++ minors).length := rfl
      have hShLen : shiftedIdxs.length = J := by simp [shiftedIdxs, J]
      by_cases hi1 : i < preTele.length
      · have htk : fullTele.take i = preTele.take i := by
          dsimp only [fullTele]
          rw [List.take_append_of_le_length (by rw [List.length_append]; omega),
            List.take_append_of_le_length (by omega)]
        rw [htk] at hxs
        have hget : fullTele[i]'hi = preTele[i]'hi1 := by
          dsimp only [fullTele]
          rw [List.getElem_append_left (by rw [List.length_append]; omega),
            List.getElem_append_left (by omega)]
        rw [hget, List.append_nil, List.append_nil]
        exact recPrefixTele_sound hcl huses hM hsub hwfb hlen hok hBelim i hi1 xs1 xs2 hxs
      · by_cases hi2 : i < preTele.length + J
        · let j := i - preTele.length
          have hj : j < J := by omega
          have htk : fullTele.take i = preTele ++ shiftedIdxs.take j := by
            dsimp only [fullTele]
            rw [List.take_append_of_le_length (by rw [List.length_append, hShLen]; omega),
              List.take_append, List.take_of_length_le (by omega)]
          rw [htk] at hxs
          obtain ⟨pmn1, pmn2, is1, is2, hsp1, hsp2, hpmn, hisSh⟩ := hxs.split_append
          obtain ⟨ps1, ps2, ms1, ms2, mns1, mns2, hpmn1, hpmn2, hpsM, hms, hmns⟩ :=
            hSplitPrefix hpmn
          have hm1Len : ms1.length = M_len := by
            rw [hms.length_left]; simp [motives, VInductDecl.motiveTele, M_len]
          have hm2Len : ms2.length = M_len := by
            rw [hms.length_right]; simp [motives, VInductDecl.motiveTele, M_len]
          have hn1Len : mns1.length = N := by
            rw [hmns.length_left]; simp [minors, VInductDecl.minorTele, N]
          have hn2Len : mns2.length = N := by
            rw [hmns.length_right]; simp [minors, VInductDecl.minorTele, N]
          rw [hpmn1, hpmn2, List.reverse_append, List.reverse_append, List.reverse_append,
            List.reverse_append, List.append_nil, List.append_nil] at hisSh
          have hisJ := hShiftIdxs hm1Len hm2Len hn1Len hn2Len
            (by simpa only [List.append_assoc] using hisSh)
          have hget : fullTele[i]'hi = (decl.shiftRec it.indices[j]).liftN (M_len + N) j := by
            dsimp only [fullTele]
            rw [List.getElem_append_left (by rw [List.length_append, hShLen]; omega),
              List.getElem_append_right (by omega)]
            simp only [shiftedIdxs, List.getElem_mapIdx]; rfl
          rw [hget, hsp1, hsp2, hpmn1, hpmn2, List.append_nil, List.append_nil,
            List.reverse_append, List.reverse_append, List.reverse_append, List.reverse_append,
            List.reverse_append, List.reverse_append]
          have hst1 : is1.reverse ++ (mns1.reverse ++ (ms1.reverse ++ ps1.reverse)) =
              is1.reverse ++ (mns1.reverse ++ ms1.reverse) ++ ps1.reverse := by
                simp only [List.append_assoc]
          have hst2 : is2.reverse ++ (mns2.reverse ++ (ms2.reverse ++ ps2.reverse)) =
              is2.reverse ++ (mns2.reverse ++ ms2.reverse) ++ ps2.reverse := by
                simp only [List.append_assoc]
          rw [hst1, hst2]
          have hs1 := evalExpr_liftN H M_ctors v_rec (decl.shiftRec it.indices[j])
            is1.reverse (mns1.reverse ++ ms1.reverse) ps1.reverse
          have hs2 := evalExpr_liftN H M_ctors v_rec (decl.shiftRec it.indices[j])
            is2.reverse (mns2.reverse ++ ms2.reverse) ps2.reverse
          have hl1 : is1.reverse.length = j := by
            rw [List.length_reverse, hisJ.length_left, List.length_take]; omega
          have hl2 : is2.reverse.length = j := by
            rw [List.length_reverse, hisJ.length_right, List.length_take]; omega
          have hm1 : (mns1.reverse ++ ms1.reverse).length = M_len + N := by
            rw [List.length_append, List.length_reverse, List.length_reverse, hn1Len, hm1Len,
              Nat.add_comm]
          have hm2 : (mns2.reverse ++ ms2.reverse).length = M_len + N := by
            rw [List.length_append, List.length_reverse, List.length_reverse, hn2Len, hm2Len,
              Nat.add_comm]
          rw [hl1, hm1] at hs1; rw [hl2, hm2] at hs2
          rw [hs1, hs2,
            evalExpr_shiftRec_eq hlen (hI_meta _ (List.getElem_mem hj)).1,
            evalExpr_shiftRec_eq hlen (hI_meta _ (List.getElem_mem hj)).1,
            evalExpr_addCtorsInterp_indOnly hwfb.wf v_ind _ (hI_meta _ (List.getElem_mem hj)).2,
            evalExpr_addCtorsInterp_indOnly hwfb.wf v_ind _ (hI_meta _ (List.getElem_mem hj)).2,
            evalExpr_addIndTypesInterp_noOcc v_ind _ (hItDNo _ (List.getElem_mem hj)),
            evalExpr_addIndTypesInterp_noOcc v_ind _ (hItDNo _ (List.getElem_mem hj))]
          have hpsCtx : CtxRel H M v_ind decl.params.reverse ps1.reverse ps2.reverse := by
            have h0 := hpsM.toCtxRel .nil;
              rw [List.append_nil, List.append_nil, List.append_nil] at h0; exact h0
          exact hIwfD.sound hcl hM j hj hpsCtx hisJ
        · have hiEq : i = preTele.length + J := by
            have hfl : fullTele.length = preTele.length + J + 1 := by
              dsimp only [fullTele]
              rw [List.length_append, List.length_append, List.length_singleton, hShLen]
            omega
          subst hiEq
          have htk : fullTele.take (preTele.length + J) = preTele ++ shiftedIdxs := by
            dsimp only [fullTele]
            rw [List.take_left' (by rw [List.length_append, hShLen])]
          rw [htk] at hxs
          obtain ⟨pmn1, pmn2, is1, is2, hsp1, hsp2, hpmn, hisSh⟩ := hxs.split_append
          obtain ⟨ps1, ps2, ms1, ms2, mns1, mns2, hpmn1, hpmn2, hpsM, hms, hmns⟩ :=
            hSplitPrefix hpmn
          have hm1Len : ms1.length = M_len := by
            rw [hms.length_left]; simp [motives, VInductDecl.motiveTele, M_len]
          have hm2Len : ms2.length = M_len := by
            rw [hms.length_right]; simp [motives, VInductDecl.motiveTele, M_len]
          have hn1Len : mns1.length = N := by
            rw [hmns.length_left]; simp [minors, VInductDecl.minorTele, N]
          have hn2Len : mns2.length = N := by
            rw [hmns.length_right]; simp [minors, VInductDecl.minorTele, N]
          rw [hpmn1, hpmn2, List.reverse_append, List.reverse_append, List.reverse_append,
            List.reverse_append, List.append_nil, List.append_nil] at hisSh
          have hisM : TeleRel H M v_ind ps1.reverse ps2.reverse it.indices is1 is2 := by
            have h := hShiftIdxs (k := J) hm1Len hm2Len hn1Len hn2Len
              (by rw [List.take_of_length_le (by rw [hShLen]; exact Nat.le_refl _)]; simpa only
                [List.append_assoc] using hisSh)
            rwa [List.take_length] at h
          have hget : fullTele[preTele.length + J]'hi = majorTy := by
            dsimp only [fullTele, preTele]
            rw [List.getElem_append_right (by rw [List.length_append, hShLen]; exact Nat.le_refl _)]
            simp [hShLen]
          rw [hget, hsp1, hsp2, hpmn1, hpmn2, List.append_nil, List.append_nil,
            List.reverse_append, List.reverse_append, List.reverse_append, List.reverse_append,
            List.reverse_append, List.reverse_append]
          have hst1 : is1.reverse ++ (mns1.reverse ++ (ms1.reverse ++ ps1.reverse)) =
              is1.reverse ++ (mns1.reverse ++ ms1.reverse ++ ps1.reverse) := by
                simp only [List.append_assoc]
          have hst2 : is2.reverse ++ (mns2.reverse ++ (ms2.reverse ++ ps2.reverse)) =
              is2.reverse ++ (mns2.reverse ++ ms2.reverse ++ ps2.reverse) := by
                simp only [List.append_assoc]
          rw [hst1, hst2, hMajorEval hpsM.refl_left hm1Len hn1Len hisM.refl_left,
            hMajorEval hpsM.symm.refl_left hm2Len hn2Len hisM.symm.refl_left]
          exact indFamilyX_eq_and_isSetoid hcl huses hM hwfb hlenInd hok hd hpsM hisM)
  exact ⟨hLam.2.1, hLam.2.1.sEq_mem_left hLam.2.2⟩

end

end LeanQbe.T.Examples.LeanKernel.Spec.Model
