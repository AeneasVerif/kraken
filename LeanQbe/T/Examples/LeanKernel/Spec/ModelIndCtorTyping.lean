/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.ModelIndRec

/-!
# Constructor Packing & Typing Soundness (`LeanKernel/Spec/ModelIndCtorTyping`)

Proves constructor typing soundness for every constructor of any well-formed `VInductDecl`
(`InductWFB InBound bud env decl okInd`) (`0` `sorry`, `<= std3`):
- `ctorFields_pack_indep`: relates `M_ind` field tuples `(fs1, ps1)` and `(fs2, ps2)` to their
  canonical skeleton `packNR ... fs1 = packNR ... fs2` inside `M_tot`,
- `ctor_pack_sound`: constructs `ValidNode` (`level ≥ 1`) or `Nonempty PropNode` (`level = 0`),
  proving `packNode` invariance and return-index canonicalization agreement,
- `ctor_typing_ok`: proves `addCtorsInterp` satisfies `consts_ok` for every constructor of `decl`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.Model

open LeanQbe.T.Examples.LeanKernel.Spec

public section

/-! ## 1. Helper Lemmas for `addIndTypesInterp` & `M_tot` / `M_ind` Agreement -/

theorem findIndIdx_getElem {env : VEnv} {decl : VInductDecl} (hwf : decl.WF env)
    {j : Nat} (hj : j < decl.types.length) :
    decl.findIndIdx decl.types[j].name = some j := by
  have hnd : (decl.types.map VInductType.name).Nodup := by
    have h1 := hwf.names_nodup
    simp only [VInductDecl.allDeclaredNames, List.nodup_append] at h1
    exact h1.1.1
  have hnodup_inj : ∀ {l : List VName}, l.Nodup → ∀ {a b} (ha : a < l.length) (hb : b < l.length),
      l[a] = l[b] → a = b := by
    intro l
    induction l with
    | nil => intro _ _ _ ha; cases ha
    | cons x rest ih =>
      intro hnd' a b ha hb heq
      rw [List.nodup_cons] at hnd'
      cases a with
      | zero =>
        cases b with
        | zero => rfl
        | succ m =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
          exact False.elim (hnd'.1 (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hb)))
      | succ k =>
        cases b with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
          exact False.elim (hnd'.1 (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ ha)))
        | succ m =>
          simp only [List.getElem_cons_succ] at heq
          exact congrArg Nat.succ (ih hnd'.2 (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)
            heq)
  cases hf : decl.findIndIdx decl.types[j].name with
  | none =>
    have hno := (findIndIdx_none_iff decl _).mp hf
    have hmem : decl.types[j].name ∈ decl.indNames :=
      List.mem_map.mpr ⟨decl.types[j], List.getElem_mem hj, rfl⟩
    rw [List.contains_iff_mem.mpr hmem] at hno; cases hno
  | some j' =>
    obtain ⟨hj', hnm⟩ := findIndIdx_some_getElem decl _ hf
    have heq := hnodup_inj hnd (by simpa using hj') (by simpa using hj) (by simpa using hnm)
    exact congrArg some heq

theorem evalExpr_indLvls_map {decl : VInductDecl} {us : List Nat} (hlen : us.length = decl.uvars) :
    decl.indLvls.map (VLevel.eval fun i => us.getD i 0) = us := by
  apply List.ext_getElem
  · simp [VInductDecl.indLvls, VLevel.params_length, hlen]
  · intro i _ hi2
    simp only [VInductDecl.indLvls, VLevel.params, List.map_map, List.getElem_map,
      List.getElem_range]
    change us.getD i 0 = us[i]
    simp [List.getD, List.getElem?_eq_getElem hi2]

theorem curriedPi_addIndTypesInterp_noOcc {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {decl : VInductDecl}
    {X : Nat → List Nat → List H.Val → List H.Val → H.Val}
    {v : Nat → Nat} :
    ∀ (ts : List VExpr) (ρ : List H.Val) (b : List H.Val → H.Val),
      (∀ a ∈ ts, decl.hasIndOcc a = false) →
      curriedPi H (addIndTypesInterp H M decl X) v ρ ts b = curriedPi H M v ρ ts b
  | [], _, _, _ => rfl
  | a :: rest, ρ, b, hno => by
    simp only [curriedPi]
    exact H.sPi_congr (evalExpr_addIndTypesInterp_noOcc _ _ (hno a List.mem_cons_self))
      fun x _ => curriedPi_addIndTypesInterp_noOcc rest (x :: ρ) b
        fun y hy => hno y (List.mem_cons_of_mem a hy)

theorem ctxRel_addIndTypes_of_noOcc {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {decl : VInductDecl}
    {X : Nat → List Nat → List H.Val → List H.Val → H.Val}
    {v : Nat → Nat} {Γ : List VExpr} {ρ1 ρ2 : List H.Val}
    (hno : ∀ A ∈ Γ, decl.hasIndOcc A = false)
    (hctx : CtxRel H M v Γ ρ1 ρ2) :
    CtxRel H (addIndTypesInterp H M decl X) v Γ ρ1 ρ2 := by
  induction hctx with
  | nil => exact .nil
  | cons _ hA hS hx ih =>
    have hAno := hno _ List.mem_cons_self
    exact .cons (ih fun B hB => hno B (List.mem_cons_of_mem _ hB))
      (by rw [evalExpr_addIndTypesInterp_noOcc _ _ hAno,
        evalExpr_addIndTypesInterp_noOcc _ _ hAno]; exact hA)
      (by rw [evalExpr_addIndTypesInterp_noOcc _ _ hAno]; exact hS)
      (by rw [evalExpr_addIndTypesInterp_noOcc _ _ hAno]; exact hx)

theorem decl_params_hasIndOcc_false {env : VEnv} {decl : VInductDecl}
    (huses : EnvUsesOnlyDeclared env) (hwf : decl.WF env) :
    ∀ A ∈ decl.params, decl.hasIndOcc A = false := by
  intro A hA
  have hu := vTelescopeWF_usesOnlyDeclared huses
    (fun _ h => False.elim (List.not_mem_nil h)) hwf.params_wf A hA
  apply hasConst_mono (q := fun n => (env.constants n).isNone) _ hu
  intro n hn
  have hmem : n ∈ decl.allDeclaredNames := by
    simp only [VInductDecl.allDeclaredNames, List.mem_append]
    exact Or.inl (Or.inl (List.contains_iff_mem.mp hn))
  rw [hwf.names_fresh n hmem]; rfl

theorem decl_indices_hasIndOcc_false {env : VEnv} {decl : VInductDecl}
    (huses : EnvUsesOnlyDeclared env) (hwf : decl.WF env) :
    ∀ it ∈ decl.types, ∀ A ∈ it.indices, decl.hasIndOcc A = false := by
  intro it hit A hA
  have hP := vTelescopeWF_usesOnlyDeclared huses
    (fun _ h => False.elim (List.not_mem_nil h)) hwf.params_wf
  have hu := vTelescopeWF_usesOnlyDeclared huses
    (fun T hT => hP T (List.mem_reverse.mp hT)) (hwf.indices_wf it hit) A hA
  apply hasConst_mono (q := fun n => (env.constants n).isNone) _ hu
  intro n hn
  have hmem : n ∈ decl.allDeclaredNames := by
    simp only [VInductDecl.allDeclaredNames, List.mem_append]
    exact Or.inl (Or.inl (List.contains_iff_mem.mp hn))
  rw [hwf.names_fresh n hmem]; rfl

/-- Evaluate a recursive field `F` (parsed as `foralls recArgs (I_j params recIdxs)`) in `M_tot`
at `ρ`: equals `curriedPi recArgs (fun _ => T_tot)`! -/
theorem evalExpr_recField_totalAt {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat}
    (hcl : env.Closed) (hM : EnvModel H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us.length = decl.uvars) (hok : okInd us)
    {ps : List H.Val} (hps : TeleRel H M (fun i => us.getD i 0) [] [] decl.params ps ps)
    {fi : Nat} {F : VExpr} {recArgs : List VExpr} {j : Nat} {recIdxs : List VExpr}
    (hparse : decl.parseRecField fi F = some (recArgs, j, recIdxs))
    {pre : List H.Val} (hpre : pre.length = fi)
    (hFS : H.IsSetoid (evalExpr H (addIndTypesInterp H M decl (totalFamilyXAt H M decl))
      (fun i => us.getD i 0) (pre ++ ps.reverse) F)) :
    let v := fun i => us.getD i 0
    let psCanon := canonTele H M v [] decl.params ps
    let W_tot := if decl.level.eval v = 0 then H.singleton H.empty
      else H.insert H.empty (indW H M decl v psCanon.reverse)
    evalExpr H (addIndTypesInterp H M decl (totalFamilyXAt H M decl)) v (pre ++ ps.reverse) F =
      curriedPi H M v (pre ++ ps.reverse) recArgs (fun _ => H.sTotal W_tot) := by
  intro v psCanon W_tot
  let M_tot := addIndTypesInterp H M decl (totalFamilyXAt H M decl)
  obtain ⟨hj, hArgsNo, hFeq, hRecLen, _⟩ := parseRecField_spec hparse
  have hpi1 : evalExpr H M_tot v (pre ++ ps.reverse) F =
      curriedPi H M v (pre ++ ps.reverse) recArgs (fun ρ' =>
        evalExpr H M_tot v ρ' (VExpr.apps (.const decl.types[j].name decl.indLvls)
          (VExpr.bvars decl.numParams (fi + recArgs.length) ++ recIdxs))) := by
    rw [hFeq, evalExpr_foralls]
    exact curriedPi_addIndTypesInterp_noOcc recArgs _ _ hArgsNo
  rw [hpi1] at hFS ⊢
  have hpwfb := (hwfb.ok_valid us hlen hok).2.1
  have hiwfb := (hwfb.ok_valid us hlen hok).2.2.1 decl.types[j] (List.getElem_mem hj)
  have hcomb := vTelescopeWFB_append hpwfb (by simpa using hiwfb)
  have hfind := findIndIdx_getElem hwfb.wf hj
  have hmap : decl.indLvls.map (VLevel.eval v) = us := evalExpr_indLvls_map (decl := decl) hlen
  have hpsLen : ps.length = decl.numParams := hps.length_left
  -- For any `xsRev` of length `recArgs.length` extending `pre ++ ps.reverse`, the first `P` args
  -- of `bvars P (fi + recArgs.length)` evaluate to `ps`!
  suffices ∀ (ts : List VExpr) (ρ : List H.Val),
      ρ.length = fi + (recArgs.length - ts.length) + decl.numParams →
      ρ.drop (fi + (recArgs.length - ts.length)) = ps.reverse →
      ts.length ≤ recArgs.length →
      H.IsSetoid (curriedPi H M v ρ ts fun ρ' =>
        evalExpr H M_tot v ρ' (VExpr.apps (.const decl.types[j].name decl.indLvls)
          (VExpr.bvars decl.numParams (fi + recArgs.length) ++ recIdxs))) →
      curriedPi H M v ρ ts (fun ρ' =>
        evalExpr H M_tot v ρ' (VExpr.apps (.const decl.types[j].name decl.indLvls)
          (VExpr.bvars decl.numParams (fi + recArgs.length) ++ recIdxs))) =
      curriedPi H M v ρ ts (fun _ => H.sTotal W_tot) by
    exact this recArgs (pre ++ ps.reverse) (by simp [hpre, hpsLen]) (by simp [hpre])
      (Nat.le_refl _) hFS
  intro ts
  induction ts with
  | nil =>
    intro ρ hlenρ hdropρ _ hbodyS
    simp only [curriedPi, List.length_nil, Nat.sub_zero] at hlenρ hdropρ hbodyS ⊢
    rw [evalExpr_apps_eq_foldApps] at hbodyS ⊢
    have hconstEq : evalExpr H M_tot v ρ (.const decl.types[j].name decl.indLvls) =
        curriedLam H M v [] (decl.params ++ decl.types[j].indices) (fun fullRev =>
          totalFamilyXAt H M decl j us (fullRev.drop decl.types[j].indices.length)
            (fullRev.take decl.types[j].indices.length)) := by
      simp only [evalExpr, hmap, M_tot, addIndTypesInterp, hfind, List.getElem?_eq_getElem hj]
      rfl
    rw [hconstEq] at hbodyS ⊢
    have hargsLen : ((VExpr.bvars decl.numParams (fi + recArgs.length) ++ recIdxs).map
        (evalExpr H M_tot v ρ)).length = (decl.params ++ decl.types[j].indices).length := by
      simp [VInductDecl.numParams, VExpr.bvars_length, hRecLen]
    have hinv := (isSetoid_foldApps_curriedLam_inv hargsLen
      (fun k hk xs hxs => (hcomb.sound hcl hM k hk .nil hxs).2) hbodyS).2
    rw [hinv]
    have hbvars : (VExpr.bvars decl.numParams (fi + recArgs.length)).map (evalExpr H M_tot v ρ) =
      ps := by
      rw [evalExpr_bvars H M_tot v ρ decl.numParams (fi + recArgs.length) (by omega), hdropρ]
      have ht : ps.reverse.take decl.numParams = ps.reverse := by
        rw [List.take_of_length_le]; simp [hpsLen]
      rw [ht, List.reverse_reverse]
    have hdropIdx : (((VExpr.bvars decl.numParams (fi + recArgs.length) ++ recIdxs).map
        (evalExpr H M_tot v ρ)).reverse ++ []).drop decl.types[j].indices.length = ps.reverse := by
      rw [List.append_nil, List.map_append, hbvars, List.reverse_append,
        List.drop_left' (by simp [hRecLen])]
    rw [hdropIdx]
    dsimp only [totalFamilyXAt, W_tot]
    rw [List.reverse_reverse]
    by_cases hlv : decl.level.eval v = 0
    · have hlv' : decl.level.eval (fun i => us.getD i 0) = 0 := hlv
      simp only [hlv, hlv', ↓reduceIte]
      exact propTrue_eq_sTotal_singleton H
    · have hlv' : decl.level.eval (fun i => us.getD i 0) ≠ 0 := hlv
      simp only [hlv, hlv', ↓reduceIte]
      rfl
  | cons a rest ih =>
    intro ρ hlenρ hdropρ hle hS
    have hR := H.isSetoid_sPi_iff.mp hS
    simp only [curriedPi]
    apply H.sPi_congr rfl
    intro x hx
    apply ih (x :: ρ)
    · simp only [List.length_cons] at hlenρ hle ⊢; omega
    · have hsub : fi + (recArgs.length - rest.length) = (fi + (recArgs.length - (a ::
        rest).length)) + 1 := by
        simp only [List.length_cons] at hle ⊢; omega
      rw [hsub, List.drop_succ_cons, hdropρ]
    · simp only [List.length_cons] at hle; omega
    · exact hR.2.1 x hx

/-! ## 2. `ctorFields_pack_indep` & `ctor_pack_sound` -/

/-- Core field-independence induction: any `TeleRel`-related field lists `fs1, fs2` in `M_ind`
have identical `packNR` skeletons, satisfy `ValidNR`, and are `CtxRel`-equivalent to their
`packNR` skeleton inside `M_tot`! -/
theorem ctorFields_pack_indep {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us.length = decl.uvars) (hok : okInd us)
    {ps1 ps2 : List H.Val}
    (hps : TeleRel H M (fun i => us.getD i 0) [] [] decl.params ps1 ps2) :
    let v := fun i => us.getD i 0
    let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
    let M_tot := addIndTypesInterp H M decl (totalFamilyXAt H M decl)
    let psCanon := canonTele H M v [] decl.params ps1
    ∀ (fi : Nat) (Γ fs : List VExpr) (sorts : List VLevel),
      VCtorFieldsWFB InBound (addIndTypesBudget bud decl okInd) decl (decl.addIndTypes env)
        v fi Γ fs sorts →
      ∀ (pre1 pre2 acc : List H.Val),
        pre1.length = fi → pre2.length = fi → acc.length = fi →
        CtxRel H M_ind v Γ (pre1 ++ ps1.reverse) (pre2 ++ ps2.reverse) →
        CtxRel H M_tot v Γ (pre1 ++ ps1.reverse) (acc ++ psCanon.reverse) →
        CtxRel H M_tot v Γ (pre2 ++ ps2.reverse) (acc ++ psCanon.reverse) →
        ∀ (fs1 fs2 : List H.Val),
          TeleRel H M_ind v (pre1 ++ ps1.reverse) (pre2 ++ ps2.reverse) fs fs1 fs2 →
          packNRAux H M decl v psCanon.reverse fs fs1 acc =
            packNRAux H M decl v psCanon.reverse fs fs2 acc ∧
          CtxRel H M_tot v (fs.reverse ++ Γ) (fs1.reverse ++ pre1 ++ ps1.reverse)
            (packNRAux H M decl v psCanon.reverse fs fs1 acc ++ psCanon.reverse) ∧
          CtxRel H M_tot v (fs.reverse ++ Γ) (fs2.reverse ++ pre2 ++ ps2.reverse)
            (packNRAux H M decl v psCanon.reverse fs fs2 acc ++ psCanon.reverse) ∧
          (∀ (i : Nat) (hi : i < fs.length),
            let full := packNRAux H M decl v psCanon.reverse fs fs1 acc
            let prevRev := full.drop (fs.length - i)
            let x := full.getD (fs.length - 1 - i) H.empty
            if decl.hasIndOcc fs[i] then x = H.empty
            else
              let T := evalExpr H M v (prevRev ++ psCanon.reverse) fs[i]
              H.mem x (H.car T) ∧ x = H.canon T x) := by
  intro v M_ind M_tot psCanon
  have hclInd : (decl.addIndTypes env).Closed :=
    VInductDecl.closed_addIndTypes hcl hwfb.wf.synth_closed
  have hM_ind : EnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env) M_ind :=
    envModel_addIndTypes_final hcl huses hM hwfb
  have hM_tot : EnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env) M_tot :=
    envModel_addIndTypes_totalAt hcl huses hM hwfb
  have hpwfb := (hwfb.ok_valid us hlen hok).2.1
  have hpsCanonRel : TeleRel H M v [] [] decl.params ps1 psCanon :=
    teleRel_canonTele (fun i hi ys1 ys2 hys => (hpwfb.sound hcl hM i hi .nil hys).1) hps
  have hpsCanonRefl : TeleRel H M v [] [] decl.params psCanon psCanon :=
    hpsCanonRel.symm.refl_left
  let W_tot := if decl.level.eval v = 0 then H.singleton H.empty
    else H.insert H.empty (indW H M decl v psCanon.reverse)
  have heWtot : H.mem H.empty W_tot := by
    dsimp only [W_tot]; split
    · exact H.mem_singleton.mpr rfl
    · exact H.mem_insert.mpr (Or.inl rfl)
  intro fi Γ fs sorts hcf
  induction hcf with
  | nil =>
    intro pre1 pre2 acc _ _ _ _ htot1 htot2 fs1 fs2 hfs
    cases hfs
    exact ⟨rfl, htot1, htot2, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | @cons fi Γ F rest u us' _ _ hBu hFty hpos hrest ih =>
    intro pre1 pre2 acc hp1 hp2 hacc hctxInd htot1 htot2 fs1 fs2 hfs
    cases hfs with
    | @cons _ _ _ _ x1 x2 ys1 ys2 hFeqInd hFSind hx12 htl =>
      have hFtot1 := hFty.sound hclInd hM_tot htot1
      have hFtot2 := hFty.sound hclInd hM_tot htot2
      have hFtot1Eq : evalExpr H M_tot v (pre1 ++ ps1.reverse) F =
          evalExpr H M_tot v (acc ++ psCanon.reverse) F := by
        have h := hFtot1.2.2; rw [evalExpr_sort_inBound H M_tot v _ u hBu, H.sEq_USetoid] at h;
          exact h.2
      have hFtot2Eq : evalExpr H M_tot v (pre2 ++ ps2.reverse) F =
          evalExpr H M_tot v (acc ++ psCanon.reverse) F := by
        have h := hFtot2.2.2; rw [evalExpr_sort_inBound H M_tot v _ u hBu, H.sEq_USetoid] at h;
          exact h.2
      have hFtotS1 : H.IsSetoid (evalExpr H M_tot v (pre1 ++ ps1.reverse) F) := by
        have h := hFtot1.2.2; rw [evalExpr_sort_inBound H M_tot v _ u hBu, H.sEq_USetoid] at h
        exact H.isSetoid_of_mem_USetoid h.1
      have hFtotS2 : H.IsSetoid (evalExpr H M_tot v (pre2 ++ ps2.reverse) F) := by
        have h := hFtot2.2.2; rw [evalExpr_sort_inBound H M_tot v _ u hBu, H.sEq_USetoid] at h
        exact H.isSetoid_of_mem_USetoid h.1
      let y1 := if decl.hasIndOcc F then H.empty
        else H.canon (evalExpr H M v (acc ++ psCanon.reverse) F) x1
      let y2 := if decl.hasIndOcc F then H.empty
        else H.canon (evalExpr H M v (acc ++ psCanon.reverse) F) x2
      have hyEq : y1 = y2 ∧
          H.sEq (evalExpr H M_tot v (pre1 ++ ps1.reverse) F) x1 y1 ∧
          H.sEq (evalExpr H M_tot v (pre2 ++ ps2.reverse) F) x2 y2 ∧
          (if decl.hasIndOcc F then y1 = H.empty
           else
             let T := evalExpr H M v (acc ++ psCanon.reverse) F
             H.mem y1 (H.car T) ∧ y1 = H.canon T y1) := by
        by_cases hocc : decl.hasIndOcc F = true
        · have hy1e : y1 = H.empty := by simp [y1, hocc]
          have hy2e : y2 = H.empty := by simp [y2, hocc]
          rcases hpos with hno | hsome
          · rw [hno] at hocc; cases hocc
          · cases hp : decl.parseRecField fi F with
            | none => rw [hp] at hsome; cases hsome
            | some res =>
              rcases res with ⟨recArgs, j, recIdxs⟩
              obtain ⟨hj, hArgsNo, hFeq, hRecLen, _⟩ := parseRecField_spec hp
              have hEqTot1 := evalExpr_recField_totalAt hcl hM hwfb hlen hok hps.refl_left hp hp1
                hFtotS1
              have hEqTot2 := evalExpr_recField_totalAt hcl hM hwfb hlen hok hps.symm.refl_left hp
                hp2 hFtotS2
              dsimp only at hEqTot1 hEqTot2
              have hW2Eq : (if decl.level.eval v = 0 then H.singleton H.empty
                  else H.insert H.empty (indW H M decl v (canonTele H M v [] decl.params
                    ps2).reverse)) =
                  W_tot := by
                have hc := canonTele_eq_of_teleRel hps
                dsimp only [W_tot, psCanon]; rw [hc]
              rw [hW2Eq] at hEqTot2
              -- Show `x1 ∈ car (evalExpr M_tot (pre1 ++ ps1.reverse) F)` via
              -- `curriedPi_mem_sub_sTotal`!
              have hsubMem : ∀ {ps0 : List H.Val} (hps0 : TeleRel H M v [] [] decl.params ps0 ps0)
                  {pre0 : List H.Val} (hpre0 : pre0.length = fi) {x0 : H.Val},
                  canonTele H M v [] decl.params ps0 = psCanon →
                  H.IsSetoid (evalExpr H M_ind v (pre0 ++ ps0.reverse) F) →
                  H.mem x0 (H.car (evalExpr H M_ind v (pre0 ++ ps0.reverse) F)) →
                  H.IsSetoid (evalExpr H M_tot v (pre0 ++ ps0.reverse) F) →
                  evalExpr H M_tot v (pre0 ++ ps0.reverse) F =
                    curriedPi H M v (pre0 ++ ps0.reverse) recArgs (fun _ => H.sTotal W_tot) →
                  H.sEq (evalExpr H M_tot v (pre0 ++ ps0.reverse) F) x0 H.empty := by
                intro ps0 hps0 pre0 hpre0 x0 hcan0 hSind hx0m hStot hTotEq
                have hpiInd : evalExpr H M_ind v (pre0 ++ ps0.reverse) F =
                    curriedPi H M v (pre0 ++ ps0.reverse) recArgs (fun ρ' =>
                      evalExpr H M_ind v ρ' (VExpr.apps (.const decl.types[j].name decl.indLvls)
                        (VExpr.bvars decl.numParams (fi + recArgs.length) ++ recIdxs))) := by
                  rw [hFeq, evalExpr_foralls]
                  exact curriedPi_addIndTypesInterp_noOcc recArgs _ _ hArgsNo
                rw [hpiInd] at hSind hx0m
                rw [hTotEq] at hStot ⊢
                have hx0tot : H.mem x0 (H.car (curriedPi H M v (pre0 ++ ps0.reverse) recArgs
                    (fun _ => H.sTotal W_tot))) := by
                  apply curriedPi_mem_sub_sTotal hSind hStot _ hx0m
                  intro xs hxsLen hSbody z hz
                  let ρ' := xs.reverse ++ (pre0 ++ ps0.reverse)
                  change H.IsSetoid (evalExpr H M_ind v ρ'
                    (VExpr.apps (.const decl.types[j].name decl.indLvls)
                      (VExpr.bvars decl.numParams (fi + recArgs.length) ++ recIdxs))) at hSbody
                  change H.mem z (H.car (evalExpr H M_ind v ρ'
                    (VExpr.apps (.const decl.types[j].name decl.indLvls)
                      (VExpr.bvars decl.numParams (fi + recArgs.length) ++ recIdxs)))) at hz
                  rw [evalExpr_apps_eq_foldApps] at hSbody hz
                  have hmap : decl.indLvls.map (VLevel.eval v) = us := evalExpr_indLvls_map hlen
                  have hconstI : evalExpr H M_ind v ρ' (.const decl.types[j].name decl.indLvls) =
                      curriedLam H M v [] (decl.params ++ decl.types[j].indices) (fun fullRev =>
                        indFamilyX H M decl j us (fullRev.drop decl.types[j].indices.length)
                          (fullRev.take decl.types[j].indices.length)) := by
                    simp only [evalExpr, hmap, M_ind, addIndTypesInterp,
                      findIndIdx_getElem hwfb.wf hj, List.getElem?_eq_getElem hj]
                    rfl
                  rw [hconstI] at hSbody hz
                  have hcomb := vTelescopeWFB_append hpwfb
                    (by
                      simpa using (hwfb.ok_valid us hlen hok).2.2.1 decl.types[j]
                        (List.getElem_mem hj))
                  have hargsLen : ((VExpr.bvars decl.numParams (fi + recArgs.length) ++ recIdxs).map
                      (evalExpr H M_ind v ρ')).length = (decl.params ++
                        decl.types[j].indices).length := by
                    simp [VInductDecl.numParams, VExpr.bvars_length, hRecLen]
                  obtain ⟨_, hfeq⟩ := isSetoid_foldApps_curriedLam_inv hargsLen
                    (fun k hk ws hws => (hcomb.sound hcl hM k hk .nil hws).2) hSbody
                  rw [hfeq] at hz
                  have hsub := indFamilyX_car_sub_total hz
                  have hps0Len : ps0.length = decl.numParams := hps0.length_left
                  have hdropρ' : ρ'.drop (fi + recArgs.length) = ps0.reverse := by
                    dsimp only [ρ']
                    rw [← List.append_assoc, List.drop_left'
                      (by simp [hxsLen, hpre0, Nat.add_comm])]
                  have hbvars : (VExpr.bvars decl.numParams (fi + recArgs.length)).map
                      (evalExpr H M_ind v ρ') = ps0 := by
                    have hlenρ' : fi + recArgs.length + decl.numParams ≤ ρ'.length := by
                      simp [ρ', hxsLen, hpre0, hps0Len]; omega
                    rw [evalExpr_bvars H M_ind v ρ' decl.numParams (fi + recArgs.length) hlenρ',
                      hdropρ']
                    have ht : ps0.reverse.take decl.numParams = ps0.reverse := by
                      rw [List.take_of_length_le]; simp [hps0Len]
                    rw [ht, List.reverse_reverse]
                  have hdropIdx : (((VExpr.bvars decl.numParams (fi + recArgs.length) ++
                    recIdxs).map
                      (evalExpr H M_ind v ρ')).reverse ++ []).drop decl.types[j].indices.length =
                      ps0.reverse := by
                    rw [List.append_nil, List.map_append, hbvars, List.reverse_append,
                      List.drop_left' (by simp [hRecLen])]
                  rw [hdropIdx] at hsub
                  dsimp only [totalFamilyXAt, W_tot] at hsub ⊢
                  rw [List.reverse_reverse, hcan0] at hsub
                  by_cases hlv : decl.level.eval v = 0
                  · have hlv' : decl.level.eval (fun i => us.getD i 0) = 0 := hlv
                    simp only [hlv, hlv', ↓reduceIte, SemHierarchy.propTrue, SemHierarchy.sDisc,
                      H.car_mkSetoid] at hsub ⊢
                    exact hsub
                  · have hlv' : decl.level.eval (fun i => us.getD i 0) ≠ 0 := hlv
                    simp only [hlv, hlv', ↓reduceIte, SemHierarchy.sTotal, H.car_mkSetoid] at hsub ⊢
                    exact hsub
                exact curriedPi_sTotal_all_sEq_of_isSetoid hStot _ _ hx0tot
                  (empty_mem_curriedPi_sTotal_of_isSetoid heWtot hStot)
              refine ⟨hy1e.trans hy2e.symm, ?_, ?_, by simp [hocc, hy1e]⟩
              · rw [hy1e]
                exact hsubMem hps.refl_left hp1 rfl hFSind (hFSind.sEq_mem_left hx12) hFtotS1
                  hEqTot1
              · rw [hy2e]
                exact hsubMem hps.symm.refl_left hp2 (canonTele_eq_of_teleRel hps).symm
                  (hFeqInd ▸ hFSind) ((hFeqInd ▸ hFSind).sEq_mem_right (hFeqInd ▸ hx12)) hFtotS2
                    hEqTot2
        · have hno : decl.hasIndOcc F = false := by
            cases h0 : decl.hasIndOcc F with | false => rfl | true => exact False.elim (hocc h0)
          have h1eq : evalExpr H M v (pre1 ++ ps1.reverse) F =
              evalExpr H M v (acc ++ psCanon.reverse) F := by
            have h := hFtot1Eq
            rw [evalExpr_addIndTypesInterp_noOcc _ _ hno,
              evalExpr_addIndTypesInterp_noOcc _ _ hno] at h
            exact h
          have h2eq : evalExpr H M v (pre2 ++ ps2.reverse) F =
              evalExpr H M v (acc ++ psCanon.reverse) F := by
            have h := hFtot2Eq
            rw [evalExpr_addIndTypesInterp_noOcc _ _ hno,
              evalExpr_addIndTypesInterp_noOcc _ _ hno] at h
            exact h
          have hTS : H.IsSetoid (evalExpr H M v (acc ++ psCanon.reverse) F) := by
            rw [← h1eq, ← evalExpr_addIndTypesInterp_noOcc (X := totalFamilyXAt H M decl) _ _ hno]
            exact hFtotS1
          have hx12' : H.sEq (evalExpr H M v (acc ++ psCanon.reverse) F) x1 x2 := by
            rw [← h1eq, ← evalExpr_addIndTypesInterp_noOcc (X := indFamilyX H M decl) _ _ hno]
            exact hx12
          have hy1 : y1 = H.canon (evalExpr H M v (acc ++ psCanon.reverse) F) x1 := by
            simp [y1, hno]
          have hy2 : y2 = H.canon (evalExpr H M v (acc ++ psCanon.reverse) F) x2 := by
            simp [y2, hno]
          refine ⟨by rw [hy1, hy2]; exact H.canon_eq_of_sEq hTS hx12', ?_, ?_, ?_⟩
          · rw [evalExpr_addIndTypesInterp_noOcc _ _ hno, h1eq, hy1]
            exact H.canon_sEq hTS (hTS.sEq_mem_left hx12')
          · rw [evalExpr_addIndTypesInterp_noOcc _ _ hno, h2eq, hy2]
            exact H.canon_sEq hTS (hTS.sEq_mem_right hx12')
          · simp only [hno, Bool.false_eq_true, ↓reduceIte, hy1]
            exact ⟨H.canon_mem hTS (hTS.sEq_mem_left hx12'),
              (H.canon_idemp hTS (hTS.sEq_mem_left hx12')).symm⟩
      obtain ⟨hy12, hxy1, hxy2, hyValid⟩ := hyEq
      have hrec := ih (x1 :: pre1) (x2 :: pre2) (y1 :: acc)
        (by simp [hp1]) (by simp [hp2]) (by simp [hacc])
        (.cons hctxInd hFeqInd hFSind hx12)
        (.cons htot1 hFtot1Eq hFtotS1 hxy1)
        (.cons htot2 hFtot2Eq hFtotS2 (hy12 ▸ hxy2))
        ys1 ys2 htl
      simp only [packNRAux]
      change packNRAux H M decl v psCanon.reverse rest ys1 (y1 :: acc) =
          packNRAux H M decl v psCanon.reverse rest ys2 (y2 :: acc) ∧
        CtxRel H M_tot v ((F :: rest).reverse ++ Γ) ((x1 :: ys1).reverse ++ pre1 ++ ps1.reverse)
          (packNRAux H M decl v psCanon.reverse rest ys1 (y1 :: acc) ++ psCanon.reverse) ∧
        CtxRel H M_tot v ((F :: rest).reverse ++ Γ) ((x2 :: ys2).reverse ++ pre2 ++ ps2.reverse)
          (packNRAux H M decl v psCanon.reverse rest ys2 (y2 :: acc) ++ psCanon.reverse) ∧ _
      rw [← hy12]
      refine ⟨hrec.1, by simpa [List.reverse_cons, List.append_assoc] using hrec.2.1,
        by simpa [List.reverse_cons, List.append_assoc] using hrec.2.2.1, fun i hi => ?_⟩
      cases i with
      | zero =>
        have hlenFull : (packNRAux H M decl v psCanon.reverse rest ys1 (y1 :: acc)).length =
            (fi + 1) + rest.length := by
          have := packNRAux_length H M decl v psCanon.reverse rest ys1 (y1 :: acc) htl.length_left
          simpa [hacc] using this
        have hdropRest : (packNRAux H M decl v psCanon.reverse rest ys1 (y1 ::
          acc)).drop rest.length =
            y1 :: acc := by
          -- `packNRAux` ONLY prepends `rest.length` elements onto `y1 :: acc`!
          suffices ∀ (ts : List VExpr) (vs a : List H.Val), vs.length = ts.length →
              (packNRAux H M decl v psCanon.reverse ts vs a).drop ts.length = a from
            this rest ys1 (y1 :: acc) htl.length_left
          intro ts
          induction ts with
          | nil => intro vs a _; simp [packNRAux]
          | cons G rs ihr =>
            intro vs a hv
            cases vs with
            | nil => cases hv
            | cons z vs' =>
              simp only [packNRAux, List.length_cons]
              let w := if decl.hasIndOcc G then H.empty
                else H.canon (evalExpr H M v (a ++ psCanon.reverse) G) z
              have h1 := ihr vs' (w :: a) (Nat.succ.inj hv)
              have hdrop1 : ∀ (l : List H.Val) (n : Nat), l.drop (n + 1) = (l.drop n).drop 1 := by
                intro l n; rw [List.drop_drop]
              rw [hdrop1, h1]; rfl
        have hpos : rest.length < (packNRAux H M decl v psCanon.reverse rest ys1 (y1 ::
          acc)).length := by omega
        have hget : (packNRAux H M decl v psCanon.reverse rest ys1 (y1 ::
          acc)).getD rest.length H.empty = y1 := by
          have h1 := List.drop_eq_getElem_cons hpos
          rw [hdropRest] at h1
          injection h1 with hhead _
          rw [List.getD, List.getElem?_eq_getElem hpos, Option.getD_some]
          exact hhead.symm
        have hdrop1 : (packNRAux H M decl v psCanon.reverse rest ys1 (y1 ::
          acc)).drop (rest.length + 1) = acc := by
          have hstep := List.drop_drop (i := 1) (j := rest.length)
            (l := packNRAux H M decl v psCanon.reverse rest ys1 (y1 :: acc))
          rw [← hstep, hdropRest]; rfl
        have hs1 : (F :: rest).length - 1 - 0 = rest.length := by simp
        have hs2 : (F :: rest).length - 0 = rest.length + 1 := by simp
        rw [hs1, hs2, hget, hdrop1]
        exact hyValid
      | succ k =>
        have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
        have h1 := hrec.2.2.2 k hk
        have hs1 : (F :: rest).length - (k + 1) = rest.length - k := by simp
        have hs2 : (F :: rest).length - 1 - (k + 1) = rest.length - 1 - k := by simp; omega
        rw [hs1, hs2]
        exact h1

/-! ## 3. Pointwise `sPi` Injectivity & Semantic Subterm Typing (`SemTyped`) -/

/-- Every universe setoid `USetoid u` contains two non-equivalent elements (`propFalse`,
`propTrue`). -/
theorem uSetoid_two_distinct {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {u : Nat} (hu : InBound u) :
    ∃ y0 y1, H.mem y0 (H.car (H.USetoid u hu)) ∧ H.mem y1 (H.car (H.USetoid u hu)) ∧
      ¬ H.sEq (H.USetoid u hu) y0 y1 := by
  have h0 : H.mem H.propFalse (H.car (H.USetoid u hu)) :=
    H.mem_USetoid_of_le (hk1 := H.inBound_zero) (Nat.zero_le u)
      ((H.mem_USetoid_zero (h0 := H.inBound_zero)).mpr (H.mem_propSet.mpr (Or.inl rfl)))
  have h1 : H.mem H.propTrue (H.car (H.USetoid u hu)) :=
    H.mem_USetoid_of_le (hk1 := H.inBound_zero) (Nat.zero_le u)
      ((H.mem_USetoid_zero (h0 := H.inBound_zero)).mpr (H.mem_propSet.mpr (Or.inr rfl)))
  refine ⟨H.propFalse, H.propTrue, h0, h1, fun heq => ?_⟩
  exact H.propFalse_ne_propTrue (H.sEq_USetoid.mp heq).2

/-- Helper: patching a function `g ∈ car (sPi S F)` on the equivalence class of `x ∈ car S`. -/
private theorem sPi_patch {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {S : H.Val} {F : H.Val → H.Val} (hRF : H.IsRespFam S F)
    {g x y : H.Val} (hg : H.mem g (H.car (H.sPi S F)))
    (hx : H.mem x (H.car S)) (hy : H.mem y (H.car (F x))) :
    let g' := H.rawLam (H.car S) fun z =>
      @dite _ (H.sEq S x z) (Classical.propDecidable _) (fun _ => y) (fun _ => H.rawApp g z)
    H.mem g' (H.car (H.sPi S F)) ∧ H.rawApp g' x = y := by
  intro g'
  have hgm := (H.mem_car_sPi hRF).mp hg
  have happ : H.rawApp g' x = y := by
    rw [H.rawApp_rawLam hx, dite_eq_left (hRF.1.sEq_refl hx)]
  refine ⟨(H.mem_car_sPi hRF).mpr ⟨?_, ?_⟩, happ⟩
  · apply H.rawLam_mem_rawPi
    intro z hz
    by_cases hxz : H.sEq S x z
    · rw [dite_eq_left hxz, ← hRF.2.2 x z hxz]; exact hy
    · rw [dite_eq_right hxz]; exact (H.mem_rawPi.mp hgm.1).2 z hz
  · intro z1 z2 hz12
    have hz1 := hRF.1.sEq_mem_left hz12
    have hz2 := hRF.1.sEq_mem_right hz12
    rw [H.rawApp_rawLam hz1, H.rawApp_rawLam hz2]
    by_cases hx1 : H.sEq S x z1
    · have hx2 : H.sEq S x z2 := hRF.1.sEq_trans hx1 hz12
      rw [dite_eq_left hx1, dite_eq_left hx2, ← hRF.2.2 x z1 hx1]
      exact (hRF.2.1 x hx).sEq_refl hy
    · have hx2 : ¬ H.sEq S x z2 := fun h => hx1 (hRF.1.sEq_trans h (hRF.1.sEq_symm hz12))
      rw [dite_eq_right hx1, dite_eq_right hx2]
      exact hgm.2 z1 z2 hz12

/-- Pointwise `sPi` injectivity: if `sPi A1 B1 = sPi A2 B2` is inhabited, `a1 ∈ car A1`, and
`B1 a1` has two non-equivalent elements, then `a1 ∈ car A2`, `[a1]_{A1} = [a1]_{A2}`, and
`B1 a1 = B2 a1`! -/
theorem sPi_inj_at_point {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {A1 A2 g0 a1 : H.Val} {B1 B2 : H.Val → H.Val}
    (hR1 : H.IsRespFam A1 B1) (hR2 : H.IsRespFam A2 B2)
    (heq : H.sPi A1 B1 = H.sPi A2 B2)
    (hg0 : H.mem g0 (H.car (H.sPi A1 B1)))
    (ha1 : H.mem a1 (H.car A1))
    (h2 : ∃ y0 y1, H.mem y0 (H.car (B1 a1)) ∧ H.mem y1 (H.car (B1 a1)) ∧
      ¬ H.sEq (B1 a1) y0 y1) :
    H.mem a1 (H.car A2) ∧
    (∀ z, H.sEq A1 a1 z ↔ H.sEq A2 a1 z) ∧
    B1 a1 = B2 a1 := by
  obtain ⟨y0, y1, hy0, hy1, hne01⟩ := h2
  have hy01ne : y0 ≠ y1 := fun h => hne01 (h ▸ (hR1.2.1 a1 ha1).sEq_refl hy0)
  let ga := H.rawLam (H.car A1) fun z =>
    @dite _ (H.sEq A1 a1 z) (Classical.propDecidable _) (fun _ => y0) (fun _ => H.rawApp g0 z)
  obtain ⟨hga1, hgaApp⟩ := sPi_patch hR1 hg0 ha1 hy0
  let gb := H.rawLam (H.car A1) fun z =>
    @dite _ (H.sEq A1 a1 z) (Classical.propDecidable _) (fun _ => y1) (fun _ => H.rawApp g0 z)
  obtain ⟨hgb1, hgbApp⟩ := sPi_patch hR1 hg0 ha1 hy1
  have hga2 : H.mem ga (H.car (H.sPi A2 B2)) := heq ▸ hga1
  have hgb2 : H.mem gb (H.car (H.sPi A2 B2)) := heq ▸ hgb1
  have hrawEmpty : ∀ {S : H.Val} {F : H.Val → H.Val} (hRF : H.IsRespFam S F) {g z : H.Val},
      H.mem g (H.car (H.sPi S F)) → ¬ H.mem z (H.car S) → H.rawApp g z = H.empty := by
    intro S F hRF g z hg hz
    apply H.ext; intro w
    refine ⟨fun hw => ?_, fun h => False.elim (H.not_mem_empty w h)⟩
    obtain ⟨x, hx, u, _, hpeq⟩ :=
      (H.mem_rawPi.mp ((H.mem_car_sPi hRF).mp hg).1).1 _ (H.mem_rawApp.mp hw)
    obtain ⟨hxz, _⟩ := H.pair_inj hpeq
    exact False.elim (hz (hxz ▸ hx))
  have ha12 : H.mem a1 (H.car A2) := by
    by_cases h : H.mem a1 (H.car A2)
    · exact h
    · have h0 := hgaApp.symm.trans (hrawEmpty hR2 hga2 h)
      have h1 := hgbApp.symm.trans (hrawEmpty hR2 hgb2 h)
      exact False.elim (hy01ne (h0.trans h1.symm))
  have hy02 : H.mem y0 (H.car (B2 a1)) := by
    rw [← hgaApp]; exact (H.mem_rawPi.mp ((H.mem_car_sPi hR2).mp hga2).1).2 a1 ha12
  have hy12 : H.mem y1 (H.car (B2 a1)) := by
    rw [← hgbApp]; exact (H.mem_rawPi.mp ((H.mem_car_sPi hR2).mp hgb2).1).2 a1 ha12
  have hclass_rev : ∀ z, H.sEq A2 a1 z → H.sEq A1 a1 z := by
    intro z h2z
    by_cases h1z : H.sEq A1 a1 z
    · exact h1z
    · have hga_eq_gb_z : H.rawApp ga z = H.rawApp gb z := by
        by_cases hz1 : H.mem z (H.car A1)
        · dsimp only [ga, gb]; rw [H.rawApp_rawLam hz1, H.rawApp_rawLam hz1,
            dite_eq_right h1z, dite_eq_right h1z]
        · rw [hrawEmpty hR1 hga1 hz1, hrawEmpty hR1 hgb1 hz1]
      have hy01_2 : H.sEq (B2 a1) y0 y1 := by
        have h1 := ((H.mem_car_sPi hR2).mp hga2).2 a1 z h2z
        have h2 := ((H.mem_car_sPi hR2).mp hgb2).2 a1 z h2z
        rw [hgaApp] at h1; rw [hgbApp] at h2
        exact (hR2.2.1 a1 ha12).sEq_trans h1
          ((hR2.2.1 a1 ha12).sEq_symm (hga_eq_gb_z ▸ h2))
      let gc := H.rawLam (H.car A2) fun z =>
        @dite _ (H.sEq A2 a1 z) (Classical.propDecidable _) (fun _ => y1) (fun _ => H.rawApp ga z)
      obtain ⟨hgc2, hgcApp⟩ := sPi_patch hR2 hga2 ha12 hy12
      have hgceq : H.sEq (H.sPi A2 B2) gc ga := by
        rw [H.sEq_sPi hR2]
        refine ⟨hgc2, hga2, fun w hw => ?_⟩
        dsimp only [gc]; rw [H.rawApp_rawLam hw]
        by_cases haw : H.sEq A2 a1 w
        · rw [dite_eq_left haw, ← hR2.2.2 a1 w haw]
          have ha_w := ((H.mem_car_sPi hR2).mp hga2).2 a1 w haw
          rw [hgaApp] at ha_w
          exact (hR2.2.1 a1 ha12).sEq_trans ((hR2.2.1 a1 ha12).sEq_symm hy01_2) ha_w
        · rw [dite_eq_right haw]
          exact (hR2.2.1 w hw).sEq_refl ((H.mem_rawPi.mp ((H.mem_car_sPi hR2).mp hga2).1).2 w hw)
      rw [← heq, H.sEq_sPi hR1] at hgceq
      have hcontr := hgceq.2.2 a1 ha1
      rw [hgcApp, hgaApp] at hcontr
      exact False.elim (hne01 ((hR1.2.1 a1 ha1).sEq_symm hcontr))
  have hclass_fwd : ∀ z, H.sEq A1 a1 z → H.sEq A2 a1 z := by
    intro z h1z
    by_cases h2z : H.sEq A2 a1 z
    · exact h2z
    · have hz2 : H.mem z (H.car A2) := by
        by_cases h : H.mem z (H.car A2)
        · exact h
        · have hz1 := hR1.1.sEq_mem_right h1z
          have ha_z : H.rawApp ga z = y0 := by
            dsimp only [ga]; rw [H.rawApp_rawLam hz1, dite_eq_left h1z]
          have hb_z : H.rawApp gb z = y1 := by
            dsimp only [gb]; rw [H.rawApp_rawLam hz1, dite_eq_left h1z]
          exact False.elim (hy01ne
            ((ha_z.symm.trans (hrawEmpty hR2 hga2 h)).trans
              (hb_z.symm.trans (hrawEmpty hR2 hgb2 h)).symm))
      let gc := H.rawLam (H.car A2) fun z =>
        @dite _ (H.sEq A2 a1 z) (Classical.propDecidable _) (fun _ => y1) (fun _ => H.rawApp ga z)
      obtain ⟨hgc2, hgcApp⟩ := sPi_patch hR2 hga2 ha12 hy12
      have hgc1 : H.mem gc (H.car (H.sPi A1 B1)) := heq ▸ hgc2
      have hcz : H.rawApp gc z = y0 := by
        dsimp only [gc]; rw [H.rawApp_rawLam hz2, dite_eq_right h2z]
        dsimp only [ga]; rw [H.rawApp_rawLam (hR1.1.sEq_mem_right h1z), dite_eq_left h1z]
      have hcontr := ((H.mem_car_sPi hR1).mp hgc1).2 a1 z h1z
      rw [hgcApp, hcz] at hcontr
      exact False.elim (hne01 ((hR1.2.1 a1 ha1).sEq_symm hcontr))
  have hclass : ∀ z, H.sEq A1 a1 z ↔ H.sEq A2 a1 z := fun z => ⟨hclass_fwd z, hclass_rev z⟩
  have hBeq : B1 a1 = B2 a1 := by
    have hg02 : H.mem g0 (H.car (H.sPi A2 B2)) := heq ▸ hg0
    have hcarEq : H.car (B1 a1) = H.car (B2 a1) := by
      apply H.ext; intro y
      constructor
      · intro hy
        obtain ⟨hg', happ⟩ := sPi_patch hR1 hg0 ha1 hy
        rw [heq] at hg'
        have hm := (H.mem_rawPi.mp ((H.mem_car_sPi hR2).mp hg').1).2 a1 ha12
        rwa [happ] at hm
      · intro hy
        obtain ⟨hg', happ⟩ := sPi_patch hR2 hg02 ha12 hy
        rw [← heq] at hg'
        have hm := (H.mem_rawPi.mp ((H.mem_car_sPi hR1).mp hg').1).2 a1 ha1
        rwa [happ] at hm
    apply (hR1.2.1 a1 ha1).ext (hR2.2.1 a1 ha12) hcarEq
    intro u1 u2
    constructor
    · intro hu12
      have hu1 := (hR1.2.1 a1 ha1).sEq_mem_left hu12
      have hu2 := (hR1.2.1 a1 ha1).sEq_mem_right hu12
      let g1 := H.rawLam (H.car A1) fun z =>
        @dite _ (H.sEq A1 a1 z) (Classical.propDecidable _) (fun _ => u1) (fun _ => H.rawApp g0 z)
      let g2 := H.rawLam (H.car A1) fun z =>
        @dite _ (H.sEq A1 a1 z) (Classical.propDecidable _) (fun _ => u2) (fun _ => H.rawApp g0 z)
      obtain ⟨hg1, ha1p⟩ := sPi_patch hR1 hg0 ha1 hu1
      obtain ⟨hg2, ha2p⟩ := sPi_patch hR1 hg0 ha1 hu2
      have hgsEq : H.sEq (H.sPi A1 B1) g1 g2 := by
        rw [H.sEq_sPi hR1]
        refine ⟨hg1, hg2, fun z hz => ?_⟩
        dsimp only [g1, g2]; rw [H.rawApp_rawLam hz, H.rawApp_rawLam hz]
        by_cases hxz : H.sEq A1 a1 z
        · rw [dite_eq_left hxz, dite_eq_left hxz, ← hR1.2.2 a1 z hxz]; exact hu12
        · rw [dite_eq_right hxz, dite_eq_right hxz]
          exact (hR1.2.1 z hz).sEq_refl ((H.mem_rawPi.mp ((H.mem_car_sPi hR1).mp hg0).1).2 z hz)
      rw [heq, H.sEq_sPi hR2] at hgsEq
      have h2x := hgsEq.2.2 a1 ha12
      rwa [ha1p, ha2p] at h2x
    · intro hu12
      have hu1 := (hR2.2.1 a1 ha12).sEq_mem_left hu12
      have hu2 := (hR2.2.1 a1 ha12).sEq_mem_right hu12
      let g1 := H.rawLam (H.car A2) fun z =>
        @dite _ (H.sEq A2 a1 z) (Classical.propDecidable _) (fun _ => u1) (fun _ => H.rawApp g0 z)
      let g2 := H.rawLam (H.car A2) fun z =>
        @dite _ (H.sEq A2 a1 z) (Classical.propDecidable _) (fun _ => u2) (fun _ => H.rawApp g0 z)
      obtain ⟨hg1, ha1p⟩ := sPi_patch hR2 hg02 ha12 hu1
      obtain ⟨hg2, ha2p⟩ := sPi_patch hR2 hg02 ha12 hu2
      have hgsEq : H.sEq (H.sPi A2 B2) g1 g2 := by
        rw [H.sEq_sPi hR2]
        refine ⟨hg1, hg2, fun z hz => ?_⟩
        dsimp only [g1, g2]; rw [H.rawApp_rawLam hz, H.rawApp_rawLam hz]
        by_cases hxz : H.sEq A2 a1 z
        · rw [dite_eq_left hxz, dite_eq_left hxz, ← hR2.2.2 a1 z hxz]; exact hu12
        · rw [dite_eq_right hxz, dite_eq_right hxz]
          exact (hR2.2.1 z hz).sEq_refl ((H.mem_rawPi.mp ((H.mem_car_sPi hR2).mp hg02).1).2 z hz)
      rw [← heq, H.sEq_sPi hR1] at hgsEq
      have h1x := hgsEq.2.2 a1 ha1
      rwa [ha1p, ha2p] at h1x
  exact ⟨ha12, hclass, hBeq⟩

/-- Lifting two distinct elements of `B a` back to `sPi A B` when `g0 ∈ car (sPi A B)` and
`a ∈ car A`. -/
theorem sPi_two_distinct {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {A g0 a : H.Val} {B : H.Val → H.Val}
    (hR : H.IsRespFam A B) (hg0 : H.mem g0 (H.car (H.sPi A B))) (ha : H.mem a (H.car A))
    (h2 : ∃ y0 y1, H.mem y0 (H.car (B a)) ∧ H.mem y1 (H.car (B a)) ∧ ¬ H.sEq (B a) y0 y1) :
    ∃ g1 g2, H.mem g1 (H.car (H.sPi A B)) ∧ H.mem g2 (H.car (H.sPi A B)) ∧
      ¬ H.sEq (H.sPi A B) g1 g2 := by
  obtain ⟨y0, y1, hy0, hy1, hne⟩ := h2
  let g1 := H.rawLam (H.car A) fun z =>
    @dite _ (H.sEq A a z) (Classical.propDecidable _) (fun _ => y0) (fun _ => H.rawApp g0 z)
  let g2 := H.rawLam (H.car A) fun z =>
    @dite _ (H.sEq A a z) (Classical.propDecidable _) (fun _ => y1) (fun _ => H.rawApp g0 z)
  obtain ⟨hg1, ha1⟩ := sPi_patch hR hg0 ha hy0
  obtain ⟨hg2, ha2⟩ := sPi_patch hR hg0 ha hy1
  refine ⟨g1, g2, hg1, hg2, fun heq => ?_⟩
  have h := ((H.sEq_sPi hR).mp heq).2.2 a ha
  rw [ha1, ha2] at h
  exact hne h

/-- Semantic types of each bound variable in a context `Γ` under valuation `ρ`. -/
@[expose] noncomputable def ctxTypes {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) : List VExpr → List H.Val → List H.Val
  | [], _ => []
  | A :: Γ, _ :: ρ => evalExpr H M v ρ A :: ctxTypes H M v Γ ρ
  | _ :: _, [] => []

theorem ctxTypes_length {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {Γ : List VExpr} {ρ1 ρ2 : List H.Val},
      CtxRel H M v Γ ρ1 ρ2 →
      (ctxTypes H M v Γ ρ1).length = Γ.length ∧
      ctxTypes H M v Γ ρ1 = ctxTypes H M v Γ ρ2
  | [], _, _, .nil => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, _ :: _, .cons hΓ hAeq _ _ => by
    obtain ⟨hl, heq⟩ := ctxTypes_length hΓ
    exact ⟨by simp [ctxTypes, hl], by simp [ctxTypes, hAeq, heq]⟩

theorem ctxTypes_vLookup {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {Γ : List VExpr} {k : Nat} {A : VExpr} {ρ1 ρ2 : List H.Val},
      VLookup Γ k A → CtxRel H M v Γ ρ1 ρ2 →
      ∃ hk : k < (ctxTypes H M v Γ ρ1).length,
        evalExpr H M v ρ1 A = (ctxTypes H M v Γ ρ1)[k]
  | _ :: _, 0, _, _ :: _, _ :: _, .zero, .cons _ _ _ _ =>
    ⟨Nat.zero_lt_succ _, by simp [ctxTypes, evalExpr_liftN1]⟩
  | _ :: _, k + 1, _, _ :: _, _ :: _, .succ hlk, .cons hΓ _ _ _ => by
    obtain ⟨hk, heq⟩ := ctxTypes_vLookup hlk hΓ
    exact ⟨Nat.succ_lt_succ hk, by simp [ctxTypes, evalExpr_liftN1, heq]⟩

/-- Recursive semantic subterm typing invariant for `.bvar`, `.const`, `.forallE`, and `.app`
(holds for every expression appearing in an `IsDefEqB` derivation!). -/
@[expose] noncomputable def SemTyped {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (env : VEnv) (M : ConstInterp H) (v : Nat → Nat) :
    List H.Val → List H.Val → List H.Val → VExpr → H.Val → Prop
  | _, _, ρT, .bvar i, T =>
    ∀ hi : i < ρT.length, T = ρT[i]
  | _, _, _, .const c ls, T =>
    match env.constants c with
    | some ci => T = evalExpr H M v [] (ci.type.instL ls)
    | none => True
  | ρ1, ρ2, ρT, .forallE A B, _ =>
    evalExpr H M v ρ1 A = evalExpr H M v ρ2 A ∧
    H.IsSetoid (evalExpr H M v ρ1 A) ∧
    ∀ x1 x2, H.sEq (evalExpr H M v ρ1 A) x1 x2 →
      ∃ T_B,
        (∃ y0 y1, H.mem y0 (H.car T_B) ∧ H.mem y1 (H.car T_B) ∧ ¬ H.sEq T_B y0 y1) ∧
        SemTyped H env M v (x1 :: ρ1) (x2 :: ρ2) (evalExpr H M v ρ1 A :: ρT) B T_B
  | ρ1, ρ2, ρT, .app f a, T =>
    ∃ A B, H.IsRespFam A B ∧
      T = B (evalExpr H M v ρ1 a) ∧
      H.sEq (H.sPi A B) (evalExpr H M v ρ1 f) (evalExpr H M v ρ2 f) ∧
      H.sEq A (evalExpr H M v ρ1 a) (evalExpr H M v ρ2 a) ∧
      SemTyped H env M v ρ1 ρ2 ρT f (H.sPi A B) ∧
      SemTyped H env M v ρ1 ρ2 ρT a A
  | _, _, _, _, _ => True

/-- Side invariant on `env`'s `defeqs` asserting `SemTyped` on `df.lhs` and `df.rhs` at `df.type`
(trivially `True` for every `.lam` defeq, and proved from `IsDefEqB` for `defn`!). -/
@[expose] noncomputable def DefEqSubtermOk {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : VEnv) (M : ConstInterp H) : Prop :=
  ∀ df us, env.defeqs df → us.length = df.uvars → bud.okDefEq df us →
    let v := fun i => us.getD i 0
    let T := evalExpr H M v [] df.type
    SemTyped H env M v [] [] [] df.lhs T ∧ SemTyped H env M v [] [] [] df.rhs T

theorem semTyped_symm {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {env : VEnv} {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {e : VExpr} {ρ1 ρ2 ρT : List H.Val} {T : H.Val},
      SemTyped H env M v ρ1 ρ2 ρT e T → SemTyped H env M v ρ2 ρ1 ρT e T
  | .bvar _, _, _, _, _, h => h
  | .sort _, _, _, _, _, _ => trivial
  | .const _ _, _, _, _, _, h => h
  | .lam _ _, _, _, _, _, _ => trivial
  | .forallE A B, ρ1, ρ2, ρT, _, ⟨hA, hAS, hB⟩ =>
    ⟨hA.symm, hA ▸ hAS, fun x1 x2 hx12 => by
      obtain ⟨T_B, h2B, hTB⟩ := hB x2 x1 (hAS.sEq_symm (hA ▸ hx12))
      exact ⟨T_B, h2B, hA ▸ semTyped_symm hTB⟩⟩
  | .app f a, ρ1, ρ2, ρT, _, ⟨A, B, hR, hT, hf, ha, hsf, hsa⟩ =>
    ⟨A, B, hR, hT.trans (hR.2.2 _ _ ha), (H.isSetoid_sPi_of_resp hR).sEq_symm hf,
      hR.1.sEq_symm ha, semTyped_symm hsf, semTyped_symm hsa⟩

theorem semTyped_liftN {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {env : VEnv} {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {e : VExpr} {ρ1a ρ1m ρ1b ρ2a ρ2m ρ2b ρTa ρTm ρTb : List H.Val} {T : H.Val},
      ρ1a.length = ρ2a.length → ρ1a.length = ρTa.length →
      ρ1m.length = ρ2m.length → ρ1m.length = ρTm.length →
      SemTyped H env M v (ρ1a ++ ρ1b) (ρ2a ++ ρ2b) (ρTa ++ ρTb) e T →
      SemTyped H env M v (ρ1a ++ ρ1m ++ ρ1b) (ρ2a ++ ρ2m ++ ρ2b) (ρTa ++ ρTm ++ ρTb)
        (e.liftN ρ1m.length ρ1a.length) T
  | .bvar i, ρ1a, ρ1m, ρ1b, _, _, _, ρTa, ρTm, ρTb, T, _, hTa, _, hTm, h => by
    simp only [VExpr.liftN]
    split
    · rename_i hige
      intro hi'
      have h1 : i < (ρTa ++ ρTb).length := by simp at hi' ⊢; omega
      have hget1 : (ρTa ++ ρTb)[i] = ρTb[i - ρTa.length]'(by simp at h1; omega) :=
        List.getElem_append_right (by omega)
      have hget2 : (ρTa ++ ρTm ++ ρTb)[i + ρ1m.length] = ρTb[i -
        ρTa.length]'(by simp at h1; omega) := by
        rw [List.getElem_append_right (by simp; omega)]
        congr 1; simp [hTm]; omega
      rw [hget2, ← hget1]
      exact h h1
    · rename_i hilt
      intro hi'
      have h1 : i < (ρTa ++ ρTb).length := by simp; omega
      have hget1 : (ρTa ++ ρTb)[i] = ρTa[i]'(by omega) := List.getElem_append_left (by omega)
      have hget2 : (ρTa ++ ρTm ++ ρTb)[i] = ρTa[i]'(by omega) := by
        have hlt : i < (ρTa ++ ρTm).length := by simp; omega
        rw [List.getElem_append_left hlt, List.getElem_append_left (by omega)]
      rw [hget2, ← hget1]
      exact h h1
  | .sort _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .const _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => h
  | .lam _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .forallE A B, ρ1a, ρ1m, ρ1b, ρ2a, ρ2m, ρ2b, ρTa, ρTm, ρTb, _, ha, hTa, hm, hTm, ⟨hA, hAS, hB⟩ =>
      by
    simp only [VExpr.liftN, SemTyped]
    have h1 := evalExpr_liftN H M v A ρ1a ρ1m ρ1b
    have h2 : evalExpr H M v (ρ2a ++ ρ2m ++ ρ2b) (A.liftN ρ1m.length ρ1a.length) =
        evalExpr H M v (ρ2a ++ ρ2b) A := by
      rw [ha, hm]; exact evalExpr_liftN H M v A ρ2a ρ2m ρ2b
    rw [h1, h2]
    refine ⟨hA, hAS, fun x1 x2 hx12 => ?_⟩
    obtain ⟨T_B, h2B, hTB⟩ := hB x1 x2 hx12
    exact ⟨T_B, h2B, semTyped_liftN (ρ1a := x1 :: ρ1a) (ρ1m := ρ1m) (ρ1b := ρ1b)
      (ρ2a := x2 :: ρ2a) (ρ2m := ρ2m) (ρ2b := ρ2b)
      (ρTa := evalExpr H M v (ρ1a ++ ρ1b) A :: ρTa) (ρTm := ρTm) (ρTb := ρTb)
      (by simp [ha]) (by simp [hTa]) hm hTm hTB⟩
  | .app f a, ρ1a, ρ1m, ρ1b, ρ2a, ρ2m, ρ2b, ρTa, ρTm, ρTb, _, ha, hTa, hm, hTm,
      ⟨A, B, hR, hT, hf, ha', hsf, hsa⟩ => by
    simp only [VExpr.liftN, SemTyped]
    have hf1 := evalExpr_liftN H M v f ρ1a ρ1m ρ1b
    have hf2 : evalExpr H M v (ρ2a ++ ρ2m ++ ρ2b) (f.liftN ρ1m.length ρ1a.length) =
        evalExpr H M v (ρ2a ++ ρ2b) f := by rw [ha, hm]; exact evalExpr_liftN H M v f ρ2a ρ2m ρ2b
    have ha1 := evalExpr_liftN H M v a ρ1a ρ1m ρ1b
    have ha2 : evalExpr H M v (ρ2a ++ ρ2m ++ ρ2b) (a.liftN ρ1m.length ρ1a.length) =
        evalExpr H M v (ρ2a ++ ρ2b) a := by rw [ha, hm]; exact evalExpr_liftN H M v a ρ2a ρ2m ρ2b
    rw [hf1, hf2, ha1, ha2]
    exact ⟨A, B, hR, hT, hf, ha', semTyped_liftN ha hTa hm hTm hsf,
      semTyped_liftN ha hTa hm hTm hsa⟩

theorem semTyped_inst {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {env : VEnv} {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {e e0 : VExpr} {ρ1a ρ1b ρ2a ρ2b ρTa ρTb : List H.Val} {A0 T : H.Val},
      ρ1a.length = ρ2a.length → ρ1a.length = ρTa.length →
      SemTyped H env M v (ρ1a ++ evalExpr H M v ρ1b e0 :: ρ1b)
        (ρ2a ++ evalExpr H M v ρ2b e0 :: ρ2b) (ρTa ++ A0 :: ρTb) e T →
      SemTyped H env M v ρ1b ρ2b ρTb e0 A0 →
      SemTyped H env M v (ρ1a ++ ρ1b) (ρ2a ++ ρ2b) (ρTa ++ ρTb) (e.inst e0 ρ1a.length) T
  | .bvar i, e0, ρ1a, ρ1b, ρ2a, ρ2b, ρTa, ρTb, A0, T, ha, hTa, h, he0 => by
    simp only [VExpr.inst]
    split
    · rename_i hilt
      intro hi'
      have h1 : i < (ρTa ++ A0 :: ρTb).length := by simp; omega
      have hget1 : (ρTa ++ A0 :: ρTb)[i] = ρTa[i]'(by omega) := List.getElem_append_left (by omega)
      have hget2 : (ρTa ++ ρTb)[i] = ρTa[i]'(by omega) := List.getElem_append_left (by omega)
      rw [hget2, ← hget1]; exact h h1
    · split
      · rename_i _ hieq
        have hlen : i < (ρTa ++ A0 :: ρTb).length := by simp [hieq, hTa]
        have hTeq : T = A0 := by
          have h0 := h hlen
          rw [List.getElem_append_right (by omega)] at h0
          have hsub : i - ρTa.length = 0 := by omega
          simpa [hsub] using h0
        rw [hTeq]
        have hl := semTyped_liftN (e := e0) (ρ1a := []) (ρ1m := ρ1a) (ρ1b := ρ1b)
          (ρ2a := []) (ρ2m := ρ2a) (ρ2b := ρ2b) (ρTa := []) (ρTm := ρTa) (ρTb := ρTb)
          rfl rfl ha hTa he0
        simpa using hl
      · rename_i hige hine
        intro hi'
        have h1 : i < (ρTa ++ A0 :: ρTb).length := by simp at hi' ⊢; omega
        have hget1 : (ρTa ++ A0 :: ρTb)[i] = ρTb[i - 1 - ρTa.length]'(by simp at hi'; omega) := by
          rw [List.getElem_append_right (by omega)]
          have hidx : i - ρTa.length = (i - 1 - ρTa.length) + 1 := by omega
          simp [hidx]
        have hget2 : (ρTa ++ ρTb)[i - 1] = ρTb[i - 1 - ρTa.length]'(by simp at hi'; omega) :=
          List.getElem_append_right (by omega)
        rw [hget2, ← hget1]; exact h h1
  | .sort _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .const _ _, _, _, _, _, _, _, _, _, _, _, _, h, _ => h
  | .lam _ _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .forallE A B, e0, ρ1a, ρ1b, ρ2a, ρ2b, ρTa, ρTb, A0, _, ha, hTa, ⟨hA, hAS, hB⟩, he0 => by
    simp only [VExpr.inst, SemTyped]
    have h1 := evalExpr_inst H M v A e0 ρ1a ρ1b
    have h2 : evalExpr H M v (ρ2a ++ ρ2b) (A.inst e0 ρ1a.length) =
        evalExpr H M v (ρ2a ++ evalExpr H M v ρ2b e0 :: ρ2b) A := by
      rw [ha]; exact evalExpr_inst H M v A e0 ρ2a ρ2b
    rw [h1, h2]
    refine ⟨hA, hAS, fun x1 x2 hx12 => ?_⟩
    obtain ⟨T_B, h2B, hTB⟩ := hB x1 x2 hx12
    exact ⟨T_B, h2B, semTyped_inst (ρ1a := x1 :: ρ1a) (ρ1b := ρ1b) (ρ2a := x2 :: ρ2a) (ρ2b := ρ2b)
      (ρTa := evalExpr H M v (ρ1a ++ evalExpr H M v ρ1b e0 :: ρ1b) A :: ρTa) (ρTb := ρTb)
      (by simp [ha]) (by simp [hTa]) hTB he0⟩
  | .app f a, e0, ρ1a, ρ1b, ρ2a, ρ2b, ρTa, ρTb, A0, _, ha, hTa,
      ⟨A, B, hR, hT, hf, ha', hsf, hsa⟩, he0 => by
    simp only [VExpr.inst, SemTyped]
    have hf1 := evalExpr_inst H M v f e0 ρ1a ρ1b
    have hf2 : evalExpr H M v (ρ2a ++ ρ2b) (f.inst e0 ρ1a.length) =
        evalExpr H M v (ρ2a ++ evalExpr H M v ρ2b e0 :: ρ2b) f := by
      rw [ha]; exact evalExpr_inst H M v f e0 ρ2a ρ2b
    have ha1 := evalExpr_inst H M v a e0 ρ1a ρ1b
    have ha2 : evalExpr H M v (ρ2a ++ ρ2b) (a.inst e0 ρ1a.length) =
        evalExpr H M v (ρ2a ++ evalExpr H M v ρ2b e0 :: ρ2b) a := by
      rw [ha]; exact evalExpr_inst H M v a e0 ρ2a ρ2b
    rw [hf1, hf2, ha1, ha2]
    exact ⟨A, B, hR, hT, hf, ha', semTyped_inst ha hTa hsf he0, semTyped_inst ha hTa hsa he0⟩

theorem semTyped_closed0_instL {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {env : VEnv} {M : ConstInterp H} {U : Nat} {v : Nat → Nat} {ls : List VLevel}
    (hlenLs : ls.length = U) :
    ∀ {e : VExpr} {ρ1 ρ2 ρT : List H.Val} {T : H.Val},
      e.WF U 0 →
      SemTyped H env M (fun i => (ls.map (VLevel.eval v)).getD i 0) [] [] [] e T →
      SemTyped H env M v ρ1 ρ2 ρT (e.instL ls) T := by
  let vLs := fun i => (ls.map (VLevel.eval v)).getD i 0
  have hlEval : ∀ l : VLevel, l.WF U → (l.inst ls).eval v = l.eval vLs := by
    intro l hlw
    induction l with
    | zero => rfl
    | succ a ih => simp [VLevel.inst, VLevel.eval, ih hlw]
    | max a b iha ihb => simp [VLevel.inst, VLevel.eval, iha hlw.1, ihb hlw.2]
    | imax a b iha ihb => simp [VLevel.inst, VLevel.eval, iha hlw.1, ihb hlw.2]
    | param i =>
      have hi : i < ls.length := hlenLs ▸ hlw
      simp only [VLevel.inst, VLevel.eval, vLs, List.getD, List.getElem?_eq_getElem hi,
        List.getElem?_map, Option.map_some, Option.getD_some]
  have hgen : ∀ {e : VExpr} {ρ1a ρ1b ρ2a ρ2b ρTa ρTb : List H.Val} {T : H.Val},
      ρ1a.length = ρ2a.length → ρ1a.length = ρTa.length →
      e.LevelWF U → e.ClosedN ρ1a.length →
      SemTyped H env M vLs ρ1a ρ2a ρTa e T →
      SemTyped H env M v (ρ1a ++ ρ1b) (ρ2a ++ ρ2b) (ρTa ++ ρTb) (e.instL ls) T := by
    intro e
    induction e with
    | bvar i =>
      intro ρ1a _ _ _ ρTa ρTb T _ hTa _ hcl h hi'
      have h1 : i < ρTa.length := by rw [← hTa]; exact hcl
      rw [List.getElem_append_left h1]
      exact h h1
    | sort _ => intros; trivial
    | const c ls' =>
      intro _ _ _ _ _ _ T _ _ hlwf _ h
      simp only [VExpr.instL, SemTyped] at h ⊢
      cases hc : env.constants c with
      | none => trivial
      | some ci =>
        rw [hc] at h
        dsimp only at h ⊢
        rw [h, evalExpr_instL, evalExpr_instL]
        have hmapEq : (ls'.map (VLevel.inst ls)).map (VLevel.eval v) = ls'.map (VLevel.eval vLs) :=
          by
          rw [List.map_map]
          exact List.map_congr_left fun l hl => hlEval l (hlwf l hl)
        have hfunEq : (fun (i : Nat) => ((ls'.map (VLevel.inst ls)).getD i .zero).eval v) =
            (fun (i : Nat) => (ls'.getD i .zero).eval vLs) := by
          funext i
          have h1 : ((ls'.map (VLevel.inst ls)).map (VLevel.eval v)).getD i 0 =
              ((ls'.map (VLevel.inst ls)).getD i .zero).eval v := by
            simp only [List.getD, List.getElem?_map]; cases ls'[i]? <;> rfl
          have h2 : (ls'.map (VLevel.eval vLs)).getD i 0 = (ls'.getD i .zero).eval vLs := by
            simp only [List.getD, List.getElem?_map]; cases ls'[i]? <;> rfl
          rw [← h1, ← h2, hmapEq]
        rw [hfunEq]
    | lam _ _ => intros; trivial
    | forallE A B _ ihB =>
      intro ρ1a ρ1b ρ2a ρ2b ρTa ρTb _ hlen hTa hlwf hcl ⟨hA, hAS, hB⟩
      have hconv : ∀ (ρa ρb : List H.Val), A.ClosedN ρa.length →
          evalExpr H M v (ρa ++ ρb) (A.instL ls) = evalExpr H M vLs ρa A := fun ρa ρb hc => by
        rw [evalExpr_closedN H M v (VExpr.closedN_instL hc), evalExpr_instL]
        exact evalExpr_levelWF H M hlwf.1 (fun i _ => by
          simp only [vLs, List.getD, List.getElem?_map]; cases ls[i]? <;> rfl) ρa
      simp only [VExpr.instL, SemTyped]
      rw [hconv ρ1a ρ1b hcl.1, hconv ρ2a ρ2b (hlen ▸ hcl.1)]
      refine ⟨hA, hAS, fun x1 x2 hx12 => ?_⟩
      obtain ⟨T_B, h2B, hTB⟩ := hB x1 x2 hx12
      exact ⟨T_B, h2B, ihB (ρ1a := x1 :: ρ1a) (ρ1b := ρ1b) (ρ2a := x2 :: ρ2a) (ρ2b := ρ2b)
        (ρTa := evalExpr H M vLs ρ1a A :: ρTa) (ρTb := ρTb)
        (by simp [hlen]) (by simp [hTa]) hlwf.2 hcl.2 hTB⟩
    | app f a ihf iha =>
      intro ρ1a ρ1b ρ2a ρ2b ρTa ρTb T hlen hTa hlwf hcl ⟨A, B, hR, hT, hf, ha, hsf, hsa⟩
      have hconv : ∀ (x : VExpr), x.LevelWF U → ∀ (ρa ρb : List H.Val), x.ClosedN ρa.length →
          evalExpr H M v (ρa ++ ρb) (x.instL ls) = evalExpr H M vLs ρa x := fun x hxw ρa ρb hc => by
        rw [evalExpr_closedN H M v (VExpr.closedN_instL hc), evalExpr_instL]
        exact evalExpr_levelWF H M hxw (fun i _ => by
          simp only [vLs, List.getD, List.getElem?_map]; cases ls[i]? <;> rfl) ρa
      simp only [VExpr.instL, SemTyped]
      rw [hconv f hlwf.1 ρ1a ρ1b hcl.1, hconv f hlwf.1 ρ2a ρ2b (hlen ▸ hcl.1),
        hconv a hlwf.2 ρ1a ρ1b hcl.2, hconv a hlwf.2 ρ2a ρ2b (hlen ▸ hcl.2)]
      exact ⟨A, B, hR, hT, hf, ha, ihf hlen hTa hlwf.1 hcl.1 hsf, iha hlen hTa hlwf.2 hcl.2 hsa⟩
  intro e ρ1 ρ2 ρT T hwf hsem
  exact hgen (ρ1a := []) (ρ1b := ρ1) (ρ2a := []) (ρ2b := ρ2) (ρTa := []) (ρTb := ρT)
    rfl rfl hwf.1 hwf.2 hsem

/-- Every `IsDefEqB` derivation establishes `SemTyped` on both `e1` and `e2` at `evalExpr T`! -/
theorem IsDefEqB.semTyped {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H}
    (hcl : env.Closed) (hM : EnvModel H bud env M) (hsub : DefEqSubtermOk H bud env M)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqB InBound bud env U v Γ e1 e2 T)
    {ρ1 ρ2 : List H.Val} (hρ : CtxRel H M v Γ ρ1 ρ2) :
    SemTyped H env M v ρ1 ρ2 (ctxTypes H M v Γ ρ1) e1 (evalExpr H M v ρ1 T) ∧
    SemTyped H env M v ρ1 ρ2 (ctxTypes H M v Γ ρ1) e2 (evalExpr H M v ρ1 T) := by
  induction h generalizing ρ1 ρ2 with
  | bvar hlk =>
    obtain ⟨_, heq⟩ := ctxTypes_vLookup hlk hρ
    exact ⟨fun _ => heq, fun _ => heq⟩
  | @symm _ e1 e2 T h1 ih =>
    have hsd := h1.sound hcl hM hρ
    obtain ⟨h1', h2'⟩ := ih hρ.symm
    have hct := (ctxTypes_length hρ).2
    rw [← hct, ← hsd.1] at h1' h2'
    exact ⟨semTyped_symm h2', semTyped_symm h1'⟩
  | trans _ _ ih1 ih2 =>
    exact ⟨(ih1 hρ).1, (ih2 hρ).2⟩
  | sortDF _ _ _ _ => exact ⟨trivial, trivial⟩
  | @constDF _ name ci ls1 ls2 hc _ _ _ _ hequiv _ =>
    have hclC := (hcl.1 name ci hc).2
    have heq1 : evalExpr H M v ρ1 (ci.type.instL ls1) = evalExpr H M v [] (ci.type.instL ls1) := by
      have h0 := evalExpr_closedN H M v (ρ := []) (ρ' := ρ1)
        (VExpr.closedN_instL (ls := ls1) hclC)
      simpa using h0
    have hmap : ls1.map (VLevel.eval v) = ls2.map (VLevel.eval v) := by
      suffices ∀ {a b : List VLevel}, VLevel.ListEquiv a b →
          a.map (VLevel.eval v) = b.map (VLevel.eval v) from this hequiv
      intro a b hq
      induction hq with
      | nil => rfl
      | cons heq _ ih => simp [List.map_cons, heq v, ih]
    have h12 : evalExpr H M v [] (ci.type.instL ls1) = evalExpr H M v [] (ci.type.instL ls2) := by
      rw [evalExpr_instL, evalExpr_instL]
      have hfn : (fun i => (ls1.getD i .zero).eval v) = (fun i => (ls2.getD i .zero).eval v) := by
        funext i
        have h1 : (ls1.map (VLevel.eval v)).getD i 0 = (ls1.getD i .zero).eval v := by
          simp only [List.getD, List.getElem?_map]; cases ls1[i]? <;> rfl
        have h2 : (ls2.map (VLevel.eval v)).getD i 0 = (ls2.getD i .zero).eval v := by
          simp only [List.getD, List.getElem?_map]; cases ls2[i]? <;> rfl
        rw [← h1, ← h2, hmap]
      rw [hfn]
    exact ⟨by simp [SemTyped, hc, heq1], by simp [SemTyped, hc, heq1, h12]⟩
  | @appDF _ f1 f2 a1 a2 A B hf ha ihf iha =>
    obtain ⟨hf1, hf2⟩ := ihf hρ
    obtain ⟨ha1, ha2⟩ := iha hρ
    have hfsd1 := hf.sound hcl hM hρ.refl_left
    have hfsd2 := hf.sound hcl hM hρ.refl_right
    have hfsd := hf.sound hcl hM hρ
    have hasd := ha.sound hcl hM hρ
    have hasd1 := ha.sound hcl hM hρ.refl_left
    have hasd2 := ha.sound hcl hM hρ.refl_right
    have hR := H.isSetoid_sPi_iff.mp hfsd.2.1
    have hf11 : H.sEq (H.sPi (evalExpr H M v ρ1 A) fun x => evalExpr H M v (x :: ρ1) B)
        (evalExpr H M v ρ1 f1) (evalExpr H M v ρ2 f1) :=
      hfsd.2.1.sEq_trans hfsd.2.2 (hfsd.2.1.sEq_symm (hfsd.1 ▸ hfsd2.2.2))
    have hf22 : H.sEq (H.sPi (evalExpr H M v ρ1 A) fun x => evalExpr H M v (x :: ρ1) B)
        (evalExpr H M v ρ1 f2) (evalExpr H M v ρ2 f2) :=
      hfsd.2.1.sEq_trans (hfsd.2.1.sEq_symm hfsd1.2.2) hfsd.2.2
    have ha11 : H.sEq (evalExpr H M v ρ1 A) (evalExpr H M v ρ1 a1) (evalExpr H M v ρ2 a1) :=
      hasd.2.1.sEq_trans hasd.2.2 (hasd.2.1.sEq_symm (hasd.1 ▸ hasd2.2.2))
    have ha22 : H.sEq (evalExpr H M v ρ1 A) (evalExpr H M v ρ1 a2) (evalExpr H M v ρ2 a2) :=
      hasd.2.1.sEq_trans (hasd.2.1.sEq_symm hasd1.2.2) hasd.2.2
    have hBeq : evalExpr H M v (evalExpr H M v ρ1 a1 :: ρ1) B =
        evalExpr H M v (evalExpr H M v ρ1 a2 :: ρ1) B := hR.2.2 _ _ hasd1.2.2
    rw [evalExpr_inst0]
    exact ⟨⟨_, _, hR, rfl, hf11, ha11, hf1, ha1⟩, ⟨_, _, hR, hBeq, hf22, ha22, hf2, ha2⟩⟩
  | lamDF _ _ _ _ _ => exact ⟨trivial, trivial⟩
  | @forallEDF _ A1 A2 B1 B2 u w hBu hBw hA _ _ ihB =>
    have hAsd := (hA.sound hcl hM hρ).2.2
    rw [evalExpr_sort_inBound H M v ρ1 u hBu, H.sEq_USetoid] at hAsd
    have hAsd1 := (hA.sound hcl hM hρ.refl_left).2.2
    rw [evalExpr_sort_inBound H M v ρ1 u hBu, H.sEq_USetoid] at hAsd1
    have hAsd2 := (hA.sound hcl hM hρ.refl_right).2.2
    rw [evalExpr_sort_inBound H M v ρ2 u hBu, H.sEq_USetoid] at hAsd2
    have hA1S := H.isSetoid_of_mem_USetoid hAsd.1
    have hA1Eq : evalExpr H M v ρ1 A1 = evalExpr H M v ρ2 A1 := hAsd.2.trans hAsd2.2.symm
    have hA2Eq : evalExpr H M v ρ1 A2 = evalExpr H M v ρ2 A2 := hAsd1.2.symm.trans hAsd.2
    have h2w : ∃ y0 y1, H.mem y0 (H.car (H.USetoid (w.eval v) hBw)) ∧
        H.mem y1 (H.car (H.USetoid (w.eval v) hBw)) ∧
        ¬ H.sEq (H.USetoid (w.eval v) hBw) y0 y1 := uSetoid_two_distinct hBw
    refine ⟨⟨hA1Eq, hA1S, fun x1 x2 hx12 => ?_⟩,
      ⟨hA2Eq, hAsd1.2 ▸ hA1S, fun x1 x2 hx12 => ?_⟩⟩
    · have h1 := (ihB (.cons hρ hA1Eq hA1S hx12)).1
      rw [evalExpr_sort_inBound H M v _ w hBw] at h1
      exact ⟨_, h2w, h1⟩
    · have h2 := (ihB (.cons hρ hA1Eq hA1S (hAsd1.2.symm ▸ hx12))).2
      rw [evalExpr_sort_inBound H M v _ w hBw] at h2
      exact ⟨_, h2w, by simpa [ctxTypes, hAsd1.2] using h2⟩
  | @defeq _ _ _ A B u hBu hAB _ _ ihe =>
    have hABsd := (hAB.sound hcl hM hρ.refl_left).2.2
    rw [evalExpr_sort_inBound H M v ρ1 u hBu, H.sEq_USetoid] at hABsd
    rw [← hABsd.2]; exact ihe hρ
  | @beta _ A b a B u hBu hA hb ha _ ihb iha =>
    have hAsd := (hA.sound hcl hM hρ).2.2
    rw [evalExpr_sort_inBound H M v ρ1 u hBu, H.sEq_USetoid] at hAsd
    have hAS := H.isSetoid_of_mem_USetoid hAsd.1
    have hasd := ha.sound hcl hM hρ
    have hbs := (ihb (.cons hρ hAsd.2 hAS hasd.2.2)).1
    have has := (iha hρ).1
    have hlamSd := (IsDefEqB.lamDF hBu hA hb).sound hcl hM hρ
    have hR := H.isSetoid_sPi_iff.mp hlamSd.2.1
    rw [evalExpr_inst0]
    refine ⟨⟨_, _, hR, rfl, hlamSd.2.2, hasd.2.2, trivial, has⟩, ?_⟩
    exact semTyped_inst (ρ1a := []) (ρ2a := []) (ρTa := []) rfl rfl hbs has
  | eta _ _ _ ihf _ => exact ⟨trivial, (ihf hρ).1⟩
  | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨(ih1 hρ).1, (ih2 hρ).1⟩
  | @extra _ df ls hdf hlen _ hok =>
    have hwf := hcl.2 df hdf
    have hmlen : (ls.map (VLevel.eval v)).length = df.uvars := by simp [hlen]
    obtain ⟨hl, hr⟩ := hsub df (ls.map (VLevel.eval v)) hdf hmlen hok
    have hTeq : evalExpr H M v ρ1 (df.type.instL ls) =
        evalExpr H M (fun i => (ls.map (VLevel.eval v)).getD i 0) [] df.type := by
      have hc := evalExpr_closedN H M v (ρ := []) (ρ' := ρ1)
        (VExpr.closedN_instL (ls := ls) hwf.2.2.2)
      simp only [List.nil_append] at hc
      rw [hc, evalExpr_instL]
      exact evalExpr_levelWF H M hwf.2.2.1 (fun i _ => by
        simp only [List.getD, List.getElem?_map]; cases ls[i]? <;> rfl) []
    rw [hTeq]
    exact ⟨semTyped_closed0_instL hlen hwf.1 hl, semTyped_closed0_instL hlen hwf.2.1 hr⟩

/-- Peeling `SemTyped` across `VExpr.foralls tele body` gives `TeleRel` agreement and `SemTyped`
on `body`! -/
theorem semTyped_foralls_teleRel {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {env : VEnv} {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {tele : List VExpr} {body : VExpr} {ρ1 ρ2 ρT : List H.Val} {T : H.Val},
      (∃ y0 y1, H.mem y0 (H.car T) ∧ H.mem y1 (H.car T) ∧ ¬ H.sEq T y0 y1) →
      SemTyped H env M v ρ1 ρ2 ρT (VExpr.foralls tele body) T →
      ∀ {xs : List H.Val}, TeleRel H M v ρ2 ρ2 tele xs xs →
        TeleRel H M v ρ1 ρ2 tele xs xs ∧
        ∃ ρT' T_b,
          (∃ y0 y1, H.mem y0 (H.car T_b) ∧ H.mem y1 (H.car T_b) ∧ ¬ H.sEq T_b y0 y1) ∧
          SemTyped H env M v (xs.reverse ++ ρ1) (xs.reverse ++ ρ2) ρT' body T_b
  | [], _, _, _, ρT, T, h2T, hsem, xs, hxs => by cases hxs; exact ⟨.nil, ρT, T, h2T, hsem⟩
  | A :: rest, body, ρ1, ρ2, ρT, _, _, ⟨hAeq, hAS, hB⟩, xs, hxs => by
    cases hxs with
    | @cons _ _ _ _ x _ ys _ _ _ hx htl =>
      have hx1 : H.sEq (evalExpr H M v ρ1 A) x x := hAeq.symm ▸ hx
      obtain ⟨T_B, h2B, hTB⟩ := hB x x hx1
      obtain ⟨htl', ρT', T_b, h2b, hbody⟩ := semTyped_foralls_teleRel h2B hTB htl
      exact ⟨.cons hAeq hAS hx1 htl', ρT', T_b, h2b,
        by simpa [List.reverse_cons, List.append_assoc] using hbody⟩

/-- Peeling `SemTyped` across `VExpr.apps f args` when the head `f` has a `curriedPi` type over
a well-formed telescope `tele` and the final result type `T_end` has two non-equivalent elements
extracts full `TeleRel` on `args`! -/
theorem semTyped_apps_teleRel {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {U : Nat} {v : Nat → Nat}
    (hcl : env.Closed) (hM : EnvModel H bud env M) :
    ∀ {args tele Γ0 : List VExpr} {f : VExpr} {ρ1 ρ2 ρT ρ0a ρ0b : List H.Val}
      {retTy : List H.Val → H.Val} {T_end : H.Val},
      args.length = tele.length →
      VTelescopeWFB InBound bud env U v Γ0 tele →
      CtxRel H M v Γ0 ρ0a ρ0b →
      SemTyped H env M v ρ1 ρ2 ρT (VExpr.apps f args) T_end →
      (∀ T_f, SemTyped H env M v ρ1 ρ2 ρT f T_f → T_f = curriedPi H M v ρ0a tele retTy) →
      H.IsSetoid (curriedPi H M v ρ0a tele retTy) →
      (∃ y0 y1, H.mem y0 (H.car T_end) ∧ H.mem y1 (H.car T_end) ∧ ¬ H.sEq T_end y0 y1) →
      TeleRel H M v ρ0a ρ0b tele (args.map (evalExpr H M v ρ1)) (args.map (evalExpr H M v ρ2)) := by
  intro args
  induction args with
  | nil =>
    intro tele _ _ _ _ _ _ _ _ _ hlen _ _ _ _ _ _
    cases tele with
    | nil => exact .nil
    | cons _ _ => cases hlen
  | cons a as ih =>
    intro tele Γ0 f ρ1 ρ2 ρT ρ0a ρ0b retTy T_end hlen ht hΓ0 hsem hfTy hcurS h2end
    cases ht with
    | nil => cases hlen
    | @cons _ A0 u rest hBu hA0 hrest =>
      have hlen' : as.length = rest.length := Nat.succ.inj hlen
      have hpull : ∀ (bs : List VExpr) (g : VExpr) (Te : H.Val),
          SemTyped H env M v ρ1 ρ2 ρT (VExpr.apps g bs) Te →
          (∃ y0 y1, H.mem y0 (H.car Te) ∧ H.mem y1 (H.car Te) ∧ ¬ H.sEq Te y0 y1) →
          ∃ Tg, SemTyped H env M v ρ1 ρ2 ρT g Tg ∧
            (∃ y0 y1, H.mem y0 (H.car Tg) ∧ H.mem y1 (H.car Tg) ∧ ¬ H.sEq Tg y0 y1) := by
        intro bs
        induction bs with
        | nil => intro g Te hs h2; exact ⟨Te, hs, h2⟩
        | cons b bs' ihb =>
          intro g Te hs h2
          obtain ⟨Tgb, hgb, h2gb⟩ := ihb (.app g b) Te hs h2
          obtain ⟨A, B, hR, hT, hfg, hag, hsg, _⟩ := hgb
          refine ⟨H.sPi A B, hsg, sPi_two_distinct hR
            ((H.isSetoid_sPi_of_resp hR).sEq_mem_left hfg) (hR.1.sEq_mem_left hag) (hT ▸ h2gb)⟩
      obtain ⟨Tfa, hfa, h2fa⟩ := hpull as (.app f a) T_end hsem h2end
      obtain ⟨A1, B1, hR1, hTfa, hfg, ha12, hsf, _⟩ := hfa
      have hPiEq : H.sPi A1 B1 = curriedPi H M v ρ0a (A0 :: rest) retTy := hfTy _ hsf
      have hR0 : H.IsRespFam (evalExpr H M v ρ0a A0)
          (fun x => curriedPi H M v (x :: ρ0a) rest retTy) :=
        H.isSetoid_sPi_iff.mp (by simpa [curriedPi] using hcurS)
      obtain ⟨ha0, hclass, hBeq⟩ := sPi_inj_at_point hR1 hR0 hPiEq
        ((H.isSetoid_sPi_of_resp hR1).sEq_mem_left hfg)
        (hR1.1.sEq_mem_left ha12) (hTfa ▸ h2fa)
      have ha12_0 : H.sEq (evalExpr H M v ρ0a A0) (evalExpr H M v ρ1 a) (evalExpr H M v ρ2 a) :=
        (hclass _).mp ha12
      have hTfa_eq : ∀ T', SemTyped H env M v ρ1 ρ2 ρT (.app f a) T' →
          T' = curriedPi H M v (evalExpr H M v ρ1 a :: ρ0a) rest retTy := by
        intro T' ⟨A', B', hR', hT', hfg', _, hsf', _⟩
        have hPiEq' : H.sPi A' B' = curriedPi H M v ρ0a (A0 :: rest) retTy := hfTy _ hsf'
        have h2_0 : ∃ y0 y1,
            H.mem y0 (H.car (curriedPi H M v (evalExpr H M v ρ1 a :: ρ0a) rest retTy)) ∧
            H.mem y1 (H.car (curriedPi H M v (evalExpr H M v ρ1 a :: ρ0a) rest retTy)) ∧
            ¬ H.sEq (curriedPi H M v (evalExpr H M v ρ1 a :: ρ0a) rest retTy) y0 y1 := by
          rw [← hBeq, ← hTfa]; exact h2fa
        have hg0_0 : H.mem (evalExpr H M v ρ1 f) (H.car (H.sPi (evalExpr H M v ρ0a A0)
            (fun x => curriedPi H M v (x :: ρ0a) rest retTy))) := by
          change H.mem (evalExpr H M v ρ1 f) (H.car (curriedPi H M v ρ0a (A0 :: rest) retTy))
          rw [← hPiEq']; exact (H.isSetoid_sPi_of_resp hR').sEq_mem_left hfg'
        exact hT'.trans (sPi_inj_at_point hR0 hR' hPiEq'.symm hg0_0 ha0 h2_0).2.2.symm
      have hA0sd := (hA0.sound hcl hM hΓ0).2.2
      rw [evalExpr_sort_inBound H M v ρ0a u hBu, H.sEq_USetoid] at hA0sd
      have hΓ0' : CtxRel H M v (A0 :: Γ0) (evalExpr H M v ρ1 a :: ρ0a)
          (evalExpr H M v ρ2 a :: ρ0b) := .cons hΓ0 hA0sd.2 hR0.1 ha12_0
      have htl := ih hlen' hrest hΓ0' hsem hTfa_eq (hR0.2.1 _ ha0) h2end
      exact .cons hA0sd.2 hR0.1 ha12_0 htl

end

end LeanQbe.T.Examples.LeanKernel.Spec.Model
