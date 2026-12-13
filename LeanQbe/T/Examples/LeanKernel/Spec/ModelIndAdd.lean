/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.ModelIndStruct

/-!
# Final Inductive Extension Preservation (`LeanKernel/Spec/ModelIndAdd`)

Completes all remaining synthesized `VDefEq` rules and full `EnvModel` / `DefEqSubtermOk` /
`EnvUsesOnlyDeclared` preservation across `VInductDecl.addInduct` (`0` `sorry`, `<= std3`):
- `projRedDefEqs_ok`: every `df ∈ decl.projRedDefEqs` holds semantically,
- `structEtaDefEq_ok`: if `decl.structEtaDefEq? = some df`, then `df` holds semantically,
- `unitEqDefEq_ok`: if `decl.unitEqDefEq? = some df`, then `df` holds semantically,
- `envUsesOnlyDeclared_addInduct`, `defEqSubtermOk_addInduct`, `envModel_addInduct`, and
  canonical semantic hook preservation/establishment for `False`, `Eq`, `Iff`, `Nonempty`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.Model

open LeanQbe.T.Examples.LeanKernel.Spec

public section

/-! ## 1. Projection Reduction (`projRedDefEqs_ok`) & Structure-$\eta$ (`structEtaDefEq_ok`) -/

private theorem getD_append_left' {α : Type _} (l1 l2 : List α) (d : α) {i : Nat}
    (hi : i < l1.length) : (l1 ++ l2).getD i d = l1.getD i d := by
  simp only [List.getD, List.getElem?_append_left hi]

/-- Helper: `evalExpr` of `mkStructProj ... s i` equals `nrRev.reverse[i]`. -/
theorem evalExpr_mkStructProj {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us.length = decl.uvars) (hok : okInd us)
    {it : VInductType} {c : VInductCtor}
    (hts : decl.types = [it]) (hidxs : it.indices = []) (hcs : it.ctors = [c])
    (hnoRec : decl.isRec = false) (hle : decl.largeElim = true)
    {ps : List H.Val} (hps : TeleRel H M (fun i => us.getD i 0) [] [] decl.params ps ps)
    {i : Nat} (hi : i < c.fields.length)
    (ρ : List H.Val) (pExprs : List VExpr) (sExpr : VExpr) (s : H.Val) (nrRev : List H.Val)
    (hpEv : ∀ extra : List H.Val,
      (pExprs.map fun p => p.liftN extra.length 0).map
        (evalExpr H (addInductInterp H M decl) (fun k => us.getD k 0) (extra ++ ρ)) = ps)
    (hsEv : evalExpr H (addInductInterp H M decl) (fun k => us.getD k 0) ρ sExpr = s)
    (hsMem : H.mem s (H.car (indFamilyX H M decl 0 us ps.reverse [])))
    (hnr : ValidNR H M decl (fun k => us.getD k 0)
      (canonTele H M (fun k => us.getD k 0) [] decl.params ps).reverse c nrRev)
    (hStruct : if decl.level.eval (fun k => us.getD k 0) = 0 then True
      else s = H.pair (H.pair (H.pair (H.natVal 0) (H.natVal 0)) (encodeList H nrRev)) H.empty) :
    evalExpr H (addInductInterp H M decl) (fun k => us.getD k 0) ρ
      (mkStructProj it.name c.fields c.fieldSorts pExprs decl.indLvls sExpr i) =
      nrRev.reverse[i]'(by rw [List.length_reverse, hnr.1]; exact hi) := by
  have h1 := evalExpr_mkStructProjs hcl huses hM hsub hwfb hlen hok hts hidxs hcs hnoRec hle hps
    (i + 1) hi ρ pExprs sExpr s nrRev hpEv hsEv hsMem hnr hStruct
  have hiRev : i < nrRev.reverse.length := by rw [List.length_reverse, hnr.1]; exact hi
  have hprev := evalExpr_mkStructProjs hcl huses hM hsub hwfb hlen hok hts hidxs hcs hnoRec hle hps
    i (Nat.le_of_lt hi) ρ pExprs sExpr s nrRev hpEv hsEv hsMem hnr hStruct
  simp only [mkStructProjs, List.map_append, List.map_singleton, hprev] at h1
  rw [List.take_succ_eq_append_getElem hiRev] at h1
  have h2 := List.append_cancel_left h1
  injection h2

/-- Helper: `bvars P off` shifted by `extra.length` evaluates to `ps` in `extra ++ mid ++
ps.reverse`. -/
private theorem evalExpr_bvars_liftN_ps {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) {P off : Nat} {mid ps : List H.Val}
    (hmid : mid.length = off) (hps : ps.length = P) (extra : List H.Val) :
    ((VExpr.bvars P off).map fun p => p.liftN extra.length 0).map
      (evalExpr H M v (extra ++ (mid ++ ps.reverse))) = ps := by
  have hmap : ∀ n, (VExpr.bvars n off).map (fun p => p.liftN extra.length 0) =
      VExpr.bvars n (off + extra.length) := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [VExpr.bvars, List.map_cons, VExpr.liftN, Nat.zero_le, ↓reduceIte, ih]
      congr 2; omega
  rw [hmap P, evalExpr_bvars H M v _ _ _ (by simp [hmid, hps]; omega)]
  have hst : extra ++ (mid ++ ps.reverse) = (extra ++ mid) ++ ps.reverse := by
    simp only [List.append_assoc]
  rw [hst, List.drop_left' (by rw [List.length_append, hmid, Nat.add_comm]),
    List.take_of_length_le (by rw [List.length_reverse, hps]; exact Nat.le_refl _),
    List.reverse_reverse]

/-- Semantic soundness of all projection-reduction `VDefEq`s (`df ∈ decl.projRedDefEqs`)! -/
theorem projRedDefEqs_ok {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {df : VDefEq} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hdf : df ∈ decl.projRedDefEqs)
    (hlen : us.length = df.uvars)
    (hok : okInd us) :
    let v := fun i => us.getD i 0
    let M_rec := addInductInterp H M decl
    H.IsSetoid (evalExpr H M_rec v [] df.type) ∧
    H.sEq (evalExpr H M_rec v [] df.type)
      (evalExpr H M_rec v [] df.lhs) (evalExpr H M_rec v [] df.rhs) := by
  intro v M_rec
  unfold VInductDecl.projRedDefEqs at hdf
  cases hcond : (decl.isNonRecStruct && decl.largeElim) with
  | false => simp [hcond] at hdf
  | true =>
    simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdf
    rw [Bool.and_eq_true] at hcond
    obtain ⟨hNonRecS, hle⟩ := hcond
    cases hts : decl.types with
    | nil => rw [hts] at hdf; cases hdf
    | cons it rest =>
      cases rest with
      | cons _ _ => rw [hts] at hdf; cases hdf
      | nil =>
        rw [hts] at hdf
        dsimp only at hdf
        cases hcs : it.ctors with
        | nil => rw [hcs] at hdf; cases hdf
        | cons c restC =>
          cases restC with
          | cons _ _ => rw [hcs] at hdf; cases hdf
          | nil =>
            rw [hcs] at hdf
            dsimp only at hdf
            obtain ⟨i, hiR, rfl⟩ := List.mem_map.mp hdf
            have hi : i < c.fields.length := List.mem_range.mp hiR
            have hnoRec : decl.isRec = false := by
              unfold VInductDecl.isNonRecStruct at hNonRecS
              rw [Bool.and_eq_true] at hNonRecS
              exact Bool.eq_false_iff.mpr (by simpa using hNonRecS.1)
            have hidxs : it.indices = [] := by
              unfold VInductDecl.isNonRecStruct at hNonRecS
              rw [hts, Bool.and_eq_true, Bool.and_eq_true] at hNonRecS
              exact List.isEmpty_iff.mp hNonRecS.2.1
            have hd0 : 0 < decl.types.length := by rw [hts]; exact Nat.zero_lt_one
            have hit0 : decl.types[0]'hd0 = it := by simp [hts]
            have hci0 : 0 < (decl.types[0]'hd0).ctors.length := by
              rw [hit0, hcs]; exact Nat.zero_lt_one
            have hc0 : (decl.types[0]'hd0).ctors[0]'hci0 = c := by simp [hts, hcs]
            obtain ⟨hNoOcc, hRecNil⟩ := nonRec_fields_noOcc hnoRec
              (by rw [hts]; exact List.mem_cons_self) (by rw [hcs]; exact List.mem_cons_self)
            have hParamsNo := decl_params_hasIndOcc_false huses hwfb.wf
            have hP_meta := decl_params_levelWF_and_indOnly huses hwfb.wf
            have hF_meta := decl_ctorFields_levelWF_and_indOnly huses hwfb.wf hd0 hci0
            rw [hc0] at hF_meta
            let P := decl.numParams
            let F := c.fields.length
            let tele := decl.params ++ c.fields
            let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
            let M_ctors := addCtorsInterp H M M_ind decl
            have hPwf := (hwfb.ok_valid us hlen hok).2.1
            have hctorsWfb := (hwfb.ok_valid us hlen hok).2.2.2 it
              (by rw [hts]; exact List.mem_cons_self)
              c (by rw [hcs]; exact List.mem_cons_self)
            have hCtorTele := vCtorFieldsWFB_to_tele hctorsWfb.1
            have hcl1 : (decl.addIndTypes env).Closed :=
              VInductDecl.closed_addIndTypes hcl hwfb.wf.synth_closed
            have hMind : EnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env)
              M_ind :=
              envModel_addIndTypes_final hcl huses hM hwfb
            have hTeleNoRec : ∀ A ∈ tele,
                A.hasConst (fun n => (decl.types.map fun it' =>
                  it'.name.mkRec).contains n) = false := by
              intro A hA
              rcases List.mem_append.mp hA with h1 | h2
              · exact hasConst_noRec_of_indOnly hwfb.wf (hP_meta A h1).2
              · exact hasConst_noRec_of_indOnly hwfb.wf (hF_meta.1 A h2).2
            have hgetF : c.fields.getD i (.sort .zero) = c.fields[i] := by
              rw [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
            have hTyNoRec : ((c.fields.getD i (.sort .zero)).liftN (F - i) 0).hasConst
                (fun n => (decl.types.map fun it' => it'.name.mkRec).contains n) = false := by
              rw [hasConst_liftN, hgetF]
              exact hasConst_noRec_of_indOnly hwfb.wf (hF_meta.1 _ (List.getElem_mem hi)).2
            have hTeleM : ∀ A ∈ tele, ∀ ρ, evalExpr H M_ctors v ρ A = evalExpr H M v ρ A := by
              intro A hA ρ
              rcases List.mem_append.mp hA with h1 | h2
              · exact (evalExpr_addCtorsInterp_indOnly hwfb.wf v ρ (hP_meta A h1).2).trans
                  (evalExpr_addIndTypesInterp_noOcc v ρ (hParamsNo A h1))
              · exact (evalExpr_addCtorsInterp_indOnly hwfb.wf v ρ (hF_meta.1 A h2).2).trans
                  (evalExpr_addIndTypesInterp_noOcc v ρ (hNoOcc A h2))
            -- Rewrite `lams` / `foralls` into `curriedLam` / `curriedPi` over `M`:
            dsimp only
            rw [evalExpr_lams_noRec v tele _ hTeleNoRec [],
              evalExpr_lams_noRec v tele _ hTeleNoRec [],
              evalExpr_foralls_noRec v tele _ hTeleNoRec hTyNoRec []]
            have hCurLam : ∀ (b : List H.Val → H.Val),
                curriedLam H M_ctors v [] tele b = curriedLam H M v [] tele b := by
              intro b
              have hgen : ∀ (ts : List VExpr) (ρ : List H.Val),
                  (∀ A ∈ ts, ∀ ρ', evalExpr H M_ctors v ρ' A = evalExpr H M v ρ' A) →
                  curriedLam H M_ctors v ρ ts b = curriedLam H M v ρ ts b := by
                intro ts; induction ts with
                | nil => intros; rfl
                | cons A rs ih =>
                  intro ρ hA; simp only [curriedLam, hA A List.mem_cons_self ρ]
                  congr 1; funext x; exact ih (x :: ρ) fun B hB => hA B (List.mem_cons_of_mem A hB)
              exact hgen tele [] hTeleM
            have hCurPi : ∀ (b : List H.Val → H.Val),
                curriedPi H M_ctors v [] tele b = curriedPi H M v [] tele b := by
              intro b
              have hgen : ∀ (ts : List VExpr) (ρ : List H.Val),
                  (∀ A ∈ ts, ∀ ρ', evalExpr H M_ctors v ρ' A = evalExpr H M v ρ' A) →
                  curriedPi H M_ctors v ρ ts b = curriedPi H M v ρ ts b := by
                intro ts; induction ts with
                | nil => intros; rfl
                | cons A rs ih =>
                  intro ρ hA; simp only [curriedPi, hA A List.mem_cons_self ρ]
                  congr 1; funext x; exact ih (x :: ρ) fun B hB => hA B (List.mem_cons_of_mem A hB)
              exact hgen tele [] hTeleM
            rw [hCurLam, hCurLam, hCurPi]
            have hLam := curriedLam_sEq_curriedPi (H := H) (M := M) (v := v) (ρ1 := []) (ρ2 := [])
              (tele := tele)
              (ty := fun fullRev =>
                evalExpr H M_ctors v fullRev ((c.fields.getD i (.sort .zero)).liftN (F - i) 0))
              (body1 := fun fullRev => evalExpr H M_rec v fullRev
                (mkStructProj it.name c.fields c.fieldSorts (VExpr.bvars P F) decl.indLvls
                  (VExpr.apps (.const c.name decl.indLvls) (VExpr.bvars P F ++ VExpr.bvars F 0)) i))
              (body2 := fun fullRev => evalExpr H M_rec v fullRev (.bvar (F - 1 - i)))
              (fun xs1 xs2 hxs => by
                obtain ⟨ps1, ps2, fs1, fs2, hsp1, hsp2, hpsM, hfsM⟩ := hxs.split_append
                rw [List.append_nil, List.append_nil] at hfsM
                have hSt1 : xs1.reverse ++ [] = fs1.reverse ++ ps1.reverse := by
                  rw [hsp1, List.append_nil, List.reverse_append]
                have hSt2 : xs2.reverse ++ [] = fs2.reverse ++ ps2.reverse := by
                  rw [hsp2, List.append_nil, List.reverse_append]
                rw [hSt1, hSt2]
                have hEvalTy : ∀ (fsX psX : List H.Val), fsX.length = F →
                    evalExpr H M_ctors v (fsX.reverse ++
                      psX.reverse) ((c.fields.getD i (.sort .zero)).liftN (F - i) 0) =
                    evalExpr H M v ((fsX.take i).reverse ++ psX.reverse) c.fields[i] := by
                  intro fsX psX hfX
                  have hsplit : fsX.reverse ++ psX.reverse =
                      [] ++ fsX.reverse.take (F - i) ++ ((fsX.take i).reverse ++ psX.reverse) := by
                    have hdrop : fsX.reverse.drop (F - i) = (fsX.take i).reverse := by
                      rw [← hfX, ← List.reverse_take]
                    rw [List.nil_append, ← List.append_assoc, ← hdrop, List.take_append_drop]
                  rw [hgetF, hsplit]
                  have hl := evalExpr_liftN H M_ctors v c.fields[i] [] (fsX.reverse.take (F - i))
                    ((fsX.take i).reverse ++ psX.reverse)
                  have htkL : (fsX.reverse.take (F - i)).length = F - i := by
                    rw [List.length_take, List.length_reverse, hfX]; dsimp only [F]; omega
                  simp only [List.length_nil, htkL, List.nil_append] at hl
                  rw [List.nil_append, hl,
                    evalExpr_addCtorsInterp_indOnly hwfb.wf v _ (hF_meta.1 _ (List.getElem_mem
                    hi)).2,
                    evalExpr_addIndTypesInterp_noOcc v _ (hNoOcc _ (List.getElem_mem hi))]
                rw [hEvalTy fs1 ps1 hfsM.length_left, hEvalTy fs2 ps2 hfsM.length_right]
                have hctxP : CtxRel H M_ind v decl.params.reverse ps1.reverse ps2.reverse := by
                  have h0 := (teleRel_congr_M (M1 := M) (M2 := M_ind) (fun e he ρ =>
                    (evalExpr_addIndTypesInterp_noOcc v ρ (hParamsNo e he)).symm) hpsM).toCtxRel
                      .nil
                  simpa [List.append_nil] using h0
                have hfsInd : TeleRel H M_ind v ps1.reverse ps2.reverse c.fields fs1 fs2 :=
                  teleRel_congr_M (fun e he ρ =>
                    (evalExpr_addIndTypesInterp_noOcc v ρ (hNoOcc e he)).symm) hfsM
                have hDomEq := hCtorTele.sound hcl1 hMind i hi hctxP (teleRel_take (n := i) hfsInd)
                rw [evalExpr_addIndTypesInterp_noOcc v _ (hNoOcc _ (List.getElem_mem hi)),
                  evalExpr_addIndTypesInterp_noOcc v _ (hNoOcc _ (List.getElem_mem hi))] at hDomEq
                refine ⟨hDomEq.1, hDomEq.2, ?_⟩
                -- Evaluate `lhs` via `evalExpr_mkStructProj` at `s = c ps1 fs1`:
                let psCanon := canonTele H M v [] decl.params ps1
                let nrRev := packNR H M decl v psCanon.reverse c fs1
                let sVal := if decl.level.eval v = 0 then H.empty
                  else packNode H M decl v psCanon.reverse 0 0 c fs1
                have hpEv : ∀ extra : List H.Val,
                    ((VExpr.bvars P F).map fun p => p.liftN extra.length 0).map
                      (evalExpr H M_rec v (extra ++ (fs1.reverse ++ ps1.reverse))) = ps1 :=
                  evalExpr_bvars_liftN_ps H M_rec v
                    (by rw [List.length_reverse, hfsM.length_left]) hpsM.length_left
                have hsEv : evalExpr H M_rec v (fs1.reverse ++ ps1.reverse)
                    (VExpr.apps (.const c.name decl.indLvls) (VExpr.bvars P F ++ VExpr.bvars F 0)) =
                      sVal := by
                  rw [evalExpr_apps_foldApps, List.map_append,
                    evalExpr_const_indLvls H M_rec decl hlen]
                  have hP1 : (VExpr.bvars P F).map (evalExpr H M_rec v (fs1.reverse ++
                    ps1.reverse)) = ps1 := by
                    have h0 := hpEv []
                    have hm : (VExpr.bvars P F).map (fun p =>
                      p.liftN ([] : List H.Val).length 0) = VExpr.bvars P F := by
                      apply List.ext_getElem (by simp); intro k _ _; simp [VExpr.liftN_zero]
                    rwa [hm, List.nil_append] at h0
                  have hF1 : (VExpr.bvars F 0).map (evalExpr H M_rec v (fs1.reverse ++
                    ps1.reverse)) = fs1 := by
                    rw [evalExpr_bvars H M_rec v _ _ _
                      (by rw [List.length_append, List.length_reverse, hfsM.length_left]; omega),
                      List.drop_zero, List.take_left'
                        (by rw [List.length_reverse, hfsM.length_left]),
                      List.reverse_reverse]
                  rw [hP1, hF1]
                  have hca := addInductInterp_ctor_apply huses hwfb.wf hd0 hci0 us hpsM.refl_left
                    (by rw [hc0]; exact hfsInd.refl_left)
                  dsimp only at hca; rwa [hc0] at hca
                have hPack := ctor_pack_sound hcl huses hM hsub hwfb hlen hok hd0 hci0
                  hpsM.refl_left
                  (by rw [hc0]; exact hfsInd.refl_left)
                dsimp only at hPack; rw [hc0, hit0] at hPack
                have hCIdxsEmpty : c.indices = [] := by
                  cases hcI : c.indices with
                  | nil => rfl
                  | cons _ _ => have h0 := hctorsWfb.2; rw [hidxs, hcI] at h0; cases h0
                have hsMem : H.mem sVal (H.car (indFamilyX H M decl 0 us ps1.reverse [])) := by
                  have h2 := hPack.2.2.2.2
                  dsimp only [sVal]
                  by_cases hlev0 : decl.level.eval v = 0
                  · rw [ite_eq_left hlev0] at h2 ⊢
                    simp only [hCIdxsEmpty, List.map_nil, List.reverse_nil] at h2
                    rw [h2.2, SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid,
                      H.mem_singleton]
                  · rw [ite_eq_right hlev0] at h2 ⊢
                    simp only [hCIdxsEmpty, List.map_nil, List.reverse_nil] at h2
                    exact h2.2.2
                have hStruct : if decl.level.eval v = 0 then True
                    else sVal = H.pair (H.pair (H.pair (H.natVal 0) (H.natVal 0)) (encodeList H
                      nrRev)) H.empty := by
                  by_cases hlev0 : decl.level.eval v = 0
                  · rw [ite_eq_left hlev0]; trivial
                  · rw [ite_eq_right hlev0]
                    dsimp only [sVal]; rw [ite_eq_right hlev0]
                    unfold packNode; dsimp only; congr 1
                    unfold packBranch; dsimp only
                    have hbrE : branchSetOfCtor H M decl v psCanon.reverse c nrRev = H.empty := by
                      simp [branchSetOfCtor, hRecNil, listUnion]
                    rw [show branchSetOfCtor H M decl v psCanon.reverse c
                        (packNR H M decl v psCanon.reverse c fs1) = H.empty from hbrE]
                    apply H.ext; intro p
                    refine ⟨fun hp => ?_, fun h => False.elim (H.not_mem_empty _ h)⟩
                    obtain ⟨b, hb, _, _, _⟩ := H.mem_rawLam.mp hp
                    exact False.elim (H.not_mem_empty _ hb)
                have hLhsEv := evalExpr_mkStructProj hcl huses hM hsub hwfb hlen hok hts hidxs hcs
                  hnoRec hle hpsM.refl_left hi (fs1.reverse ++
                    ps1.reverse) (VExpr.bvars P F) _ sVal nrRev
                  hpEv hsEv hsMem hPack.2.1 hStruct
                rw [hLhsEv]
                have hRhsEv : evalExpr H M_rec v (fs2.reverse ++ ps2.reverse) (.bvar (F - 1 - i)) =
                  fs2[i]'(by rw [hfsM.length_right]; exact hi) := by
                  simp only [evalExpr]
                  have hlt : F - 1 - i < fs2.reverse.length := by
                    rw [List.length_reverse, hfsM.length_right]; omega
                  rw [getD_append_left' fs2.reverse ps2.reverse H.empty hlt,
                    List.getD, List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_reverse]
                  congr 1; rw [hfsM.length_right]; omega
                rw [hRhsEv]
                -- `nrRev.reverse[i] ≈ fs1[i]` (from `unpackFields_teleRel_orig`) and `fs1[i] ≈
                -- fs2[i]` (from `hfsM`)!
                have hUnp := unpackFields_teleRel_orig hcl huses hM hsub hwfb hlen hok hd0 hci0
                  hpsM.refl_left
                  (by rw [hc0]; exact hfsInd.refl_left)
                dsimp only at hUnp; rw [hc0] at hUnp
                have hnrL : nrRev.length = F := hPack.2.1.1
                have hUnpEq : ∀ (cf : ∀ t, t < (decl.recFieldsOf c).length → List H.Val → H.Val),
                    unpackFields H M decl v psCanon.reverse c nrRev cf = nrRev.reverse := by
                  intro cf
                  apply List.ext_getElem (by simp [unpackFields, hnrL, F])
                  intro k hk1 hk2
                  have hkF : k < F := by simp [unpackFields] at hk1; exact hk1
                  simp only [unpackFields, List.getElem_map, List.getElem_range]
                  have hgf : c.fields.getD k (.sort .zero) = c.fields[k] := by
                    rw [List.getD, List.getElem?_eq_getElem hkF, Option.getD_some]
                  rw [hgf, hNoOcc _ (List.getElem_mem hkF)]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hkRev : F - 1 - k < nrRev.length := by omega
                  rw [List.getD, List.getElem?_eq_getElem hkRev, Option.getD_some,
                    List.getElem_reverse]
                  congr 1; omega
                rw [hUnpEq _] at hUnp
                have hStep1 := (teleRel_getElem_sEq hUnp i hi).2
                have hiNR : i < nrRev.reverse.length := by rw [List.length_reverse, hnrL]; exact hi
                have hiF1 : i < fs1.length := by rw [hfsM.length_left]; exact hi
                have hiF2 : i < fs2.length := by rw [hfsM.length_right]; exact hi
                rw [List.getD, List.getElem?_eq_getElem hiNR, Option.getD_some,
                  List.getD, List.getElem?_eq_getElem hiF1, Option.getD_some] at hStep1
                have hpsCanRel1 : TeleRel H M v [] [] decl.params ps1 psCanon :=
                  teleRel_canonTele (fun j hj ys1 ys2 hys =>
                    (hPwf.sound hcl hM j hj .nil hys).1) hpsM
                have hctxCP : CtxRel H M_ind v decl.params.reverse psCanon.reverse ps1.reverse := by
                  have h0 := (teleRel_congr_M (M1 := M) (M2 := M_ind) (fun e he ρ =>
                    (evalExpr_addIndTypesInterp_noOcc v ρ (hParamsNo e he)).symm)
                      hpsCanRel1.symm).toCtxRel .nil
                  simpa [List.append_nil] using h0
                have hDomUnp := (hCtorTele.sound hcl1 hMind i hi hctxCP (teleRel_take (n :=
                  i) hUnp)).1
                rw [hDomUnp, evalExpr_addIndTypesInterp_noOcc v _ (hNoOcc _ (List.getElem_mem hi))]
                  at hStep1
                have hStep2 := (teleRel_getElem_sEq hfsM i hi).2
                rw [List.getD, List.getElem?_eq_getElem hiF1, Option.getD_some,
                  List.getD, List.getElem?_eq_getElem hiF2, Option.getD_some] at hStep2
                exact hDomEq.2.sEq_trans hStep1 hStep2)
              (fun k hk xs1 xs2 hxs => by
                by_cases hk1 : k < P
                · have htk : tele.take k = decl.params.take k := by
                    dsimp only [tele]
                    exact List.take_append_of_le_length (Nat.le_of_lt hk1)
                  rw [htk] at hxs
                  have hget : tele[k]'hk = decl.params[k]'(
                    by dsimp only [P, VInductDecl.numParams] at hk1; exact hk1) := by
                    dsimp only [tele]; exact List.getElem_append_left
                      (by dsimp only [P, VInductDecl.numParams] at hk1; exact hk1)
                  rw [hget, List.append_nil, List.append_nil]
                  exact by simpa only [List.append_nil] using hPwf.sound hcl hM k hk1 .nil hxs
                · let j := k - P
                  have hj : j < F := by
                    have hl : tele.length = P + F := List.length_append
                    omega
                  have htk : tele.take k = decl.params ++ c.fields.take j := by
                    dsimp only [tele]
                    rw [List.take_append, List.take_of_length_le
                      (by dsimp only [P, VInductDecl.numParams] at hk1; omega)]
                    rfl
                  rw [htk] at hxs
                  obtain ⟨ps1, ps2, fs1, fs2, hsp1, hsp2, hpsM, hfsM⟩ := hxs.split_append
                  rw [List.append_nil, List.append_nil] at hfsM
                  have hget : tele[k]'hk = c.fields[j]'hj := by
                    dsimp only [tele]
                    rw [List.getElem_append_right
                      (by dsimp only [P, VInductDecl.numParams] at hk1; omega)]
                    rfl
                  rw [hget, hsp1, hsp2, List.append_nil, List.append_nil, List.reverse_append,
                    List.reverse_append]
                  have hctxP : CtxRel H M_ind v decl.params.reverse ps1.reverse ps2.reverse := by
                    have h0 := (teleRel_congr_M (M1 := M) (M2 := M_ind) (fun e he ρ =>
                      (evalExpr_addIndTypesInterp_noOcc v ρ (hParamsNo e he)).symm) hpsM).toCtxRel
                        .nil
                    simpa [List.append_nil] using h0
                  have hfsInd : TeleRel H M_ind v ps1.reverse ps2.reverse (c.fields.take j) fs1
                    fs2 :=
                    teleRel_congr_M (fun e he ρ =>
                      (evalExpr_addIndTypesInterp_noOcc v ρ (hNoOcc e (List.mem_of_mem_take
                        he))).symm) hfsM
                  have hD := hCtorTele.sound hcl1 hMind j hj hctxP hfsInd
                  rw [evalExpr_addIndTypesInterp_noOcc v _ (hNoOcc _ (List.getElem_mem hj)),
                    evalExpr_addIndTypesInterp_noOcc v _ (hNoOcc _ (List.getElem_mem hj))] at hD
                  exact hD)
            exact ⟨hLam.2.1, hLam.2.2⟩

/-- Semantic soundness of the structure-$\eta$ `VDefEq` when `decl.structEtaDefEq? = some df`! -/
theorem structEtaDefEq_ok {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {df : VDefEq} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (heta : decl.structEtaDefEq? = some df)
    (hlen : us.length = df.uvars)
    (hok : okInd us) :
    let v := fun i => us.getD i 0
    let M_rec := addInductInterp H M decl
    H.IsSetoid (evalExpr H M_rec v [] df.type) ∧
    H.sEq (evalExpr H M_rec v [] df.type)
      (evalExpr H M_rec v [] df.lhs) (evalExpr H M_rec v [] df.rhs) := by
  intro v M_rec
  unfold VInductDecl.structEtaDefEq? at heta
  cases hcond : (decl.isNonRecStruct && decl.largeElim) with
  | false => simp [hcond] at heta
  | true =>
    simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heta
    rw [Bool.and_eq_true] at hcond
    obtain ⟨hNonRecS, hle⟩ := hcond
    cases hts : decl.types with
    | nil => rw [hts] at heta; cases heta
    | cons it rest =>
      cases rest with
      | cons _ _ => rw [hts] at heta; cases heta
      | nil =>
        rw [hts] at heta; dsimp only at heta
        cases hcs : it.ctors with
        | nil => rw [hcs] at heta; cases heta
        | cons c restC =>
          cases restC with
          | cons _ _ => rw [hcs] at heta; cases heta
          | nil =>
            rw [hcs] at heta; dsimp only at heta
            injection heta with hdfEq
            subst hdfEq
            have hnoRec : decl.isRec = false := by
              unfold VInductDecl.isNonRecStruct at hNonRecS
              rw [Bool.and_eq_true] at hNonRecS
              exact Bool.eq_false_iff.mpr (by simpa using hNonRecS.1)
            have hidxs : it.indices = [] := by
              unfold VInductDecl.isNonRecStruct at hNonRecS
              rw [hts, Bool.and_eq_true, Bool.and_eq_true] at hNonRecS
              exact List.isEmpty_iff.mp hNonRecS.2.1
            have hd0 : 0 < decl.types.length := by rw [hts]; exact Nat.zero_lt_one
            have hit0 : decl.types[0]'hd0 = it := by simp [hts]
            have hci0 : 0 < (decl.types[0]'hd0).ctors.length := by
              rw [hit0, hcs]; exact Nat.zero_lt_one
            have hc0 : (decl.types[0]'hd0).ctors[0]'hci0 = c := by simp [hts, hcs]
            obtain ⟨hNoOcc, hRecNil⟩ := nonRec_fields_noOcc hnoRec
              (by rw [hts]; exact List.mem_cons_self) (by rw [hcs]; exact List.mem_cons_self)
            have hParamsNo := decl_params_hasIndOcc_false huses hwfb.wf
            have hP_meta := decl_params_levelWF_and_indOnly huses hwfb.wf
            have hPwf := (hwfb.ok_valid us hlen hok).2.1
            have hNotCtor0 : it.name ∉ decl.types.flatMap fun it' =>
              it'.ctors.map VInductCtor.name := by
              have hnd := hwfb.wf.names_nodup
              simp only [VInductDecl.allDeclaredNames, List.nodup_append] at hnd
              intro hm
              exact hnd.1.2.2 it.name (List.mem_map.mpr ⟨it, by rw [hts]; exact List.mem_cons_self,
                rfl⟩)
                it.name hm rfl
            have hIndNo : (decl.types.map fun it' => it'.name.mkRec).contains it.name = false := by
              cases h0 : (decl.types.map fun it' => it'.name.mkRec).contains it.name with
              | false => rfl
              | true =>
                have h1 := ind_not_rec_name hwfb.wf hd0; rw [hit0] at h1
                exact False.elim (h1 (List.contains_iff_mem.mp h0))
            let P := decl.numParams
            let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
            let M_ctors := addCtorsInterp H M M_ind decl
            let indApp0 := VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars P 0)
            let indApp1 := VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars P 1)
            let tele := decl.params ++ [indApp0]
            have hIndAppsNoRec : ∀ (off : Nat),
                (VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars P off)).hasConst
                  (fun n => (decl.types.map fun it' => it'.name.mkRec).contains n) = false := by
              intro off
              have hApps : ∀ (f : VExpr) (as : List VExpr),
                  f.hasConst (fun n => (decl.types.map fun it' =>
                    it'.name.mkRec).contains n) = false →
                  (∀ a ∈ as, a.hasConst (fun n => (decl.types.map fun it' =>
                    it'.name.mkRec).contains n) = false) →
                  (f.apps as).hasConst (fun n => (decl.types.map fun it' =>
                    it'.name.mkRec).contains n) = false := by
                intro f as; induction as generalizing f with
                | nil => intro hf _; exact hf
                | cons a rs ih =>
                  intro hf has; simp only [VExpr.apps, List.foldl_cons]
                  exact ih (.app f a)
                    (by simp only [VExpr.hasConst, hf, has a List.mem_cons_self, Bool.or_self])
                    (fun x hx => has x (List.mem_cons_of_mem a hx))
              have hBvars : ∀ n k a, a ∈ VExpr.bvars n k →
                  a.hasConst (fun n => (decl.types.map fun it' =>
                    it'.name.mkRec).contains n) = false := by
                intro n; induction n with
                | zero => intro _ _ h; cases h
                | succ m ih =>
                  intro k a h; simp only [VExpr.bvars, List.mem_cons] at h
                  rcases h with rfl | htl; rfl; exact ih k a htl
              exact hApps (.const _ _) _ hIndNo (fun a ha => hBvars P off a ha)
            have hTeleNoRec : ∀ A ∈ tele,
                A.hasConst (fun n => (decl.types.map fun it' =>
                  it'.name.mkRec).contains n) = false := by
              intro A hA
              rcases List.mem_append.mp hA with h1 | h2
              · exact hasConst_noRec_of_indOnly hwfb.wf (hP_meta A h1).2
              · simp only [List.mem_singleton] at h2; subst h2; exact hIndAppsNoRec 0
            have hEvalInd : ∀ (mid psX : List H.Val),
                TeleRel H M v [] [] decl.params psX psX →
                evalExpr H M_ctors v (mid ++ psX.reverse)
                  (VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars P mid.length)) =
                  indFamilyX H M decl 0 us psX.reverse [] := by
              intro mid psX hpsX
              rw [evalExpr_apps_foldApps, evalExpr_const_indLvls H M_ctors decl hlen,
                addCtorsInterp_not_ctor hNotCtor0]
              have hHead : M_ind.val it.name us =
                  curriedLam H M v [] (decl.params ++ []) fun fullRev =>
                    indFamilyX H M decl 0 us (fullRev.drop 0) (fullRev.take 0) := by
                have hf0 := findIndIdx_getElem hwfb.wf hd0; rw [hit0] at hf0
                dsimp only [M_ind, addIndTypesInterp]; rw [hf0]; dsimp only
                rw [List.getElem?_eq_getElem hd0, hit0]; dsimp only; rw [hidxs]; rfl
              have hbP : (VExpr.bvars P mid.length).map (evalExpr H M_ctors v (mid ++
                psX.reverse)) = psX := by
                rw [evalExpr_bvars H M_ctors v _ _ _
                  (by simp [hpsX.length_left, P, VInductDecl.numParams]),
                  List.drop_left' rfl,
                  List.take_of_length_le
                    (by rw [List.length_reverse, hpsX.length_left]; exact Nat.le_refl _),
                  List.reverse_reverse]
              rw [hHead, hbP, List.append_nil, foldApps_curriedLam H M v hpsX, List.append_nil,
                List.drop_zero, List.take_zero]
            dsimp only
            rw [evalExpr_lams_noRec v tele _ hTeleNoRec [],
              evalExpr_lams_noRec v tele _ hTeleNoRec [],
              evalExpr_foralls_noRec v tele _ hTeleNoRec (hIndAppsNoRec 1) []]
            have hLam := curriedLam_sEq_curriedPi (H := H) (M := M_ctors) (v := v) (ρ1 := []) (ρ2 :=
              [])
              (tele := tele)
              (ty := fun fullRev => evalExpr H M_ctors v fullRev indApp1)
              (body1 := fun fullRev => evalExpr H M_rec v fullRev (.bvar 0))
              (body2 := fun fullRev => evalExpr H M_rec v fullRev
                (VExpr.apps (.const c.name decl.indLvls)
                  (VExpr.bvars P 1 ++ mkStructProjs it.name c.fields c.fieldSorts
                    (VExpr.bvars P 1) decl.indLvls (.bvar 0) c.fields.length)))
              (fun xs1 xs2 hxs => by
                obtain ⟨ps1, ps2, ss1, ss2, hsp1, hsp2, hpsC, hssRel⟩ := hxs.split_append
                have hpsM : TeleRel H M v [] [] decl.params ps1 ps2 :=
                  teleRel_congr_M (fun e he ρ =>
                    (evalExpr_addCtorsInterp_indOnly hwfb.wf v ρ (hP_meta e he).2).trans
                      (evalExpr_addIndTypesInterp_noOcc v ρ (hParamsNo e he))) hpsC
                cases hssRel with
                | @cons _ _ _ _ s1 s2 _ _ _ _ hs12 hnil =>
                  cases hnil
                  rw [List.append_nil] at hs12
                  have hInd0 := hEvalInd [] ps1 hpsM.refl_left
                  simp only [List.nil_append, List.length_nil] at hInd0
                  dsimp only [indApp0] at hs12
                  rw [hInd0] at hs12
                  have hIndEq := indFamilyX_eq_and_isSetoid hcl huses hM hwfb hlen hok hd0 hpsM
                    (by rw [hit0, hidxs]; exact .nil)
                  rw [List.reverse_nil] at hIndEq
                  have hSt1 : xs1.reverse ++ [] = s1 :: ps1.reverse := by
                    rw [hsp1]; simp only [List.append_nil, List.reverse_append,
                      List.reverse_singleton,
                      List.singleton_append]
                  have hSt2 : xs2.reverse ++ [] = s2 :: ps2.reverse := by
                    rw [hsp2]; simp only [List.append_nil, List.reverse_append,
                      List.reverse_singleton,
                      List.singleton_append]
                  rw [hSt1, hSt2]
                  have hTy1 : evalExpr H M_ctors v (s1 :: ps1.reverse) indApp1 =
                      indFamilyX H M decl 0 us ps1.reverse [] :=
                    hEvalInd [s1] ps1 hpsM.refl_left
                  have hTy2 : evalExpr H M_ctors v (s2 :: ps2.reverse) indApp1 =
                      indFamilyX H M decl 0 us ps2.reverse [] :=
                    hEvalInd [s2] ps2 hpsM.symm.refl_left
                  rw [hTy1, hTy2]
                  refine ⟨hIndEq.1, hIndEq.2, ?_⟩
                  have hLhsEv : evalExpr H M_rec v (s1 :: ps1.reverse) (.bvar 0) = s1 := rfl
                  rw [hLhsEv]
                  have hs2Mem : H.mem s2 (H.car (indFamilyX H M decl 0 us ps2.reverse [])) :=
                    hIndEq.1 ▸ hIndEq.2.sEq_mem_right hs12
                  obtain ⟨nr2, hnr2, hnr2L, _, hTps2, hSpec2⟩ :=
                    struct_elem_unpack hcl huses hM hsub hwfb hlen hok hts hidxs hcs hnoRec hle
                      hpsM.symm.refl_left hs2Mem
                  have hpEv2 : ∀ extra : List H.Val,
                      ((VExpr.bvars P 1).map fun p => p.liftN extra.length 0).map
                        (evalExpr H M_rec v (extra ++ ([s2] ++ ps2.reverse))) = ps2 :=
                    evalExpr_bvars_liftN_ps H M_rec v rfl hpsM.length_right
                  have hStr2 : if decl.level.eval v = 0 then True
                      else s2 = H.pair (H.pair (H.pair (H.natVal 0) (H.natVal 0)) (encodeList H
                        nr2)) H.empty := by
                    by_cases hlev0 : decl.level.eval v = 0
                    · rw [ite_eq_left hlev0]; trivial
                    · rw [ite_eq_right hlev0]; rw [ite_eq_right hlev0] at hSpec2; exact hSpec2.2.1
                  have hProjs2 := evalExpr_mkStructProjs hcl huses hM hsub hwfb hlen hok hts hidxs
                    hcs
                    hnoRec hle hpsM.symm.refl_left c.fields.length (Nat.le_refl _) (s2 ::
                      ps2.reverse)
                    (VExpr.bvars P 1) (.bvar 0) s2 nr2 hpEv2 rfl hs2Mem hnr2 hStr2
                  rw [List.take_of_length_le
                    (by rw [List.length_reverse, hnr2L]; exact Nat.le_refl _)] at hProjs2
                  have hP2 : (VExpr.bvars P 1).map (evalExpr H M_rec v (s2 :: ps2.reverse)) = ps2 :=
                    by
                    have h0 := hpEv2 []
                    have hm : (VExpr.bvars P 1).map (fun p =>
                      p.liftN ([] : List H.Val).length 0) = VExpr.bvars P 1 := by
                      apply List.ext_getElem (by simp); intro k _ _; simp [VExpr.liftN_zero]
                    rwa [hm, List.nil_append] at h0
                  have hRhsEv : evalExpr H M_rec v (s2 :: ps2.reverse)
                      (VExpr.apps (.const c.name decl.indLvls)
                        (VExpr.bvars P 1 ++ mkStructProjs it.name c.fields c.fieldSorts
                          (VExpr.bvars P 1) decl.indLvls (.bvar 0) c.fields.length)) = s2 := by
                    rw [evalExpr_apps_foldApps, List.map_append, hP2, hProjs2,
                      evalExpr_const_indLvls H M_rec decl hlen]
                    have hTps2Ind : TeleRel H M_ind v ps2.reverse ps2.reverse c.fields nr2.reverse
                      nr2.reverse :=
                      teleRel_congr_M (fun e he ρ =>
                        (evalExpr_addIndTypesInterp_noOcc v ρ (hNoOcc e he)).symm) hTps2
                    have hca := addInductInterp_ctor_apply huses hwfb.wf hd0 hci0 us
                      hpsM.symm.refl_left
                      (by rw [hc0]; exact hTps2Ind)
                    dsimp only at hca; rw [hc0] at hca; rw [hca]
                    by_cases hlev0 : decl.level.eval v = 0
                    · rw [ite_eq_left hlev0]
                      rw [ite_eq_left hlev0] at hSpec2
                      exact hSpec2.1.symm
                    · rw [ite_eq_right hlev0]
                      rw [ite_eq_right hlev0] at hSpec2
                      have hUnpEq : ∀ (cf : ∀ t,
                        t < (decl.recFieldsOf c).length → List H.Val → H.Val),
                          unpackFields H M decl v (canonTele H M v [] decl.params ps2).reverse c nr2
                            cf = nr2.reverse := by
                        intro cf
                        apply List.ext_getElem (by simp [unpackFields, hnr2L])
                        intro k hk1 hk2
                        have hkF : k < c.fields.length := by simp [unpackFields] at hk1; exact hk1
                        simp only [unpackFields, List.getElem_map, List.getElem_range]
                        have hgf : c.fields.getD k (.sort .zero) = c.fields[k] := by
                          rw [List.getD, List.getElem?_eq_getElem hkF, Option.getD_some]
                        rw [hgf, hNoOcc _ (List.getElem_mem hkF)]
                        simp only [Bool.false_eq_true, ↓reduceIte]
                        have hkRev : c.fields.length - 1 - k < nr2.length := by omega
                        rw [List.getD, List.getElem?_eq_getElem hkRev, Option.getD_some,
                          List.getElem_reverse]
                        congr 1; omega
                      have hbrE : branchSetOfCtor H M decl v (canonTele H M v [] decl.params
                        ps2).reverse c nr2 = H.empty := by
                        simp [branchSetOfCtor, hRecNil, listUnion]
                      have hfEmptyEq : H.empty = H.rawLam
                          (branchSetOfCtor H M decl v (canonTele H M v [] decl.params ps2).reverse c
                            nr2)
                          (H.rawApp H.empty) := by
                        rw [hbrE]
                        apply H.ext; intro p
                        refine ⟨fun h => False.elim (H.not_mem_empty _ h), fun hp => ?_⟩
                        obtain ⟨b, hb, _, _, _⟩ := H.mem_rawLam.mp hp
                        exact False.elim (H.not_mem_empty _ hb)
                      have hpk := packNode_unpackFields hd0 hci0 hlev0 (by rw [hc0]; exact hnr2)
                        (by rw [hc0]; exact hfEmptyEq)
                      dsimp only at hpk; rw [hc0, hUnpEq _] at hpk
                      exact hpk.trans hSpec2.2.1.symm
                  rw [hRhsEv]
                  exact hs12)
              (fun k hk xs1 xs2 hxs => by
                by_cases hk1 : k < P
                · have htk : tele.take k = decl.params.take k := by
                    dsimp only [tele]
                    exact List.take_append_of_le_length (Nat.le_of_lt hk1)
                  rw [htk] at hxs
                  have hget : tele[k]'hk = decl.params[k]'(
                    by dsimp only [P, VInductDecl.numParams] at hk1; exact hk1) := by
                    dsimp only [tele]; exact List.getElem_append_left
                      (by dsimp only [P, VInductDecl.numParams] at hk1; exact hk1)
                  have hpsM : TeleRel H M v [] [] (decl.params.take k) xs1 xs2 :=
                    teleRel_congr_M (fun e he ρ =>
                      (evalExpr_addCtorsInterp_indOnly hwfb.wf v ρ (hP_meta e (List.mem_of_mem_take
                        he)).2).trans
                        (evalExpr_addIndTypesInterp_noOcc v ρ (hParamsNo e (List.mem_of_mem_take
                          he)))) hxs
                  rw [hget, List.append_nil, List.append_nil,
                    evalExpr_addCtorsInterp_indOnly hwfb.wf v _ (hP_meta _ (List.getElem_mem
                      hk1)).2,
                    evalExpr_addCtorsInterp_indOnly hwfb.wf v _ (hP_meta _ (List.getElem_mem
                      hk1)).2,
                    evalExpr_addIndTypesInterp_noOcc v _ (hParamsNo _ (List.getElem_mem hk1)),
                    evalExpr_addIndTypesInterp_noOcc v _ (hParamsNo _ (List.getElem_mem hk1))]
                  exact by simpa only [List.append_nil] using hPwf.sound hcl hM k hk1 .nil hpsM
                · have hkEq : k = P := by
                    have hl : tele.length = P + 1 := by simp [tele, P, VInductDecl.numParams]
                    omega
                  subst hkEq
                  have htk : tele.take P = decl.params := by
                    dsimp only [tele, P, VInductDecl.numParams]; exact List.take_left
                  rw [htk] at hxs
                  have hpsM : TeleRel H M v [] [] decl.params xs1 xs2 :=
                    teleRel_congr_M (fun e he ρ =>
                      (evalExpr_addCtorsInterp_indOnly hwfb.wf v ρ (hP_meta e he).2).trans
                        (evalExpr_addIndTypesInterp_noOcc v ρ (hParamsNo e he))) hxs
                  have hget : tele[P]'hk = indApp0 := by
                    simp only [tele, P, VInductDecl.numParams,
                      List.getElem_append_right (Nat.le_refl _),
                      Nat.sub_self, List.getElem_cons_zero]
                  rw [hget, List.append_nil, List.append_nil]
                  have h1 := hEvalInd [] xs1 hpsM.refl_left
                  have h2 := hEvalInd [] xs2 hpsM.symm.refl_left
                  simp only [List.nil_append, List.length_nil] at h1 h2
                  dsimp only [indApp0]
                  rw [h1, h2]
                  have hIndEq := indFamilyX_eq_and_isSetoid hcl huses hM hwfb hlen hok hd0 hpsM
                    (by rw [hit0, hidxs]; exact .nil)
                  simpa only [List.reverse_nil] using hIndEq)
            exact ⟨hLam.2.1, hLam.2.2⟩

/-! ## 2. Unit-Like Equality (`unitEqDefEq_ok`) -/

/-- Semantic soundness of the unit-like equality `VDefEq` when `decl.unitEqDefEq? = some df`! -/
theorem unitEqDefEq_ok {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {df : VDefEq} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hunit : decl.unitEqDefEq? = some df)
    (hlen : us.length = df.uvars)
    (hok : okInd us) :
    let v := fun i => us.getD i 0
    let M_rec := addInductInterp H M decl
    H.IsSetoid (evalExpr H M_rec v [] df.type) ∧
    H.sEq (evalExpr H M_rec v [] df.type)
      (evalExpr H M_rec v [] df.lhs) (evalExpr H M_rec v [] df.rhs) := by
  intro v M_rec
  unfold VInductDecl.unitEqDefEq? at hunit
  cases hu : decl.isUnitStruct with
  | false => simp [hu] at hunit
  | true =>
    simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hunit
    cases hts : decl.types with
    | nil => rw [hts] at hunit; cases hunit
    | cons it rest =>
      cases rest with
      | cons _ _ => rw [hts] at hunit; cases hunit
      | nil =>
        rw [hts] at hunit; dsimp only at hunit
        injection hunit with hdfEq
        subst hdfEq
        unfold VInductDecl.isUnitStruct at hu
        rw [hts, Bool.and_eq_true, Bool.and_eq_true] at hu
        have hnoRec : decl.isRec = false := Bool.eq_false_iff.mpr (by simpa using hu.1)
        have hidxs : it.indices = [] := List.isEmpty_iff.mp hu.2.1
        cases hcs : it.ctors with
        | nil => rw [hcs] at hu; cases hu.2.2
        | cons c restC =>
          cases restC with
          | cons _ _ => rw [hcs] at hu; cases hu.2.2
          | nil =>
            rw [hcs] at hu
            have hFempty : c.fields = [] := List.isEmpty_iff.mp hu.2.2
            have hd0 : 0 < decl.types.length := by rw [hts]; exact Nat.zero_lt_one
            have hit0 : decl.types[0]'hd0 = it := by simp [hts]
            have hci0 : 0 < (decl.types[0]'hd0).ctors.length := by
              rw [hit0, hcs]; exact Nat.zero_lt_one
            have hc0 : (decl.types[0]'hd0).ctors[0]'hci0 = c := by simp [hts, hcs]
            have hRecNil : decl.recFieldsOf c = [] := by
              simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, hFempty]
            have hParamsNo := decl_params_hasIndOcc_false huses hwfb.wf
            have hP_meta := decl_params_levelWF_and_indOnly huses hwfb.wf
            have hPwf := (hwfb.ok_valid us hlen hok).2.1
            have hNotCtor0 : it.name ∉ decl.types.flatMap fun it' =>
              it'.ctors.map VInductCtor.name := by
              have hnd := hwfb.wf.names_nodup
              simp only [VInductDecl.allDeclaredNames, List.nodup_append] at hnd
              intro hm
              exact hnd.1.2.2 it.name (List.mem_map.mpr ⟨it, by rw [hts]; exact List.mem_cons_self,
                rfl⟩)
                it.name hm rfl
            have hIndNo : (decl.types.map fun it' => it'.name.mkRec).contains it.name = false := by
              cases h0 : (decl.types.map fun it' => it'.name.mkRec).contains it.name with
              | false => rfl
              | true =>
                have h1 := ind_not_rec_name hwfb.wf hd0; rw [hit0] at h1
                exact False.elim (h1 (List.contains_iff_mem.mp h0))
            let P := decl.numParams
            let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
            let M_ctors := addCtorsInterp H M M_ind decl
            let indApp0 := VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars P 0)
            let indApp1 := VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars P 1)
            let indApp2 := VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars P 2)
            let tele := decl.params ++ [indApp0, indApp1]
            have hIndAppsNoRec : ∀ (off : Nat),
                (VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars P off)).hasConst
                  (fun n => (decl.types.map fun it' => it'.name.mkRec).contains n) = false := by
              intro off
              have hApps : ∀ (f : VExpr) (as : List VExpr),
                  f.hasConst (fun n => (decl.types.map fun it' =>
                    it'.name.mkRec).contains n) = false →
                  (∀ a ∈ as, a.hasConst (fun n => (decl.types.map fun it' =>
                    it'.name.mkRec).contains n) = false) →
                  (f.apps as).hasConst (fun n => (decl.types.map fun it' =>
                    it'.name.mkRec).contains n) = false := by
                intro f as; induction as generalizing f with
                | nil => intro hf _; exact hf
                | cons a rs ih =>
                  intro hf has; simp only [VExpr.apps, List.foldl_cons]
                  exact ih (.app f a)
                    (by simp only [VExpr.hasConst, hf, has a List.mem_cons_self, Bool.or_self])
                    (fun x hx => has x (List.mem_cons_of_mem a hx))
              have hBvars : ∀ n k a, a ∈ VExpr.bvars n k →
                  a.hasConst (fun n => (decl.types.map fun it' =>
                    it'.name.mkRec).contains n) = false := by
                intro n; induction n with
                | zero => intro _ _ h; cases h
                | succ m ih =>
                  intro k a h; simp only [VExpr.bvars, List.mem_cons] at h
                  rcases h with rfl | htl; rfl; exact ih k a htl
              exact hApps (.const _ _) _ hIndNo (fun a ha => hBvars P off a ha)
            have hTeleNoRec : ∀ A ∈ tele,
                A.hasConst (fun n => (decl.types.map fun it' =>
                  it'.name.mkRec).contains n) = false := by
              intro A hA
              rcases List.mem_append.mp hA with h1 | h2
              · exact hasConst_noRec_of_indOnly hwfb.wf (hP_meta A h1).2
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                rcases h2 with rfl | rfl
                · exact hIndAppsNoRec 0
                · exact hIndAppsNoRec 1
            have hEvalInd : ∀ (mid psX : List H.Val),
                TeleRel H M v [] [] decl.params psX psX →
                evalExpr H M_ctors v (mid ++ psX.reverse)
                  (VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars P mid.length)) =
                  indFamilyX H M decl 0 us psX.reverse [] := by
              intro mid psX hpsX
              rw [evalExpr_apps_foldApps, evalExpr_const_indLvls H M_ctors decl hlen,
                addCtorsInterp_not_ctor hNotCtor0]
              have hHead : M_ind.val it.name us =
                  curriedLam H M v [] (decl.params ++ []) fun fullRev =>
                    indFamilyX H M decl 0 us (fullRev.drop 0) (fullRev.take 0) := by
                have hf0 := findIndIdx_getElem hwfb.wf hd0; rw [hit0] at hf0
                dsimp only [M_ind, addIndTypesInterp]; rw [hf0]; dsimp only
                rw [List.getElem?_eq_getElem hd0, hit0]; dsimp only; rw [hidxs]; rfl
              have hbP : (VExpr.bvars P mid.length).map (evalExpr H M_ctors v (mid ++
                psX.reverse)) = psX := by
                rw [evalExpr_bvars H M_ctors v _ _ _
                  (by simp [hpsX.length_left, P, VInductDecl.numParams]),
                  List.drop_left' rfl,
                  List.take_of_length_le
                    (by rw [List.length_reverse, hpsX.length_left]; exact Nat.le_refl _),
                  List.reverse_reverse]
              rw [hHead, hbP, List.append_nil, foldApps_curriedLam H M v hpsX, List.append_nil,
                List.drop_zero, List.take_zero]
            dsimp only
            rw [evalExpr_lams_noRec v tele _ hTeleNoRec [],
              evalExpr_lams_noRec v tele _ hTeleNoRec [],
              evalExpr_foralls_noRec v tele _ hTeleNoRec (hIndAppsNoRec 2) []]
            have hLam := curriedLam_sEq_curriedPi (H := H) (M := M_ctors) (v := v) (ρ1 := []) (ρ2 :=
              [])
              (tele := tele)
              (ty := fun fullRev => evalExpr H M_ctors v fullRev indApp2)
              (body1 := fun fullRev => evalExpr H M_rec v fullRev (.bvar 1))
              (body2 := fun fullRev => evalExpr H M_rec v fullRev (.bvar 0))
              (fun xs1 xs2 hxs => by
                obtain ⟨ps1, ps2, ab1, ab2, hsp1, hsp2, hpsC, habRel⟩ := hxs.split_append
                have hpsM : TeleRel H M v [] [] decl.params ps1 ps2 :=
                  teleRel_congr_M (fun e he ρ =>
                    (evalExpr_addCtorsInterp_indOnly hwfb.wf v ρ (hP_meta e he).2).trans
                      (evalExpr_addIndTypesInterp_noOcc v ρ (hParamsNo e he))) hpsC
                cases habRel with
                | @cons _ _ _ _ a1 a2 _ _ _ _ ha12 hrest =>
                  cases hrest with
                  | @cons _ _ _ _ b1 b2 _ _ _ _ hb12 hnil =>
                    cases hnil
                    rw [List.append_nil] at ha12 hb12
                    have hInd0 := hEvalInd [] ps1 hpsM.refl_left
                    simp only [List.nil_append, List.length_nil] at hInd0
                    dsimp only [indApp0] at ha12
                    rw [hInd0] at ha12
                    have hInd1 := hEvalInd [a1] ps1 hpsM.refl_left
                    simp only [List.singleton_append, List.length_singleton] at hInd1
                    dsimp only [indApp1] at hb12
                    rw [hInd1] at hb12
                    have hIndEq := indFamilyX_eq_and_isSetoid hcl huses hM hwfb hlen hok hd0 hpsM
                      (by rw [hit0, hidxs]; exact .nil)
                    rw [List.reverse_nil] at hIndEq
                    have hSt1 : xs1.reverse ++ [] = b1 :: a1 :: ps1.reverse := by
                      rw [hsp1]; simp only [List.append_nil, List.reverse_append, List.reverse_cons,
                        List.reverse_nil, List.nil_append, List.cons_append]
                    have hSt2 : xs2.reverse ++ [] = b2 :: a2 :: ps2.reverse := by
                      rw [hsp2]; simp only [List.append_nil, List.reverse_append, List.reverse_cons,
                        List.reverse_nil, List.nil_append, List.cons_append]
                    rw [hSt1, hSt2]
                    have hTy1 : evalExpr H M_ctors v (b1 :: a1 :: ps1.reverse) indApp2 =
                        indFamilyX H M decl 0 us ps1.reverse [] :=
                      hEvalInd [b1, a1] ps1 hpsM.refl_left
                    have hTy2 : evalExpr H M_ctors v (b2 :: a2 :: ps2.reverse) indApp2 =
                        indFamilyX H M decl 0 us ps2.reverse [] :=
                      hEvalInd [b2, a2] ps2 hpsM.symm.refl_left
                    rw [hTy1, hTy2]
                    refine ⟨hIndEq.1, hIndEq.2, ?_⟩
                    have hL : evalExpr H M_rec v (b1 :: a1 :: ps1.reverse) (.bvar 1) = a1 := rfl
                    have hR : evalExpr H M_rec v (b2 :: a2 :: ps2.reverse) (.bvar 0) = b2 := rfl
                    rw [hL, hR]
                    -- Any two members `a1, b2` of `indFamilyX 0 us ps1.reverse []` are EQUAL!
                    have ha1Mem := hIndEq.2.sEq_mem_left ha12
                    have hb2Mem := hIndEq.2.sEq_mem_right hb12
                    have heqAB : a1 = b2 := by
                      by_cases hlev0 : decl.level.eval v = 0
                      · dsimp only [indFamilyX] at ha1Mem hb2Mem
                        have hgetD : decl.types.getD 0 ⟨.anonymous, [], []⟩ = it := by simp [hts]
                        rw [ite_eq_left hlev0, List.reverse_reverse, hgetD, hidxs,
                          List.reverse_nil] at ha1Mem hb2Mem
                        have hcn : canonTele H M v ps1.reverse [] [] = [] := rfl
                        rw [hcn] at ha1Mem hb2Mem
                        by_cases hne : Nonempty (PropNode H M decl v (canonTele H M v [] decl.params
                          ps1).reverse 0 [])
                        · rw [propOfPred_pos H hne, SemHierarchy.propTrue, SemHierarchy.sDisc,
                            H.car_mkSetoid, H.mem_singleton] at ha1Mem hb2Mem
                          exact ha1Mem.trans hb2Mem.symm
                        · rw [propOfPred_neg H hne, SemHierarchy.propFalse, SemHierarchy.sDisc,
                            H.car_mkSetoid] at ha1Mem
                          exact False.elim (H.not_mem_empty _ ha1Mem)
                      · dsimp only [indFamilyX] at ha1Mem hb2Mem
                        have hgetD : decl.types.getD 0 ⟨.anonymous, [], []⟩ = it := by simp [hts]
                        rw [ite_eq_right hlev0, List.reverse_reverse, hgetD, hidxs,
                          List.reverse_nil,
                          SemHierarchy.sDisc, H.car_mkSetoid, H.mem_sep] at ha1Mem hb2Mem
                        have hUnique : ∀ w, ValidNode H M decl v (canonTele H M v [] decl.params
                          ps1).reverse w 0 [] →
                            w = H.pair (H.pair (H.pair (H.natVal 0) (H.natVal 0)) (encodeList H []))
                              H.empty := by
                          intro w hw
                          have hvalInv : ∀ {w' : H.Val} {d' : Nat} {is' : List H.Val},
                              ValidNode H M decl v (canonTele H M v [] decl.params ps1).reverse w'
                                d' is' →
                              ∃ (ci' : Nat) (hd' : d' < decl.types.length) (hci' : ci' <
                                decl.types[d'].ctors.length)
                                (nrRev : List H.Val) (f : H.Val),
                                w' = H.pair (H.pair (H.pair (H.natVal d') (H.natVal ci'))
                                  (encodeList H nrRev)) f ∧
                                ValidNR H M decl v (canonTele H M v [] decl.params ps1).reverse
                                  decl.types[d'].ctors[ci'] nrRev ∧
                                f = H.rawLam (branchSetOfCtor H M decl v
                                  (canonTele H M v [] decl.params ps1).reverse
                                    decl.types[d'].ctors[ci'] nrRev)
                                  (fun b => H.rawApp f b) := by
                            intro w' d' is' h
                            cases h with
                            | @mk _ ci' hd' hci' nrRev f hnr hfEq _ =>
                              exact ⟨ci', hd', hci', nrRev, f, rfl, hnr, hfEq⟩
                          obtain ⟨ci', _, hci', nrRev, f, hwEq, hnr, hfEq⟩ := hvalInv hw
                          have hci0' : ci' = 0 := by rw [hit0, hcs] at hci'; simp at hci'; omega
                          subst hci0'
                          rw [hc0] at hnr hfEq
                          have hnrNil : nrRev = [] :=
                            List.eq_nil_of_length_eq_zero (by rw [hnr.1, hFempty]; rfl)
                          subst hnrNil
                          have hbrE : branchSetOfCtor H M decl v
                              (canonTele H M v [] decl.params ps1).reverse c [] = H.empty := by
                            simp [branchSetOfCtor, hRecNil, listUnion]
                          have hfE : f = H.empty := by
                            rw [hbrE] at hfEq; rw [hfEq]
                            apply H.ext; intro p
                            refine ⟨fun hp => ?_, fun h => False.elim (H.not_mem_empty _ h)⟩
                            obtain ⟨b, hb, _, _, _⟩ := H.mem_rawLam.mp hp
                            exact False.elim (H.not_mem_empty _ hb)
                          rw [hwEq, hfE]
                        exact (hUnique a1 ha1Mem.2).trans (hUnique b2 hb2Mem.2).symm
                    rw [heqAB]
                    exact hIndEq.2.sEq_refl hb2Mem)
              (fun k hk xs1 xs2 hxs => by
                by_cases hk1 : k < P
                · have htk : tele.take k = decl.params.take k := by
                    dsimp only [tele]
                    exact List.take_append_of_le_length (Nat.le_of_lt hk1)
                  rw [htk] at hxs
                  have hget : tele[k]'hk = decl.params[k]'(
                    by dsimp only [P, VInductDecl.numParams] at hk1; exact hk1) := by
                    dsimp only [tele]; exact List.getElem_append_left
                      (by dsimp only [P, VInductDecl.numParams] at hk1; exact hk1)
                  have hpsM : TeleRel H M v [] [] (decl.params.take k) xs1 xs2 :=
                    teleRel_congr_M (fun e he ρ =>
                      (evalExpr_addCtorsInterp_indOnly hwfb.wf v ρ (hP_meta e (List.mem_of_mem_take
                        he)).2).trans
                        (evalExpr_addIndTypesInterp_noOcc v ρ (hParamsNo e (List.mem_of_mem_take
                          he)))) hxs
                  rw [hget, List.append_nil, List.append_nil,
                    evalExpr_addCtorsInterp_indOnly hwfb.wf v _ (hP_meta _ (List.getElem_mem
                      hk1)).2,
                    evalExpr_addCtorsInterp_indOnly hwfb.wf v _ (hP_meta _ (List.getElem_mem
                      hk1)).2,
                    evalExpr_addIndTypesInterp_noOcc v _ (hParamsNo _ (List.getElem_mem hk1)),
                    evalExpr_addIndTypesInterp_noOcc v _ (hParamsNo _ (List.getElem_mem hk1))]
                  exact by simpa only [List.append_nil] using hPwf.sound hcl hM k hk1 .nil hpsM
                · by_cases hk2 : k = P
                  · subst hk2
                    have htk : tele.take P = decl.params := by
                      dsimp only [tele, P, VInductDecl.numParams]; exact List.take_left
                    rw [htk] at hxs
                    have hpsM : TeleRel H M v [] [] decl.params xs1 xs2 :=
                      teleRel_congr_M (fun e he ρ =>
                        (evalExpr_addCtorsInterp_indOnly hwfb.wf v ρ (hP_meta e he).2).trans
                          (evalExpr_addIndTypesInterp_noOcc v ρ (hParamsNo e he))) hxs
                    have hget : tele[P]'hk = indApp0 := by
                      simp only [tele, P, VInductDecl.numParams,
                        List.getElem_append_right (Nat.le_refl _),
                        Nat.sub_self, List.getElem_cons_zero]
                    rw [hget, List.append_nil, List.append_nil]
                    have h1 := hEvalInd [] xs1 hpsM.refl_left
                    have h2 := hEvalInd [] xs2 hpsM.symm.refl_left
                    simp only [List.nil_append, List.length_nil] at h1 h2
                    dsimp only [indApp0]
                    rw [h1, h2]
                    have hIndEq := indFamilyX_eq_and_isSetoid hcl huses hM hwfb hlen hok hd0 hpsM
                      (by rw [hit0, hidxs]; exact .nil)
                    simpa only [List.reverse_nil] using hIndEq
                  · have hkEq : k = P + 1 := by
                      have hl : tele.length = P + 2 := by simp [tele, P, VInductDecl.numParams]
                      omega
                    subst hkEq
                    have htk : tele.take (P + 1) = decl.params ++ [indApp0] := by
                      dsimp only [tele, P, VInductDecl.numParams]
                      rw [List.take_append, List.take_of_length_le (Nat.le_succ _)]
                      simp
                    rw [htk] at hxs
                    obtain ⟨ps1, ps2, as1, as2, hsp1, hsp2, hpsC, hasRel⟩ := hxs.split_append
                    have hpsM : TeleRel H M v [] [] decl.params ps1 ps2 :=
                      teleRel_congr_M (fun e he ρ =>
                        (evalExpr_addCtorsInterp_indOnly hwfb.wf v ρ (hP_meta e he).2).trans
                          (evalExpr_addIndTypesInterp_noOcc v ρ (hParamsNo e he))) hpsC
                    cases hasRel with
                    | @cons _ _ _ _ a1 a2 _ _ _ _ _ hnil =>
                      cases hnil
                      have hget : tele[P + 1]'hk = indApp1 := by
                        have h1 : (decl.params ++ [indApp0,
                          indApp1])[decl.params.length + 1]'(by simp) = indApp1 := by
                          rw [List.getElem_append_right (Nat.le_succ _)]; simp
                        exact h1
                      rw [hget, hsp1, hsp2]
                      simp only [List.append_nil, List.reverse_append, List.reverse_singleton,
                        List.singleton_append]
                      have h1 := hEvalInd [a1] ps1 hpsM.refl_left
                      have h2 := hEvalInd [a2] ps2 hpsM.symm.refl_left
                      simp only [List.singleton_append, List.length_singleton] at h1 h2
                      dsimp only [indApp1]
                      rw [h1, h2]
                      have hIndEq := indFamilyX_eq_and_isSetoid hcl huses hM hwfb hlen hok hd0 hpsM
                        (by rw [hit0, hidxs]; exact .nil)
                      simpa only [List.reverse_nil] using hIndEq)
            exact ⟨hLam.2.1, hLam.2.2⟩

/-! ## 3. `EnvUsesOnlyDeclared`, `DefEqSubtermOk`,
    & `EnvModel` Preservation (`envModel_addInduct`) -/
/-! ## 3. `DefEqSubtermOk` & `EnvModel` Preservation (`envModel_addInduct`) -/

/-- Helper: every `df ∈ decl.allDefEqs` has `.lam`-headed `lhs` and `rhs` (so `SemTyped` is
trivially `True` on `df.lhs` and `df.rhs`!), and is disjoint from `env.defeqs`. -/
theorem allDefEqs_lam_headed_and_fresh {env : VEnv} {decl : VInductDecl}
    (huses : EnvUsesOnlyDeclared env) (hwf : decl.WF env) :
    (∀ df ∈ decl.allDefEqs, (∃ A b, df.lhs = .lam A b) ∧ (∃ A b, df.rhs = .lam A b)) ∧
    (∀ df, env.defeqs df → df ∉ decl.allDefEqs) := by
  have hLamsHead : ∀ (ts : List VExpr) (b : VExpr), ts ≠ [] → ∃ A b', VExpr.lams ts b = .lam A b' :=
    by
    intro ts b hne
    cases ts with
    | nil => exact False.elim (hne rfl)
    | cons A rs => exact ⟨A, VExpr.lams rs b, rfl⟩
  have h1 : ∀ df ∈ decl.allDefEqs, (∃ A b, df.lhs = .lam A b) ∧ (∃ A b, df.rhs = .lam A b) := by
    intro df hdf
    simp only [VInductDecl.allDefEqs, List.mem_append, Option.mem_toList] at hdf
    rcases hdf with (((hIota | hK) | hEta) | hProj) | hUnit
    · have hmem : ∃ (mi : Nat) (hmi : mi < decl.allCtors.length),
          match decl.types[decl.allCtors[mi].1]? with
          | some it => df = decl.mkIotaDefEq decl.allCtors[mi].1 mi it decl.allCtors[mi].2
          | none => False := by
        unfold VInductDecl.iotaDefEqs at hIota
        suffices ∀ (base : Nat) (xs : List (Nat × VInductCtor)),
            df ∈ VInductDecl.iotaDefEqs.go decl base xs →
            ∃ (k : Nat) (hk : k < xs.length),
              match decl.types[xs[k].1]? with
              | some it => df = decl.mkIotaDefEq xs[k].1 (base + k) it xs[k].2
              | none => False by
          obtain ⟨k, hk, h⟩ := this 0 decl.allCtors hIota
          exact ⟨k, hk, by simpa only [Nat.zero_add] using h⟩
        intro base xs; induction xs generalizing base with
        | nil => intro h; cases h
        | cons q rs ih =>
          intro h; cases q with
          | mk d c =>
            simp only [VInductDecl.iotaDefEqs.go] at h
            cases hget : decl.types[d]? with
            | none =>
              rw [hget] at h; obtain ⟨k, hk, h1⟩ := ih (base + 1) h
              exact ⟨k + 1, Nat.succ_lt_succ hk,
                by simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1] using h1⟩
            | some it =>
              rw [hget] at h
              rcases List.mem_cons.mp h with rfl | htl
              · exact ⟨0, Nat.zero_lt_succ _, by simp [hget]⟩
              · obtain ⟨k, hk, h1⟩ := ih (base + 1) htl
                exact ⟨k + 1, Nat.succ_lt_succ hk,
                  by simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1] using h1⟩
      obtain ⟨mi, hmi, hmatch⟩ := hmem
      obtain ⟨d, hd, ci, hci, hallEq⟩ := allCtors_getElem_spec decl hmi
      rw [hallEq] at hmatch; dsimp only at hmatch; rw [List.getElem?_eq_getElem hd] at hmatch
      subst hmatch
      have hne : decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
          (decl.types[d].ctors[ci].fields.mapIdx fun i fi =>
            (decl.shiftRec fi).liftN (decl.types.length + decl.allCtors.length) i) ≠ [] := by
        intro h0
        have hl : (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
            (decl.types[d].ctors[ci].fields.mapIdx fun i fi =>
              (decl.shiftRec fi).liftN (decl.types.length + decl.allCtors.length) i)).length = 0 :=
              by
          rw [h0]; rfl
        simp only [List.length_append, VInductDecl.motiveTele, List.length_mapIdx] at hl
        omega
      exact ⟨hLamsHead _ _ hne, hLamsHead _ _ hne⟩
    · unfold VInductDecl.kDefEq? at hK
      cases hisK : decl.isK with
      | false => simp [hisK] at hK
      | true =>
        simp only [hisK, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hK
        cases hts : decl.types with
        | nil => rw [hts] at hK; cases hK
        | cons it rest =>
          cases rest with
          | cons _ _ => rw [hts] at hK; cases hK
          | nil =>
            rw [hts] at hK; dsimp only at hK
            cases hcs : it.ctors with
            | nil => rw [hcs] at hK; cases hK
            | cons c restC =>
              cases restC with
              | cons _ _ => rw [hcs] at hK; cases hK
              | nil =>
                rw [hcs] at hK; dsimp only at hK; injection hK with hEq; subst hEq
                have hne : decl.params.map decl.shiftRec ++
                    [decl.motiveBase it, decl.minorBase 0 c,
                      VExpr.apps (.const it.name decl.indLvlsInRec)
                        (VExpr.bvars decl.numParams 2 ++ c.indices.map fun idx =>
                          (decl.shiftRec idx).liftN 2 0)] ≠ [] := by
                  intro h0; have hl := congrArg List.length h0; simp at hl
                exact ⟨hLamsHead _ _ hne, hLamsHead _ _ hne⟩
    · unfold VInductDecl.structEtaDefEq? at hEta
      cases hcond : (decl.isNonRecStruct && decl.largeElim) with
      | false => simp [hcond] at hEta
      | true =>
        simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEta
        cases hts : decl.types with
        | nil => rw [hts] at hEta; cases hEta
        | cons it rest =>
          cases rest with
          | cons _ _ => rw [hts] at hEta; cases hEta
          | nil =>
            rw [hts] at hEta; dsimp only at hEta
            cases hcs : it.ctors with
            | nil => rw [hcs] at hEta; cases hEta
            | cons c restC =>
              cases restC with
              | cons _ _ => rw [hcs] at hEta; cases hEta
              | nil =>
                rw [hcs] at hEta; dsimp only at hEta; injection hEta with hEq; subst hEq
                have hne : decl.params ++
                  [VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 0)] ≠ [] :=
                  by
                  intro h0; have hl := congrArg List.length h0; simp at hl
                exact ⟨hLamsHead _ _ hne, hLamsHead _ _ hne⟩
    · unfold VInductDecl.projRedDefEqs at hProj
      cases hcond : (decl.isNonRecStruct && decl.largeElim) with
      | false => simp [hcond] at hProj
      | true =>
        simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hProj
        cases hts : decl.types with
        | nil => rw [hts] at hProj; cases hProj
        | cons it rest =>
          cases rest with
          | cons _ _ => rw [hts] at hProj; cases hProj
          | nil =>
            rw [hts] at hProj; dsimp only at hProj
            cases hcs : it.ctors with
            | nil => rw [hcs] at hProj; cases hProj
            | cons c restC =>
              cases restC with
              | cons _ _ => rw [hcs] at hProj; cases hProj
              | nil =>
                rw [hcs] at hProj; dsimp only at hProj
                obtain ⟨i, hiR, rfl⟩ := List.mem_map.mp hProj
                have hi : i < c.fields.length := List.mem_range.mp hiR
                have hne : decl.params ++ c.fields ≠ [] := by
                  intro h0; have hl := congrArg List.length h0
                  simp only [List.length_append, List.length_nil] at hl; omega
                exact ⟨hLamsHead _ _ hne, hLamsHead _ _ hne⟩
    · unfold VInductDecl.unitEqDefEq? at hUnit
      cases hu : decl.isUnitStruct with
      | false => simp [hu] at hUnit
      | true =>
        simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hUnit
        cases hts : decl.types with
        | nil => rw [hts] at hUnit; cases hUnit
        | cons it rest =>
          cases rest with
          | cons _ _ => rw [hts] at hUnit; cases hUnit
          | nil =>
            rw [hts] at hUnit; dsimp only at hUnit; injection hUnit with hEq; subst hEq
            have hne : decl.params ++
                [VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 0),
                 VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 1)] ≠ [] := by
              intro h0; have hl := congrArg List.length h0; simp at hl
            exact ⟨hLamsHead _ _ hne, hLamsHead _ _ hne⟩
  refine ⟨h1, fun df hdfOld hdfNew => ?_⟩
  -- Every `df ∈ decl.allDefEqs` uses at least one fresh constant of `decl` (either `it.name.mkRec`
  -- in `lhs` or `it.name` in `type`)!
  have hLamsConst : ∀ (p : VName → Bool) (ts : List VExpr) (b : VExpr),
      (VExpr.lams ts b).hasConst p = false → b.hasConst p = false := by
    intro p ts b; induction ts with
    | nil => intro h; exact h
    | cons _ _ ih =>
      intro h
      simp only [VExpr.lams, List.foldr_cons, VExpr.hasConst, Bool.or_eq_false_iff] at h
      exact ih h.2
  have hForallsConst : ∀ (p : VName → Bool) (ts : List VExpr) (b : VExpr),
      (VExpr.foralls ts b).hasConst p = false → b.hasConst p = false := by
    intro p ts b; induction ts with
    | nil => intro h; exact h
    | cons _ _ ih =>
      intro h
      simp only [VExpr.foralls, List.foldr_cons, VExpr.hasConst, Bool.or_eq_false_iff] at h
      exact ih h.2
  have hAppsConst : ∀ (p : VName → Bool) (f : VExpr) (as : List VExpr),
      (f.apps as).hasConst p = false → f.hasConst p = false := by
    intro p f as; induction as generalizing f with
    | nil => intro h; exact h
    | cons a rs ih =>
      intro h; simp only [VExpr.apps, List.foldl_cons] at h
      have h1 := ih (.app f a) h
      simp only [VExpr.hasConst, Bool.or_eq_false_iff] at h1
      exact h1.1
  have hOldL := (huses.2 df hdfOld).1
  have hOldT := (huses.2 df hdfOld).2.2
  simp only [VInductDecl.allDefEqs, List.mem_append, Option.mem_toList] at hdfNew
  rcases hdfNew with (((hIota | hK) | hEta) | hProj) | hUnit
  · have hmem : ∃ (mi : Nat) (hmi : mi < decl.allCtors.length),
        match decl.types[decl.allCtors[mi].1]? with
        | some it => df = decl.mkIotaDefEq decl.allCtors[mi].1 mi it decl.allCtors[mi].2
        | none => False := by
      unfold VInductDecl.iotaDefEqs at hIota
      suffices ∀ (base : Nat) (xs : List (Nat × VInductCtor)),
          df ∈ VInductDecl.iotaDefEqs.go decl base xs →
          ∃ (k : Nat) (hk : k < xs.length),
            match decl.types[xs[k].1]? with
            | some it => df = decl.mkIotaDefEq xs[k].1 (base + k) it xs[k].2
            | none => False by
        obtain ⟨k, hk, h⟩ := this 0 decl.allCtors hIota
        exact ⟨k, hk, by simpa only [Nat.zero_add] using h⟩
      intro base xs; induction xs generalizing base with
      | nil => intro h; cases h
      | cons q rs ih =>
        intro h; cases q with
        | mk d c =>
          simp only [VInductDecl.iotaDefEqs.go] at h
          cases hget : decl.types[d]? with
          | none =>
            rw [hget] at h; obtain ⟨k, hk, h1⟩ := ih (base + 1) h
            exact ⟨k + 1, Nat.succ_lt_succ hk,
              by simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1] using h1⟩
          | some it =>
            rw [hget] at h
            rcases List.mem_cons.mp h with rfl | htl
            · exact ⟨0, Nat.zero_lt_succ _, by simp [hget]⟩
            · obtain ⟨k, hk, h1⟩ := ih (base + 1) htl
              exact ⟨k + 1, Nat.succ_lt_succ hk,
                by simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1] using h1⟩
    obtain ⟨mi, hmi, hmatch⟩ := hmem
    obtain ⟨d, hd, ci, hci, hallEq⟩ := allCtors_getElem_spec decl hmi
    rw [hallEq] at hmatch; dsimp only at hmatch; rw [List.getElem?_eq_getElem hd] at hmatch
    subst hmatch
    have h0 := hAppsConst _ _ _ (hLamsConst _ _ _ hOldL)
    have hfr := hwf.names_fresh decl.types[d].name.mkRec (by
      simp only [VInductDecl.allDeclaredNames, List.mem_append];
        exact Or.inr (List.mem_map.mpr ⟨_, List.getElem_mem hd, rfl⟩))
    simp [VExpr.hasConst, hfr] at h0
  · unfold VInductDecl.kDefEq? at hK
    cases hisK : decl.isK with
    | false => simp [hisK] at hK
    | true =>
      simp only [hisK, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hK
      cases hts : decl.types with
      | nil => rw [hts] at hK; cases hK
      | cons it rest =>
        cases rest with
        | cons _ _ => rw [hts] at hK; cases hK
        | nil =>
          rw [hts] at hK; dsimp only at hK
          cases hcs : it.ctors with
          | nil => rw [hcs] at hK; cases hK
          | cons c restC =>
            cases restC with
            | cons _ _ => rw [hcs] at hK; cases hK
            | nil =>
              rw [hcs] at hK; dsimp only at hK; injection hK with hEq; subst hEq
              have h0 := hAppsConst _ _ _ (hLamsConst _ _ _ hOldL)
              have hfr := hwf.names_fresh it.name.mkRec (by
                simp only [VInductDecl.allDeclaredNames, List.mem_append, hts];
                  exact Or.inr (by simp))
              simp [VExpr.hasConst, hfr] at h0
  · unfold VInductDecl.structEtaDefEq? at hEta
    cases hcond : (decl.isNonRecStruct && decl.largeElim) with
    | false => simp [hcond] at hEta
    | true =>
      simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEta
      cases hts : decl.types with
      | nil => rw [hts] at hEta; cases hEta
      | cons it rest =>
        cases rest with
        | cons _ _ => rw [hts] at hEta; cases hEta
        | nil =>
          rw [hts] at hEta; dsimp only at hEta
          cases hcs : it.ctors with
          | nil => rw [hcs] at hEta; cases hEta
          | cons c restC =>
            cases restC with
            | cons _ _ => rw [hcs] at hEta; cases hEta
            | nil =>
              rw [hcs] at hEta; dsimp only at hEta; injection hEta with hEq; subst hEq
              have h0 := hAppsConst _ _ _ (hForallsConst _ _ _ hOldT)
              have hfr := hwf.names_fresh it.name (by
                simp only [VInductDecl.allDeclaredNames, List.mem_append, hts];
                  exact Or.inl (Or.inl (by simp)))
              simp [VExpr.hasConst, hfr] at h0
  · unfold VInductDecl.projRedDefEqs at hProj
    cases hcond : (decl.isNonRecStruct && decl.largeElim) with
    | false => simp [hcond] at hProj
    | true =>
      simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hProj
      cases hts : decl.types with
      | nil => rw [hts] at hProj; cases hProj
      | cons it rest =>
        cases rest with
        | cons _ _ => rw [hts] at hProj; cases hProj
        | nil =>
          rw [hts] at hProj; dsimp only at hProj
          cases hcs : it.ctors with
          | nil => rw [hcs] at hProj; cases hProj
          | cons c restC =>
            cases restC with
            | cons _ _ => rw [hcs] at hProj; cases hProj
            | nil =>
              rw [hcs] at hProj; dsimp only at hProj
              obtain ⟨i, _, rfl⟩ := List.mem_map.mp hProj
              have h0 := hAppsConst _ _ _ (hLamsConst _ _ _ hOldL)
              have hfr := hwf.names_fresh it.name.mkRec (by
                simp only [VInductDecl.allDeclaredNames, List.mem_append, hts];
                  exact Or.inr (by simp))
              simp [VExpr.hasConst, hfr] at h0
  · unfold VInductDecl.unitEqDefEq? at hUnit
    cases hu : decl.isUnitStruct with
    | false => simp [hu] at hUnit
    | true =>
      simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hUnit
      cases hts : decl.types with
      | nil => rw [hts] at hUnit; cases hUnit
      | cons it rest =>
        cases rest with
        | cons _ _ => rw [hts] at hUnit; cases hUnit
        | nil =>
          rw [hts] at hUnit; dsimp only at hUnit; injection hUnit with hEq; subst hEq
          have h0 := hAppsConst _ _ _ (hForallsConst _ _ _ hOldT)
          have hfr := hwf.names_fresh it.name (by
            simp only [VInductDecl.allDeclaredNames, List.mem_append, hts];
              exact Or.inl (Or.inl (by simp)))
          simp [VExpr.hasConst, hfr] at h0

/-- Preservation of `DefEqSubtermOk` across `VInductDecl.addInduct`! -/
theorem defEqSubtermOk_addInduct {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop}
    (huses : EnvUsesOnlyDeclared env) (hwf : decl.WF env)
    (hsub : DefEqSubtermOk H bud env M) :
    DefEqSubtermOk H (addInductBudget (InBound := InBound) bud decl okInd) (decl.addInduct env)
      (addInductInterp H M decl) := by
  obtain ⟨hLamHead, hFreshDF⟩ := allDefEqs_lam_headed_and_fresh huses hwf
  intro df us hdf hlen hok
  simp only [VInductDecl.addInduct, VEnv.addDefEqList] at hdf
  rcases hdf with hdfOld | hdfNew
  · have heqDef : (decl.addRecs (decl.addCtors (decl.addIndTypes env))).defeqs = env.defeqs := by
      have h1 : ∀ (ts : List VInductType) (e : VEnv),
          (ts.foldl (fun acc it =>
            acc.addConstRaw it.name ⟨decl.uvars, decl.indTypeExpr it⟩) e).defeqs = e.defeqs := by
        intro ts; induction ts with
        | nil => intro _; rfl
        | cons _ _ ih => intro e; exact ih _
      have h2 : ∀ (ts : List VInductType) (e : VEnv),
          (ts.foldl (fun acc it => it.ctors.foldl (fun acc' c =>
            acc'.addConstRaw c.name ⟨decl.uvars,
              decl.ctorTypeExpr it c⟩) acc) e).defeqs = e.defeqs := by
        intro ts; induction ts with
        | nil => intro _; rfl
        | cons it _ ih =>
          intro e; rw [List.foldl_cons, ih]
          generalize it.ctors = cs; induction cs generalizing e with
          | nil => rfl
          | cons _ _ ihc => exact ihc _
      have h3 : ∀ (d0 : Nat) (e : VEnv) (ts : List VInductType),
          (VInductDecl.addRecs.go decl d0 e ts).defeqs = e.defeqs := by
        intro d0 e ts; induction ts generalizing d0 e with
        | nil => rfl
        | cons _ _ ih => exact ih (d0 + 1) _
      exact (h3 0 _ decl.types).trans ((h2 decl.types _).trans (h1 decl.types env))
    rw [heqDef] at hdfOld
    have hnotNew := hFreshDF df hdfOld
    simp only [VInductDecl.allDefEqs, List.mem_append, not_or] at hnotNew
    have hokOld : bud.okDefEq df us := by
      dsimp only [addInductBudget] at hok
      rw [ite_eq_right (by rintro (h | h); exact hnotNew.1.1.1.1 h; exact hnotNew.1.1.1.2 h),
        ite_eq_right
          (by
            rintro (h | h | h); exact hnotNew.1.1.2 h; exact hnotNew.1.2 h;
            exact hnotNew.2 h)] at hok
      exact hok
    obtain ⟨hL, hR⟩ := hsub df us hdfOld hlen hokOld
    have hle := VInductDecl.le_addInduct hwf
    have hAgree : ∀ c vs, (env.constants c).isNone = false →
        (addInductInterp H M decl).val c vs = M.val c vs := by
      intro c vs hc
      apply addInductInterp_old
      intro hmem; rw [hwf.names_fresh c hmem] at hc; cases hc
    have hu := huses.2 df hdfOld
    have hTyEq : evalExpr H (addInductInterp H M decl) (fun i => us.getD i 0) [] df.type =
        evalExpr H M (fun i => us.getD i 0) [] df.type :=
      evalExpr_hasConst_false H _ hu.2.2 hAgree []
    have hleC : ∀ c, (env.constants c).isSome = true →
        (decl.addInduct env).constants c = env.constants c := by
      intro c hc
      cases h0 : env.constants c with
      | none => simp [h0] at hc
      | some ci => exact hle.1 c ci h0
    have hAgreeSome : ∀ c vs, (env.constants c).isSome = true →
        (addInductInterp H M decl).val c vs = M.val c vs := by
      intro c vs hc
      cases h0 : env.constants c with
      | none => simp [h0] at hc
      | some ci => exact hAgree c vs (by simp [h0])
    refine ⟨?_, ?_⟩
    · rw [hTyEq]
      exact semTyped_congr_env_const hleC hAgreeSome huses hu.1 hL
    · rw [hTyEq]
      exact semTyped_congr_env_const hleC hAgreeSome huses hu.2.1 hR
  · obtain ⟨⟨A1, b1, hL⟩, ⟨A2, b2, hR⟩⟩ := hLamHead df hdfNew
    rw [hL, hR]
    exact ⟨trivial, trivial⟩

/-- **Crown Jewel Inductive Extension Preservation Theorem (`envModel_addInduct`)**:
extending a sound environment model `(env, M)` with ANY well-formed mutual non-nested inductive
declaration `decl` (`InductWFB InBound bud env decl okInd`) produces a complete `EnvModel` of
`decl.addInduct env`! (`0` `sorry`, `<= std3`) -/
theorem envModel_addInduct {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd) :
    EnvModel H (addInductBudget (InBound := InBound) bud decl okInd) (decl.addInduct env)
      (addInductInterp H M decl) := by
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  let M_ctors := addCtorsInterp H M M_ind decl
  let M_rec := addInductInterp H M decl
  have hlook := addInduct_const_lookup hwfb.wf
  have hnd := hwfb.wf.names_nodup
  simp only [VInductDecl.allDeclaredNames, List.nodup_append] at hnd
  have hMind := envModel_addIndTypes_final hcl huses hM hwfb
  refine ⟨?_, ?_⟩
  · -- 1. All constants in `decl.addInduct env` are semantically typed!
    intro c ci us hc hlen hok
    by_cases hmem : c ∈ decl.allDeclaredNames
    · simp only [VInductDecl.allDeclaredNames, List.mem_append] at hmem
      rcases hmem with (hInd | hCtor) | hRec
      · -- Inductive type former `I_d`
        obtain ⟨d, hd, hEq⟩ := List.mem_iff_getElem.mp hInd
        simp only [List.length_map] at hd; simp only [List.getElem_map] at hEq; subst hEq
        rw [hlook.1 d hd] at hc; cases hc
        have hokI : okInd us := by
          dsimp only [addInductBudget] at hok
          have hcInd : decl.indNames.contains decl.types[d].name = true :=
            List.contains_iff_mem.mpr (List.mem_map.mpr ⟨_, List.getElem_mem hd, rfl⟩)
          simp only [hcInd, Bool.true_or, ↓reduceIte] at hok; exact hok
        have hnotC : decl.types[d].name ∉ decl.types.flatMap fun it =>
          it.ctors.map VInductCtor.name := fun hm =>
          hnd.1.2.2 _ (List.mem_map.mpr ⟨_, List.getElem_mem hd, rfl⟩) _ hm rfl
        have hValEq : M_rec.val decl.types[d].name us = M_ind.val decl.types[d].name us :=
          (addInductInterp_not_rec (ind_not_rec_name hwfb.wf hd)).trans (addCtorsInterp_not_ctor
            hnotC)
        have hTyIndOnly : (decl.indTypeExpr decl.types[d]).hasConst
            (fun n => ((decl.addIndTypes env).constants n).isNone) = false := by
          unfold VInductDecl.indTypeExpr
          apply hasConst_foralls _ rfl
          intro a ha
          rcases List.mem_append.mp ha with h1 | h2
          · exact (decl_params_levelWF_and_indOnly huses hwfb.wf a h1).2
          · exact (decl_indices_levelWF_and_indOnly huses hwfb.wf hd a h2).2
        have hTyEq : evalExpr H M_rec (fun i => us.getD i 0) [] (decl.indTypeExpr decl.types[d]) =
            evalExpr H M_ind (fun i => us.getD i 0) [] (decl.indTypeExpr decl.types[d]) :=
          (evalExpr_addInductInterp_noRec _ _ (hasConst_noRec_of_indOnly hwfb.wf hTyIndOnly)).trans
            (evalExpr_addCtorsInterp_indOnly hwfb.wf _ _ hTyIndOnly)
        dsimp only
        rw [hValEq, hTyEq]
        have hbud1 : (addIndTypesBudget bud decl okInd).okConst decl.types[d].name us := by
          dsimp only [addIndTypesBudget]
          have hcInd : decl.indNames.contains decl.types[d].name = true :=
            List.contains_iff_mem.mpr (List.mem_map.mpr ⟨_, List.getElem_mem hd, rfl⟩)
          simp only [hcInd, ↓reduceIte]; exact hokI
        exact hMind.consts_ok decl.types[d].name ⟨decl.uvars, decl.indTypeExpr decl.types[d]⟩ us
          (addIndTypes_lookup_getElem hwfb.wf hd) hlen hbud1
      · -- Constructor `c_{d, ci}`
        obtain ⟨it, hit, hmemC⟩ := List.mem_flatMap.mp hCtor
        obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.mp hit
        obtain ⟨ci', hci', hEq⟩ := List.mem_iff_getElem.mp hmemC
        simp only [List.length_map] at hci'; simp only [List.getElem_map] at hEq; subst hEq
        rw [hlook.2.1 d hd ci' hci'] at hc; cases hc
        have hokI : okInd us := by
          dsimp only [addInductBudget] at hok
          have hcC : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains
              decl.types[d].ctors[ci'].name = true :=
            List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨_, List.getElem_mem hd,
              List.mem_map.mpr ⟨_, List.getElem_mem hci', rfl⟩⟩)
          simp only [hcC, Bool.or_true, ↓reduceIte] at hok; exact hok
        have hValEq : M_rec.val decl.types[d].ctors[ci'].name us =
          M_ctors.val decl.types[d].ctors[ci'].name us :=
          addInductInterp_not_rec (ctor_not_rec_name hwfb.wf hd hci')
        have hTyIndOnly : (decl.ctorTypeExpr decl.types[d] decl.types[d].ctors[ci']).hasConst
            (fun n => ((decl.addIndTypes env).constants n).isNone) = false := by
          unfold VInductDecl.ctorTypeExpr
          apply hasConst_foralls
          · intro a ha
            rcases List.mem_append.mp ha with h1 | h2
            · exact (decl_params_levelWF_and_indOnly huses hwfb.wf a h1).2
            · exact ((decl_ctorFields_levelWF_and_indOnly huses hwfb.wf hd hci').1 a h2).2
          · apply hasConst_apps (by simp [VExpr.hasConst, addIndTypes_lookup_getElem hwfb.wf hd])
            intro a ha
            rcases List.mem_append.mp ha with h1 | h2
            · exact hasConst_bvars _ _ _ a h1
            · exact ((decl_ctorFields_levelWF_and_indOnly huses hwfb.wf hd hci').2 a h2).2
        have hTyEq : evalExpr H M_rec (fun i =>
          us.getD i 0) [] (decl.ctorTypeExpr decl.types[d] decl.types[d].ctors[ci']) =
            evalExpr H M_ind (fun i =>
              us.getD i 0) [] (decl.ctorTypeExpr decl.types[d] decl.types[d].ctors[ci']) :=
          (evalExpr_addInductInterp_noRec _ _ (hasConst_noRec_of_indOnly hwfb.wf hTyIndOnly)).trans
            (evalExpr_addCtorsInterp_indOnly hwfb.wf _ _ hTyIndOnly)
        dsimp only
        rw [hValEq, hTyEq]
        exact ctor_typing_ok hcl huses hM hsub hwfb hlen hokI hd hci'
      · -- Recursor `I_d.rec`
        obtain ⟨d, hd, hEq⟩ := List.mem_iff_getElem.mp hRec
        simp only [List.length_map] at hd; simp only [List.getElem_map] at hEq; subst hEq
        rw [hlook.2.2 d hd] at hc; cases hc
        have hnotIC : (decl.indNames.contains decl.types[d].name.mkRec ||
            (decl.types.flatMap fun it =>
              it.ctors.map VInductCtor.name).contains decl.types[d].name.mkRec) = false := by
          rw [Bool.or_eq_false_iff]
          constructor
          · cases h0 : decl.indNames.contains decl.types[d].name.mkRec with
            | false => rfl
            | true =>
              exact False.elim (hnd.2.2 _ (List.mem_append_left _ (List.contains_iff_mem.mp h0))
                _ (List.mem_map.mpr ⟨_, List.getElem_mem hd, rfl⟩) rfl)
          · cases h0 : (decl.types.flatMap fun it =>
              it.ctors.map VInductCtor.name).contains decl.types[d].name.mkRec with
            | false => rfl
            | true =>
              exact False.elim (hnd.2.2 _ (List.mem_append_right _ (List.contains_iff_mem.mp h0))
                _ (List.mem_map.mpr ⟨_, List.getElem_mem hd, rfl⟩) rfl)
        have hcRec : (decl.types.map fun it =>
          it.name.mkRec).contains decl.types[d].name.mkRec = true :=
          List.contains_iff_mem.mpr (List.mem_map.mpr ⟨_, List.getElem_mem hd, rfl⟩)
        have hokRec : okInd (usIndOfRec decl us) ∧ InBound (elimUnivOfRec decl us) := by
          dsimp only [addInductBudget] at hok
          rw [hnotIC, hcRec] at hok; simpa using hok
        have hRecTyNoRec : (decl.recTypeExpr d decl.types[d]).hasConst
            (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false := by
          unfold VInductDecl.recTypeExpr
          apply hasConst_foralls
          · intro a ha
            rcases List.mem_append.mp ha with ha1 | ha2
            · rcases List.mem_append.mp ha1 with ha1a | ha1b
              · rcases List.mem_append.mp ha1a with h1 | h3
                · rcases List.mem_append.mp h1 with hPmem | hMmem
                  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hPmem
                    rw [hasConst_shiftRec]
                    exact hasConst_noRec_of_indOnly hwfb.wf (decl_params_levelWF_and_indOnly huses
                      hwfb.wf e he).2
                  · obtain ⟨d', hd', rfl⟩ := List.mem_iff_getElem.mp hMmem
                    simp only [VInductDecl.motiveTele, List.length_mapIdx] at hd'
                    simp only [VInductDecl.motiveTele, List.getElem_mapIdx, hasConst_liftN]
                    exact motiveBase_noRec huses hwfb.wf hd'
                · obtain ⟨mi, hmi, rfl⟩ := List.mem_iff_getElem.mp h3
                  simp only [VInductDecl.minorTele, List.length_mapIdx] at hmi
                  obtain ⟨d', hd', ci', hci', hallEq⟩ := allCtors_getElem_spec decl hmi
                  simp only [VInductDecl.minorTele, List.getElem_mapIdx, hallEq, hasConst_liftN]
                  exact minorBase_noRec huses hwfb.wf hd' hci'
              · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha1b
                simp only [List.length_mapIdx] at hj
                simp only [List.getElem_mapIdx, hasConst_liftN, hasConst_shiftRec]
                exact hasConst_noRec_of_indOnly hwfb.wf (decl_indices_levelWF_and_indOnly huses
                  hwfb.wf hd _ (List.getElem_mem hj)).2
            · simp only [List.mem_singleton] at ha2; subst ha2
              have hIndNo : (decl.types.map fun it =>
                it.name.mkRec).contains decl.types[d].name = false := by
                cases h0 : (decl.types.map fun it => it.name.mkRec).contains decl.types[d].name with
                | false => rfl
                | true => exact False.elim (ind_not_rec_name hwfb.wf hd (List.contains_iff_mem.mp
                    h0))
              apply hasConst_apps (show (VExpr.const decl.types[d].name decl.indLvlsInRec).hasConst
                  (fun n => (decl.types.map fun it =>
                    it.name.mkRec).contains n) = false from hIndNo)
              intro x hx
              rcases List.mem_append.mp hx with h1 | h2
              · exact hasConst_bvars _ _ _ x h1
              · exact hasConst_bvars _ _ _ x h2
          · apply hasConst_apps rfl
            intro a ha
            rcases List.mem_append.mp ha with h1 | h2
            · exact hasConst_bvars _ _ _ a h1
            · simp only [List.mem_singleton] at h2; subst h2; rfl
        dsimp only
        rw [evalExpr_addInductInterp_noRec _ _ hRecTyNoRec]
        exact rec_typing_ok hcl huses hM hsub hwfb hlen hokRec.1 hokRec.2 hd
    · -- Old constant from `env`
      rw [addInduct_lookup_old hmem] at hc
      have hnotAll : ∀ nm ∈ decl.allDeclaredNames, c ≠ nm := fun nm hnm heq => hmem (heq ▸ hnm)
      have hokOld : bud.okConst c us := by
        dsimp only [addInductBudget] at hok
        have h1 : (decl.indNames.contains c ||
            (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c) = false := by
          rw [Bool.or_eq_false_iff]
          constructor
          · cases h0 : decl.indNames.contains c with
            | false => rfl
            | true =>
              exact False.elim (hmem
                (by
                  simp only [VInductDecl.allDeclaredNames, List.mem_append];
                  exact Or.inl (Or.inl (List.contains_iff_mem.mp h0))))
          · cases h0 : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c with
            | false => rfl
            | true =>
              exact False.elim (hmem
                (by
                  simp only [VInductDecl.allDeclaredNames, List.mem_append];
                  exact Or.inl (Or.inr (List.contains_iff_mem.mp h0))))
        have h2 : (decl.types.map fun it => it.name.mkRec).contains c = false := by
          cases h0 : (decl.types.map fun it => it.name.mkRec).contains c with
          | false => rfl
          | true =>
            exact False.elim (hmem
              (by
                simp only [VInductDecl.allDeclaredNames, List.mem_append];
                exact Or.inr (List.contains_iff_mem.mp h0)))
        rw [h1, h2] at hok; simpa using hok
      have hAgree : ∀ n vs, (env.constants n).isNone = false → M_rec.val n vs = M.val n vs := by
        intro n vs hn; apply addInductInterp_old; intro hm; rw [hwfb.wf.names_fresh n hm] at hn;
          cases hn
      dsimp only
      rw [addInductInterp_old hmem, evalExpr_hasConst_false H _ (huses.1 c ci hc) hAgree]
      exact hM.consts_ok c ci us hc hlen hokOld
  · -- 2. All `VDefEq`s in `decl.addInduct env` hold semantically!
    intro df us hdf hlen hok
    simp only [VInductDecl.addInduct, VEnv.addDefEqList] at hdf
    rcases hdf with hdfOld | hdfNew
    · have heqDef : (decl.addRecs (decl.addCtors (decl.addIndTypes env))).defeqs = env.defeqs := by
        have h1 : ∀ (ts : List VInductType) (e : VEnv),
            (ts.foldl (fun acc it =>
              acc.addConstRaw it.name ⟨decl.uvars, decl.indTypeExpr it⟩) e).defeqs = e.defeqs := by
          intro ts; induction ts with
          | nil => intro _; rfl
          | cons _ _ ih => intro e; exact ih _
        have h2 : ∀ (ts : List VInductType) (e : VEnv),
            (ts.foldl (fun acc it => it.ctors.foldl (fun acc' c =>
              acc'.addConstRaw c.name ⟨decl.uvars,
                decl.ctorTypeExpr it c⟩) acc) e).defeqs = e.defeqs := by
          intro ts; induction ts with
          | nil => intro _; rfl
          | cons it _ ih =>
            intro e; rw [List.foldl_cons, ih]
            generalize it.ctors = cs; induction cs generalizing e with
            | nil => rfl
            | cons _ _ ihc => exact ihc _
        have h3 : ∀ (d0 : Nat) (e : VEnv) (ts : List VInductType),
            (VInductDecl.addRecs.go decl d0 e ts).defeqs = e.defeqs := by
          intro d0 e ts; induction ts generalizing d0 e with
          | nil => rfl
          | cons _ _ ih => exact ih (d0 + 1) _
        exact (h3 0 _ decl.types).trans ((h2 decl.types _).trans (h1 decl.types env))
      rw [heqDef] at hdfOld
      have hnotNew := (allDefEqs_lam_headed_and_fresh huses hwfb.wf).2 df hdfOld
      simp only [VInductDecl.allDefEqs, List.mem_append, not_or] at hnotNew
      have hokOld : bud.okDefEq df us := by
        dsimp only [addInductBudget] at hok
        rw [ite_eq_right (by rintro (h | h); exact hnotNew.1.1.1.1 h; exact hnotNew.1.1.1.2 h),
          ite_eq_right
            (by
              rintro (h | h | h); exact hnotNew.1.1.2 h; exact hnotNew.1.2 h;
              exact hnotNew.2 h)] at hok
        exact hok
      have hAgree : ∀ n vs, (env.constants n).isNone = false → M_rec.val n vs = M.val n vs := by
        intro n vs hn; apply addInductInterp_old; intro hm; rw [hwfb.wf.names_fresh n hm] at hn;
          cases hn
      have hu := huses.2 df hdfOld
      dsimp only
      rw [evalExpr_hasConst_false H _ hu.1 hAgree, evalExpr_hasConst_false H _ hu.2.1 hAgree,
        evalExpr_hasConst_false H _ hu.2.2 hAgree]
      exact hM.defeqs_ok df us hdfOld hlen hokOld
    · simp only [VInductDecl.allDefEqs, List.mem_append, Option.mem_toList] at hdfNew
      rcases hdfNew with (((hIota | hK) | hEta) | hProj) | hUnit
      · have hokR : okInd (usIndOfRec decl us) ∧ InBound (elimUnivOfRec decl us) := by
          dsimp only [addInductBudget] at hok
          rw [ite_eq_left (Or.inl hIota)] at hok; exact hok
        exact iotaDefEqs_ok hcl huses hM hsub hwfb hIota hlen hokR.1 hokR.2
      · have hokR : okInd (usIndOfRec decl us) ∧ InBound (elimUnivOfRec decl us) := by
          dsimp only [addInductBudget] at hok
          rw [ite_eq_left (Or.inr (Option.mem_toList.mpr hK))] at hok; exact hok
        exact kDefEq_ok hcl huses hM hsub hwfb hK hlen hokR.1 hokR.2
      · by_cases h1 : df ∈ decl.iotaDefEqs ∨ df ∈ decl.kDefEq?.toList
        · have hokR : okInd (usIndOfRec decl us) ∧ InBound (elimUnivOfRec decl us) := by
            dsimp only [addInductBudget] at hok; rw [ite_eq_left h1] at hok; exact hok
          rcases h1 with hIota' | hK'
          · exact iotaDefEqs_ok hcl huses hM hsub hwfb hIota' hlen hokR.1 hokR.2
          · exact kDefEq_ok hcl huses hM hsub hwfb (Option.mem_toList.mp hK') hlen hokR.1 hokR.2
        · have hokI : okInd us := by
            dsimp only [addInductBudget] at hok
            rw [ite_eq_right h1, ite_eq_left (Or.inl (Option.mem_toList.mpr hEta))] at hok;
              exact hok
          exact structEtaDefEq_ok hcl huses hM hsub hwfb hEta hlen hokI
      · by_cases h1 : df ∈ decl.iotaDefEqs ∨ df ∈ decl.kDefEq?.toList
        · have hokR : okInd (usIndOfRec decl us) ∧ InBound (elimUnivOfRec decl us) := by
            dsimp only [addInductBudget] at hok; rw [ite_eq_left h1] at hok; exact hok
          rcases h1 with hIota' | hK'
          · exact iotaDefEqs_ok hcl huses hM hsub hwfb hIota' hlen hokR.1 hokR.2
          · exact kDefEq_ok hcl huses hM hsub hwfb (Option.mem_toList.mp hK') hlen hokR.1 hokR.2
        · have hokI : okInd us := by
            dsimp only [addInductBudget] at hok
            rw [ite_eq_right h1, ite_eq_left (Or.inr (Or.inl hProj))] at hok; exact hok
          exact projRedDefEqs_ok hcl huses hM hsub hwfb hProj hlen hokI
      · by_cases h1 : df ∈ decl.iotaDefEqs ∨ df ∈ decl.kDefEq?.toList
        · have hokR : okInd (usIndOfRec decl us) ∧ InBound (elimUnivOfRec decl us) := by
            dsimp only [addInductBudget] at hok; rw [ite_eq_left h1] at hok; exact hok
          rcases h1 with hIota' | hK'
          · exact iotaDefEqs_ok hcl huses hM hsub hwfb hIota' hlen hokR.1 hokR.2
          · exact kDefEq_ok hcl huses hM hsub hwfb (Option.mem_toList.mp hK') hlen hokR.1 hokR.2
        · have hokI : okInd us := by
            dsimp only [addInductBudget] at hok
            rw [ite_eq_right h1,
              ite_eq_left (Or.inr (Or.inr (Option.mem_toList.mpr hUnit)))] at hok; exact hok
          exact unitEqDefEq_ok hcl huses hM hwfb hUnit hlen hokI

/-! ## 4. Canonical Semantic Hooks for `addInductInterp` -/

theorem addInductInterp_hasCanonicalFalse {InBound : Nat → Prop} {H : SemHierarchy InBound}
    (M : ConstInterp H) :
    HasCanonicalFalse H (addInductInterp H M canonFalseDecl) (VName.mkStr1 "False") := by
  dsimp only [HasCanonicalFalse]
  have h1 : (VName.mkStr1 "False") ∉ canonFalseDecl.types.map fun it => it.name.mkRec := by
    simp [canonFalseDecl, VName.mkRec]; exact VName.mkStr1_ne_mkStr2 "False" "False" "rec"
  have h2 : (VName.mkStr1 "False") ∉ canonFalseDecl.types.flatMap fun it =>
    it.ctors.map VInductCtor.name := by
    simp [canonFalseDecl]
  rw [addInductInterp_not_rec h1, addCtorsInterp_not_ctor h2]
  exact indFamilyX_false M

theorem addInductInterp_hasCanonicalEq {InBound : Nat → Prop} {H : SemHierarchy InBound}
    (M : ConstInterp H) :
    HasCanonicalEq H (addInductInterp H M canonEqDecl) ∧
    H.rawApp ((addInductInterp H M canonEqDecl).val vNameEq [0]) (H.USetoid 0 H.inBound_zero) =
      H.empty := by
  have h1 : vNameEq ∉ canonEqDecl.types.map fun it => it.name.mkRec := by
    simp [canonEqDecl, vNameEq, VName.mkRec]; exact VName.mkStr1_ne_mkStr2 "Eq" "Eq" "rec"
  have h2 : vNameEq ∉ canonEqDecl.types.flatMap fun it => it.ctors.map VInductCtor.name := by
    simp [canonEqDecl, vNameEq, vNameEqRefl]; exact VName.mkStr1_ne_mkStr2 "Eq" "Eq" "refl"
  have hEq : ∀ us, (addInductInterp H M canonEqDecl).val vNameEq us =
      (addIndTypesInterp H M canonEqDecl (indFamilyX H M canonEqDecl)).val vNameEq us := fun _ =>
    (addInductInterp_not_rec h1).trans (addCtorsInterp_not_ctor h2)
  have h0 := indFamilyX_eq (H := H) M
  refine ⟨fun u hu S a b hS ha hb => ?_, ?_⟩
  · rw [hEq [u]]; exact h0.1 u hu S a b hS ha hb
  · rw [hEq [0]]; exact h0.2

theorem addInductInterp_hasCanonicalIff {InBound : Nat → Prop} {H : SemHierarchy InBound}
    (M : ConstInterp H) :
    HasCanonicalIff H (addInductInterp H M canonIffDecl) := by
  have h1 : vNameIff ∉ canonIffDecl.types.map fun it => it.name.mkRec := by
    simp [canonIffDecl, vNameIff, VName.mkRec]; exact VName.mkStr1_ne_mkStr2 "Iff" "Iff" "rec"
  have h2 : vNameIff ∉ canonIffDecl.types.flatMap fun it => it.ctors.map VInductCtor.name := by
    simp [canonIffDecl, vNameIff]; exact VName.mkStr1_ne_mkStr2 "Iff" "Iff" "intro"
  intro a b ha hb
  rw [addInductInterp_not_rec h1, addCtorsInterp_not_ctor h2]
  exact indFamilyX_iff M a b ha hb

theorem addInductInterp_hasCanonicalNonempty {InBound : Nat → Prop} {H : SemHierarchy InBound}
    (M : ConstInterp H) :
    HasCanonicalNonempty H (addInductInterp H M canonNonemptyDecl) := by
  have h1 : vNameNonempty ∉ canonNonemptyDecl.types.map fun it => it.name.mkRec := by
    simp [canonNonemptyDecl, vNameNonempty, VName.mkRec];
      exact VName.mkStr1_ne_mkStr2 "Nonempty" "Nonempty" "rec"
  have h2 : vNameNonempty ∉ canonNonemptyDecl.types.flatMap fun it =>
    it.ctors.map VInductCtor.name := by
    simp [canonNonemptyDecl, vNameNonempty];
      exact VName.mkStr1_ne_mkStr2 "Nonempty" "Nonempty" "intro"
  intro u hu S hS
  rw [addInductInterp_not_rec h1, addCtorsInterp_not_ctor h2]
  exact indFamilyX_nonempty M u hu S hS

end

end LeanQbe.T.Examples.LeanKernel.Spec.Model
