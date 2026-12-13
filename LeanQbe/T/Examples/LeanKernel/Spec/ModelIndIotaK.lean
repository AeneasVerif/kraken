/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.ModelIndIotaDefEqs

/-!
# Top-Level $\iota$-Reduction & K-Reduction Soundness (`LeanKernel/Spec/ModelIndIotaK`)

Proves semantic soundness of all synthesized $\iota$-reduction and K-reduction `VDefEq`s
in `addInductInterp H M decl` (`0` `sorry`, `<= std3`):
- `mkIotaDefEq_ok` & `iotaDefEqs_ok`: every `df ∈ decl.iotaDefEqs` holds semantically,
- `kDefEq_ok`: if `decl.kDefEq? = some df`, then `df` holds semantically.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.Model

open LeanQbe.T.Examples.LeanKernel.Spec

public section

/-! ## 1. Helper: No-Recursor Checks for $\iota$ / K Telescopes & Bodies -/

private theorem recPrefix_noRec {env : VEnv} {decl : VInductDecl}
    (huses : EnvUsesOnlyDeclared env) (hwf : decl.WF env) :
    ∀ A ∈ (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele),
      A.hasConst (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false := by
  have hP := decl_params_levelWF_and_indOnly huses hwf
  intro A hA
  rcases List.mem_append.mp hA with h1 | h3
  · rcases List.mem_append.mp h1 with hPmem | hMmem
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hPmem
      rw [hasConst_shiftRec]
      exact hasConst_noRec_of_indOnly hwf (hP e he).2
    · obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.mp hMmem
      simp only [VInductDecl.motiveTele, List.length_mapIdx] at hd
      simp only [VInductDecl.motiveTele, List.getElem_mapIdx, hasConst_liftN]
      exact motiveBase_noRec huses hwf hd
  · obtain ⟨mi, hmi, rfl⟩ := List.mem_iff_getElem.mp h3
    simp only [VInductDecl.minorTele, List.length_mapIdx] at hmi
    obtain ⟨d, hd, ci, hci, hallEq⟩ := allCtors_getElem_spec decl hmi
    simp only [VInductDecl.minorTele, List.getElem_mapIdx, hallEq, hasConst_liftN]
    exact minorBase_noRec huses hwf hd hci

private theorem split_recPrefix {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {env : VEnv} {M : ConstInterp H} {decl : VInductDecl} {us_rec : List Nat}
    (huses : EnvUsesOnlyDeclared env) (hwf : decl.WF env)
    (hlen : us_rec.length = decl.recUvars)
    {xs1 xs2 : List H.Val}
    (h : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) [] []
      (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele) xs1 xs2) :
    let v_ind := fun i => (usIndOfRec decl us_rec).getD i 0
    let v_rec := fun i => us_rec.getD i 0
    let M_ctors := addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl
    ∃ ps1 ps2 ms1 ms2 mns1 mns2,
      xs1 = ps1 ++ ms1 ++ mns1 ∧ xs2 = ps2 ++ ms2 ++ mns2 ∧
      TeleRel H M v_ind [] [] decl.params ps1 ps2 ∧
      TeleRel H M_ctors v_rec ps1.reverse ps2.reverse decl.motiveTele ms1 ms2 ∧
      TeleRel H M_ctors v_rec (ms1.reverse ++ ps1.reverse) (ms2.reverse ++ ps2.reverse)
        decl.minorTele mns1 mns2 := by
  intro v_ind v_rec M_ctors
  have hP := decl_params_levelWF_and_indOnly huses hwf
  have hParamsNo := decl_params_hasIndOcc_false huses hwf
  obtain ⟨pm1, pm2, mns1, mns2, h1, h2, hpm, hmns⟩ := h.split_append
  obtain ⟨ps1, ps2, ms1, ms2, h3, h4, hpsRec, hms⟩ := hpm.split_append
  rw [List.append_nil, List.append_nil] at hms
  rw [h3, h4, List.append_nil, List.append_nil, List.reverse_append, List.reverse_append] at hmns
  have hpsM : TeleRel H M v_ind [] [] decl.params ps1 ps2 := by
    have h0 := (teleRel_shiftRec (M := M_ctors) hlen (fun e he => (hP e he).1)).mp hpsRec
    exact teleRel_congr_M (fun e he ρ =>
      (evalExpr_addCtorsInterp_indOnly hwf v_ind ρ (hP e he).2).trans
        (evalExpr_addIndTypesInterp_noOcc v_ind ρ (hParamsNo e he))) h0
  exact ⟨ps1, ps2, ms1, ms2, mns1, mns2, by rw [h1, h3], by rw [h2, h4], hpsM, hms, hmns⟩

/-- Helper: constructor index expressions satisfy `TeleRel` against `it.indices` whenever
params `ps1, ps2` and fields `fs1, fs2` satisfy `TeleRel`. -/
private theorem ctor_indices_teleRel {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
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
    TeleRel H M v ps1.reverse ps2.reverse decl.types[d].indices
      (c.indices.map (evalExpr H M v (fs1.reverse ++ ps1.reverse)))
      (c.indices.map (evalExpr H M v (fs2.reverse ++ ps2.reverse))) := by
  intro v c
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  have hcl1 : (decl.addIndTypes env).Closed :=
    VInductDecl.closed_addIndTypes hcl hwfb.wf.synth_closed
  have hMind : EnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env) M_ind :=
    envModel_addIndTypes_final hcl huses hM hwfb
  have hParamsNo := decl_params_hasIndOcc_false huses hwfb.wf
  have hctorsWfb := (hwfb.ok_valid us hlen hok).2.2.2 decl.types[d] (List.getElem_mem hd)
    c (List.getElem_mem hci)
  have hCIdxsNo : ∀ idx ∈ c.indices, decl.hasIndOcc idx = false :=
    (hwfb.wf.ctors_wf decl.types[d] (List.getElem_mem hd) c (List.getElem_mem hci)).2.1
  have hctxP : CtxRel H M_ind v decl.params.reverse ps1.reverse ps2.reverse := by
    have h0 := (teleRel_congr_M (M1 := M) (M2 := M_ind) (fun e he ρ =>
      (evalExpr_addIndTypesInterp_noOcc v ρ (hParamsNo e he)).symm) hps).toCtxRel .nil
    simpa [List.append_nil] using h0
  have hctxF : CtxRel H M_ind v (c.fields.reverse ++ decl.params.reverse)
      (fs1.reverse ++ ps1.reverse) (fs2.reverse ++ ps2.reverse) := hfs.toCtxRel hctxP
  have hClosed : ∀ (k : Nat) (hk : k < decl.types[d].indices.length),
      decl.types[d].indices[k].ClosedN (decl.numParams + ([] : List VExpr).length + k) := by
    have hIwf := (hwfb.wf.synth_closed.1 decl.types[d] (List.getElem_mem hd)).2
    have hPeel : ∀ (ts : List VExpr) (b : VExpr) (depth : Nat),
        (VExpr.foralls ts b).ClosedN depth →
        ∀ (m : Nat) (hm : m < ts.length), ts[m].ClosedN (depth + m) := by
      intro ts b
      induction ts with
      | nil => intro _ _ m hm; cases hm
      | cons A rs ih =>
        intro depth hc m hm
        simp only [VExpr.foralls, List.foldr_cons, VExpr.ClosedN] at hc
        cases m with
        | zero => simpa using hc.1
        | succ m' =>
          have h1 := ih (depth + 1) hc.2 m' (Nat.lt_of_succ_lt_succ hm)
          simpa [Nat.add_assoc, Nat.add_comm 1] using h1
    intro k hk
    have h1 := hPeel (decl.params ++ decl.types[d].indices) (.sort decl.level) 0 hIwf
      (decl.params.length + k) (by rw [List.length_append]; exact Nat.add_lt_add_left hk _)
    simp only [List.getElem_append_right (Nat.le_add_right _ k), Nat.add_sub_cancel_left] at h1
    simpa only [VInductDecl.numParams, List.length_nil, Nat.add_zero, Nat.zero_add] using h1
  have hlen1 : (fs1.reverse ++ ps1.reverse).length = c.fields.length + decl.numParams := by
    rw [List.length_append, List.length_reverse, List.length_reverse, hfs.length_left,
      hps.length_left]; rfl
  have hlen2 : (fs2.reverse ++ ps2.reverse).length = c.fields.length + decl.numParams := by
    rw [List.length_append, List.length_reverse, List.length_reverse, hfs.length_right,
      hps.length_right]; rfl
  have hdrop1 : (fs1.reverse ++ ps1.reverse).drop c.fields.length = ps1.reverse :=
    List.drop_left' (by rw [List.length_reverse, hfs.length_left])
  have hdrop2 : (fs2.reverse ++ ps2.reverse).drop c.fields.length = ps2.reverse :=
    List.drop_left' (by rw [List.length_reverse, hfs.length_right])
  have h0 := vIndexArgsWFB_teleRel hcl1 hMind hctxF hlen1 hlen2 hdrop1 hdrop2
    hps.length_left hps.length_right hctorsWfb.2 hClosed
  simp only [List.map_nil, List.reverse_nil, List.nil_append] at h0
  have hnoI : ∀ A ∈ decl.types[d].indices, decl.hasIndOcc A = false :=
    decl_indices_hasIndOcc_false huses hwfb.wf decl.types[d] (List.getElem_mem hd)
  have hmap1 : c.indices.map (evalExpr H M_ind v (fs1.reverse ++ ps1.reverse)) =
      c.indices.map (evalExpr H M v (fs1.reverse ++ ps1.reverse)) :=
    List.map_congr_left fun e he => evalExpr_addIndTypesInterp_noOcc v _ (hCIdxsNo e he)
  have hmap2 : c.indices.map (evalExpr H M_ind v (fs2.reverse ++ ps2.reverse)) =
      c.indices.map (evalExpr H M v (fs2.reverse ++ ps2.reverse)) :=
    List.map_congr_left fun e he => evalExpr_addIndTypesInterp_noOcc v _ (hCIdxsNo e he)
  rw [hmap1, hmap2] at h0
  exact teleRel_congr_M (fun e he ρ => evalExpr_addIndTypesInterp_noOcc v ρ (hnoI e he)) h0

/-! ## 2. $\iota$-Reduction Soundness (`mkIotaDefEq_ok`, `iotaDefEqs_ok`) -/

/-- Helper for `mkIotaDefEq_ok`: evaluates the parameter/motive/minor/field bvars, shifted
constructor indices, constructor application, and `tyBody` under `M_rec`/`M_ctors`. -/
private theorem mkIotaDefEq_eval_parts {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {env : VEnv} {M : ConstInterp H} {decl : VInductDecl} {us_rec : List Nat}
    (huses : EnvUsesOnlyDeclared env) (hwf : decl.WF env)
    (hlen : us_rec.length = decl.recUvars)
    {d : Nat} (hd : d < decl.types.length)
    {ci : Nat} (hci : ci < decl.types[d].ctors.length)
    {psX msX mnsX fsX : List H.Val}
    (hpsX : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0) [] [] decl.params psX psX)
    (hmX : msX.length = decl.types.length) (hnX : mnsX.length = decl.allCtors.length)
    (hfsX : TeleRel H (addIndTypesInterp H M decl (indFamilyX H M decl))
      (fun i => (usIndOfRec decl us_rec).getD i 0) psX.reverse psX.reverse
      decl.types[d].ctors[ci].fields fsX fsX)
    (hTyBodyNoRec : (VExpr.apps (.bvar (decl.types[d].ctors[ci].fields.length +
      decl.allCtors.length +
        (decl.types.length - 1 - d)))
      (decl.types[d].ctors[ci].indices.map
          (fun idx => (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length)
            decl.types[d].ctors[ci].fields.length) ++
        [VExpr.apps (.const decl.types[d].ctors[ci].name decl.indLvlsInRec)
          (VExpr.bvars decl.numParams (decl.types[d].ctors[ci].fields.length +
            decl.allCtors.length +
            decl.types.length) ++ VExpr.bvars decl.types[d].ctors[ci].fields.length 0)])).hasConst
      (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false) :
    let us_ind := usIndOfRec decl us_rec
    let v_ind := fun i => us_ind.getD i 0
    let v_rec := fun i => us_rec.getD i 0
    let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
    let M_ctors := addCtorsInterp H M M_ind decl
    let M_rec := addInductInterp H M decl
    let c := decl.types[d].ctors[ci]
    let P := decl.numParams
    let M_len := decl.types.length
    let N := decl.allCtors.length
    let F := c.fields.length
    let ρX := fsX.reverse ++ mnsX.reverse ++ msX.reverse ++ psX.reverse
    (VExpr.bvars P (F + N + M_len)).map (evalExpr H M_rec v_rec ρX) = psX ∧
    (VExpr.bvars M_len (F + N)).map (evalExpr H M_rec v_rec ρX) = msX ∧
    (VExpr.bvars N F).map (evalExpr H M_rec v_rec ρX) = mnsX ∧
    (VExpr.bvars F 0).map (evalExpr H M_rec v_rec ρX) = fsX ∧
    (c.indices.map fun idx =>
      (decl.shiftRec idx).liftN (M_len + N) F).map (evalExpr H M_rec v_rec ρX) =
      c.indices.map (evalExpr H M v_ind (fsX.reverse ++ psX.reverse)) ∧
    evalExpr H M_rec v_rec ρX (VExpr.apps (.const c.name decl.indLvlsInRec)
        (VExpr.bvars P (F + N + M_len) ++ VExpr.bvars F 0)) =
      (if decl.level.eval v_ind = 0 then H.empty
       else packNode H M decl v_ind (canonTele H M v_ind [] decl.params psX).reverse d ci c fsX) ∧
    evalExpr H M_ctors v_rec ρX
      (VExpr.apps (.bvar (F + N + (M_len - 1 - d)))
        (c.indices.map (fun idx => (decl.shiftRec idx).liftN (M_len + N) F) ++
          [VExpr.apps (.const c.name decl.indLvlsInRec)
            (VExpr.bvars P (F + N + M_len) ++ VExpr.bvars F 0)])) =
      foldApps H (msX.getD d H.empty)
        (c.indices.map (evalExpr H M v_ind (fsX.reverse ++ psX.reverse)) ++
          [if decl.level.eval v_ind = 0 then H.empty
           else packNode H M decl v_ind (canonTele H M v_ind [] decl.params psX).reverse d ci c
             fsX]) := by
  intro us_ind v_ind v_rec M_ind M_ctors M_rec c P M_len N F ρX
  have hF_meta := decl_ctorFields_levelWF_and_indOnly huses hwf hd hci
  have hCIdxsNo : ∀ idx ∈ c.indices, decl.hasIndOcc idx = false :=
    (hwf.ctors_wf decl.types[d] (List.getElem_mem hd) c (List.getElem_mem hci)).2.1
  have hpX : psX.length = P := hpsX.length_left
  have hfX : fsX.length = F := hfsX.length_left
  have htot : ρX.length = F + N + M_len + P := by
    dsimp only [ρX, F, N, M_len, P]
    simp only [List.length_append, List.length_reverse, hfX, hnX, hmX, hpX, F, P]
  have hP' : (VExpr.bvars P (F + N + M_len)).map (evalExpr H M_rec v_rec ρX) = psX := by
    rw [evalExpr_bvars H M_rec v_rec _ _ _ (by omega)]
    dsimp only [ρX]
    rw [List.drop_left'
      (by simp only [List.length_append, List.length_reverse, hfX, hnX, hmX, F, N, M_len]),
      List.take_of_length_le (by rw [List.length_reverse, hpX]; exact Nat.le_refl _),
      List.reverse_reverse]
  have hM' : (VExpr.bvars M_len (F + N)).map (evalExpr H M_rec v_rec ρX) = msX := by
    rw [evalExpr_bvars H M_rec v_rec _ _ _ (by omega)]
    have hst : ρX = (fsX.reverse ++ mnsX.reverse) ++ (msX.reverse ++ psX.reverse) := by
      dsimp only [ρX]; simp only [List.append_assoc]
    rw [hst, List.drop_left'
      (by simp only [List.length_append, List.length_reverse, hfX, hnX, F, N]),
      List.take_left' (by rw [List.length_reverse, hmX]), List.reverse_reverse]
  have hN' : (VExpr.bvars N F).map (evalExpr H M_rec v_rec ρX) = mnsX := by
    rw [evalExpr_bvars H M_rec v_rec _ _ _ (by omega)]
    have hst : ρX = fsX.reverse ++ (mnsX.reverse ++ (msX.reverse ++ psX.reverse)) := by
      dsimp only [ρX]; simp only [List.append_assoc]
    rw [hst, List.drop_left' (by rw [List.length_reverse, hfX]),
      List.take_left' (by rw [List.length_reverse, hnX]), List.reverse_reverse]
  have hF' : (VExpr.bvars F 0).map (evalExpr H M_rec v_rec ρX) = fsX := by
    rw [evalExpr_bvars H M_rec v_rec _ _ _ (by omega)]
    have hst : ρX = fsX.reverse ++ (mnsX.reverse ++ (msX.reverse ++ psX.reverse)) := by
      dsimp only [ρX]; simp only [List.append_assoc]
    rw [hst, List.drop_zero, List.take_left' (by rw [List.length_reverse, hfX]),
      List.reverse_reverse]
  have hI' : (c.indices.map fun idx => (decl.shiftRec idx).liftN (M_len + N) F).map
      (evalExpr H M_rec v_rec ρX) =
      c.indices.map (evalExpr H M v_ind (fsX.reverse ++ psX.reverse)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro e he
    dsimp only [Function.comp]
    have hnoR : ((decl.shiftRec e).liftN (M_len + N) F).hasConst
        (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false := by
      rw [hasConst_liftN, hasConst_shiftRec]
      exact hasConst_noRec_of_indOnly hwf (hF_meta.2 e he).2
    rw [evalExpr_addInductInterp_noRec v_rec _ hnoR]
    have hst : ρX = fsX.reverse ++ (mnsX.reverse ++ msX.reverse) ++ psX.reverse := by
      dsimp only [ρX]; simp only [List.append_assoc]
    rw [hst]
    have hl := evalExpr_liftN H M_ctors v_rec (decl.shiftRec e)
      fsX.reverse (mnsX.reverse ++ msX.reverse) psX.reverse
    have hfl' : fsX.reverse.length = F := by rw [List.length_reverse, hfX]
    have hmnl' : (mnsX.reverse ++ msX.reverse).length = M_len + N := by
      rw [List.length_append, List.length_reverse, List.length_reverse, hnX, hmX, Nat.add_comm]
    rw [hfl', hmnl'] at hl
    rw [hl, evalExpr_shiftRec_eq hlen (hF_meta.2 e he).1,
      evalExpr_addCtorsInterp_indOnly hwf v_ind _ (hF_meta.2 e he).2,
      evalExpr_addIndTypesInterp_noOcc v_ind _ (hCIdxsNo e he)]
  have hC' : evalExpr H M_rec v_rec ρX (VExpr.apps (.const c.name decl.indLvlsInRec)
      (VExpr.bvars P (F + N + M_len) ++ VExpr.bvars F 0)) =
      (if decl.level.eval v_ind = 0 then H.empty
       else packNode H M decl v_ind (canonTele H M v_ind [] decl.params psX).reverse d ci c fsX) :=
         by
    rw [evalExpr_apps_foldApps, List.map_append, hP', hF', evalExpr_const_indLvlsInRec hlen]
    exact addInductInterp_ctor_apply huses hwf hd hci us_ind hpsX hfsX
  have hTy' : evalExpr H M_ctors v_rec ρX
      (VExpr.apps (.bvar (F + N + (M_len - 1 - d)))
        (c.indices.map (fun idx => (decl.shiftRec idx).liftN (M_len + N) F) ++
          [VExpr.apps (.const c.name decl.indLvlsInRec)
            (VExpr.bvars P (F + N + M_len) ++ VExpr.bvars F 0)])) =
      foldApps H (msX.getD d H.empty)
        (c.indices.map (evalExpr H M v_ind (fsX.reverse ++ psX.reverse)) ++
          [if decl.level.eval v_ind = 0 then H.empty
           else packNode H M decl v_ind (canonTele H M v_ind [] decl.params psX).reverse d ci c
             fsX]) := by
    rw [← evalExpr_addInductInterp_noRec v_rec _ hTyBodyNoRec, evalExpr_apps_foldApps,
      List.map_append, List.map_singleton, hI', hC']
    congr 1
    simp only [evalExpr]
    have hst : ρX =
        (fsX.reverse ++ mnsX.reverse) ++ (msX.reverse ++ psX.reverse) := by
      dsimp only [ρX]; simp only [List.append_assoc]
    rw [hst]
    have hlt1 : F + N + (M_len - 1 - d) < ((fsX.reverse ++ mnsX.reverse) ++ (msX.reverse ++
      psX.reverse)).length := by
      simp only [List.length_append, List.length_reverse, hfX, hnX, hmX, hpsX.length_left, F, N,
        M_len]; omega
    have hltM : M_len - 1 - d < msX.reverse.length := by rw [List.length_reverse, hmX]; omega
    have hltD : d < msX.length := by omega
    rw [List.getD, List.getElem?_eq_getElem hlt1, Option.getD_some,
      List.getElem_append_right
        (by rw [List.length_append, List.length_reverse, List.length_reverse, hfX, hnX]; omega),
      List.getElem_append_left (by
        rw [List.length_append, List.length_reverse, List.length_reverse, hfX, hnX,
          Nat.add_sub_cancel_left]
        exact hltM),
      List.getElem_reverse]
    simp only [List.length_append, List.length_reverse, hfX, hnX]
    rw [List.getD, List.getElem?_eq_getElem hltD, Option.getD_some]
    congr 1; omega
  exact ⟨hP', hM', hN', hF', hI', hC', hTy'⟩

/-- Helper for `mkIotaDefEq_ok`: `level = 0` regimes (both small and large elimination). -/
private theorem mkIotaDefEq_regime_zero {InBound : Nat → Prop} {H : SemHierarchy InBound}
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
    {ps1 ps2 ms1 ms2 mns1 mns2 fs1 fs2 : List H.Val}
    (hpsM : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0) [] [] decl.params ps1 ps2)
    (hms : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) ps1.reverse ps2.reverse decl.motiveTele ms1 ms2)
    (hmns : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) (ms1.reverse ++ ps1.reverse) (ms2.reverse ++ ps2.reverse)
      decl.minorTele mns1 mns2)
    (hfsInd : TeleRel H (addIndTypesInterp H M decl (indFamilyX H M decl))
      (fun i => (usIndOfRec decl us_rec).getD i 0) ps1.reverse ps2.reverse
      decl.types[d].ctors[ci].fields fs1 fs2)
    (hlev0 : decl.level.eval (fun i => (usIndOfRec decl us_rec).getD i 0) = 0) :
    let us_ind := usIndOfRec decl us_rec
    let v_ind := fun i => us_ind.getD i 0
    let v_rec := fun i => us_rec.getD i 0
    let M_rec := addInductInterp H M decl
    let it := decl.types[d]
    let c := it.ctors[ci]
    let mi := decl.minorIdxOf d ci
    let F := c.fields.length
    let psCanon := canonTele H M v_ind [] decl.params ps1
    let synCalls2 := (decl.recFieldsOf c).map fun entry =>
      evalExpr H M_rec v_rec (fs2.reverse ++ mns2.reverse ++ ms2.reverse ++ ps2.reverse)
        (decl.mkRecCall F entry.1 entry.2.1 entry.2.2.1 entry.2.2.2)
    H.sEq (foldApps H (ms1.getD d H.empty)
        (c.indices.map (evalExpr H M v_ind (fs1.reverse ++ ps1.reverse)) ++ [H.empty]))
      (if decl.largeElim then
        @dite _ (Nonempty (PropNode H M decl v_ind psCanon.reverse d
            (canonTele H M v_ind ps1.reverse it.indices
              (c.indices.map (evalExpr H M v_ind (fs1.reverse ++ ps1.reverse))))))
          (Classical.propDecidable _)
          (fun h => recPropNode H M decl v_ind psCanon.reverse mns1 (Classical.choice h))
          (fun _ => H.empty)
       else H.empty)
      (foldApps H (mns2.getD mi H.empty) (fs2 ++ synCalls2)) := by
  intro us_ind v_ind v_rec M_rec it c mi F psCanon synCalls2
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  let nrRev := packNR H M decl v_ind psCanon.reverse c fs1
  have hlenInd : us_ind.length = decl.uvars := usIndOfRec_length decl hlen
  have hCIdxsNo : ∀ idx ∈ c.indices, decl.hasIndOcc idx = false :=
    (hwfb.wf.ctors_wf it (List.getElem_mem hd) c (List.getElem_mem hci)).2.1
  have hm1Len : ms1.length = decl.types.length := by
    rw [hms.length_left]; simp [VInductDecl.motiveTele]
  have hm2Len : ms2.length = decl.types.length := by
    rw [hms.length_right]; simp [VInductDecl.motiveTele]
  have hPack := ctor_pack_sound hcl huses hM hsub hwfb hlenInd hok hd hci hpsM hfsInd
  have hIdxsRel := ctor_indices_teleRel hcl huses hM hwfb hlenInd hok hd hci hpsM hfsInd
  have hCtorEq : H.sEq (indFamilyX H M decl d us_ind ps1.reverse
      (c.indices.map (evalExpr H M v_ind (fs1.reverse ++ ps1.reverse))).reverse) H.empty H.empty :=
        by
    have h2 := hPack.2.2.2.2; rw [ite_eq_left hlev0] at h2
    have hm1 : c.indices.map (evalExpr H M_ind v_ind (fs1.reverse ++ ps1.reverse)) =
        c.indices.map (evalExpr H M v_ind (fs1.reverse ++ ps1.reverse)) :=
      List.map_congr_left fun e he => evalExpr_addIndTypesInterp_noOcc v_ind _ (hCIdxsNo e he)
    rw [hm1] at h2; rw [h2.2]
    exact H.isSetoid_propTrue.sEq_refl (by
      rw [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton])
  have hMot := motiveTele_sEq huses hwfb.wf hlen hBelim hpsM hms hd hIdxsRel hCtorEq
  have hPwf := (hwfb.ok_valid us_ind hlenInd hok).2.1
  have hParamsNo := decl_params_hasIndOcc_false huses hwfb.wf
  have hctorsWfb := (hwfb.ok_valid us_ind hlenInd hok).2.2.2 it (List.getElem_mem hd) c
    (List.getElem_mem hci)
  have hCtorTele := vCtorFieldsWFB_to_tele hctorsWfb.1
  have hcl1 : (decl.addIndTypes env).Closed :=
    VInductDecl.closed_addIndTypes hcl hwfb.wf.synth_closed
  have hMind : EnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env) M_ind :=
    envModel_addIndTypes_final hcl huses hM hwfb
  have hpsCanonRel1 : TeleRel H M v_ind [] [] decl.params ps1 psCanon :=
    teleRel_canonTele (fun i hi ys1 ys2 hys => (hPwf.sound hcl hM i hi .nil hys).1) hpsM
  have hpsCanonSelf : TeleRel H M v_ind [] [] decl.params psCanon psCanon :=
    hpsCanonRel1.symm.refl_left
  have hpsCanIdemp : psCanon = canonTele H M v_ind [] decl.params psCanon :=
    canonTele_eq_of_teleRel hpsCanonRel1
  have hmap1 : c.indices.map (evalExpr H M_ind v_ind (fs1.reverse ++ ps1.reverse)) =
      c.indices.map (evalExpr H M v_ind (fs1.reverse ++ ps1.reverse)) :=
    List.map_congr_left fun e he => evalExpr_addIndTypesInterp_noOcc v_ind _ (hCIdxsNo e he)
  have hIdxsCanEq : canonTele H M v_ind ps1.reverse it.indices
      (c.indices.map (evalExpr H M v_ind (fs1.reverse ++ ps1.reverse))) =
      canonTele H M v_ind psCanon.reverse it.indices
        (c.indices.map (evalExpr H M v_ind (nrRev ++ psCanon.reverse))) := by
    rw [← hmap1]; exact hPack.2.2.1
  obtain ⟨hnr, ch, hne⟩ := mkPropNode_of_fs hcl huses hM hsub hwfb hlenInd hok hlev0 hd hci
    hpsM.refl_left hfsInd.refl_left
  let pn := PropNode.mk hd hci nrRev hnr ch
  cases hle : decl.largeElim with
  | false =>
    -- Regime 1: `level = 0 ∧ largeElim = false`
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hPropT := propNode_smallElim_true hcl huses hM hsub hwfb hlen hok hlev0 hle
      hpsM hms hmns pn hIdxsRel hIdxsCanEq
    rw [hPropT]
    have hRhsSelf := minorTele_sEq huses hwfb.wf hlen hpsM.symm.refl_left hm2Len hm2Len
      hmns.symm.refl_left hd hci hfsInd.symm.refl_left (ihs1 := synCalls2) (ihs2 := synCalls2)
      ⟨by dsimp only [synCalls2]; rw [List.length_map],
       by dsimp only [synCalls2]; rw [List.length_map], fun t ht => by
        have hrc := mkRecCall_sEq_unpacked hcl huses hM hsub hwfb hlen hok hBelim hd hci ht
          hpsM.symm.refl_left hms.symm.refl_left hmns.symm.refl_left hfsInd.symm.refl_left
        dsimp only at hrc
        have htS : t < synCalls2.length := by dsimp only [synCalls2]; rw [List.length_map]; exact ht
        have hgetS : synCalls2.getD t H.empty =
            evalExpr H M_rec v_rec (fs2.reverse ++ mns2.reverse ++ ms2.reverse ++ ps2.reverse)
              (decl.mkRecCall F (decl.recFieldsOf c)[t].1 (decl.recFieldsOf c)[t].2.1
                (decl.recFieldsOf c)[t].2.2.1 (decl.recFieldsOf c)[t].2.2.2) := by
          rw [List.getD, List.getElem?_eq_getElem htS, Option.getD_some]
          dsimp only [synCalls2]; rw [List.getElem_map]
        rw [hgetS]
        exact ⟨hrc.1, hrc.2.1, hrc.2.2.2.2⟩⟩
    dsimp only at hRhsSelf
    rw [ite_eq_left hlev0] at hRhsSelf
    have hRhsMem : H.mem (foldApps H (mns2.getD mi H.empty) (fs2 ++
      synCalls2)) (H.car H.propTrue) := by
      have h1 := hRhsSelf.1.sEq_mem_left hRhsSelf.2
      rw [← hPropT, hMot.1]
      exact h1
    rw [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton] at hRhsMem
    rw [hRhsMem]
    exact H.isSetoid_propTrue.sEq_refl (by
      rw [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton])
  | true =>
    -- Regime 2: `level = 0 ∧ largeElim = true`
    simp only [↓reduceIte]
    have hLhsPn : @dite _ (Nonempty (PropNode H M decl v_ind psCanon.reverse d
        (canonTele H M v_ind ps1.reverse it.indices
          (c.indices.map (evalExpr H M v_ind (fs1.reverse ++ ps1.reverse))))))
        (Classical.propDecidable _)
        (fun h => recPropNode H M decl v_ind psCanon.reverse mns1 (Classical.choice h))
        (fun _ => H.empty) =
        recPropNode H M decl v_ind psCanon.reverse mns1 pn := by
      suffices ∀ (isC : List H.Val),
          isC = canonTele H M v_ind psCanon.reverse it.indices
            (c.indices.map (evalExpr H M v_ind (nrRev ++ psCanon.reverse))) →
          @dite _ (Nonempty (PropNode H M decl v_ind psCanon.reverse d isC))
            (Classical.propDecidable _)
            (fun h => recPropNode H M decl v_ind psCanon.reverse mns1 (Classical.choice h))
            (fun _ => H.empty) =
          recPropNode H M decl v_ind psCanon.reverse mns1 pn from
        this _ hIdxsCanEq
      rintro _ rfl
      rw [dite_eq_left ⟨pn⟩]
      rw [propNode_subsingleton_of_inductWFB hcl huses hM hwfb hlenInd hok hlev0 hle
        hpsCanonSelf hpsCanIdemp (Classical.choice ⟨pn⟩) pn]
    rw [hLhsPn]
    -- Unfold `recPropNode` on `pn`:
    have hUnfoldPn : recPropNode H M decl v_ind psCanon.reverse mns1 pn =
        foldApps H (mns1.getD mi H.empty)
          (unpackFields H M decl v_ind psCanon.reverse c nrRev (fun _ _ _ => H.empty) ++
            (decl.recFieldsOf c).mapIdx fun idx entry =>
              let prevRev := nrRev.drop (F - entry.1)
              curriedLam H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 fun ρ' =>
                let xs := canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
                  (ρ'.take entry.2.1.length).reverse
                @dite _ (∃ (ht : idx < (decl.recFieldsOf c).length),
                    IsCanonTuple H M v_ind
                      (nrRev.drop (F - (decl.recFieldsOf c)[idx].1) ++ psCanon.reverse)
                      (decl.recFieldsOf c)[idx].2.1 xs)
                  (Classical.propDecidable _)
                  (fun h => recPropNode H M decl v_ind psCanon.reverse mns1
                    (ch idx (Classical.choose h) xs (Classical.choose_spec h)))
                  (fun _ => H.empty)) := rfl
    rw [hUnfoldPn]
    let ufs := unpackFields H M decl v_ind psCanon.reverse c nrRev (fun _ _ _ => H.empty)
    let unpCalls := (decl.recFieldsOf c).mapIdx fun idx entry =>
      let prevRev := nrRev.drop (F - entry.1)
      curriedLam H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 fun ρ' =>
        let xs := canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
          (ρ'.take entry.2.1.length).reverse
        @dite _ (∃ (ht : idx < (decl.recFieldsOf c).length),
            IsCanonTuple H M v_ind
              (nrRev.drop (F - (decl.recFieldsOf c)[idx].1) ++ psCanon.reverse)
              (decl.recFieldsOf c)[idx].2.1 xs)
          (Classical.propDecidable _)
          (fun h => recPropNode H M decl v_ind psCanon.reverse mns1
            (ch idx (Classical.choose h) xs (Classical.choose_spec h)))
          (fun _ => H.empty)
    have hufsRel1 := unpackFields_teleRel_orig hcl huses hM hsub hwfb hlenInd hok hd hci
      hpsM.refl_left hfsInd.refl_left
    dsimp only at hufsRel1
    have hufsEq : unpackFields H M decl v_ind psCanon.reverse c nrRev
        (fun t ht xs => if decl.level.eval v_ind = 0 then H.empty
          else H.rawApp (packBranch H M decl v_ind psCanon.reverse c fs1)
            (H.pair (H.natVal t) (tupleIndicator H M v_ind
              (nrRev.drop (F - (decl.recFieldsOf c)[t].1) ++ psCanon.reverse)
              (decl.recFieldsOf c)[t].2.1 xs))) = ufs := by
      unfold ufs unpackFields
      apply List.map_congr_left
      intro i _
      by_cases hocc : decl.hasIndOcc (c.fields.getD i (.sort .zero)) = true
      · rw [ite_eq_left hocc, ite_eq_left hocc, ite_eq_left hlev0, ite_eq_left hlev0]
      · rw [ite_eq_right hocc, ite_eq_right hocc]
    rw [hufsEq] at hufsRel1
    have hufsRelC2 : TeleRel H M_ind v_ind psCanon.reverse ps2.reverse c.fields ufs fs2 :=
      teleRel_trans hufsRel1 hfsInd
    -- Transfer `TeleRel` from `(psCanon.reverse, ps2.reverse)` to `(ps1.reverse, ps2.reverse)`:
    have hctxP1C : CtxRel H M_ind v_ind decl.params.reverse ps1.reverse psCanon.reverse := by
      have h0 := (teleRel_congr_M (M1 := M) (M2 := M_ind) (fun e he ρ =>
        (evalExpr_addIndTypesInterp_noOcc v_ind ρ (hParamsNo e he)).symm) hpsCanonRel1).toCtxRel
          .nil
      simpa [List.append_nil] using h0
    have hufsRel12 : TeleRel H M_ind v_ind ps1.reverse ps2.reverse c.fields ufs fs2 := by
      have htr : ∀ (m : Nat) (hm : m ≤ F),
          TeleRel H M_ind v_ind ps1.reverse ps2.reverse (c.fields.take m) (ufs.take m) (fs2.take
            m) := by
        intro m hm
        induction m with
        | zero => simp [TeleRel.nil]
        | succ m' ihm =>
          have hm' : m' < F := hm
          have hpr := ihm (Nat.le_of_lt hm')
          have hprC : TeleRel H M_ind v_ind psCanon.reverse psCanon.reverse (c.fields.take m')
              (ufs.take m') (ufs.take m') := teleRel_take (n := m') hufsRelC2.refl_left
          have hctx12 : CtxRel H M_ind v_ind decl.params.reverse ps1.reverse ps2.reverse := by
            have h0 := (teleRel_congr_M (M1 := M) (M2 := M_ind) (fun e he ρ =>
              (evalExpr_addIndTypesInterp_noOcc v_ind ρ (hParamsNo e he)).symm) hpsM).toCtxRel .nil
            simpa [List.append_nil] using h0
          have hD12 := hCtorTele.sound hcl1 hMind m' hm' hctx12 hpr
          have hctxC2 : CtxRel H M_ind v_ind decl.params.reverse psCanon.reverse ps2.reverse := by
            have h0 := (teleRel_congr_M (M1 := M) (M2 := M_ind) (fun e he ρ =>
              (evalExpr_addIndTypesInterp_noOcc v_ind ρ (hParamsNo e he)).symm)
              (teleRel_trans hpsCanonRel1.symm hpsM)).toCtxRel .nil
            simpa [List.append_nil] using h0
          have hDC2 := hCtorTele.sound hcl1 hMind m' hm' hctxC2 (teleRel_take (n := m') hufsRelC2)
          have hEq1C : evalExpr H M_ind v_ind ((ufs.take m').reverse ++ ps1.reverse) c.fields[m'] =
              evalExpr H M_ind v_ind ((ufs.take m').reverse ++ psCanon.reverse) c.fields[m'] :=
            hD12.1.trans hDC2.1.symm
          have hm1 : m' < ufs.length := by rw [hufsRelC2.length_left]; omega
          have hm2 : m' < fs2.length := by rw [hufsRelC2.length_right]; omega
          have hck := (teleRel_getElem_sEq hufsRelC2 m' hm').2
          rw [List.getD, List.getElem?_eq_getElem hm1, Option.getD_some,
            List.getD, List.getElem?_eq_getElem hm2, Option.getD_some] at hck
          rw [List.take_succ_eq_append_getElem hm', List.take_succ_eq_append_getElem hm1,
            List.take_succ_eq_append_getElem hm2]
          exact hpr.append (.cons hD12.1 hD12.2 (by rw [hEq1C]; exact hck) .nil)
      have hfull := htr F (Nat.le_refl _)
      have htk1 : ufs.take F = ufs :=
        List.take_of_length_le (by rw [hufsRelC2.length_left]; exact Nat.le_refl _)
      have htk2 : fs2.take F = fs2 :=
        List.take_of_length_le (by rw [hufsRelC2.length_right]; exact Nat.le_refl _)
      rwa [List.take_length, htk1, htk2] at hfull
    have hMin := minorTele_sEq huses hwfb.wf hlen hpsM hm1Len hm2Len hmns hd hci hufsRel12
      (ihs1 := unpCalls) (ihs2 := synCalls2)
      ⟨by dsimp only [unpCalls]; rw [List.length_mapIdx],
       by dsimp only [synCalls2]; rw [List.length_map], fun t ht => by
        have hrc_u := mkRecCall_sEq_unpacked hcl huses hM hsub hwfb hlen hok hBelim hd hci ht
          hpsM hms hmns hufsRel12
        have hrc_f := mkRecCall_sEq_unpacked hcl huses hM hsub hwfb hlen hok hBelim hd hci ht
          hpsM hms hmns hfsInd
        dsimp only at hrc_u hrc_f
        have htU : t < unpCalls.length := by
          dsimp only [unpCalls]; rw [List.length_mapIdx]; exact ht
        have hgetU : unpCalls.getD t H.empty =
            curriedLam H M v_ind
              (nrRev.drop (F - (decl.recFieldsOf c)[t].1) ++ psCanon.reverse)
              (decl.recFieldsOf c)[t].2.1 fun ρ' =>
                let xs := canonTele H M v_ind
                  (nrRev.drop (F - (decl.recFieldsOf c)[t].1) ++ psCanon.reverse)
                  (decl.recFieldsOf c)[t].2.1 (ρ'.take (decl.recFieldsOf c)[t].2.1.length).reverse
                @dite _ (IsCanonTuple H M v_ind
                    (nrRev.drop (F - (decl.recFieldsOf c)[t].1) ++ psCanon.reverse)
                    (decl.recFieldsOf c)[t].2.1 xs)
                  (Classical.propDecidable _)
                  (fun hxs => recPropNode H M decl v_ind psCanon.reverse mns1 (ch t ht xs hxs))
                  (fun _ => H.empty) := by
          rw [List.getD, List.getElem?_eq_getElem htU, Option.getD_some]
          dsimp only [unpCalls]; rw [List.getElem_mapIdx]
          congr 1; funext ρ'
          by_cases hct : IsCanonTuple H M v_ind
              (nrRev.drop (F - (decl.recFieldsOf c)[t].1) ++ psCanon.reverse)
              (decl.recFieldsOf c)[t].2.1
              (canonTele H M v_ind
                (nrRev.drop (F - (decl.recFieldsOf c)[t].1) ++ psCanon.reverse)
                (decl.recFieldsOf c)[t].2.1 (ρ'.take (decl.recFieldsOf c)[t].2.1.length).reverse)
          · rw [dite_eq_left ⟨ht, hct⟩, dite_eq_left hct]
          · rw [dite_eq_right (fun ⟨_, h⟩ => hct h), dite_eq_right hct]
        have htS : t < synCalls2.length := by dsimp only [synCalls2]; rw [List.length_map]; exact ht
        have hgetS : synCalls2.getD t H.empty =
            evalExpr H M_rec v_rec (fs2.reverse ++ mns2.reverse ++ ms2.reverse ++ ps2.reverse)
              (decl.mkRecCall F (decl.recFieldsOf c)[t].1 (decl.recFieldsOf c)[t].2.1
                (decl.recFieldsOf c)[t].2.2.1 (decl.recFieldsOf c)[t].2.2.2) := by
          rw [List.getD, List.getElem?_eq_getElem htS, Option.getD_some]
          dsimp only [synCalls2]; rw [List.getElem_map]
        rw [hgetU, hgetS]
        refine ⟨hrc_u.1, hrc_u.2.1, ?_⟩
        rw [hrc_u.1.trans hrc_f.1.symm]
        exact hrc_f.2.2.1 hlev0 hle ch⟩
    dsimp only at hMin
    rw [ite_eq_left hlev0] at hMin
    have hIdxsRelU : TeleRel H M v_ind ps1.reverse ps2.reverse it.indices
        (c.indices.map (evalExpr H M v_ind (ufs.reverse ++ ps1.reverse)))
        (c.indices.map (evalExpr H M v_ind (fs2.reverse ++ ps2.reverse))) :=
      ctor_indices_teleRel hcl huses hM hwfb hlenInd hok hd hci hpsM hufsRel12
    have hPackU := ctor_pack_sound hcl huses hM hsub hwfb hlenInd hok hd hci hpsM hufsRel12
    have hCtorU : H.sEq
        (indFamilyX H M decl d us_ind ps1.reverse
          (c.indices.map (evalExpr H M v_ind (ufs.reverse ++ ps1.reverse))).reverse)
        H.empty H.empty := by
      have h2 := hPackU.2.2.2.2
      rw [ite_eq_left hlev0] at h2
      have hm1 : c.indices.map (evalExpr H M_ind v_ind (ufs.reverse ++ ps1.reverse)) =
          c.indices.map (evalExpr H M v_ind (ufs.reverse ++ ps1.reverse)) :=
        List.map_congr_left fun e he => evalExpr_addIndTypesInterp_noOcc v_ind _ (hCIdxsNo e he)
      rw [← hm1, h2.2]
      exact H.isSetoid_propTrue.sEq_refl (by
        rw [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton])
    have hMotU := motiveTele_sEq huses hwfb.wf hlen hBelim hpsM hms hd hIdxsRelU hCtorU
    have hMotEq : foldApps H (ms1.getD d H.empty)
        (c.indices.map (evalExpr H M v_ind (ufs.reverse ++ ps1.reverse)) ++ [H.empty]) =
        foldApps H (ms1.getD d H.empty)
          (c.indices.map (evalExpr H M v_ind (fs1.reverse ++ ps1.reverse)) ++ [H.empty]) := by
      have hm1 := hMot.1
      exact hMotU.1.trans hm1.symm
    rw [hMotEq] at hMin
    exact hMin.2

/-- Helper for `mkIotaDefEq_ok`: `level ≥ 1` regime (`recValidNode`). -/
private theorem mkIotaDefEq_regime_pos {InBound : Nat → Prop} {H : SemHierarchy InBound}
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
    {ps1 ps2 ms1 ms2 mns1 mns2 fs1 fs2 : List H.Val}
    (hpsM : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0) [] [] decl.params ps1 ps2)
    (hms : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) ps1.reverse ps2.reverse decl.motiveTele ms1 ms2)
    (hmns : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) (ms1.reverse ++ ps1.reverse) (ms2.reverse ++ ps2.reverse)
      decl.minorTele mns1 mns2)
    (hfsInd : TeleRel H (addIndTypesInterp H M decl (indFamilyX H M decl))
      (fun i => (usIndOfRec decl us_rec).getD i 0) ps1.reverse ps2.reverse
      decl.types[d].ctors[ci].fields fs1 fs2)
    (hlev0 : ¬ decl.level.eval (fun i => (usIndOfRec decl us_rec).getD i 0) = 0) :
    let us_ind := usIndOfRec decl us_rec
    let v_ind := fun i => us_ind.getD i 0
    let v_rec := fun i => us_rec.getD i 0
    let M_rec := addInductInterp H M decl
    let it := decl.types[d]
    let c := it.ctors[ci]
    let mi := decl.minorIdxOf d ci
    let F := c.fields.length
    let psCanon := canonTele H M v_ind [] decl.params ps1
    let synCalls2 := (decl.recFieldsOf c).map fun entry =>
      evalExpr H M_rec v_rec (fs2.reverse ++ mns2.reverse ++ ms2.reverse ++ ps2.reverse)
        (decl.mkRecCall F entry.1 entry.2.1 entry.2.2.1 entry.2.2.2)
    H.sEq (foldApps H (ms1.getD d H.empty)
        (c.indices.map (evalExpr H M v_ind (fs1.reverse ++ ps1.reverse)) ++
          [packNode H M decl v_ind psCanon.reverse d ci c fs1]))
      (@dite _ (ValidNode H M decl v_ind psCanon.reverse
          (packNode H M decl v_ind psCanon.reverse d ci c fs1) d
          (canonTele H M v_ind ps1.reverse it.indices
            (c.indices.map (evalExpr H M v_ind (fs1.reverse ++ ps1.reverse)))))
        (Classical.propDecidable _)
        (fun h => recValidNode H M decl v_ind psCanon.reverse mns1
          (packNode H M decl v_ind psCanon.reverse d ci c fs1) h.acc)
        (fun _ => H.empty))
      (foldApps H (mns2.getD mi H.empty) (fs2 ++ synCalls2)) := by
  intro us_ind v_ind v_rec M_rec it c mi F psCanon synCalls2
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  let nrRev := packNR H M decl v_ind psCanon.reverse c fs1
  have hlenInd : us_ind.length = decl.uvars := usIndOfRec_length decl hlen
  have hCIdxsNo : ∀ idx ∈ c.indices, decl.hasIndOcc idx = false :=
    (hwfb.wf.ctors_wf it (List.getElem_mem hd) c (List.getElem_mem hci)).2.1
  have hm1Len : ms1.length = decl.types.length := by
    rw [hms.length_left]; simp [VInductDecl.motiveTele]
  have hm2Len : ms2.length = decl.types.length := by
    rw [hms.length_right]; simp [VInductDecl.motiveTele]
  have hPack := ctor_pack_sound hcl huses hM hsub hwfb hlenInd hok hd hci hpsM hfsInd
  have hIdxsRel := ctor_indices_teleRel hcl huses hM hwfb hlenInd hok hd hci hpsM hfsInd
  have hCtorEq : H.sEq (indFamilyX H M decl d us_ind ps1.reverse
      (c.indices.map (evalExpr H M v_ind (fs1.reverse ++ ps1.reverse))).reverse)
      (packNode H M decl v_ind psCanon.reverse d ci c fs1)
      (packNode H M decl v_ind (canonTele H M v_ind [] decl.params ps2).reverse d ci c fs2) := by
    have h2 := hPack.2.2.2.2; rw [ite_eq_right hlev0] at h2
    have hm1 : c.indices.map (evalExpr H M_ind v_ind (fs1.reverse ++ ps1.reverse)) =
        c.indices.map (evalExpr H M v_ind (fs1.reverse ++ ps1.reverse)) :=
      List.map_congr_left fun e he => evalExpr_addIndTypesInterp_noOcc v_ind _ (hCIdxsNo e he)
    rw [h2.1] at * ; rw [← h2.1]
    have hS := (indFamilyX_eq_and_isSetoid hcl huses hM hwfb hlenInd hok hd hpsM hIdxsRel).2
    exact hS.sEq_refl (by rw [← hm1]; exact h2.2.2)
  have hMot := motiveTele_sEq huses hwfb.wf hlen hBelim hpsM hms hd hIdxsRel hCtorEq
  have hPwf := (hwfb.ok_valid us_ind hlenInd hok).2.1
  have hParamsNo := decl_params_hasIndOcc_false huses hwfb.wf
  have hctorsWfb := (hwfb.ok_valid us_ind hlenInd hok).2.2.2 it (List.getElem_mem hd) c
    (List.getElem_mem hci)
  have hCtorTele := vCtorFieldsWFB_to_tele hctorsWfb.1
  have hcl1 : (decl.addIndTypes env).Closed :=
    VInductDecl.closed_addIndTypes hcl hwfb.wf.synth_closed
  have hMind : EnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env) M_ind :=
    envModel_addIndTypes_final hcl huses hM hwfb
  have hpsCanonRel1 : TeleRel H M v_ind [] [] decl.params ps1 psCanon :=
    teleRel_canonTele (fun i hi ys1 ys2 hys => (hPwf.sound hcl hM i hi .nil hys).1) hpsM
  have hmap1 : c.indices.map (evalExpr H M_ind v_ind (fs1.reverse ++ ps1.reverse)) =
      c.indices.map (evalExpr H M v_ind (fs1.reverse ++ ps1.reverse)) :=
    List.map_congr_left fun e he => evalExpr_addIndTypesInterp_noOcc v_ind _ (hCIdxsNo e he)
  have hIdxsCanEq : canonTele H M v_ind ps1.reverse it.indices
      (c.indices.map (evalExpr H M v_ind (fs1.reverse ++ ps1.reverse))) =
      canonTele H M v_ind psCanon.reverse it.indices
        (c.indices.map (evalExpr H M v_ind (nrRev ++ psCanon.reverse))) := by
    rw [← hmap1]; exact hPack.2.2.1
  have hPackVal := hPack.2.2.2.2
  rw [ite_eq_right hlev0] at hPackVal
  have hVal1 : ValidNode H M decl v_ind psCanon.reverse
      (packNode H M decl v_ind psCanon.reverse d ci c fs1) d
      (canonTele H M v_ind ps1.reverse it.indices
        (c.indices.map (evalExpr H M v_ind (fs1.reverse ++ ps1.reverse)))) := by
    rw [hIdxsCanEq]; exact hPackVal.2.1
  rw [dite_eq_left hVal1]
  have hUnf := recValidNode_mk_eq hd hci hPack.2.1 hVal1.acc (mns := mns1)
  dsimp only at hUnf
  change H.sEq _ (recValidNode H M decl v_ind psCanon.reverse mns1
    (H.pair (H.pair (H.pair (H.natVal d) (H.natVal ci)) (encodeList H nrRev))
      (packBranch H M decl v_ind psCanon.reverse c fs1)) hVal1.acc) _
  rw [hUnf]
  let f := packBranch H M decl v_ind psCanon.reverse c fs1
  let shape := H.pair (H.pair (H.natVal d) (H.natVal ci)) (encodeList H nrRev)
  let w := H.pair shape f
  let ufs := unpackFields H M decl v_ind psCanon.reverse c nrRev fun t ht xs =>
    let entry := (decl.recFieldsOf c)[t]
    let prevRev := nrRev.drop (F - entry.1)
    H.rawApp f (H.pair (H.natVal t) (tupleIndicator H M v_ind (prevRev ++
      psCanon.reverse) entry.2.1 xs))
  let unpCalls := (decl.recFieldsOf c).mapIdx fun t entry =>
    let prevRev := nrRev.drop (F - entry.1)
    curriedLam H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 fun ρ' =>
      let xs := canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
        (ρ'.take entry.2.1.length).reverse
      let b := H.pair (H.natVal t) (tupleIndicator H M v_ind (prevRev ++
        psCanon.reverse) entry.2.1 xs)
      @dite _ (w = H.pair shape f ∧ H.mem b (branchSet H M decl v_ind psCanon.reverse shape))
        (Classical.propDecidable _)
        (fun hch' => recValidNode H M decl v_ind psCanon.reverse mns1 (H.rawApp f b)
          (Acc.inv hVal1.acc ⟨shape, f, b, hch'.1, hch'.2, rfl⟩))
        (fun _ => H.empty)
  have hufsRel1 := unpackFields_teleRel_orig hcl huses hM hsub hwfb hlenInd hok hd hci
    hpsM.refl_left hfsInd.refl_left
  dsimp only at hufsRel1
  have hufsEq : unpackFields H M decl v_ind psCanon.reverse c nrRev
      (fun t ht xs => if decl.level.eval v_ind = 0 then H.empty
        else H.rawApp f (H.pair (H.natVal t) (tupleIndicator H M v_ind
          (nrRev.drop (F - (decl.recFieldsOf c)[t].1) ++ psCanon.reverse)
          (decl.recFieldsOf c)[t].2.1 xs))) = ufs := by
    unfold ufs unpackFields
    apply List.map_congr_left
    intro i _
    dsimp only
    by_cases hocc : decl.hasIndOcc (c.fields.getD i (.sort .zero)) = true
    · rw [ite_eq_left hocc, ite_eq_left hocc, ite_eq_right hlev0, ite_eq_right hlev0]
      cases hfind : findRecFieldIdx decl c i with
      | none => rfl
      | some t =>
        dsimp only
        by_cases ht : t < (decl.recFieldsOf c).length
        · rw [dite_eq_left ht, dite_eq_left ht]
          congr 1; funext ρ'
          exact ite_eq_right hlev0
        · rw [dite_eq_right ht, dite_eq_right ht]
    · rw [ite_eq_right hocc, ite_eq_right hocc]
  rw [hufsEq] at hufsRel1
  have hufsRelC2 : TeleRel H M_ind v_ind psCanon.reverse ps2.reverse c.fields ufs fs2 :=
    teleRel_trans hufsRel1 hfsInd
  have hufsRel12 : TeleRel H M_ind v_ind ps1.reverse ps2.reverse c.fields ufs fs2 := by
    have htr : ∀ (m : Nat) (hm : m ≤ F),
        TeleRel H M_ind v_ind ps1.reverse ps2.reverse (c.fields.take m) (ufs.take m) (fs2.take m) :=
          by
      intro m hm
      induction m with
      | zero => simp [TeleRel.nil]
      | succ m' ihm =>
        have hm' : m' < F := hm
        have hpr := ihm (Nat.le_of_lt hm')
        have hctx12 : CtxRel H M_ind v_ind decl.params.reverse ps1.reverse ps2.reverse := by
          have h0 := (teleRel_congr_M (M1 := M) (M2 := M_ind) (fun e he ρ =>
            (evalExpr_addIndTypesInterp_noOcc v_ind ρ (hParamsNo e he)).symm) hpsM).toCtxRel .nil
          simpa [List.append_nil] using h0
        have hD12 := hCtorTele.sound hcl1 hMind m' hm' hctx12 hpr
        have hctxC2 : CtxRel H M_ind v_ind decl.params.reverse psCanon.reverse ps2.reverse := by
          have h0 := (teleRel_congr_M (M1 := M) (M2 := M_ind) (fun e he ρ =>
            (evalExpr_addIndTypesInterp_noOcc v_ind ρ (hParamsNo e he)).symm)
            (teleRel_trans hpsCanonRel1.symm hpsM)).toCtxRel .nil
          simpa [List.append_nil] using h0
        have hDC2 := hCtorTele.sound hcl1 hMind m' hm' hctxC2 (teleRel_take (n := m') hufsRelC2)
        have hEq1C : evalExpr H M_ind v_ind ((ufs.take m').reverse ++ ps1.reverse) c.fields[m'] =
            evalExpr H M_ind v_ind ((ufs.take m').reverse ++ psCanon.reverse) c.fields[m'] :=
          hD12.1.trans hDC2.1.symm
        have hm1 : m' < ufs.length := by rw [hufsRelC2.length_left]; omega
        have hm2 : m' < fs2.length := by rw [hufsRelC2.length_right]; omega
        have hck := (teleRel_getElem_sEq hufsRelC2 m' hm').2
        rw [List.getD, List.getElem?_eq_getElem hm1, Option.getD_some,
          List.getD, List.getElem?_eq_getElem hm2, Option.getD_some] at hck
        rw [List.take_succ_eq_append_getElem hm', List.take_succ_eq_append_getElem hm1,
          List.take_succ_eq_append_getElem hm2]
        exact hpr.append (.cons hD12.1 hD12.2 (by rw [hEq1C]; exact hck) .nil)
    have hfull := htr F (Nat.le_refl _)
    have htk1 : ufs.take F = ufs :=
      List.take_of_length_le (by rw [hufsRelC2.length_left]; exact Nat.le_refl _)
    have htk2 : fs2.take F = fs2 :=
      List.take_of_length_le (by rw [hufsRelC2.length_right]; exact Nat.le_refl _)
    rwa [List.take_length, htk1, htk2] at hfull
  have hMin := minorTele_sEq huses hwfb.wf hlen hpsM hm1Len hm2Len hmns hd hci hufsRel12
    (ihs1 := unpCalls) (ihs2 := synCalls2)
    ⟨by dsimp only [unpCalls]; rw [List.length_mapIdx],
     by dsimp only [synCalls2]; rw [List.length_map], fun t ht => by
      have hrc_u := mkRecCall_sEq_unpacked hcl huses hM hsub hwfb hlen hok hBelim hd hci ht
        hpsM hms hmns hufsRel12
      have hrc_f := mkRecCall_sEq_unpacked hcl huses hM hsub hwfb hlen hok hBelim hd hci ht
        hpsM hms hmns hfsInd
      dsimp only at hrc_u hrc_f
      have htU : t < unpCalls.length := by dsimp only [unpCalls]; rw [List.length_mapIdx]; exact ht
      have hgetU : unpCalls.getD t H.empty =
          let entry := (decl.recFieldsOf c)[t]
          let prevRev := nrRev.drop (F - entry.1)
          curriedLam H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 fun ρ' =>
            let xs := canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
              (ρ'.take entry.2.1.length).reverse
            let b := H.pair (H.natVal t) (tupleIndicator H M v_ind (prevRev ++
              psCanon.reverse) entry.2.1 xs)
            @dite _ (w = H.pair shape f ∧ H.mem b (branchSet H M decl v_ind psCanon.reverse shape))
              (Classical.propDecidable _)
              (fun hch' => recValidNode H M decl v_ind psCanon.reverse mns1 (H.rawApp f b)
                (Acc.inv hVal1.acc ⟨shape, f, b, hch'.1, hch'.2, rfl⟩))
              (fun _ => H.empty) := by
        rw [List.getD, List.getElem?_eq_getElem htU, Option.getD_some]
        dsimp only [unpCalls]; rw [List.getElem_mapIdx]
      have htS : t < synCalls2.length := by dsimp only [synCalls2]; rw [List.length_map]; exact ht
      have hgetS : synCalls2.getD t H.empty =
          evalExpr H M_rec v_rec (fs2.reverse ++ mns2.reverse ++ ms2.reverse ++ ps2.reverse)
            (decl.mkRecCall F (decl.recFieldsOf c)[t].1 (decl.recFieldsOf c)[t].2.1
              (decl.recFieldsOf c)[t].2.2.1 (decl.recFieldsOf c)[t].2.2.2) := by
        rw [List.getD, List.getElem?_eq_getElem htS, Option.getD_some]
        dsimp only [synCalls2]; rw [List.getElem_map]
      rw [hgetU, hgetS]
      refine ⟨hrc_u.1, hrc_u.2.1, ?_⟩
      rw [hrc_u.1.trans hrc_f.1.symm]
      exact hrc_f.2.2.2.1 hlev0 hVal1.acc⟩
  dsimp only at hMin
  rw [ite_eq_right hlev0] at hMin
  have hIdxsRelU : TeleRel H M v_ind ps1.reverse ps2.reverse it.indices
      (c.indices.map (evalExpr H M v_ind (ufs.reverse ++ ps1.reverse)))
      (c.indices.map (evalExpr H M v_ind (fs2.reverse ++ ps2.reverse))) :=
    ctor_indices_teleRel hcl huses hM hwfb hlenInd hok hd hci hpsM hufsRel12
  have hPackU := ctor_pack_sound hcl huses hM hsub hwfb hlenInd hok hd hci hpsM hufsRel12
  have hCtorU : H.sEq
      (indFamilyX H M decl d us_ind ps1.reverse
        (c.indices.map (evalExpr H M v_ind (ufs.reverse ++ ps1.reverse))).reverse)
      (packNode H M decl v_ind psCanon.reverse d ci c ufs)
      (packNode H M decl v_ind (canonTele H M v_ind [] decl.params ps2).reverse d ci c fs2) := by
    have h2 := hPackU.2.2.2.2
    rw [ite_eq_right hlev0] at h2
    rw [← h2.1]
    have hm1 : c.indices.map (evalExpr H M_ind v_ind (ufs.reverse ++ ps1.reverse)) =
        c.indices.map (evalExpr H M v_ind (ufs.reverse ++ ps1.reverse)) :=
      List.map_congr_left fun e he => evalExpr_addIndTypesInterp_noOcc v_ind _ (hCIdxsNo e he)
    have hS := (indFamilyX_eq_and_isSetoid hcl huses hM hwfb hlenInd hok hd hpsM hIdxsRelU).2
    exact hS.sEq_refl (by rw [← hm1]; exact h2.2.2)
  have hMotU := motiveTele_sEq huses hwfb.wf hlen hBelim hpsM hms hd hIdxsRelU hCtorU
  have hMotEq : foldApps H (ms1.getD d H.empty)
      (c.indices.map (evalExpr H M v_ind (ufs.reverse ++ ps1.reverse)) ++
        [packNode H M decl v_ind psCanon.reverse d ci c ufs]) =
      foldApps H (ms1.getD d H.empty)
        (c.indices.map (evalExpr H M v_ind (fs1.reverse ++ ps1.reverse)) ++
          [packNode H M decl v_ind psCanon.reverse d ci c fs1]) := by
    have hm1 := hMot.1
    exact hMotU.1.trans hm1.symm
  rw [hMotEq] at hMin
  exact hMin.2

/-- Semantic soundness of a single synthesized $\iota$-reduction `VDefEq`. -/
theorem mkIotaDefEq_ok {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us_rec : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us_rec.length = decl.recUvars)
    (hok : okInd (usIndOfRec decl us_rec))
    (hBelim : InBound (elimUnivOfRec decl us_rec))
    {d : Nat} (hd : d < decl.types.length)
    {ci : Nat} (hci : ci < decl.types[d].ctors.length) :
    let v_rec := fun i => us_rec.getD i 0
    let M_rec := addInductInterp H M decl
    let df := decl.mkIotaDefEq d (decl.minorIdxOf d ci) decl.types[d] decl.types[d].ctors[ci]
    H.IsSetoid (evalExpr H M_rec v_rec [] df.type) ∧
    H.sEq (evalExpr H M_rec v_rec [] df.type)
      (evalExpr H M_rec v_rec [] df.lhs) (evalExpr H M_rec v_rec [] df.rhs) := by
  intro v_rec M_rec df
  let us_ind := usIndOfRec decl us_rec
  let v_ind := fun i => us_ind.getD i 0
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  let M_ctors := addCtorsInterp H M M_ind decl
  let it := decl.types[d]
  let c := it.ctors[ci]
  let mi := decl.minorIdxOf d ci
  let P := decl.numParams
  let M_len := decl.types.length
  let N := decl.allCtors.length
  let F := c.fields.length
  let paramsRec := decl.params.map decl.shiftRec
  let motives := decl.motiveTele
  let minors := decl.minorTele
  let preTele := paramsRec ++ motives ++ minors
  let shiftedFields := c.fields.mapIdx fun i fi => (decl.shiftRec fi).liftN (M_len + N) i
  let fullTele := preTele ++ shiftedFields
  have hlenInd : us_ind.length = decl.uvars := usIndOfRec_length decl hlen
  have hPreLen : preTele.length = (paramsRec ++ motives ++ minors).length := rfl
  have hShLen : shiftedFields.length = F := by simp [shiftedFields, F]
  have hF_meta := decl_ctorFields_levelWF_and_indOnly huses hwfb.wf hd hci
  have hctorsWfb := (hwfb.ok_valid us_ind hlenInd hok).2.2.2 it (List.getElem_mem hd) c
    (List.getElem_mem hci)
  have hCIdxsNo : ∀ idx ∈ c.indices, decl.hasIndOcc idx = false :=
    (hwfb.wf.ctors_wf it (List.getElem_mem hd) c (List.getElem_mem hci)).2.1
  have hCtorTele := vCtorFieldsWFB_to_tele hctorsWfb.1
  have hcl1 : (decl.addIndTypes env).Closed :=
    VInductDecl.closed_addIndTypes hcl hwfb.wf.synth_closed
  have hMind : EnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env) M_ind :=
    envModel_addIndTypes_final hcl huses hM hwfb
  have hParamsNo := decl_params_hasIndOcc_false huses hwfb.wf
  have hPreNoRec := recPrefix_noRec huses hwfb.wf
  have hShNoRec : ∀ A ∈ shiftedFields,
      A.hasConst (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false := by
    intro A hA
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hA
    simp only [shiftedFields, List.length_mapIdx] at hk
    simp only [shiftedFields, List.getElem_mapIdx, hasConst_liftN, hasConst_shiftRec]
    exact hasConst_noRec_of_indOnly hwfb.wf (hF_meta.1 _ (List.getElem_mem hk)).2
  have hTeleNoRec : ∀ A ∈ fullTele,
      A.hasConst (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false := by
    intro A hA
    rcases List.mem_append.mp hA with h1 | h2
    · exact hPreNoRec A h1
    · exact hShNoRec A h2
  have hBvarsNoRec : ∀ n k a, a ∈ VExpr.bvars n k →
      a.hasConst (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false := by
    intro n
    induction n with
    | zero => intro _ _ h; cases h
    | succ m ih =>
      intro k a h
      simp only [VExpr.bvars, List.mem_cons] at h
      rcases h with rfl | htl
      · rfl
      · exact ih k a htl
  have hAppsNoRec : ∀ (f : VExpr) (as : List VExpr),
      f.hasConst (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false →
      (∀ a ∈ as, a.hasConst (fun n => (decl.types.map fun it =>
        it.name.mkRec).contains n) = false) →
      (f.apps as).hasConst (fun n => (decl.types.map fun it =>
        it.name.mkRec).contains n) = false := by
    intro f as
    induction as generalizing f with
    | nil => intro hf _; exact hf
    | cons a rs ih =>
      intro hf has
      simp only [VExpr.apps, List.foldl_cons]
      exact ih (.app f a)
        (by simp only [VExpr.hasConst, hf, has a List.mem_cons_self, Bool.or_self])
        (fun x hx => has x (List.mem_cons_of_mem a hx))
  have hCtorNo : (decl.types.map fun it => it.name.mkRec).contains c.name = false := by
    cases h0 : (decl.types.map fun it => it.name.mkRec).contains c.name with
    | false => rfl
    | true => exact False.elim (ctor_not_rec_name hwfb.wf hd hci (List.contains_iff_mem.mp h0))
  have hTyBodyNoRec :
      (VExpr.apps (.bvar (F + N + (M_len - 1 - d)))
        (c.indices.map (fun idx => (decl.shiftRec idx).liftN (M_len + N) F) ++
          [VExpr.apps (.const c.name decl.indLvlsInRec)
            (VExpr.bvars P (F + N + M_len) ++ VExpr.bvars F 0)])).hasConst
        (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false := by
    apply hAppsNoRec _ _ rfl
    intro a ha
    rcases List.mem_append.mp ha with h1 | h2
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
      rw [hasConst_liftN, hasConst_shiftRec]
      exact hasConst_noRec_of_indOnly hwfb.wf (hF_meta.2 e he).2
    · simp only [List.mem_singleton] at h2; subst h2
      apply hAppsNoRec (.const _ _) _ hCtorNo
      intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact hBvarsNoRec _ _ _ hx1
      · exact hBvarsNoRec _ _ _ hx2
  -- Helper: convert `TeleRel` on `shiftedFields.take k` to `TeleRel` on `c.fields.take k` in
  -- `M_ind`:
  have hShiftFields : ∀ {ps1 ps2 ms1 ms2 mns1 mns2 : List H.Val} {k : Nat} {ys1 ys2 : List H.Val},
      ms1.length = M_len → ms2.length = M_len → mns1.length = N → mns2.length = N →
      TeleRel H M_ctors v_rec (mns1.reverse ++ ms1.reverse ++ ps1.reverse)
        (mns2.reverse ++ ms2.reverse ++ ps2.reverse) (shiftedFields.take k) ys1 ys2 →
      TeleRel H M_ind v_ind ps1.reverse ps2.reverse (c.fields.take k) ys1 ys2 := by
    intro ps1 ps2 ms1 ms2 mns1 mns2 k ys1 ys2 hm1 hm2 hn1 hn2 h
    have hmapEq : shiftedFields.take k =
        ((c.fields.take k).map decl.shiftRec).mapIdx
          (fun j A => A.liftN (mns1.reverse ++ ms1.reverse).length (([] : List H.Val).length +
            j)) := by
      apply List.ext_getElem (by simp [shiftedFields])
      intro j hj1 hj2
      simp only [shiftedFields, List.getElem_take, List.getElem_mapIdx, List.getElem_map,
        List.length_nil, List.length_append, List.length_reverse, hm1, hn1, Nat.add_comm]
      rw [Nat.add_zero]
    rw [hmapEq] at h
    have h1 := (teleRel_mapIdx_liftN_iff (H := H) (M := M_ctors) (v := v_rec)
      (tele := (c.fields.take k).map decl.shiftRec)
      (ρ1a := []) (ρ1mid := mns1.reverse ++ ms1.reverse) (ρ1b := ps1.reverse)
      (ρ2a := []) (ρ2mid := mns2.reverse ++ ms2.reverse) (ρ2b := ps2.reverse)
      rfl (by simp [hm1, hm2, hn1, hn2])).mp
        (by simpa only [List.nil_append, List.append_assoc] using h)
    rw [List.nil_append, List.nil_append,
      teleRel_shiftRec hlen (fun e he => (hF_meta.1 e (List.mem_of_mem_take he)).1)] at h1
    exact teleRel_congr_M (fun e he ρ =>
      evalExpr_addCtorsInterp_indOnly hwfb.wf v_ind ρ (hF_meta.1 e (List.mem_of_mem_take he)).2) h1
  -- Unfold `df` and rewrite `lams`/`foralls` via `evalExpr_lams_noRec`/`evalExpr_foralls_noRec`:
  have hLhsDef : evalExpr H M_rec v_rec [] df.lhs =
      curriedLam H M_ctors v_rec [] fullTele fun fullRev =>
        evalExpr H M_rec v_rec fullRev
          (VExpr.apps (.const it.name.mkRec (VLevel.params decl.recUvars))
            (VExpr.bvars P (F + N + M_len) ++ VExpr.bvars M_len (F + N) ++ VExpr.bvars N F ++
              c.indices.map (fun idx => (decl.shiftRec idx).liftN (M_len + N) F) ++
              [VExpr.apps (.const c.name decl.indLvlsInRec)
                (VExpr.bvars P (F + N + M_len) ++ VExpr.bvars F 0)])) := by
    dsimp only [df, VInductDecl.mkIotaDefEq]
    exact evalExpr_lams_noRec v_rec fullTele _ hTeleNoRec []
  have hRhsDef : evalExpr H M_rec v_rec [] df.rhs =
      curriedLam H M_ctors v_rec [] fullTele fun fullRev =>
        evalExpr H M_rec v_rec fullRev
          (VExpr.apps (.bvar (F + (N - 1 - mi)))
            (VExpr.bvars F 0 ++ (decl.recFieldsOf c).map fun entry =>
              decl.mkRecCall F entry.1 entry.2.1 entry.2.2.1 entry.2.2.2)) := by
    dsimp only [df, VInductDecl.mkIotaDefEq]
    exact evalExpr_lams_noRec v_rec fullTele _ hTeleNoRec []
  have hTyDef : evalExpr H M_rec v_rec [] df.type =
      curriedPi H M_ctors v_rec [] fullTele fun fullRev =>
        evalExpr H M_ctors v_rec fullRev
          (VExpr.apps (.bvar (F + N + (M_len - 1 - d)))
            (c.indices.map (fun idx => (decl.shiftRec idx).liftN (M_len + N) F) ++
              [VExpr.apps (.const c.name decl.indLvlsInRec)
                (VExpr.bvars P (F + N + M_len) ++ VExpr.bvars F 0)])) := by
    dsimp only [df, VInductDecl.mkIotaDefEq]
    exact evalExpr_foralls_noRec v_rec fullTele _ hTeleNoRec hTyBodyNoRec []
  rw [hLhsDef, hRhsDef, hTyDef]
  have hLam := curriedLam_sEq_curriedPi (H := H) (M := M_ctors) (v := v_rec) (ρ1 := []) (ρ2 := [])
    (tele := fullTele)
    (ty := fun fullRev => evalExpr H M_ctors v_rec fullRev
      (VExpr.apps (.bvar (F + N + (M_len - 1 - d)))
        (c.indices.map (fun idx => (decl.shiftRec idx).liftN (M_len + N) F) ++
          [VExpr.apps (.const c.name decl.indLvlsInRec)
            (VExpr.bvars P (F + N + M_len) ++ VExpr.bvars F 0)])))
    (body1 := fun fullRev => evalExpr H M_rec v_rec fullRev
      (VExpr.apps (.const it.name.mkRec (VLevel.params decl.recUvars))
        (VExpr.bvars P (F + N + M_len) ++ VExpr.bvars M_len (F + N) ++ VExpr.bvars N F ++
          c.indices.map (fun idx => (decl.shiftRec idx).liftN (M_len + N) F) ++
          [VExpr.apps (.const c.name decl.indLvlsInRec)
            (VExpr.bvars P (F + N + M_len) ++ VExpr.bvars F 0)])))
    (body2 := fun fullRev => evalExpr H M_rec v_rec fullRev
      (VExpr.apps (.bvar (F + (N - 1 - mi)))
        (VExpr.bvars F 0 ++ (decl.recFieldsOf c).map fun entry =>
          decl.mkRecCall F entry.1 entry.2.1 entry.2.2.1 entry.2.2.2)))
    (fun xs1 xs2 hxs => by
      obtain ⟨pmn1, pmn2, fs1, fs2, hsp1, hsp2, hpmn, hfsSh⟩ := hxs.split_append
      obtain ⟨ps1, ps2, ms1, ms2, mns1, mns2, hpmn1, hpmn2, hpsM, hms, hmns⟩ :=
        split_recPrefix huses hwfb.wf hlen hpmn
      have hm1Len : ms1.length = M_len := by
        rw [hms.length_left]; simp [VInductDecl.motiveTele, M_len]
      have hm2Len : ms2.length = M_len := by
        rw [hms.length_right]; simp [VInductDecl.motiveTele, M_len]
      have hn1Len : mns1.length = N := by rw [hmns.length_left]; simp [VInductDecl.minorTele, N]
      have hn2Len : mns2.length = N := by rw [hmns.length_right]; simp [VInductDecl.minorTele, N]
      rw [hpmn1, hpmn2, List.append_nil, List.append_nil, List.reverse_append, List.reverse_append,
        List.reverse_append, List.reverse_append] at hfsSh
      have hfsInd : TeleRel H M_ind v_ind ps1.reverse ps2.reverse c.fields fs1 fs2 := by
        have h := hShiftFields (k := F) hm1Len hm2Len hn1Len hn2Len
          (by rw [List.take_of_length_le (by rw [hShLen]; exact Nat.le_refl _)]
              simpa only [List.append_assoc] using hfsSh)
        rwa [List.take_length] at h
      have hStack1 : xs1.reverse ++ [] = fs1.reverse ++ mns1.reverse ++ ms1.reverse ++
        ps1.reverse := by
        rw [hsp1, hpmn1]; simp only [List.append_nil, List.reverse_append, List.append_assoc]
      have hStack2 : xs2.reverse ++ [] = fs2.reverse ++ mns2.reverse ++ ms2.reverse ++
        ps2.reverse := by
        rw [hsp2, hpmn2]; simp only [List.append_nil, List.reverse_append, List.append_assoc]
      rw [hStack1, hStack2]
      -- Shared evaluation of `ctorIdxs` and `ctorApp` for any `(psX, msX, mnsX, fsX)`:
      obtain ⟨hP1, hM1, hN1, hF1, hI1, hC1, hTy1⟩ :=
        mkIotaDefEq_eval_parts huses hwfb.wf hlen hd hci hpsM.refl_left hm1Len hn1Len
          hfsInd.refl_left hTyBodyNoRec
      obtain ⟨hP2, hM2, hN2, hF2, hI2, hC2, hTy2⟩ :=
        mkIotaDefEq_eval_parts huses hwfb.wf hlen hd hci hpsM.symm.refl_left hm2Len hn2Len
          hfsInd.symm.refl_left hTyBodyNoRec
      rw [hTy1, hTy2]
      -- Index relation and constructor value equality via `ctor_pack_sound`:
      have hPack := ctor_pack_sound hcl huses hM hsub hwfb hlenInd hok hd hci hpsM hfsInd
      have hIdxsRel : TeleRel H M v_ind ps1.reverse ps2.reverse it.indices
          (c.indices.map (evalExpr H M v_ind (fs1.reverse ++ ps1.reverse)))
          (c.indices.map (evalExpr H M v_ind (fs2.reverse ++ ps2.reverse))) :=
        ctor_indices_teleRel hcl huses hM hwfb hlenInd hok hd hci hpsM hfsInd
      have hCtorEq : H.sEq
          (indFamilyX H M decl d us_ind ps1.reverse
            (c.indices.map (evalExpr H M v_ind (fs1.reverse ++ ps1.reverse))).reverse)
          (if decl.level.eval v_ind = 0 then H.empty
           else packNode H M decl v_ind (canonTele H M v_ind [] decl.params ps1).reverse d ci c fs1)
          (if decl.level.eval v_ind = 0 then H.empty
           else packNode H M decl v_ind (canonTele H M v_ind [] decl.params ps2).reverse d ci c
             fs2) := by
        have h2 := hPack.2.2.2.2
        have hmap1 : c.indices.map (evalExpr H M_ind v_ind (fs1.reverse ++ ps1.reverse)) =
            c.indices.map (evalExpr H M v_ind (fs1.reverse ++ ps1.reverse)) :=
          List.map_congr_left fun e he => evalExpr_addIndTypesInterp_noOcc v_ind _ (hCIdxsNo e he)
        by_cases hlev0 : decl.level.eval v_ind = 0
        · rw [ite_eq_left hlev0, ite_eq_left hlev0]
          rw [ite_eq_left hlev0] at h2
          rw [← hmap1, h2.2]
          exact H.isSetoid_propTrue.sEq_refl (by
            rw [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton])
        · rw [ite_eq_right hlev0, ite_eq_right hlev0]
          rw [ite_eq_right hlev0] at h2
          rw [← h2.1]
          have hS := (indFamilyX_eq_and_isSetoid hcl huses hM hwfb hlenInd hok hd hpsM hIdxsRel).2
          exact hS.sEq_refl (by rw [← hmap1]; exact h2.2.2)
      have hMot := motiveTele_sEq huses hwfb.wf hlen hBelim hpsM hms hd hIdxsRel hCtorEq
      refine ⟨hMot.1, hMot.2.2, ?_⟩
      -- Evaluate `lhsBody` via `addInductInterp_rec_apply`:
      have hLhsEval : evalExpr H M_rec v_rec (fs1.reverse ++ mns1.reverse ++ ms1.reverse ++
        ps1.reverse)
          (VExpr.apps (.const it.name.mkRec (VLevel.params decl.recUvars))
            (VExpr.bvars P (F + N + M_len) ++ VExpr.bvars M_len (F + N) ++ VExpr.bvars N F ++
              c.indices.map (fun idx => (decl.shiftRec idx).liftN (M_len + N) F) ++
              [VExpr.apps (.const c.name decl.indLvlsInRec)
                (VExpr.bvars P (F + N + M_len) ++ VExpr.bvars F 0)])) =
          foldApps H (M_rec.val it.name.mkRec us_rec)
            (ps1 ++ ms1 ++ mns1 ++ c.indices.map (evalExpr H M v_ind (fs1.reverse ++
              ps1.reverse)) ++
              [if decl.level.eval v_ind = 0 then H.empty
               else packNode H M decl v_ind (canonTele H M v_ind [] decl.params ps1).reverse d ci c
                 fs1]) := by
        rw [evalExpr_apps_foldApps]
        dsimp only [P, F, N, M_len, c, it, v_rec, v_ind, M_rec, us_ind]
        simp only [List.map_append, List.map_singleton, hP1, hM1, hN1, hI1, hC1]
        congr 1
        simp only [evalExpr]
        congr 1
        apply List.ext_getElem (by simp [VLevel.params, hlen])
        intro i hi1 hi2
        simp only [List.getElem_map, VLevel.params, List.getElem_range, VLevel.eval,
          List.getD, List.getElem?_eq_getElem hi2, Option.getD_some]
      -- Evaluate `rhsBody`:
      have hRhsEval : evalExpr H M_rec v_rec (fs2.reverse ++ mns2.reverse ++ ms2.reverse ++
        ps2.reverse)
          (VExpr.apps (.bvar (F + (N - 1 - mi)))
            (VExpr.bvars F 0 ++ (decl.recFieldsOf c).map fun entry =>
              decl.mkRecCall F entry.1 entry.2.1 entry.2.2.1 entry.2.2.2)) =
          foldApps H (mns2.getD mi H.empty)
            (fs2 ++ (decl.recFieldsOf c).map fun entry =>
              evalExpr H M_rec v_rec (fs2.reverse ++ mns2.reverse ++ ms2.reverse ++ ps2.reverse)
                (decl.mkRecCall F entry.1 entry.2.1 entry.2.2.1 entry.2.2.2)) := by
        rw [evalExpr_apps_foldApps, List.map_append, hF2, List.map_map]
        congr 1
        simp only [evalExpr]
        have hf2 : fs2.length = F := hfsInd.length_right
        have hmiLt : mi < N := (allCtors_minorIdxOf decl hd hci).1
        have hst : fs2.reverse ++ mns2.reverse ++ ms2.reverse ++ ps2.reverse =
            fs2.reverse ++ (mns2.reverse ++ (ms2.reverse ++ ps2.reverse)) := by
              simp only [List.append_assoc]
        rw [hst]
        have hlt1 : F + (N - 1 - mi) < (fs2.reverse ++ (mns2.reverse ++ (ms2.reverse ++
          ps2.reverse))).length := by
          simp only [List.length_append, List.length_reverse, hf2, hn2Len, hm2Len,
            hpsM.length_right]; omega
        have hltN : N - 1 - mi < mns2.reverse.length := by rw [List.length_reverse, hn2Len]; omega
        have hltMi : mi < mns2.length := by omega
        rw [List.getD, List.getElem?_eq_getElem hlt1, Option.getD_some,
          List.getElem_append_right (by rw [List.length_reverse, hf2]; omega),
          List.getElem_append_left
            (by rw [List.length_reverse, hf2, Nat.add_sub_cancel_left]; exact hltN),
          List.getElem_reverse]
        simp only [List.length_reverse, hf2, Nat.add_sub_cancel_left]
        rw [List.getD, List.getElem?_eq_getElem hltMi, Option.getD_some]
        congr 1; omega
      rw [hLhsEval, hRhsEval]
      have hMaj1Mem : H.mem (if decl.level.eval v_ind = 0 then H.empty
            else packNode H M decl v_ind (canonTele H M v_ind [] decl.params ps1).reverse d ci c
              fs1)
          (H.car (indFamilyX H M decl d us_ind ps1.reverse
            (c.indices.map (evalExpr H M v_ind (fs1.reverse ++ ps1.reverse))).reverse)) :=
        (indFamilyX_eq_and_isSetoid hcl huses hM hwfb hlenInd hok hd hpsM hIdxsRel).2.sEq_mem_left
          hCtorEq
      rw [addInductInterp_rec_apply hcl huses hM hwfb hlen hok hd hpsM.refl_left hms.refl_left
        hmns.refl_left hIdxsRel.refl_left hMaj1Mem]
      let psCanon := canonTele H M v_ind [] decl.params ps1
      by_cases hlev0 : decl.level.eval v_ind = 0
      · rw [ite_eq_left hlev0, ite_eq_left hlev0]
        exact mkIotaDefEq_regime_zero hcl huses hM hsub hwfb hlen hok hBelim hd hci hpsM hms hmns
          hfsInd hlev0
      · rw [ite_eq_right hlev0, ite_eq_right hlev0]
        exact mkIotaDefEq_regime_pos hcl huses hM hsub hwfb hlen hok hBelim hd hci hpsM hms hmns
          hfsInd hlev0)
    (fun i hi xs1 xs2 hxs => by
      by_cases hi1 : i < preTele.length
      · have htk : fullTele.take i = preTele.take i := by
          dsimp only [fullTele]
          rw [List.take_append_of_le_length (Nat.le_of_lt hi1)]
        rw [htk] at hxs
        have hget : fullTele[i]'hi = preTele[i]'hi1 := by
          dsimp only [fullTele]; exact List.getElem_append_left hi1
        rw [hget, List.append_nil, List.append_nil]
        exact recPrefixTele_sound hcl huses hM hsub hwfb hlen hok hBelim i hi1 xs1 xs2 hxs
      · let k := i - preTele.length
        have hk : k < F := by
          have hfl : fullTele.length = preTele.length + F := by
            dsimp only [fullTele]; rw [List.length_append, hShLen]
          omega
        have htk : fullTele.take i = preTele ++ shiftedFields.take k := by
          dsimp only [fullTele]
          rw [List.take_append, List.take_of_length_le (by omega)]
        rw [htk] at hxs
        obtain ⟨pmn1, pmn2, fs1, fs2, hsp1, hsp2, hpmn, hfsSh⟩ := hxs.split_append
        obtain ⟨ps1, ps2, ms1, ms2, mns1, mns2, hpmn1, hpmn2, hpsM, hms, hmns⟩ :=
          split_recPrefix huses hwfb.wf hlen hpmn
        have hm1Len : ms1.length = M_len := by
          rw [hms.length_left]; simp [VInductDecl.motiveTele, M_len]
        have hm2Len : ms2.length = M_len := by
          rw [hms.length_right]; simp [VInductDecl.motiveTele, M_len]
        have hn1Len : mns1.length = N := by rw [hmns.length_left]; simp [VInductDecl.minorTele, N]
        have hn2Len : mns2.length = N := by rw [hmns.length_right]; simp [VInductDecl.minorTele, N]
        rw [hpmn1, hpmn2, List.append_nil, List.append_nil, List.reverse_append,
          List.reverse_append,
          List.reverse_append, List.reverse_append] at hfsSh
        have hfsK := hShiftFields hm1Len hm2Len hn1Len hn2Len
          (by simpa only [List.append_assoc] using hfsSh)
        have hget : fullTele[i]'hi = (decl.shiftRec c.fields[k]).liftN (M_len + N) k := by
          dsimp only [fullTele]
          rw [List.getElem_append_right (by omega)]
          simp only [shiftedFields, List.getElem_mapIdx]; rfl
        rw [hget, hsp1, hsp2, hpmn1, hpmn2, List.append_nil, List.append_nil,
          List.reverse_append, List.reverse_append, List.reverse_append, List.reverse_append,
          List.reverse_append, List.reverse_append]
        have hst1 : fs1.reverse ++ (mns1.reverse ++ (ms1.reverse ++ ps1.reverse)) =
            fs1.reverse ++ (mns1.reverse ++ ms1.reverse) ++ ps1.reverse := by
              simp only [List.append_assoc]
        have hst2 : fs2.reverse ++ (mns2.reverse ++ (ms2.reverse ++ ps2.reverse)) =
            fs2.reverse ++ (mns2.reverse ++ ms2.reverse) ++ ps2.reverse := by
              simp only [List.append_assoc]
        rw [hst1, hst2]
        have hs1 := evalExpr_liftN H M_ctors v_rec (decl.shiftRec c.fields[k])
          fs1.reverse (mns1.reverse ++ ms1.reverse) ps1.reverse
        have hs2 := evalExpr_liftN H M_ctors v_rec (decl.shiftRec c.fields[k])
          fs2.reverse (mns2.reverse ++ ms2.reverse) ps2.reverse
        have hl1 : fs1.reverse.length = k := by
          rw [List.length_reverse, hfsK.length_left, List.length_take]; omega
        have hl2 : fs2.reverse.length = k := by
          rw [List.length_reverse, hfsK.length_right, List.length_take]; omega
        have hmn1 : (mns1.reverse ++ ms1.reverse).length = M_len + N := by
          rw [List.length_append, List.length_reverse, List.length_reverse, hn1Len, hm1Len,
            Nat.add_comm]
        have hmn2 : (mns2.reverse ++ ms2.reverse).length = M_len + N := by
          rw [List.length_append, List.length_reverse, List.length_reverse, hn2Len, hm2Len,
            Nat.add_comm]
        rw [hl1, hmn1] at hs1; rw [hl2, hmn2] at hs2
        rw [hs1, hs2,
          evalExpr_shiftRec_eq hlen (hF_meta.1 _ (List.getElem_mem hk)).1,
          evalExpr_shiftRec_eq hlen (hF_meta.1 _ (List.getElem_mem hk)).1,
          evalExpr_addCtorsInterp_indOnly hwfb.wf v_ind _ (hF_meta.1 _ (List.getElem_mem hk)).2,
          evalExpr_addCtorsInterp_indOnly hwfb.wf v_ind _ (hF_meta.1 _ (List.getElem_mem hk)).2]
        have hctxP : CtxRel H M_ind v_ind decl.params.reverse ps1.reverse ps2.reverse := by
          have h0 := (teleRel_congr_M (M1 := M) (M2 := M_ind) (fun e he ρ =>
            (evalExpr_addIndTypesInterp_noOcc v_ind ρ (hParamsNo e he)).symm) hpsM).toCtxRel .nil
          simpa [List.append_nil] using h0
        exact hCtorTele.sound hcl1 hMind k hk hctxP hfsK)
  exact ⟨hLam.2.1, hLam.2.2⟩

/-- Semantic soundness of ALL $\iota$-reduction `VDefEq`s (`df ∈ decl.iotaDefEqs`)! -/
theorem iotaDefEqs_ok {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {df : VDefEq} {us_rec : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hdf : df ∈ decl.iotaDefEqs)
    (hlen : us_rec.length = df.uvars)
    (hok : okInd (usIndOfRec decl us_rec))
    (hBelim : InBound (elimUnivOfRec decl us_rec)) :
    let v_rec := fun i => us_rec.getD i 0
    let M_rec := addInductInterp H M decl
    H.IsSetoid (evalExpr H M_rec v_rec [] df.type) ∧
    H.sEq (evalExpr H M_rec v_rec [] df.type)
      (evalExpr H M_rec v_rec [] df.lhs) (evalExpr H M_rec v_rec [] df.rhs) := by
  have hmem : ∃ (mi : Nat) (hmi : mi < decl.allCtors.length),
      match decl.types[decl.allCtors[mi].1]? with
      | some it => df = decl.mkIotaDefEq decl.allCtors[mi].1 mi it decl.allCtors[mi].2
      | none => False := by
    unfold VInductDecl.iotaDefEqs at hdf
    suffices ∀ (base : Nat) (xs : List (Nat × VInductCtor)),
        df ∈ VInductDecl.iotaDefEqs.go decl base xs →
        ∃ (k : Nat) (hk : k < xs.length),
          match decl.types[xs[k].1]? with
          | some it => df = decl.mkIotaDefEq xs[k].1 (base + k) it xs[k].2
          | none => False by
      obtain ⟨k, hk, h⟩ := this 0 decl.allCtors hdf
      exact ⟨k, hk, by simpa only [Nat.zero_add] using h⟩
    intro base xs
    induction xs generalizing base with
    | nil => intro h; cases h
    | cons p rest ih =>
      intro h
      cases p with
      | mk d c =>
        simp only [VInductDecl.iotaDefEqs.go] at h
        cases hget : decl.types[d]? with
        | none =>
          rw [hget] at h
          obtain ⟨k, hk, h1⟩ := ih (base + 1) h
          refine ⟨k + 1, Nat.succ_lt_succ hk, ?_⟩
          simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1] using h1
        | some it =>
          rw [hget] at h
          rcases List.mem_cons.mp h with rfl | htl
          · refine ⟨0, Nat.zero_lt_succ _, ?_⟩
            simp [hget]
          · obtain ⟨k, hk, h1⟩ := ih (base + 1) htl
            refine ⟨k + 1, Nat.succ_lt_succ hk, ?_⟩
            simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1] using h1
  obtain ⟨mi, hmi, hmatch⟩ := hmem
  obtain ⟨d, hd, ci, hci, hallEq⟩ := allCtors_getElem_spec decl hmi
  have hmiEq : mi = decl.minorIdxOf d ci := by
    obtain ⟨hmi2, hallEq2⟩ := allCtors_minorIdxOf decl hd hci
    have hndC : (decl.allCtors.map fun p => p.2.name).Nodup := by
      have h1 := hwfb.wf.names_nodup
      simp only [VInductDecl.allDeclaredNames, List.nodup_append] at h1
      have hmapEq : decl.allCtors.map (fun p => p.2.name) =
          decl.types.flatMap (fun it => it.ctors.map VInductCtor.name) := by
        unfold VInductDecl.allCtors
        suffices ∀ (d0 : Nat) (ts : List VInductType),
            (VInductDecl.allCtors.go d0 ts).map (fun p => p.2.name) =
              ts.flatMap (fun it => it.ctors.map VInductCtor.name) from this 0 decl.types
        intro d0 ts
        induction ts generalizing d0 with
        | nil => rfl
        | cons it rest ih =>
          simp only [VInductDecl.allCtors.go, List.map_append, List.map_map, List.flatMap_cons,
            ih (d0 + 1)]
          rfl
      rw [hmapEq]; exact h1.1.2.1
    have heqName : (decl.allCtors.map fun p => p.2.name)[mi]'(by simpa using hmi) =
        (decl.allCtors.map fun p => p.2.name)[decl.minorIdxOf d ci]'(by simpa using hmi2) := by
      simp only [List.getElem_map, hallEq, hallEq2]
    have hnodupInj : ∀ {α : Type _} {l : List α}, l.Nodup →
        ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j := by
      intro α l
      induction l with
      | nil => intro _ i _ hi; cases hi
      | cons a rs ih =>
        intro hnd i j hi hj heq
        rw [List.nodup_cons] at hnd
        cases i with
        | zero =>
          cases j with
          | zero => rfl
          | succ j' =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
            exact False.elim (hnd.1 (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)))
        | succ i' =>
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
            exact False.elim (hnd.1 (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)))
          | succ j' =>
            exact congrArg Nat.succ (ih hnd.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ
              hj) heq)
    exact hnodupInj hndC _ _ heqName
  rw [hallEq] at hmatch
  dsimp only at hmatch
  rw [List.getElem?_eq_getElem hd] at hmatch
  subst hmatch
  rw [hmiEq]
  exact mkIotaDefEq_ok hcl huses hM hsub hwfb hlen hok hBelim hd hci

/-! ## 3. K-Reduction Soundness (`kDefEq_ok`) -/

/-- Helper for `kDefEq_ok`: reduces `recPropNode` on the unique 0-field constructor to `mn1`/`mn2`.
-/
private theorem kDefEq_reduce_step {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us_rec : List Nat} {it : VInductType} {c : VInductCtor}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us_rec.length = decl.recUvars)
    (hok : okInd (usIndOfRec decl us_rec))
    (hts : decl.types = [it]) (hcs : it.ctors = [c]) (hFzero : c.fields = [])
    (hlev0 : decl.level.eval (fun i => (usIndOfRec decl us_rec).getD i 0) = 0)
    {ps1 ps2 : List H.Val} {m1 m2 mn1 mn2 w1 w2 : H.Val}
    (hpsM : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0) [] [] decl.params ps1 ps2)
    (hms : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) ps1.reverse ps2.reverse decl.motiveTele [m1] [m2])
    (hmns : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) ([m1].reverse ++ ps1.reverse) ([m2].reverse ++ ps2.reverse)
      decl.minorTele [mn1] [mn2])
    (hIdxsRel : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0)
      ps1.reverse ps2.reverse it.indices
      (c.indices.map (evalExpr H M (fun i => (usIndOfRec decl us_rec).getD i 0) ps1.reverse))
      (c.indices.map (evalExpr H M (fun i => (usIndOfRec decl us_rec).getD i 0) ps2.reverse)))
    (hw12 : H.sEq (indFamilyX H M decl 0 (usIndOfRec decl us_rec) ps1.reverse
        (c.indices.map (evalExpr H M (fun i =>
          (usIndOfRec decl us_rec).getD i 0) ps1.reverse)).reverse)
      w1 w2) :
    let us_ind := usIndOfRec decl us_rec
    let v_ind := fun i => us_ind.getD i 0
    H.sEq (foldApps H m1 (c.indices.map (evalExpr H M v_ind ps1.reverse) ++ [w1]))
      (if decl.largeElim then
        @dite _ (Nonempty (PropNode H M decl v_ind (canonTele H M v_ind [] decl.params ps1).reverse
          0
            (canonTele H M v_ind ps1.reverse it.indices
              (c.indices.map (evalExpr H M v_ind ps1.reverse)))))
          (Classical.propDecidable _)
          (fun h => recPropNode H M decl v_ind
            (canonTele H M v_ind [] decl.params ps1).reverse [mn1] (Classical.choice h))
          (fun _ => H.empty)
       else H.empty) mn2 := by
  intro us_ind v_ind
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  have hlenInd : us_ind.length = decl.uvars := usIndOfRec_length decl hlen
  have hd0 : 0 < decl.types.length := by rw [hts]; exact Nat.zero_lt_one
  have hit0 : decl.types[0]'hd0 = it := by simp [hts]
  have hci0 : 0 < (decl.types[0]'hd0).ctors.length := by rw [hit0, hcs]; exact Nat.zero_lt_one
  have hc0 : (decl.types[0]'hd0).ctors[0]'hci0 = c := by simp [hts, hcs]
  have hCIdxsNo : ∀ idx ∈ c.indices, decl.hasIndOcc idx = false :=
    (hwfb.wf.ctors_wf it (by rw [hts]; exact List.mem_cons_self) c
      (by rw [hcs]; exact List.mem_cons_self)).2.1
  have hMin := minorTele_sEq huses hwfb.wf hlen hpsM (by rw [hts]; rfl) (by rw [hts]; rfl)
    hmns hd0 hci0 (fs1 := []) (fs2 := []) (ihs1 := []) (ihs2 := [])
    (by rw [hc0, hFzero]; exact .nil)
    ⟨by rw [hc0]; simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, hFzero],
     by rw [hc0]; simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, hFzero],
     fun t ht => by
       rw [hc0] at ht
       simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, hFzero] at ht⟩
  dsimp only at hMin
  rw [hc0, ite_eq_left hlev0] at hMin
  have hmi0 : decl.minorIdxOf 0 0 = 0 := by simp [VInductDecl.minorIdxOf]
  rw [hmi0] at hMin
  simp only [List.nil_append, foldApps_nil, List.getD_cons_zero] at hMin
  -- Also `w1 = H.empty` since `decl.level.eval v_ind = 0`!
  have hw1E : w1 = H.empty := by
    dsimp only [indFamilyX] at hw12
    rw [ite_eq_left hlev0, List.reverse_reverse, List.reverse_reverse] at hw12
    by_cases hne : Nonempty (PropNode H M decl v_ind (canonTele H M v_ind [] decl.params
      ps1).reverse 0
        (canonTele H M v_ind ps1.reverse (decl.types.getD 0 ⟨.anonymous, [], []⟩).indices
          (c.indices.map (evalExpr H M v_ind ps1.reverse))))
    · rw [propOfPred_pos H hne, SemHierarchy.propTrue, H.sEq_sDisc, H.mem_singleton] at hw12
      exact hw12.1
    · rw [propOfPred_neg H hne, SemHierarchy.propFalse, H.sEq_sDisc] at hw12
      exact False.elim (H.not_mem_empty _ hw12.1)
  rw [hw1E]
  -- Build concrete `pn0 : PropNode ... 0 idxsCanon` from empty fields `[]`!
  obtain ⟨hnr0, ch0, _⟩ := mkPropNode_of_fs hcl huses hM hsub hwfb hlenInd hok hlev0 hd0 hci0
    hpsM.refl_left (by rw [hc0, hFzero]; exact .nil)
  have hnrEmpty : packNR H M decl v_ind (canonTele H M v_ind [] decl.params ps1).reverse c [] =
    [] := by
    simp [packNR, packNRAux, hFzero]
  have hPack0 := ctor_pack_sound hcl huses hM hsub hwfb hlenInd hok hd0 hci0
    hpsM.refl_left (by rw [hc0, hFzero]; exact .nil)
  have hmap1 : c.indices.map (evalExpr H M_ind v_ind ([] ++ ps1.reverse)) =
      c.indices.map (evalExpr H M v_ind ps1.reverse) :=
    List.map_congr_left fun e he => evalExpr_addIndTypesInterp_noOcc v_ind _ (hCIdxsNo e he)
  have hIdxsCanEq : canonTele H M v_ind ps1.reverse it.indices
      (c.indices.map (evalExpr H M v_ind ps1.reverse)) =
      canonTele H M v_ind (canonTele H M v_ind [] decl.params ps1).reverse it.indices
        (c.indices.map (evalExpr H M v_ind
          (packNR H M decl v_ind (canonTele H M v_ind [] decl.params ps1).reverse c [] ++
            (canonTele H M v_ind [] decl.params ps1).reverse))) := by
    have h0 := hPack0.2.2.1
    rw [hc0, hit0, List.reverse_nil] at h0
    rwa [hmap1] at h0
  let pn0 := PropNode.mk hd0 hci0 _ hnr0 ch0
  cases hle : decl.largeElim with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hPropT := propNode_smallElim_true hcl huses hM hsub hwfb hlen hok hlev0 hle
      hpsM hms hmns pn0 (by rw [hit0]; exact hIdxsRel)
      (by rw [hc0, hit0]; exact hIdxsCanEq)
    simp only [List.getD_cons_zero] at hPropT
    rw [hPropT]
    have hMin2 : H.sEq (foldApps H m1 (c.indices.map (evalExpr H M v_ind ps1.reverse) ++
      [H.empty])) mn1 mn2 := hMin.2
    rw [hPropT] at hMin2
    have hmn2Mem : H.mem mn2 (H.car H.propTrue) := H.isSetoid_propTrue.sEq_mem_right hMin2
    rw [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton] at hmn2Mem
    rw [hmn2Mem]
    exact H.isSetoid_propTrue.sEq_refl (by
      rw [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton])
  | true =>
    simp only [↓reduceIte]
    have hPwf := (hwfb.ok_valid us_ind hlenInd hok).2.1
    have hpsCanonRel1 : TeleRel H M v_ind [] [] decl.params ps1
        (canonTele H M v_ind [] decl.params ps1) :=
      teleRel_canonTele (fun i hi ys1 ys2 hys => (hPwf.sound hcl hM i hi .nil hys).1) hpsM
    have hLhsEq : @dite _ (Nonempty (PropNode H M decl v_ind
        (canonTele H M v_ind [] decl.params ps1).reverse 0
        (canonTele H M v_ind ps1.reverse it.indices
          (c.indices.map (evalExpr H M v_ind ps1.reverse)))))
        (Classical.propDecidable _)
        (fun h => recPropNode H M decl v_ind
          (canonTele H M v_ind [] decl.params ps1).reverse [mn1] (Classical.choice h))
        (fun _ => H.empty) = mn1 := by
      suffices ∀ (isC : List H.Val),
          isC = canonTele H M v_ind (canonTele H M v_ind [] decl.params ps1).reverse
            (decl.types[0]'hd0).indices
            (((decl.types[0]'hd0).ctors[0]'hci0).indices.map (evalExpr H M v_ind
              (packNR H M decl v_ind (canonTele H M v_ind [] decl.params ps1).reverse
                ((decl.types[0]'hd0).ctors[0]'hci0) [] ++
                (canonTele H M v_ind [] decl.params ps1).reverse))) →
          @dite _ (Nonempty (PropNode H M decl v_ind
              (canonTele H M v_ind [] decl.params ps1).reverse 0 isC))
            (Classical.propDecidable _)
            (fun h => recPropNode H M decl v_ind
              (canonTele H M v_ind [] decl.params ps1).reverse [mn1] (Classical.choice h))
            (fun _ => H.empty) = mn1 from
        this _ (by rw [hc0, hit0]; exact hIdxsCanEq)
      rintro _ rfl
      rw [dite_eq_left ⟨pn0⟩,
        propNode_subsingleton_of_inductWFB hcl huses hM hwfb hlenInd hok hlev0 hle
          hpsCanonRel1.symm.refl_left (canonTele_eq_of_teleRel hpsCanonRel1)
          (Classical.choice ⟨pn0⟩) pn0]
      have hrf0 : decl.recFieldsOf ((decl.types[0]'hd0).ctors[0]'hci0) = [] := by
        rw [hc0]; simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, hFzero]
      have huf0 : unpackFields H M decl v_ind
          (canonTele H M v_ind [] decl.params ps1).reverse
          ((decl.types[0]'hd0).ctors[0]'hci0)
          (packNR H M decl v_ind (canonTele H M v_ind [] decl.params ps1).reverse
            ((decl.types[0]'hd0).ctors[0]'hci0) []) (fun _ _ _ => H.empty) = [] := by
        rw [hc0]; simp [unpackFields, hFzero]
      dsimp only [pn0, recPropNode]
      rw [hmi0, huf0]
      have hml0 : ∀ {α β : Type _} (f : Nat → α → β) (l : List α), l = [] → l.mapIdx f = [] := by
        rintro _ _ _ _ rfl; rfl
      rw [hml0 _ _ hrf0]; rfl
    rw [hLhsEq]
    exact hMin.2

/-- Semantic soundness of the synthesized K-reduction `VDefEq` when `decl.kDefEq? = some df`! -/
theorem kDefEq_ok {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {df : VDefEq} {us_rec : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hk : decl.kDefEq? = some df)
    (hlen : us_rec.length = df.uvars)
    (hok : okInd (usIndOfRec decl us_rec))
    (hBelim : InBound (elimUnivOfRec decl us_rec)) :
    let v_rec := fun i => us_rec.getD i 0
    let M_rec := addInductInterp H M decl
    H.IsSetoid (evalExpr H M_rec v_rec [] df.type) ∧
    H.sEq (evalExpr H M_rec v_rec [] df.type)
      (evalExpr H M_rec v_rec [] df.lhs) (evalExpr H M_rec v_rec [] df.rhs) := by
  intro v_rec M_rec
  unfold VInductDecl.kDefEq? at hk
  cases hisK : decl.isK with
  | false => simp [hisK] at hk
  | true =>
    simp only [hisK, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hk
    cases hts : decl.types with
    | nil => rw [hts] at hk; cases hk
    | cons it rest =>
      cases rest with
      | cons _ _ => rw [hts] at hk; cases hk
      | nil =>
        rw [hts] at hk
        dsimp only at hk
        cases hcs : it.ctors with
        | nil => rw [hcs] at hk; cases hk
        | cons c restC =>
          cases restC with
          | cons _ _ => rw [hcs] at hk; cases hk
          | nil =>
            rw [hcs] at hk
            dsimp only at hk
            injection hk with hdfEq
            subst hdfEq
            have hK := hwfb.wf.isK_iff.mp hisK
            have hlevZero : decl.level.IsZero := hK.1
            have hFzero : c.fields = [] := by
              have h2 := hK.2
              simp [hts, hcs] at h2
              exact h2
            let us_ind := usIndOfRec decl us_rec
            let v_ind := fun i => us_ind.getD i 0
            let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
            let M_ctors := addCtorsInterp H M M_ind decl
            have hlenInd : us_ind.length = decl.uvars := usIndOfRec_length decl hlen
            have hlev0 : decl.level.eval v_ind = 0 := hlevZero v_ind
            have hd0 : 0 < decl.types.length := by rw [hts]; exact Nat.zero_lt_one
            have hit0 : decl.types[0]'hd0 = it := by simp [hts]
            have hci0 : 0 < (decl.types[0]'hd0).ctors.length := by
              rw [hit0, hcs]; exact Nat.zero_lt_one
            have hc0 : (decl.types[0]'hd0).ctors[0]'hci0 = c := by simp [hts, hcs]
            have hMotTele : decl.motiveTele = [decl.motiveBase it] := by
              simp [VInductDecl.motiveTele, hts, VExpr.liftN_zero]
            have hAllCtors : decl.allCtors = [(0, c)] := by
              simp [VInductDecl.allCtors, VInductDecl.allCtors.go, hts, hcs]
            have hMinTele : decl.minorTele = [decl.minorBase 0 c] := by
              simp [VInductDecl.minorTele, hAllCtors, VExpr.liftN_zero]
            let P := decl.numParams
            let paramsRec := decl.params.map decl.shiftRec
            let motive0 := decl.motiveBase it
            let minor0 := decl.minorBase 0 c
            let ctorIdxs2 := c.indices.map fun idx => (decl.shiftRec idx).liftN 2 0
            let majorTy := (VExpr.const it.name decl.indLvlsInRec).apps (VExpr.bvars P 2 ++
              ctorIdxs2)
            let preTele := paramsRec ++ [motive0, minor0]
            let fullTele := preTele ++ [majorTy]
            have hPreEq : preTele = paramsRec ++ decl.motiveTele ++ decl.minorTele := by
              simp [preTele, hMotTele, hMinTele, motive0, minor0]
            have hF_meta := decl_ctorFields_levelWF_and_indOnly huses hwfb.wf hd0 hci0
            rw [hc0] at hF_meta
            have hctorsWfb := (hwfb.ok_valid us_ind hlenInd hok).2.2.2 it
              (by rw [hts]; exact List.mem_cons_self)
              c (by rw [hcs]; exact List.mem_cons_self)
            have hCIdxsNo : ∀ idx ∈ c.indices, decl.hasIndOcc idx = false :=
              (hwfb.wf.ctors_wf it (by rw [hts]; exact List.mem_cons_self)
                c (by rw [hcs]; exact List.mem_cons_self)).2.1
            have hcl1 : (decl.addIndTypes env).Closed :=
              VInductDecl.closed_addIndTypes hcl hwfb.wf.synth_closed
            have hMind : EnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env)
              M_ind :=
              envModel_addIndTypes_final hcl huses hM hwfb
            have hParamsNo := decl_params_hasIndOcc_false huses hwfb.wf
            have hNotCtor0 : it.name ∉ decl.types.flatMap fun it' =>
              it'.ctors.map VInductCtor.name := by
              have hnd := hwfb.wf.names_nodup
              simp only [VInductDecl.allDeclaredNames, List.nodup_append] at hnd
              intro hm
              exact hnd.1.2.2 it.name (List.mem_map.mpr ⟨it, by rw [hts]; exact List.mem_cons_self,
                rfl⟩)
                it.name hm rfl
            have hBvarsNoRec : ∀ n k a, a ∈ VExpr.bvars n k →
                a.hasConst (fun n => (decl.types.map fun it =>
                  it.name.mkRec).contains n) = false := by
              intro n; induction n with
              | zero => intro _ _ h; cases h
              | succ m ih =>
                intro k a h; simp only [VExpr.bvars, List.mem_cons] at h
                rcases h with rfl | htl; rfl; exact ih k a htl
            have hAppsNoRec : ∀ (f : VExpr) (as : List VExpr),
                f.hasConst (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false →
                (∀ a ∈ as, a.hasConst (fun n => (decl.types.map fun it =>
                  it.name.mkRec).contains n) = false) →
                (f.apps as).hasConst (fun n => (decl.types.map fun it =>
                  it.name.mkRec).contains n) = false := by
              intro f as; induction as generalizing f with
              | nil => intro hf _; exact hf
              | cons a rs ih =>
                intro hf has; simp only [VExpr.apps, List.foldl_cons]
                exact ih (.app f a)
                  (by simp only [VExpr.hasConst, hf, has a List.mem_cons_self, Bool.or_self])
                  (fun x hx => has x (List.mem_cons_of_mem a hx))
            have hIndNo : (decl.types.map fun it => it.name.mkRec).contains it.name = false := by
              cases h0 : (decl.types.map fun it => it.name.mkRec).contains it.name with
              | false => rfl
              | true =>
                have h1 := ind_not_rec_name hwfb.wf hd0
                rw [hit0] at h1
                exact False.elim (h1 (List.contains_iff_mem.mp h0))
            have hMajNoRec : majorTy.hasConst
                (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false := by
              apply hAppsNoRec (.const _ _) _ hIndNo
              intro a ha
              rcases List.mem_append.mp ha with h1 | h2
              · exact hBvarsNoRec _ _ _ h1
              · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h2
                rw [hasConst_liftN, hasConst_shiftRec]
                exact hasConst_noRec_of_indOnly hwfb.wf (hF_meta.2 e he).2
            have hTeleNoRec : ∀ A ∈ fullTele,
                A.hasConst (fun n => (decl.types.map fun it =>
                  it.name.mkRec).contains n) = false := by
              intro A hA
              rcases List.mem_append.mp hA with h1 | h2
              · rw [hPreEq] at h1; exact recPrefix_noRec huses hwfb.wf A h1
              · simp only [List.mem_singleton] at h2; subst h2; exact hMajNoRec
            have hTyNoRec : (VExpr.apps (.bvar 2)
                (ctorIdxs2.map (fun idx => idx.liftN 1 0) ++ [.bvar 0])).hasConst
                (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false := by
              apply hAppsNoRec _ _ rfl
              intro a ha
              rcases List.mem_append.mp ha with h1 | h2
              · obtain ⟨e1, he1, rfl⟩ := List.mem_map.mp h1
                obtain ⟨e, he, rfl⟩ := List.mem_map.mp he1
                rw [hasConst_liftN, hasConst_liftN, hasConst_shiftRec]
                exact hasConst_noRec_of_indOnly hwfb.wf (hF_meta.2 e he).2
              · simp only [List.mem_singleton] at h2; subst h2; rfl
            -- Evaluate `ctorIdxs` in `[mn, m, ps]` and `[w, mn, m, ps]`:
            have hEvalIdxs2 : ∀ (mX mnX : H.Val) (psX : List H.Val),
                ctorIdxs2.map (evalExpr H M_ctors v_rec (mnX :: mX :: psX.reverse)) =
                  c.indices.map (evalExpr H M v_ind psX.reverse) := by
              intro mX mnX psX
              dsimp only [ctorIdxs2]
              rw [List.map_map]
              apply List.map_congr_left
              intro e he
              dsimp only [Function.comp]
              have hl := evalExpr_liftN H M_ctors v_rec (decl.shiftRec e) [] [mnX, mX] psX.reverse
              simp only [List.nil_append, List.cons_append, List.length_nil, List.length_cons,
                Nat.zero_add] at hl
              rw [show (1 : Nat) + 1 = 2 from rfl] at hl
              rw [hl, evalExpr_shiftRec_eq hlen (hF_meta.2 e he).1,
                evalExpr_addCtorsInterp_indOnly hwfb.wf v_ind _ (hF_meta.2 e he).2,
                evalExpr_addIndTypesInterp_noOcc v_ind _ (hCIdxsNo e he)]
            have hEvalIdxs3 : ∀ (wX mX mnX : H.Val) (psX : List H.Val),
                (ctorIdxs2.map fun idx => idx.liftN 1 0).map
                    (evalExpr H M_rec v_rec (wX :: mnX :: mX :: psX.reverse)) =
                  c.indices.map (evalExpr H M v_ind psX.reverse) := by
              intro wX mX mnX psX
              rw [List.map_map]
              have h1 : (ctorIdxs2.map fun idx => evalExpr H M_rec v_rec
                  (wX :: mnX :: mX :: psX.reverse) (idx.liftN 1 0)) =
                  ctorIdxs2.map (evalExpr H M_ctors v_rec (mnX :: mX :: psX.reverse)) := by
                apply List.map_congr_left
                intro e1 he1
                obtain ⟨e, he, rfl⟩ := List.mem_map.mp he1
                have hno : ((decl.shiftRec e).liftN 2 0 |>.liftN 1 0).hasConst
                    (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false := by
                  rw [hasConst_liftN, hasConst_liftN, hasConst_shiftRec]
                  exact hasConst_noRec_of_indOnly hwfb.wf (hF_meta.2 e he).2
                rw [evalExpr_addInductInterp_noRec v_rec _ hno]
                have hl := evalExpr_liftN H M_ctors v_rec ((decl.shiftRec e).liftN 2 0) [] [wX]
                  (mnX :: mX :: psX.reverse)
                simpa only [List.nil_append, List.cons_append, List.length_nil, List.length_cons,
                  Nat.zero_add] using hl
              exact h1.trans (hEvalIdxs2 mX mnX psX)
            -- `TeleRel` for `c.indices` under `ps1, ps2`:
            have hCIdxsRel : ∀ {ps1 ps2 : List H.Val},
                TeleRel H M v_ind [] [] decl.params ps1 ps2 →
                TeleRel H M v_ind ps1.reverse ps2.reverse it.indices
                  (c.indices.map (evalExpr H M v_ind ps1.reverse))
                  (c.indices.map (evalExpr H M v_ind ps2.reverse)) := by
              intro ps1 ps2 hpsM
              have h0 := ctor_indices_teleRel hcl huses hM hwfb hlenInd hok hd0 hci0 hpsM
                (fs1 := []) (fs2 := []) (by rw [hc0, hFzero]; exact .nil)
              dsimp only at h0
              rwa [hc0, hit0, List.reverse_nil, List.nil_append, List.nil_append] at h0
            -- `majorTy` evaluates to `indFamilyX 0 us_ind psX.reverse cIdxs.reverse`:
            have hEvalMaj : ∀ (mX mnX : H.Val) {psX : List H.Val},
                TeleRel H M v_ind [] [] decl.params psX psX →
                evalExpr H M_ctors v_rec (mnX :: mX :: psX.reverse) majorTy =
                  indFamilyX H M decl 0 us_ind psX.reverse
                    (c.indices.map (evalExpr H M v_ind psX.reverse)).reverse := by
              intro mX mnX psX hpsX
              dsimp only [majorTy]
              rw [evalExpr_apps_foldApps, evalExpr_const_indLvlsInRec hlen,
                addCtorsInterp_not_ctor hNotCtor0, List.map_append, hEvalIdxs2]
              have hHead : M_ind.val it.name us_ind =
                  curriedLam H M v_ind [] (decl.params ++ it.indices) fun fullRev =>
                    indFamilyX H M decl 0 us_ind (fullRev.drop it.indices.length) (fullRev.take
                      it.indices.length) := by
                have hf0 := findIndIdx_getElem hwfb.wf hd0
                rw [hit0] at hf0
                dsimp only [M_ind, addIndTypesInterp]
                rw [hf0]; dsimp only
                rw [List.getElem?_eq_getElem hd0, hit0]
              rw [hHead]
              have hbP : (VExpr.bvars P 2).map (evalExpr H M_ctors v_rec (mnX :: mX ::
                psX.reverse)) = psX := by
                rw [evalExpr_bvars H M_ctors v_rec _ _ _
                  (by simp [hpsX.length_left, P, VInductDecl.numParams]; omega)]
                rw [List.drop_succ_cons, List.drop_succ_cons, List.drop_zero,
                  List.take_of_length_le
                    (by rw [List.length_reverse, hpsX.length_left]; exact Nat.le_refl _),
                  List.reverse_reverse]
              rw [hbP]
              have hIdxsSelf := hCIdxsRel hpsX
              have hComb := hpsX.append (by rw [List.append_nil]; exact hIdxsSelf)
              rw [foldApps_curriedLam H M v_ind hComb, List.append_nil, List.reverse_append,
                List.drop_left' (by rw [List.length_reverse, hIdxsSelf.length_left]),
                List.take_left' (by rw [List.length_reverse, hIdxsSelf.length_left])]
            -- Rewrite `df.lhs`, `df.rhs`, `df.type`!
            have hFullTeleEq : paramsRec ++ [motive0, minor0, majorTy] = fullTele := by
              simp [fullTele, preTele]
            dsimp only
            rw [hFullTeleEq, evalExpr_lams_noRec v_rec fullTele _ hTeleNoRec [],
              evalExpr_lams_noRec v_rec fullTele _ hTeleNoRec [],
              evalExpr_foralls_noRec v_rec fullTele _ hTeleNoRec hTyNoRec []]
            have hLam := curriedLam_sEq_curriedPi (H := H) (M := M_ctors) (v := v_rec) (ρ1 :=
              []) (ρ2 := [])
              (tele := fullTele)
              (ty := fun fullRev => evalExpr H M_ctors v_rec fullRev
                (VExpr.apps (.bvar 2) (ctorIdxs2.map (fun idx => idx.liftN 1 0) ++ [.bvar 0])))
              (body1 := fun fullRev => evalExpr H M_rec v_rec fullRev
                (VExpr.apps (.const it.name.mkRec (VLevel.params decl.recUvars))
                  (VExpr.bvars P 3 ++ [.bvar 2, .bvar 1] ++
                    ctorIdxs2.map (fun idx => idx.liftN 1 0) ++ [.bvar 0])))
              (body2 := fun fullRev => evalExpr H M_rec v_rec fullRev (.bvar 1))
              (fun xs1 xs2 hxs => by
                obtain ⟨pmn1, pmn2, ws1, ws2, hsp1, hsp2, hpmn, hwRel⟩ := hxs.split_append
                rw [hPreEq] at hpmn
                obtain ⟨ps1, ps2, ms1, ms2, mns1, mns2, hpmn1, hpmn2, hpsM, hms, hmns⟩ :=
                  split_recPrefix huses hwfb.wf hlen hpmn
                have hm1Len : ms1.length = 1 := by rw [hms.length_left, hMotTele]; rfl
                have hm2Len : ms2.length = 1 := by rw [hms.length_right, hMotTele]; rfl
                have hn1Len : mns1.length = 1 := by rw [hmns.length_left, hMinTele]; rfl
                have hn2Len : mns2.length = 1 := by rw [hmns.length_right, hMinTele]; rfl
                obtain ⟨m1, rfl⟩ : ∃ m, ms1 = [m] := List.length_eq_one_iff.mp hm1Len
                obtain ⟨m2, rfl⟩ : ∃ m, ms2 = [m] := List.length_eq_one_iff.mp hm2Len
                obtain ⟨mn1, rfl⟩ : ∃ mn, mns1 = [mn] := List.length_eq_one_iff.mp hn1Len
                obtain ⟨mn2, rfl⟩ : ∃ mn, mns2 = [mn] := List.length_eq_one_iff.mp hn2Len
                cases hwRel with
                | @cons _ _ _ _ w1 w2 _ _ _ hMajS hw12 hnil =>
                  cases hnil
                  have hStack1 : xs1.reverse ++ [] = w1 :: mn1 :: m1 :: ps1.reverse := by
                    rw [hsp1, hpmn1]; simp only [List.append_nil, List.reverse_append,
                      List.reverse_singleton,
                      List.cons_append, List.nil_append]
                  have hStack2 : xs2.reverse ++ [] = w2 :: mn2 :: m2 :: ps2.reverse := by
                    rw [hsp2, hpmn2]; simp only [List.append_nil, List.reverse_append,
                      List.reverse_singleton,
                      List.cons_append, List.nil_append]
                  have hPre1 : pmn1.reverse ++ [] = mn1 :: m1 :: ps1.reverse := by
                    rw [hpmn1]; simp only [List.append_nil, List.reverse_append,
                      List.reverse_singleton,
                      List.cons_append, List.nil_append]
                  rw [hPre1, hEvalMaj m1 mn1 hpsM.refl_left] at hw12
                  have hIdxsRel := hCIdxsRel hpsM
                  have hMot := motiveTele_sEq huses hwfb.wf hlen hBelim hpsM hms hd0
                    (by rw [hit0]; exact hIdxsRel) hw12
                  dsimp only [List.getD] at hMot
                  rw [hStack1, hStack2]
                  have hTy1 : evalExpr H M_ctors v_rec (w1 :: mn1 :: m1 :: ps1.reverse)
                      (VExpr.apps (.bvar 2) (ctorIdxs2.map (fun idx =>
                        idx.liftN 1 0) ++ [.bvar 0])) =
                      foldApps H m1 (c.indices.map (evalExpr H M v_ind ps1.reverse) ++ [w1]) := by
                    rw [← evalExpr_addInductInterp_noRec v_rec _ hTyNoRec, evalExpr_apps_foldApps,
                      List.map_append, List.map_singleton, hEvalIdxs3]; rfl
                  have hTy2 : evalExpr H M_ctors v_rec (w2 :: mn2 :: m2 :: ps2.reverse)
                      (VExpr.apps (.bvar 2) (ctorIdxs2.map (fun idx =>
                        idx.liftN 1 0) ++ [.bvar 0])) =
                      foldApps H m2 (c.indices.map (evalExpr H M v_ind ps2.reverse) ++ [w2]) := by
                    rw [← evalExpr_addInductInterp_noRec v_rec _ hTyNoRec, evalExpr_apps_foldApps,
                      List.map_append, List.map_singleton, hEvalIdxs3]; rfl
                  rw [hTy1, hTy2]
                  refine ⟨hMot.1, hMot.2.2, ?_⟩
                  -- Evaluate `lhsBody` via `addInductInterp_rec_apply`:
                  have hLhsEval : evalExpr H M_rec v_rec (w1 :: mn1 :: m1 :: ps1.reverse)
                      (VExpr.apps (.const it.name.mkRec (VLevel.params decl.recUvars))
                        (VExpr.bvars P 3 ++ [.bvar 2, .bvar 1] ++
                          ctorIdxs2.map (fun idx => idx.liftN 1 0) ++ [.bvar 0])) =
                      foldApps H (M_rec.val it.name.mkRec us_rec)
                        (ps1 ++ [m1] ++ [mn1] ++ c.indices.map (evalExpr H M v_ind ps1.reverse) ++
                          [w1]) := by
                    rw [evalExpr_apps_foldApps]
                    simp only [List.map_append, List.map_cons, List.map_nil, hEvalIdxs3]
                    have hbP : (VExpr.bvars P 3).map (evalExpr H M_rec v_rec (w1 :: mn1 :: m1 ::
                      ps1.reverse)) = ps1 := by
                      rw [evalExpr_bvars H M_rec v_rec _ _ _
                        (by simp [hpsM.length_left, P, VInductDecl.numParams]; omega)]
                      rw [List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons,
                        List.drop_zero,
                        List.take_of_length_le
                          (by rw [List.length_reverse, hpsM.length_left]; exact Nat.le_refl _),
                        List.reverse_reverse]
                    rw [hbP]
                    have hHead : evalExpr H M_rec v_rec (w1 :: mn1 :: m1 :: ps1.reverse)
                        (.const it.name.mkRec (VLevel.params decl.recUvars)) =
                        M_rec.val it.name.mkRec us_rec := by
                      simp only [evalExpr]
                      congr 1
                      apply List.ext_getElem (by simp [VLevel.params, hlen])
                      intro i hi1 hi2
                      simp only [List.getElem_map, VLevel.params, List.getElem_range, VLevel.eval,
                        v_rec,
                        List.getD, List.getElem?_eq_getElem hi2, Option.getD_some]
                    rw [hHead]
                    simp only [evalExpr, List.getD_cons_zero, List.getD_cons_succ,
                      List.append_assoc,
                      List.cons_append, List.nil_append]
                  have hRhsEval : evalExpr H M_rec v_rec (w2 :: mn2 :: m2 ::
                    ps2.reverse) (.bvar 1) = mn2 := rfl
                  rw [hLhsEval, hRhsEval]
                  have hw1Mem : H.mem w1 (H.car (indFamilyX H M decl 0 us_ind ps1.reverse
                      (c.indices.map (evalExpr H M v_ind ps1.reverse)).reverse)) :=
                    (indFamilyX_eq_and_isSetoid hcl huses hM hwfb hlenInd hok hd0 hpsM
                      (by rw [hit0]; exact hIdxsRel)).2.sEq_mem_left hw12
                  have hRecApp := addInductInterp_rec_apply hcl huses hM hwfb hlen hok hd0
                    hpsM.refl_left hms.refl_left hmns.refl_left
                      (by rw [hit0]; exact hIdxsRel.refl_left) hw1Mem
                  rw [hit0] at hRecApp
                  rw [hRecApp, ite_eq_left hlev0]
                  exact kDefEq_reduce_step hcl huses hM hsub hwfb hlen hok hts hcs hFzero hlev0
                    hpsM hms hmns hIdxsRel hw12)
              (fun i hi xs1 xs2 hxs => by
                have hPreLen : preTele.length = paramsRec.length + 2 := by simp [preTele]
                by_cases hi1 : i < preTele.length
                · have htk : fullTele.take i = preTele.take i := by
                    dsimp only [fullTele]; exact List.take_append_of_le_length (Nat.le_of_lt hi1)
                  rw [htk, hPreEq] at hxs
                  have hget : fullTele[i]'hi = (paramsRec ++ decl.motiveTele ++
                    decl.minorTele)[i]'(by rw [← hPreEq]; exact hi1) := by
                    dsimp only [fullTele]
                    rw [List.getElem_append_left hi1]
                    simp only [← hPreEq]
                  rw [hget, List.append_nil, List.append_nil]
                  exact recPrefixTele_sound hcl huses hM hsub hwfb hlen hok hBelim i
                    (by rw [← hPreEq]; exact hi1) xs1 xs2 hxs
                · have hiEq : i = preTele.length := by
                    have hfl : fullTele.length = preTele.length + 1 := by simp [fullTele]
                    omega
                  subst hiEq
                  have htk : fullTele.take preTele.length = preTele := by
                    dsimp only [fullTele]; exact List.take_left
                  rw [htk, hPreEq] at hxs
                  obtain ⟨ps1, ps2, ms1, ms2, mns1, mns2, hpmn1, hpmn2, hpsM, hms, hmns⟩ :=
                    split_recPrefix huses hwfb.wf hlen hxs
                  have hm1Len : ms1.length = 1 := by rw [hms.length_left, hMotTele]; rfl
                  have hm2Len : ms2.length = 1 := by rw [hms.length_right, hMotTele]; rfl
                  have hn1Len : mns1.length = 1 := by rw [hmns.length_left, hMinTele]; rfl
                  have hn2Len : mns2.length = 1 := by rw [hmns.length_right, hMinTele]; rfl
                  obtain ⟨m1, rfl⟩ : ∃ m, ms1 = [m] := List.length_eq_one_iff.mp hm1Len
                  obtain ⟨m2, rfl⟩ : ∃ m, ms2 = [m] := List.length_eq_one_iff.mp hm2Len
                  obtain ⟨mn1, rfl⟩ : ∃ mn, mns1 = [mn] := List.length_eq_one_iff.mp hn1Len
                  obtain ⟨mn2, rfl⟩ : ∃ mn, mns2 = [mn] := List.length_eq_one_iff.mp hn2Len
                  have hget : fullTele[preTele.length]'hi = majorTy := by
                    dsimp only [fullTele]; simp
                  rw [hget, hpmn1, hpmn2]
                  simp only [List.append_nil, List.reverse_append, List.reverse_singleton,
                    List.cons_append, List.nil_append]
                  rw [hEvalMaj m1 mn1 hpsM.refl_left, hEvalMaj m2 mn2 hpsM.symm.refl_left]
                  exact indFamilyX_eq_and_isSetoid hcl huses hM hwfb hlenInd hok hd0 hpsM
                    (by rw [hit0]; exact hCIdxsRel hpsM))
            exact ⟨hLam.2.1, hLam.2.2⟩

end

end LeanQbe.T.Examples.LeanKernel.Spec.Model
