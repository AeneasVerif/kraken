/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargePass5Tr
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Final Close — Pure Layer-1 `TrExprS` Assembly for `VInductDecl.minorTele[j]`
(`SingleFile/UnivV2IndObsFinalCloseBuildMinorTr`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new open
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`v2Obs_liftN_foralls`:** pushes `VExpr.liftN d c` across `VExpr.foralls xs body`.
2. **`v2Obs_ihBase_tr_real`:** proves exact `TrExprS` for one recursive-field IH type
   `v2ObsMkPiReal xsFids dXs (.app (v2Obs_lkMkAppN (.fvar mCFid) recIdxEs) (v2Obs_lkMkAppN
   (.fvar bFid_r) (xsFids.map .fvar)))` against `((vd.ihBase F r recArgs 0 recIdxs).liftN t 0).liftN
   j (F + t)`!
3. **`v2Obs_minorTele_tr_real`:** proves exact `TrExprS` for the full minor-premise type
   `v2ObsMkPiReal bFids dBu (v2ObsMkPiReal vFids dVv cAppE)` against `vd.minorTele[j]'hjm`!
-/

set_option autoImplicit false

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "LeanQbe.T.Arm64" || s.startsWith "Kraken.AArch64" ||
    s.startsWith "LeanQbe.T.X86" || s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "architecture-specific import leaked into UnivV2IndObsFinalCloseBuildMinorTr: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseBuildMinorTr

open LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel
open Core.Spec Env.Spec Env.InductiveCicBridge Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open UnivV2IndObsBase UnivV2IndObsStage3Base UnivV2IndObsDischargeL1
open UnivV2IndObsDischargePass5Tr

private theorem bmt_foralls_append (xs ys : List VExpr) (body : VExpr) :
    VExpr.foralls (xs ++ ys) body = VExpr.foralls xs (VExpr.foralls ys body) := by
  induction xs with
  | nil => rfl
  | cons _ _ _ => simp [VExpr.foralls]

private theorem bmt_liftN_apps (fn : VExpr) (args : List VExpr) (d c : Nat) :
    (VExpr.apps fn args).liftN d c =
      VExpr.apps (fn.liftN d c) (args.map (fun e => e.liftN d c)) := by
  induction args generalizing fn with
  | nil => rfl
  | cons a rest ih =>
    simp only [VExpr.apps, List.foldl_cons, List.map_cons]
    have h1 := ih (.app fn a)
    simpa only [VExpr.apps, VExpr.liftN] using h1

private theorem bmt_bvars_getElem (n off k : Nat) (hk : k < n) :
    (VExpr.bvars n off)[k]'(by rw [VExpr.bvars_length]; exact hk) =
      .bvar (off + (n - 1 - k)) := by
  induction n generalizing off k with
  | zero => cases hk
  | succ n ih =>
    cases k with
    | zero => simp [VExpr.bvars]
    | succ k' =>
      simp only [VExpr.bvars, List.getElem_cons_succ, ih off k' (Nat.lt_of_succ_lt_succ hk)]
      congr 1; omega

private theorem bmt_bvars_liftN_ge (n off d c : Nat) (hge : c ≤ off) :
    (VExpr.bvars n off).map (fun e => e.liftN d c) = VExpr.bvars n (off + d) := by
  apply List.ext_getElem (by simp [VExpr.bvars_length])
  intro k hk1 hk2
  have hk : k < n := by simp [VExpr.bvars_length] at hk2; exact hk2
  simp only [List.getElem_map, bmt_bvars_getElem n off k hk, bmt_bvars_getElem n (off + d) k hk,
    VExpr.liftN]
  rw [ite_eq_left (by omega)]
  congr 1; omega

private theorem bmt_bvars_liftN_lt (n off d c : Nat) (hlt : off + n ≤ c) :
    (VExpr.bvars n off).map (fun e => e.liftN d c) = VExpr.bvars n off := by
  apply List.ext_getElem (by simp [VExpr.bvars_length])
  intro k hk1 hk2
  have hk : k < n := by simp [VExpr.bvars_length] at hk2; exact hk2
  simp only [List.getElem_map, bmt_bvars_getElem n off k hk, VExpr.liftN]
  rw [ite_eq_right (by omega)]

private theorem bmt_indLvlsInRec_tr {lps lpsRec : List LkName}
    {lkIt : LkInductiveType} {params indices : List VExpr} {resLvl : VLevel}
    {vCtors : List VInductCtor} {isKB hasLEB : Bool}
    (hNd : lps.Nodup)
    (hElim : (hasLEB = false ∧ lpsRec = lps) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps)) :
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
    let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
    lkLevelsToVLevels lpsRec (lps.map LkLevel.param) = some vd.indLvlsInRec := by
  dsimp only
  rcases hElim with ⟨hF, hLpsEq⟩ | ⟨hT, uNm, hnin, hLpsEq⟩
  · rw [hLpsEq]
    have hEq : (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
        resLvl hasLEB isKB).indLvlsInRec = VLevel.params lps.length := by
      simp [VInductDecl.indLvlsInRec, v2Obs_singleVd, hF]
    rw [hEq]; exact v2Obs_lkLevelsToVLevels_params hNd
  · rw [hLpsEq]
    have hEq : (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
        resLvl hasLEB isKB).indLvlsInRec = (VLevel.params lps.length).map (VLevel.shift 1) := by
      simp [VInductDecl.indLvlsInRec, v2Obs_singleVd, hT]
    rw [hEq]
    have hBase := v2Obs_lkLevelsToVLevels_params hNd
    have hLift : ∀ (xs : List LkLevel) (ys : List VLevel),
        lkLevelsToVLevels lps xs = some ys →
        lkLevelsToVLevels (uNm :: lps) xs = some (ys.map (VLevel.shift 1)) := by
      intro xs; induction xs with
      | nil => intro ys h; cases h; rfl
      | cons x rest ih =>
        intro ys h; simp only [lkLevelsToVLevels] at h ⊢
        cases hx : lkLevelToVLevel lps x with
        | none => rw [hx] at h; cases h
        | some y0 =>
          rw [hx] at h; cases hr : lkLevelsToVLevels lps rest with
          | none => rw [hr] at h; cases h
          | some ys0 =>
            rw [hr] at h; cases h
            have h1 : lkLevelToVLevel (uNm :: lps) x = some (y0.shift 1) := by
              clear hBase ih hr; induction x generalizing y0 with
              | zero => cases hx; rfl
              | mvar _ => cases hx
              | succ a iha =>
                simp only [lkLevelToVLevel] at hx ⊢
                cases ha : lkLevelToVLevel lps a with
                | none => rw [ha] at hx; cases hx
                | some va => rw [ha] at hx; cases hx; rw [iha va ha]; rfl
              | max a b iha ihb | imax a b iha ihb =>
                simp only [lkLevelToVLevel] at hx ⊢
                cases ha : lkLevelToVLevel lps a with
                | none => rw [ha] at hx; cases hx
                | some va =>
                  rw [ha] at hx; cases hb : lkLevelToVLevel lps b with
                  | none => rw [hb] at hx; cases hx
                  | some vb => rw [hb] at hx; cases hx; rw [iha va ha, ihb vb hb]; rfl
              | param nm =>
                simp only [lkLevelToVLevel, lkLookupParamIdx] at hx ⊢
                have hne : (uNm == nm) = false := by
                  rw [beq_eq_false_iff_ne]; intro heq; subst heq
                  have hIn : ∀ (ls : List LkName) {i : Nat},
                      lkLookupParamIdx ls uNm = some i → uNm ∈ ls := by
                    intro ls; induction ls with
                    | nil => intro _ hc; cases hc
                    | cons z zs ihz =>
                      intro i hc; simp only [lkLookupParamIdx] at hc
                      by_cases hzu : (z == uNm) = true
                      · rw [eq_of_beq hzu]; exact List.mem_cons_self
                      · simp only [hzu, Bool.false_eq_true, ↓reduceIte] at hc
                        cases hzs : lkLookupParamIdx zs uNm with
                        | none => rw [hzs] at hc; cases hc
                        | some j => exact List.mem_cons_of_mem _ (ihz hzs)
                  cases hl : lkLookupParamIdx lps uNm with
                  | none => rw [hl] at hx; cases hx
                  | some idx => exact hnin (hIn lps hl)
                rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
                cases hl : lkLookupParamIdx lps nm with
                | none => rw [hl] at hx; cases hx
                | some idx => rw [hl] at hx; cases hx; rfl
            rw [h1, ih ys0 hr]; rfl
    exact hLift _ _ hBase

public section

/-- Pushing `VExpr.liftN d c` across `VExpr.foralls xs body`. -/
theorem v2Obs_liftN_foralls (xs : List VExpr) (body : VExpr) (d c : Nat) :
    (VExpr.foralls xs body).liftN d c =
      VExpr.foralls (xs.mapIdx (fun i x => x.liftN d (c + i))) (body.liftN d (c + xs.length)) := by
  induction xs generalizing c with
  | nil => simp [VExpr.foralls]
  | cons x rest ih =>
    simp only [VExpr.foralls, List.foldr_cons, VExpr.liftN, List.mapIdx_cons, Nat.add_zero,
      List.length_cons]
    have h1 := ih (c + 1)
    simp only [VExpr.foralls] at h1
    rw [h1]
    have hMap : rest.mapIdx (fun i y => y.liftN d (c + 1 + i)) =
        rest.mapIdx (fun i y => y.liftN d (c + (i + 1))) := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp only [List.getElem_mapIdx]; congr 1; omega
    have hEnd : c + 1 + rest.length = c + (rest.length + 1) := by omega
    rw [hMap, hEnd]

/-- **Pure Layer-1 IH-Base `TrExprS` Assembly (`v2Obs_ihBase_tr_real`):**
proves that `vi_ty = v2ObsMkPiReal xsFids dXs (.app (v2Obs_lkMkAppN (.fvar mCFid) recIdxEs)
(v2Obs_lkMkAppN (.fvar (bFids[r])) (xsFids.map .fvar)))` translates directly to
`((vd.ihBase F r recArgs 0 recIdxs).liftN t 0).liftN j (F + t)` in `Δ_vt`! -/
theorem v2Obs_ihBase_tr_real
    {env : Spec.VEnv} {lkenv4 : LkEnv} {lps lpsRec : List LkName}
    {lkIt : LkInductiveType} {params indices : List VExpr} {resLvl : VLevel}
    {vCtors : List VInductCtor} {isKB hasLEB : Bool}
    {parFids minFids bFids vFids xsFids : List LkName} {mCFid : LkName}
    {xsDomEs recIdxEs : List LkExpr} {dXs : List (LkName × LkExpr × LkBinderInfo)}
    {recArgs recIdxs : List VExpr} {F r t j : Nat}
    (vC : VInductCtor)
    (hrLt : r < F) (hF : F = vC.fields.length) (hMinLen : minFids.length = j)
    (hParLen : parFids.length = params.length) (hBFidsL : bFids.length = F)
    (hVFidsL : vFids.length = t) (hXsLen : xsFids.length = recArgs.length)
    (hXsDomL : xsDomEs.length = recArgs.length) (hRecIdxL : recIdxEs.length = recIdxs.length)
    (hAllNd : (parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids ++ xsFids).Nodup)
    (hDXs : dXs.length = recArgs.length ∧
      ∀ k (hk1 : k < dXs.length) (hk2 : k < xsDomEs.length), (dXs[k]'hk1).2.1 = xsDomEs[k]'hk2)
    (hXsDomTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
        (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
      let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
      let ihsL := (vd.recFieldsOf vC).take t |>.mapIdx (fun u entry =>
        ((vd.ihBase F entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN u 0).liftN j (F + u))
      let Δvt := v2ObsPushLams (v2ObsPushLams Δcur bFids shiftedFieldsL) vFids ihsL
      let xsVs := recArgs.mapIdx (fun a dom =>
        ((((vd.shiftRec dom).liftN 1 (r + a)).liftN (F - r) a).liftN t a).liftN j (F + t + a))
      ∀ a (_h1 : a < xsFids.length) (h2 : a < xsDomEs.length) (h3 : a < xsVs.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams Δvt (xsFids.take a) (xsVs.take a)) (xsDomEs[a]'h2) (xsVs[a]'h3))
    (hRecIdxTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
        (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
      let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
      let ihsL := (vd.recFieldsOf vC).take t |>.mapIdx (fun u entry =>
        ((vd.ihBase F entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN u 0).liftN j (F + u))
      let Δvt := v2ObsPushLams (v2ObsPushLams Δcur bFids shiftedFieldsL) vFids ihsL
      let xsVs := recArgs.mapIdx (fun a dom =>
        ((((vd.shiftRec dom).liftN 1 (r + a)).liftN (F - r) a).liftN t a).liftN j (F + t + a))
      let Δxs := v2ObsPushLams Δvt xsFids xsVs
      ∀ q (h1 : q < recIdxEs.length) (h2 : q < recIdxs.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec Δxs (recIdxEs[q]'h1)
          (((((vd.shiftRec (recIdxs[q]'h2)).liftN 1 (r + recArgs.length)).liftN (F - r)
            recArgs.length).liftN t recArgs.length).liftN j (F + t + recArgs.length)))
    (hTakeMin : j ≤ (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      resLvl hasLEB isKB).minorTele.length)
    (hTakeRec : t ≤ ((v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      resLvl hasLEB isKB).recFieldsOf vC).length) :
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
    let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
    let paramsRec := params.map vd.shiftRec
    let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
      (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
    let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
    let ihsL := (vd.recFieldsOf vC).take t |>.mapIdx (fun u entry =>
      ((vd.ihBase F entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN u 0).liftN j (F + u))
    let Δvt := v2ObsPushLams (v2ObsPushLams Δcur bFids shiftedFieldsL) vFids ihsL
    let uc2E := LkExpr.app (v2Obs_lkMkAppN (.fvar mCFid) recIdxEs)
      (v2Obs_lkMkAppN (.fvar (bFids[r]'(by omega))) (xsFids.map LkExpr.fvar))
    TrExprS (vd.addIndTypes env) lkenv4 lpsRec Δvt (v2ObsMkPiReal xsFids dXs uc2E)
      (((vd.ihBase F r recArgs 0 recIdxs).liftN t 0).liftN j (F + t)) := by
  dsimp only
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  let envInd := vd.addIndTypes env
  let paramsRec := params.map vd.shiftRec
  let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
    (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
  let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
  let ihsL := (vd.recFieldsOf vC).take t |>.mapIdx (fun u entry =>
    ((vd.ihBase F entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN u 0).liftN j (F + u))
  let Δvt := v2ObsPushLams (v2ObsPushLams Δcur bFids shiftedFieldsL) vFids ihsL
  let xsVs := recArgs.mapIdx (fun a dom =>
    ((((vd.shiftRec dom).liftN 1 (r + a)).liftN (F - r) a).liftN t a).liftN j (F + t + a))
  let Δxs := v2ObsPushLams Δvt xsFids xsVs
  let allFids := parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids ++ xsFids
  let allVs := paramsRec ++ [vd.motiveBase vIt] ++ vd.minorTele.take j ++ shiftedFieldsL ++ ihsL ++
    xsVs
  have hParL : parFids.length = paramsRec.length := by simp [paramsRec, hParLen]
  have hMinL : minFids.length = (vd.minorTele.take j).length := by
    rw [List.length_take_of_le hTakeMin]; exact hMinLen
  have hShFL : bFids.length = shiftedFieldsL.length := by simp [shiftedFieldsL, hBFidsL, hF]
  have hIhL : vFids.length = ihsL.length := by
    dsimp only [ihsL]; rw [List.length_mapIdx, List.length_take_of_le hTakeRec]; exact hVFidsL
  have hXsVL : xsFids.length = xsVs.length := by simp [xsVs, hXsLen]
  have hΔxsEq : Δxs = v2ObsPushLams .empty allFids allVs := by
    have h1 : (v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid) (vd.motiveBase vIt) =
        v2ObsPushLams .empty (parFids ++ [mCFid]) (paramsRec ++ [vd.motiveBase vIt]) := by
      rw [v2ObsPushLams_append _ hParL]; rfl
    have h2 : Δcur = v2ObsPushLams .empty (parFids ++ [mCFid] ++ minFids)
        (paramsRec ++ [vd.motiveBase vIt] ++ vd.minorTele.take j) := by
      have hL : (parFids ++ [mCFid]).length = (paramsRec ++ [vd.motiveBase vIt]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      dsimp only [Δcur]; rw [h1, v2ObsPushLams_append _ hL]
    have h3 : v2ObsPushLams Δcur bFids shiftedFieldsL =
        v2ObsPushLams .empty (parFids ++ [mCFid] ++ minFids ++ bFids)
          (paramsRec ++ [vd.motiveBase vIt] ++ vd.minorTele.take j ++ shiftedFieldsL) := by
      have hL : (parFids ++ [mCFid] ++ minFids).length =
          (paramsRec ++ [vd.motiveBase vIt] ++ vd.minorTele.take j).length := by
        simp only [List.length_append, List.length_singleton]; omega
      rw [h2, v2ObsPushLams_append _ hL]
    have h4 : Δvt = v2ObsPushLams .empty (parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids)
        (paramsRec ++ [vd.motiveBase vIt] ++ vd.minorTele.take j ++ shiftedFieldsL ++ ihsL) := by
      have hL : (parFids ++ [mCFid] ++ minFids ++ bFids).length =
          (paramsRec ++ [vd.motiveBase vIt] ++ vd.minorTele.take j ++ shiftedFieldsL).length := by
        simp only [List.length_append, List.length_singleton]; omega
      dsimp only [Δvt]; rw [h3, v2ObsPushLams_append _ hL]
    have hL : (parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids).length =
        (paramsRec ++ [vd.motiveBase vIt] ++ vd.minorTele.take j ++
          shiftedFieldsL ++ ihsL).length :=
      by simp only [List.length_append, List.length_singleton]; omega
    dsimp only [Δxs, allFids, allVs]
    rw [h4, v2ObsPushLams_append _ hL]
  have hAllLen : allFids.length = allVs.length := by
    simp only [allFids, allVs, List.length_append, List.length_singleton]; omega
  have hAllFidsLen : allFids.length = params.length + 1 + j + F + t + recArgs.length := by
    simp only [allFids, List.length_append, List.length_singleton, hParLen, hMinLen, hBFidsL,
      hVFidsL, hXsLen]
  -- `mCFid` lookup in `Δxs`:
  have hMcIdx : params.length < allFids.length := by omega
  have hMcAt : allFids[params.length]'hMcIdx = mCFid := by
    simp only [allFids, List.append_assoc]
    rw [List.getElem_append_right (by omega)]
    simp [hParLen]
  have hMcTr : TrExprS envInd lkenv4 lpsRec Δxs (.fvar mCFid)
      (.bvar (recArgs.length + F + t + j)) := by
    rw [hΔxsEq, ← hMcAt]
    have hLu := v2ObsPushLams_lookupFVar_in (Δ := .empty) hAllLen hAllNd hMcIdx
    have hIdxEq : allFids.length - 1 - params.length = recArgs.length + F + t + j := by omega
    rw [hIdxEq] at hLu
    exact .fvar hLu
  -- `bFids[r]` lookup in `Δxs`:
  have hBrIdx : params.length + 1 + j + r < allFids.length := by omega
  have hBrAt : allFids[params.length + 1 + j + r]'hBrIdx = bFids[r]'(by omega) := by
    have hEq1 : allFids = (parFids ++ [mCFid] ++ minFids) ++ (bFids ++ (vFids ++ xsFids)) := by
      simp [allFids, List.append_assoc]
    have hL1 : (parFids ++ [mCFid] ++ minFids).length = params.length + 1 + j := by
      simp only [List.length_append, List.length_singleton, hParLen, hMinLen]
    simp only [hEq1]
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
    congr 1; omega
  have hBrTr : TrExprS envInd lkenv4 lpsRec Δxs (.fvar (bFids[r]'(by omega)))
      (.bvar (recArgs.length + t + (F - 1 - r))) := by
    rw [hΔxsEq, ← hBrAt]
    have hLu := v2ObsPushLams_lookupFVar_in (Δ := .empty) hAllLen hAllNd hBrIdx
    have hIdxEq : allFids.length - 1 - (params.length + 1 + j + r) =
        recArgs.length + t + (F - 1 - r) := by omega
    rw [hIdxEq] at hLu
    exact .fvar hLu
  -- `xsFids` lookup in `Δxs`:
  have hXsTr : ∀ a (ha1 : a < (xsFids.map LkExpr.fvar).length)
      (ha2 : a < (VExpr.bvars recArgs.length 0).length),
      TrExprS envInd lkenv4 lpsRec Δxs ((xsFids.map LkExpr.fvar)[a]'ha1)
        ((VExpr.bvars recArgs.length 0)[a]'ha2) := by
    intro a ha1 ha2
    have ha : a < recArgs.length := by simp [VExpr.bvars_length] at ha2; exact ha2
    rw [List.getElem_map, bmt_bvars_getElem recArgs.length 0 a ha, Nat.zero_add]
    have hIdx : params.length + 1 + j + F + t + a < allFids.length := by omega
    have hAt : allFids[params.length + 1 + j + F + t + a]'hIdx = xsFids[a]'(by omega) := by
      have hL1 : (parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids).length =
          params.length + 1 + j + F + t := by
        simp only [List.length_append, List.length_singleton, hParLen, hMinLen, hBFidsL, hVFidsL]
      dsimp only [allFids]
      rw [List.getElem_append_right (by omega)]
      congr 1; omega
    rw [hΔxsEq, ← hAt]
    have hLu := v2ObsPushLams_lookupFVar_in (Δ := .empty) hAllLen hAllNd hIdx
    have hIdxEq : allFids.length - 1 - (params.length + 1 + j + F + t + a) =
        recArgs.length - 1 - a := by omega
    rw [hIdxEq] at hLu
    exact .fvar hLu
  -- Assemble `uc2E` translation:
  let shiftedIdxsL := recIdxs.map (fun idx =>
    ((((vd.shiftRec idx).liftN 1 (r + recArgs.length)).liftN (F - r) recArgs.length).liftN t
      recArgs.length).liftN j (F + t + recArgs.length))
  have hUc0Tr : TrExprS envInd lkenv4 lpsRec Δxs (v2Obs_lkMkAppN (.fvar mCFid) recIdxEs)
      (VExpr.apps (.bvar (recArgs.length + F + t + j)) shiftedIdxsL) :=
    v2Obs_trExprS_apps (by simp [shiftedIdxsL, hRecIdxL]) hMcTr fun q h1 h2 => by
      simp only [shiftedIdxsL, List.getElem_map]
      exact hRecIdxTr q h1 (by simp [shiftedIdxsL] at h2; exact h2)
  have hUaTr : TrExprS envInd lkenv4 lpsRec Δxs
      (v2Obs_lkMkAppN (.fvar (bFids[r]'(by omega))) (xsFids.map LkExpr.fvar))
      (VExpr.apps (.bvar (recArgs.length + t + (F - 1 - r))) (VExpr.bvars recArgs.length 0)) :=
    v2Obs_trExprS_apps (by simp [VExpr.bvars_length, hXsLen]) hBrTr hXsTr
  have hUc2Tr : TrExprS envInd lkenv4 lpsRec Δxs
      (.app (v2Obs_lkMkAppN (.fvar mCFid) recIdxEs)
        (v2Obs_lkMkAppN (.fvar (bFids[r]'(by omega))) (xsFids.map LkExpr.fvar)))
      (VExpr.apps (.bvar (recArgs.length + F + t + j))
        (shiftedIdxsL ++ [VExpr.apps (.bvar (recArgs.length + t + (F - 1 - r)))
          (VExpr.bvars recArgs.length 0)])) := by
    have hAppEq : VExpr.apps (.bvar (recArgs.length + F + t + j))
        (shiftedIdxsL ++ [VExpr.apps (.bvar (recArgs.length + t + (F - 1 - r)))
          (VExpr.bvars recArgs.length 0)]) =
        .app (VExpr.apps (.bvar (recArgs.length + F + t + j)) shiftedIdxsL)
          (VExpr.apps (.bvar (recArgs.length + t + (F - 1 - r)))
            (VExpr.bvars recArgs.length 0)) := by
      rw [VExpr.apps_append]; rfl
    rw [hAppEq]; exact .app hUc0Tr hUaTr
  -- Wrap `xsFids` via `v2Obs_trExprS_mkPiReal`:
  have hPi := v2Obs_trExprS_mkPiReal (Δ0 := Δvt) (fids := xsFids) (decls := dXs) (domVs := xsVs)
    (by omega) (by simp [xsVs, hXsLen])
    (fun a ha1 ha2 ha3 => by rw [hDXs.2 a ha2 (by omega)]; exact hXsDomTr a ha1 (by omega) ha3)
    hUc2Tr
  -- Show the resulting `VExpr` equals `((vd.ihBase F r recArgs 0 recIdxs).liftN t 0).liftN j`:
  have hTargetEq : VExpr.foralls xsVs
      (VExpr.apps (.bvar (recArgs.length + F + t + j))
        (shiftedIdxsL ++ [VExpr.apps (.bvar (recArgs.length + t + (F - 1 - r)))
          (VExpr.bvars recArgs.length 0)])) =
      ((vd.ihBase F r recArgs 0 recIdxs).liftN t 0).liftN j (F + t) := by
    unfold VInductDecl.ihBase
    have hM1 : vd.types.length = 1 := rfl
    simp only [hM1, Nat.sub_self, Nat.add_zero]
    rw [v2Obs_liftN_foralls, v2Obs_liftN_foralls]
    congr 1
    · apply List.ext_getElem (by simp [xsVs])
      intro a ha1 ha2
      simp only [xsVs, List.getElem_mapIdx, Nat.zero_add]
    · simp only [List.length_mapIdx]
      rw [bmt_liftN_apps, bmt_liftN_apps, List.map_append, List.map_append,
        List.map_singleton, List.map_singleton]
      have hMot : ((VExpr.bvar (recArgs.length + F)).liftN t (0 + recArgs.length)).liftN j
          (F + t + recArgs.length) = .bvar (recArgs.length + F + t + j) := by
        simp only [VExpr.liftN]
        rw [ite_eq_left (by omega)]
        simp only [VExpr.liftN]
        rw [ite_eq_left (by omega)]
      have hIdxs : ((recIdxs.map (fun idx =>
          ((vd.shiftRec idx).liftN 1 (r + recArgs.length)).liftN (F - r) recArgs.length)).map
          (fun e => e.liftN t (0 + recArgs.length))).map
          (fun e => e.liftN j (F + t + recArgs.length)) = shiftedIdxsL := by
        simp only [shiftedIdxsL, List.map_map, Function.comp_def, Nat.zero_add]
      have hFld : ((VExpr.apps (.bvar (recArgs.length + (F - 1 - r)))
          (VExpr.bvars recArgs.length 0)).liftN t (0 + recArgs.length)).liftN j
          (F + t + recArgs.length) =
          VExpr.apps (.bvar (recArgs.length + t + (F - 1 - r))) (VExpr.bvars recArgs.length 0) := by
        rw [bmt_liftN_apps, bmt_liftN_apps,
          bmt_bvars_liftN_lt recArgs.length 0 t (0 + recArgs.length) (by omega),
          bmt_bvars_liftN_lt recArgs.length 0 j (F + t + recArgs.length) (by omega)]
        congr 1
        simp only [VExpr.liftN]
        rw [ite_eq_left (by omega)]
        simp only [VExpr.liftN]
        rw [ite_eq_right (by omega)]
        congr 1; omega
      rw [hMot, hIdxs, hFld]
  exact hTargetEq ▸ hPi

/-- **Pure Layer-1 Minor-Tele `TrExprS` Assembly (`v2Obs_minorTele_tr_real`):**
proves that `v2ObsMkPiReal bFids dBu (v2ObsMkPiReal vFids dVv cAppE)` translates directly to
`vd.minorTele[j]'hjm` in `Δcur`! -/
theorem v2Obs_minorTele_tr_real
    {env : Spec.VEnv} {lkenv4 : LkEnv} {lps lpsRec : List LkName}
    {lkIt : LkInductiveType} {params indices : List VExpr} {resLvl : VLevel}
    {vCtors : List VInductCtor} {isKB hasLEB : Bool}
    {parFids minFids bFids vFids : List LkName} {mCFid : LkName}
    {bDomEs vDomEs idxEs : List LkExpr}
    {dBu dVv : List (LkName × LkExpr × LkBinderInfo)}
    {c0 : LkConstructor} {vC : VInductCtor} {j : Nat}
    (hjm : j < (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      resLvl hasLEB isKB).minorTele.length)
    (hVCGet : vCtors[j]? = some vC)
    (hCnm : lkNameToVName c0.name = vC.name)
    (hNd : lps.Nodup)
    (hElim : (hasLEB = false ∧ lpsRec = lps) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps))
    (hParLen : parFids.length = params.length) (hMinLen : minFids.length = j)
    (hBFidsL : bFids.length = vC.fields.length) (hBDomL : bDomEs.length = vC.fields.length)
    (hVFidsL : vFids.length = ((v2Obs_singleVd lps.length params
      ⟨lkNameToVName lkIt.name, indices, vCtors⟩ resLvl hasLEB isKB).recFieldsOf vC).length)
    (hVDomL : vDomEs.length = ((v2Obs_singleVd lps.length params
      ⟨lkNameToVName lkIt.name, indices, vCtors⟩ resLvl hasLEB isKB).recFieldsOf vC).length)
    (hIdxLen : idxEs.length = vC.indices.length)
    (hAllNd : (parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids).Nodup)
    (hDBu : dBu.length = vC.fields.length ∧
      ∀ k (hk1 : k < dBu.length) (hk2 : k < bDomEs.length), (dBu[k]'hk1).2.1 = bDomEs[k]'hk2)
    (hDVv : dVv.length = ((v2Obs_singleVd lps.length params
      ⟨lkNameToVName lkIt.name, indices, vCtors⟩ resLvl hasLEB isKB).recFieldsOf vC).length ∧
      ∀ k (hk1 : k < dVv.length) (hk2 : k < vDomEs.length), (dVv[k]'hk1).2.1 = vDomEs[k]'hk2)
    (hBDomTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
        (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
      let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
      ∀ k (_h1 : k < bFids.length) (h2 : k < bDomEs.length) (h3 : k < shiftedFieldsL.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams Δcur (bFids.take k) (shiftedFieldsL.take k))
          (bDomEs[k]'h2) (shiftedFieldsL[k]'h3))
    (hVDomTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
        (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
      let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
      let ihsL := (vd.recFieldsOf vC).mapIdx (fun t entry =>
        ((vd.ihBase vC.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN t 0).liftN
          j (vC.fields.length + t))
      let Δbu := v2ObsPushLams Δcur bFids shiftedFieldsL
      ∀ t (_h1 : t < vFids.length) (h2 : t < vDomEs.length) (h3 : t < ihsL.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams Δbu (vFids.take t) (ihsL.take t)) (vDomEs[t]'h2) (ihsL[t]'h3))
    (hIdxTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
        (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
      let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
      let ihsL := (vd.recFieldsOf vC).mapIdx (fun t entry =>
        ((vd.ihBase vC.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN t 0).liftN
          j (vC.fields.length + t))
      let Δall := v2ObsPushLams (v2ObsPushLams Δcur bFids shiftedFieldsL) vFids ihsL
      let R := (vd.recFieldsOf vC).length
      ∀ q (h1 : q < idxEs.length) (h2 : q < vC.indices.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec Δall (idxEs[q]'h1)
          ((((vd.shiftRec (vC.indices[q]'h2)).liftN 1 vC.fields.length).liftN R 0).liftN j
            (vC.fields.length + R))) :
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
    let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
    let paramsRec := params.map vd.shiftRec
    let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
      (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
    let cAppE := LkExpr.app (v2Obs_lkMkAppN (.fvar mCFid) idxEs)
      (v2Obs_lkMkAppN (v2Obs_lkMkAppN (.const c0.name (lps.map LkLevel.param))
        (parFids.map LkExpr.fvar)) (bFids.map LkExpr.fvar))
    TrExprS (vd.addIndTypes env) lkenv4 lpsRec Δcur
      (v2ObsMkPiReal bFids dBu (v2ObsMkPiReal vFids dVv cAppE))
      (vd.minorTele[j]'hjm) := by
  dsimp only
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  let envInd := vd.addIndTypes env
  let paramsRec := params.map vd.shiftRec
  let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
    (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
  let F := vC.fields.length
  let R := (vd.recFieldsOf vC).length
  let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
  let ihsL := (vd.recFieldsOf vC).mapIdx (fun t entry =>
    ((vd.ihBase F entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN t 0).liftN j (F + t))
  let Δbu := v2ObsPushLams Δcur bFids shiftedFieldsL
  let Δall := v2ObsPushLams Δbu vFids ihsL
  let allFids := parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids
  let allVs := paramsRec ++ [vd.motiveBase vIt] ++ vd.minorTele.take j ++ shiftedFieldsL ++ ihsL
  have hParL : parFids.length = paramsRec.length := by simp [paramsRec, hParLen]
  have hMinL : minFids.length = (vd.minorTele.take j).length := by
    rw [List.length_take_of_le (Nat.le_of_lt hjm)]; exact hMinLen
  have hShFL : bFids.length = shiftedFieldsL.length := by simp [shiftedFieldsL, hBFidsL]
  have hIhL : vFids.length = ihsL.length := by
    dsimp only [ihsL]; rw [List.length_mapIdx]; exact hVFidsL
  have hΔallEq : Δall = v2ObsPushLams .empty allFids allVs := by
    have h1 : (v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid) (vd.motiveBase vIt) =
        v2ObsPushLams .empty (parFids ++ [mCFid]) (paramsRec ++ [vd.motiveBase vIt]) := by
      rw [v2ObsPushLams_append _ hParL]; rfl
    have h2 : Δcur = v2ObsPushLams .empty (parFids ++ [mCFid] ++ minFids)
        (paramsRec ++ [vd.motiveBase vIt] ++ vd.minorTele.take j) := by
      have hL : (parFids ++ [mCFid]).length = (paramsRec ++ [vd.motiveBase vIt]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      dsimp only [Δcur]; rw [h1, v2ObsPushLams_append _ hL]
    have h3 : Δbu = v2ObsPushLams .empty (parFids ++ [mCFid] ++ minFids ++ bFids)
        (paramsRec ++ [vd.motiveBase vIt] ++ vd.minorTele.take j ++ shiftedFieldsL) := by
      have hL : (parFids ++ [mCFid] ++ minFids).length =
          (paramsRec ++ [vd.motiveBase vIt] ++ vd.minorTele.take j).length := by
        simp only [List.length_append, List.length_singleton]; omega
      dsimp only [Δbu]; rw [h2, v2ObsPushLams_append _ hL]
    have hL : (parFids ++ [mCFid] ++ minFids ++ bFids).length =
        (paramsRec ++ [vd.motiveBase vIt] ++ vd.minorTele.take j ++ shiftedFieldsL).length := by
      simp only [List.length_append, List.length_singleton]; omega
    dsimp only [Δall, allFids, allVs]
    rw [h3, v2ObsPushLams_append _ hL]
  have hAllLen : allFids.length = allVs.length := by
    simp only [allFids, allVs, List.length_append, List.length_singleton]; omega
  have hAllFidsLen : allFids.length = params.length + 1 + j + F + R := by
    simp only [allFids, F, R, vd, vIt, List.length_append, List.length_singleton, hParLen, hMinLen,
      hBFidsL, hVFidsL]
  -- `mCFid` lookup in `Δall`:
  have hMcIdx : params.length < allFids.length := by omega
  have hMcAt : allFids[params.length]'hMcIdx = mCFid := by
    simp only [allFids, List.append_assoc]
    rw [List.getElem_append_right (by omega)]
    simp [hParLen]
  have hMcTr : TrExprS envInd lkenv4 lpsRec Δall (.fvar mCFid) (.bvar (R + F + j)) := by
    rw [hΔallEq, ← hMcAt]
    have hLu := v2ObsPushLams_lookupFVar_in (Δ := .empty) hAllLen hAllNd hMcIdx
    have hIdxEq : allFids.length - 1 - params.length = R + F + j := by omega
    rw [hIdxEq] at hLu; exact .fvar hLu
  -- `c0.name.{levels}` translation in `Δall`:
  have hConstTr : TrExprS envInd lkenv4 lpsRec Δall (.const c0.name (lps.map LkLevel.param))
      (.const vC.name vd.indLvlsInRec) := by
    rw [← hCnm]
    exact .const (bmt_indLvlsInRec_tr hNd hElim)
  -- `parFids` lookup in `Δall`:
  have hParTr : ∀ k (hk1 : k < (parFids.map LkExpr.fvar).length)
      (hk2 : k < (VExpr.bvars params.length (R + F + 1 + j)).length),
      TrExprS envInd lkenv4 lpsRec Δall ((parFids.map LkExpr.fvar)[k]'hk1)
        ((VExpr.bvars params.length (R + F + 1 + j))[k]'hk2) := by
    intro k hk1 hk2
    have hk : k < params.length := by simp [VExpr.bvars_length] at hk2; exact hk2
    rw [List.getElem_map, bmt_bvars_getElem params.length (R + F + 1 + j) k hk]
    have hIdx : k < allFids.length := by omega
    have hAt : allFids[k]'hIdx = parFids[k]'(by omega) := by
      simp only [allFids, List.append_assoc]; rw [List.getElem_append_left (by omega)]
    rw [hΔallEq, ← hAt]
    have hLu := v2ObsPushLams_lookupFVar_in (Δ := .empty) hAllLen hAllNd hIdx
    have hIdxEq : allFids.length - 1 - k = R + F + 1 + j + (params.length - 1 - k) := by omega
    rw [hIdxEq] at hLu; exact .fvar hLu
  -- `bFids` lookup in `Δall`:
  have hBuTr : ∀ k (hk1 : k < (bFids.map LkExpr.fvar).length)
      (hk2 : k < (VExpr.bvars F R).length),
      TrExprS envInd lkenv4 lpsRec Δall ((bFids.map LkExpr.fvar)[k]'hk1)
        ((VExpr.bvars F R)[k]'hk2) := by
    intro k hk1 hk2
    have hk : k < F := by simp [VExpr.bvars_length] at hk2; exact hk2
    rw [List.getElem_map, bmt_bvars_getElem F R k hk]
    have hIdx : params.length + 1 + j + k < allFids.length := by omega
    have hAt : allFids[params.length + 1 + j + k]'hIdx = bFids[k]'(by omega) := by
      have hEq1 : allFids = (parFids ++ [mCFid] ++ minFids) ++ (bFids ++ vFids) := by
        simp [allFids, List.append_assoc]
      have hL1 : (parFids ++ [mCFid] ++ minFids).length = params.length + 1 + j := by
        simp only [List.length_append, List.length_singleton, hParLen, hMinLen]
      simp only [hEq1]
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      congr 1; omega
    rw [hΔallEq, ← hAt]
    have hLu := v2ObsPushLams_lookupFVar_in (Δ := .empty) hAllLen hAllNd hIdx
    have hIdxEq : allFids.length - 1 - (params.length + 1 + j + k) = R + (F - 1 - k) := by omega
    rw [hIdxEq] at hLu; exact .fvar hLu
  -- Assemble `cAppE` translation:
  let shiftedCtorIdxsL := vC.indices.map (fun idx =>
    (((vd.shiftRec idx).liftN 1 F).liftN R 0).liftN j (F + R))
  let ctorAppL := VExpr.apps (.const vC.name vd.indLvlsInRec)
    (VExpr.bvars params.length (R + F + 1 + j) ++ VExpr.bvars F R)
  have hCa0Tr : TrExprS envInd lkenv4 lpsRec Δall (v2Obs_lkMkAppN (.fvar mCFid) idxEs)
      (VExpr.apps (.bvar (R + F + j)) shiftedCtorIdxsL) :=
    v2Obs_trExprS_apps (by simp [shiftedCtorIdxsL, hIdxLen]) hMcTr fun q h1 h2 => by
      simp only [shiftedCtorIdxsL, List.getElem_map]
      exact hIdxTr q h1 (by simp [shiftedCtorIdxsL] at h2; exact h2)
  have hIntroTr : TrExprS envInd lkenv4 lpsRec Δall
      (v2Obs_lkMkAppN (v2Obs_lkMkAppN (.const c0.name (lps.map LkLevel.param))
        (parFids.map LkExpr.fvar)) (bFids.map LkExpr.fvar)) ctorAppL := by
    have h1 := v2Obs_trExprS_apps (by simp [VExpr.bvars_length, hParLen]) hConstTr hParTr
    have h2 := v2Obs_trExprS_apps (by simp [VExpr.bvars_length, hBFidsL, F]) h1 hBuTr
    simpa only [ctorAppL, VExpr.apps_append] using h2
  have hCappTr : TrExprS envInd lkenv4 lpsRec Δall
      (.app (v2Obs_lkMkAppN (.fvar mCFid) idxEs)
        (v2Obs_lkMkAppN (v2Obs_lkMkAppN (.const c0.name (lps.map LkLevel.param))
          (parFids.map LkExpr.fvar)) (bFids.map LkExpr.fvar)))
      (VExpr.apps (.bvar (R + F + j)) (shiftedCtorIdxsL ++ [ctorAppL])) := by
    have hEq : VExpr.apps (.bvar (R + F + j)) (shiftedCtorIdxsL ++ [ctorAppL]) =
        .app (VExpr.apps (.bvar (R + F + j)) shiftedCtorIdxsL) ctorAppL := by
      rw [VExpr.apps_append]; rfl
    rw [hEq]; exact .app hCa0Tr hIntroTr
  -- Wrap `vFids` and `bFids` via `v2Obs_trExprS_mkPiReal`:
  have hMt1 := v2Obs_trExprS_mkPiReal (Δ0 := Δbu) (fids := vFids) (decls := dVv) (domVs := ihsL)
    (by omega) (by simp only [ihsL, List.length_mapIdx]; omega)
    (fun t ht1 ht2 ht3 => by rw [hDVv.2 t ht2 (by omega)]; exact hVDomTr t ht1 (by omega) ht3)
    hCappTr
  have hMinor := v2Obs_trExprS_mkPiReal (Δ0 := Δcur) (fids := bFids) (decls := dBu)
    (domVs := shiftedFieldsL) (by omega) (by simp only [shiftedFieldsL, List.length_mapIdx]; omega)
    (fun k hk1 hk2 hk3 => by rw [hDBu.2 k hk2 (by omega)]; exact hBDomTr k hk1 (by omega) hk3)
    hMt1
  -- Show the resulting `VExpr` equals `vd.minorTele[j]'hjm`:
  have hAllAt : vd.allCtors[j]'(by simp [VInductDecl.minorTele] at hjm; exact hjm) = (0, vC) := by
    have hAC : vd.allCtors = vCtors.map (fun c => (0, c)) := by
      simp [VInductDecl.allCtors, VInductDecl.allCtors.go, vd, v2Obs_singleVd, vIt]
    have hjc : j < vCtors.length := by
      have h1 : j < vd.allCtors.length := by simpa [VInductDecl.minorTele] using hjm
      simpa [hAC] using h1
    have hvc : vCtors[j]'hjc = vC := by
      rw [List.getElem?_eq_getElem hjc] at hVCGet; cases hVCGet; rfl
    simp [hAC, hvc]
  have hMinEq : vd.minorTele[j]'hjm = (vd.minorBase 0 vC).liftN j 0 := by
    simp only [VInductDecl.minorTele, List.getElem_mapIdx, hAllAt]
  have hTargetEq : VExpr.foralls shiftedFieldsL (VExpr.foralls ihsL
      (VExpr.apps (.bvar (R + F + j)) (shiftedCtorIdxsL ++ [ctorAppL]))) =
      (vd.minorBase 0 vC).liftN j 0 := by
    unfold VInductDecl.minorBase
    have hM1 : vd.types.length = 1 := rfl
    have hP : vd.numParams = params.length := rfl
    simp only [hM1, hP, Nat.sub_self, Nat.add_zero]
    rw [bmt_foralls_append, v2Obs_liftN_foralls, v2Obs_liftN_foralls]
    have hShF : (vC.fields.mapIdx (fun i fi => (vd.shiftRec fi).liftN 1 i)).mapIdx
        (fun i x => x.liftN j (0 + i)) = shiftedFieldsL := by
      apply List.ext_getElem (by simp [shiftedFieldsL])
      intro k hk1 hk2; simp only [shiftedFieldsL, List.getElem_mapIdx, Nat.zero_add]
    have hIhEq : ((vd.recFieldsOf vC).mapIdx (fun t entry =>
        (vd.ihBase F entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN t 0)).mapIdx
        (fun t x => x.liftN j (0 + F + t)) = ihsL := by
      apply List.ext_getElem (by simp [ihsL])
      intro t ht1 ht2; simp only [ihsL, List.getElem_mapIdx, Nat.zero_add]
    have hMot : (VExpr.bvar (R + F)).liftN j (0 + F + R) = .bvar (R + F + j) := by
      simp only [VExpr.liftN]; rw [ite_eq_left (by omega)]
    have hIdxs : (vC.indices.map (fun idx =>
        ((vd.shiftRec idx).liftN 1 F).liftN R 0)).map (fun e => e.liftN j (0 + F + R)) =
        shiftedCtorIdxsL := by
      simp only [shiftedCtorIdxsL, List.map_map, Function.comp_def, Nat.zero_add]
    have hCtor : (VExpr.apps (.const vC.name vd.indLvlsInRec)
        (VExpr.bvars params.length (R + F + 1) ++ VExpr.bvars F R)).liftN j (0 + F + R) =
        ctorAppL := by
      rw [bmt_liftN_apps, List.map_append,
        bmt_bvars_liftN_ge params.length (R + F + 1) j (0 + F + R) (by omega),
        bmt_bvars_liftN_lt F R j (0 + F + R) (by omega)]
      rfl
    simp only [List.length_mapIdx]
    rw [bmt_liftN_apps, List.map_append, List.map_singleton, hShF, hIhEq, hMot, hIdxs, hCtor]
  rw [hMinEq, ← hTargetEq]
  exact hMinor

end

#assert_std3 v2Obs_liftN_foralls
#assert_std3 v2Obs_ihBase_tr_real
#assert_std3 v2Obs_minorTele_tr_real

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseBuildMinorTr
