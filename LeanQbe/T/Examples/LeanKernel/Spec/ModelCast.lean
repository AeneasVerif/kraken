/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.ModelCastInd
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Cast- & Projection-Closed Model Existence (`LeanKernel/Spec/ModelCast`)

Master model-existence theorems extending `ModelEnv.wfStd3B_model_exists` with the two extra
semantic invariants required by `TcEnvMetaSound.IsDefEqCastB.sound` (`0` `sorry`,
`0` custom axioms, `<= std3`, `0` ISA imports, `0` edits to `ModelInd*`):
1. `oneCtorProjSem_addInduct`: semantic projection-extraction and discreteness contract
   `OneCtorProjSem` for every 1-type, 1-constructor inductive non-recursive field
   (`DeclOneCtorField`), preserved across all inductive declarations,
2. `wfStd3BOneCtor_model_exists`: for ANY `SemHierarchy InBound` and ANY
   `WFStd3BOneCtor InBound bud env oc`, there exists `M : ConstInterp H` satisfying
   `EnvModel`, `DefEqSubtermOk`, `HasAllStdHooks`, `DefEqSemHasType`, AND `OneCtorProjSem`,
3. `wfStd3B_model_exists_cast` and `wfStd3StdHooksOneCtor_model_exists`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.ModelCast

open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastInd

-- Architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Spec.ModelCast leaked arch imports: {arch.toList}"

public section

/-! ## 1. `OneCtorProjSem` Helpers -/

private theorem evalExpr_bvar_unused {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) :
    ∀ (e : VExpr) (pre post : List H.Val) (x y : H.Val),
      e.hasBVar pre.length = false →
      evalExpr H M v (pre ++ x :: post) e = evalExpr H M v (pre ++ y :: post) e
  | .bvar i, pre, post, x, y, h => by
    simp only [VExpr.hasBVar, beq_eq_false_iff_ne] at h
    simp only [evalExpr, List.getD]
    by_cases hlt : i < pre.length
    · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
    · have hgt : pre.length < i := by omega
      have hge : pre.length ≤ i := Nat.le_of_lt hgt
      rw [List.getElem?_append_right hge, List.getElem?_append_right hge]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show i - pre.length ≠ 0 by omega)
      rw [hk, List.getElem?_cons_succ, List.getElem?_cons_succ]
  | .sort _, _, _, _, _, _ => rfl
  | .const _ _, _, _, _, _, _ => rfl
  | .app f a, pre, post, x, y, h => by
    simp only [VExpr.hasBVar, Bool.or_eq_false_iff] at h
    simp only [evalExpr, evalExpr_bvar_unused H M v f pre post x y h.1,
      evalExpr_bvar_unused H M v a pre post x y h.2]
  | .lam A b, pre, post, x, y, h => by
    simp only [VExpr.hasBVar, Bool.or_eq_false_iff] at h
    simp only [evalExpr, evalExpr_bvar_unused H M v A pre post x y h.1]
    congr 1; funext z
    exact evalExpr_bvar_unused H M v b (z :: pre) post x y h.2
  | .forallE A B, pre, post, x, y, h => by
    simp only [VExpr.hasBVar, Bool.or_eq_false_iff] at h
    simp only [evalExpr, evalExpr_bvar_unused H M v A pre post x y h.1]
    congr 1; funext z
    exact evalExpr_bvar_unused H M v B (z :: pre) post x y h.2

private theorem hasBVar_liftN_in_gap :
    ∀ (e : VExpr) (n c k : Nat), c ≤ k → k < c + n → (e.liftN n c).hasBVar k = false
  | .bvar i, n, c, k, h1, h2 => by
    simp only [VExpr.liftN]
    split
    · simp only [VExpr.hasBVar, beq_eq_false_iff_ne]; omega
    · simp only [VExpr.hasBVar, beq_eq_false_iff_ne]; omega
  | .sort _, _, _, _, _, _ => rfl
  | .const _ _, _, _, _, _, _ => rfl
  | .app f a, n, c, k, h1, h2 => by
    simp only [VExpr.liftN, VExpr.hasBVar, Bool.or_eq_false_iff]
    exact ⟨hasBVar_liftN_in_gap f n c k h1 h2, hasBVar_liftN_in_gap a n c k h1 h2⟩
  | .lam A b, n, c, k, h1, h2 => by
    simp only [VExpr.liftN, VExpr.hasBVar, Bool.or_eq_false_iff]
    exact ⟨hasBVar_liftN_in_gap A n c k h1 h2,
      hasBVar_liftN_in_gap b n (c + 1) (k + 1) (by omega) (by omega)⟩
  | .forallE A B, n, c, k, h1, h2 => by
    simp only [VExpr.liftN, VExpr.hasBVar, Bool.or_eq_false_iff]
    exact ⟨hasBVar_liftN_in_gap A n c k h1 h2,
      hasBVar_liftN_in_gap B n (c + 1) (k + 1) (by omega) (by omega)⟩

private theorem hasBVar_apps_false :
    ∀ {f : VExpr} {as : List VExpr} {k : Nat},
      f.hasBVar k = false → (∀ a ∈ as, a.hasBVar k = false) → (VExpr.apps f as).hasBVar k = false
  | _, [], _, hf, _ => hf
  | f, a :: rs, k, hf, has => by
    simp only [VExpr.apps, List.foldl_cons]
    exact hasBVar_apps_false (f := .app f a) (as := rs) (k := k)
      (by simp only [VExpr.hasBVar, hf, has a List.mem_cons_self, Bool.or_self])
      (fun x hx => has x (List.mem_cons_of_mem a hx))

private theorem hasBVar_bvars_false (n off k : Nat) (h : k < off ∨ off + n ≤ k) :
    ∀ a ∈ VExpr.bvars n off, a.hasBVar k = false := by
  induction n generalizing off with
  | zero => intro _ hm; cases hm
  | succ m ih =>
    intro a hm
    simp only [VExpr.bvars, List.mem_cons] at hm
    rcases hm with rfl | htl
    · simp only [VExpr.hasBVar, beq_eq_false_iff_ne]; omega
    · exact ih off (by omega) a htl

private theorem hasBVar_foralls_false :
    ∀ (tele : List VExpr) (ret : VExpr) (k : Nat),
      (∀ (j : Nat) (hj : j < tele.length), tele[j].hasBVar (k + j) = false) →
      ret.hasBVar (k + tele.length) = false →
      (VExpr.foralls tele ret).hasBVar k = false
  | [], _, _, _, hret => hret
  | A :: rest, ret, k, ht, hret => by
    simp only [VExpr.foralls, List.foldr_cons, VExpr.hasBVar, Bool.or_eq_false_iff]
    refine ⟨by simpa using ht 0 (Nat.zero_lt_succ _),
      hasBVar_foralls_false rest ret (k + 1) (fun j hj => ?_) (by
        have h1 : k + 1 + rest.length = k + (A :: rest).length := by simp; omega
        rwa [h1])⟩
    have h1 := ht (j + 1) (Nat.succ_lt_succ hj)
    have h2 : k + 1 + j = k + (j + 1) := by omega
    simpa [h2] using h1

private theorem findRecFieldIdx_eq_self (decl : VInductDecl) (c : VInductCtor)
    {t : Nat} (ht : t < (decl.recFieldsOf c).length) :
    findRecFieldIdx decl c (decl.recFieldsOf c)[t].1 = some t := by
  have hnd : ((decl.recFieldsOf c).map Prod.fst).Nodup := by
    suffices ∀ (base : Nat) (fs : List VExpr),
        (∀ e ∈ VInductDecl.recFieldsOf.go decl base fs, base ≤ e.1) ∧
        ((VInductDecl.recFieldsOf.go decl base fs).map Prod.fst).Nodup from (this 0 c.fields).2
    intro base fs
    induction fs generalizing base with
    | nil => exact ⟨(fun _ h => by cases h), List.nodup_nil⟩
    | cons F rest ih =>
      obtain ⟨hge, hnd⟩ := ih (base + 1)
      have hge' : ∀ e ∈ VInductDecl.recFieldsOf.go decl (base + 1) rest, base ≤ e.1 :=
        fun e he => Nat.le_trans (Nat.le_succ base) (hge e he)
      have hnm : base ∉ (VInductDecl.recFieldsOf.go decl (base + 1) rest).map Prod.fst := by
        intro hm; obtain ⟨e, he, hE⟩ := List.mem_map.mp hm; have := hge e he; omega
      simp only [VInductDecl.recFieldsOf.go]
      by_cases hF : decl.hasIndOcc F = true
      · rw [ite_eq_left hF]
        cases decl.parseRecField base F with
        | none => exact ⟨hge', hnd⟩
        | some _ =>
          refine ⟨fun e he => ?_, List.nodup_cons.mpr ⟨hnm, hnd⟩⟩
          rcases List.mem_cons.mp he with rfl | htl
          · exact Nat.le_refl _
          · exact hge' e htl
      · rw [ite_eq_right hF]; exact ⟨hge', hnd⟩
  unfold findRecFieldIdx
  suffices ∀ (k : Nat) (xs : List (Nat × List VExpr × Nat × List VExpr)),
      (xs.map Prod.fst).Nodup →
      ∀ (i : Nat) (hi : i < xs.length),
        findRecFieldIdx.go (xs[i]'hi).1 k xs = some (k + i) by
    simpa only [Nat.zero_add] using this 0 (decl.recFieldsOf c) hnd t ht
  intro k xs
  induction xs generalizing k with
  | nil => intro _ _ hi; cases hi
  | cons a rest ih =>
    intro hnd i hi
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases i with
    | zero => simp [findRecFieldIdx.go]
    | succ i' =>
      have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
      have hne : a.1 ≠ (rest[i']'hi').1 := fun h =>
        hnd.1 (h ▸ List.mem_map.mpr ⟨rest[i']'hi', List.getElem_mem hi', rfl⟩)
      simp only [List.getElem_cons_succ, findRecFieldIdx.go, beq_eq_false_iff_ne.mpr hne,
        Bool.false_eq_true, ↓reduceIte]
      have h1 := ih (k + 1) hnd.2 i' hi'
      simpa [Nat.add_assoc, Nat.add_comm 1] using h1

private theorem motive_eq_of_same_canon_mc {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us_rec : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us_rec.length = decl.recUvars) (hok : okInd (usIndOfRec decl us_rec))
    (hBelim : InBound (elimUnivOfRec decl us_rec))
    {ps1 ps2 ms1 ms2 : List H.Val}
    (hps : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0) [] [] decl.params ps1 ps2)
    (hms : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) ps1.reverse ps2.reverse decl.motiveTele ms1 ms2)
    {d : Nat} (hd : d < decl.types.length)
    {idxsA idxsB : List H.Val}
    (hidxsA : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0)
      ps1.reverse ps1.reverse decl.types[d].indices idxsA idxsA)
    (hidxsB : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0)
      ps1.reverse ps1.reverse decl.types[d].indices idxsB idxsB)
    (hcanEq : canonTele H M (fun i => (usIndOfRec decl us_rec).getD i 0) ps1.reverse
        decl.types[d].indices idxsA =
      canonTele H M (fun i => (usIndOfRec decl us_rec).getD i 0) ps1.reverse
        decl.types[d].indices idxsB)
    {w : H.Val}
    (hw : H.mem w (H.car (indFamilyX H M decl d (usIndOfRec decl us_rec) ps1.reverse
      idxsA.reverse))) :
    foldApps H (ms1.getD d H.empty) (idxsA ++ [w]) =
      foldApps H (ms1.getD d H.empty) (idxsB ++ [w]) := by
  let us_ind := usIndOfRec decl us_rec
  let v_ind := fun i => us_ind.getD i 0
  have hIwfD := (hwfb.ok_valid us_ind (usIndOfRec_length decl hlen) hok).2.2.1
    decl.types[d] (List.getElem_mem hd)
  have hpsCtx : CtxRel H M v_ind decl.params.reverse ps1.reverse ps1.reverse := by
    have h0 := hps.refl_left.toCtxRel .nil; rw [List.append_nil, List.append_nil] at h0; exact h0
  have hAcan := teleRel_canonTele (fun i hi ys1 ys2 hys =>
    (hIwfD.sound hcl hM i hi hpsCtx hys).1) hidxsA
  have hBcan := teleRel_canonTele (fun i hi ys1 ys2 hys =>
    (hIwfD.sound hcl hM i hi hpsCtx hys).1) hidxsB
  have hAB : TeleRel H M v_ind ps1.reverse ps1.reverse decl.types[d].indices idxsA idxsB :=
    teleRel_trans hAcan (hcanEq.symm ▸ hBcan.symm)
  have hS := (indFamilyX_eq_and_isSetoid hcl huses hM hwfb (usIndOfRec_length decl hlen) hok
    hd hps.refl_left hidxsA).2
  exact (motiveTele_sEq huses hwfb.wf hlen hBelim hps.refl_left hms.refl_left hd hAB
    (hS.sEq_refl hw)).1

/-- Extraction helper for `oneCtorProjSem_addInduct` when `decl.level.eval v_ind ≠ 0`. -/
private theorem oneCtor_validNode_extract {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {it : VInductType} {c : VInductCtor} {curIdx : Nat}
    {us_rec : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hts : decl.types = [it]) (hcs : it.ctors = [c])
    (hlt : curIdx < c.fields.length)
    (hNoOcc : decl.hasIndOcc (c.fields[curIdx]'hlt) = false)
    (hlen : us_rec.length = decl.recUvars)
    (hok : okInd (usIndOfRec decl us_rec))
    (hBelim : InBound (elimUnivOfRec decl us_rec))
    (hlevNe0 : decl.level.eval (fun i => (usIndOfRec decl us_rec).getD i 0) ≠ 0)
    {ps idxs : List H.Val} {motive minor major : H.Val}
    (hps : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0) [] [] decl.params ps ps)
    (hms : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) ps.reverse ps.reverse decl.motiveTele [motive] [motive])
    (hmns : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) ([motive].reverse ++ ps.reverse) ([motive].reverse ++ ps.reverse)
      decl.minorTele [minor] [minor])
    (hidxs : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0)
      ps.reverse ps.reverse it.indices idxs idxs)
    (hval0 : ValidNode H M decl (fun i => (usIndOfRec decl us_rec).getD i 0)
      (canonTele H M (fun i => (usIndOfRec decl us_rec).getD i 0) [] decl.params ps).reverse
      major 0 (canonTele H M (fun i => (usIndOfRec decl us_rec).getD i 0)
        ps.reverse it.indices idxs))
    (hmin : ∀ (args : List H.Val),
      let mTele := (c.fields.mapIdx fun i fi => (decl.shiftRec fi).liftN 1 i) ++
        ((decl.recFieldsOf c).mapIdx fun t entry =>
          (decl.ihBase c.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN t 0)
      let mRet := VExpr.apps (.bvar ((decl.recFieldsOf c).length + c.fields.length + (1 - 1 - 0)))
        (c.indices.map (fun idx =>
          ((decl.shiftRec idx).liftN 1 c.fields.length).liftN (decl.recFieldsOf c).length 0) ++
         [VExpr.apps (.const c.name decl.indLvlsInRec)
           (VExpr.bvars decl.numParams ((decl.recFieldsOf c).length + c.fields.length + 1) ++
            VExpr.bvars c.fields.length (decl.recFieldsOf c).length)])
      TeleMem H (addInductInterp H M decl) (fun i => us_rec.getD i 0) (motive :: ps.reverse)
        mTele args →
      evalExpr H (addInductInterp H M decl) (fun i => us_rec.getD i 0)
        (args.reverse ++ motive :: ps.reverse) mRet =
        foldApps H motive (idxs ++ [major]) →
      foldApps H minor args = args.getD curIdx H.empty ∨
        (foldApps H minor args = H.empty ∧
          evalExpr H (addInductInterp H M decl) (fun i => us_rec.getD i 0)
            (args.reverse ++ motive :: ps.reverse) mRet = H.propTrue)) :
    let v_ind := fun i => (usIndOfRec decl us_rec).getD i 0
    let psCanon := canonTele H M v_ind [] decl.params ps
    let res := recValidNode H M decl v_ind psCanon.reverse [minor] major hval0.acc
    let target := @ite _ (major = H.empty) (Classical.propDecidable _) H.empty
      ((decodeList H c.fields.length (H.snd (H.fst major))).reverse.getD curIdx H.empty)
    res = target ∨ (res = H.empty ∧ foldApps H motive (idxs ++ [major]) = H.propTrue) := by
  intro v_ind psCanon res target
  let us_ind := usIndOfRec decl us_rec
  let v_rec := fun i => us_rec.getD i 0
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  have hlenInd : us_ind.length = decl.uvars := usIndOfRec_length decl hlen
  have hd0 : 0 < decl.types.length := by rw [hts]; exact Nat.zero_lt_one
  have hit0 : decl.types[0]'hd0 = it := by simp [hts]
  have hci0 : 0 < (decl.types[0]'hd0).ctors.length := by rw [hit0, hcs]; exact Nat.zero_lt_one
  have hc0 : (decl.types[0]'hd0).ctors[0]'hci0 = c := by simp [hts, hcs]
  obtain ⟨lev, hlevEq⟩ := Nat.exists_eq_succ_of_ne_zero hlevNe0
  have hcl1 : (decl.addIndTypes env).Closed :=
    VInductDecl.closed_addIndTypes hcl hwfb.wf.synth_closed
  have hMind : EnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env) M_ind :=
    envModel_addIndTypes_final hcl huses hM hwfb
  have hPwf := (hwfb.ok_valid us_ind hlenInd hok).2.1
  have hParamsNo := decl_params_hasIndOcc_false huses hwfb.wf
  have hpsCanRel : TeleRel H M v_ind [] [] decl.params ps psCanon :=
    teleRel_canonTele (fun i hi ys1 ys2 hys => (hPwf.sound hcl hM i hi .nil hys).1) hps
  have hpsCanRefl : TeleRel H M v_ind [] [] decl.params psCanon psCanon := hpsCanRel.symm.refl_left
  have hpsCanIdemp : psCanon = canonTele H M v_ind [] decl.params psCanon :=
    canonTele_eq_of_teleRel hpsCanRel
  have hctxP : CtxRel H M_ind v_ind decl.params.reverse ps.reverse psCanon.reverse := by
    have h0 := (teleRel_congr_M (M1 := M) (M2 := M_ind) (fun e he ρ =>
      (evalExpr_addIndTypesInterp_noOcc v_ind ρ (hParamsNo e he)).symm) hpsCanRel).toCtxRel .nil
    simpa [List.append_nil] using h0
  -- Transport `it`/`c` hypotheses once to `decl.types[0]` / `decl.types[0].ctors[0]`:
  let it0 := decl.types[0]'hd0
  let c0 := it0.ctors[0]'hci0
  have hmin0 : ∀ (args : List H.Val),
      let mTele := (c0.fields.mapIdx fun i fi => (decl.shiftRec fi).liftN 1 i) ++
        ((decl.recFieldsOf c0).mapIdx fun t entry =>
          (decl.ihBase c0.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN t 0)
      let mRet := VExpr.apps (.bvar ((decl.recFieldsOf c0).length + c0.fields.length + (1 - 1 - 0)))
        (c0.indices.map (fun idx =>
          ((decl.shiftRec idx).liftN 1 c0.fields.length).liftN (decl.recFieldsOf c0).length 0) ++
         [VExpr.apps (.const c0.name decl.indLvlsInRec)
           (VExpr.bvars decl.numParams ((decl.recFieldsOf c0).length + c0.fields.length + 1) ++
            VExpr.bvars c0.fields.length (decl.recFieldsOf c0).length)])
      TeleMem H (addInductInterp H M decl) v_rec (motive :: ps.reverse) mTele args →
      evalExpr H (addInductInterp H M decl) v_rec (args.reverse ++ motive :: ps.reverse) mRet =
        foldApps H motive (idxs ++ [major]) →
      foldApps H minor args = args.getD curIdx H.empty ∨
        (foldApps H minor args = H.empty ∧
          evalExpr H (addInductInterp H M decl) v_rec
            (args.reverse ++ motive :: ps.reverse) mRet = H.propTrue) := by
    intro args; dsimp only [c0, it0]; rw [hc0]; exact hmin args
  suffices ∀ {w0 : H.Val} {d0 : Nat} {idxsCan : List H.Val},
      w0 = major → d0 = 0 → idxsCan = canonTele H M v_ind ps.reverse it0.indices idxs →
      (hval0 : ValidNode H M decl v_ind psCanon.reverse w0 d0 idxsCan) →
      let res := recValidNode H M decl v_ind psCanon.reverse [minor] w0 hval0.acc
      let target := @ite _ (w0 = H.empty) (Classical.propDecidable _) H.empty
        ((decodeList H c0.fields.length (H.snd (H.fst w0))).reverse.getD curIdx H.empty)
      res = target ∨ (res = H.empty ∧ foldApps H motive (idxs ++ [w0]) = H.propTrue) by
    have h := this rfl rfl (by rw [show it0 = it from hit0]) hval0
    simpa only [c0, it0, hc0] using h
  intro w0 d0 idxsCan hW0 hD0 hIC hval0
  cases hval0 with
  | @mk d' ci' hd' hci' nrRev f hnr hfEq hch =>
    subst hD0
    have hciEq0 : ci' = 0 := by
      have : ci' < 1 := by rw [hit0, hcs] at hci'; exact hci'
      omega
    subst hciEq0
    have hidxsEq := hIC
    let shape := H.pair (H.pair (H.natVal 0) (H.natVal 0)) (encodeList H nrRev)
    let w0 := H.pair shape f
    have hval0' : ValidNode H M decl v_ind psCanon.reverse w0 0
        (canonTele H M v_ind psCanon.reverse decl.types[0].indices
          (decl.types[0].ctors[0].indices.map (evalExpr H M v_ind (nrRev ++ psCanon.reverse)))) :=
      ValidNode.mk hd0 hci0 hnr hfEq hch
    have hwNeEmpty : w0 ≠ H.empty := H.pair_ne_empty shape f
    have hDecEq : decodeList H c0.fields.length (H.snd (H.fst w0)) = nrRev := by
      rw [H.fst_pair, H.snd_pair, ← hnr.1, decodeList_encodeList]
    have hTargetEq : (@ite _ (w0 = H.empty) (Classical.propDecidable _) H.empty
        ((decodeList H c0.fields.length (H.snd (H.fst w0))).reverse.getD curIdx H.empty)) =
        nrRev.reverse.getD curIdx H.empty := by
      rw [ite_eq_right hwNeEmpty, hDecEq]
    let childFn := fun (t : Nat) (_ht : t < (decl.recFieldsOf c0).length) (xs : List H.Val) =>
      let entry := (decl.recFieldsOf c0)[t]
      let prevRev := nrRev.drop (c0.fields.length - entry.1)
      H.rawApp f (H.pair (H.natVal t) (tupleIndicator H M v_ind (prevRev ++ psCanon.reverse)
        entry.2.1 xs))
    let fields := unpackFields H M decl v_ind psCanon.reverse c0 nrRev childFn
    have hchOk : ∀ (t : Nat) (ht : t < (decl.recFieldsOf c0).length),
        let entry := (decl.recFieldsOf c0)[t]
        let prevRev := nrRev.drop (c0.fields.length - entry.1)
        ∀ (xs : List H.Val), IsCanonTuple H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs →
          let j := entry.2.2.1
          let itJ := decl.types.getD j ⟨.anonymous, [], []⟩
          let recIdxsCanon := canonTele H M v_ind psCanon.reverse itJ.indices
            (entry.2.2.2.map (evalExpr H M v_ind (xs.reverse ++ prevRev ++ psCanon.reverse)))
          if decl.level.eval v_ind = 0 then
            Nonempty (PropNode H M decl v_ind psCanon.reverse j recIdxsCanon)
          else ValidNode H M decl v_ind psCanon.reverse
            (H.rawApp f (H.pair (H.natVal t) (tupleIndicator H M v_ind (prevRev ++ psCanon.reverse)
              entry.2.1 xs))) j recIdxsCanon := by
      intro t ht entry prevRev xs hxs j itJ recIdxsCanon
      rw [ite_eq_right hlevNe0]; exact hch t ht xs hxs
    obtain ⟨hTeleCan, hpackNR, _⟩ := unpackFields_sound hcl huses hM hsub hwfb hlenInd hok
      hd0 hci0 hpsCanRefl hpsCanIdemp hnr childFn hchOk
    have hctorsWfb := (hwfb.ok_valid us_ind hlenInd hok).2.2.2 it0 (List.getElem_mem hd0)
      c0 (List.getElem_mem hci0)
    have hfs : TeleRel H M_ind v_ind ps.reverse ps.reverse c0.fields fields fields :=
      vTelescopeWFB_teleRel_recontext hcl1 hMind (vCtorFieldsWFB_to_tele hctorsWfb.1)
        hctxP hctxP hTeleCan
    have hpackW : packNode H M decl v_ind psCanon.reverse 0 0 c0 fields = w0 :=
      packNode_unpackFields hd0 hci0 hlevNe0 hnr hfEq
    let rcs := (decl.recFieldsOf c0).mapIdx fun t entry =>
      let prevRev := nrRev.drop (c0.fields.length - entry.1)
      curriedLam H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 fun ρ' =>
        let xs := canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
          (ρ'.take entry.2.1.length).reverse
        let b := H.pair (H.natVal t) (tupleIndicator H M v_ind (prevRev ++ psCanon.reverse)
          entry.2.1 xs)
        @dite _ (w0 = H.pair shape f ∧ H.mem b (branchSet H M decl v_ind psCanon.reverse shape))
          (Classical.propDecidable _)
          (fun hch' => recValidNode H M decl v_ind psCanon.reverse [minor] (H.rawApp f b)
            (Acc.inv hval0'.acc ⟨shape, f, b, hch'.1, hch'.2, rfl⟩))
          (fun _ => H.empty)
    have hUnf : recValidNode H M decl v_ind psCanon.reverse [minor] w0 hval0'.acc =
        foldApps H minor (fields ++ rcs) := by
      have h0 := recValidNode_mk_eq (mns := [minor]) hd0 hci0 hnr hval0'.acc
      have hmi0 : decl.minorIdxOf 0 0 = 0 := rfl
      rw [hmi0] at h0
      simpa only [fields, childFn, rcs, List.getD_cons_zero] using h0
    have hihsMem : ∀ (t : Nat) (ht : t < (decl.recFieldsOf c0).length),
        let entry := (decl.recFieldsOf c0)[t]
        let ty := curriedPi H M v_ind ((fields.take entry.1).reverse ++ ps.reverse)
          entry.2.1 fun ρ' =>
          let xs := (ρ'.take entry.2.1.length).reverse
          foldApps H ([motive].getD entry.2.2.1 H.empty)
            (entry.2.2.2.map (evalExpr H M v_ind ρ') ++
              [foldApps H (fields.getD entry.1 H.empty) xs])
        H.mem (rcs[t]'(by simp [rcs, ht])) (H.car ty) := by
      intro t ht
      let entry := (decl.recFieldsOf c0)[t]
      let prevRev := nrRev.drop (c0.fields.length - entry.1)
      obtain ⟨hfi, hocc, hparse⟩ := recFieldsOf_spec decl c0 t ht
      obtain ⟨hjLt, _, _, _, _⟩ := parseRecField_spec hparse
      have hgetDJ : decl.types.getD entry.2.2.1 ⟨.anonymous, [], []⟩ = decl.types[entry.2.2.1] := by
        rw [List.getD, List.getElem?_eq_getElem hjLt, Option.getD_some]
      obtain ⟨hDom, hRecStep⟩ :=
        recField_recArgs_sound hcl huses hM hsub hwfb hlenInd hok hd0 hci0 ht hps hfs
      have hnrEq : packNR H M decl v_ind psCanon.reverse c0 fields = nrRev := hpackNR
      have hLamEq : rcs[t]'(by simp [rcs, ht]) =
          curriedLam H M v_ind ((fields.take entry.1).reverse ++ ps.reverse) entry.2.1 fun ρ' =>
            let xs := canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
              (ρ'.take entry.2.1.length).reverse
            let b := H.pair (H.natVal t) (tupleIndicator H M v_ind (prevRev ++ psCanon.reverse)
              entry.2.1 xs)
            @dite _ (w0 = H.pair shape f ∧ H.mem b (branchSet H M decl v_ind psCanon.reverse shape))
              (Classical.propDecidable _)
              (fun hch' => recValidNode H M decl v_ind psCanon.reverse [minor] (H.rawApp f b)
                (Acc.inv hval0'.acc ⟨shape, f, b, hch'.1, hch'.2, rfl⟩))
              (fun _ => H.empty) := by
        have hget : rcs[t]'(by simp [rcs, ht]) =
            curriedLam H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 fun ρ' =>
              let xs := canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
                (ρ'.take entry.2.1.length).reverse
              let b := H.pair (H.natVal t) (tupleIndicator H M v_ind (prevRev ++ psCanon.reverse)
                entry.2.1 xs)
              @dite _ (w0 = H.pair shape f ∧ H.mem b (branchSet H M decl v_ind psCanon.reverse
                shape)) (Classical.propDecidable _)
                (fun hch' => recValidNode H M decl v_ind psCanon.reverse [minor] (H.rawApp f b)
                  (Acc.inv hval0'.acc ⟨shape, f, b, hch'.1, hch'.2, rfl⟩))
                (fun _ => H.empty) := by
          simp only [rcs, List.getElem_mapIdx, entry, prevRev]
        rw [hget]; symm
        apply curriedLam_congr_tele
        · intro k hk xs hxs
          have h := hDom k hk xs xs hxs
          have h1 := h.2.1; rw [hnrEq] at h1
          rw [← List.append_assoc, ← List.append_assoc]; exact h1
        · intro xs hxs
          have h1 : ((xs.reverse ++ ((fields.take entry.1).reverse ++ ps.reverse)).take
              entry.2.1.length).reverse = xs := by rw [← hxs.length_left, take_reverse_append_len]
          have h2 : ((xs.reverse ++ (prevRev ++ psCanon.reverse)).take
              entry.2.1.length).reverse = xs := by rw [← hxs.length_left, take_reverse_append_len]
          rw [h1, h2]
        · intro k hk xs hxs
          have h := hDom k hk xs xs hxs
          rw [← List.append_assoc]; exact h.2.2
      rw [hLamEq]
      have hfieldVal : fields.getD entry.1 H.empty =
          curriedLam H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 fun ρ' =>
            let xs' := canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
              (ρ'.take entry.2.1.length).reverse
            H.rawApp f (H.pair (H.natVal t) (tupleIndicator H M v_ind (prevRev ++ psCanon.reverse)
              entry.2.1 xs')) := by
        have hfl : fields.length = c0.fields.length := unpackFields_length H M decl v_ind
          psCanon.reverse c0 nrRev childFn
        rw [List.getD, List.getElem?_eq_getElem (by rw [hfl]; exact hfi), Option.getD_some]
        simp only [fields, unpackFields, List.getElem_map, List.getElem_range]
        have hgf : c0.fields.getD entry.1 (.sort .zero) = c0.fields[entry.1]'hfi := by
          rw [List.getD, List.getElem?_eq_getElem hfi, Option.getD_some]
        rw [hgf, hocc, ite_eq_left rfl, ite_eq_right hlevNe0,
          findRecFieldIdx_eq_self decl c0 ht]
        dsimp only; rw [dite_eq_left ht]
      have hfieldMove : fields.getD entry.1 H.empty =
          curriedLam H M v_ind ((fields.take entry.1).reverse ++ ps.reverse) entry.2.1 fun ρ' =>
            let xs' := canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
              (ρ'.take entry.2.1.length).reverse
            H.rawApp f (H.pair (H.natVal t) (tupleIndicator H M v_ind (prevRev ++ psCanon.reverse)
              entry.2.1 xs')) := by
        rw [hfieldVal]; symm; apply curriedLam_congr_tele
        · intro k hk xs hxs0
          have h := hDom k hk xs xs hxs0
          have h1 := h.2.1; rw [hnrEq] at h1
          rw [← List.append_assoc, ← List.append_assoc]; exact h1
        · intro xs hxs0
          have h1 : ((xs.reverse ++ ((fields.take entry.1).reverse ++ ps.reverse)).take
              entry.2.1.length).reverse = xs := by rw [← hxs0.length_left, take_reverse_append_len]
          have h2 : ((xs.reverse ++ (prevRev ++ psCanon.reverse)).take
              entry.2.1.length).reverse = xs := by rw [← hxs0.length_left, take_reverse_append_len]
          rw [h1, h2]
        · intro k hk xs hxs0
          have h := hDom k hk xs xs hxs0
          rw [← List.append_assoc]; exact h.2.2
      have hLamS := curriedLam_sEq_curriedPi (H := H) (M := M) (v := v_ind)
        (ρ1 := (fields.take entry.1).reverse ++ ps.reverse)
        (ρ2 := (fields.take entry.1).reverse ++ ps.reverse)
        (tele := entry.2.1)
        (ty := fun ρ' =>
          let xs := (ρ'.take entry.2.1.length).reverse
          foldApps H ([motive].getD entry.2.2.1 H.empty)
            (entry.2.2.2.map (evalExpr H M v_ind ρ') ++
              [foldApps H (fields.getD entry.1 H.empty) xs]))
        (body1 := fun ρ' =>
          let xs := canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
            (ρ'.take entry.2.1.length).reverse
          let b := H.pair (H.natVal t) (tupleIndicator H M v_ind (prevRev ++ psCanon.reverse)
            entry.2.1 xs)
          @dite _ (w0 = H.pair shape f ∧ H.mem b (branchSet H M decl v_ind psCanon.reverse shape))
            (Classical.propDecidable _)
            (fun hch' => recValidNode H M decl v_ind psCanon.reverse [minor] (H.rawApp f b)
              (Acc.inv hval0'.acc ⟨shape, f, b, hch'.1, hch'.2, rfl⟩))
            (fun _ => H.empty))
        (body2 := fun ρ' =>
          let xs := canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
            (ρ'.take entry.2.1.length).reverse
          let b := H.pair (H.natVal t) (tupleIndicator H M v_ind (prevRev ++ psCanon.reverse)
            entry.2.1 xs)
          @dite _ (w0 = H.pair shape f ∧ H.mem b (branchSet H M decl v_ind psCanon.reverse shape))
            (Classical.propDecidable _)
            (fun hch' => recValidNode H M decl v_ind psCanon.reverse [minor] (H.rawApp f b)
              (Acc.inv hval0'.acc ⟨shape, f, b, hch'.1, hch'.2, rfl⟩))
            (fun _ => H.empty))
        (fun xs1 xs2 hxs => by
          obtain ⟨hCanTuple, hCanEq12, hIdx1, hIdx2, hAppEq⟩ := hRecStep xs1 xs2 hxs
          rw [hnrEq] at hCanTuple hCanEq12 hIdx1 hIdx2
          rw [hgetDJ] at hIdx1 hIdx2
          let xsCan := canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs1
          let b := H.pair (H.natVal t) (tupleIndicator H M v_ind (prevRev ++ psCanon.reverse)
            entry.2.1 xsCan)
          have hIdx12 : TeleRel H M v_ind ps.reverse ps.reverse decl.types[entry.2.2.1].indices
              (entry.2.2.2.map (evalExpr H M v_ind
                (xs1.reverse ++ (fields.take entry.1).reverse ++ ps.reverse)))
              (entry.2.2.2.map (evalExpr H M v_ind
                (xs2.reverse ++ (fields.take entry.1).reverse ++ ps.reverse))) :=
            teleRel_trans hIdx1 (hCanEq12.symm ▸ hIdx2.symm)
          have hChildVal : foldApps H (fields.getD entry.1 H.empty) xs1 = H.rawApp f b := by
            rw [hfieldMove, foldApps_curriedLam H M v_ind hxs.refl_left]
            have h1 : ((xs1.reverse ++ ((fields.take entry.1).reverse ++ ps.reverse)).take
                entry.2.1.length).reverse = xs1 := by
              rw [← hxs.length_left, take_reverse_append_len]
            dsimp only; rw [h1]
          have hMotiveEq := motiveTele_sEq huses hwfb.wf hlen hBelim hps hms hjLt hIdx12 hAppEq
          have hPiS := validNR_recField_w2_isSetoid hcl huses hM hwfb hlenInd hok hlevEq hd0 hci0
            hpsCanRefl hnr ht
          have hBmem : H.mem b (branchSet H M decl v_ind psCanon.reverse shape) := by
            rw [branchSet_eq_of_tag hd0 hci0 nrRev hnr.1, branchSetOfCtor, mem_listUnion]
            exact ⟨_, List.mem_mapIdx.mpr ⟨t, ht, rfl⟩,
              H.mem_image.mpr ⟨_, tupleIndicator_mem_branchDom hPiS hCanTuple, rfl⟩⟩
          have hcond : w0 = H.pair shape f ∧
              H.mem b (branchSet H M decl v_ind psCanon.reverse shape) := ⟨rfl, hBmem⟩
          have hRecVal := recValidNode_sEq hcl huses hM hsub hwfb hlen hok hBelim hlevEq
            hps hms hmns (hch t ht xsCan hCanTuple) (hd := hjLt) hIdx12
            (by rw [canonTele_eq_of_teleRel hIdx1, hgetDJ])
          have htk1 : ((xs1.reverse ++ ((fields.take entry.1).reverse ++ ps.reverse)).take
              entry.2.1.length).reverse = xs1 := by rw [← hxs.length_left, take_reverse_append_len]
          have htk2 : ((xs2.reverse ++ ((fields.take entry.1).reverse ++ ps.reverse)).take
              entry.2.1.length).reverse = xs2 := by rw [← hxs.length_right, take_reverse_append_len]
          dsimp only
          rw [htk1, htk2, ← List.append_assoc, ← List.append_assoc]
          refine ⟨hMotiveEq.1, hMotiveEq.2.2, ?_⟩
          rw [← hCanEq12, dite_eq_left hcond, hChildVal]
          have hRecIrrel : ∀ (ha hb :
              Acc (NodeChild H M decl v_ind psCanon.reverse) (H.rawApp f b)),
              recValidNode H M decl v_ind psCanon.reverse [minor] _ ha =
              recValidNode H M decl v_ind psCanon.reverse [minor] _ hb := fun _ _ => rfl
          rw [hRecIrrel _ (hch t ht xsCan hCanTuple).acc]
          exact hRecVal)
        (fun k hk xs1 xs2 hxs => by
          have h := hDom k hk xs1 xs2 hxs
          rw [← List.append_assoc, ← List.append_assoc]; exact ⟨h.1, h.2.2⟩)
      exact hLamS.2.1.sEq_mem_left hLamS.2.2
    obtain ⟨hCombTM, hRetMinor⟩ := minorBase_teleMem_and_ret huses hwfb.wf hlen hd0 hci0
      hps (by simp [hts]) hfs (by simp [rcs, c0, it0]) hihsMem
    have hMlen1 : decl.types.length = 1 := by simp [hts]
    have hRetEq : evalExpr H (addInductInterp H M decl) v_rec
        ((fields ++ rcs).reverse ++ motive :: ps.reverse)
        (VExpr.apps (.bvar ((decl.recFieldsOf c0).length + c0.fields.length + (1 - 1 - 0)))
          (c0.indices.map (fun idx =>
            ((decl.shiftRec idx).liftN 1 c0.fields.length).liftN (decl.recFieldsOf c0).length 0) ++
           [VExpr.apps (.const c0.name decl.indLvlsInRec)
             (VExpr.bvars decl.numParams ((decl.recFieldsOf c0).length + c0.fields.length + 1) ++
              VExpr.bvars c0.fields.length (decl.recFieldsOf c0).length)])) =
        foldApps H motive (idxs ++ [w0]) := by
      have h0 : evalExpr H (addInductInterp H M decl) v_rec
          ((fields ++ rcs).reverse ++ motive :: ps.reverse)
          (VExpr.apps (.bvar ((decl.recFieldsOf c0).length + c0.fields.length + (1 - 1 - 0)))
            (c0.indices.map (fun idx =>
              ((decl.shiftRec idx).liftN 1 c0.fields.length).liftN
                (decl.recFieldsOf c0).length 0) ++
             [VExpr.apps (.const c0.name decl.indLvlsInRec)
               (VExpr.bvars decl.numParams
                  ((decl.recFieldsOf c0).length + c0.fields.length + 1) ++
                VExpr.bvars c0.fields.length (decl.recFieldsOf c0).length)])) =
          foldApps H motive
            (c0.indices.map (evalExpr H M v_ind (fields.reverse ++ ps.reverse)) ++ [w0]) := by
        rw [← hpackW]
        simpa only [hMlen1, List.reverse_singleton, List.singleton_append,
          List.getD_cons_zero, ite_eq_right hlevNe0, c0, it0] using hRetMinor
      rw [h0]
      have hPackC := ctor_pack_sound hcl huses hM hsub hwfb hlenInd hok hd0 hci0 hps hfs
      have hCIdxsNo := (hwfb.wf.ctors_wf it0 (List.getElem_mem hd0) c0 (List.getElem_mem hci0)).2.1
      have hCIdxsMap : c0.indices.map (evalExpr H M_ind v_ind (fields.reverse ++ ps.reverse)) =
          c0.indices.map (evalExpr H M v_ind (fields.reverse ++ ps.reverse)) :=
        List.map_congr_left fun e he => evalExpr_addIndTypesInterp_noOcc v_ind _ (hCIdxsNo e he)
      have hSameCan : canonTele H M v_ind ps.reverse it0.indices
          (c0.indices.map (evalExpr H M v_ind (fields.reverse ++ ps.reverse))) =
          canonTele H M v_ind ps.reverse it0.indices idxs := by
        have h1 := hPackC.2.2.1
        rw [hCIdxsMap, hpackNR] at h1
        exact h1.trans hidxsEq
      have hCIdxsRel : TeleRel H M v_ind ps.reverse ps.reverse it0.indices
          (c0.indices.map (evalExpr H M v_ind (fields.reverse ++ ps.reverse)))
          (c0.indices.map (evalExpr H M v_ind (fields.reverse ++ ps.reverse))) :=
        ctor_indices_teleRel hcl huses hM hwfb hlenInd hok hd0 hci0 hps hfs
      have hwMem : H.mem w0 (H.car (indFamilyX H M decl 0 us_ind ps.reverse
          (c0.indices.map (evalExpr H M v_ind (fields.reverse ++ ps.reverse))).reverse)) := by
        have h2 := hPackC.2.2.2.2
        rw [ite_eq_right hlevNe0] at h2
        have h3 := h2.2.2
        rwa [hpackW, hCIdxsMap] at h3
      have hMM := motive_eq_of_same_canon_mc hcl huses hM hwfb hlen hok hBelim hps hms hd0
        hCIdxsRel (hit0.symm ▸ hidxs) hSameCan hwMem
      simpa only [List.getD_cons_zero] using hMM
    have hCombTM' : TeleMem H (addInductInterp H M decl) v_rec (motive :: ps.reverse)
        ((c0.fields.mapIdx fun i fi => (decl.shiftRec fi).liftN 1 i) ++
          ((decl.recFieldsOf c0).mapIdx fun t entry =>
            (decl.ihBase c0.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN t 0))
        (fields ++ rcs) := by
      simpa only [hMlen1, List.reverse_singleton, List.singleton_append] using hCombTM
    dsimp only
    rcases hmin0 (fields ++ rcs) hCombTM'
      (by simpa only [← hW0] using hRetEq) with hEq | ⟨hEmp, hPT⟩
    · left
      change recValidNode H M decl v_ind psCanon.reverse [minor] w0 hval0'.acc = _
      rw [hUnf, hEq, hTargetEq]
      have hlt0 : curIdx < c0.fields.length := by simpa only [c0, it0, hc0] using hlt
      have hNoOcc0 : decl.hasIndOcc (c0.fields[curIdx]'hlt0) = false := by
        have h0 : c0.fields[curIdx]'hlt0 = c.fields[curIdx]'hlt := by
          have : c0 = c := hc0; subst this; rfl
        rw [h0]; exact hNoOcc
      have hfl : fields.length = c0.fields.length := unpackFields_length H M decl v_ind
        psCanon.reverse c0 nrRev childFn
      rw [List.getD, List.getElem?_append_left (by rw [hfl]; exact hlt0),
        List.getElem?_eq_getElem (by rw [hfl]; exact hlt0), Option.getD_some]
      simp only [fields, unpackFields, List.getElem_map, List.getElem_range]
      have hgf : c0.fields.getD curIdx (.sort .zero) = c0.fields[curIdx]'hlt0 := by
        rw [List.getD, List.getElem?_eq_getElem hlt0, Option.getD_some]
      rw [hgf, hNoOcc0]
      simp only [Bool.false_eq_true, ↓reduceIte, List.getD]
      have hnrL : nrRev.length = c0.fields.length := hnr.1
      rw [List.getElem?_eq_getElem (by rw [hnrL]; omega),
        List.getElem?_eq_getElem (by rw [List.length_reverse, hnrL]; exact hlt0),
        Option.getD_some, Option.getD_some, List.getElem_reverse]
      congr 1; rw [hnrL]
    · right
      change recValidNode H M decl v_ind psCanon.reverse [minor] w0 hval0'.acc = H.empty ∧ _
      exact ⟨hUnf.trans hEmp, hRetEq.symm.trans hPT⟩

/-- Extraction helper for `oneCtorProjSem_addInduct` when `decl.level.eval v_ind = 0` and
`decl.largeElim = true`. -/
private theorem oneCtor_propNode_extract {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {it : VInductType} {c : VInductCtor} {curIdx : Nat}
    {us_rec : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hts : decl.types = [it]) (hcs : it.ctors = [c])
    (hlt : curIdx < c.fields.length)
    (hZeroSort : (c.fieldSorts.getD curIdx .zero).IsZero)
    (hlen : us_rec.length = decl.recUvars)
    (hok : okInd (usIndOfRec decl us_rec))
    (hBelim : InBound (elimUnivOfRec decl us_rec))
    (hlev0 : decl.level.eval (fun i => (usIndOfRec decl us_rec).getD i 0) = 0)
    {ps idxs : List H.Val} {motive minor : H.Val}
    (hps : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0) [] [] decl.params ps ps)
    (hms : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) ps.reverse ps.reverse decl.motiveTele [motive] [motive])
    (hmns : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) ([motive].reverse ++ ps.reverse) ([motive].reverse ++ ps.reverse)
      decl.minorTele [minor] [minor])
    (hidxs : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0)
      ps.reverse ps.reverse it.indices idxs idxs)
    (pn : PropNode H M decl (fun i => (usIndOfRec decl us_rec).getD i 0)
      (canonTele H M (fun i => (usIndOfRec decl us_rec).getD i 0) [] decl.params ps).reverse
      0 (canonTele H M (fun i => (usIndOfRec decl us_rec).getD i 0) ps.reverse it.indices idxs))
    (hmin : ∀ (args : List H.Val),
      let mTele := (c.fields.mapIdx fun i fi => (decl.shiftRec fi).liftN 1 i) ++
        ((decl.recFieldsOf c).mapIdx fun t entry =>
          (decl.ihBase c.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN t 0)
      let mRet := VExpr.apps (.bvar ((decl.recFieldsOf c).length + c.fields.length + (1 - 1 - 0)))
        (c.indices.map (fun idx =>
          ((decl.shiftRec idx).liftN 1 c.fields.length).liftN (decl.recFieldsOf c).length 0) ++
         [VExpr.apps (.const c.name decl.indLvlsInRec)
           (VExpr.bvars decl.numParams ((decl.recFieldsOf c).length + c.fields.length + 1) ++
            VExpr.bvars c.fields.length (decl.recFieldsOf c).length)])
      TeleMem H (addInductInterp H M decl) (fun i => us_rec.getD i 0) (motive :: ps.reverse)
        mTele args →
      evalExpr H (addInductInterp H M decl) (fun i => us_rec.getD i 0)
        (args.reverse ++ motive :: ps.reverse) mRet =
        foldApps H motive (idxs ++ [H.empty]) →
      foldApps H minor args = args.getD curIdx H.empty ∨
        (foldApps H minor args = H.empty ∧
          evalExpr H (addInductInterp H M decl) (fun i => us_rec.getD i 0)
            (args.reverse ++ motive :: ps.reverse) mRet = H.propTrue)) :
    let v_ind := fun i => (usIndOfRec decl us_rec).getD i 0
    let psCanon := canonTele H M v_ind [] decl.params ps
    recPropNode H M decl v_ind psCanon.reverse [minor] pn = H.empty := by
  intro v_ind psCanon
  let us_ind := usIndOfRec decl us_rec
  let v_rec := fun i => us_rec.getD i 0
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  have hlenInd : us_ind.length = decl.uvars := usIndOfRec_length decl hlen
  have hd0 : 0 < decl.types.length := by rw [hts]; exact Nat.zero_lt_one
  have hit0 : decl.types[0]'hd0 = it := by simp [hts]
  have hci0 : 0 < (decl.types[0]'hd0).ctors.length := by rw [hit0, hcs]; exact Nat.zero_lt_one
  have hc0 : (decl.types[0]'hd0).ctors[0]'hci0 = c := by simp [hts, hcs]
  have hcl1 : (decl.addIndTypes env).Closed :=
    VInductDecl.closed_addIndTypes hcl hwfb.wf.synth_closed
  have hMind : EnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env) M_ind :=
    envModel_addIndTypes_final hcl huses hM hwfb
  have hPwf := (hwfb.ok_valid us_ind hlenInd hok).2.1
  have hParamsNo := decl_params_hasIndOcc_false huses hwfb.wf
  have hpsCanRel : TeleRel H M v_ind [] [] decl.params ps psCanon :=
    teleRel_canonTele (fun i hi ys1 ys2 hys => (hPwf.sound hcl hM i hi .nil hys).1) hps
  have hpsCanRefl : TeleRel H M v_ind [] [] decl.params psCanon psCanon := hpsCanRel.symm.refl_left
  have hpsCanIdemp : psCanon = canonTele H M v_ind [] decl.params psCanon :=
    canonTele_eq_of_teleRel hpsCanRel
  have hctxP : CtxRel H M_ind v_ind decl.params.reverse ps.reverse psCanon.reverse := by
    have h0 := (teleRel_congr_M (M1 := M) (M2 := M_ind) (fun e he ρ =>
      (evalExpr_addIndTypesInterp_noOcc v_ind ρ (hParamsNo e he)).symm) hpsCanRel).toCtxRel .nil
    simpa [List.append_nil] using h0
  let it0 := decl.types[0]'hd0
  let c0 := it0.ctors[0]'hci0
  have hmin0 : ∀ (args : List H.Val),
      let mTele := (c0.fields.mapIdx fun i fi => (decl.shiftRec fi).liftN 1 i) ++
        ((decl.recFieldsOf c0).mapIdx fun t entry =>
          (decl.ihBase c0.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN t 0)
      let mRet := VExpr.apps (.bvar ((decl.recFieldsOf c0).length + c0.fields.length + (1 - 1 - 0)))
        (c0.indices.map (fun idx =>
          ((decl.shiftRec idx).liftN 1 c0.fields.length).liftN (decl.recFieldsOf c0).length 0) ++
         [VExpr.apps (.const c0.name decl.indLvlsInRec)
           (VExpr.bvars decl.numParams ((decl.recFieldsOf c0).length + c0.fields.length + 1) ++
            VExpr.bvars c0.fields.length (decl.recFieldsOf c0).length)])
      TeleMem H (addInductInterp H M decl) v_rec (motive :: ps.reverse) mTele args →
      evalExpr H (addInductInterp H M decl) v_rec (args.reverse ++ motive :: ps.reverse) mRet =
        foldApps H motive (idxs ++ [H.empty]) →
      foldApps H minor args = args.getD curIdx H.empty ∨
        (foldApps H minor args = H.empty ∧
          evalExpr H (addInductInterp H M decl) v_rec
            (args.reverse ++ motive :: ps.reverse) mRet = H.propTrue) := by
    intro args; dsimp only [c0, it0]; rw [hc0]; exact hmin args
  suffices ∀ {d0 : Nat} {idxsCan : List H.Val},
      d0 = 0 → idxsCan = canonTele H M v_ind ps.reverse it0.indices idxs →
      (pn : PropNode H M decl v_ind psCanon.reverse d0 idxsCan) →
      recPropNode H M decl v_ind psCanon.reverse [minor] pn = H.empty from
    this rfl (by rw [show it0 = it from hit0]) pn
  intro d0 idxsCan hD0 hIC pn
  cases pn with
  | @mk d' ci' hd' hci' nrRev hnr ch =>
    subst hD0
    have hciEq0 : ci' = 0 := by
      have : ci' < 1 := by rw [hit0, hcs] at hci'; exact hci'
      omega
    subst hciEq0
    have hidxsEq := hIC
    let fields := unpackFields H M decl v_ind psCanon.reverse c0 nrRev fun _ _ _ => H.empty
    have hchOk : ∀ (t : Nat) (ht : t < (decl.recFieldsOf c0).length),
        let entry := (decl.recFieldsOf c0)[t]
        let prevRev := nrRev.drop (c0.fields.length - entry.1)
        ∀ (xs : List H.Val), IsCanonTuple H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs →
          let j := entry.2.2.1
          let itJ := decl.types.getD j ⟨.anonymous, [], []⟩
          let recIdxsCanon := canonTele H M v_ind psCanon.reverse itJ.indices
            (entry.2.2.2.map (evalExpr H M v_ind (xs.reverse ++ prevRev ++ psCanon.reverse)))
          if decl.level.eval v_ind = 0 then
            Nonempty (PropNode H M decl v_ind psCanon.reverse j recIdxsCanon)
          else ValidNode H M decl v_ind psCanon.reverse H.empty j recIdxsCanon := by
      intro t ht entry prevRev xs hxs j itJ recIdxsCanon
      rw [ite_eq_left hlev0]; exact ⟨ch t ht xs hxs⟩
    obtain ⟨hTeleCan, hpackNR, _⟩ := unpackFields_sound hcl huses hM hsub hwfb hlenInd hok
      hd0 hci0 hpsCanRefl hpsCanIdemp hnr (fun _ _ _ => H.empty) hchOk
    have hctorsWfb := (hwfb.ok_valid us_ind hlenInd hok).2.2.2 it0 (List.getElem_mem hd0)
      c0 (List.getElem_mem hci0)
    have hfs : TeleRel H M_ind v_ind ps.reverse ps.reverse c0.fields fields fields :=
      vTelescopeWFB_teleRel_recontext hcl1 hMind (vCtorFieldsWFB_to_tele hctorsWfb.1)
        hctxP hctxP hTeleCan
    let rcs := (decl.recFieldsOf c0).mapIdx fun idx entry =>
      let prevRev := nrRev.drop (c0.fields.length - entry.1)
      curriedLam H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 fun ρ' =>
        let xs := canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
          (ρ'.take entry.2.1.length).reverse
        @dite _ (∃ (ht : idx < (decl.recFieldsOf c0).length),
            IsCanonTuple H M v_ind
              (nrRev.drop (c0.fields.length - (decl.recFieldsOf c0)[idx].1) ++ psCanon.reverse)
              (decl.recFieldsOf c0)[idx].2.1 xs)
          (Classical.propDecidable _)
          (fun h =>
            recPropNode H M decl v_ind psCanon.reverse [minor]
              (ch idx (Classical.choose h) xs (Classical.choose_spec h)))
          (fun _ => H.empty)
    have hUnf : recPropNode H M decl v_ind psCanon.reverse [minor]
        (PropNode.mk hd' hci' nrRev hnr ch) = foldApps H minor (fields ++ rcs) := rfl
    have hihsMem : ∀ (t : Nat) (ht : t < (decl.recFieldsOf c0).length),
        let entry := (decl.recFieldsOf c0)[t]
        let ty := curriedPi H M v_ind ((fields.take entry.1).reverse ++ ps.reverse)
          entry.2.1 fun ρ' =>
          let xs := (ρ'.take entry.2.1.length).reverse
          foldApps H ([motive].getD entry.2.2.1 H.empty)
            (entry.2.2.2.map (evalExpr H M v_ind ρ') ++
              [foldApps H (fields.getD entry.1 H.empty) xs])
        H.mem (rcs[t]'(by simp [rcs, ht])) (H.car ty) := by
      intro t ht
      let entry := (decl.recFieldsOf c0)[t]
      let prevRev := nrRev.drop (c0.fields.length - entry.1)
      obtain ⟨_, _, hparse⟩ := recFieldsOf_spec decl c0 t ht
      obtain ⟨hjLt, _, _, _, _⟩ := parseRecField_spec hparse
      have hgetDJ : decl.types.getD entry.2.2.1 ⟨.anonymous, [], []⟩ = decl.types[entry.2.2.1] := by
        rw [List.getD, List.getElem?_eq_getElem hjLt, Option.getD_some]
      obtain ⟨hDom, hRecStep⟩ :=
        recField_recArgs_sound hcl huses hM hsub hwfb hlenInd hok hd0 hci0 ht hps hfs
      have hnrEq : packNR H M decl v_ind psCanon.reverse c0 fields = nrRev := hpackNR
      have hLamEq : rcs[t]'(by simp [rcs, ht]) =
          curriedLam H M v_ind ((fields.take entry.1).reverse ++ ps.reverse) entry.2.1 fun ρ' =>
            let xs := canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
              (ρ'.take entry.2.1.length).reverse
            @dite _ (∃ (ht' : t < (decl.recFieldsOf c0).length),
                IsCanonTuple H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs)
              (Classical.propDecidable _)
              (fun h => recPropNode H M decl v_ind psCanon.reverse [minor]
                (ch t (Classical.choose h) xs (Classical.choose_spec h)))
              (fun _ => H.empty) := by
        have hget : rcs[t]'(by simp [rcs, ht]) =
            curriedLam H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 fun ρ' =>
              let xs := canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
                (ρ'.take entry.2.1.length).reverse
              @dite _ (∃ (ht' : t < (decl.recFieldsOf c0).length),
                  IsCanonTuple H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs)
                (Classical.propDecidable _)
                (fun h => recPropNode H M decl v_ind psCanon.reverse [minor]
                  (ch t (Classical.choose h) xs (Classical.choose_spec h)))
                (fun _ => H.empty) := by
          simp only [rcs, List.getElem_mapIdx, entry, prevRev]
        rw [hget]; symm
        apply curriedLam_congr_tele
        · intro k hk xs hxs
          have h := hDom k hk xs xs hxs
          have h1 := h.2.1; rw [hnrEq] at h1
          rw [← List.append_assoc, ← List.append_assoc]; exact h1
        · intro xs hxs
          have h1 : ((xs.reverse ++ ((fields.take entry.1).reverse ++ ps.reverse)).take
              entry.2.1.length).reverse = xs := by rw [← hxs.length_left, take_reverse_append_len]
          have h2 : ((xs.reverse ++ (prevRev ++ psCanon.reverse)).take
              entry.2.1.length).reverse = xs := by rw [← hxs.length_left, take_reverse_append_len]
          rw [h1, h2]
        · intro k hk xs hxs
          have h := hDom k hk xs xs hxs
          rw [← List.append_assoc]; exact h.2.2
      rw [hLamEq]
      have hLamS := curriedLam_sEq_curriedPi (H := H) (M := M) (v := v_ind)
        (ρ1 := (fields.take entry.1).reverse ++ ps.reverse)
        (ρ2 := (fields.take entry.1).reverse ++ ps.reverse)
        (tele := entry.2.1)
        (ty := fun ρ' =>
          let xs := (ρ'.take entry.2.1.length).reverse
          foldApps H ([motive].getD entry.2.2.1 H.empty)
            (entry.2.2.2.map (evalExpr H M v_ind ρ') ++
              [foldApps H (fields.getD entry.1 H.empty) xs]))
        (body1 := fun ρ' =>
          let xs := canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
            (ρ'.take entry.2.1.length).reverse
          @dite _ (∃ (ht' : t < (decl.recFieldsOf c0).length),
              IsCanonTuple H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs)
            (Classical.propDecidable _)
            (fun h => recPropNode H M decl v_ind psCanon.reverse [minor]
              (ch t (Classical.choose h) xs (Classical.choose_spec h)))
            (fun _ => H.empty))
        (body2 := fun ρ' =>
          let xs := canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
            (ρ'.take entry.2.1.length).reverse
          @dite _ (∃ (ht' : t < (decl.recFieldsOf c0).length),
              IsCanonTuple H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs)
            (Classical.propDecidable _)
            (fun h => recPropNode H M decl v_ind psCanon.reverse [minor]
              (ch t (Classical.choose h) xs (Classical.choose_spec h)))
            (fun _ => H.empty))
        (fun xs1 xs2 hxs => by
          obtain ⟨hCanTuple, hCanEq12, hIdx1, hIdx2, hAppEq⟩ := hRecStep xs1 xs2 hxs
          rw [hnrEq] at hCanTuple hCanEq12 hIdx1 hIdx2
          rw [hgetDJ] at hIdx1 hIdx2
          let xsCan := canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs1
          have hIdx12 : TeleRel H M v_ind ps.reverse ps.reverse decl.types[entry.2.2.1].indices
              (entry.2.2.2.map (evalExpr H M v_ind
                (xs1.reverse ++ (fields.take entry.1).reverse ++ ps.reverse)))
              (entry.2.2.2.map (evalExpr H M v_ind
                (xs2.reverse ++ (fields.take entry.1).reverse ++ ps.reverse))) :=
            teleRel_trans hIdx1 (hCanEq12.symm ▸ hIdx2.symm)
          have hMotiveEq := motiveTele_sEq huses hwfb.wf hlen hBelim hps hms hjLt hIdx12 hAppEq
          have hAppEmpty : foldApps H (fields.getD entry.1 H.empty) xs1 = H.empty := by
            have hS := (indFamilyX_eq_and_isSetoid hcl huses hM hwfb hlenInd hok hjLt hps hIdx12).2
            have hm := hS.sEq_mem_left hAppEq
            dsimp only [indFamilyX] at hm; rw [ite_eq_left hlev0] at hm
            unfold propOfPred at hm; split at hm
            · rw [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid,
                H.mem_singleton] at hm; exact hm
            · rw [SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at hm
              exact False.elim (H.not_mem_empty _ hm)
          have hRecVal := recPropNode_sEq hcl huses hM hsub hwfb hlen hok hBelim hlev0
            hps hms hmns (ch t ht xsCan hCanTuple) (hd := hjLt) hIdx12
            (by rw [canonTele_eq_of_teleRel hIdx1, hgetDJ])
          have htk1 : ((xs1.reverse ++ ((fields.take entry.1).reverse ++ ps.reverse)).take
              entry.2.1.length).reverse = xs1 := by rw [← hxs.length_left, take_reverse_append_len]
          have htk2 : ((xs2.reverse ++ ((fields.take entry.1).reverse ++ ps.reverse)).take
              entry.2.1.length).reverse = xs2 := by rw [← hxs.length_right, take_reverse_append_len]
          dsimp only
          rw [htk1, htk2, ← List.append_assoc, ← List.append_assoc]
          refine ⟨hMotiveEq.1, hMotiveEq.2.2, ?_⟩
          rw [← hCanEq12, dite_eq_left ⟨ht, hCanTuple⟩, hAppEmpty]
          exact hRecVal)
        (fun k hk xs1 xs2 hxs => by
          have h := hDom k hk xs1 xs2 hxs
          rw [← List.append_assoc, ← List.append_assoc]; exact ⟨h.1, h.2.2⟩)
      exact hLamS.2.1.sEq_mem_left hLamS.2.2
    obtain ⟨hCombTM, hRetMinor⟩ := minorBase_teleMem_and_ret huses hwfb.wf hlen hd0 hci0
      hps (by simp [hts]) hfs (by simp [rcs, c0, it0]) hihsMem
    have hMlen1 : decl.types.length = 1 := by simp [hts]
    have hRetEq : evalExpr H (addInductInterp H M decl) v_rec
        ((fields ++ rcs).reverse ++ motive :: ps.reverse)
        (VExpr.apps (.bvar ((decl.recFieldsOf c0).length + c0.fields.length + (1 - 1 - 0)))
          (c0.indices.map (fun idx =>
            ((decl.shiftRec idx).liftN 1 c0.fields.length).liftN (decl.recFieldsOf c0).length 0) ++
           [VExpr.apps (.const c0.name decl.indLvlsInRec)
             (VExpr.bvars decl.numParams ((decl.recFieldsOf c0).length + c0.fields.length + 1) ++
              VExpr.bvars c0.fields.length (decl.recFieldsOf c0).length)])) =
        foldApps H motive (idxs ++ [H.empty]) := by
      have h0 : evalExpr H (addInductInterp H M decl) v_rec
          ((fields ++ rcs).reverse ++ motive :: ps.reverse)
          (VExpr.apps (.bvar ((decl.recFieldsOf c0).length + c0.fields.length + (1 - 1 - 0)))
            (c0.indices.map (fun idx =>
              ((decl.shiftRec idx).liftN 1 c0.fields.length).liftN
                (decl.recFieldsOf c0).length 0) ++
             [VExpr.apps (.const c0.name decl.indLvlsInRec)
               (VExpr.bvars decl.numParams
                  ((decl.recFieldsOf c0).length + c0.fields.length + 1) ++
                VExpr.bvars c0.fields.length (decl.recFieldsOf c0).length)])) =
          foldApps H motive
            (c0.indices.map (evalExpr H M v_ind (fields.reverse ++ ps.reverse)) ++ [H.empty]) := by
        simpa only [hMlen1, List.reverse_singleton, List.singleton_append,
          List.getD_cons_zero, ite_eq_left hlev0, c0, it0] using hRetMinor
      rw [h0]
      have hPackC := ctor_pack_sound hcl huses hM hsub hwfb hlenInd hok hd0 hci0 hps hfs
      have hCIdxsNo := (hwfb.wf.ctors_wf it0 (List.getElem_mem hd0) c0 (List.getElem_mem hci0)).2.1
      have hCIdxsMap : c0.indices.map (evalExpr H M_ind v_ind (fields.reverse ++ ps.reverse)) =
          c0.indices.map (evalExpr H M v_ind (fields.reverse ++ ps.reverse)) :=
        List.map_congr_left fun e he => evalExpr_addIndTypesInterp_noOcc v_ind _ (hCIdxsNo e he)
      have hSameCan : canonTele H M v_ind ps.reverse it0.indices
          (c0.indices.map (evalExpr H M v_ind (fields.reverse ++ ps.reverse))) =
          canonTele H M v_ind ps.reverse it0.indices idxs := by
        have h1 := hPackC.2.2.1
        rw [hCIdxsMap, hpackNR] at h1
        exact h1.trans hidxsEq
      have hCIdxsRel : TeleRel H M v_ind ps.reverse ps.reverse it0.indices
          (c0.indices.map (evalExpr H M v_ind (fields.reverse ++ ps.reverse)))
          (c0.indices.map (evalExpr H M v_ind (fields.reverse ++ ps.reverse))) :=
        ctor_indices_teleRel hcl huses hM hwfb hlenInd hok hd0 hci0 hps hfs
      have hwMem : H.mem H.empty (H.car (indFamilyX H M decl 0 us_ind ps.reverse
          (c0.indices.map (evalExpr H M v_ind (fields.reverse ++ ps.reverse))).reverse)) := by
        have h2 := hPackC.2.2.2.2
        rw [ite_eq_left hlev0] at h2
        rw [← hCIdxsMap, h2.2, SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid,
          H.mem_singleton]
      have hMM := motive_eq_of_same_canon_mc hcl huses hM hwfb hlen hok hBelim hps hms hd0
        hCIdxsRel (hit0.symm ▸ hidxs) hSameCan hwMem
      simpa only [List.getD_cons_zero] using hMM
    have hCombTM' : TeleMem H (addInductInterp H M decl) v_rec (motive :: ps.reverse)
        ((c0.fields.mapIdx fun i fi => (decl.shiftRec fi).liftN 1 i) ++
          ((decl.recFieldsOf c0).mapIdx fun t entry =>
            (decl.ihBase c0.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN t 0))
        (fields ++ rcs) := by
      simpa only [hMlen1, List.reverse_singleton, List.singleton_append] using hCombTM
    rw [hUnf]
    rcases hmin0 (fields ++ rcs) hCombTM' hRetEq with hEq | ⟨hEmp, _⟩
    · rw [hEq]
      have hlt0 : curIdx < c0.fields.length := by simpa only [c0, it0, hc0] using hlt
      have hfl : fields.length = c0.fields.length := unpackFields_length H M decl v_ind
        psCanon.reverse c0 nrRev (fun _ _ _ => H.empty)
      rw [List.getD, List.getElem?_append_left (by rw [hfl]; exact hlt0),
        List.getElem?_eq_getElem (by rw [hfl]; exact hlt0), Option.getD_some]
      have hctxP1 : CtxRel H M_ind v_ind decl.params.reverse ps.reverse ps.reverse := by
        have h0 := (teleRel_congr_M (M1 := M) (M2 := M_ind) (fun e he ρ =>
          (evalExpr_addIndTypesInterp_noOcc v_ind ρ (hParamsNo e he)).symm) hps).toCtxRel .nil
        simpa [List.append_nil] using h0
      obtain ⟨hSF, hEqF⟩ := teleRel_getElem_sEq hfs curIdx hlt0
      have hMemF : H.mem (fields[curIdx]'(by rw [hfl]; exact hlt0))
          (H.car (evalExpr H M_ind v_ind ((fields.take curIdx).reverse ++ ps.reverse)
            (c0.fields[curIdx]'hlt0))) := by
        have h1 := hSF.sEq_mem_left hEqF
        rwa [List.getD, List.getElem?_eq_getElem (by rw [hfl]; exact hlt0), Option.getD_some] at h1
      obtain ⟨hiS, hBuS, hUmem, _⟩ := vCtorFieldsWFB_mem_USetoid hcl1 hMind hctorsWfb.1 curIdx
        hlt0 hctxP1 (teleRel_take hfs)
      have hZeroEval : (c0.fieldSorts[curIdx]'hiS).eval v_ind = 0 := by
        have hget : c.fieldSorts.getD curIdx .zero = c0.fieldSorts[curIdx]'hiS := by
          rw [← hc0, List.getD, List.getElem?_eq_getElem hiS, Option.getD_some]
        rw [← hget]; exact hZeroSort v_ind
      have hU0 : H.USetoid ((c0.fieldSorts[curIdx]'hiS).eval v_ind) hBuS =
          H.USetoid 0 H.inBound_zero := by congr 1
      rw [hU0, H.mem_USetoid_zero, H.mem_propSet] at hUmem
      rcases hUmem with hF | hT
      · rw [hF, SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at hMemF
        exact False.elim (H.not_mem_empty _ hMemF)
      · rw [hT, SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton] at hMemF
        exact hMemF
    · exact hEmp

private theorem oneCtor_ind_isDiscrete {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {it : VInductType}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hts : decl.types = [it])
    {us : List Nat} {ps idxs : List H.Val} {ici : VConstant}
    (hI : (decl.addInduct env).constants it.name = some ici)
    (hlen : us.length = ici.uvars)
    (hokI : (addInductBudget (InBound := InBound) bud decl okInd).okConst it.name us)
    (hp : ps.length = decl.numParams) (hi : idxs.length = it.indices.length) :
    H.IsDiscrete (foldApps H ((addInductInterp H M decl).val it.name us) (ps ++ idxs)) := by
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  have hd0 : 0 < decl.types.length := by rw [hts]; exact Nat.zero_lt_one
  have hit0 : decl.types[0]'hd0 = it := by simp [hts]
  have hMind := envModel_addIndTypes_final hcl huses hM hwfb
  have hNotCtor0 : it.name ∉ decl.types.flatMap fun it' => it'.ctors.map VInductCtor.name := by
    have hnd := hwfb.wf.names_nodup
    simp only [VInductDecl.allDeclaredNames, List.nodup_append] at hnd
    intro hm
    exact hnd.1.2.2 it.name
      (List.mem_map.mpr ⟨it, by rw [hts]; exact List.mem_cons_self, rfl⟩) it.name hm rfl
  have hIndNotRec : it.name ∉ decl.types.map fun it' => it'.name.mkRec := by
    have h0 := ind_not_rec_name hwfb.wf hd0; rwa [hit0] at h0
  have hILook : (decl.addInduct env).constants it.name =
      some ⟨decl.uvars, decl.indTypeExpr it⟩ := by
    have h0 := (addInduct_const_lookup hwfb.wf).1 0 hd0; rwa [hit0] at h0
  rw [hILook] at hI; cases hI
  have hokInd : okInd us := by
    have h1 : decl.indNames.contains it.name = true :=
      List.contains_iff_mem.mpr (List.mem_map.mpr ⟨it, by rw [hts]; exact List.mem_cons_self, rfl⟩)
    simpa only [addInductBudget, h1, Bool.true_or, ↓reduceIte] using hokI
  by_cases hEmp : foldApps H ((addInductInterp H M decl).val it.name us) (ps ++ idxs) = H.empty
  · rw [hEmp]; exact isDiscrete_empty H
  · have hValEq : (addInductInterp H M decl).val it.name us = M_ind.val it.name us :=
      (addInductInterp_not_rec hIndNotRec).trans (addCtorsInterp_not_ctor hNotCtor0)
    rw [hValEq] at hEmp ⊢
    have hIndOk := hMind.consts_ok it.name ⟨decl.uvars, decl.indTypeExpr it⟩ us
      (by have h0 := addIndTypes_lookup_getElem hwfb.wf hd0; rwa [hit0] at h0) hlen
      (by
        have h1 : decl.indNames.contains it.name = true :=
          List.contains_iff_mem.mpr
            (List.mem_map.mpr ⟨it, by rw [hts]; exact List.mem_cons_self, rfl⟩)
        simpa only [addIndTypesBudget, h1, ↓reduceIte] using hokInd)
    have hParamsNo := decl_params_hasIndOcc_false huses hwfb.wf
    have hItDNo := decl_indices_hasIndOcc_false huses hwfb.wf it
      (by rw [hts]; exact List.mem_cons_self)
    have hTyEq : evalExpr H M_ind (fun i => us.getD i 0) [] (decl.indTypeExpr it) =
        evalExpr H M (fun i => us.getD i 0) []
          (VExpr.foralls (decl.params ++ it.indices) (.sort decl.level)) := by
      unfold VInductDecl.indTypeExpr
      rw [evalExpr_foralls, evalExpr_foralls]
      have hgen : ∀ (ts : List VExpr) (ρ : List H.Val),
          (∀ A ∈ ts, decl.hasIndOcc A = false) →
          curriedPi H M_ind (fun i => us.getD i 0) ρ ts
            (fun ρ' => evalExpr H M_ind (fun i => us.getD i 0) ρ' (.sort decl.level)) =
          curriedPi H M (fun i => us.getD i 0) ρ ts
            (fun ρ' => evalExpr H M (fun i => us.getD i 0) ρ' (.sort decl.level)) := by
        intro ts; induction ts with
        | nil => intro _ _; rfl
        | cons A rs ih =>
          intro ρ hno
          dsimp only [curriedPi, M_ind]
          rw [evalExpr_addIndTypesInterp_noOcc _ ρ (hno A List.mem_cons_self)]
          congr 1; funext x; exact ih (x :: ρ) (fun B hB => hno B (List.mem_cons_of_mem A hB))
      exact hgen (decl.params ++ it.indices) [] (fun A hA => by
        rcases List.mem_append.mp hA with h1 | h2
        · exact hParamsNo A h1
        · exact hItDNo A h2)
    dsimp only at hIndOk
    rw [hTyEq] at hIndOk
    have hTM := foldApps_ne_empty_teleMem (by simp [hp, hi, VInductDecl.numParams])
      hIndOk.1 hIndOk.2 hEmp
    have hTR := teleMem_to_teleRel hIndOk.1 hTM
    have hHead : M_ind.val it.name us =
        curriedLam H M (fun i => us.getD i 0) [] (decl.params ++ it.indices) fun fullRev =>
          indFamilyX H M decl 0 us (fullRev.drop it.indices.length)
            (fullRev.take it.indices.length) := by
      have hf0 := findIndIdx_getElem hwfb.wf hd0
      rw [hit0] at hf0
      dsimp only [M_ind, addIndTypesInterp]
      rw [hf0]; dsimp only; rw [List.getElem?_eq_getElem hd0, hit0]
    rw [hHead, foldApps_curriedLam H M (fun i => us.getD i 0) hTR]
    exact isDiscrete_indFamilyX M decl 0 us _ _

/-! ## 2. `oneCtorProjSem_addInduct` -/

/-- Preservation and extension of `OneCtorProjSem` across ANY well-formed inductive declaration! -/
theorem oneCtorProjSem_addInduct {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (h1c : OneCtorProjSem H bud env M oc)
    (hdom : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx →
      (env.constants I).isSome = true ∧ (env.constants I.mkRec).isSome = true) :
    OneCtorProjSem H (addInductBudget (InBound := InBound) bud decl okInd) (decl.addInduct env)
      (addInductInterp H M decl)
      (fun I np ni nf nrecs curIdx =>
        oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct decl) I np ni nf nrecs curIdx) := by
  let env' := decl.addInduct env
  let bud' := addInductBudget (InBound := InBound) bud decl okInd
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  let M_ctors := addCtorsInterp H M M_ind decl
  let M_rec := addInductInterp H M decl
  have hle := VInductDecl.le_addInduct hwfb.wf
  have hOld : OneCtorProjSem H bud' env' M_rec oc := by
    refine oneCtorProjSem_mono huses h1c hdom ?_ ?_ ?_
    · intro c hc; cases h0 : env.constants c with
      | none => simp [h0] at hc
      | some ci => exact hle.1 c ci h0
    · intro c us hc
      apply addInductInterp_old
      intro hm; rw [hwfb.wf.names_fresh c hm] at hc; cases hc
    · intro c us hc hok
      have hnot : c ∉ decl.allDeclaredNames := fun hm => by
        rw [hwfb.wf.names_fresh c hm] at hc; cases hc
      simp only [VInductDecl.allDeclaredNames, List.mem_append, not_or] at hnot
      have h1 : decl.indNames.contains c = false := by
        cases h : decl.indNames.contains c with
        | false => rfl
        | true => exact False.elim (hnot.1.1 (List.contains_iff_mem.mp h))
      have h2 : (decl.types.flatMap fun it =>
          it.ctors.map VInductCtor.name).contains c = false := by
        cases h : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c with
        | false => rfl
        | true => exact False.elim (hnot.1.2 (List.contains_iff_mem.mp h))
      have h3 : (decl.types.map fun it => it.name.mkRec).contains c = false := by
        cases h : (decl.types.map fun it => it.name.mkRec).contains c with
        | false => rfl
        | true => exact False.elim (hnot.2 (List.contains_iff_mem.mp h))
      simpa only [bud', addInductBudget, h1, h2, h3, Bool.or_self, Bool.false_eq_true,
        ↓reduceIte] using hok
  intro I np ni nf nrecs curIdx hmem
  rcases hmem with hOldM | hNew
  · exact hOld hOldM
  · obtain ⟨it, c, hts, hcs, rfl, rfl, rfl, rfl, rfl, hlt, hNoOcc, hElim⟩ := hNew
    have hd0 : 0 < decl.types.length := by rw [hts]; exact Nat.zero_lt_one
    have hit0 : decl.types[0]'hd0 = it := by simp [hts]
    have hci0 : 0 < (decl.types[0]'hd0).ctors.length := by rw [hit0, hcs]; exact Nat.zero_lt_one
    have hc0 : (decl.types[0]'hd0).ctors[0]'hci0 = c := by simp [hts, hcs]
    have hM_rec := envModel_addInduct (okInd := okInd) hcl huses hM hsub hwfb
    have hMind := envModel_addIndTypes_final hcl huses hM hwfb
    have hNotCtor0 : it.name ∉ decl.types.flatMap fun it' => it'.ctors.map VInductCtor.name := by
      have hnd := hwfb.wf.names_nodup
      simp only [VInductDecl.allDeclaredNames, List.nodup_append] at hnd
      intro hm
      exact hnd.1.2.2 it.name
        (List.mem_map.mpr ⟨it, by rw [hts]; exact List.mem_cons_self, rfl⟩) it.name hm rfl
    have hIndNotRec : it.name ∉ decl.types.map fun it' => it'.name.mkRec := by
      have h0 := ind_not_rec_name hwfb.wf hd0; rwa [hit0] at h0
    refine ⟨hlt, ?_, ?_⟩
    · intro us ps idxs ici hI hlen hokI hp hi
      exact oneCtor_ind_isDiscrete hcl huses hM hwfb hts hI hlen hokI hp hi
    · -- Recursor extraction contract for `it.name.mkRec`:
      intro us_rec rci hRec hlen hokRec
      have hRecLook : env'.constants it.name.mkRec =
          some ⟨decl.recUvars, decl.recTypeExpr 0 it⟩ := by
        have h0 := (addInduct_const_lookup hwfb.wf).2.2 0 hd0; rwa [hit0] at h0
      rw [hRecLook] at hRec; cases hRec
      have hokParts : okInd (usIndOfRec decl us_rec) ∧ InBound (elimUnivOfRec decl us_rec) := by
        have h1 : decl.indNames.contains it.name.mkRec = false := by
          rw [← findIndIdx_none_iff]
          cases h0 : decl.findIndIdx it.name.mkRec with
          | none => rfl
          | some d' =>
            obtain ⟨hd', hnm'⟩ := findIndIdx_some_getElem decl it.name.mkRec h0
            exact False.elim (ind_not_rec_name hwfb.wf hd'
              (List.mem_map.mpr ⟨it, by rw [hts]; exact List.mem_cons_self, hnm'.symm⟩))
        have h2 : (decl.types.flatMap fun it' =>
            it'.ctors.map VInductCtor.name).contains it.name.mkRec = false := by
          cases h0 : (decl.types.flatMap fun it' =>
              it'.ctors.map VInductCtor.name).contains it.name.mkRec with
          | false => rfl
          | true =>
            have hm := List.contains_iff_mem.mp h0
            obtain ⟨it', hit', hc'⟩ := List.mem_flatMap.mp hm
            obtain ⟨d', hd', rfl⟩ := List.mem_iff_getElem.mp hit'
            obtain ⟨ci', hci', hEq⟩ := List.mem_iff_getElem.mp hc'
            simp only [List.length_map] at hci'; simp only [List.getElem_map] at hEq
            exact False.elim (ctor_not_rec_name hwfb.wf hd' hci'
              (List.mem_map.mpr ⟨it, by rw [hts]; exact List.mem_cons_self, hEq.symm⟩))
        have h3 : (decl.types.map fun it' => it'.name.mkRec).contains it.name.mkRec = true :=
          List.contains_iff_mem.mpr
            (List.mem_map.mpr ⟨it, by rw [hts]; exact List.mem_cons_self, rfl⟩)
        simpa only [bud', addInductBudget, h1, h2, h3, Bool.or_self, Bool.false_eq_true,
          ↓reduceIte] using hokRec
      let paramsRec := decl.params.map decl.shiftRec
      let motive0 := decl.motiveBase it
      let rPre := paramsRec ++ [motive0]
      let mTele := (c.fields.mapIdx fun i fi => (decl.shiftRec fi).liftN 1 i) ++
        ((decl.recFieldsOf c).mapIdx fun t entry =>
          (decl.ihBase c.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN t 0)
      let mRet := VExpr.apps (.bvar ((decl.recFieldsOf c).length + c.fields.length + (1 - 1 - 0)))
        (c.indices.map (fun idx =>
          ((decl.shiftRec idx).liftN 1 c.fields.length).liftN (decl.recFieldsOf c).length 0) ++
         [VExpr.apps (.const c.name decl.indLvlsInRec)
           (VExpr.bvars decl.numParams ((decl.recFieldsOf c).length + c.fields.length + 1) ++
            VExpr.bvars c.fields.length (decl.recFieldsOf c).length)])
      let shiftedIdxs := it.indices.mapIdx fun j idx => (decl.shiftRec idx).liftN (1 + 1) j
      let majorTy := VExpr.apps (.const it.name decl.indLvlsInRec)
        (VExpr.bvars decl.numParams (it.indices.length + 1 + 1) ++ VExpr.bvars it.indices.length 0)
      let rPost := shiftedIdxs ++ [majorTy]
      let rRet := VExpr.apps (.bvar (1 + it.indices.length + 1 + (1 - 1 - 0)))
        (VExpr.bvars it.indices.length 1 ++ [.bvar 0])
      have hTyEq : decl.recTypeExpr 0 it =
          VExpr.foralls (rPre ++ [VExpr.foralls mTele mRet] ++ rPost) rRet := by
        unfold VInductDecl.recTypeExpr VInductDecl.motiveTele VInductDecl.minorTele
          VInductDecl.minorBase
        simp [hts, hcs, VInductDecl.allCtors, VInductDecl.allCtors.go, VExpr.liftN_zero,
          rPre, paramsRec, motive0, mTele, mRet, rPost, shiftedIdxs, majorTy, rRet,
          List.append_assoc]
      have hPostNo0 : (VExpr.foralls rPost rRet).hasBVar 0 = false := by
        apply hasBVar_foralls_false
        · intro j hj
          simp only [rPost, List.length_append, List.length_singleton, shiftedIdxs,
            List.length_mapIdx] at hj
          by_cases hlt' : j < it.indices.length
          · rw [List.getElem_append_left (by simp [shiftedIdxs, hlt'])]
            simp only [shiftedIdxs, List.getElem_mapIdx, Nat.zero_add]
            exact hasBVar_liftN_in_gap _ 2 j j (Nat.le_refl _) (by omega)
          · have hjEq : j = it.indices.length := by omega
            subst hjEq
            rw [List.getElem_append_right (by simp [shiftedIdxs])]
            simp only [shiftedIdxs, List.length_mapIdx, Nat.sub_self, List.getElem_singleton,
              Nat.zero_add]
            apply hasBVar_apps_false rfl
            intro a ha
            rcases List.mem_append.mp ha with h1 | h2
            · exact hasBVar_bvars_false _ _ _ (Or.inl (by omega)) a h1
            · exact hasBVar_bvars_false _ _ _ (Or.inr (by omega)) a h2
        · simp only [rPost, List.length_append, List.length_singleton, shiftedIdxs,
            List.length_mapIdx, Nat.zero_add]
          apply hasBVar_apps_false
          · simp only [VExpr.hasBVar, beq_eq_false_iff_ne]; omega
          · intro a ha
            rcases List.mem_append.mp ha with h1 | h2
            · exact hasBVar_bvars_false _ _ _ (Or.inr (by omega)) a h1
            · simp only [List.mem_singleton] at h2; subst h2
              simp [VExpr.hasBVar]
      refine ⟨rPre, rPost, mTele, mRet, rRet, hTyEq,
        by simp [rPre, paramsRec, VInductDecl.numParams],
        by simp [rPost, shiftedIdxs], by simp [mTele], ?_, ?_⟩
      · intro ps' mot x y
        exact evalExpr_bvar_unused H M_rec (fun i => us_rec.getD i 0) (VExpr.foralls rPost rRet)
          [] (mot :: ps') x y hPostNo0
      · intro ps idxs motive minor major hp hi htm hmin
        let us_ind := usIndOfRec decl us_rec
        let v_ind := fun i => us_ind.getD i 0
        let v_rec := fun i => us_rec.getD i 0
        have hRecOk := hM_rec.consts_ok it.name.mkRec ⟨decl.recUvars, decl.recTypeExpr 0 it⟩
          us_rec hRecLook hlen hokRec
        dsimp only at hRecOk
        rw [hTyEq] at hRecOk
        have hTR := teleMem_to_teleRel hRecOk.1 htm
        have hFullNoRec : ∀ A ∈ rPre ++ [VExpr.foralls mTele mRet] ++ rPost,
            A.hasConst (fun n =>
              (decl.types.map fun it' => it'.name.mkRec).contains n) = false := by
          have h0 := recTypeExpr_noRec huses hwfb.wf hd0
          rw [hit0, hTyEq] at h0
          exact (hasConst_foralls_false h0).1
        have hTRc : TeleRel H M_ctors v_rec [] [] (rPre ++ [VExpr.foralls mTele mRet] ++ rPost)
            (ps ++ [motive, minor] ++ idxs ++ [major])
            (ps ++ [motive, minor] ++ idxs ++ [major]) :=
          teleRel_congr_M (fun A hA ρ' => evalExpr_addInductInterp_noRec v_rec ρ' (hFullNoRec A hA))
            hTR
        have hAssocTele : rPre ++ [VExpr.foralls mTele mRet] ++ rPost =
            (paramsRec ++ decl.motiveTele ++ decl.minorTele) ++ (shiftedIdxs ++ [majorTy]) := by
          unfold VInductDecl.motiveTele VInductDecl.minorTele VInductDecl.minorBase
          simp [hts, hcs, VInductDecl.allCtors, VInductDecl.allCtors.go, VExpr.liftN_zero,
            rPre, paramsRec, motive0, mTele, mRet, rPost, List.append_assoc]
        have hAssocArgs : ps ++ [motive, minor] ++ idxs ++ [major] =
            (ps ++ [motive] ++ [minor]) ++ (idxs ++ [major]) := by simp [List.append_assoc]
        rw [hAssocTele, hAssocArgs] at hTRc
        obtain ⟨pmn1, pmn2, im1, im2, hsp1, hsp2, hpmn, him⟩ := hTRc.split_append
        have hPmnLen : (ps ++ [motive] ++ [minor]).length =
            (paramsRec ++ decl.motiveTele ++ decl.minorTele).length := by
          simp [paramsRec, VInductDecl.motiveTele, VInductDecl.minorTele, hts, hcs,
            VInductDecl.allCtors, VInductDecl.allCtors.go, hp, VInductDecl.numParams]
        have hpmnEq1 : pmn1 = ps ++ [motive] ++ [minor] :=
          List.append_inj_left hsp1.symm (by rw [hpmn.length_left, hPmnLen])
        have hpmnEq2 : pmn2 = ps ++ [motive] ++ [minor] :=
          List.append_inj_left hsp2.symm (by rw [hpmn.length_right, hPmnLen])
        have himEq1 : im1 = idxs ++ [major] :=
          List.append_inj_right hsp1.symm (by rw [hpmn.length_left, hPmnLen])
        have himEq2 : im2 = idxs ++ [major] :=
          List.append_inj_right hsp2.symm (by rw [hpmn.length_right, hPmnLen])
        rw [hpmnEq1, hpmnEq2] at hpmn him; rw [himEq1, himEq2] at him
        obtain ⟨ps1, ps2, ms1, ms2, mns1, mns2, h1, h2, hpsM, hms, hmns⟩ :=
          split_recPrefix huses hwfb.wf hlen hpmn
        have hpsEq1 : ps1 = ps := List.append_inj_left (by simpa [List.append_assoc] using h1.symm)
          (by rw [hpsM.length_left, hp]; rfl)
        have hpsEq2 : ps2 = ps := List.append_inj_left (by simpa [List.append_assoc] using h2.symm)
          (by rw [hpsM.length_right, hp]; rfl)
        have hmsEq1 : ms1 = [motive] := by
          have h := List.append_inj_right (by simpa [List.append_assoc] using h1.symm)
            (by rw [hpsM.length_left, hp]; rfl)
          exact List.append_inj_left h (by simp [hms.length_left, VInductDecl.motiveTele, hts])
        have hmsEq2 : ms2 = [motive] := by
          have h := List.append_inj_right (by simpa [List.append_assoc] using h2.symm)
            (by rw [hpsM.length_right, hp]; rfl)
          exact List.append_inj_left h (by simp [hms.length_right, VInductDecl.motiveTele, hts])
        have hmnsEq1 : mns1 = [minor] := by
          have h := List.append_inj_right (by simpa [List.append_assoc] using h1.symm)
            (by rw [hpsM.length_left, hp]; rfl)
          rw [hmsEq1] at h; exact List.append_cancel_left h
        have hmnsEq2 : mns2 = [minor] := by
          have h := List.append_inj_right (by simpa [List.append_assoc] using h2.symm)
            (by rw [hpsM.length_right, hp]; rfl)
          rw [hmsEq2] at h; exact List.append_cancel_left h
        rw [hpsEq1, hpsEq2] at hpsM hms hmns; rw [hmsEq1, hmsEq2] at hms hmns
        rw [hmnsEq1, hmnsEq2] at hmns
        rw [List.append_nil] at him
        obtain ⟨is1, is2, mj1, mj2, his1, his2, hisRel, hmjRel⟩ := him.split_append
        have hisEq1 : is1 = idxs := List.append_inj_left his1.symm
          (by rw [hisRel.length_left, hi]; simp [shiftedIdxs])
        have hisEq2 : is2 = idxs := List.append_inj_left his2.symm
          (by rw [hisRel.length_right, hi]; simp [shiftedIdxs])
        have hmjEq1 : mj1 = [major] := List.append_inj_right his1.symm
          (by rw [hisRel.length_left, hi]; simp [shiftedIdxs])
        have hmjEq2 : mj2 = [major] := List.append_inj_right his2.symm
          (by rw [hisRel.length_right, hi]; simp [shiftedIdxs])
        rw [hisEq1, hisEq2] at hisRel hmjRel; rw [hmjEq1, hmjEq2] at hmjRel
        have hI_meta := decl_indices_levelWF_and_indOnly huses hwfb.wf hd0
        have hItDNo := decl_indices_hasIndOcc_false huses hwfb.wf it
          (by rw [hts]; exact List.mem_cons_self)
        have hidxsM : TeleRel H M v_ind ps.reverse ps.reverse it.indices idxs idxs := by
          have hrev : (ps ++ [motive] ++ [minor]).reverse = [minor, motive] ++ ps.reverse := by
            simp [List.reverse_append]
          rw [hrev] at hisRel
          have hmapEq : shiftedIdxs = (it.indices.map decl.shiftRec).mapIdx
              (fun j A => A.liftN ([minor, motive] : List H.Val).length
                (([] : List H.Val).length + j)) := by
            apply List.ext_getElem (by simp [shiftedIdxs])
            intro k _ _; simp [shiftedIdxs]
          rw [hmapEq] at hisRel
          have h0 := (teleRel_mapIdx_liftN_iff (H := H) (M := M_ctors) (v := v_rec)
            (tele := it.indices.map decl.shiftRec)
            (ρ1a := []) (ρ1mid := [minor, motive]) (ρ1b := ps.reverse)
            (ρ2a := []) (ρ2mid := [minor, motive]) (ρ2b := ps.reverse) rfl rfl).mp
            (by simpa only [List.nil_append] using hisRel)
          rw [List.nil_append, teleRel_shiftRec hlen (fun e he => by
            have := hI_meta e (by rwa [hit0]); exact this.1)] at h0
          exact teleRel_congr_M (fun e he ρ' =>
            (evalExpr_addCtorsInterp_indOnly hwfb.wf v_ind ρ'
              (by have := hI_meta e (by rwa [hit0]); exact this.2)).trans
              (evalExpr_addIndTypesInterp_noOcc v_ind ρ' (hItDNo e he))) h0
        have hmajMem :
            H.mem major (H.car (indFamilyX H M decl 0 us_ind ps.reverse idxs.reverse)) := by
          cases hmjRel with
          | cons _ hS hEq _ =>
            have hmem := hS.sEq_mem_left hEq
            have hEvMaj : evalExpr H M_ctors v_rec
                (idxs.reverse ++ (ps ++ [motive] ++ [minor]).reverse) majorTy =
                indFamilyX H M decl 0 us_ind ps.reverse idxs.reverse := by
              dsimp only [majorTy]
              rw [evalExpr_apps_foldApps, List.map_append, evalExpr_const_indLvlsInRec hlen,
                addCtorsInterp_not_ctor hNotCtor0]
              have hst : idxs.reverse ++ (ps ++ [motive] ++ [minor]).reverse =
                  (idxs.reverse ++ [minor, motive]) ++ ps.reverse := by
                simp [List.reverse_append, List.append_assoc]
              have hbP : (VExpr.bvars decl.numParams (it.indices.length + 1 + 1)).map
                  (evalExpr H M_ctors v_rec (idxs.reverse ++ (ps ++ [motive] ++ [minor]).reverse)) =
                  ps := by
                rw [hst]
                have h := evalExpr_bvars_slice H M_ctors v_rec
                  (pre := idxs.reverse ++ [minor, motive]) (mid := ps) (post := [])
                have hl : (idxs.reverse ++ [minor, motive]).length = it.indices.length + 1 + 1 := by
                  simp [hi]
                rw [hl, hp, List.append_nil] at h; exact h
              have hbI : (VExpr.bvars it.indices.length 0).map
                  (evalExpr H M_ctors v_rec (idxs.reverse ++ (ps ++ [motive] ++ [minor]).reverse)) =
                  idxs := by
                have h := evalExpr_bvars_slice H M_ctors v_rec (pre := []) (mid := idxs)
                  (post := (ps ++ [motive] ++ [minor]).reverse)
                simpa [hi] using h
              rw [hbP, hbI]
              have hHead : M_ind.val it.name us_ind =
                  curriedLam H M v_ind [] (decl.params ++ it.indices) fun fullRev =>
                    indFamilyX H M decl 0 us_ind (fullRev.drop it.indices.length)
                      (fullRev.take it.indices.length) := by
                have hf0 := findIndIdx_getElem hwfb.wf hd0
                rw [hit0] at hf0
                dsimp only [M_ind, addIndTypesInterp]
                rw [hf0]; dsimp only; rw [List.getElem?_eq_getElem hd0, hit0]
              rw [hHead]
              have hPI := hpsM.append (by rw [List.append_nil]; exact hidxsM)
              rw [foldApps_curriedLam H M v_ind hPI, List.append_nil, List.reverse_append,
                List.drop_left' (by rw [List.length_reverse, hi]),
                List.take_left' (by rw [List.length_reverse, hi])]
            rwa [hEvMaj] at hmem
        -- Evaluate `rRet` to `foldApps H motive (idxs ++ [major])`:
        have hEvalRRet : evalExpr H M_rec v_rec ((ps ++ [motive, minor] ++ idxs ++ [major]).reverse)
            rRet = foldApps H motive (idxs ++ [major]) := by
          dsimp only [rRet]
          rw [evalExpr_apps_foldApps, List.map_append, List.map_singleton]
          have hst : (ps ++ [motive, minor] ++ idxs ++ [major]).reverse =
              major :: idxs.reverse ++ [minor, motive] ++ ps.reverse := by
            simp [List.reverse_append, List.append_assoc]
          have hMotB : evalExpr H M_rec v_rec ((ps ++ [motive, minor] ++ idxs ++ [major]).reverse)
              (.bvar (1 + it.indices.length + 1 + (1 - 1 - 0))) = motive := by
            rw [hst]
            have hst2 : major :: idxs.reverse ++ [minor, motive] ++ ps.reverse =
                (major :: idxs.reverse ++ [minor]) ++ (motive :: ps.reverse) := by
              simp [List.append_assoc]
            rw [hst2]
            simp only [evalExpr, List.getD]
            have hL : (major :: idxs.reverse ++ [minor]).length = 1 + it.indices.length + 1 := by
              simp [hi]; omega
            rw [List.getElem?_append_right (by rw [hL]; omega), hL]
            have hz :
                1 + it.indices.length + 1 + (1 - 1 - 0) - (1 + it.indices.length + 1) = 0 := by
              omega
            rw [hz, List.getElem?_cons_zero, Option.getD_some]
          have hbI : (VExpr.bvars it.indices.length 1).map
              (evalExpr H M_rec v_rec ((ps ++ [motive, minor] ++ idxs ++ [major]).reverse)) =
              idxs := by
            rw [hst]
            have h := evalExpr_bvars_slice H M_rec v_rec (pre := [major]) (mid := idxs)
              (post := [minor, motive] ++ ps.reverse)
            simpa only [List.length_singleton, List.singleton_append, List.append_assoc, hi] using h
          have hb0 : evalExpr H M_rec v_rec ((ps ++ [motive, minor] ++ idxs ++ [major]).reverse)
              (.bvar 0) = major := by rw [hst]; rfl
          rw [hMotB, hbI, hb0]
        -- Apply `addInductInterp_rec_apply` and dispatch the 3 regimes!
        have hRecApp := addInductInterp_rec_apply hcl huses hM hwfb hlen hokParts.1 hd0
          hpsM hms hmns (hit0.symm ▸ hidxsM) hmajMem
        rw [hit0] at hRecApp
        have hRecApp' : foldApps H (M_rec.val it.name.mkRec us_rec)
            (ps ++ [motive, minor] ++ idxs ++ [major]) =
            if decl.level.eval v_ind = 0 then
              if decl.largeElim = true then
                @dite _ (Nonempty (PropNode H M decl v_ind
                    (canonTele H M v_ind [] decl.params ps).reverse 0
                    (canonTele H M v_ind ps.reverse it.indices idxs)))
                  (Classical.propDecidable _)
                  (fun h => recPropNode H M decl v_ind
                    (canonTele H M v_ind [] decl.params ps).reverse [minor] (Classical.choice h))
                  (fun _ => H.empty)
              else H.empty
            else
              @dite _ (ValidNode H M decl v_ind
                  (canonTele H M v_ind [] decl.params ps).reverse major 0
                  (canonTele H M v_ind ps.reverse it.indices idxs))
                (Classical.propDecidable _)
                (fun h => recValidNode H M decl v_ind
                  (canonTele H M v_ind [] decl.params ps).reverse [minor] major h.acc)
                (fun _ => H.empty) := by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using hRecApp
        dsimp only
        rw [hRecApp', hEvalRRet]
        by_cases hlv0 : decl.level.eval v_ind = 0
        · rw [ite_eq_left hlv0]
          have hMajEmpty : major = H.empty := by
            dsimp only [indFamilyX] at hmajMem
            rw [ite_eq_left hlv0] at hmajMem
            unfold propOfPred at hmajMem
            split at hmajMem
            · rw [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid,
                H.mem_singleton] at hmajMem
              exact hmajMem
            · rw [SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at hmajMem
              exact False.elim (H.not_mem_empty _ hmajMem)
          rw [ite_eq_left hMajEmpty]
          cases hle : decl.largeElim with
          | false => exact Or.inl rfl
          | true =>
            have hZeroSort : (c.fieldSorts.getD curIdx .zero).IsZero := by
              rcases hElim with hnz | hleF | hz
              · have := hnz v_ind; omega
              · rw [hle] at hleF; cases hleF
              · exact hz
            simp only [↓reduceIte]
            split
            · rename_i hne
              left
              exact oneCtor_propNode_extract hcl huses hM hsub hwfb hts hcs hlt hZeroSort hlen
                hokParts.1 hokParts.2 hlv0 hpsM hms hmns hidxsM (Classical.choice hne)
                (fun args ha hret => hmin args ha (by rwa [hEvalRRet, hMajEmpty]))
            · exact Or.inl rfl
        · rw [ite_eq_right hlv0]
          have hval0 : ValidNode H M decl v_ind
              (canonTele H M v_ind [] decl.params ps).reverse major 0
              (canonTele H M v_ind ps.reverse it.indices idxs) := by
            dsimp only [indFamilyX] at hmajMem
            rw [ite_eq_right hlv0, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_sep] at hmajMem
            simpa only [List.reverse_reverse, hts, List.getD_cons_zero] using hmajMem.2
          rw [dite_eq_left hval0]
          exact oneCtor_validNode_extract hcl huses hM hsub hwfb hts hcs hlt hNoOcc hlen
            hokParts.1 hokParts.2 hlv0 hpsM hms hmns hidxsM hval0
            (fun args ha hret => hmin args ha (by rwa [hEvalRRet]))

/-! ## 3. Master Cast- & Projection-Closed Model Existence -/

private theorem hasAllStdHooks_addConstRaw_nonHook_mc {InBound : Nat → Prop}
    {H : SemHierarchy InBound} {env : VEnv} {M : ConstInterp H}
    {name : VName} {ci : VConstant} {f : List Nat → H.Val}
    (h : HasAllStdHooks H env M)
    (hneEq : name ≠ vNameEq) (hneIff : name ≠ vNameIff) (hneNe : name ≠ vNameNonempty)
    (hneQ : name ≠ vNameQuot) (hneQMk : name ≠ vNameQuotMk) (hneFalse : name ≠ stdFalseName) :
    HasAllStdHooks H (env.addConstRaw name ci) (M.update name f) := by
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
  · simp only [VEnv.addConstRaw, hneEq.symm, ↓reduceIte] at hc
    obtain ⟨h1, h2⟩ := h.1 hc
    exact ⟨fun u hu S a b hS ha hb => by
        simp only [ConstInterp.update, hneEq.symm, ↓reduceIte]; exact h1 u hu S a b hS ha hb,
      by simp only [ConstInterp.update, hneEq.symm, ↓reduceIte]; exact h2⟩
  · simp only [VEnv.addConstRaw, hneIff.symm, ↓reduceIte] at hc
    intro a b ha hb
    simp only [ConstInterp.update, hneIff.symm, ↓reduceIte]; exact h.2.1 hc a b ha hb
  · simp only [VEnv.addConstRaw, hneNe.symm, ↓reduceIte] at hc
    intro u hu S hS
    simp only [ConstInterp.update, hneNe.symm, ↓reduceIte]; exact h.2.2.1 hc u hu S hS
  · simp only [VEnv.addConstRaw, hneQ.symm, ↓reduceIte] at hc
    obtain ⟨h1, h2⟩ := h.2.2.2.1 hc
    exact ⟨fun u hu S r hS hr => by
        simp only [ConstInterp.update, hneQ.symm, ↓reduceIte]; exact h1 u hu S r hS hr,
      fun u hu S r a hS hr ha => by
        simp only [ConstInterp.update, hneQMk.symm, ↓reduceIte]; exact h2 u hu S r a hS hr ha⟩
  · simp only [VEnv.addConstRaw, hneFalse.symm, ↓reduceIte] at hc
    dsimp only [HasCanonicalFalse]
    simp only [ConstInterp.update, hneFalse.symm, ↓reduceIte]; exact h.2.2.2.2 hc

private theorem defEqSubtermOk_addDefn_mc {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env : VEnv} {M : ConstInterp H}
    {nm : VName} {uvars : Nat} {ty val : VExpr}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M) (hfresh : env.constants nm = none)
    (htwf : ty.WF uvars 0)
    (hvalUses : val.hasConst (fun n => (env.constants n).isNone) = false)
    (hbudD : ∀ df us, df ≠ ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩ →
      bud'.okDefEq df us → bud.okDefEq df us)
    (hvalTy : ∀ us, us.length = uvars →
      bud'.okDefEq ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩ us →
      HasTypeB InBound bud env uvars (fun i => us.getD i 0) [] val ty) :
    DefEqSubtermOk H bud'
      ((env.addConstRaw nm ⟨uvars, ty⟩).addDefEq ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩)
      (M.update nm fun us => evalExpr H M (fun i => us.getD i 0) [] val) := by
  let env' := (env.addConstRaw nm ⟨uvars, ty⟩).addDefEq
    ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩
  let M' := M.update nm fun us => evalExpr H M (fun i => us.getD i 0) [] val
  have hleC : ∀ c, (env.constants c).isSome = true → env'.constants c = env.constants c := by
    intro c hc; cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some _ =>
      have hne : c ≠ nm := fun h => by rw [h, hfresh] at h0; cases h0
      simp [env', VEnv.addDefEq, VEnv.addConstRaw, hne, h0]
  have hAgree : ∀ c vs, (env.constants c).isSome = true → M'.val c vs = M.val c vs := by
    intro c vs hc; cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some _ =>
      have hne : c ≠ nm := fun h => by rw [h, hfresh] at h0; cases h0
      simp [M', ConstInterp.update, hne]
  have hAgreeNone : ∀ c vs, (env.constants c).isNone = false → M'.val c vs = M.val c vs := by
    intro c vs hc; cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some _ => exact hAgree c vs (by simp [h0])
  intro df us hdf hlen hok
  rcases hdf with hdfOld | rfl
  · have hne : df ≠ ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩ := by
      intro hEq; subst hEq; have hno := (huses.2 _ hdfOld).1
      simp [VExpr.hasConst, hfresh] at hno
    obtain ⟨hL, hR⟩ := hsub df us hdfOld hlen (hbudD df us hne hok)
    have hu := huses.2 df hdfOld
    have hTyEq : evalExpr H M' (fun i => us.getD i 0) [] df.type =
        evalExpr H M (fun i => us.getD i 0) [] df.type :=
      evalExpr_hasConst_false H _ hu.2.2 hAgreeNone []
    dsimp only; rw [hTyEq]
    exact ⟨semTyped_congr_env_const hleC hAgree huses hu.1 hL,
           semTyped_congr_env_const hleC hAgree huses hu.2.1 hR⟩
  · refine ⟨?_, ?_⟩
    · simp only [SemTyped, VEnv.addDefEq, VEnv.addConstRaw, ↓reduceIte, VExpr.instL_id htwf.1]
    · have hst := (hvalTy us hlen hok).semTyped hcl hM hsub .nil
      have hTyEq : evalExpr H M' (fun i => us.getD i 0) [] ty =
          evalExpr H M (fun i => us.getD i 0) [] ty := by
        have htyU := (isDefEq_usesOnlyDeclared huses (fun _ h =>
          False.elim (List.not_mem_nil h)) (hvalTy us hlen hok).toIsDefEq).2.2
        exact evalExpr_hasConst_false H _ htyU hAgreeNone []
      dsimp only; rw [hTyEq]
      exact semTyped_congr_env_const hleC hAgree huses hvalUses hst.1

private theorem defEqSubtermOk_addQuot_mc {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env : VEnv} {M : ConstInterp H}
    (huses : EnvUsesOnlyDeclared env) (hsub : DefEqSubtermOk H bud env M)
    (hp : QuotPrecond env)
    (hbudD : ∀ df us, df ≠ vQuotLiftDefEq → df ≠ vQuotIndDefEq → bud'.okDefEq df us →
      bud.okDefEq df us) :
    DefEqSubtermOk H bud' env.addQuot (interpQuot H M) := by
  have hle := VEnv.le_addQuot hp
  have hleC : ∀ c, (env.constants c).isSome = true → env.addQuot.constants c = env.constants c := by
    intro c hc; cases h0 : env.constants c with
    | none => simp [h0] at hc | some ci => exact hle.1 c ci h0
  have hAgree : ∀ c vs, (env.constants c).isSome = true →
      (interpQuot H M).val c vs = M.val c vs := by
    intro c vs hc; cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some _ =>
      have h1 : c ≠ vNameQuot := fun h => by rw [h, hp.2.2.1] at h0; cases h0
      have h2 : c ≠ vNameQuotMk := fun h => by rw [h, hp.2.2.2.1] at h0; cases h0
      have h3 : c ≠ vNameQuotLift := fun h => by rw [h, hp.2.2.2.2.1] at h0; cases h0
      have h4 : c ≠ vNameQuotInd := fun h => by rw [h, hp.2.2.2.2.2] at h0; cases h0
      simp [interpQuot, ConstInterp.update, h1, h2, h3, h4]
  have hAgreeNone : ∀ c vs,
      (env.constants c).isNone = false → (interpQuot H M).val c vs = M.val c vs := by
    intro c vs hc; cases h0 : env.constants c with
    | none => simp [h0] at hc | some _ => exact hAgree c vs (by simp [h0])
  intro df us hdf hlen hok
  rcases hdf with hdfOld | hmem
  · have hne1 : df ≠ vQuotLiftDefEq := by
      intro h; subst h; have h0 := (huses.2 _ hdfOld).1
      simp [vQuotLiftDefEq, VExpr.lams, VExpr.apps, VExpr.hasConst, hp.2.2.2.2.1] at h0
    have hne2 : df ≠ vQuotIndDefEq := by
      intro h; subst h; have h0 := (huses.2 _ hdfOld).1
      simp [vQuotIndDefEq, VExpr.lams, VExpr.apps, VExpr.hasConst, hp.2.2.2.2.2] at h0
    obtain ⟨hL, hR⟩ := hsub df us hdfOld hlen (hbudD df us hne1 hne2 hok)
    have hu := huses.2 df hdfOld
    have hTyEq : evalExpr H (interpQuot H M) (fun i => us.getD i 0) [] df.type =
        evalExpr H M (fun i => us.getD i 0) [] df.type :=
      evalExpr_hasConst_false H _ hu.2.2 hAgreeNone []
    dsimp only; rw [hTyEq]
    exact ⟨semTyped_congr_env_const hleC hAgree huses hu.1 hL,
           semTyped_congr_env_const hleC hAgree huses hu.2.1 hR⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> exact ⟨trivial, trivial⟩

private theorem oneCtorProjSem_addConstRaw_fresh {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env : VEnv} {M : ConstInterp H}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {name : VName} {ci : VConstant} {f : List Nat → H.Val}
    (huses : EnvUsesOnlyDeclared env) (hfresh : env.constants name = none)
    (h1c : OneCtorProjSem H bud env M oc)
    (hdom : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx →
      (env.constants I).isSome = true ∧ (env.constants I.mkRec).isSome = true)
    (hbudC : ∀ c us, c ≠ name → bud'.okConst c us → bud.okConst c us) :
    OneCtorProjSem H bud' (env.addConstRaw name ci) (M.update name f) oc :=
  oneCtorProjSem_mono huses h1c hdom
    (fun c hc => by
      have hne : c ≠ name := fun h => by rw [h, hfresh] at hc; cases hc
      simp [VEnv.addConstRaw, hne])
    (fun c us hc => by
      have hne : c ≠ name := fun h => by rw [h, hfresh] at hc; cases hc
      simp [ConstInterp.update, hne])
    (fun c us hc hok =>
      hbudC c us (fun h => by rw [h, hfresh] at hc; cases hc) hok)

/-- **Master Cast- & Projection-Closed Model Existence (`wfStd3BOneCtor_model_exists`)**:
for ANY `SemHierarchy InBound` and ANY universe-bounded `<= std3` environment
`WFStd3BOneCtor InBound bud env oc`, there exists `M : ConstInterp H` satisfying `EnvModel`,
`DefEqSubtermOk`, `HasAllStdHooks`, `DefEqSemHasType`, AND `OneCtorProjSem`! -/
theorem wfStd3BOneCtor_model_exists {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3BOneCtor InBound bud env oc) :
    env.Closed ∧ EnvUsesOnlyDeclared env ∧
    (∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx →
      (env.constants I).isSome = true ∧ (env.constants I.mkRec).isSome = true) ∧
    ∃ M : ConstInterp H,
      EnvModel H bud env M ∧
      DefEqSubtermOk H bud env M ∧
      HasAllStdHooks H env M ∧
      DefEqSemHasType H bud env M ∧
      OneCtorProjSem H bud env M oc := by
  induction hwf with
  | empty =>
    exact ⟨VEnv.closed_empty, envUsesOnlyDeclared_empty,
      (fun h => False.elim h),
      ⟨fun _ _ => H.empty⟩,
      ⟨(fun _ _ _ h => nomatch h), (fun _ _ h => False.elim h)⟩,
      (fun _ _ h => False.elim h),
      ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
        (fun h => by cases h), (fun h => by cases h)⟩,
      (fun _ _ h => False.elim h),
      (fun h => False.elim h)⟩
  | @decl bud bud' env env' d oc _ hadd ih =>
    obtain ⟨hcl, huses, hdom, M, hM, hsub, hhooks, hDef, h1c⟩ := ih
    cases hadd with
    | axPropext hfresh hEqC hIffC hbudC hbudD =>
      have hEqS : (env.constants vNameEq).isSome = true := by
        cases h0 : env.constants vNameEq with | none => exact False.elim (hEqC h0) | some _ => rfl
      have hIffS : (env.constants vNameIff).isSome = true := by
        cases h0 : env.constants vNameIff with | none => exact False.elim (hIffC h0) | some _ => rfl
      have htyUses : vPropextType.hasConst (fun n => (env.constants n).isNone) = false := by
        simp only [vPropextType, VExpr.apps, VExpr.hasConst, List.foldl_cons, List.foldl_nil,
          Bool.or_false, Bool.false_or]
        cases h1 : env.constants vNameIff with
        | none => exact False.elim (hIffC h1)
        | some _ => cases h2 : env.constants vNameEq with
          | none => exact False.elim (hEqC h2) | some _ => rfl
      have hM' : EnvModel H bud' (env.addConstRaw vNamePropext ⟨0, vPropextType⟩)
          (M.update vNamePropext fun _ => H.empty) :=
        envModel_addConstRaw_fresh huses hM hfresh hbudC hbudD htyUses fun us hlen _ => by
          have hnil : us = [] := List.eq_nil_of_length_eq_zero hlen; subst hnil
          have heq := evalExpr_vPropextType_eq_propTrue (hhooks.1 hEqS).1 (hhooks.2.1 hIffS)
          have hfn : (fun i => ([] : List Nat).getD i 0) = (fun _ => 0) := by funext i; rfl
          dsimp only; rw [hfn, heq]
          exact ⟨H.isSetoid_propTrue, by
            rw [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton]⟩
      have hdom' : ∀ {I np ni nf nrecs curIdx},
          (oc I np ni nf nrecs curIdx ∨ False) →
          ((env.addConstRaw vNamePropext ⟨0, vPropextType⟩).constants I).isSome = true ∧
          ((env.addConstRaw vNamePropext ⟨0, vPropextType⟩).constants I.mkRec).isSome = true := by
        intro I np ni nf nrecs curIdx h
        rcases h with h | h
        · obtain ⟨hI, hR⟩ := hdom h
          have hle := VEnv.le_addConstRaw (ci := ⟨0, vPropextType⟩) hfresh
          exact ⟨by cases h0 : env.constants I with
              | none => simp [h0] at hI | some ci => rw [hle.1 _ _ h0]; rfl,
            by cases h0 : env.constants I.mkRec with
              | none => simp [h0] at hR | some ci => rw [hle.1 _ _ h0]; rfl⟩
        · exact False.elim h
      refine ⟨VEnv.closed_addConstRaw hcl vPropextType_wf,
        envUsesOnlyDeclared_addConstRaw huses hfresh
          (hasConst_le_env (VEnv.le_addConstRaw hfresh) htyUses),
        hdom', _, hM',
        defEqSubtermOk_addConstRaw_fresh huses hfresh (fun df us _ hok => hbudD df us hok)
          (fun c us hc => by
            have hne : c ≠ vNamePropext := fun h => by rw [h, hfresh] at hc; cases hc
            simp [ConstInterp.update, hne]) hsub,
        hasAllStdHooks_addConstRaw_nonHook_mc hhooks
          (VName.mkStr1_ne_of_ne (by decide)) (VName.mkStr1_ne_of_ne (by decide))
          (VName.mkStr1_ne_of_ne (by decide)) (VName.mkStr1_ne_of_ne (by decide))
          (VName.mkStr1_ne_mkStr2 "propext" "Quot" "mk") (VName.mkStr1_ne_of_ne (by decide)),
        defEqSemHasType_addConstRaw_fresh huses hfresh hbudD hDef,
        fun h => by
          rcases h with h | h
          · exact oneCtorProjSem_addConstRaw_fresh huses hfresh h1c hdom hbudC h
          · exact False.elim h⟩
    | axQuotSound hfresh hEqC hQuotC hQuotMkC hbudC hbudD hbudSound =>
      have hEqS : (env.constants vNameEq).isSome = true := by
        cases h0 : env.constants vNameEq with | none => exact False.elim (hEqC h0) | some _ => rfl
      have hQS : (env.constants vNameQuot).isSome = true := by
        cases h0 : env.constants vNameQuot with
        | none => exact False.elim (hQuotC h0) | some _ => rfl
      have htyUses : vQuotSoundType.hasConst (fun n => (env.constants n).isNone) = false := by
        simp only [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, List.foldl_cons,
          List.foldl_nil, Bool.or_false, Bool.false_or]
        cases h1 : env.constants vNameEq with
        | none => exact False.elim (hEqC h1)
        | some _ => cases h2 : env.constants vNameQuot with
          | none => exact False.elim (hQuotC h2)
          | some _ => cases h3 : env.constants vNameQuotMk with
            | none => exact False.elim (hQuotMkC h3) | some _ => rfl
      have hdom' : ∀ {I np ni nf nrecs curIdx},
          (oc I np ni nf nrecs curIdx ∨ False) →
          ((env.addConstRaw vNameQuotSound ⟨1, vQuotSoundType⟩).constants I).isSome = true ∧
          ((env.addConstRaw vNameQuotSound ⟨1, vQuotSoundType⟩).constants
            I.mkRec).isSome = true := by
        intro I np ni nf nrecs curIdx h
        rcases h with h | h
        · obtain ⟨hI, hR⟩ := hdom h
          have hle := VEnv.le_addConstRaw (ci := ⟨1, vQuotSoundType⟩) hfresh
          exact ⟨by cases h0 : env.constants I with
              | none => simp [h0] at hI | some ci => rw [hle.1 _ _ h0]; rfl,
            by cases h0 : env.constants I.mkRec with
              | none => simp [h0] at hR | some ci => rw [hle.1 _ _ h0]; rfl⟩
        · exact False.elim h
      refine ⟨VEnv.closed_addConstRaw hcl vQuotSoundType_wf,
        envUsesOnlyDeclared_addConstRaw huses hfresh
          (hasConst_le_env (VEnv.le_addConstRaw hfresh) htyUses),
        hdom', _,
        envModel_addQuotSound huses hM hfresh hEqC hQuotC hQuotMkC
          (hhooks.1 hEqS).1 (hhooks.2.2.2.1 hQS) hbudC hbudD hbudSound,
        defEqSubtermOk_addConstRaw_fresh huses hfresh (fun df us _ hok => hbudD df us hok)
          (fun c us hc => by
            have hne : c ≠ vNameQuotSound := fun h => by rw [h, hfresh] at hc; cases hc
            simp [ConstInterp.update, hne]) hsub,
        hasAllStdHooks_addConstRaw_nonHook_mc hhooks
          (VName.mkStr1_ne_mkStr2 "Eq" "Quot" "sound").symm
          (VName.mkStr1_ne_mkStr2 "Iff" "Quot" "sound").symm
          (VName.mkStr1_ne_mkStr2 "Nonempty" "Quot" "sound").symm
          (VName.mkStr1_ne_mkStr2 "Quot" "Quot" "sound").symm
          (VName.mkStr2_ne_of_snd_ne (by decide))
          (VName.mkStr1_ne_mkStr2 "False" "Quot" "sound").symm,
        defEqSemHasType_addConstRaw_fresh huses hfresh hbudD hDef,
        fun h => by
          rcases h with h | h
          · exact oneCtorProjSem_addConstRaw_fresh huses hfresh h1c hdom hbudC h
          · exact False.elim h⟩
    | axClassicalChoice hfresh hNeC hbudC hbudD hbudChoice =>
      have hNeS : (env.constants vNameNonempty).isSome = true := by
        cases h0 : env.constants vNameNonempty with
        | none => exact False.elim (hNeC h0) | some _ => rfl
      have htyUses : vClassicalChoiceType.hasConst (fun n => (env.constants n).isNone) = false := by
        simp only [vClassicalChoiceType, VExpr.hasConst, Bool.or_false, Bool.false_or]
        cases h1 : env.constants vNameNonempty with
        | none => exact False.elim (hNeC h1) | some _ => rfl
      have hdom' : ∀ {I np ni nf nrecs curIdx},
          (oc I np ni nf nrecs curIdx ∨ False) →
          ((env.addConstRaw vNameClassicalChoice ⟨1, vClassicalChoiceType⟩).constants I).isSome =
            true ∧
          ((env.addConstRaw vNameClassicalChoice ⟨1, vClassicalChoiceType⟩).constants
            I.mkRec).isSome = true := by
        intro I np ni nf nrecs curIdx h
        rcases h with h | h
        · obtain ⟨hI, hR⟩ := hdom h
          have hle := VEnv.le_addConstRaw (ci := ⟨1, vClassicalChoiceType⟩) hfresh
          exact ⟨by cases h0 : env.constants I with
              | none => simp [h0] at hI | some ci => rw [hle.1 _ _ h0]; rfl,
            by cases h0 : env.constants I.mkRec with
              | none => simp [h0] at hR | some ci => rw [hle.1 _ _ h0]; rfl⟩
        · exact False.elim h
      refine ⟨VEnv.closed_addConstRaw hcl vClassicalChoiceType_wf,
        envUsesOnlyDeclared_addConstRaw huses hfresh
          (hasConst_le_env (VEnv.le_addConstRaw hfresh) htyUses),
        hdom', _,
        envModel_addClassicalChoice huses hM hfresh hNeC (hhooks.2.2.1 hNeS)
          hbudC hbudD hbudChoice,
        defEqSubtermOk_addConstRaw_fresh huses hfresh (fun df us _ hok => hbudD df us hok)
          (fun c us hc => by
            have hne : c ≠ vNameClassicalChoice := fun h => by rw [h, hfresh] at hc; cases hc
            simp [ConstInterp.update, hne]) hsub,
        hasAllStdHooks_addConstRaw_nonHook_mc hhooks
          (VName.mkStr1_ne_mkStr2 "Eq" "Classical" "choice").symm
          (VName.mkStr1_ne_mkStr2 "Iff" "Classical" "choice").symm
          (VName.mkStr1_ne_mkStr2 "Nonempty" "Classical" "choice").symm
          (VName.mkStr1_ne_mkStr2 "Quot" "Classical" "choice").symm
          (VName.mkStr2_ne_of_fst_ne (by decide))
          (VName.mkStr1_ne_mkStr2 "False" "Classical" "choice").symm,
        defEqSemHasType_addConstRaw_fresh huses hfresh hbudD hDef,
        fun h => by
          rcases h with h | h
          · exact oneCtorProjSem_addConstRaw_fresh huses hfresh h1c hdom hbudC h
          · exact False.elim h⟩
    | defn hfresh hstd htwf hvwf htyUses hvalUses hbudC hbudD hvalTy =>
      rename_i name uvars ty val
      have hcl' : ((env.addConstRaw name ⟨uvars, ty⟩).addDefEq
          ⟨uvars, .const name (VLevel.params uvars), val, ty⟩).Closed :=
        VEnv.closed_addDefEq (VEnv.closed_addConstRaw hcl htwf)
          ⟨VLevel.params_wf _, trivial⟩ hvwf htwf
      have hle := VEnv.le_addConstRaw (ci := ⟨uvars, ty⟩) hfresh
      have huses1 := envUsesOnlyDeclared_addConstRaw huses hfresh (hasConst_le_env hle htyUses)
      have huses' := envUsesOnlyDeclared_addDefEq
        (df := ⟨uvars, .const name (VLevel.params uvars), val, ty⟩) huses1
        (by simp [VExpr.hasConst, VEnv.addConstRaw]) (hasConst_le_env hle hvalUses)
        (hasConst_le_env hle htyUses)
      have hneEq : name ≠ vNameEq := fun h => by
        have h0 := hstd.1 (by simp [declDeclaredNames, h]); cases h0
      have hneIff : name ≠ vNameIff := fun h => by
        have h0 := hstd.2.1 (by simp [declDeclaredNames, h]); cases h0
      have hneNe : name ≠ vNameNonempty := fun h => by
        have h0 := hstd.2.2.1 (by simp [declDeclaredNames, h]); cases h0
      have hneQ : name ≠ vNameQuot := fun h => by
        have h0 := hstd.2.2.2.1 (by simp [declDeclaredNames, h]); cases h0
      have hneQMk : name ≠ vNameQuotMk := fun h => by
        have h0 := hstd.2.2.2.2.1 (by simp [declDeclaredNames, h]); cases h0
      have hneFalse : name ≠ stdFalseName := fun h => by
        have h0 := hstd.2.2.2.2.2 (by simp [declDeclaredNames, h]); cases h0
      have hdom' : ∀ {I np ni nf nrecs curIdx},
          (oc I np ni nf nrecs curIdx ∨ False) →
          (((env.addConstRaw name ⟨uvars, ty⟩).addDefEq
            ⟨uvars, .const name (VLevel.params uvars), val, ty⟩).constants I).isSome = true ∧
          (((env.addConstRaw name ⟨uvars, ty⟩).addDefEq
            ⟨uvars, .const name (VLevel.params uvars), val, ty⟩).constants I.mkRec).isSome =
            true := by
        intro I np ni nf nrecs curIdx h
        rcases h with h | h
        · obtain ⟨hI, hR⟩ := hdom h
          exact ⟨by cases h0 : env.constants I with
              | none => simp [h0] at hI | some ci => exact by simp [VEnv.addDefEq, hle.1 _ _ h0],
            by cases h0 : env.constants I.mkRec with
              | none => simp [h0] at hR | some ci => exact by simp [VEnv.addDefEq, hle.1 _ _ h0]⟩
        · exact False.elim h
      refine ⟨hcl', huses', hdom', _,
        envModel_addDefn hcl huses hM hfresh hbudC hbudD htyUses hvalUses hvalTy,
        defEqSubtermOk_addDefn_mc hcl huses hM hsub hfresh htwf hvalUses hbudD
          (fun us hlen hok => hvalTy us hlen (Or.inr hok)),
        hasAllStdHooks_addConstRaw_nonHook_mc hhooks hneEq hneIff hneNe hneQ hneQMk hneFalse,
        defEqSemHasType_addDefn hcl huses hM hDef hfresh htwf htyUses hvalUses hbudD
          (fun us hlen hok => hvalTy us hlen (Or.inr hok)),
        fun h => by
          rcases h with h | h
          · exact oneCtorProjSem_addConstRaw_fresh huses hfresh h1c hdom hbudC h
          · exact False.elim h⟩
    | thm hfresh hstd htwf hvwf htyUses hvalUses hbudC hbudD hvalTy =>
      rename_i name uvars ty val
      have hle := VEnv.le_addConstRaw (ci := ⟨uvars, ty⟩) hfresh
      have huses' := envUsesOnlyDeclared_addConstRaw huses hfresh (hasConst_le_env hle htyUses)
      have hneEq : name ≠ vNameEq := fun h => by
        have h0 := hstd.1 (by simp [declDeclaredNames, h]); cases h0
      have hneIff : name ≠ vNameIff := fun h => by
        have h0 := hstd.2.1 (by simp [declDeclaredNames, h]); cases h0
      have hneNe : name ≠ vNameNonempty := fun h => by
        have h0 := hstd.2.2.1 (by simp [declDeclaredNames, h]); cases h0
      have hneQ : name ≠ vNameQuot := fun h => by
        have h0 := hstd.2.2.2.1 (by simp [declDeclaredNames, h]); cases h0
      have hneQMk : name ≠ vNameQuotMk := fun h => by
        have h0 := hstd.2.2.2.2.1 (by simp [declDeclaredNames, h]); cases h0
      have hneFalse : name ≠ stdFalseName := fun h => by
        have h0 := hstd.2.2.2.2.2 (by simp [declDeclaredNames, h]); cases h0
      have hdom' : ∀ {I np ni nf nrecs curIdx},
          (oc I np ni nf nrecs curIdx ∨ False) →
          ((env.addConstRaw name ⟨uvars, ty⟩).constants I).isSome = true ∧
          ((env.addConstRaw name ⟨uvars, ty⟩).constants I.mkRec).isSome = true := by
        intro I np ni nf nrecs curIdx h
        rcases h with h | h
        · obtain ⟨hI, hR⟩ := hdom h
          exact ⟨by cases h0 : env.constants I with
              | none => simp [h0] at hI | some ci => rw [hle.1 _ _ h0]; rfl,
            by cases h0 : env.constants I.mkRec with
              | none => simp [h0] at hR | some ci => rw [hle.1 _ _ h0]; rfl⟩
        · exact False.elim h
      refine ⟨VEnv.closed_addConstRaw hcl htwf, huses', hdom', _,
        envModel_addThmOrOpaq hcl huses hM hfresh hbudC hbudD htyUses hvalTy,
        defEqSubtermOk_addConstRaw_fresh huses hfresh (fun df us _ hok => hbudD df us hok)
          (fun c us hc => by
            have hne : c ≠ name := fun h => by rw [h, hfresh] at hc; cases hc
            simp [ConstInterp.update, hne]) hsub,
        hasAllStdHooks_addConstRaw_nonHook_mc hhooks hneEq hneIff hneNe hneQ hneQMk hneFalse,
        defEqSemHasType_addConstRaw_fresh huses hfresh hbudD hDef,
        fun h => by
          rcases h with h | h
          · exact oneCtorProjSem_addConstRaw_fresh huses hfresh h1c hdom hbudC h
          · exact False.elim h⟩
    | quot hp hbudC hbudD hbudQ hbudL =>
      have hEqS : (env.constants vNameEq).isSome = true := by rw [hp.1]; rfl
      have hqOld : ∀ c us, c ≠ vNameQuot → c ≠ vNameQuotMk → c ≠ vNameQuotLift → c ≠ vNameQuotInd →
          (interpQuot H M).val c us = M.val c us := fun c us h1 h2 h3 h4 => by
        simp [interpQuot, ConstInterp.update, h1, h2, h3, h4]
      have hqConstOld : ∀ c,
          c ≠ vNameQuot → c ≠ vNameQuotMk → c ≠ vNameQuotLift → c ≠ vNameQuotInd →
          env.addQuot.constants c = env.constants c := fun c h1 h2 h3 h4 => by
        simp [VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw, h1, h2, h3, h4]
      have hqFresh : ∀ c, (env.constants c).isSome = true →
          c ≠ vNameQuot ∧ c ≠ vNameQuotMk ∧ c ≠ vNameQuotLift ∧ c ≠ vNameQuotInd := by
        intro c hc
        refine ⟨(fun h => by rw [h, hp.2.2.1] at hc; cases hc),
          (fun h => by rw [h, hp.2.2.2.1] at hc; cases hc),
          (fun h => by rw [h, hp.2.2.2.2.1] at hc; cases hc),
          (fun h => by rw [h, hp.2.2.2.2.2] at hc; cases hc)⟩
      have hdom' : ∀ {I np ni nf nrecs curIdx},
          (oc I np ni nf nrecs curIdx ∨ False) →
          (env.addQuot.constants I).isSome = true ∧
          (env.addQuot.constants I.mkRec).isSome = true := by
        intro I np ni nf nrecs curIdx h
        rcases h with h | h
        · obtain ⟨hI, hR⟩ := hdom h
          obtain ⟨h1, h2, h3, h4⟩ := hqFresh I hI
          obtain ⟨r1, r2, r3, r4⟩ := hqFresh I.mkRec hR
          rw [hqConstOld I h1 h2 h3 h4, hqConstOld I.mkRec r1 r2 r3 r4]; exact ⟨hI, hR⟩
        · exact False.elim h
      have hHooksQ : HasAllStdHooks H env.addQuot (interpQuot H M) := by
        refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun _ =>
          interpQuot_hasCanonicalQuot M, fun hc => ?_⟩
        · rw [hqConstOld vNameEq (VName.mkStr1_ne_of_ne (by decide))
            (VName.mkStr1_ne_mkStr2 "Eq" "Quot" "mk")
            (VName.mkStr1_ne_mkStr2 "Eq" "Quot" "lift")
            (VName.mkStr1_ne_mkStr2 "Eq" "Quot" "ind")] at hc
          obtain ⟨heq, heq0⟩ := hhooks.1 hc
          have hEqVal : ∀ us, (interpQuot H M).val vNameEq us = M.val vNameEq us := fun us =>
            hqOld vNameEq us (VName.mkStr1_ne_of_ne (by decide))
              (VName.mkStr1_ne_mkStr2 "Eq" "Quot" "mk")
              (VName.mkStr1_ne_mkStr2 "Eq" "Quot" "lift")
              (VName.mkStr1_ne_mkStr2 "Eq" "Quot" "ind")
          exact ⟨fun u hu S a b hS ha hb => by rw [hEqVal]; exact heq u hu S a b hS ha hb,
                 by rw [hEqVal]; exact heq0⟩
        · rw [hqConstOld vNameIff (VName.mkStr1_ne_of_ne (by decide))
            (VName.mkStr1_ne_mkStr2 "Iff" "Quot" "mk")
            (VName.mkStr1_ne_mkStr2 "Iff" "Quot" "lift")
            (VName.mkStr1_ne_mkStr2 "Iff" "Quot" "ind")] at hc
          intro a b ha hb
          rw [hqOld vNameIff _ (VName.mkStr1_ne_of_ne (by decide))
            (VName.mkStr1_ne_mkStr2 "Iff" "Quot" "mk")
            (VName.mkStr1_ne_mkStr2 "Iff" "Quot" "lift")
            (VName.mkStr1_ne_mkStr2 "Iff" "Quot" "ind")]
          exact hhooks.2.1 hc a b ha hb
        · rw [hqConstOld vNameNonempty (VName.mkStr1_ne_of_ne (by decide))
            (VName.mkStr1_ne_mkStr2 "Nonempty" "Quot" "mk")
            (VName.mkStr1_ne_mkStr2 "Nonempty" "Quot" "lift")
            (VName.mkStr1_ne_mkStr2 "Nonempty" "Quot" "ind")] at hc
          intro u hu S hS
          rw [hqOld vNameNonempty _ (VName.mkStr1_ne_of_ne (by decide))
            (VName.mkStr1_ne_mkStr2 "Nonempty" "Quot" "mk")
            (VName.mkStr1_ne_mkStr2 "Nonempty" "Quot" "lift")
            (VName.mkStr1_ne_mkStr2 "Nonempty" "Quot" "ind")]
          exact hhooks.2.2.1 hc u hu S hS
        · rw [hqConstOld stdFalseName (VName.mkStr1_ne_of_ne (by decide))
            (VName.mkStr1_ne_mkStr2 "False" "Quot" "mk")
            (VName.mkStr1_ne_mkStr2 "False" "Quot" "lift")
            (VName.mkStr1_ne_mkStr2 "False" "Quot" "ind")] at hc
          dsimp only [HasCanonicalFalse]
          rw [hqOld stdFalseName _ (VName.mkStr1_ne_of_ne (by decide))
            (VName.mkStr1_ne_mkStr2 "False" "Quot" "mk")
            (VName.mkStr1_ne_mkStr2 "False" "Quot" "lift")
            (VName.mkStr1_ne_mkStr2 "False" "Quot" "ind")]
          exact hhooks.2.2.2.2 hc
      have h1cQ : OneCtorProjSem H bud' env.addQuot (interpQuot H M) oc :=
        oneCtorProjSem_mono huses h1c hdom
          (fun c hc => let ⟨h1, h2, h3, h4⟩ := hqFresh c hc; hqConstOld c h1 h2 h3 h4)
          (fun c us hc => let ⟨h1, h2, h3, h4⟩ := hqFresh c hc; hqOld c us h1 h2 h3 h4)
          (fun c us hc hok => let ⟨h1, h2, h3, h4⟩ := hqFresh c hc; hbudC c us h1 h2 h3 h4 hok)
      refine ⟨VEnv.closed_addQuot hcl, envUsesOnlyDeclared_addQuot hp huses, hdom', _,
        envModel_addQuot huses hM hp (hhooks.1 hEqS).1 hbudC hbudD hbudQ hbudL,
        defEqSubtermOk_addQuot_mc huses hsub hp hbudD, hHooksQ,
        defEqSemHasType_addQuot huses hM hDef hp (hhooks.1 hEqS).1 hbudD
          (fun u hu => hbudQ u (Or.inr (Or.inr (Or.inr hu))))
          (fun u w hw => hbudL u w (Or.inr hw)),
        fun h => by rcases h with h | h; exact h1cQ h; exact False.elim h⟩
    | induct hwfb hstd =>
      rename_i decl okInd
      have hle := VInductDecl.le_addInduct hwfb.wf
      have hdom' : ∀ {I np ni nf nrecs curIdx},
          (oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct decl) I np ni nf nrecs curIdx) →
          ((decl.addInduct env).constants I).isSome = true ∧
          ((decl.addInduct env).constants I.mkRec).isSome = true := by
        intro I np ni nf nrecs curIdx h
        rcases h with hOld | hNew
        · obtain ⟨hI, hR⟩ := hdom hOld
          exact ⟨by cases h0 : env.constants I with
              | none => simp [h0] at hI | some ci => rw [hle.1 _ _ h0]; rfl,
            by cases h0 : env.constants I.mkRec with
              | none => simp [h0] at hR | some ci => rw [hle.1 _ _ h0]; rfl⟩
        · obtain ⟨it, c, hts, _, rfl, _, _, _, _, _, _, _⟩ := hNew
          have hd0 : 0 < decl.types.length := by rw [hts]; exact Nat.zero_lt_one
          have hit0 : decl.types[0]'hd0 = it := by simp [hts]
          have h1 := (addInduct_const_lookup hwfb.wf).1 0 hd0
          have h2 := (addInduct_const_lookup hwfb.wf).2.2 0 hd0
          rw [hit0] at h1 h2; rw [h1, h2]; exact ⟨rfl, rfl⟩
      have hHooksI : HasAllStdHooks H (decl.addInduct env) (addInductInterp H M decl) := by
        refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
        · by_cases hmem : vNameEq ∈ decl.allDeclaredNames
          · have heq := hstd.1 hmem; cases heq; exact addInductInterp_hasCanonicalEq M
          · rw [addInduct_lookup_old hmem] at hc
            obtain ⟨heq, heq0⟩ := hhooks.1 hc
            exact ⟨fun u hu S a b hS ha hb => by
                rw [addInductInterp_old hmem]; exact heq u hu S a b hS ha hb,
              by rw [addInductInterp_old hmem]; exact heq0⟩
        · by_cases hmem : vNameIff ∈ decl.allDeclaredNames
          · have heq := hstd.2.1 hmem; cases heq; exact addInductInterp_hasCanonicalIff M
          · rw [addInduct_lookup_old hmem] at hc
            intro a b ha hb; rw [addInductInterp_old hmem]; exact hhooks.2.1 hc a b ha hb
        · by_cases hmem : vNameNonempty ∈ decl.allDeclaredNames
          · have heq := hstd.2.2.1 hmem; cases heq; exact addInductInterp_hasCanonicalNonempty M
          · rw [addInduct_lookup_old hmem] at hc
            intro u hu S hS; rw [addInductInterp_old hmem]; exact hhooks.2.2.1 hc u hu S hS
        · have hnotQ : vNameQuot ∉ decl.allDeclaredNames := fun h => by
            have h0 := hstd.2.2.2.1 h; cases h0
          have hnotQMk : vNameQuotMk ∉ decl.allDeclaredNames := fun h => by
            have h0 := hstd.2.2.2.2.1 h; cases h0
          rw [addInduct_lookup_old hnotQ] at hc
          obtain ⟨hq1, hq2⟩ := hhooks.2.2.2.1 hc
          exact ⟨fun u hu S r hS hr => by
              rw [addInductInterp_old hnotQ]; exact hq1 u hu S r hS hr,
            fun u hu S r a hS hr ha => by
              rw [addInductInterp_old hnotQMk]; exact hq2 u hu S r a hS hr ha⟩
        · by_cases hmem : stdFalseName ∈ decl.allDeclaredNames
          · have heq := hstd.2.2.2.2.2 hmem; cases heq; exact addInductInterp_hasCanonicalFalse M
          · rw [addInduct_lookup_old hmem] at hc
            dsimp only [HasCanonicalFalse]; rw [addInductInterp_old hmem]
            exact hhooks.2.2.2.2 hc
      refine ⟨VInductDecl.closed_addInduct hcl hwfb.wf,
        envUsesOnlyDeclared_addInduct huses hwfb.wf, hdom', _,
        envModel_addInduct hcl huses hM hsub hwfb,
        defEqSubtermOk_addInduct huses hwfb.wf hsub, hHooksI,
        defEqSemHasType_addInduct hcl huses hM hsub hDef hwfb,
        oneCtorProjSem_addInduct hcl huses hM hsub hwfb h1c hdom⟩

/-- Existential wrapper directly on `WFStd3B`: yields a `DeclOneCtorField` tracking predicate `oc`
together with a full cast- and projection-closed model `M : ConstInterp H`. -/
theorem wfStd3B_model_exists_cast {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : VEnv} (hwf : WFStd3B InBound bud env) :
    ∃ oc, WFStd3BOneCtor InBound bud env oc ∧
      env.Closed ∧ EnvUsesOnlyDeclared env ∧
      ∃ M : ConstInterp H,
        EnvModel H bud env M ∧
        DefEqSubtermOk H bud env M ∧
        HasAllStdHooks H env M ∧
        DefEqSemHasType H bud env M ∧
        OneCtorProjSem H bud env M oc := by
  obtain ⟨oc, hoc⟩ := wfStd3B_exists_oneCtor hwf
  obtain ⟨hcl, huses, _, M, hM, hsub, hhooks, hDef, h1c⟩ := wfStd3BOneCtor_model_exists H hoc
  exact ⟨oc, hoc, hcl, huses, M, hM, hsub, hhooks, hDef, h1c⟩

/-- Unbounded `WFStd3StdHooksOneCtor` master model existence
(under `H : SemHierarchy (fun _ => True)`). -/
theorem wfStd3StdHooksOneCtor_model_exists (H : SemHierarchy (fun _ => True))
    {env : VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3StdHooksOneCtor env oc) :
    env.Closed ∧ EnvUsesOnlyDeclared env ∧
    ∃ M : ConstInterp H,
      EnvModel H VBudget.top env M ∧
      DefEqSubtermOk H VBudget.top env M ∧
      HasAllStdHooks H env M ∧
      DefEqSemHasType H VBudget.top env M ∧
      OneCtorProjSem H VBudget.top env M oc := by
  obtain ⟨_, hB⟩ := wfStd3StdHooksOneCtor_to_wfStd3BOneCtor hwf
  obtain ⟨hcl, huses, _, M, hM, hsub, hhooks, hDef, h1c⟩ := wfStd3BOneCtor_model_exists H hB
  exact ⟨hcl, huses, M, hM, hsub, hhooks, hDef, h1c⟩

#assert_std3 oneCtorProjSem_addInduct
#assert_std3 wfStd3BOneCtor_model_exists
#assert_std3 wfStd3B_model_exists_cast
#assert_std3 wfStd3StdHooksOneCtor_model_exists

end

end LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
