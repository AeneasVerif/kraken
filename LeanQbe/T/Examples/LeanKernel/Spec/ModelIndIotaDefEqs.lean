/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.ModelIndIota

/-!
# Soundness of $\iota$-Reduction & K-Reduction `VDefEq`s (`LeanKernel/Spec/ModelIndIotaDefEqs`)

Proves semantic soundness of all synthesized $\iota$-reduction and K-reduction `VDefEq`s
(`0` `sorry`, `<= std3`):
- `evalExpr_mkRecCall`: exact evaluation of `decl.mkRecCall` in `addInductInterp H M decl`,
- `mkRecCall_sEq_unpacked`: each synthesized recursive call matches the corresponding unpacked
  recursive call from `recValidNode` (`level ≥ 1`) or `recPropNode` (`level = 0 ∧ largeElim`),
- `iotaDefEqs_ok`: every `df ∈ decl.iotaDefEqs` holds semantically in `addInductInterp H M decl`,
- `kDefEq_ok`: if `decl.kDefEq? = some df`, then `df` holds semantically in `addInductInterp H M
decl`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.Model

open LeanQbe.T.Examples.LeanKernel.Spec

public section

/-! ## 1. Synthesized Recursive Call Evaluation & Equivalence -/

/-- Helper: extract `LevelWF` and `addIndTypes`-only constant usage for `entry.2.1` (`recArgs`)
and `entry.2.2.2` (`recIdxs`) of a recursive field `t`. -/
theorem recField_parts_meta {env : VEnv} {decl : VInductDecl}
    (huses : EnvUsesOnlyDeclared env) (hwf : decl.WF env)
    {d : Nat} (hd : d < decl.types.length) {ci : Nat} (hci : ci < decl.types[d].ctors.length)
    {t : Nat} (ht : t < (decl.recFieldsOf decl.types[d].ctors[ci]).length) :
    let c := decl.types[d].ctors[ci]
    let entry := (decl.recFieldsOf c)[t]
    (∀ e ∈ entry.2.1, e.LevelWF decl.uvars ∧
      e.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false) ∧
    (∀ e ∈ entry.2.2.2, e.LevelWF decl.uvars ∧
      e.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false) := by
  intro c entry
  obtain ⟨hfi, _, hparse⟩ := recFieldsOf_spec decl c t ht
  obtain ⟨_, _, hFeq, _, _⟩ := parseRecField_spec hparse
  obtain ⟨hF_meta, _⟩ := decl_ctorFields_levelWF_and_indOnly huses hwf hd hci
  obtain ⟨hF_lwf, hF_use⟩ := hF_meta c.fields[entry.1] (List.getElem_mem hfi)
  rw [hFeq] at hF_lwf hF_use
  have hPeel : ∀ (ts : List VExpr) (body : VExpr),
      (VExpr.foralls ts body).LevelWF decl.uvars →
      (VExpr.foralls ts body).hasConst (fun n =>
        ((decl.addIndTypes env).constants n).isNone) = false →
      (∀ e ∈ ts, e.LevelWF decl.uvars ∧
        e.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false) ∧
      body.LevelWF decl.uvars ∧
      body.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false := by
    intro ts body
    induction ts with
    | nil => intro h1 h2; exact ⟨(fun _ hx => nomatch hx), h1, h2⟩
    | cons A rs ih =>
      intro h1 h2
      simp only [VExpr.foralls, List.foldr_cons, VExpr.LevelWF, VExpr.hasConst,
        Bool.or_eq_false_iff] at h1 h2
      obtain ⟨hA, hB1, hB2⟩ := ih h1.2 h2.2
      refine ⟨fun e he => ?_, hB1, hB2⟩
      rcases List.mem_cons.mp he with rfl | he'
      · exact ⟨h1.1, h2.1⟩
      · exact hA e he'
  have hApps : ∀ (f : VExpr) (as : List VExpr),
      (f.apps as).LevelWF decl.uvars →
      (f.apps as).hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false →
      ∀ e ∈ as, e.LevelWF decl.uvars ∧
        e.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false := by
    intro f as
    induction as generalizing f with
    | nil => intro _ _ _ hx; cases hx
    | cons a rs ih =>
      intro h1 h2 e he
      simp only [VExpr.apps, List.foldl_cons] at h1 h2
      rcases List.mem_cons.mp he with heq | he'
      · subst heq
        have hhead : ∀ (g : VExpr) (bs : List VExpr),
            (g.apps bs).LevelWF decl.uvars →
            (g.apps bs).hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false →
            g.LevelWF decl.uvars ∧
            g.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false := by
          intro g bs
          induction bs generalizing g with
          | nil => intro x y; exact ⟨x, y⟩
          | cons b bs' ihb =>
            intro x y
            obtain ⟨h1', h2'⟩ := ihb (.app g b) x y
            simp only [VExpr.LevelWF, VExpr.hasConst, Bool.or_eq_false_iff] at h1' h2'
            exact ⟨h1'.1, h2'.1⟩
        obtain ⟨h1', h2'⟩ := hhead (.app f e) rs h1 h2
        simp only [VExpr.LevelWF, VExpr.hasConst, Bool.or_eq_false_iff] at h1' h2'
        exact ⟨h1'.2, h2'.2⟩
      · exact ih (.app f a) h1 h2 e he'
  obtain ⟨hArgs, hBodyL, hBodyU⟩ := hPeel _ _ hF_lwf hF_use
  exact ⟨hArgs, fun e he => hApps _ _ hBodyL hBodyU e (List.mem_append.mpr (Or.inr he))⟩

/-- Exact evaluation of `decl.mkRecCall` in `addInductInterp H M decl` as a `curriedLam` over
`entry.2.1` (`recArgs`) invoking `I_j.rec` on `(ps, ms, mns, recIdxs, foldApps fs[r] xs)`! -/
theorem evalExpr_mkRecCall {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {env : VEnv} {M : ConstInterp H} {decl : VInductDecl} {us_rec : List Nat}
    (huses : EnvUsesOnlyDeclared env) (hwf : decl.WF env)
    (hlen : us_rec.length = decl.recUvars)
    {d : Nat} (hd : d < decl.types.length) {ci : Nat} (hci : ci < decl.types[d].ctors.length)
    {t : Nat} (ht : t < (decl.recFieldsOf decl.types[d].ctors[ci]).length)
    {ps ms mns fs : List H.Val}
    (hplen : ps.length = decl.numParams)
    (hmlen : ms.length = decl.types.length)
    (hnlen : mns.length = decl.allCtors.length)
    (hflen : fs.length = decl.types[d].ctors[ci].fields.length) :
    let v_rec := fun i => us_rec.getD i 0
    let v_ind := fun i => (usIndOfRec decl us_rec).getD i 0
    let c := decl.types[d].ctors[ci]
    let entry := (decl.recFieldsOf c)[t]
    let M_rec := addInductInterp H M decl
    evalExpr H M_rec v_rec (fs.reverse ++ mns.reverse ++ ms.reverse ++ ps.reverse)
      (decl.mkRecCall c.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2) =
      curriedLam H M v_ind ((fs.take entry.1).reverse ++ ps.reverse) entry.2.1 fun ρ' =>
        let xs := (ρ'.take entry.2.1.length).reverse
        let recIdxsVal := entry.2.2.2.map (evalExpr H M v_ind ρ')
        let targetName := decl.types[entry.2.2.1]'((parseRecField_spec (recFieldsOf_spec decl c t
          ht).2.2).1) |>.name.mkRec
        foldApps H (M_rec.val targetName us_rec)
          (ps ++ ms ++ mns ++ recIdxsVal ++ [foldApps H (fs.getD entry.1 H.empty) xs]) := by
  intro v_rec v_ind c entry M_rec
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  let M_ctors := addCtorsInterp H M M_ind decl
  obtain ⟨hfi, _, hparse⟩ := recFieldsOf_spec decl c t ht
  obtain ⟨hjLt, hRecArgsNo, _, _, hRecIdxsNo⟩ := parseRecField_spec hparse
  obtain ⟨hArgsMeta, hIdxsMeta⟩ := recField_parts_meta huses hwf hd hci ht
  let F := c.fields.length
  let r := entry.1
  let A := entry.2.1.length
  let M_len := decl.types.length
  let N := decl.allCtors.length
  let P := decl.numParams
  have hF : F = decl.types[d].ctors[ci].fields.length := rfl
  have hr : r = entry.1 := rfl
  have hA : A = entry.2.1.length := rfl
  have hM : M_len = decl.types.length := rfl
  have hN : N = decl.allCtors.length := rfl
  have hP : P = decl.numParams := rfl
  have hflF : fs.length = F := hflen
  have hmlM : ms.length = M_len := hmlen
  have hnlN : mns.length = N := hnlen
  have hplP : ps.length = P := hplen
  have hrLt : r < F := hfi
  let shiftedArgs := entry.2.1.mapIdx fun a dom =>
    ((decl.shiftRec dom).liftN (M_len + N) (r + a)).liftN (F - r) a
  let shiftedIdxs := entry.2.2.2.map fun idx =>
    ((decl.shiftRec idx).liftN (M_len + N) (r + A)).liftN (F - r) A
  let paramsVars := VExpr.bvars P (A + F + N + M_len)
  let motivesVars := VExpr.bvars M_len (A + F + N)
  let minorsVars := VExpr.bvars N (A + F)
  let fieldApp := VExpr.apps (.bvar (A + (F - 1 - r))) (VExpr.bvars A 0)
  let body := VExpr.apps (.const (match decl.types[entry.2.2.1]? with
      | some it => it.name.mkRec
      | none => .anonymous)
    (VLevel.params decl.recUvars)) (paramsVars ++ motivesVars ++ minorsVars ++ shiftedIdxs ++
      [fieldApp])
  have hShNoRec : ∀ e ∈ shiftedArgs,
      e.hasConst (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp he
    simp only [shiftedArgs, List.length_mapIdx] at ha
    simp only [shiftedArgs, List.getElem_mapIdx]
    rw [hasConst_liftN, hasConst_liftN, hasConst_shiftRec]
    exact hasConst_noRec_of_indOnly hwf (hArgsMeta _ (List.getElem_mem ha)).2
  unfold VInductDecl.mkRecCall
  dsimp only
  change evalExpr H M_rec v_rec (fs.reverse ++ mns.reverse ++ ms.reverse ++ ps.reverse)
    (VExpr.lams shiftedArgs body) = _
  rw [evalExpr_lams_noRec v_rec shiftedArgs body hShNoRec]
  have hDropF : (fs.reverse.drop (F - r)) = (fs.take r).reverse := by
    have hfl : fs.length = F := hflen
    rw [← hfl, ← List.reverse_take]
  have hTakeF : (fs.reverse.take (F - r)).length = F - r := by
    rw [List.length_take, List.length_reverse, hflen]; dsimp only [F, r]; omega
  have hSplitFs : fs.reverse = fs.reverse.take (F - r) ++ (fs.take r).reverse := by
    rw [← hDropF, List.take_append_drop]
  -- Helper: evaluating any `((decl.shiftRec e).liftN (M_len+N) (r+k)).liftN (F-r) k` on `xsRev ++
  -- fs.reverse ++ ...`
  have hEvalShift : ∀ (e : VExpr) (xsRev : List H.Val),
      e.LevelWF decl.uvars →
      e.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false →
      decl.hasIndOcc e = false →
      evalExpr H M_ctors v_rec (xsRev ++ (fs.reverse ++ mns.reverse ++ ms.reverse ++ ps.reverse))
        (((decl.shiftRec e).liftN (M_len + N) (r + xsRev.length)).liftN (F - r) xsRev.length) =
      evalExpr H M v_ind (xsRev ++ ((fs.take r).reverse ++ ps.reverse)) e := by
    intro e xsRev hlwf huse hno
    have hst1 : xsRev ++ (fs.reverse ++ mns.reverse ++ ms.reverse ++ ps.reverse) =
        xsRev ++ fs.reverse.take (F - r) ++ ((fs.take r).reverse ++ (mns.reverse ++ ms.reverse) ++
          ps.reverse) := by
      have h0 := congrArg (fun l =>
        xsRev ++ (l ++ mns.reverse ++ ms.reverse ++ ps.reverse)) hSplitFs
      simpa only [List.append_assoc] using h0
    rw [hst1]
    have hl1 := evalExpr_liftN H M_ctors v_rec ((decl.shiftRec e).liftN (M_len + N) (r +
      xsRev.length))
      xsRev (fs.reverse.take (F - r)) ((fs.take r).reverse ++ (mns.reverse ++ ms.reverse) ++
        ps.reverse)
    rw [hTakeF] at hl1
    rw [hl1]
    have hst2 : xsRev ++ ((fs.take r).reverse ++ (mns.reverse ++ ms.reverse) ++ ps.reverse) =
        (xsRev ++ (fs.take r).reverse) ++ (mns.reverse ++ ms.reverse) ++ ps.reverse := by
      simp only [List.append_assoc]
    rw [hst2]
    have hl2 := evalExpr_liftN H M_ctors v_rec (decl.shiftRec e)
      (xsRev ++ (fs.take r).reverse) (mns.reverse ++ ms.reverse) ps.reverse
    have hlenA : (xsRev ++ (fs.take r).reverse).length = r + xsRev.length := by
      rw [List.length_append, List.length_reverse, List.length_take]; omega
    have hlenMN : (mns.reverse ++ ms.reverse).length = M_len + N := by
      rw [List.length_append, List.length_reverse, List.length_reverse, hnlen, hmlen, Nat.add_comm]
    rw [hlenA, hlenMN] at hl2
    rw [hl2, evalExpr_shiftRec_eq hlen hlwf,
      evalExpr_addCtorsInterp_indOnly hwf v_ind _ huse,
      evalExpr_addIndTypesInterp_noOcc v_ind _ hno]
    simp only [List.append_assoc]
  -- Prove curriedLam equality by induction on `k ≤ A`:
  have hInd : ∀ (m : Nat) (k : Nat), k ≤ A → m = A - k → ∀ (xsRev : List H.Val), xsRev.length = k →
      curriedLam H M_ctors v_rec (xsRev ++ (fs.reverse ++ mns.reverse ++ ms.reverse ++ ps.reverse))
        (shiftedArgs.drop k) (fun ρ' => evalExpr H M_rec v_rec ρ' body) =
      curriedLam H M v_ind (xsRev ++ ((fs.take r).reverse ++ ps.reverse))
        (entry.2.1.drop k) (fun ρ' =>
          let xs := (ρ'.take A).reverse
          let recIdxsVal := entry.2.2.2.map (evalExpr H M v_ind ρ')
          let targetName := decl.types[entry.2.2.1]'hjLt |>.name.mkRec
          foldApps H (M_rec.val targetName us_rec)
            (ps ++ ms ++ mns ++ recIdxsVal ++ [foldApps H (fs.getD r H.empty) xs])) := by
    intro m
    induction m with
    | zero =>
      intro k hkLe hm xsRev hkx
      have hkEq : k = A := by omega
      subst hkEq
      have hshLen : shiftedArgs.length = A := by simp [shiftedArgs, A]
      rw [List.drop_of_length_le (by rw [hshLen]; exact Nat.le_refl _),
        List.drop_of_length_le (Nat.le_refl _), curriedLam, curriedLam]
      dsimp only [body]
      rw [List.getElem?_eq_getElem hjLt]
      dsimp only
      rw [evalExpr_apps_foldApps]
      have hHead : evalExpr H M_rec v_rec (xsRev ++ (fs.reverse ++ mns.reverse ++ ms.reverse ++
        ps.reverse))
          (.const decl.types[entry.2.2.1].name.mkRec (VLevel.params decl.recUvars)) =
          M_rec.val decl.types[entry.2.2.1].name.mkRec us_rec := by
        simp only [evalExpr]
        congr 1
        apply List.ext_getElem (by simp [VLevel.params, hlen])
        intro i hi1 hi2
        simp only [List.getElem_map, VLevel.params, List.getElem_range, VLevel.eval, v_rec,
          List.getD, List.getElem?_eq_getElem hi2, Option.getD_some]
      rw [hHead]
      congr 1
      have htotLen : (xsRev ++ (fs.reverse ++ mns.reverse ++ ms.reverse ++ ps.reverse)).length =
          A + F + N + M_len + P := by
        simp only [List.length_append, List.length_reverse, hkx, hflen, hnlen, hmlen, hplen,
          A, F, N, M_len, P, VInductDecl.numParams]
        omega
      have htkX : ((xsRev ++ ((fs.take r).reverse ++ ps.reverse)).take A).reverse = xsRev.reverse :=
        by
        rw [List.take_left' hkx]
      rw [htkX]
      simp only [List.map_append, List.map_singleton]
      have hP : paramsVars.map (evalExpr H M_rec v_rec (xsRev ++ (fs.reverse ++ mns.reverse ++
        ms.reverse ++ ps.reverse))) = ps := by
        dsimp only [paramsVars]
        rw [evalExpr_bvars H M_rec v_rec _ _ _ (by omega)]
        have hst : xsRev ++ (fs.reverse ++ mns.reverse ++ ms.reverse ++ ps.reverse) =
            (xsRev ++ fs.reverse ++ mns.reverse ++ ms.reverse) ++ ps.reverse := by
              simp only [List.append_assoc]
        rw [hst, List.drop_left'
          (by simp only [List.length_append, List.length_reverse, hkx, hflen, hnlen, hmlen]; omega),
          List.take_of_length_le (by rw [List.length_reverse, hplen]; exact Nat.le_refl _),
            List.reverse_reverse]
      have hM : motivesVars.map (evalExpr H M_rec v_rec (xsRev ++ (fs.reverse ++ mns.reverse ++
        ms.reverse ++ ps.reverse))) = ms := by
        dsimp only [motivesVars]
        rw [evalExpr_bvars H M_rec v_rec _ _ _ (by omega)]
        have hst : xsRev ++ (fs.reverse ++ mns.reverse ++ ms.reverse ++ ps.reverse) =
            (xsRev ++ fs.reverse ++ mns.reverse) ++ (ms.reverse ++ ps.reverse) := by
              simp only [List.append_assoc]
        rw [hst, List.drop_left'
          (by simp only [List.length_append, List.length_reverse, hkx, hflen, hnlen]; omega),
          List.take_left' (by rw [List.length_reverse, hmlen]), List.reverse_reverse]
      have hN : minorsVars.map (evalExpr H M_rec v_rec (xsRev ++ (fs.reverse ++ mns.reverse ++
        ms.reverse ++ ps.reverse))) = mns := by
        dsimp only [minorsVars]
        rw [evalExpr_bvars H M_rec v_rec _ _ _ (by omega)]
        have hst : xsRev ++ (fs.reverse ++ mns.reverse ++ ms.reverse ++ ps.reverse) =
            (xsRev ++ fs.reverse) ++ (mns.reverse ++ ms.reverse ++ ps.reverse) := by
              simp only [List.append_assoc]
        rw [hst, List.drop_left'
          (by simp only [List.length_append, List.length_reverse, hkx, hflen]; omega),
          List.append_assoc, List.take_left' (by rw [List.length_reverse, hnlen]),
            List.reverse_reverse]
      have hIdxs : shiftedIdxs.map (evalExpr H M_rec v_rec (xsRev ++ (fs.reverse ++ mns.reverse ++
        ms.reverse ++ ps.reverse))) =
          entry.2.2.2.map (evalExpr H M v_ind (xsRev ++ ((fs.take r).reverse ++ ps.reverse))) := by
        dsimp only [shiftedIdxs]
        rw [List.map_map]
        apply List.map_congr_left
        intro e he
        dsimp only [Function.comp]
        have hnoRecE : (((decl.shiftRec e).liftN (M_len + N) (r + A)).liftN (F - r) A).hasConst
            (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false := by
          rw [hasConst_liftN, hasConst_liftN, hasConst_shiftRec]
          exact hasConst_noRec_of_indOnly hwf (hIdxsMeta e he).2
        rw [evalExpr_addInductInterp_noRec v_rec _ hnoRecE, ← hkx]
        exact hEvalShift e xsRev (hIdxsMeta e he).1 (hIdxsMeta e he).2 (hRecIdxsNo e he)
      have hFapp : evalExpr H M_rec v_rec (xsRev ++ (fs.reverse ++ mns.reverse ++ ms.reverse ++
        ps.reverse)) fieldApp =
          foldApps H (fs.getD r H.empty) xsRev.reverse := by
        dsimp only [fieldApp]
        rw [evalExpr_apps_foldApps]
        have hX : (VExpr.bvars A 0).map (evalExpr H M_rec v_rec
            (xsRev ++ (fs.reverse ++ mns.reverse ++ ms.reverse ++ ps.reverse))) = xsRev.reverse :=
              by
          rw [evalExpr_bvars H M_rec v_rec _ _ _ (by omega), List.drop_zero, List.take_left' hkx]
        have hFr : evalExpr H M_rec v_rec (xsRev ++ (fs.reverse ++ mns.reverse ++ ms.reverse ++
          ps.reverse))
            (.bvar (A + (F - 1 - r))) = fs.getD r H.empty := by
          simp only [evalExpr]
          have hst : xsRev ++ (fs.reverse ++ mns.reverse ++ ms.reverse ++ ps.reverse) =
              xsRev ++ (fs.reverse ++ (mns.reverse ++ ms.reverse ++ ps.reverse)) := by
                simp only [List.append_assoc]
          rw [hst]
          have hlt1 : A + (F - 1 - r) < (xsRev ++ (fs.reverse ++ (mns.reverse ++ ms.reverse ++
            ps.reverse))).length := by
            simp only [List.length_append, List.length_reverse, hkx, hflen, hnlen, hmlen, hplen];
              omega
          have hltF : F - 1 - r < fs.reverse.length := by rw [List.length_reverse, hflen]; omega
          have hltR : r < fs.length := by omega
          rw [List.getD, List.getElem?_eq_getElem hlt1, Option.getD_some,
            List.getElem_append_right (by omega),
            List.getElem_append_left (by simp only [hkx, Nat.add_sub_cancel_left]; exact hltF),
            List.getElem_reverse]
          simp only [hkx, Nat.add_sub_cancel_left]
          rw [List.getD, List.getElem?_eq_getElem hltR, Option.getD_some]
          congr 1; omega
        rw [hX, hFr]
      rw [hP, hM, hN, hIdxs, hFapp]
    | succ m' ih =>
      intro k hkLe hm xsRev hkx
      have hkLt : k < A := by omega
      have hshLt : k < shiftedArgs.length := by simp [shiftedArgs, A, hkLt]
      rw [List.drop_eq_getElem_cons hshLt, List.drop_eq_getElem_cons hkLt, curriedLam, curriedLam]
      have hDomEq : evalExpr H M_ctors v_rec (xsRev ++ (fs.reverse ++ mns.reverse ++ ms.reverse ++
        ps.reverse))
          shiftedArgs[k] =
          evalExpr H M v_ind (xsRev ++ ((fs.take r).reverse ++ ps.reverse)) entry.2.1[k] := by
        simp only [shiftedArgs, List.getElem_mapIdx]
        have hs := hEvalShift entry.2.1[k] xsRev (hArgsMeta _ (List.getElem_mem hkLt)).1
          (hArgsMeta _ (List.getElem_mem hkLt)).2 (hRecArgsNo _ (List.getElem_mem hkLt))
        rwa [hkx] at hs
      rw [hDomEq]
      congr 1; funext x
      have hnext := ih (k + 1) (by omega) (by omega) (x :: xsRev) (by simp [hkx])
      simpa only [List.cons_append] using hnext
  have h0 := hInd A 0 (Nat.zero_le _) (by omega) [] rfl
  simpa only [List.nil_append, List.drop_zero] using h0

/-- Helper for `mkRecCall_sEq_unpacked`: shared `synCall` rewriting, motive respectfulness,
and domain transfer between `(fs1, ps1)` and `(prevRev, psCanon)`. -/
private theorem mkRecCall_prep {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us_rec : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us_rec.length = decl.recUvars)
    (hok : okInd (usIndOfRec decl us_rec))
    (hBelim : InBound (elimUnivOfRec decl us_rec))
    {d : Nat} (hd : d < decl.types.length) {ci : Nat} (hci : ci < decl.types[d].ctors.length)
    {t : Nat} (ht : t < (decl.recFieldsOf decl.types[d].ctors[ci]).length)
    {ps1 ps2 ms1 ms2 mns1 mns2 fs1 fs2 : List H.Val}
    (hps : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0) [] [] decl.params ps1 ps2)
    (hms : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) ps1.reverse ps2.reverse decl.motiveTele ms1 ms2)
    (hmns : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) (ms1.reverse ++ ps1.reverse) (ms2.reverse ++ ps2.reverse)
      decl.minorTele mns1 mns2)
    (hfs : TeleRel H (addIndTypesInterp H M decl (indFamilyX H M decl))
      (fun i => (usIndOfRec decl us_rec).getD i 0) ps1.reverse ps2.reverse
      decl.types[d].ctors[ci].fields fs1 fs2)
    :
    let us_ind := usIndOfRec decl us_rec
    let v_ind := fun i => us_ind.getD i 0
    let v_rec := fun i => us_rec.getD i 0
    let c := decl.types[d].ctors[ci]
    let entry := (decl.recFieldsOf c)[t]
    let psCanon := canonTele H M v_ind [] decl.params ps1
    let nrRev := packNR H M decl v_ind psCanon.reverse c fs1
    let prevRev := nrRev.drop (c.fields.length - entry.1)
    let M_rec := addInductInterp H M decl
    let synCall := evalExpr H M_rec v_rec (fs2.reverse ++ mns2.reverse ++ ms2.reverse ++
      ps2.reverse)
      (decl.mkRecCall c.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2)
    let ihTy1 := curriedPi H M v_ind ((fs1.take entry.1).reverse ++ ps1.reverse) entry.2.1 fun ρ' =>
      let xs := (ρ'.take entry.2.1.length).reverse
      foldApps H (ms1.getD entry.2.2.1 H.empty)
        (entry.2.2.2.map (evalExpr H M v_ind ρ') ++ [foldApps H (fs1.getD entry.1 H.empty) xs])
    let ihTy2 := curriedPi H M v_ind ((fs2.take entry.1).reverse ++ ps2.reverse) entry.2.1 fun ρ' =>
      let xs := (ρ'.take entry.2.1.length).reverse
      foldApps H (ms2.getD entry.2.2.1 H.empty)
        (entry.2.2.2.map (evalExpr H M v_ind ρ') ++ [foldApps H (fs2.getD entry.1 H.empty) xs])
    (synCall = curriedLam H M v_ind ((fs2.take entry.1).reverse ++ ps2.reverse) entry.2.1 fun ρ' =>
      let xs := (ρ'.take entry.2.1.length).reverse
      let recIdxsVal := entry.2.2.2.map (evalExpr H M v_ind ρ')
      foldApps H (M_rec.val (decl.types[entry.2.2.1]'(parseRecField_spec (recFieldsOf_spec decl c t
        ht).2.2).1).name.mkRec us_rec)
        (ps2 ++ ms2 ++ mns2 ++ recIdxsVal ++ [foldApps H (fs2.getD entry.1 H.empty) xs])) ∧
    (∀ (xs1 xs2 : List H.Val),
      TeleRel H M v_ind ((fs1.take entry.1).reverse ++ ps1.reverse)
        ((fs2.take entry.1).reverse ++ ps2.reverse) entry.2.1 xs1 xs2 →
      let r1 := entry.2.2.2.map (evalExpr H M v_ind (xs1.reverse ++ ((fs1.take entry.1).reverse ++
        ps1.reverse)))
      let r2 := entry.2.2.2.map (evalExpr H M v_ind (xs2.reverse ++ ((fs2.take entry.1).reverse ++
        ps2.reverse)))
      let w1 := foldApps H (fs1.getD entry.1 H.empty) xs1
      let w2 := foldApps H (fs2.getD entry.1 H.empty) xs2
      TeleRel H M v_ind ps1.reverse ps2.reverse
        (decl.types[entry.2.2.1]'(parseRecField_spec (recFieldsOf_spec decl c t ht).2.2).1).indices
          r1 r2 ∧
      H.sEq (indFamilyX H M decl entry.2.2.1 us_ind ps1.reverse r1.reverse) w1 w2 ∧
      foldApps H (ms1.getD entry.2.2.1 H.empty) (r1 ++ [w1]) =
        foldApps H (ms2.getD entry.2.2.1 H.empty) (r2 ++ [w2]) ∧
      H.IsSetoid (foldApps H (ms1.getD entry.2.2.1 H.empty) (r1 ++ [w1]))) ∧
    (ihTy1 = ihTy2 ∧ H.IsSetoid ihTy1) ∧
    (∀ (i : Nat) (hi : i < entry.2.1.length) (xs1 xs2 : List H.Val),
      TeleRel H M v_ind (prevRev ++ psCanon.reverse) ((fs2.take entry.1).reverse ++ ps2.reverse)
        (entry.2.1.take i) xs1 xs2 →
      evalExpr H M v_ind (xs1.reverse ++ (prevRev ++ psCanon.reverse)) entry.2.1[i] =
        evalExpr H M v_ind (xs2.reverse ++ ((fs2.take entry.1).reverse ++
          ps2.reverse)) entry.2.1[i] ∧
      H.IsSetoid (evalExpr H M v_ind (xs1.reverse ++ (prevRev ++ psCanon.reverse)) entry.2.1[i])) ∧
    (∀ (xs1 xs2 : List H.Val),
      TeleRel H M v_ind (prevRev ++ psCanon.reverse) ((fs2.take entry.1).reverse ++ ps2.reverse)
        entry.2.1 xs1 xs2 →
      TeleRel H M v_ind ((fs1.take entry.1).reverse ++ ps1.reverse)
        ((fs2.take entry.1).reverse ++ ps2.reverse) entry.2.1 xs1 xs2) ∧
    (ihTy1 = curriedPi H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 fun ρ' =>
      let xs := (ρ'.take entry.2.1.length).reverse
      foldApps H (ms1.getD entry.2.2.1 H.empty)
        (entry.2.2.2.map (evalExpr H M v_ind (xs.reverse ++ ((fs1.take entry.1).reverse ++
          ps1.reverse))) ++
          [foldApps H (fs1.getD entry.1 H.empty) xs])) := by
  intro us_ind v_ind v_rec c entry psCanon nrRev prevRev M_rec synCall ihTy1 ihTy2
  have hlenInd : us_ind.length = decl.uvars := usIndOfRec_length decl hlen
  obtain ⟨hfi, _, hparse⟩ := recFieldsOf_spec decl c t ht
  obtain ⟨hjLt, _, _, _, _⟩ := parseRecField_spec hparse
  have hgetDJ : decl.types.getD entry.2.2.1 ⟨.anonymous, [], []⟩ = decl.types[entry.2.2.1] := by
    rw [List.getD, List.getElem?_eq_getElem hjLt, Option.getD_some]
  have hm1Len : ms1.length = decl.types.length := by
    rw [hms.length_left]; simp [VInductDecl.motiveTele]
  have hm2Len : ms2.length = decl.types.length := by
    rw [hms.length_right]; simp [VInductDecl.motiveTele]
  have hn1Len : mns1.length = decl.allCtors.length := by
    rw [hmns.length_left]; simp [VInductDecl.minorTele]
  have hn2Len : mns2.length = decl.allCtors.length := by
    rw [hmns.length_right]; simp [VInductDecl.minorTele]
  have hrec := recField_recArgs_sound hcl huses hM hsub hwfb hlenInd hok hd hci ht hps hfs
  have hrec1 := recField_recArgs_sound hcl huses hM hsub hwfb hlenInd hok hd hci ht hps.refl_left
    hfs.refl_left
  have hrec2 := recField_recArgs_sound hcl huses hM hsub hwfb hlenInd hok hd hci ht
    hps.symm.refl_left hfs.symm.refl_left
  have hPwf := (hwfb.ok_valid us_ind hlenInd hok).2.1
  have hpsCanEq : canonTele H M v_ind [] decl.params ps1 = canonTele H M v_ind [] decl.params ps2 :=
    canonTele_eq_of_teleRel hps
  have hpsCanonRel : TeleRel H M v_ind [] [] decl.params ps1 psCanon :=
    teleRel_canonTele (fun i hi ys1 ys2 hys => (hPwf.sound hcl hM i hi .nil hys).1) hps
  have hpsCanonSelf : TeleRel H M v_ind [] [] decl.params psCanon psCanon :=
    hpsCanonRel.symm.refl_left
  have hpsCanIdemp : psCanon = canonTele H M v_ind [] decl.params psCanon :=
    canonTele_eq_of_teleRel hpsCanonRel
  -- Rewrite `synCall` via `evalExpr_mkRecCall`:
  have hSynEq : synCall = curriedLam H M v_ind ((fs2.take entry.1).reverse ++
    ps2.reverse) entry.2.1 fun ρ' =>
      let xs := (ρ'.take entry.2.1.length).reverse
      let recIdxsVal := entry.2.2.2.map (evalExpr H M v_ind ρ')
      foldApps H (M_rec.val decl.types[entry.2.2.1].name.mkRec us_rec)
        (ps2 ++ ms2 ++ mns2 ++ recIdxsVal ++ [foldApps H (fs2.getD entry.1 H.empty) xs]) := by
    dsimp only [synCall]
    exact evalExpr_mkRecCall huses hwfb.wf hlen hd hci ht hps.length_right hm2Len hn2Len
      hfs.length_right
  -- Shared motive + `ihTy` well-formedness:
  have hMotOf : ∀ (xs1 xs2 : List H.Val),
      TeleRel H M v_ind ((fs1.take entry.1).reverse ++ ps1.reverse)
        ((fs2.take entry.1).reverse ++ ps2.reverse) entry.2.1 xs1 xs2 →
      let r1 := entry.2.2.2.map (evalExpr H M v_ind (xs1.reverse ++ ((fs1.take entry.1).reverse ++
        ps1.reverse)))
      let r2 := entry.2.2.2.map (evalExpr H M v_ind (xs2.reverse ++ ((fs2.take entry.1).reverse ++
        ps2.reverse)))
      let w1 := foldApps H (fs1.getD entry.1 H.empty) xs1
      let w2 := foldApps H (fs2.getD entry.1 H.empty) xs2
      TeleRel H M v_ind ps1.reverse ps2.reverse decl.types[entry.2.2.1].indices r1 r2 ∧
      H.sEq (indFamilyX H M decl entry.2.2.1 us_ind ps1.reverse r1.reverse) w1 w2 ∧
      foldApps H (ms1.getD entry.2.2.1 H.empty) (r1 ++ [w1]) =
        foldApps H (ms2.getD entry.2.2.1 H.empty) (r2 ++ [w2]) ∧
      H.IsSetoid (foldApps H (ms1.getD entry.2.2.1 H.empty) (r1 ++ [w1])) := by
    intro xs1 xs2 hxs
    have hApp := hrec.2 xs1 xs2 hxs
    dsimp only at hApp
    have hIdxs12 : TeleRel H M v_ind ps1.reverse ps2.reverse decl.types[entry.2.2.1].indices
        (entry.2.2.2.map (evalExpr H M v_ind (xs1.reverse ++ ((fs1.take entry.1).reverse ++
          ps1.reverse))))
        (entry.2.2.2.map (evalExpr H M v_ind (xs2.reverse ++ ((fs2.take entry.1).reverse ++
          ps2.reverse)))) := by
      have h1 := teleRel_trans hApp.2.2.1 hApp.2.2.2.1.symm
      rw [hgetDJ] at h1
      simpa only [List.append_assoc] using h1
    have hw12 : H.sEq (indFamilyX H M decl entry.2.2.1 us_ind ps1.reverse
        (entry.2.2.2.map (evalExpr H M v_ind (xs1.reverse ++ ((fs1.take entry.1).reverse ++
          ps1.reverse)))).reverse)
        (foldApps H (fs1.getD entry.1 H.empty) xs1) (foldApps H (fs2.getD entry.1 H.empty) xs2) :=
          by
      simpa only [List.append_assoc] using hApp.2.2.2.2
    have hM := motiveTele_sEq huses hwfb.wf hlen hBelim hps hms hjLt hIdxs12 hw12
    exact ⟨hIdxs12, hw12, hM.1, hM.2.2⟩
  have hIhTy : ihTy1 = ihTy2 ∧ H.IsSetoid ihTy1 := by
    have h := curriedPi_congr_and_isSetoid2 (H := H) (M := M) (v := v_ind)
      (ρ1 := (fs1.take entry.1).reverse ++ ps1.reverse) (ρ2 :=
        (fs2.take entry.1).reverse ++ ps2.reverse)
      (tele := entry.2.1)
      (ty1 := fun ρ' =>
        let xs := (ρ'.take entry.2.1.length).reverse
        foldApps H (ms1.getD entry.2.2.1 H.empty)
          (entry.2.2.2.map (evalExpr H M v_ind ρ') ++ [foldApps H (fs1.getD entry.1 H.empty) xs]))
      (ty2 := fun ρ' =>
        let xs := (ρ'.take entry.2.1.length).reverse
        foldApps H (ms2.getD entry.2.2.1 H.empty)
          (entry.2.2.2.map (evalExpr H M v_ind ρ') ++ [foldApps H (fs2.getD entry.1 H.empty) xs]))
      (fun xs1 xs2 hxs => by
        rw [List.take_left' (by rw [List.length_reverse, hxs.length_left]),
          List.take_left' (by rw [List.length_reverse, hxs.length_right]),
          List.reverse_reverse, List.reverse_reverse]
        have hm := hMotOf xs1 xs2 hxs
        exact ⟨hm.2.2.1, hm.2.2.2⟩)
      (fun i hi xs1 xs2 hxs =>
        ⟨by simpa only [List.append_assoc] using (hrec.1 i hi xs1 xs2 hxs).1,
         by simpa only [List.append_assoc] using (hrec.1 i hi xs1 xs2 hxs).2.2⟩)
    exact h
  -- Shared domain transfer `prevRev ++ psCanon.reverse` → `(fs1.take r).reverse ++ ps1.reverse`:
  have hDomPrev : ∀ (i : Nat) (hi : i < entry.2.1.length) (xs1 xs2 : List H.Val),
      TeleRel H M v_ind (prevRev ++ psCanon.reverse) ((fs2.take entry.1).reverse ++ ps2.reverse)
        (entry.2.1.take i) xs1 xs2 →
      evalExpr H M v_ind (xs1.reverse ++ (prevRev ++ psCanon.reverse)) entry.2.1[i] =
        evalExpr H M v_ind (xs2.reverse ++ ((fs2.take entry.1).reverse ++
          ps2.reverse)) entry.2.1[i] ∧
      H.IsSetoid (evalExpr H M v_ind (xs1.reverse ++ (prevRev ++ psCanon.reverse)) entry.2.1[i]) :=
        by
    intro i hi xs1 xs2 hxs
    -- Transfer `TeleRel` from `(prevRev ++ psCanon.reverse, fs2 ++ ps2)` to `(fs1 ++ ps1, fs2 ++
    -- ps2)`:
    have htr : ∀ (m : Nat) (hm : m ≤ entry.2.1.length) (ys1 ys2 : List H.Val),
        TeleRel H M v_ind (prevRev ++ psCanon.reverse) ((fs2.take entry.1).reverse ++ ps2.reverse)
          (entry.2.1.take m) ys1 ys2 →
        TeleRel H M v_ind ((fs1.take entry.1).reverse ++ ps1.reverse)
          ((fs2.take entry.1).reverse ++ ps2.reverse) (entry.2.1.take m) ys1 ys2 := by
      intro m hm
      induction m with
      | zero => intro ys1 ys2 h; cases h; exact .nil
      | succ m' ihm =>
        intro ys1 ys2 h
        have hm' : m' < entry.2.1.length := hm
        have hlen1 : ys1.length = m' + 1 := by rw [h.length_left, List.length_take]; omega
        have hlen2 : ys2.length = m' + 1 := by rw [h.length_right, List.length_take]; omega
        have hprP : TeleRel H M v_ind (prevRev ++ psCanon.reverse) ((fs2.take entry.1).reverse ++
          ps2.reverse)
            (entry.2.1.take m') (ys1.take m') (ys2.take m') := by
          have h0 := teleRel_take (n := m') h
          rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt (Nat.lt_succ_self m'))] at h0
          exact h0
        have hprO := ihm (Nat.le_of_lt hm') _ _ hprP
        have hStep := hrec.1 m' hm' _ _ hprO
        have hStep1 := hrec1.1 m' hm' _ _ hprO.refl_left
        have hkm1 : m' < ys1.length := by omega
        have hkm2 : m' < ys2.length := by omega
        have htk1 : ys1.take m' ++ [ys1[m']] = ys1 := by
          rw [← List.take_succ_eq_append_getElem hkm1, List.take_of_length_le (by omega)]
        have htk2 : ys2.take m' ++ [ys2[m']] = ys2 := by
          rw [← List.take_succ_eq_append_getElem hkm2, List.take_of_length_le (by omega)]
        have htkT : entry.2.1.take m' ++ [entry.2.1[m']] = entry.2.1.take (m' + 1) :=
          (List.take_succ_eq_append_getElem hm').symm
        rw [← htkT, ← htk1, ← htk2]
        apply hprO.append
        have hck := (teleRel_getElem_sEq h m' (by rw [List.length_take]; omega)).2
        simp only [List.getElem_take] at hck
        rw [List.getD, List.getElem?_eq_getElem hkm1, Option.getD_some,
          List.getD, List.getElem?_eq_getElem hkm2, Option.getD_some] at hck
        have hEqD : evalExpr H M v_ind ((ys1.take m').reverse ++ ((fs1.take entry.1).reverse ++
          ps1.reverse))
            entry.2.1[m'] =
            evalExpr H M v_ind ((ys1.take m').reverse ++ (prevRev ++
              psCanon.reverse)) entry.2.1[m'] := by
          simpa only [List.append_assoc] using hStep1.2.1
        exact .cons (by simpa only [List.append_assoc] using hStep.1)
          (by simpa only [List.append_assoc] using hStep.2.2) (by rw [hEqD]; exact hck) .nil
    have hxsO := htr i (Nat.le_of_lt hi) xs1 xs2 hxs
    have hStep := hrec.1 i hi xs1 xs2 hxsO
    have hStep1 := hrec1.1 i hi xs1 xs1 hxsO.refl_left
    have hEq1 : evalExpr H M v_ind (xs1.reverse ++ (prevRev ++ psCanon.reverse)) entry.2.1[i] =
        evalExpr H M v_ind (xs1.reverse ++ ((fs1.take entry.1).reverse ++
          ps1.reverse)) entry.2.1[i] := by
      simpa only [List.append_assoc] using hStep1.2.1.symm
    exact ⟨hEq1.trans (by simpa only [List.append_assoc] using hStep.1),
      by rw [hEq1]; simpa only [List.append_assoc] using hStep.2.2⟩
  -- Shared transfer for full `entry.2.1`:
  have hFullPrevToOrig : ∀ (xs1 xs2 : List H.Val),
      TeleRel H M v_ind (prevRev ++ psCanon.reverse) ((fs2.take entry.1).reverse ++ ps2.reverse)
        entry.2.1 xs1 xs2 →
      TeleRel H M v_ind ((fs1.take entry.1).reverse ++ ps1.reverse)
        ((fs2.take entry.1).reverse ++ ps2.reverse) entry.2.1 xs1 xs2 := by
    intro xs1 xs2 h
    have htr : ∀ (m : Nat) (hm : m ≤ entry.2.1.length),
        TeleRel H M v_ind ((fs1.take entry.1).reverse ++ ps1.reverse)
          ((fs2.take entry.1).reverse ++
            ps2.reverse) (entry.2.1.take m) (xs1.take m) (xs2.take m) := by
      intro m hm
      induction m with
      | zero => simp [TeleRel.nil]
      | succ m' ihm =>
        have hm' : m' < entry.2.1.length := hm
        have hpr := ihm (Nat.le_of_lt hm')
        have hStep := hrec.1 m' hm' _ _ hpr
        have hStep1 := hrec1.1 m' hm' _ _ hpr.refl_left
        have hm1 : m' < xs1.length := by rw [h.length_left]; omega
        have hm2 : m' < xs2.length := by rw [h.length_right]; omega
        have hck := (teleRel_getElem_sEq h m' hm').2
        rw [List.getD, List.getElem?_eq_getElem hm1, Option.getD_some,
          List.getD, List.getElem?_eq_getElem hm2, Option.getD_some] at hck
        rw [List.take_succ_eq_append_getElem hm', List.take_succ_eq_append_getElem hm1,
          List.take_succ_eq_append_getElem hm2]
        apply hpr.append
        have hEqD : evalExpr H M v_ind ((xs1.take m').reverse ++ ((fs1.take entry.1).reverse ++
          ps1.reverse))
            entry.2.1[m'] =
            evalExpr H M v_ind ((xs1.take m').reverse ++ (prevRev ++
              psCanon.reverse)) entry.2.1[m'] := by
          simpa only [List.append_assoc] using hStep1.2.1
        exact .cons (by simpa only [List.append_assoc] using hStep.1)
          (by simpa only [List.append_assoc] using hStep.2.2) (by rw [hEqD]; exact hck) .nil
    have hfull := htr entry.2.1.length (Nat.le_refl _)
    have htk1 : xs1.take entry.2.1.length = xs1 :=
      List.take_of_length_le (by rw [h.length_left]; exact Nat.le_refl _)
    have htk2 : xs2.take entry.2.1.length = xs2 :=
      List.take_of_length_le (by rw [h.length_right]; exact Nat.le_refl _)
    rwa [List.take_length, htk1, htk2] at hfull
  -- Helper: `ihTy1` equals `curriedPi` over `prevRev ++ psCanon.reverse`:
  have hIhTyPrev : ihTy1 = curriedPi H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 fun ρ' =>
      let xs := (ρ'.take entry.2.1.length).reverse
      foldApps H (ms1.getD entry.2.2.1 H.empty)
        (entry.2.2.2.map (evalExpr H M v_ind (xs.reverse ++ ((fs1.take entry.1).reverse ++
          ps1.reverse))) ++
          [foldApps H (fs1.getD entry.1 H.empty) xs]) := by
    have h0 := curriedPi_congr_and_isSetoid2 (H := H) (M := M) (v := v_ind)
      (ρ1 := (fs1.take entry.1).reverse ++ ps1.reverse) (ρ2 := prevRev ++ psCanon.reverse)
      (tele := entry.2.1)
      (ty1 := fun ρ' =>
        let xs := (ρ'.take entry.2.1.length).reverse
        foldApps H (ms1.getD entry.2.2.1 H.empty)
          (entry.2.2.2.map (evalExpr H M v_ind ρ') ++ [foldApps H (fs1.getD entry.1 H.empty) xs]))
      (ty2 := fun ρ' =>
        let xs := (ρ'.take entry.2.1.length).reverse
        foldApps H (ms1.getD entry.2.2.1 H.empty)
          (entry.2.2.2.map (evalExpr H M v_ind (xs.reverse ++ ((fs1.take entry.1).reverse ++
            ps1.reverse))) ++
            [foldApps H (fs1.getD entry.1 H.empty) xs]))
      (fun xs1 xs2 hxs => by
        rw [List.take_left' (by rw [List.length_reverse, hxs.length_left]),
          List.take_left' (by rw [List.length_reverse, hxs.length_right]),
          List.reverse_reverse, List.reverse_reverse]
        have hxsO : TeleRel H M v_ind ((fs1.take entry.1).reverse ++ ps1.reverse)
            ((fs1.take entry.1).reverse ++ ps1.reverse) entry.2.1 xs1 xs2 := by
          have htr : ∀ (m : Nat) (hm : m ≤ entry.2.1.length),
              TeleRel H M v_ind ((fs1.take entry.1).reverse ++ ps1.reverse)
                ((fs1.take entry.1).reverse ++
                  ps1.reverse) (entry.2.1.take m) (xs1.take m) (xs2.take m) := by
            intro m hm
            induction m with
            | zero => simp [TeleRel.nil]
            | succ m' ihm =>
              have hm' : m' < entry.2.1.length := hm
              have hpr := ihm (Nat.le_of_lt hm')
              have hStep := hrec1.1 m' hm' _ _ hpr
              have hm1 : m' < xs1.length := by rw [hxs.length_left]; omega
              have hm2 : m' < xs2.length := by rw [hxs.length_right]; omega
              have hck := (teleRel_getElem_sEq hxs m' hm').2
              rw [List.getD, List.getElem?_eq_getElem hm1, Option.getD_some,
                List.getD, List.getElem?_eq_getElem hm2, Option.getD_some] at hck
              rw [List.take_succ_eq_append_getElem hm', List.take_succ_eq_append_getElem hm1,
                List.take_succ_eq_append_getElem hm2]
              exact hpr.append (.cons (by simpa only [List.append_assoc] using hStep.1)
                (by simpa only [List.append_assoc] using hStep.2.2) hck .nil)
          have hfull := htr entry.2.1.length (Nat.le_refl _)
          have htk1 : xs1.take entry.2.1.length = xs1 :=
            List.take_of_length_le (by rw [hxs.length_left]; exact Nat.le_refl _)
          have htk2 : xs2.take entry.2.1.length = xs2 :=
            List.take_of_length_le (by rw [hxs.length_right]; exact Nat.le_refl _)
          rwa [List.take_length, htk1, htk2] at hfull
        have hApp1 := hrec1.2 xs1 xs2 hxsO
        dsimp only at hApp1
        have hIdxs12 : TeleRel H M v_ind ps1.reverse ps1.reverse decl.types[entry.2.2.1].indices
            (entry.2.2.2.map (evalExpr H M v_ind (xs1.reverse ++ ((fs1.take entry.1).reverse ++
              ps1.reverse))))
            (entry.2.2.2.map (evalExpr H M v_ind (xs2.reverse ++ ((fs1.take entry.1).reverse ++
              ps1.reverse)))) := by
          have h1 := teleRel_trans hApp1.2.2.1 hApp1.2.2.2.1.symm
          rw [hgetDJ] at h1
          simpa only [List.append_assoc] using h1
        have hw12 : H.sEq (indFamilyX H M decl entry.2.2.1 us_ind ps1.reverse
            (entry.2.2.2.map (evalExpr H M v_ind (xs1.reverse ++ ((fs1.take entry.1).reverse ++
              ps1.reverse)))).reverse)
            (foldApps H (fs1.getD entry.1 H.empty) xs1) (foldApps H (fs1.getD entry.1 H.empty)
              xs2) := by
          simpa only [List.append_assoc] using hApp1.2.2.2.2
        have hM1 := motiveTele_sEq huses hwfb.wf hlen hBelim hps.refl_left hms.refl_left hjLt
          hIdxs12 hw12
        exact ⟨hM1.1, hM1.2.2⟩)
      (fun i hi xs1 xs2 hxs => by
        have htr : ∀ (m : Nat) (hm : m ≤ i),
            TeleRel H M v_ind ((fs1.take entry.1).reverse ++ ps1.reverse)
              ((fs1.take entry.1).reverse ++
                ps1.reverse) (entry.2.1.take m) (xs1.take m) (xs2.take m) := by
          intro m hm
          induction m with
          | zero => simp [TeleRel.nil]
          | succ m' ihm =>
            have hm' : m' < i := hm
            have hmLt : m' < entry.2.1.length := by omega
            have hpr := ihm (Nat.le_of_lt hm')
            have hStep := hrec1.1 m' hmLt _ _ hpr
            have hm1 : m' < xs1.length := by rw [hxs.length_left, List.length_take]; omega
            have hm2 : m' < xs2.length := by rw [hxs.length_right, List.length_take]; omega
            have hck := (teleRel_getElem_sEq hxs m' (by rw [List.length_take]; omega)).2
            simp only [List.getElem_take] at hck
            rw [List.getD, List.getElem?_eq_getElem hm1, Option.getD_some,
              List.getD, List.getElem?_eq_getElem hm2, Option.getD_some] at hck
            rw [List.take_succ_eq_append_getElem hmLt, List.take_succ_eq_append_getElem hm1,
              List.take_succ_eq_append_getElem hm2]
            exact hpr.append (.cons (by simpa only [List.append_assoc] using hStep.1)
              (by simpa only [List.append_assoc] using hStep.2.2) hck .nil)
        have hxsO : TeleRel H M v_ind ((fs1.take entry.1).reverse ++ ps1.reverse)
            ((fs1.take entry.1).reverse ++ ps1.reverse) (entry.2.1.take i) xs1 xs2 := by
          have hfull := htr i (Nat.le_refl _)
          have htk1 : xs1.take i = xs1 :=
            List.take_of_length_le (by rw [hxs.length_left, List.length_take]; omega)
          have htk2 : xs2.take i = xs2 :=
            List.take_of_length_le (by rw [hxs.length_right, List.length_take]; omega)
          rwa [htk1, htk2] at hfull
        have hStep := hrec1.1 i hi xs1 xs2 hxsO
        exact ⟨by simpa only [List.append_assoc] using hStep.2.1,
          by simpa only [List.append_assoc] using hStep.2.2⟩)
    exact h0.1
  exact ⟨hSynEq, hMotOf, hIhTy, hDomPrev, hFullPrevToOrig, hIhTyPrev⟩

/-- Helper for `mkRecCall_sEq_unpacked`: `level ≥ 1` regime (`recValidNode`). -/
private theorem mkRecCall_reg2_pos {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us_rec : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us_rec.length = decl.recUvars)
    (hok : okInd (usIndOfRec decl us_rec))
    (hBelim : InBound (elimUnivOfRec decl us_rec))
    {d : Nat} (hd : d < decl.types.length) {ci : Nat} (hci : ci < decl.types[d].ctors.length)
    {t : Nat} (ht : t < (decl.recFieldsOf decl.types[d].ctors[ci]).length)
    {ps1 ps2 ms1 ms2 mns1 mns2 fs1 fs2 : List H.Val}
    (hps : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0) [] [] decl.params ps1 ps2)
    (hms : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) ps1.reverse ps2.reverse decl.motiveTele ms1 ms2)
    (hmns : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) (ms1.reverse ++ ps1.reverse) (ms2.reverse ++ ps2.reverse)
      decl.minorTele mns1 mns2)
    (hfs : TeleRel H (addIndTypesInterp H M decl (indFamilyX H M decl))
      (fun i => (usIndOfRec decl us_rec).getD i 0) ps1.reverse ps2.reverse
      decl.types[d].ctors[ci].fields fs1 fs2)
    (hlev : decl.level.eval (fun i => (usIndOfRec decl us_rec).getD i 0) ≠ 0)
    (hacc : Acc (NodeChild H M decl (fun i => (usIndOfRec decl us_rec).getD i 0)
        (canonTele H M (fun i => (usIndOfRec decl us_rec).getD i 0) [] decl.params ps1).reverse)
      (packNode H M decl (fun i => (usIndOfRec decl us_rec).getD i 0)
        (canonTele H M (fun i => (usIndOfRec decl us_rec).getD i 0) [] decl.params ps1).reverse
        d ci decl.types[d].ctors[ci] fs1)) :
    let us_ind := usIndOfRec decl us_rec
    let v_ind := fun i => us_ind.getD i 0
    let v_rec := fun i => us_rec.getD i 0
    let c := decl.types[d].ctors[ci]
    let entry := (decl.recFieldsOf c)[t]
    let psCanon := canonTele H M v_ind [] decl.params ps1
    let nrRev := packNR H M decl v_ind psCanon.reverse c fs1
    let prevRev := nrRev.drop (c.fields.length - entry.1)
    let M_rec := addInductInterp H M decl
    let synCall := evalExpr H M_rec v_rec (fs2.reverse ++ mns2.reverse ++ ms2.reverse ++
      ps2.reverse)
      (decl.mkRecCall c.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2)
    let ihTy1 := curriedPi H M v_ind ((fs1.take entry.1).reverse ++ ps1.reverse) entry.2.1 fun ρ' =>
      let xs := (ρ'.take entry.2.1.length).reverse
      foldApps H (ms1.getD entry.2.2.1 H.empty)
        (entry.2.2.2.map (evalExpr H M v_ind ρ') ++ [foldApps H (fs1.getD entry.1 H.empty) xs])
    let shape := H.pair (H.pair (H.natVal d) (H.natVal ci)) (encodeList H nrRev)
    let f := packBranch H M decl v_ind psCanon.reverse c fs1
    let w := H.pair shape f
    let unpCall := curriedLam H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 fun ρ' =>
      let xs := canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
        (ρ'.take entry.2.1.length).reverse
      let b := H.pair (H.natVal t) (tupleIndicator H M v_ind (prevRev ++
        psCanon.reverse) entry.2.1 xs)
      @dite _ (w = H.pair shape f ∧ H.mem b (branchSet H M decl v_ind psCanon.reverse shape))
        (Classical.propDecidable _)
        (fun hch' => recValidNode H M decl v_ind psCanon.reverse mns1 (H.rawApp f b)
          (Acc.inv hacc ⟨shape, f, b, hch'.1, hch'.2, rfl⟩))
        (fun _ => H.empty)
    H.sEq ihTy1 unpCall synCall := by
  intro us_ind v_ind v_rec c entry psCanon nrRev prevRev M_rec synCall ihTy1
  have hlenInd : us_ind.length = decl.uvars := usIndOfRec_length decl hlen
  obtain ⟨hfi, _, hparse⟩ := recFieldsOf_spec decl c t ht
  obtain ⟨hjLt, _, _, _, _⟩ := parseRecField_spec hparse
  have hgetDJ : decl.types.getD entry.2.2.1 ⟨.anonymous, [], []⟩ = decl.types[entry.2.2.1] := by
    rw [List.getD, List.getElem?_eq_getElem hjLt, Option.getD_some]
  have hrec := recField_recArgs_sound hcl huses hM hsub hwfb hlenInd hok hd hci ht hps hfs
  have hrec1 := recField_recArgs_sound hcl huses hM hsub hwfb hlenInd hok hd hci ht hps.refl_left
    hfs.refl_left
  have hPwf := (hwfb.ok_valid us_ind hlenInd hok).2.1
  have hpsCanEq : canonTele H M v_ind [] decl.params ps1 = canonTele H M v_ind [] decl.params ps2 :=
    canonTele_eq_of_teleRel hps
  have hpsCanonRel : TeleRel H M v_ind [] [] decl.params ps1 psCanon :=
    teleRel_canonTele (fun i hi ys1 ys2 hys => (hPwf.sound hcl hM i hi .nil hys).1) hps
  have hpsCanonSelf : TeleRel H M v_ind [] [] decl.params psCanon psCanon :=
    hpsCanonRel.symm.refl_left
  obtain ⟨hSynEq, hMotOf, _, hDomPrev, hFullPrevToOrig, hIhTyPrev⟩ :=
    mkRecCall_prep hcl huses hM hsub hwfb hlen hok hBelim hd hci ht hps hms hmns hfs
  dsimp only [synCall, ihTy1, M_rec, prevRev, nrRev, psCanon, entry, c, v_rec, v_ind,
    us_ind] at hSynEq hIhTyPrev ⊢
  rw [hSynEq, hIhTyPrev]
  obtain ⟨lev, hlevEq⟩ := Nat.exists_eq_succ_of_ne_zero hlev
  have hPack1 := ctor_pack_sound hcl huses hM hsub hwfb hlenInd hok hd hci hps.refl_left
    hfs.refl_left
  have hPiS := validNR_recField_w2_isSetoid hcl huses hM hwfb hlenInd hok hlevEq hd hci
    hpsCanonSelf hPack1.2.1 ht
  let shape := H.pair (H.pair (H.natVal d) (H.natVal ci)) (encodeList H nrRev)
  let f := packBranch H M decl v_ind psCanon.reverse c fs1
  let w := H.pair shape f
  have hLam := curriedLam_sEq_curriedPi2 (H := H) (M := M) (v := v_ind)
    (ρ1 := prevRev ++ psCanon.reverse) (ρ2 := (fs2.take entry.1).reverse ++ ps2.reverse)
    (tele := entry.2.1)
    (ty1 := fun ρ' =>
      let xs := (ρ'.take entry.2.1.length).reverse
      foldApps H (ms1.getD entry.2.2.1 H.empty)
        (entry.2.2.2.map (evalExpr H M v_ind (xs.reverse ++ ((fs1.take entry.1).reverse ++
          ps1.reverse))) ++
          [foldApps H (fs1.getD entry.1 H.empty) xs]))
    (ty2 := fun ρ' =>
      let xs := (ρ'.take entry.2.1.length).reverse
      foldApps H (ms2.getD entry.2.2.1 H.empty)
        (entry.2.2.2.map (evalExpr H M v_ind ρ') ++ [foldApps H (fs2.getD entry.1 H.empty) xs]))
    (body1 := fun ρ' =>
      let xs := canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
        (ρ'.take entry.2.1.length).reverse
      let b := H.pair (H.natVal t) (tupleIndicator H M v_ind (prevRev ++
        psCanon.reverse) entry.2.1 xs)
      @dite _ (w = H.pair shape f ∧ H.mem b (branchSet H M decl v_ind psCanon.reverse shape))
        (Classical.propDecidable _)
        (fun hch' => recValidNode H M decl v_ind psCanon.reverse mns1 (H.rawApp f b)
          (Acc.inv hacc ⟨shape, f, b, hch'.1, hch'.2, rfl⟩))
        (fun _ => H.empty))
    (body2 := fun ρ' =>
      let xs := (ρ'.take entry.2.1.length).reverse
      let recIdxsVal := entry.2.2.2.map (evalExpr H M v_ind ρ')
      foldApps H (M_rec.val decl.types[entry.2.2.1].name.mkRec us_rec)
        (ps2 ++ ms2 ++ mns2 ++ recIdxsVal ++ [foldApps H (fs2.getD entry.1 H.empty) xs]))
    (fun xs1 xs2 hxs => by
      have hxsO := hFullPrevToOrig xs1 xs2 hxs
      have hm := hMotOf xs1 xs2 hxsO
      have hApp := hrec.2 xs1 xs2 hxsO
      dsimp only at hApp
      rw [List.take_left' (by rw [List.length_reverse, hxs.length_left]),
        List.take_left' (by rw [List.length_reverse, hxs.length_right]),
        List.reverse_reverse, List.reverse_reverse]
      refine ⟨hm.2.2.1, hm.2.2.2, ?_⟩
      dsimp only
      have hDomMem := tupleIndicator_mem_branchDom hPiS hApp.1
      have hnrLen1 : nrRev.length = c.fields.length :=
        packNR_length H M decl v_ind psCanon.reverse c fs1 hfs.length_left
      have hbMem : H.mem (H.pair (H.natVal t)
          (tupleIndicator H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
            (canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs1)))
          (branchSet H M decl v_ind psCanon.reverse shape) := by
        dsimp only [shape]
        rw [branchSet_eq_of_tag hd hci nrRev hnrLen1, branchSetOfCtor, mem_listUnion]
        exact ⟨_, List.mem_mapIdx.mpr ⟨t, ht, rfl⟩, H.mem_image.mpr ⟨_, hDomMem, rfl⟩⟩
      rw [dite_eq_left ⟨rfl, hbMem⟩]
      have hraw := rawApp_packBranch (H := H) (M := M) (decl := decl) (v := v_ind)
        (psCanonRev := psCanon.reverse) (c := c) (vals := fs1) ht hApp.1 hDomMem
      have hw12 := hm.2.1
      have hInd := indFamilyX_eq_and_isSetoid hcl huses hM hwfb hlenInd hok hjLt hps hm.1
      have hw2Mem : H.mem (foldApps H (fs2.getD entry.1 H.empty) xs2)
          (H.car (indFamilyX H M decl entry.2.2.1 us_ind ps2.reverse
            (entry.2.2.2.map (evalExpr H M v_ind (xs2.reverse ++ ((fs2.take entry.1).reverse ++
              ps2.reverse)))).reverse)) :=
        hInd.1 ▸ hInd.2.sEq_mem_right hw12
      rw [addInductInterp_rec_apply hcl huses hM hwfb hlen hok hjLt hps.symm.refl_left
        hms.symm.refl_left hmns.symm.refl_left hm.1.symm.refl_left hw2Mem]
      rw [ite_eq_right hlev]
      -- Extract `ValidNode` for `w1 = w2` and equality `H.rawApp f b = w1 = w2`!
      have hwEq : foldApps H (fs1.getD entry.1 H.empty) xs1 =
        foldApps H (fs2.getD entry.1 H.empty) xs2 ∧
          ValidNode H M decl v_ind psCanon.reverse (foldApps H (fs1.getD entry.1 H.empty) xs1)
            entry.2.2.1 (canonTele H M v_ind ps1.reverse decl.types[entry.2.2.1].indices
              (entry.2.2.2.map (evalExpr H M v_ind (xs1.reverse ++ ((fs1.take entry.1).reverse ++
                ps1.reverse))))) := by
        dsimp only [indFamilyX] at hw12
        rw [ite_eq_right hlev, List.reverse_reverse, List.reverse_reverse, H.sEq_sDisc, H.mem_sep,
          hgetDJ] at hw12
        exact ⟨hw12.2, hw12.1.2⟩
      -- Also `H.rawApp f b = foldApps fs1[r] xsCan = foldApps fs1[r] xs1`!
      have hrawEq : H.rawApp f (H.pair (H.natVal t)
          (tupleIndicator H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
            (canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs1))) =
          foldApps H (fs1.getD entry.1 H.empty) xs1 := by
        rw [show H.rawApp f _ = foldApps H (fs1.getD entry.1 H.empty)
          (canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs1) from hraw]
        have hxsCanOrig : TeleRel H M v_ind ((fs1.take entry.1).reverse ++ ps1.reverse)
            ((fs1.take entry.1).reverse ++ ps1.reverse) entry.2.1
            (canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs1) xs1 := by
          have hxs1P : TeleRel H M v_ind (prevRev ++ psCanon.reverse) (prevRev ++ psCanon.reverse)
              entry.2.1 xs1 xs1 := hxs.refl_left
          have hcan1 := teleRel_canonTele
            (fun i hi ys1 ys2 hys => by
              have hysO : TeleRel H M v_ind ((fs1.take entry.1).reverse ++ ps1.reverse)
                  ((fs1.take entry.1).reverse ++ ps1.reverse) (entry.2.1.take i) ys1 ys2 := by
                have htr : ∀ (m : Nat) (hm : m ≤ i),
                    TeleRel H M v_ind ((fs1.take entry.1).reverse ++ ps1.reverse)
                      ((fs1.take entry.1).reverse ++
                        ps1.reverse) (entry.2.1.take m) (ys1.take m) (ys2.take m) := by
                  intro m hm
                  induction m with
                  | zero => simp [TeleRel.nil]
                  | succ m' ihm =>
                    have hm' : m' < i := hm
                    have hmLt : m' < entry.2.1.length := by omega
                    have hpr := ihm (Nat.le_of_lt hm')
                    have hrec1 := recField_recArgs_sound hcl huses hM hsub hwfb hlenInd hok hd hci
                      ht
                      hps.refl_left hfs.refl_left
                    have hStep := hrec1.1 m' hmLt _ _ hpr
                    have hStep1 := hrec1.1 m' hmLt _ _ hpr.refl_left
                    have hm1 : m' < ys1.length := by rw [hys.length_left, List.length_take]; omega
                    have hm2 : m' < ys2.length := by rw [hys.length_right, List.length_take]; omega
                    have hck := (teleRel_getElem_sEq hys m' (by rw [List.length_take]; omega)).2
                    simp only [List.getElem_take] at hck
                    rw [List.getD, List.getElem?_eq_getElem hm1, Option.getD_some,
                      List.getD, List.getElem?_eq_getElem hm2, Option.getD_some] at hck
                    rw [List.take_succ_eq_append_getElem hmLt, List.take_succ_eq_append_getElem hm1,
                      List.take_succ_eq_append_getElem hm2]
                    have hEqD : evalExpr H M v_ind ((ys1.take m').reverse ++
                      ((fs1.take entry.1).reverse ++ ps1.reverse))
                        entry.2.1[m'] =
                        evalExpr H M v_ind ((ys1.take m').reverse ++ (prevRev ++
                          psCanon.reverse)) entry.2.1[m'] := by
                      simpa only [List.append_assoc] using hStep1.2.1
                    exact hpr.append (.cons (by simpa only [List.append_assoc] using hStep.1)
                      (by simpa only [List.append_assoc] using hStep.2.2) (by rw [hEqD]; exact hck)
                        .nil)
                have hfull := htr i (Nat.le_refl _)
                have htk1 : ys1.take i = ys1 :=
                  List.take_of_length_le (by rw [hys.length_left, List.length_take]; omega)
                have htk2 : ys2.take i = ys2 :=
                  List.take_of_length_le (by rw [hys.length_right, List.length_take]; omega)
                rwa [htk1, htk2] at hfull
              have hrec1 := recField_recArgs_sound hcl huses hM hsub hwfb hlenInd hok hd hci ht
                hps.refl_left hfs.refl_left
              have h1 := hrec1.1 i hi ys1 ys2 hysO
              have h1s := hrec1.1 i hi ys1 ys1 hysO.refl_left
              have h2s := hrec1.1 i hi ys2 ys2 hysO.symm.refl_left
              simpa only [List.append_assoc] using h1s.2.1.symm.trans (h1.1.trans h2s.2.1))
            hxs1P
          -- Convert `hcan1.symm` from `prevRev ++ psCanon.reverse` to `(fs1.take r).reverse ++
          -- ps1.reverse`:
          have htr : ∀ (m : Nat) (hm : m ≤ entry.2.1.length),
              TeleRel H M v_ind ((fs1.take entry.1).reverse ++ ps1.reverse)
                ((fs1.take entry.1).reverse ++ ps1.reverse) (entry.2.1.take m)
                ((canonTele H M v_ind (prevRev ++
                  psCanon.reverse) entry.2.1 xs1).take m) (xs1.take m) := by
            intro m hm
            induction m with
            | zero => simp [TeleRel.nil]
            | succ m' ihm =>
              have hm' : m' < entry.2.1.length := hm
              have hpr := ihm (Nat.le_of_lt hm')
              have hrec1 := recField_recArgs_sound hcl huses hM hsub hwfb hlenInd hok hd hci ht
                hps.refl_left hfs.refl_left
              have hStep := hrec1.1 m' hm' _ _ hpr
              have hStep1 := hrec1.1 m' hm' _ _ hpr.refl_left
              have hm1 : m' < (canonTele H M v_ind (prevRev ++
                psCanon.reverse) entry.2.1 xs1).length := by
                rw [hcan1.length_right]; omega
              have hm2 : m' < xs1.length := by rw [hcan1.length_left]; omega
              have hck := (teleRel_getElem_sEq hcan1.symm m' hm').2
              rw [List.getD, List.getElem?_eq_getElem hm1, Option.getD_some,
                List.getD, List.getElem?_eq_getElem hm2, Option.getD_some] at hck
              rw [List.take_succ_eq_append_getElem hm', List.take_succ_eq_append_getElem hm1,
                List.take_succ_eq_append_getElem hm2]
              have hEqD : evalExpr H M v_ind
                  (((canonTele H M v_ind (prevRev ++
                    psCanon.reverse) entry.2.1 xs1).take m').reverse ++
                    ((fs1.take entry.1).reverse ++ ps1.reverse)) entry.2.1[m'] =
                  evalExpr H M v_ind
                    (((canonTele H M v_ind (prevRev ++
                      psCanon.reverse) entry.2.1 xs1).take m').reverse ++
                      (prevRev ++ psCanon.reverse)) entry.2.1[m'] := by
                simpa only [List.append_assoc] using hStep1.2.1
              exact hpr.append (.cons (by simpa only [List.append_assoc] using hStep.1)
                (by simpa only [List.append_assoc] using hStep.2.2) (by rw [hEqD]; exact hck) .nil)
          have hfull := htr entry.2.1.length (Nat.le_refl _)
          have htk1 : (canonTele H M v_ind (prevRev ++
            psCanon.reverse) entry.2.1 xs1).take entry.2.1.length =
              canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs1 :=
            List.take_of_length_le (by rw [hcan1.length_right]; exact Nat.le_refl _)
          have htk2 : xs1.take entry.2.1.length = xs1 :=
            List.take_of_length_le (by rw [hcan1.length_left]; exact Nat.le_refl _)
          rwa [List.take_length, htk1, htk2] at hfull
        have hAppCan := (recField_recArgs_sound hcl huses hM hsub hwfb hlenInd hok hd hci ht
          hps.refl_left hfs.refl_left).2 _ _ hxsCanOrig
        have hEqC := hAppCan.2.2.2.2
        dsimp only [indFamilyX] at hEqC
        rw [ite_eq_right hlev, H.sEq_sDisc] at hEqC
        exact hEqC.2
      have hIdxsCan2 : canonTele H M v_ind ps2.reverse decl.types[entry.2.2.1].indices
          (entry.2.2.2.map (evalExpr H M v_ind (xs2.reverse ++ ((fs2.take entry.1).reverse ++
            ps2.reverse)))) =
          canonTele H M v_ind ps1.reverse decl.types[entry.2.2.1].indices
            (entry.2.2.2.map (evalExpr H M v_ind (xs1.reverse ++ ((fs1.take entry.1).reverse ++
              ps1.reverse)))) :=
        (canonTele_eq_of_teleRel hm.1).symm
      have hRhsEq : @dite _ (ValidNode H M decl v_ind (canonTele H M v_ind [] decl.params
        ps2).reverse
          (foldApps H (fs2.getD entry.1 H.empty) xs2) entry.2.2.1
          (canonTele H M v_ind ps2.reverse decl.types[entry.2.2.1].indices
            (entry.2.2.2.map (evalExpr H M v_ind (xs2.reverse ++ ((fs2.take entry.1).reverse ++
              ps2.reverse))))))
          (Classical.propDecidable _)
          (fun h => recValidNode H M decl v_ind (canonTele H M v_ind [] decl.params ps2).reverse
            mns2
            (foldApps H (fs2.getD entry.1 H.empty) xs2) h.acc)
          (fun _ => H.empty) =
          recValidNode H M decl v_ind psCanon.reverse mns2 (foldApps H (fs1.getD entry.1 H.empty)
            xs1) hwEq.2.acc := by
        suffices ∀ (psC isC : List H.Val) (w' : H.Val), psC = psCanon →
            isC = canonTele H M v_ind ps1.reverse decl.types[entry.2.2.1].indices
              (entry.2.2.2.map (evalExpr H M v_ind (xs1.reverse ++ ((fs1.take entry.1).reverse ++
                ps1.reverse)))) →
            w' = foldApps H (fs1.getD entry.1 H.empty) xs1 →
            @dite _ (ValidNode H M decl v_ind psC.reverse w' entry.2.2.1 isC)
              (Classical.propDecidable _)
              (fun h => recValidNode H M decl v_ind psC.reverse mns2 w' h.acc)
              (fun _ => H.empty) =
            recValidNode H M decl v_ind psCanon.reverse mns2 (foldApps H (fs1.getD entry.1 H.empty)
              xs1) hwEq.2.acc from
          this _ _ _ hpsCanEq.symm hIdxsCan2 hwEq.1.symm
        rintro _ _ _ rfl rfl rfl
        rw [dite_eq_left hwEq.2]
      have hLhsEq : ∀ (h1 : Acc (NodeChild H M decl v_ind psCanon.reverse)
          (H.rawApp f (H.pair (H.natVal t)
            (tupleIndicator H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
              (canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs1))))),
          recValidNode H M decl v_ind psCanon.reverse mns1
            (H.rawApp f (H.pair (H.natVal t)
              (tupleIndicator H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
                (canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs1)))) h1 =
          recValidNode H M decl v_ind psCanon.reverse mns1 (foldApps H (fs1.getD entry.1 H.empty)
            xs1) hwEq.2.acc := by
        intro h1
        suffices ∀ (w' : H.Val) (h1' : Acc (NodeChild H M decl v_ind psCanon.reverse) w'),
            w' = foldApps H (fs1.getD entry.1 H.empty) xs1 →
            recValidNode H M decl v_ind psCanon.reverse mns1 w' h1' =
              recValidNode H M decl v_ind psCanon.reverse mns1 (foldApps H (fs1.getD entry.1
                H.empty) xs1) hwEq.2.acc from
          this _ h1 hrawEq
        rintro _ _ rfl; rfl
      have hGoal := recValidNode_sEq hcl huses hM hsub hwfb hlen hok hBelim hlevEq hps hms hmns
        hwEq.2 hm.1 rfl
      rw [← hLhsEq _, ← hRhsEq] at hGoal
      exact hGoal)
    hDomPrev
  exact hLam.2.2

/-- Core recursive-call soundness bridge for $\iota$-reduction: each unpacked recursive call
(from `recPropNode` at `level = 0 ∧ largeElim = true`, or `recValidNode` at `level ≥ 1`) is
`H.sEq` at the IH type to `evalExpr H M_rec ... (decl.mkRecCall ...)`! -/
theorem mkRecCall_sEq_unpacked {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us_rec : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us_rec.length = decl.recUvars)
    (hok : okInd (usIndOfRec decl us_rec))
    (hBelim : InBound (elimUnivOfRec decl us_rec))
    {d : Nat} (hd : d < decl.types.length) {ci : Nat} (hci : ci < decl.types[d].ctors.length)
    {t : Nat} (ht : t < (decl.recFieldsOf decl.types[d].ctors[ci]).length)
    {ps1 ps2 ms1 ms2 mns1 mns2 fs1 fs2 : List H.Val}
    (hps : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0) [] [] decl.params ps1 ps2)
    (hms : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) ps1.reverse ps2.reverse decl.motiveTele ms1 ms2)
    (hmns : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) (ms1.reverse ++ ps1.reverse) (ms2.reverse ++ ps2.reverse)
      decl.minorTele mns1 mns2)
    (hfs : TeleRel H (addIndTypesInterp H M decl (indFamilyX H M decl))
      (fun i => (usIndOfRec decl us_rec).getD i 0) ps1.reverse ps2.reverse
      decl.types[d].ctors[ci].fields fs1 fs2) :
    let us_ind := usIndOfRec decl us_rec
    let v_ind := fun i => us_ind.getD i 0
    let v_rec := fun i => us_rec.getD i 0
    let c := decl.types[d].ctors[ci]
    let entry := (decl.recFieldsOf c)[t]
    let psCanon := canonTele H M v_ind [] decl.params ps1
    let nrRev := packNR H M decl v_ind psCanon.reverse c fs1
    let prevRev := nrRev.drop (c.fields.length - entry.1)
    let M_rec := addInductInterp H M decl
    let synCall := evalExpr H M_rec v_rec (fs2.reverse ++ mns2.reverse ++ ms2.reverse ++
      ps2.reverse)
      (decl.mkRecCall c.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2)
    let ihTy1 := curriedPi H M v_ind ((fs1.take entry.1).reverse ++ ps1.reverse) entry.2.1 fun ρ' =>
      let xs := (ρ'.take entry.2.1.length).reverse
      foldApps H (ms1.getD entry.2.2.1 H.empty)
        (entry.2.2.2.map (evalExpr H M v_ind ρ') ++ [foldApps H (fs1.getD entry.1 H.empty) xs])
    let ihTy2 := curriedPi H M v_ind ((fs2.take entry.1).reverse ++ ps2.reverse) entry.2.1 fun ρ' =>
      let xs := (ρ'.take entry.2.1.length).reverse
      foldApps H (ms2.getD entry.2.2.1 H.empty)
        (entry.2.2.2.map (evalExpr H M v_ind ρ') ++ [foldApps H (fs2.getD entry.1 H.empty) xs])
    ihTy1 = ihTy2 ∧ H.IsSetoid ihTy1 ∧
    (∀ (_hlev0 : decl.level.eval v_ind = 0) (_hle : decl.largeElim = true)
      (ch : ∀ (t' : Nat) (ht' : t' < (decl.recFieldsOf c).length) (xs : List H.Val),
        IsCanonTuple H M v_ind (nrRev.drop (c.fields.length - (decl.recFieldsOf c)[t'].1) ++
          psCanon.reverse)
          (decl.recFieldsOf c)[t'].2.1 xs →
        PropNode H M decl v_ind psCanon.reverse (decl.recFieldsOf c)[t'].2.2.1
          (canonTele H M v_ind psCanon.reverse
            (decl.types.getD (decl.recFieldsOf c)[t'].2.2.1 ⟨.anonymous, [], []⟩).indices
            ((decl.recFieldsOf c)[t'].2.2.2.map
              (evalExpr H M v_ind (xs.reverse ++ nrRev.drop (c.fields.length -
                (decl.recFieldsOf c)[t'].1) ++
                psCanon.reverse))))),
      let unpCall := curriedLam H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 fun ρ' =>
        let xs := canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
          (ρ'.take entry.2.1.length).reverse
        @dite _ (IsCanonTuple H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs)
          (Classical.propDecidable _)
          (fun hxs => recPropNode H M decl v_ind psCanon.reverse mns1 (ch t ht xs hxs))
          (fun _ => H.empty)
      H.sEq ihTy1 unpCall synCall) ∧
    (∀ (_hlev : decl.level.eval v_ind ≠ 0)
      (hacc : Acc (NodeChild H M decl v_ind psCanon.reverse)
        (packNode H M decl v_ind psCanon.reverse d ci c fs1)),
      let shape := H.pair (H.pair (H.natVal d) (H.natVal ci)) (encodeList H nrRev)
      let f := packBranch H M decl v_ind psCanon.reverse c fs1
      let w := H.pair shape f
      let unpCall := curriedLam H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 fun ρ' =>
        let xs := canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
          (ρ'.take entry.2.1.length).reverse
        let b := H.pair (H.natVal t) (tupleIndicator H M v_ind (prevRev ++
          psCanon.reverse) entry.2.1 xs)
        @dite _ (w = H.pair shape f ∧ H.mem b (branchSet H M decl v_ind psCanon.reverse shape))
          (Classical.propDecidable _)
          (fun hch' => recValidNode H M decl v_ind psCanon.reverse mns1 (H.rawApp f b)
            (Acc.inv hacc ⟨shape, f, b, hch'.1, hch'.2, rfl⟩))
          (fun _ => H.empty)
      H.sEq ihTy1 unpCall synCall) ∧
    H.sEq ihTy2 synCall synCall := by
  intro us_ind v_ind v_rec c entry psCanon nrRev prevRev M_rec synCall ihTy1 ihTy2
  have hlenInd : us_ind.length = decl.uvars := usIndOfRec_length decl hlen
  obtain ⟨hfi, _, hparse⟩ := recFieldsOf_spec decl c t ht
  obtain ⟨hjLt, _, _, _, _⟩ := parseRecField_spec hparse
  have hgetDJ : decl.types.getD entry.2.2.1 ⟨.anonymous, [], []⟩ = decl.types[entry.2.2.1] := by
    rw [List.getD, List.getElem?_eq_getElem hjLt, Option.getD_some]
  have hrec := recField_recArgs_sound hcl huses hM hsub hwfb hlenInd hok hd hci ht hps hfs
  have hrec2 := recField_recArgs_sound hcl huses hM hsub hwfb hlenInd hok hd hci ht
    hps.symm.refl_left hfs.symm.refl_left
  have hPwf := (hwfb.ok_valid us_ind hlenInd hok).2.1
  have hpsCanEq : canonTele H M v_ind [] decl.params ps1 = canonTele H M v_ind [] decl.params ps2 :=
    canonTele_eq_of_teleRel hps
  have hpsCanonRel : TeleRel H M v_ind [] [] decl.params ps1 psCanon :=
    teleRel_canonTele (fun i hi ys1 ys2 hys => (hPwf.sound hcl hM i hi .nil hys).1) hps
  have hpsCanonSelf : TeleRel H M v_ind [] [] decl.params psCanon psCanon :=
    hpsCanonRel.symm.refl_left
  have hpsCanIdemp : psCanon = canonTele H M v_ind [] decl.params psCanon :=
    canonTele_eq_of_teleRel hpsCanonRel
  obtain ⟨hSynEq, hMotOf, hIhTy, hDomPrev, hFullPrevToOrig, hIhTyPrev⟩ :=
    mkRecCall_prep hcl huses hM hsub hwfb hlen hok hBelim hd hci ht hps hms hmns hfs
  refine ⟨hIhTy.1, hIhTy.2, ?_, fun hlev hacc =>
    mkRecCall_reg2_pos hcl huses hM hsub hwfb hlen hok hBelim hd hci ht hps hms hmns hfs hlev hacc,
      ?_⟩
  · -- Regime 1: `level = 0 ∧ largeElim = true`
    intro hlev0 hle ch
    dsimp only [synCall, ihTy1, M_rec, prevRev, nrRev, psCanon, entry, c, v_rec, v_ind,
      us_ind] at hSynEq hIhTyPrev ⊢
    rw [hSynEq, hIhTyPrev]
    have hLam := curriedLam_sEq_curriedPi2 (H := H) (M := M) (v := v_ind)
      (ρ1 := prevRev ++ psCanon.reverse) (ρ2 := (fs2.take entry.1).reverse ++ ps2.reverse)
      (tele := entry.2.1)
      (ty1 := fun ρ' =>
        let xs := (ρ'.take entry.2.1.length).reverse
        foldApps H (ms1.getD entry.2.2.1 H.empty)
          (entry.2.2.2.map (evalExpr H M v_ind (xs.reverse ++ ((fs1.take entry.1).reverse ++
            ps1.reverse))) ++
            [foldApps H (fs1.getD entry.1 H.empty) xs]))
      (ty2 := fun ρ' =>
        let xs := (ρ'.take entry.2.1.length).reverse
        foldApps H (ms2.getD entry.2.2.1 H.empty)
          (entry.2.2.2.map (evalExpr H M v_ind ρ') ++ [foldApps H (fs2.getD entry.1 H.empty) xs]))
      (body1 := fun ρ' =>
        let xs := canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
          (ρ'.take entry.2.1.length).reverse
        @dite _ (IsCanonTuple H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs)
          (Classical.propDecidable _)
          (fun hxs => recPropNode H M decl v_ind psCanon.reverse mns1 (ch t ht xs hxs))
          (fun _ => H.empty))
      (body2 := fun ρ' =>
        let xs := (ρ'.take entry.2.1.length).reverse
        let recIdxsVal := entry.2.2.2.map (evalExpr H M v_ind ρ')
        foldApps H (M_rec.val decl.types[entry.2.2.1].name.mkRec us_rec)
          (ps2 ++ ms2 ++ mns2 ++ recIdxsVal ++ [foldApps H (fs2.getD entry.1 H.empty) xs]))
      (fun xs1 xs2 hxs => by
        have hxsO := hFullPrevToOrig xs1 xs2 hxs
        have hm := hMotOf xs1 xs2 hxsO
        have hApp := hrec.2 xs1 xs2 hxsO
        dsimp only at hApp
        rw [List.take_left' (by rw [List.length_reverse, hxs.length_left]),
          List.take_left' (by rw [List.length_reverse, hxs.length_right]),
          List.reverse_reverse, List.reverse_reverse]
        refine ⟨hm.2.2.1, hm.2.2.2, ?_⟩
        dsimp only
        rw [dite_eq_left hApp.1]
        have hw12 := hm.2.1
        have hw2Mem : H.mem (foldApps H (fs2.getD entry.1 H.empty) xs2)
            (H.car (indFamilyX H M decl entry.2.2.1 us_ind ps2.reverse
              (entry.2.2.2.map (evalExpr H M v_ind (xs2.reverse ++ ((fs2.take entry.1).reverse ++
                ps2.reverse)))).reverse)) := by
          have hInd := indFamilyX_eq_and_isSetoid hcl huses hM hwfb hlenInd hok hjLt hps hm.1
          exact hInd.1 ▸ hInd.2.sEq_mem_right hw12
        rw [addInductInterp_rec_apply hcl huses hM hwfb hlen hok hjLt hps.symm.refl_left
          hms.symm.refl_left hmns.symm.refl_left hm.1.symm.refl_left hw2Mem]
        rw [ite_eq_left hlev0, ite_eq_left hle]
        have hIdxsCan1 : canonTele H M v_ind ps1.reverse decl.types[entry.2.2.1].indices
            (entry.2.2.2.map (evalExpr H M v_ind (xs1.reverse ++ ((fs1.take entry.1).reverse ++
              ps1.reverse)))) =
            canonTele H M v_ind psCanon.reverse decl.types[entry.2.2.1].indices
              (entry.2.2.2.map (evalExpr H M v_ind
                ((canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs1).reverse ++
                  prevRev ++ psCanon.reverse))) := by
          have h0 := canonTele_eq_of_teleRel hApp.2.2.1
          rw [hgetDJ] at h0
          simpa only [List.append_assoc] using h0
        have hIdxsCan2 : canonTele H M v_ind ps2.reverse decl.types[entry.2.2.1].indices
            (entry.2.2.2.map (evalExpr H M v_ind (xs2.reverse ++ ((fs2.take entry.1).reverse ++
              ps2.reverse)))) =
            canonTele H M v_ind psCanon.reverse decl.types[entry.2.2.1].indices
              (entry.2.2.2.map (evalExpr H M v_ind
                ((canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs1).reverse ++
                  prevRev ++ psCanon.reverse))) :=
          (canonTele_eq_of_teleRel hm.1).symm.trans hIdxsCan1
        have hchNode : PropNode H M decl v_ind psCanon.reverse entry.2.2.1
            (canonTele H M v_ind psCanon.reverse decl.types[entry.2.2.1].indices
              (entry.2.2.2.map (evalExpr H M v_ind
                ((canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs1).reverse ++
                  prevRev ++ psCanon.reverse)))) := by
          have h0 := ch t ht (canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs1) hApp.1
          rwa [hgetDJ] at h0
        have hpn2 : Nonempty (PropNode H M decl v_ind (canonTele H M v_ind [] decl.params
          ps2).reverse
            entry.2.2.1 (canonTele H M v_ind ps2.reverse decl.types[entry.2.2.1].indices
              (entry.2.2.2.map (evalExpr H M v_ind (xs2.reverse ++ ((fs2.take entry.1).reverse ++
                ps2.reverse)))))) := by
          rw [← hpsCanEq, hIdxsCan2]; exact ⟨hchNode⟩
        have hRhsEq : @dite _ (Nonempty (PropNode H M decl v_ind (canonTele H M v_ind [] decl.params
          ps2).reverse
            entry.2.2.1 (canonTele H M v_ind ps2.reverse decl.types[entry.2.2.1].indices
              (entry.2.2.2.map (evalExpr H M v_ind (xs2.reverse ++ ((fs2.take entry.1).reverse ++
                ps2.reverse)))))))
            (Classical.propDecidable _)
            (fun h => recPropNode H M decl v_ind (canonTele H M v_ind [] decl.params ps2).reverse
              mns2 (Classical.choice h))
            (fun _ => H.empty) =
            recPropNode H M decl v_ind psCanon.reverse mns2 hchNode := by
          suffices ∀ (psC isC : List H.Val), psC = psCanon →
              isC = canonTele H M v_ind psCanon.reverse decl.types[entry.2.2.1].indices
                (entry.2.2.2.map (evalExpr H M v_ind
                  ((canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs1).reverse ++
                    prevRev ++ psCanon.reverse))) →
              @dite _ (Nonempty (PropNode H M decl v_ind psC.reverse entry.2.2.1 isC))
                (Classical.propDecidable _)
                (fun h => recPropNode H M decl v_ind psC.reverse mns2 (Classical.choice h))
                (fun _ => H.empty) =
              recPropNode H M decl v_ind psCanon.reverse mns2 hchNode from
            this _ _ hpsCanEq.symm hIdxsCan2
          rintro _ _ rfl rfl
          rw [dite_eq_left ⟨hchNode⟩]
          have hsubPn := propNode_subsingleton_of_inductWFB hcl huses hM hwfb hlenInd hok hlev0 hle
            hpsCanonSelf hpsCanIdemp (Classical.choice ⟨hchNode⟩) hchNode
          rw [hsubPn]
        rw [hRhsEq]
        have hw1E : foldApps H (fs1.getD entry.1 H.empty) xs1 = H.empty := by
          dsimp only [indFamilyX] at hw12
          rw [ite_eq_left hlev0, List.reverse_reverse, List.reverse_reverse] at hw12
          by_cases hne : Nonempty (PropNode H M decl v_ind psCanon.reverse entry.2.2.1
              (canonTele H M v_ind ps1.reverse
                (decl.types.getD entry.2.2.1 ⟨.anonymous, [], []⟩).indices
                (entry.2.2.2.map (evalExpr H M v_ind (xs1.reverse ++ ((fs1.take entry.1).reverse ++
                  ps1.reverse))))))
          · rw [propOfPred_pos H hne, SemHierarchy.propTrue, H.sEq_sDisc, H.mem_singleton] at hw12
            exact hw12.1
          · rw [propOfPred_neg H hne, SemHierarchy.propFalse, H.sEq_sDisc] at hw12
            exact False.elim (H.not_mem_empty _ hw12.1)
        have hEqNode : recPropNode H M decl v_ind psCanon.reverse mns1
            (ch t ht (canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs1) hApp.1) =
            recPropNode H M decl v_ind psCanon.reverse mns1 hchNode := by
          suffices ∀ (isC : List H.Val) (pn' : PropNode H M decl v_ind psCanon.reverse entry.2.2.1
            isC),
              isC = canonTele H M v_ind psCanon.reverse decl.types[entry.2.2.1].indices
                (entry.2.2.2.map (evalExpr H M v_ind
                  ((canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs1).reverse ++
                    prevRev ++ psCanon.reverse))) →
              recPropNode H M decl v_ind psCanon.reverse mns1 pn' =
                recPropNode H M decl v_ind psCanon.reverse mns1 hchNode from
            this _ _ (by rw [hgetDJ])
          rintro _ pn' rfl
          rw [propNode_subsingleton_of_inductWFB hcl huses hM hwfb hlenInd hok hlev0 hle
            hpsCanonSelf hpsCanIdemp pn' hchNode]
        rw [hEqNode, hw1E]
        exact recPropNode_sEq hcl huses hM hsub hwfb hlen hok hBelim hlev0 hps hms hmns hchNode hm.1
          hIdxsCan1)
      hDomPrev
    exact hLam.2.2
  · -- Self-equivalence of `synCall` at `ihTy2` (used in `level = 0 ∧ !largeElim`!)
    dsimp only [synCall, ihTy2, M_rec, prevRev, nrRev, psCanon, entry, c, v_rec, v_ind,
      us_ind] at hSynEq ⊢
    rw [hSynEq]
    have hLam := curriedLam_sEq_curriedPi (H := H) (M := M) (v := v_ind)
      (ρ1 := (fs2.take entry.1).reverse ++ ps2.reverse) (ρ2 :=
        (fs2.take entry.1).reverse ++ ps2.reverse)
      (tele := entry.2.1)
      (ty := fun ρ' =>
        let xs := (ρ'.take entry.2.1.length).reverse
        foldApps H (ms2.getD entry.2.2.1 H.empty)
          (entry.2.2.2.map (evalExpr H M v_ind ρ') ++ [foldApps H (fs2.getD entry.1 H.empty) xs]))
      (body1 := fun ρ' =>
        let xs := (ρ'.take entry.2.1.length).reverse
        let recIdxsVal := entry.2.2.2.map (evalExpr H M v_ind ρ')
        foldApps H (M_rec.val decl.types[entry.2.2.1].name.mkRec us_rec)
          (ps2 ++ ms2 ++ mns2 ++ recIdxsVal ++ [foldApps H (fs2.getD entry.1 H.empty) xs]))
      (body2 := fun ρ' =>
        let xs := (ρ'.take entry.2.1.length).reverse
        let recIdxsVal := entry.2.2.2.map (evalExpr H M v_ind ρ')
        foldApps H (M_rec.val decl.types[entry.2.2.1].name.mkRec us_rec)
          (ps2 ++ ms2 ++ mns2 ++ recIdxsVal ++ [foldApps H (fs2.getD entry.1 H.empty) xs]))
      (fun xs1 xs2 hxs => by
        rw [List.take_left' (by rw [List.length_reverse, hxs.length_left]),
          List.take_left' (by rw [List.length_reverse, hxs.length_right]),
          List.reverse_reverse, List.reverse_reverse]
        have hApp := hrec2.2 xs1 xs2 hxs
        dsimp only at hApp
        have hIdxs12 : TeleRel H M v_ind ps2.reverse ps2.reverse decl.types[entry.2.2.1].indices
            (entry.2.2.2.map (evalExpr H M v_ind (xs1.reverse ++ ((fs2.take entry.1).reverse ++
              ps2.reverse))))
            (entry.2.2.2.map (evalExpr H M v_ind (xs2.reverse ++ ((fs2.take entry.1).reverse ++
              ps2.reverse)))) := by
          have h1 := teleRel_trans hApp.2.2.1 hApp.2.2.2.1.symm
          rw [hgetDJ] at h1
          simpa only [List.append_assoc] using h1
        have hw12 : H.sEq (indFamilyX H M decl entry.2.2.1 us_ind ps2.reverse
            (entry.2.2.2.map (evalExpr H M v_ind (xs1.reverse ++ ((fs2.take entry.1).reverse ++
              ps2.reverse)))).reverse)
            (foldApps H (fs2.getD entry.1 H.empty) xs1) (foldApps H (fs2.getD entry.1 H.empty)
              xs2) := by
          simpa only [List.append_assoc] using hApp.2.2.2.2
        have hM2 := motiveTele_sEq huses hwfb.wf hlen hBelim hps.symm.refl_left hms.symm.refl_left
          hjLt hIdxs12 hw12
        refine ⟨hM2.1, hM2.2.2, ?_⟩
        have hInd := indFamilyX_eq_and_isSetoid hcl huses hM hwfb hlenInd hok hjLt
          hps.symm.refl_left hIdxs12
        have hw1m := hInd.2.sEq_mem_left hw12
        have hw2m := hInd.1 ▸ hInd.2.sEq_mem_right hw12
        rw [addInductInterp_rec_apply hcl huses hM hwfb hlen hok hjLt hps.symm.refl_left
          hms.symm.refl_left hmns.symm.refl_left hIdxs12.refl_left hw1m,
          addInductInterp_rec_apply hcl huses hM hwfb hlen hok hjLt hps.symm.refl_left
          hms.symm.refl_left hmns.symm.refl_left hIdxs12.symm.refl_left hw2m]
        dsimp only
        have hIdxsCanEq := canonTele_eq_of_teleRel hIdxs12
        by_cases hlev0 : decl.level.eval v_ind = 0
        · rw [ite_eq_left hlev0, ite_eq_left hlev0]
          have hpn : Nonempty (PropNode H M decl v_ind (canonTele H M v_ind [] decl.params
            ps2).reverse
              entry.2.2.1 (canonTele H M v_ind ps2.reverse decl.types[entry.2.2.1].indices
                (entry.2.2.2.map (evalExpr H M v_ind (xs1.reverse ++ ((fs2.take entry.1).reverse ++
                  ps2.reverse)))))) ∧
              foldApps H (fs2.getD entry.1 H.empty) xs1 = H.empty := by
            dsimp only [indFamilyX] at hw12
            rw [ite_eq_left hlev0, List.reverse_reverse, List.reverse_reverse, hgetDJ] at hw12
            by_cases hne : Nonempty (PropNode H M decl v_ind (canonTele H M v_ind [] decl.params
              ps2).reverse
                entry.2.2.1 (canonTele H M v_ind ps2.reverse decl.types[entry.2.2.1].indices
                  (entry.2.2.2.map (evalExpr H M v_ind (xs1.reverse ++
                    ((fs2.take entry.1).reverse ++ ps2.reverse))))))
            · rw [propOfPred_pos H hne, SemHierarchy.propTrue, H.sEq_sDisc, H.mem_singleton] at hw12
              exact ⟨hne, hw12.1⟩
            · rw [propOfPred_neg H hne, SemHierarchy.propFalse, H.sEq_sDisc] at hw12
              exact False.elim (H.not_mem_empty _ hw12.1)
          rw [hpn.2]
          cases hle : decl.largeElim with
          | true =>
            simp only [↓reduceIte]
            have hRhsEq : @dite _ (Nonempty (PropNode H M decl v_ind (canonTele H M v_ind []
              decl.params ps2).reverse
                entry.2.2.1 (canonTele H M v_ind ps2.reverse decl.types[entry.2.2.1].indices
                  (entry.2.2.2.map (evalExpr H M v_ind (xs2.reverse ++
                    ((fs2.take entry.1).reverse ++ ps2.reverse)))))))
                (Classical.propDecidable _)
                (fun h => recPropNode H M decl v_ind (canonTele H M v_ind [] decl.params
                  ps2).reverse mns2 (Classical.choice h))
                (fun _ => H.empty) =
                recPropNode H M decl v_ind (canonTele H M v_ind [] decl.params ps2).reverse mns2
                  (Classical.choice hpn.1) := by
              suffices ∀ (isC : List H.Val),
                  isC = canonTele H M v_ind ps2.reverse decl.types[entry.2.2.1].indices
                    (entry.2.2.2.map (evalExpr H M v_ind (xs1.reverse ++
                      ((fs2.take entry.1).reverse ++ ps2.reverse)))) →
                  @dite _ (Nonempty (PropNode H M decl v_ind (canonTele H M v_ind [] decl.params
                    ps2).reverse entry.2.2.1 isC))
                    (Classical.propDecidable _)
                    (fun h => recPropNode H M decl v_ind (canonTele H M v_ind [] decl.params
                      ps2).reverse mns2 (Classical.choice h))
                    (fun _ => H.empty) =
                  recPropNode H M decl v_ind (canonTele H M v_ind [] decl.params ps2).reverse mns2
                    (Classical.choice hpn.1) from
                this _ hIdxsCanEq.symm
              rintro _ rfl
              rw [dite_eq_left hpn.1]
            rw [dite_eq_left hpn.1, hRhsEq]
            exact recPropNode_sEq hcl huses hM hsub hwfb hlen hok hBelim hlev0
              hps.symm.refl_left hms.symm.refl_left hmns.symm.refl_left (Classical.choice hpn.1)
                hIdxs12 rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [propNode_smallElim_true hcl huses hM hsub hwfb hlen hok hlev0 hle
              hps.symm.refl_left hms.symm.refl_left hmns.symm.refl_left (Classical.choice hpn.1)
                hIdxs12 rfl]
            exact H.isSetoid_propTrue.sEq_refl (by
              rw [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton])
        · rw [ite_eq_right hlev0, ite_eq_right hlev0]
          obtain ⟨lev, hlevEq⟩ := Nat.exists_eq_succ_of_ne_zero hlev0
          have hwVal : ValidNode H M decl v_ind (canonTele H M v_ind [] decl.params ps2).reverse
              (foldApps H (fs2.getD entry.1 H.empty) xs1) entry.2.2.1
              (canonTele H M v_ind ps2.reverse decl.types[entry.2.2.1].indices
                (entry.2.2.2.map (evalExpr H M v_ind (xs1.reverse ++ ((fs2.take entry.1).reverse ++
                  ps2.reverse))))) ∧
              foldApps H (fs2.getD entry.1 H.empty) xs1 =
                foldApps H (fs2.getD entry.1 H.empty) xs2 := by
            dsimp only [indFamilyX] at hw12
            rw [ite_eq_right hlev0, List.reverse_reverse, List.reverse_reverse, hgetDJ, H.sEq_sDisc,
              H.mem_sep] at hw12
            exact ⟨hw12.1.2, hw12.2⟩
          have hRhsEq : @dite _ (ValidNode H M decl v_ind (canonTele H M v_ind [] decl.params
            ps2).reverse
              (foldApps H (fs2.getD entry.1 H.empty) xs2) entry.2.2.1
              (canonTele H M v_ind ps2.reverse decl.types[entry.2.2.1].indices
                (entry.2.2.2.map (evalExpr H M v_ind (xs2.reverse ++ ((fs2.take entry.1).reverse ++
                  ps2.reverse))))))
              (Classical.propDecidable _)
              (fun h => recValidNode H M decl v_ind (canonTele H M v_ind [] decl.params ps2).reverse
                mns2
                (foldApps H (fs2.getD entry.1 H.empty) xs2) h.acc)
              (fun _ => H.empty) =
              recValidNode H M decl v_ind (canonTele H M v_ind [] decl.params ps2).reverse mns2
                (foldApps H (fs2.getD entry.1 H.empty) xs1) hwVal.1.acc := by
            suffices ∀ (w' : H.Val) (isC : List H.Val),
                w' = foldApps H (fs2.getD entry.1 H.empty) xs1 →
                isC = canonTele H M v_ind ps2.reverse decl.types[entry.2.2.1].indices
                  (entry.2.2.2.map (evalExpr H M v_ind (xs1.reverse ++
                    ((fs2.take entry.1).reverse ++ ps2.reverse)))) →
                @dite _ (ValidNode H M decl v_ind (canonTele H M v_ind [] decl.params ps2).reverse
                  w' entry.2.2.1 isC)
                  (Classical.propDecidable _)
                  (fun h => recValidNode H M decl v_ind (canonTele H M v_ind [] decl.params
                    ps2).reverse mns2 w' h.acc)
                  (fun _ => H.empty) =
                recValidNode H M decl v_ind (canonTele H M v_ind [] decl.params ps2).reverse mns2
                  (foldApps H (fs2.getD entry.1 H.empty) xs1) hwVal.1.acc from
              this _ _ hwVal.2.symm hIdxsCanEq.symm
            rintro _ _ rfl rfl
            rw [dite_eq_left hwVal.1]
          rw [dite_eq_left hwVal.1, hRhsEq]
          exact recValidNode_sEq hcl huses hM hsub hwfb hlen hok hBelim hlevEq
            hps.symm.refl_left hms.symm.refl_left hmns.symm.refl_left hwVal.1 hIdxs12 rfl)
      (fun i hi xs1 xs2 hxs =>
        ⟨by simpa only [List.append_assoc] using (hrec2.1 i hi xs1 xs2 hxs).1,
         by simpa only [List.append_assoc] using (hrec2.1 i hi xs1 xs2 hxs).2.2⟩)
    exact hLam.2.2

end

end LeanQbe.T.Examples.LeanKernel.Spec.Model
