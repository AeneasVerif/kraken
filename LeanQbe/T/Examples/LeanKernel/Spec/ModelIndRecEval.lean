/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.ModelIndCtorEval

/-!
# Recursor Helpers, Subsingleton `PropNode` Uniqueness, & Structural Recursion Soundness
(`Spec/ModelIndRecEval`)

Proves (`0` `sorry`, `<= std3`):
1. `allCtors_minorIdxOf`: indexing correspondence between `(d, ci)` and `decl.minorIdxOf d ci`.
2. `validNR_to_ctxRel_totalAt`: every `ValidNR` skeleton yields `CtxRel` in `M_tot` (at any level).
3. `propNode_subsingleton_of_inductWFB`: `CanLargeElim` + `IsDefEqB.bvar_type_eq` implies
   subsingleton uniqueness of `PropNode` for 1-constructor `Prop` inductives (`Eq`, `Acc`, `And`).
4. `unpackFields_teleRel_of_validNode` & `unpackFields_teleRel_of_propNode`: unpacking a node
   reconstructs a well-typed `TeleRel` field tuple matching `c.fields` and `c.indices`.
5. `recValidNode_sEq`, `recPropNode_sEq`, and `propNode_smallElim_true`: core structural recursion
   soundness for `level ≥ 1`, `level = 0 ∧ largeElim`, and `level = 0 ∧ !largeElim`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.Model

open LeanQbe.T.Examples.LeanKernel.Spec

public section

/-! ## 1. `allCtors` / `minorIdxOf` & `ValidNR` → `CtxRel` in `M_tot` -/

theorem allCtors_minorIdxOf (decl : VInductDecl) {d : Nat} (hd : d < decl.types.length)
    {ci : Nat} (hci : ci < decl.types[d].ctors.length) :
    ∃ hmi : decl.minorIdxOf d ci < decl.allCtors.length,
      decl.allCtors[decl.minorIdxOf d ci] = (d, decl.types[d].ctors[ci]) := by
  have hlenGo : ∀ (d0 : Nat) (ts : List VInductType),
      (VInductDecl.allCtors.go d0 ts).length = ts.foldl (fun acc it =>
        acc + it.ctors.length) 0 := by
    intro d0 ts
    suffices ∀ (acc : Nat), acc + (VInductDecl.allCtors.go d0 ts).length =
        ts.foldl (fun a it => a + it.ctors.length) acc by simpa using this 0
    induction ts generalizing d0 with
    | nil => intro acc; simp [VInductDecl.allCtors.go]
    | cons it rest ih =>
      intro acc
      simp only [VInductDecl.allCtors.go, List.length_append, List.length_map, List.foldl_cons]
      have h := ih (d0 + 1) (acc + it.ctors.length)
      omega
  have hfoldAdd : ∀ (ts : List VInductType) (a b : Nat),
      ts.foldl (fun x it => x + it.ctors.length) (a + b) =
      a + ts.foldl (fun x it => x + it.ctors.length) b := by
    intro ts
    induction ts with
    | nil => intro _ _; rfl
    | cons it rest ih =>
      intro a b
      simp only [List.foldl_cons, Nat.add_assoc]
      exact ih a (b + it.ctors.length)
  suffices ∀ (d0 : Nat) (ts : List VInductType) (k : Nat) (hk : k < ts.length)
      (j : Nat) (hj : j < ts[k].ctors.length),
      let idx := (ts.take k).foldl (fun acc it => acc + it.ctors.length) 0 + j
      ∃ hlt : idx < (VInductDecl.allCtors.go d0 ts).length,
        (VInductDecl.allCtors.go d0 ts)[idx] = (d0 + k, ts[k].ctors[j]) by
    obtain ⟨hlt, heq⟩ := this 0 decl.types d hd ci hci
    exact ⟨hlt, by simpa [VInductDecl.allCtors, VInductDecl.minorIdxOf] using heq⟩
  intro d0 ts
  induction ts generalizing d0 with
  | nil => intro k hk; cases hk
  | cons it rest ih =>
    intro k hk j hj
    cases k with
    | zero =>
      simp only [List.take_zero, List.foldl_nil, Nat.zero_add, VInductDecl.allCtors.go,
        List.getElem_cons_zero] at hj ⊢
      have hlt : j < (it.ctors.map (fun c =>
        (d0, c)) ++ VInductDecl.allCtors.go (d0 + 1) rest).length := by
        simp only [List.length_append, List.length_map]; omega
      refine ⟨hlt, ?_⟩
      rw [List.getElem_append_left (by simp only [List.length_map]; exact hj), List.getElem_map]
      simp only [Nat.add_zero]
    | succ k' =>
      have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
      have hj' : j < rest[k'].ctors.length := by simpa using hj
      obtain ⟨hlt', heq'⟩ := ih (d0 + 1) k' hk' j hj'
      have hidxEq : ((it :: rest).take (k' + 1)).foldl (fun acc x => acc + x.ctors.length) 0 + j =
          it.ctors.length + ((rest.take k').foldl (fun acc x => acc + x.ctors.length) 0 + j) := by
        simp only [List.take_succ_cons, List.foldl_cons, Nat.zero_add]
        have h := hfoldAdd (rest.take k') it.ctors.length 0
        rw [Nat.add_zero] at h
        rw [h, Nat.add_assoc]
      have hlt : ((it :: rest).take (k' + 1)).foldl (fun acc x => acc + x.ctors.length) 0 + j <
          (VInductDecl.allCtors.go d0 (it :: rest)).length := by
        simp only [VInductDecl.allCtors.go, List.length_append, List.length_map, hidxEq]
        omega
      refine ⟨hlt, ?_⟩
      simp only [VInductDecl.allCtors.go]
      rw [List.getElem_append_right (by simp only [List.length_map, hidxEq]; omega)]
      have hsub : ((it :: rest).take (k' + 1)).foldl (fun acc x => acc + x.ctors.length) 0 + j -
          (it.ctors.map (fun c => (d0, c))).length =
          (rest.take k').foldl (fun acc x => acc + x.ctors.length) 0 + j := by
        simp only [List.length_map, hidxEq]; omega
      simp only [hsub, heq', List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1]

/-- Every `ValidNR` skeleton yields `CtxRel` inside `M_tot` (works at BOTH `level = 0` and
`level ≥ 1`)! -/
theorem validNR_to_ctxRel_totalAt {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us.length = decl.uvars) (hok : okInd us)
    {d : Nat} (hd : d < decl.types.length)
    {ci : Nat} (hci : ci < decl.types[d].ctors.length)
    {ps nrRev : List H.Val}
    (hps : TeleRel H M (fun i => us.getD i 0) [] [] decl.params ps ps)
    (hpsCan : ps = canonTele H M (fun i => us.getD i 0) [] decl.params ps)
    (hnr : ValidNR H M decl (fun i => us.getD i 0) ps.reverse decl.types[d].ctors[ci] nrRev) :
    let v := fun i => us.getD i 0
    let c := decl.types[d].ctors[ci]
    let M_tot := addIndTypesInterp H M decl (totalFamilyXAt H M decl)
    CtxRel H M_tot v (c.fields.reverse ++ decl.params.reverse)
      (nrRev ++ ps.reverse) (nrRev ++ ps.reverse) := by
  intro v c M_tot
  have hcl1 : (decl.addIndTypes env).Closed :=
    VInductDecl.closed_addIndTypes hcl hwfb.wf.synth_closed
  have hMtot : EnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env) M_tot :=
    envModel_addIndTypes_totalAt hcl huses hM hwfb
  have hParamsNo : ∀ A ∈ decl.params, decl.hasIndOcc A = false := fun A hA =>
    hasConst_mono (q := fun n => (env.constants n).isNone) (fun n hn => by
      have hmem : n ∈ decl.allDeclaredNames := by
        simp only [VInductDecl.allDeclaredNames, List.mem_append]
        exact Or.inl (Or.inl (List.contains_iff_mem.mp hn))
      rw [hwfb.wf.names_fresh n hmem]; rfl)
      (vTelescopeWF_usesOnlyDeclared huses (fun _ h => False.elim (List.not_mem_nil h))
        hwfb.wf.params_wf A hA)
  have hctxP : CtxRel H M_tot v decl.params.reverse ps.reverse ps.reverse := by
    have h0 := (teleRel_congr_M (M1 := M) (M2 := M_tot) (fun e he ρ =>
      (evalExpr_addIndTypesInterp_noOcc v ρ (hParamsNo e he)).symm) hps).toCtxRel .nil
    simpa [List.append_nil] using h0
  let W_tot := if decl.level.eval v = 0 then H.singleton H.empty
    else H.insert H.empty (indW H M decl v ps.reverse)
  have heWtot : H.mem H.empty W_tot := by
    dsimp only [W_tot]; split
    · exact H.mem_singleton.mpr rfl
    · exact H.mem_insert.mpr (Or.inl rfl)
  have hcf := ((hwfb.ok_valid us hlen hok).2.2.2 decl.types[d] (List.getElem_mem hd)
    c (List.getElem_mem hci)).1
  suffices ∀ {fi : Nat} {Γ fs : List VExpr} {ss : List VLevel},
      VCtorFieldsWFB InBound (addIndTypesBudget bud decl okInd) decl (decl.addIndTypes env)
        v fi Γ fs ss →
      ∀ (full : List H.Val),
        full.length = fi + fs.length →
        CtxRel H M_tot v Γ (full.drop fs.length ++ ps.reverse) (full.drop fs.length ++ ps.reverse) →
        (∀ (k : Nat) (hk : k < fs.length),
          let prevRev := full.drop (fs.length - k)
          let x := full.getD (fs.length - 1 - k) H.empty
          if decl.hasIndOcc fs[k] then x = H.empty
          else
            let T := evalExpr H M v (prevRev ++ ps.reverse) fs[k]
            H.mem x (H.car T) ∧ x = H.canon T x) →
        CtxRel H M_tot v (fs.reverse ++ Γ) (full ++ ps.reverse) (full ++ ps.reverse) by
    exact this hcf nrRev (by simpa using hnr.1)
      (by rw [List.drop_eq_nil_of_le (Nat.le_of_eq hnr.1), List.nil_append]; exact hctxP) hnr.2
  intro fi Γ fs ss hcf'
  induction hcf' with
  | nil =>
    intro full _ hctx _
    simpa using hctx
  | @cons fi0 Γ0 F rest s ss0 _ _ hBs hF hpos hrest ih =>
    intro full hlenF hctx hfields
    have hdropPos : rest.length < full.length := by simp only [List.length_cons] at hlenF; omega
    have hdropEq : full.drop rest.length = full[rest.length] :: full.drop (rest.length + 1) :=
      List.drop_eq_getElem_cons hdropPos
    have hFsd := (hF.sound hcl1 hMtot hctx).2.2
    rw [evalExpr_sort_inBound H M_tot v _ _ hBs, H.sEq_USetoid] at hFsd
    have hFS : H.IsSetoid (evalExpr H M_tot v (full.drop (rest.length + 1) ++ ps.reverse) F) :=
      H.isSetoid_of_mem_USetoid hFsd.1
    have h0 := hfields 0 (Nat.zero_lt_succ _)
    have hsub1 : (F :: rest).length - 1 - 0 = rest.length := by simp
    have hsub2 : (F :: rest).length - 0 = rest.length + 1 := by simp
    have hget : full.getD rest.length H.empty = full[rest.length] := by
      rw [List.getD, List.getElem?_eq_getElem hdropPos, Option.getD_some]
    dsimp only at h0
    rw [hsub1, hsub2, hget, List.getElem_cons_zero] at h0
    have hmemHead : H.mem full[rest.length]
        (H.car (evalExpr H M_tot v (full.drop (rest.length + 1) ++ ps.reverse) F)) := by
      by_cases hocc : decl.hasIndOcc F = true
      · rw [ite_eq_left hocc] at h0
        rw [h0]
        rcases hpos with hno | hsome
        · rw [hno] at hocc; cases hocc
        · cases hp : decl.parseRecField fi0 F with
          | none => rw [hp] at hsome; cases hsome
          | some res =>
            rcases res with ⟨recArgs, j, recIdxs⟩
            have hPreLen : (full.drop (rest.length + 1)).length = fi0 := by
              simp only [List.length_drop, List.length_cons] at hlenF ⊢; omega
            have hRecEq := evalExpr_recField_totalAt hcl hM hwfb hlen hok hps hp hPreLen hFS
            have hRecEq' : evalExpr H M_tot v (full.drop (rest.length + 1) ++ ps.reverse) F =
                curriedPi H M v (full.drop (rest.length + 1) ++ ps.reverse) recArgs
                  (fun _ => H.sTotal W_tot) := by
              have h1 := hRecEq
              dsimp only at h1
              rw [← hpsCan] at h1
              exact h1
            rw [hRecEq']
            exact empty_mem_curriedPi_sTotal_of_isSetoid heWtot (hRecEq' ▸ hFS)
      · have hno : decl.hasIndOcc F = false := by
          cases h1 : decl.hasIndOcc F with | false => rfl | true => exact False.elim (hocc h1)
        rw [ite_eq_right (by rw [hno]; decide)] at h0
        rw [evalExpr_addIndTypesInterp_noOcc v _ hno]
        exact h0.1
    have hctx' : CtxRel H M_tot v (F :: Γ0)
        (full.drop rest.length ++ ps.reverse) (full.drop rest.length ++ ps.reverse) := by
      rw [hdropEq, List.cons_append]
      exact .cons hctx rfl hFS (hFS.sEq_refl hmemHead)
    have hrestF : ∀ (k : Nat) (hk : k < rest.length),
        let prevRev := full.drop (rest.length - k)
        let x := full.getD (rest.length - 1 - k) H.empty
        if decl.hasIndOcc rest[k] then x = H.empty
        else
          let T := evalExpr H M v (prevRev ++ ps.reverse) rest[k]
          H.mem x (H.car T) ∧ x = H.canon T x := fun k hk => by
      have h1 := hfields (k + 1) (Nat.succ_lt_succ hk)
      have hs1 : (F :: rest).length - (k + 1) = rest.length - k := by simp
      have hs2 : (F :: rest).length - 1 - (k + 1) = rest.length - 1 - k := by simp; omega
      dsimp only at h1 ⊢
      rw [hs1, hs2] at h1
      exact h1
    have hrec := ih full (by simp only [List.length_cons] at hlenF; omega) hctx' hrestF
    simpa [List.reverse_cons, List.append_assoc] using hrec

/-- `k`-th entry of `canonTele` equals `H.canon` of `xs[k]` in `tele[k]` evaluated at the prefix. -/
theorem canonTele_getElem_eq {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {ρ : List H.Val} {tele : List VExpr} {xs : List H.Val},
      xs.length = tele.length →
      ∀ (k : Nat) (hk : k < tele.length),
        (canonTele H M v ρ tele xs).getD k H.empty =
        H.canon (evalExpr H M v ((xs.take k).reverse ++ ρ) tele[k]) (xs.getD k H.empty) := by
  intro ρ tele
  induction tele generalizing ρ with
  | nil => intro _ _ k hk; cases hk
  | cons A rest ih =>
    intro xs hlen k hk
    cases xs with
    | nil => cases hlen
    | cons x ys =>
      cases k with
      | zero => simp [canonTele, List.getD]
      | succ m =>
        have hm : m < rest.length := Nat.lt_of_succ_lt_succ hk
        have h1 := ih (ρ := x :: ρ) (Nat.succ.inj hlen) m hm
        simpa [canonTele, List.getD, List.take_succ_cons, List.reverse_cons,
          List.append_assoc] using h1

/-- Subsingleton uniqueness of `PropNode` directly from `InductWFB` when `decl.level.eval v = 0`
and `decl.largeElim = true`! (Uses `IsDefEqB.bvar_type_eq` for index-revealed fields!) -/
theorem propNode_subsingleton_of_inductWFB {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us.length = decl.uvars) (hok : okInd us)
    (hlev0 : decl.level.eval (fun i => us.getD i 0) = 0)
    (hle : decl.largeElim = true)
    {ps : List H.Val}
    (hps : TeleRel H M (fun i => us.getD i 0) [] [] decl.params ps ps)
    (hpsCan : ps = canonTele H M (fun i => us.getD i 0) [] decl.params ps) :
    let v := fun i => us.getD i 0
    ∀ {d : Nat} {idxs : List H.Val}
      (t1 t2 : PropNode H M decl v ps.reverse d idxs), t1 = t2 := by
  intro v d idxs t1 t2
  have hcan := hwfb.wf.largeElim_iff.mp hle
  rcases hcan with hnotZero | hmatch
  · have hpos := hnotZero (fun i => us.getD i 0); omega
  · cases hts : decl.types with
    | nil => rw [hts] at hmatch; exact False.elim hmatch
    | cons it rest =>
      cases rest with
      | cons _ _ => rw [hts] at hmatch; exact False.elim hmatch
      | nil =>
        rw [hts] at hmatch
        dsimp only at hmatch
        cases hcs : it.ctors with
        | nil =>
          obtain ⟨ci, hd, hci, _, _, _⟩ := t1.inv
          have hd0 : d = 0 := by rw [hts] at hd; simp at hd; omega
          subst hd0
          simp only [hts, List.getElem_cons_zero, hcs, List.length_nil] at hci
          exact False.elim (Nat.not_lt_zero ci hci)
        | cons c restC =>
          cases restC with
          | cons _ _ => rw [hcs] at hmatch; exact False.elim hmatch
          | nil =>
            rw [hcs] at hmatch
            have hd0 : 0 < decl.types.length := by simp [hts]
            have hci0 : 0 < decl.types[0].ctors.length := by simp [hts, hcs]
            have hcEq : decl.types[0].ctors[0] = c := by simp [hts, hcs]
            have hitEq : decl.types[0] = it := by simp [hts]
            let M_tot := addIndTypesInterp H M decl (totalFamilyXAt H M decl)
            have hcl1 : (decl.addIndTypes env).Closed :=
              VInductDecl.closed_addIndTypes hcl hwfb.wf.synth_closed
            have hMtot : EnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env)
              M_tot :=
              envModel_addIndTypes_totalAt hcl huses hM hwfb
            have hctorsWfb := (hwfb.ok_valid us hlen hok).2.2.2 it (by simp [hts]) c (by simp [hcs])
            apply PropNode.subsingleton_of_canLargeElim hts hcs
            intro i hi hno
            rcases hmatch i hi with hzero | hmemIdx
            · left
              intro nrRev hnr
              have hnr' : ValidNR H M decl v ps.reverse decl.types[0].ctors[0] nrRev := by
                rw [hcEq]; exact hnr
              have hctxFull := validNR_to_ctxRel_totalAt hcl huses hM hwfb hlen hok hd0 hci0
                hps hpsCan hnr'
              rw [hcEq] at hctxFull
              obtain ⟨hiS, _, hFty⟩ := vCtorFieldsWFB_getElem hctorsWfb.1 i hi
              have hdropCtx : (c.fields.reverse ++ decl.params.reverse).drop (c.fields.length - i) =
                  (c.fields.take i).reverse ++ decl.params.reverse := by
                rw [List.drop_append_of_le_length (by simp), List.drop_reverse,
                  Nat.sub_sub_self (Nat.le_of_lt hi)]
              have hdropNR : (nrRev ++ ps.reverse).drop (c.fields.length - i) =
                  nrRev.drop (c.fields.length - i) ++ ps.reverse :=
                List.drop_append_of_le_length (by rw [hnr.1]; exact Nat.sub_le _ _)
              have hctxFi : CtxRel H M_tot v ((c.fields.take i).reverse ++ decl.params.reverse)
                  (nrRev.drop (c.fields.length - i) ++ ps.reverse)
                  (nrRev.drop (c.fields.length - i) ++ ps.reverse) := by
                have h := ctxRel_drop (n := c.fields.length - i) hctxFull
                rwa [hdropCtx, hdropNR] at h
              have hs0 : c.fieldSorts[i].eval v = 0 := by
                have hget : c.fieldSorts.getD i .zero = c.fieldSorts[i] := by
                  rw [List.getD, List.getElem?_eq_getElem hiS, Option.getD_some]
                rw [← hget]; exact hzero v
              have hFsd := (hFty.sound hcl1 hMtot hctxFi).2.2
              have hsort0 : evalExpr H M_tot v (nrRev.drop (c.fields.length - i) ++ ps.reverse)
                  (.sort c.fieldSorts[i]) = H.USetoid 0 H.inBound_zero := by
                have h1 := evalExpr_sort_inBound H M_tot v (nrRev.drop (c.fields.length - i) ++
                  ps.reverse)
                  c.fieldSorts[i] (hs0.symm ▸ H.inBound_zero)
                simpa [hs0] using h1
              rw [hsort0, H.sEq_USetoid, H.mem_USetoid_zero (h0 := H.inBound_zero),
                evalExpr_addIndTypesInterp_noOcc v _ hno, H.mem_propSet] at hFsd
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              exact hFsd.1
            · right
              obtain ⟨k, hk, hck⟩ := List.getElem_of_mem hmemIdx
              refine ⟨k, hk, hck, fun nrRev hnr => ?_⟩
              have hnr' : ValidNR H M decl v ps.reverse decl.types[0].ctors[0] nrRev := by
                rw [hcEq]; exact hnr
              have hctxFull := validNR_to_ctxRel_totalAt hcl huses hM hwfb hlen hok hd0 hci0
                hps hpsCan hnr'
              rw [hcEq] at hctxFull
              -- Extract the `k`-th `HasTypeB` derivation from `VIndexArgsWFB`!
              have hExtract : ∀ {prev args Js : List VExpr},
                  VIndexArgsWFB InBound (addIndTypesBudget bud decl okInd) (decl.addIndTypes env)
                    decl.uvars decl.numParams c.fields.length v
                    (c.fields.reverse ++ decl.params.reverse) prev args Js →
                  ∀ (m : Nat) (hm : m < args.length),
                    ∃ (hmJ : m < Js.length),
                      HasTypeB InBound (addIndTypesBudget bud decl okInd) (decl.addIndTypes env)
                        decl.uvars v (c.fields.reverse ++ decl.params.reverse)
                        args[m] (Js[m].instList (VExpr.bvars decl.numParams c.fields.length ++
                          (prev ++ args.take m))) := by
                intro prev args Js hiw
                induction hiw with
                | nil => intro m hm; cases hm
                | @cons prev0 a0 as0 J0 Js0 ha0 hrest0 ih0 =>
                  intro m hm
                  cases m with
                  | zero => exact ⟨Nat.zero_lt_succ _, by simpa using ha0⟩
                  | succ m' =>
                    obtain ⟨hmJ', hty'⟩ := ih0 m' (Nat.lt_of_succ_lt_succ hm)
                    exact ⟨Nat.succ_lt_succ hmJ',
                      by simpa [List.take_succ_cons, List.append_assoc] using hty'⟩
              obtain ⟨hkJ, htyK⟩ := hExtract hctorsWfb.2 k hk
              rw [hck, List.nil_append] at htyK
              -- Prove `VLookup (c.fields.reverse ++ decl.params.reverse) (c.fields.length - 1 - i)
              -- (c.fields[i].liftN (c.fields.length - i) 0)`!
              have hlk : VLookup (c.fields.reverse ++ decl.params.reverse) (c.fields.length - 1 - i)
                  (c.fields[i].liftN (c.fields.length - i) 0) := by
                rw [VLookup.iff_getElem?]
                have hlt1 : c.fields.length - 1 - i < (c.fields.reverse ++
                  decl.params.reverse).length := by
                  simp only [List.length_append, List.length_reverse]; omega
                refine ⟨c.fields[i], ?_, ?_⟩
                · rw [List.getElem?_eq_getElem hlt1,
                    List.getElem_append_left (by rw [List.length_reverse]; omega),
                    List.getElem_reverse]
                  congr 2; omega
                · congr 1; omega
              have hTyEq := htyK.bvar_type_eq hcl1 hMtot hctxFull hlk (Or.inl rfl)
              -- Evaluate RHS of `hTyEq` (`c.fields[i].liftN (c.fields.length - i) 0`)!
              have hRhs : evalExpr H M_tot v (nrRev ++ ps.reverse)
                  (c.fields[i].liftN (c.fields.length - i) 0) =
                  evalExpr H M v (nrRev.drop (c.fields.length - i) ++ ps.reverse) c.fields[i] := by
                have htakeLen : (nrRev.take (c.fields.length - i)).length = c.fields.length - i :=
                  by
                  rw [List.length_take, hnr.1]; exact Nat.min_eq_left (Nat.sub_le _ _)
                have h1 := evalExpr_liftN H M_tot v c.fields[i] []
                  (nrRev.take (c.fields.length - i)) (nrRev.drop (c.fields.length - i) ++
                    ps.reverse)
                rw [htakeLen, List.nil_append, List.nil_append, List.length_nil] at h1
                rw [← List.append_assoc, List.take_append_drop] at h1
                rw [h1, evalExpr_addIndTypesInterp_noOcc v _ hno]
              -- Evaluate LHS of `hTyEq` (`it.indices[k].instList (...)`)!
              have hCIdxsLen : c.indices.length = it.indices.length := by
                suffices ∀ {prev args Js : List VExpr},
                    VIndexArgsWFB InBound (addIndTypesBudget bud decl okInd) (decl.addIndTypes env)
                      decl.uvars decl.numParams c.fields.length v
                      (c.fields.reverse ++ decl.params.reverse) prev args Js → args.length =
                        Js.length from
                  this hctorsWfb.2
                intro _ _ _ hiw; induction hiw with | nil => rfl | cons _ _ ih => simp [ih]
              have hCIdxsNo : ∀ e ∈ c.indices, decl.hasIndOcc e = false :=
                (hwfb.wf.ctors_wf it (by simp [hts]) c (by simp [hcs])).2.1
              have hItIndNo : ∀ e ∈ it.indices, decl.hasIndOcc e = false := fun e he =>
                hasConst_mono (q := fun n => (env.constants n).isNone) (fun n hn => by
                  have hmem : n ∈ decl.allDeclaredNames := by
                    simp only [VInductDecl.allDeclaredNames, List.mem_append]
                    exact Or.inl (Or.inl (List.contains_iff_mem.mp hn))
                  rw [hwfb.wf.names_fresh n hmem]; rfl)
                  (vTelescopeWF_usesOnlyDeclared huses (fun T hT =>
                    vTelescopeWF_usesOnlyDeclared huses (fun _ h => False.elim (List.not_mem_nil h))
                      hwfb.wf.params_wf T (List.mem_reverse.mp hT))
                    (hwfb.wf.indices_wf it (by simp [hts])) e he)
              have hLhs : evalExpr H M_tot v (nrRev ++ ps.reverse)
                  (it.indices[k].instList (VExpr.bvars decl.numParams c.fields.length ++
                    c.indices.take k)) =
                  evalExpr H M v (((c.indices.map (evalExpr H M v (nrRev ++
                    ps.reverse))).take k).reverse ++
                    ps.reverse) it.indices[k] := by
                rw [evalExpr_instList, List.map_append]
                have hbvs : (VExpr.bvars decl.numParams c.fields.length).map
                    (evalExpr H M_tot v (nrRev ++ ps.reverse)) = ps := by
                  rw [evalExpr_bvars H M_tot v _ decl.numParams c.fields.length (by
                    rw [List.length_append, hnr.1, List.length_reverse, hps.length_left]
                    exact Nat.le_refl _),
                    List.drop_left' hnr.1,
                    List.take_of_length_le
                      (by rw [List.length_reverse, hps.length_left]; exact Nat.le_refl _),
                    List.reverse_reverse]
                rw [hbvs, List.reverse_append, List.append_assoc]
                have hJcl : it.indices[k].ClosedN ((((c.indices.take k).map
                    (evalExpr H M_tot v (nrRev ++ ps.reverse))).reverse ++ ps.reverse).length) := by
                  have hcl0 := vTelescopeWF_closedN hcl (hwfb.wf.indices_wf it (by simp [hts])) k
                    hkJ
                  have hlenEq : ((((c.indices.take k).map
                      (evalExpr H M_tot v (nrRev ++ ps.reverse))).reverse ++ ps.reverse).length) =
                      decl.params.reverse.length + k := by
                    rw [List.length_append, List.length_reverse, List.length_map, List.length_take,
                      List.length_reverse, hps.length_left, Nat.min_eq_left (Nat.le_of_lt hk),
                      List.length_reverse, Nat.add_comm]
                  rwa [hlenEq]
                rw [← List.append_assoc, evalExpr_closedN H M_tot v hJcl,
                  evalExpr_addIndTypesInterp_noOcc v _ (hItIndNo _ (List.getElem_mem hkJ))]
                congr 1; congr 1; congr 1
                rw [← List.map_take]
                exact List.map_congr_left fun e he =>
                  evalExpr_addIndTypesInterp_noOcc v _ (hCIdxsNo e (List.mem_of_mem_take he))
              rw [canonTele_getElem_eq (by rw [List.length_map]; exact hCIdxsLen) k hkJ,
                ← hLhs, hTyEq, hRhs]
              congr 1
              rw [List.getD, List.getElem?_eq_getElem (by rw [List.length_map]; exact hk),
                List.getElem_map, Option.getD_some, hck]
              have hlt : c.fields.length - 1 - i < nrRev.length := by rw [hnr.1]; omega
              simp only [evalExpr, List.getD, List.getElem?_append_left hlt]

/-! ## 2. `findRecFieldIdx_spec` & `unpackFields_sound` -/

theorem findRecFieldIdx_spec (decl : VInductDecl) (c : VInductCtor) :
    ∀ (fi : Nat) (hfi : fi <
      c.fields.length) (recArgs : List VExpr) (j : Nat) (recIdxs : List VExpr),
      decl.hasIndOcc c.fields[fi] = true →
      decl.parseRecField fi c.fields[fi] = some (recArgs, j, recIdxs) →
      ∃ (t : Nat) (ht : t < (decl.recFieldsOf c).length),
        findRecFieldIdx decl c fi = some t ∧
        (decl.recFieldsOf c)[t] = (fi, recArgs, j, recIdxs) := by
  have hmem : ∀ (base : Nat) (fs : List VExpr) (k : Nat) (hk : k < fs.length)
      (recArgs : List VExpr) (j : Nat) (recIdxs : List VExpr),
      decl.hasIndOcc fs[k] = true →
      decl.parseRecField (base + k) fs[k] = some (recArgs, j, recIdxs) →
      (base + k, recArgs, j, recIdxs) ∈ VInductDecl.recFieldsOf.go decl base fs := by
    intro base fs
    induction fs generalizing base with
    | nil => intro k hk; cases hk
    | cons F rest ih =>
      intro k hk recArgs j recIdxs hocc hparse
      simp only [VInductDecl.recFieldsOf.go]
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.add_zero] at hocc hparse
        rw [ite_eq_left hocc, hparse]; exact List.mem_cons_self
      | succ m =>
        have hm : m < rest.length := Nat.lt_of_succ_lt_succ hk
        simp only [List.getElem_cons_succ] at hocc hparse
        have h1 := ih (base + 1) m hm recArgs j recIdxs hocc
          (by simpa [Nat.add_assoc, Nat.add_comm 1] using hparse)
        have h2 : (base + (m + 1), recArgs, j, recIdxs) ∈
            VInductDecl.recFieldsOf.go decl (base + 1) rest := by
          simpa [Nat.add_assoc, Nat.add_comm 1] using h1
        by_cases hF : decl.hasIndOcc F = true
        · rw [ite_eq_left hF]
          cases decl.parseRecField base F with
          | none => exact h2
          | some _ => exact List.mem_cons_of_mem _ h2
        · rw [ite_eq_right hF]; exact h2
  have hnodup : ∀ (base : Nat) (fs : List VExpr),
      (∀ e ∈ VInductDecl.recFieldsOf.go decl base fs, base ≤ e.1) ∧
      ((VInductDecl.recFieldsOf.go decl base fs).map Prod.fst).Nodup := by
    intro base fs
    induction fs generalizing base with
    | nil => exact ⟨fun _ h0 => False.elim (List.not_mem_nil h0), List.nodup_nil⟩
    | cons F rest ih =>
      obtain ⟨hge, hnd⟩ := ih (base + 1)
      have hge' : ∀ e ∈ VInductDecl.recFieldsOf.go decl (base + 1) rest, base ≤ e.1 :=
        fun e he => Nat.le_trans (Nat.le_succ _) (hge e he)
      have hnotMem : base ∉ (VInductDecl.recFieldsOf.go decl (base + 1) rest).map Prod.fst := by
        intro hmem; obtain ⟨e, he, hEq⟩ := List.mem_map.mp hmem
        have := hge e he; omega
      simp only [VInductDecl.recFieldsOf.go]
      by_cases hF : decl.hasIndOcc F = true
      · rw [ite_eq_left hF]
        cases decl.parseRecField base F with
        | none => exact ⟨hge', hnd⟩
        | some res =>
          refine ⟨fun e he => ?_, List.nodup_cons.mpr ⟨hnotMem, hnd⟩⟩
          rcases List.mem_cons.mp he with rfl | htl
          · exact Nat.le_refl _
          · exact hge' e htl
      · rw [ite_eq_right hF]; exact ⟨hge', hnd⟩
  have hgo : ∀ (t0 : Nat) (l : List (Nat × List VExpr × Nat × List VExpr)) (fi : Nat),
      (l.map Prod.fst).Nodup →
      ∀ (k : Nat) (hk : k < l.length), l[k].1 = fi →
        findRecFieldIdx.go fi t0 l = some (t0 + k) := by
    intro t0 l fi
    induction l generalizing t0 with
    | nil => intro _ k hk; cases hk
    | cons e rest ih =>
      intro hnd k hk hfi
      simp only [List.map_cons, List.nodup_cons] at hnd
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero] at hfi
        simp [findRecFieldIdx.go, hfi]
      | succ m =>
        have hm : m < rest.length := Nat.lt_of_succ_lt_succ hk
        simp only [List.getElem_cons_succ] at hfi
        have hne : e.1 ≠ fi := fun heq =>
          hnd.1 (heq ▸ hfi ▸ List.mem_map.mpr ⟨rest[m], List.getElem_mem hm, rfl⟩)
        simp only [findRecFieldIdx.go, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
        have h1 := ih (t0 + 1) hnd.2 m hm hfi
        simpa [Nat.add_assoc, Nat.add_comm 1] using h1
  intro fi hfi recArgs j recIdxs hocc hparse
  have hIn : (fi, recArgs, j, recIdxs) ∈ decl.recFieldsOf c := by
    have h := hmem 0 c.fields fi hfi recArgs j recIdxs hocc (by simpa using hparse)
    simpa [VInductDecl.recFieldsOf] using h
  obtain ⟨t, ht, hget⟩ := List.getElem_of_mem hIn
  have hnd : ((decl.recFieldsOf c).map Prod.fst).Nodup := (hnodup 0 c.fields).2
  refine ⟨t, ht, ?_, hget⟩
  have h1 := hgo 0 (decl.recFieldsOf c) fi hnd t ht (by simp [hget])
  simpa [findRecFieldIdx] using h1

theorem unpackFields_length {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (decl : VInductDecl) (v : Nat → Nat) (psCanonRev : List H.Val)
    (c : VInductCtor) (nrRev : List H.Val)
    (childFn : ∀ (t : Nat), t < (decl.recFieldsOf c).length → List H.Val → H.Val) :
    (unpackFields H M decl v psCanonRev c nrRev childFn).length = c.fields.length := by
  simp [unpackFields]

/-- Helper: `curriedPi tele (fun _ => H.propTrue) = H.propTrue` when `curriedPi tele (fun _ =>
H.propTrue)`
is a setoid. -/
theorem curriedPi_propTrue_eq {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {ρ : List H.Val} {tele : List VExpr},
      H.IsSetoid (curriedPi H M v ρ tele fun _ => H.propTrue) →
      curriedPi H M v ρ tele (fun _ => H.propTrue) = H.propTrue
  | _, [], _ => rfl
  | ρ, A :: rest, hS => by
    have hR := H.isSetoid_sPi_iff.mp (by simpa [curriedPi] using hS)
    have hrest : ∀ x, H.mem x (H.car (evalExpr H M v ρ A)) →
        curriedPi H M v (x :: ρ) rest (fun _ => H.propTrue) = H.propTrue := fun x hx =>
      curriedPi_propTrue_eq (hR.2.1 x hx)
    have hcol := H.sPi_prop_collapse hR (fun x hx => by
      rw [hrest x hx]; exact H.mem_propSet.mpr (Or.inr rfl))
    exact hcol.2.mpr hrest

/-- Helper: `curriedLam` depends only on `evalExpr` of the domains (congruence on `ρ1` vs `ρ2`). -/
theorem curriedLam_congr_tele {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {ρ1 ρ2 : List H.Val} {tele : List VExpr} {b1 b2 : List H.Val → H.Val},
      (∀ (i : Nat) (hi : i < tele.length) (xs : List H.Val),
        TeleRel H M v ρ1 ρ1 (tele.take i) xs xs →
        evalExpr H M v (xs.reverse ++ ρ1) tele[i] = evalExpr H M v (xs.reverse ++ ρ2) tele[i]) →
      (∀ (xs : List H.Val), TeleRel H M v ρ1 ρ1 tele xs xs →
        b1 (xs.reverse ++ ρ1) = b2 (xs.reverse ++ ρ2)) →
      (∀ (i : Nat) (hi : i < tele.length) (xs : List H.Val),
        TeleRel H M v ρ1 ρ1 (tele.take i) xs xs →
        H.IsSetoid (evalExpr H M v (xs.reverse ++ ρ1) tele[i])) →
      curriedLam H M v ρ1 tele b1 = curriedLam H M v ρ2 tele b2 := by
  intro ρ1 ρ2 tele
  induction tele generalizing ρ1 ρ2 with
  | nil => intro b1 b2 _ hb _; exact hb [] .nil
  | cons A rest ih =>
    intro b1 b2 hdom hb hS
    have hAeq : evalExpr H M v ρ1 A = evalExpr H M v ρ2 A := hdom 0 (Nat.zero_lt_succ _) [] .nil
    have hAS : H.IsSetoid (evalExpr H M v ρ1 A) := hS 0 (Nat.zero_lt_succ _) [] .nil
    simp only [curriedLam]
    apply rawLam_congr_dom (congrArg H.car hAeq)
    intro x hx
    apply ih
    · intro i hi xs hxs
      have h1 := hdom (i + 1) (Nat.succ_lt_succ hi) (x :: xs) (.cons rfl hAS (hAS.sEq_refl hx) hxs)
      simpa [List.reverse_cons, List.append_assoc] using h1
    · intro xs hxs
      have h1 := hb (x :: xs) (.cons rfl hAS (hAS.sEq_refl hx) hxs)
      simpa [List.reverse_cons, List.append_assoc] using h1
    · intro i hi xs hxs
      have h1 := hS (i + 1) (Nat.succ_lt_succ hi) (x :: xs) (.cons rfl hAS (hAS.sEq_refl hx) hxs)
      simpa [List.reverse_cons, List.append_assoc] using h1

theorem packNR_unpackFields {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {decl : VInductDecl} {v : Nat → Nat} {psRev : List H.Val}
    {c : VInductCtor} {nrRev : List H.Val}
    (hnr : ValidNR H M decl v psRev c nrRev)
    (childFn : ∀ (t : Nat), t < (decl.recFieldsOf c).length → List H.Val → H.Val) :
    packNR H M decl v psRev c (unpackFields H M decl v psRev c nrRev childFn) = nrRev := by
  unfold packNR
  suffices ∀ (k : Nat) (hk : k ≤ c.fields.length),
      packNRAux H M decl v psRev (c.fields.drop k)
        ((unpackFields H M decl v psRev c nrRev childFn).drop k)
        (nrRev.drop (c.fields.length - k)) = nrRev by
    have h := this 0 (Nat.zero_le _)
    rwa [List.drop_zero, List.drop_zero, Nat.sub_zero,
      List.drop_eq_nil_of_le (Nat.le_of_eq hnr.1)] at h
  intro k hk
  induction hrem : c.fields.length - k generalizing k with
  | zero =>
    have hkeq : k = c.fields.length := by omega
    subst hkeq
    rw [List.drop_eq_nil_of_le (Nat.le_refl _),
      List.drop_eq_nil_of_le (by rw [unpackFields_length]; exact Nat.le_refl _),
      List.drop_zero]
    rfl
  | succ r ihr =>
    have hlt : k < c.fields.length := by omega
    have hfl : k < (unpackFields H M decl v psRev c nrRev childFn).length := by
      rw [unpackFields_length]; exact hlt
    rw [List.drop_eq_getElem_cons hlt, List.drop_eq_getElem_cons hfl]
    simp only [packNRAux]
    have hposNR : c.fields.length - (k + 1) < nrRev.length := by rw [hnr.1]; omega
    have hdropStep : nrRev.drop (c.fields.length - (k + 1)) =
        nrRev[c.fields.length - (k + 1)] :: nrRev.drop (c.fields.length - k) := by
      have h1 := List.drop_eq_getElem_cons hposNR
      have h2 : c.fields.length - (k + 1) + 1 = c.fields.length - k := by omega
      rwa [h2] at h1
    have hhead : (if decl.hasIndOcc c.fields[k] then H.empty
        else H.canon (evalExpr H M v (nrRev.drop (c.fields.length - k) ++ psRev) c.fields[k])
          ((unpackFields H M decl v psRev c nrRev childFn)[k]'hfl)) =
        nrRev[c.fields.length - (k + 1)] := by
      have hnrK := hnr.2 k hlt
      have hgetNR : nrRev.getD (c.fields.length - 1 - k) H.empty = nrRev[c.fields.length - (k +
        1)] := by
        have he : c.fields.length - 1 - k = c.fields.length - (k + 1) := by omega
        rw [he, List.getD, List.getElem?_eq_getElem hposNR, Option.getD_some]
      dsimp only at hnrK
      rw [hgetNR] at hnrK
      by_cases hocc : decl.hasIndOcc c.fields[k] = true
      · rw [ite_eq_left hocc] at hnrK ⊢; exact hnrK.symm
      · have hno : decl.hasIndOcc c.fields[k] = false := by
          cases h0 : decl.hasIndOcc c.fields[k] with | false => rfl | true =>
            exact False.elim (hocc h0)
        rw [ite_eq_right (by rw [hno]; decide)] at hnrK ⊢
        have hu : (unpackFields H M decl v psRev c nrRev childFn)[k]'hfl =
            nrRev[c.fields.length - (k + 1)] := by
          simp only [unpackFields, List.getElem_map, List.getElem_range]
          have hgetF : c.fields.getD k (.sort .zero) = c.fields[k] := by
            rw [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          rw [hgetF, ite_eq_right (by rw [hno]; decide), hgetNR]
        rw [hu]; exact hnrK.2.symm
    rw [← hrem, hhead, ← hdropStep]
    have hrem' : c.fields.length - (k + 1) = r := by omega
    rw [hrem']
    exact ihr (k + 1) (by omega) hrem'

theorem teleRel_take {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {n : Nat} {ρ1 ρ2 : List H.Val} {tele : List VExpr} {xs ys : List H.Val},
      TeleRel H M v ρ1 ρ2 tele xs ys →
      TeleRel H M v ρ1 ρ2 (tele.take n) (xs.take n) (ys.take n)
  | 0, _, _, _, _, _, _ => .nil
  | _ + 1, _, _, [], _, _, .nil => .nil
  | n + 1, _, _, _ :: _, _ :: _, _ :: _, .cons hA hAS hx htl =>
    .cons hA hAS hx (teleRel_take (n := n) htl)

/-- Helper for `unpackFields_sound`: canonicalization and target-type evaluation for a recursive
constructor field argument tuple `xs1, xs2`. -/
private theorem unpackFields_rec_ret {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us.length = decl.uvars)
    {c : VInductCtor} {m j : Nat} {recArgs recIdxs : List VExpr}
    {ps nrRev fields : List H.Val} {ρT : List H.Val} {s : VLevel}
    (hlt : m < c.fields.length) (hflen : fields.length = c.fields.length)
    (hnrLen : nrRev.length = c.fields.length)
    (hjLt : j < decl.types.length)
    (hRecArgsNo : ∀ e ∈ recArgs, decl.hasIndOcc e = false)
    (hRecIdxsLen : recIdxs.length = decl.types[j].indices.length)
    (hRecIdxsNo : ∀ e ∈ recIdxs, decl.hasIndOcc e = false)
    (hps : TeleRel H M (fun i => us.getD i 0) [] [] decl.params ps ps)
    (hBs : InBound (s.eval (fun i => us.getD i 0)))
    (hcl1 : (decl.addIndTypes env).Closed)
    (hMtot : EnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env)
      (addIndTypesInterp H M decl (totalFamilyXAt H M decl)))
    (hJwf_comb : VTelescopeWFB InBound (addIndTypesBudget bud decl okInd) (decl.addIndTypes env)
      decl.uvars (fun i => us.getD i 0) [] (decl.params ++ decl.types[j].indices))
    (hIwfJ : VTelescopeWFB InBound bud env decl.uvars (fun i => us.getD i 0)
      decl.params.reverse decl.types[j].indices)
    (hLookupJ : (decl.addIndTypes env).constants decl.types[j].name =
      some ⟨decl.uvars, decl.indTypeExpr decl.types[j]⟩)
    (hlevB : InBound (decl.level.eval (fun i => us.getD i 0)))
    (hIndTyEq : ∀ ρ, evalExpr H (addIndTypesInterp H M decl (totalFamilyXAt H M decl))
      (fun i => us.getD i 0) ρ ((decl.indTypeExpr decl.types[j]).instL decl.indLvls) =
      curriedPi H (addIndTypesInterp H M decl (totalFamilyXAt H M decl))
        (fun i => us.getD i 0) [] (decl.params ++ decl.types[j].indices)
        (fun _ => H.USetoid (decl.level.eval (fun i => us.getD i 0)) hlevB))
    (hcurS : H.IsSetoid (curriedPi H (addIndTypesInterp H M decl (totalFamilyXAt H M decl))
      (fun i => us.getD i 0) [] (decl.params ++ decl.types[j].indices)
      (fun _ => H.USetoid (decl.level.eval (fun i => us.getD i 0)) hlevB)))
    (hsem : SemTyped H (decl.addIndTypes env) (addIndTypesInterp H M decl (totalFamilyXAt H M decl))
      (fun i => us.getD i 0) ((fields.take m).reverse ++ ps.reverse)
      (nrRev.drop (c.fields.length - m) ++ ps.reverse) ρT
      (VExpr.foralls recArgs (VExpr.apps (.const decl.types[j].name decl.indLvls)
        (VExpr.bvars decl.numParams (m + recArgs.length) ++ recIdxs)))
      (H.USetoid (s.eval (fun i => us.getD i 0)) hBs))
    (hRecDom : ∀ (i : Nat) (hi : i < recArgs.length) (xs1 xs2 : List H.Val),
      TeleRel H M (fun i => us.getD i 0) ((fields.take m).reverse ++ ps.reverse)
        ((fields.take m).reverse ++ ps.reverse) (recArgs.take i) xs1 xs2 →
      evalExpr H M (fun i => us.getD i 0)
        (xs1.reverse ++ (fields.take m).reverse ++ ps.reverse) recArgs[i] =
      evalExpr H M (fun i => us.getD i 0)
        (xs2.reverse ++ nrRev.drop (c.fields.length - m) ++ ps.reverse) recArgs[i] ∧
      H.IsSetoid (evalExpr H M (fun i => us.getD i 0)
        (xs1.reverse ++ (fields.take m).reverse ++ ps.reverse) recArgs[i]))
    (hRecDomPrev : ∀ (i : Nat) (hi : i < recArgs.length) (xs1 xs2 : List H.Val),
      TeleRel H M (fun i => us.getD i 0) (nrRev.drop (c.fields.length - m) ++ ps.reverse)
        (nrRev.drop (c.fields.length - m) ++ ps.reverse) (recArgs.take i) xs1 xs2 →
      evalExpr H M (fun i => us.getD i 0)
        (xs1.reverse ++ nrRev.drop (c.fields.length - m) ++ ps.reverse) recArgs[i] =
      evalExpr H M (fun i => us.getD i 0)
        (xs2.reverse ++ nrRev.drop (c.fields.length - m) ++ ps.reverse) recArgs[i] ∧
      H.IsSetoid (evalExpr H M (fun i => us.getD i 0)
        (xs1.reverse ++ nrRev.drop (c.fields.length - m) ++ ps.reverse) recArgs[i])) :
    let v := fun i => us.getD i 0
    let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
    ∀ (xs1 xs2 : List H.Val),
      TeleRel H M v ((fields.take m).reverse ++ ps.reverse)
        ((fields.take m).reverse ++ ps.reverse) recArgs xs1 xs2 →
      let prevRev := nrRev.drop (c.fields.length - m)
      let xsCanon := canonTele H M v (prevRev ++ ps.reverse) recArgs xs1
      let itJ := decl.types.getD j ⟨.anonymous, [], []⟩
      let recIdxsCanon := canonTele H M v ps.reverse itJ.indices
        (recIdxs.map (evalExpr H M v (xsCanon.reverse ++ prevRev ++ ps.reverse)))
      IsCanonTuple H M v (prevRev ++ ps.reverse) recArgs xsCanon ∧
      xsCanon = canonTele H M v (prevRev ++ ps.reverse) recArgs xs2 ∧
      canonTele H M v ps.reverse itJ.indices recIdxsCanon = recIdxsCanon ∧
      evalExpr H M_ind v (xs1.reverse ++ (fields.take m).reverse ++ ps.reverse)
        (VExpr.apps (.const decl.types[j].name decl.indLvls)
          (VExpr.bvars decl.numParams (m + recArgs.length) ++ recIdxs)) =
        indFamilyX H M decl j us ps.reverse recIdxsCanon.reverse := by
  intro v M_ind xs1 xs2 hxs prevRev xsCanon itJ recIdxsCanon
  let env1 := decl.addIndTypes env
  let M_tot := addIndTypesInterp H M decl (totalFamilyXAt H M decl)
  have hxsCrossOf : ∀ (ys1 ys2 : List H.Val),
      TeleRel H M v ((fields.take m).reverse ++ ps.reverse)
        ((fields.take m).reverse ++ ps.reverse) recArgs ys1 ys2 →
      TeleRel H M v ((fields.take m).reverse ++ ps.reverse)
        (prevRev ++ ps.reverse) recArgs ys1 ys2 := by
    intro ys1 ys2 hys
    suffices ∀ (k : Nat) (hk : k ≤ recArgs.length),
        TeleRel H M v ((fields.take m).reverse ++ ps.reverse)
          (prevRev ++ ps.reverse) (recArgs.take k) (ys1.take k) (ys2.take k) by
      have h := this recArgs.length (Nat.le_refl _)
      rwa [List.take_length, List.take_of_length_le (Nat.le_of_eq hys.length_left),
        List.take_of_length_le (Nat.le_of_eq hys.length_right)] at h
    intro k
    induction k with
    | zero => intro _; exact .nil
    | succ r ihr =>
      intro hr
      have hprev := ihr (Nat.le_of_lt hr)
      have htake12 : TeleRel H M v ((fields.take m).reverse ++ ps.reverse)
          ((fields.take m).reverse ++ ps.reverse) (recArgs.take r) (ys1.take r) (ys2.take r) :=
        teleRel_take hys
      have hdom := hRecDom r hr (ys1.take r) (ys2.take r) htake12
      obtain ⟨_, hxr⟩ := teleRel_getElem_sEq hys r hr
      have hx1r : ys1.getD r H.empty = ys1[r]'(by rw [hys.length_left]; exact hr) := by
        rw [List.getD, List.getElem?_eq_getElem (by rw [hys.length_left]; exact hr),
          Option.getD_some]
      have hx2r : ys2.getD r H.empty = ys2[r]'(by rw [hys.length_right]; exact hr) := by
        rw [List.getD, List.getElem?_eq_getElem (by rw [hys.length_right]; exact hr),
          Option.getD_some]
      rw [hx1r, hx2r] at hxr
      rw [List.take_succ_eq_append_getElem hr,
        List.take_succ_eq_append_getElem (by rw [hys.length_left]; exact hr),
        List.take_succ_eq_append_getElem (by rw [hys.length_right]; exact hr)]
      refine hprev.append (.cons (by rw [← List.append_assoc, ← List.append_assoc]; exact hdom.1)
        (by rw [← List.append_assoc]; exact hdom.2) hxr .nil)
  have hxsCross := hxsCrossOf xs1 xs2 hxs
  have hxsCross11 := hxsCrossOf xs1 xs1 hxs.refl_left
  have hxsPrev12 : TeleRel H M v (prevRev ++ ps.reverse) (prevRev ++ ps.reverse) recArgs xs1 xs2 :=
    teleRel_trans hxsCross11.symm hxsCross
  have hxsCan12 : xsCanon = canonTele H M v (prevRev ++ ps.reverse) recArgs xs2 :=
    canonTele_eq_of_teleRel hxsPrev12
  have hxsCanRel : TeleRel H M v (prevRev ++ ps.reverse) (prevRev ++ ps.reverse)
      recArgs xs1 xsCanon :=
    teleRel_canonTele (fun i hi ys1 ys2 hys => by
      rw [← List.append_assoc, ← List.append_assoc]
      exact (hRecDomPrev i hi ys1 ys2 hys).1) hxsPrev12
  have hxsCanTuple : IsCanonTuple H M v (prevRev ++ ps.reverse) recArgs xsCanon :=
    ⟨hxsCanRel.symm.refl_left, canonTele_eq_of_teleRel hxsCanRel⟩
  have hxs1ToCan : TeleRel H M_tot v ((fields.take m).reverse ++ ps.reverse)
      (prevRev ++ ps.reverse) recArgs xs1 xsCanon :=
    teleRel_congr_M (fun e he ρ => (evalExpr_addIndTypesInterp_noOcc v ρ (hRecArgsNo e he)).symm)
      (teleRel_trans hxsCross11 hxsCanRel)
  have hbody1 : ∃ ρT' T_b,
      (∃ y0 y1, H.mem y0 (H.car T_b) ∧ H.mem y1 (H.car T_b) ∧ ¬ H.sEq T_b y0 y1) ∧
      SemTyped H env1 M_tot v
        (xs1.reverse ++ (fields.take m).reverse ++ ps.reverse)
        (xsCanon.reverse ++ prevRev ++ ps.reverse) ρT'
        (VExpr.apps (.const decl.types[j].name decl.indLvls)
          (VExpr.bvars decl.numParams (m + recArgs.length) ++ recIdxs)) T_b := by
    suffices ∀ (ts : List VExpr) (body : VExpr) (ρ1 ρ2 ρT : List H.Val) (T : H.Val),
        (∃ y0 y1, H.mem y0 (H.car T) ∧ H.mem y1 (H.car T) ∧ ¬ H.sEq T y0 y1) →
        SemTyped H env1 M_tot v ρ1 ρ2 ρT (VExpr.foralls ts body) T →
        ∀ (ys1 ys2 : List H.Val), TeleRel H M_tot v ρ1 ρ2 ts ys1 ys2 →
          ∃ ρT' T_b,
            (∃ y0 y1, H.mem y0 (H.car T_b) ∧ H.mem y1 (H.car T_b) ∧ ¬ H.sEq T_b y0 y1) ∧
            SemTyped H env1 M_tot v (ys1.reverse ++ ρ1) (ys2.reverse ++ ρ2) ρT' body T_b by
      obtain ⟨ρT', T_b, h2b, hb⟩ := this recArgs _ _ _ _ _ (uSetoid_two_distinct hBs) hsem
        xs1 xsCanon hxs1ToCan
      exact ⟨ρT', T_b, h2b, by rwa [List.append_assoc, List.append_assoc]⟩
    intro ts
    induction ts with
    | nil =>
      intro body ρ1 ρ2 ρT T h2T hs ys1 ys2 hys
      cases hys; exact ⟨ρT, T, h2T, hs⟩
    | cons A rs ihs =>
      intro body ρ1 ρ2 ρT T _ ⟨_, _, hB⟩ ys1 ys2 hys
      cases hys with
      | cons _ _ hy htl =>
        obtain ⟨T_B, h2B, hTB⟩ := hB _ _ hy
        obtain ⟨ρT', T_b, h2b, hb⟩ := ihs body _ _ _ T_B h2B hTB _ _ htl
        exact ⟨ρT', T_b, h2b, by simpa [List.reverse_cons, List.append_assoc] using hb⟩
  obtain ⟨ρT', T_b, h2b, hb⟩ := hbody1
  have hfTy : ∀ T_f, SemTyped H env1 M_tot v
      (xs1.reverse ++ (fields.take m).reverse ++ ps.reverse)
      (xsCanon.reverse ++ prevRev ++ ps.reverse) ρT'
      (.const decl.types[j].name decl.indLvls) T_f →
      T_f = curriedPi H M_tot v [] (decl.params ++ decl.types[j].indices)
        (fun _ => H.USetoid (decl.level.eval v) hlevB) := fun T_f hsf => by
    simp only [SemTyped] at hsf
    rw [hLookupJ] at hsf
    exact hsf.trans (hIndTyEq [])
  have hargsLen : (VExpr.bvars decl.numParams (m + recArgs.length) ++ recIdxs).length =
      (decl.params ++ decl.types[j].indices).length := by
    rw [List.length_append, bvars_length, List.length_append]
    exact congrArg (decl.params.length + ·) hRecIdxsLen
  have hAppsTele := semTyped_apps_teleRel hcl1 hMtot hargsLen hJwf_comb .nil hb hfTy hcurS h2b
  have htakeMLen : (fields.take m).length = m := by
    rw [List.length_take, hflen]; exact Nat.min_eq_left (Nat.le_of_lt hlt)
  have hprevLen : prevRev.length = m := by
    dsimp only [prevRev]; rw [List.length_drop, hnrLen]; exact Nat.sub_sub_self (Nat.le_of_lt hlt)
  have hbvs1 : (VExpr.bvars decl.numParams (m + recArgs.length)).map
      (evalExpr H M_tot v (xs1.reverse ++ (fields.take m).reverse ++ ps.reverse)) = ps := by
    have htl : (xs1.reverse ++ (fields.take m).reverse).length = m + recArgs.length := by
      rw [List.length_append, List.length_reverse, List.length_reverse, hxs.length_left,
        htakeMLen, Nat.add_comm]
    have htotLen : (xs1.reverse ++ (fields.take m).reverse ++ ps.reverse).length =
        (m + recArgs.length) + decl.numParams := by
      rw [List.length_append, htl, List.length_reverse, hps.length_left]; rfl
    rw [evalExpr_bvars H M_tot v _ decl.numParams (m + recArgs.length) (by omega),
      List.drop_left' htl,
      List.take_of_length_le (by rw [List.length_reverse, hps.length_left]; exact Nat.le_refl _),
      List.reverse_reverse]
  have hbvs2 : (VExpr.bvars decl.numParams (m + recArgs.length)).map
      (evalExpr H M_tot v (xsCanon.reverse ++ prevRev ++ ps.reverse)) = ps := by
    have htl : (xsCanon.reverse ++ prevRev).length = m + recArgs.length := by
      rw [List.length_append, List.length_reverse, hxsCanTuple.1.length_left,
        hprevLen, Nat.add_comm]
    have htotLen : (xsCanon.reverse ++ prevRev ++ ps.reverse).length =
        (m + recArgs.length) + decl.numParams := by
      rw [List.length_append, htl, List.length_reverse, hps.length_left]; rfl
    rw [evalExpr_bvars H M_tot v _ decl.numParams (m + recArgs.length) (by omega),
      List.drop_left' htl,
      List.take_of_length_le (by rw [List.length_reverse, hps.length_left]; exact Nat.le_refl _),
      List.reverse_reverse]
  rw [List.map_append, List.map_append, hbvs1, hbvs2] at hAppsTele
  obtain ⟨p1, p2, q1, q2, hsp1, hsp2, hp12, hIdxsRelTot⟩ := hAppsTele.split_append
  have hp1eq : p1 = ps :=
    (List.append_inj_left hsp1 (by rw [hp12.length_left, hps.length_left])).symm
  have hp2eq : p2 = ps :=
    (List.append_inj_left hsp2 (by rw [hp12.length_right, hps.length_left])).symm
  have hq1eq : q1 = recIdxs.map (evalExpr H M_tot v (xs1.reverse ++ (fields.take m).reverse ++
    ps.reverse)) := by
    rw [hp1eq] at hsp1; exact (List.append_cancel_left hsp1).symm
  have hq2eq : q2 = recIdxs.map (evalExpr H M_tot v (xsCanon.reverse ++ prevRev ++ ps.reverse)) :=
    by
    rw [hp2eq] at hsp2; exact (List.append_cancel_left hsp2).symm
  rw [hp1eq, hp2eq, hq1eq, hq2eq, List.append_nil] at hIdxsRelTot
  have hItJIndNo := decl_indices_hasIndOcc_false huses hwfb.wf decl.types[j] (List.getElem_mem hjLt)
  have hIdxsRelM : TeleRel H M v ps.reverse ps.reverse decl.types[j].indices
      (recIdxs.map (evalExpr H M v (xs1.reverse ++ (fields.take m).reverse ++ ps.reverse)))
      (recIdxs.map (evalExpr H M v (xsCanon.reverse ++ prevRev ++ ps.reverse))) := by
    have h1 := teleRel_congr_M (fun e he ρ => evalExpr_addIndTypesInterp_noOcc v ρ (hItJIndNo e he))
      hIdxsRelTot
    have hm1 : recIdxs.map (evalExpr H M_tot v (xs1.reverse ++ (fields.take m).reverse ++
      ps.reverse)) =
        recIdxs.map (evalExpr H M v (xs1.reverse ++ (fields.take m).reverse ++ ps.reverse)) :=
      List.map_congr_left fun e he => evalExpr_addIndTypesInterp_noOcc v _ (hRecIdxsNo e he)
    have hm2 : recIdxs.map (evalExpr H M_tot v (xsCanon.reverse ++ prevRev ++ ps.reverse)) =
        recIdxs.map (evalExpr H M v (xsCanon.reverse ++ prevRev ++ ps.reverse)) :=
      List.map_congr_left fun e he => evalExpr_addIndTypesInterp_noOcc v _ (hRecIdxsNo e he)
    rwa [hm1, hm2] at h1
  have hItJeq : itJ = decl.types[j] := by
    dsimp only [itJ]; rw [List.getD, List.getElem?_eq_getElem hjLt, Option.getD_some]
  have hCanEq : canonTele H M v ps.reverse decl.types[j].indices
      (recIdxs.map (evalExpr H M v (xs1.reverse ++ (fields.take m).reverse ++ ps.reverse))) =
      recIdxsCanon := by
    dsimp only [recIdxsCanon]; rw [hItJeq]; exact canonTele_eq_of_teleRel hIdxsRelM
  have hpsCtx : CtxRel H M v decl.params.reverse ps.reverse ps.reverse := by
    have h0 := hps.toCtxRel .nil
    rw [List.append_nil, List.append_nil] at h0; exact h0
  have hIdxsIdemp : canonTele H M v ps.reverse decl.types[j].indices recIdxsCanon = recIdxsCanon :=
    by
    have hrel := teleRel_canonTele (fun i hi ys1 ys2 hys =>
      (hIwfJ.sound hcl hM i hi hpsCtx hys).1) hIdxsRelM.symm.refl_left
    have h0 := (canonTele_eq_of_teleRel hrel).symm
    dsimp only [recIdxsCanon]; rw [hItJeq]; exact h0
  refine ⟨hxsCanTuple, hxsCan12, by rwa [hItJeq], ?_⟩
  rw [evalExpr_apps_foldApps, evalExpr_const_indLvls H M_ind decl hlen]
  have hfindJ := findIndIdx_getElem hwfb.wf hjLt
  have hHeadJ : M_ind.val decl.types[j].name us =
      curriedLam H M v [] (decl.params ++ decl.types[j].indices) (fun fullRev =>
        indFamilyX H M decl j us (fullRev.drop decl.types[j].indices.length)
          (fullRev.take decl.types[j].indices.length)) := by
    dsimp only [M_ind, addIndTypesInterp]; rw [hfindJ]; dsimp only
    rw [List.getElem?_eq_getElem hjLt]
  rw [hHeadJ, List.map_append]
  have hbvsInd : (VExpr.bvars decl.numParams (m + recArgs.length)).map
      (evalExpr H M_ind v (xs1.reverse ++ (fields.take m).reverse ++ ps.reverse)) = ps := by
    have htl : (xs1.reverse ++ (fields.take m).reverse).length = m + recArgs.length := by
      rw [List.length_append, List.length_reverse, List.length_reverse, hxs.length_left,
        htakeMLen, Nat.add_comm]
    have htotLen : (xs1.reverse ++ (fields.take m).reverse ++ ps.reverse).length =
        (m + recArgs.length) + decl.numParams := by
      rw [List.length_append, htl, List.length_reverse, hps.length_left]; rfl
    rw [evalExpr_bvars H M_ind v _ decl.numParams (m + recArgs.length) (by omega),
      List.drop_left' htl,
      List.take_of_length_le (by rw [List.length_reverse, hps.length_left]; exact Nat.le_refl _),
      List.reverse_reverse]
  have hmInd : recIdxs.map (evalExpr H M_ind v (xs1.reverse ++ (fields.take m).reverse ++
    ps.reverse)) =
      recIdxs.map (evalExpr H M v (xs1.reverse ++ (fields.take m).reverse ++ ps.reverse)) :=
    List.map_congr_left fun e he => evalExpr_addIndTypesInterp_noOcc v _ (hRecIdxsNo e he)
  rw [hbvsInd, hmInd]
  have hPIndRel := hps.append (by rw [List.append_nil]; exact hIdxsRelM.refl_left)
  rw [foldApps_curriedLam H M v hPIndRel, List.append_nil, List.reverse_append,
    List.drop_left' (by rw [List.length_reverse, List.length_map]; exact hRecIdxsLen),
    List.take_left' (by rw [List.length_reverse, List.length_map]; exact hRecIdxsLen)]
  dsimp only [indFamilyX]
  rw [List.reverse_reverse, List.reverse_reverse, List.reverse_reverse]
  have hgetDJ : decl.types.getD j ⟨.anonymous, [], []⟩ = decl.types[j] := hItJeq
  have hCanEq' : canonTele H M (fun i => us.getD i 0) ps.reverse decl.types[j].indices
      (recIdxs.map (evalExpr H M v (xs1.reverse ++ (fields.take m).reverse ++ ps.reverse))) =
      recIdxsCanon := hCanEq
  have hIdxsIdemp' : canonTele H M (fun i => us.getD i 0) ps.reverse decl.types[j].indices
      recIdxsCanon = recIdxsCanon := hIdxsIdemp
  rw [hgetDJ, hCanEq', hIdxsIdemp']

/-- Helper for `unpackFields_sound`: `level ≥ 1` recursive-field branch establishing
`M_ind` and `M_tot` typing of the unpacked `curriedLam` field value. -/
private theorem unpackFields_rec_pos {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us.length = decl.uvars) (hok : okInd us)
    {d : Nat} (hd : d < decl.types.length)
    {ci : Nat} (hci : ci < decl.types[d].ctors.length)
    {ps nrRev fields : List H.Val}
    {m j lev : Nat} {recArgs recIdxs : List VExpr}
    (hlt : m < decl.types[d].ctors[ci].fields.length)
    (hflen : fields.length = decl.types[d].ctors[ci].fields.length)
    (hlev0 : ¬ decl.level.eval (fun i => us.getD i 0) = 0)
    (hlevEq : decl.level.eval (fun i => us.getD i 0) = lev + 1)
    (hjLt : j < decl.types.length)
    (hRecIdxsLen : recIdxs.length = decl.types[j].indices.length)
    (hps : TeleRel H M (fun i => us.getD i 0) [] [] decl.params ps ps)
    (hpsCan : ps = canonTele H M (fun i => us.getD i 0) [] decl.params ps)
    (hPwf : VTelescopeWFB InBound bud env decl.uvars (fun i => us.getD i 0) [] decl.params)
    (hIwfJ : VTelescopeWFB InBound bud env decl.uvars (fun i => us.getD i 0)
      decl.params.reverse decl.types[j].indices)
    (hnrM : nrRev.getD (decl.types[d].ctors[ci].fields.length - 1 - m) H.empty = H.empty)
    (child : List H.Val → H.Val)
    (hchT : ∀ (xs : List H.Val),
      let c := decl.types[d].ctors[ci]
      let prevRev := nrRev.drop (c.fields.length - m)
      IsCanonTuple H M (fun i => us.getD i 0) (prevRev ++ ps.reverse) recArgs xs →
        let itJ := decl.types.getD j ⟨.anonymous, [], []⟩
        let recIdxsCanon := canonTele H M (fun i => us.getD i 0) ps.reverse itJ.indices
          (recIdxs.map (evalExpr H M (fun i => us.getD i 0) (xs.reverse ++ prevRev ++ ps.reverse)))
        ValidNode H M decl (fun i => us.getD i 0) ps.reverse (child xs) j recIdxsCanon)
    (hfm1 : fields[m]'(by rw [hflen]; exact hlt) =
      let c := decl.types[d].ctors[ci]
      curriedLam H M (fun i => us.getD i 0) (nrRev.drop (c.fields.length - m) ++ ps.reverse) recArgs
        fun ρ' =>
          let xs := canonTele H M (fun i => us.getD i 0)
            (nrRev.drop (c.fields.length - m) ++
              ps.reverse) recArgs (ρ'.take recArgs.length).reverse
          child xs)
    (hFS_tot : H.IsSetoid (evalExpr H (addIndTypesInterp H M decl (totalFamilyXAt H M decl))
      (fun i => us.getD i 0) ((fields.take m).reverse ++ ps.reverse)
      decl.types[d].ctors[ci].fields[m]))
    (heWtot : H.mem H.empty (if decl.level.eval (fun i => us.getD i 0) = 0 then H.singleton H.empty
      else H.insert H.empty (indW H M decl (fun i => us.getD i 0) ps.reverse)))
    (hRecDom : ∀ (i : Nat) (hi : i < recArgs.length) (xs1 xs2 : List H.Val),
      TeleRel H M (fun i => us.getD i 0) ((fields.take m).reverse ++ ps.reverse)
        ((fields.take m).reverse ++ ps.reverse) (recArgs.take i) xs1 xs2 →
      evalExpr H M (fun i => us.getD i 0)
        (xs1.reverse ++ (fields.take m).reverse ++ ps.reverse) recArgs[i] =
      evalExpr H M (fun i => us.getD i 0)
        (xs2.reverse ++ nrRev.drop (decl.types[d].ctors[ci].fields.length - m) ++
          ps.reverse) recArgs[i] ∧
      H.IsSetoid (evalExpr H M (fun i => us.getD i 0)
        (xs1.reverse ++ (fields.take m).reverse ++ ps.reverse) recArgs[i]))
    (hRecDomSelf : ∀ (i : Nat) (hi : i < recArgs.length) (xs1 xs2 : List H.Val),
      TeleRel H M (fun i => us.getD i 0) ((fields.take m).reverse ++ ps.reverse)
        ((fields.take m).reverse ++ ps.reverse) (recArgs.take i) xs1 xs2 →
      evalExpr H M (fun i => us.getD i 0)
        (xs1.reverse ++ (fields.take m).reverse ++ ps.reverse) recArgs[i] =
      evalExpr H M (fun i => us.getD i 0)
        (xs2.reverse ++ (fields.take m).reverse ++ ps.reverse) recArgs[i] ∧
      H.IsSetoid (evalExpr H M (fun i => us.getD i 0)
        (xs1.reverse ++ (fields.take m).reverse ++ ps.reverse) recArgs[i]))
    (hRecRet : ∀ (xs1 xs2 : List H.Val),
      TeleRel H M (fun i => us.getD i 0) ((fields.take m).reverse ++ ps.reverse)
        ((fields.take m).reverse ++ ps.reverse) recArgs xs1 xs2 →
      let prevRev := nrRev.drop (decl.types[d].ctors[ci].fields.length - m)
      let xsCanon := canonTele H M (fun i => us.getD i 0) (prevRev ++ ps.reverse) recArgs xs1
      let itJ := decl.types.getD j ⟨.anonymous, [], []⟩
      let recIdxsCanon := canonTele H M (fun i => us.getD i 0) ps.reverse itJ.indices
        (recIdxs.map (evalExpr H M (fun i =>
          us.getD i 0) (xsCanon.reverse ++ prevRev ++ ps.reverse)))
      IsCanonTuple H M (fun i => us.getD i 0) (prevRev ++ ps.reverse) recArgs xsCanon ∧
      xsCanon = canonTele H M (fun i => us.getD i 0) (prevRev ++ ps.reverse) recArgs xs2 ∧
      canonTele H M (fun i => us.getD i 0) ps.reverse itJ.indices recIdxsCanon = recIdxsCanon ∧
      evalExpr H (addIndTypesInterp H M decl (indFamilyX H M decl)) (fun i => us.getD i 0)
        (xs1.reverse ++ (fields.take m).reverse ++ ps.reverse)
        (VExpr.apps (.const decl.types[j].name decl.indLvls)
          (VExpr.bvars decl.numParams (m + recArgs.length) ++ recIdxs)) =
        indFamilyX H M decl j us ps.reverse recIdxsCanon.reverse)
    (hPiIndEq : evalExpr H (addIndTypesInterp H M decl (indFamilyX H M decl)) (fun i => us.getD i 0)
      ((fields.take m).reverse ++ ps.reverse) decl.types[d].ctors[ci].fields[m] =
      curriedPi H M (fun i =>
        us.getD i 0) ((fields.take m).reverse ++ ps.reverse) recArgs (fun ρ' =>
        evalExpr H (addIndTypesInterp H M decl (indFamilyX H M decl)) (fun i => us.getD i 0) ρ'
          (VExpr.apps (.const decl.types[j].name decl.indLvls)
            (VExpr.bvars decl.numParams (m + recArgs.length) ++ recIdxs))))
    (hTotPiEq : evalExpr H (addIndTypesInterp H M decl (totalFamilyXAt H M decl))
      (fun i => us.getD i 0) ((fields.take m).reverse ++ ps.reverse)
      decl.types[d].ctors[ci].fields[m] =
      curriedPi H M (fun i => us.getD i 0) ((fields.take m).reverse ++ ps.reverse) recArgs
        (fun _ => H.sTotal (if decl.level.eval (fun i => us.getD i 0) = 0 then H.singleton H.empty
          else H.insert H.empty (indW H M decl (fun i => us.getD i 0) ps.reverse)))) :
    let v := fun i => us.getD i 0
    let c := decl.types[d].ctors[ci]
    let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
    let M_tot := addIndTypesInterp H M decl (totalFamilyXAt H M decl)
    H.IsSetoid (evalExpr H M_ind v ((fields.take m).reverse ++ ps.reverse) c.fields[m]) ∧
    H.sEq (evalExpr H M_ind v ((fields.take m).reverse ++ ps.reverse) c.fields[m])
      (fields[m]'(by rw [hflen]; exact hlt)) (fields[m]'(by rw [hflen]; exact hlt)) ∧
    H.sEq (evalExpr H M_tot v ((fields.take m).reverse ++ ps.reverse) c.fields[m])
      (fields[m]'(by rw [hflen]; exact hlt)) (nrRev.getD (c.fields.length - 1 - m) H.empty) := by
  intro v c M_ind M_tot
  let W_tot := if decl.level.eval v = 0 then H.singleton H.empty
    else H.insert H.empty (indW H M decl v ps.reverse)
  have hLamEq : fields[m]'(by rw [hflen]; exact hlt) =
      curriedLam H M v ((fields.take m).reverse ++ ps.reverse) recArgs fun ρ' =>
        let xs := canonTele H M v (nrRev.drop (c.fields.length - m) ++ ps.reverse) recArgs
          (ρ'.take recArgs.length).reverse
        child xs := by
    rw [hfm1]
    symm
    apply curriedLam_congr_tele
    · intro i hi xs hxs
      have h := hRecDom i hi xs xs hxs
      simpa only [List.append_assoc] using h.1
    · intro xs hxs
      have hlenX : xs.length = recArgs.length := hxs.length_left
      have h1 : ((xs.reverse ++ ((fields.take m).reverse ++
        ps.reverse)).take recArgs.length).reverse = xs := by
        rw [← hlenX, take_reverse_append_len]
      have h2 : ((xs.reverse ++ (nrRev.drop (c.fields.length - m) ++
        ps.reverse)).take recArgs.length).reverse = xs := by
        rw [← hlenX, take_reverse_append_len]
      rw [h1, h2]
    · intro i hi xs hxs
      have h := hRecDomSelf i hi xs xs hxs
      simpa only [List.append_assoc] using h.2
  have hLam1 := curriedLam_sEq_curriedPi (H := H) (M := M) (v := v)
    (ρ1 := (fields.take m).reverse ++ ps.reverse)
    (ρ2 := (fields.take m).reverse ++ ps.reverse)
    (tele := recArgs)
    (ty := fun ρ' => evalExpr H M_ind v ρ'
      (VExpr.apps (.const decl.types[j].name decl.indLvls)
        (VExpr.bvars decl.numParams (m + recArgs.length) ++ recIdxs)))
    (body1 := fun ρ' =>
      let xs := canonTele H M v (nrRev.drop (c.fields.length - m) ++ ps.reverse) recArgs
        (ρ'.take recArgs.length).reverse
      child xs)
    (body2 := fun ρ' =>
      let xs := canonTele H M v (nrRev.drop (c.fields.length - m) ++ ps.reverse) recArgs
        (ρ'.take recArgs.length).reverse
      child xs)
    (fun xs1 xs2 hxs => by
      obtain ⟨hcan1, hcan12, hIdem, hev1⟩ := hRecRet xs1 xs2 hxs
      obtain ⟨_, _, _, hev2⟩ := hRecRet xs2 xs2 hxs.symm.refl_left
      have hval := hchT _ hcan1
      have hWU := (indW_spec hcl huses hM hwfb hlen hok hlevEq hps).1
      have hWtop := H.groth_UTop.1 _ _ hWU (H.U_mem_UTop _ _ _)
      have hWmem := (indW_spec hcl huses hM hwfb hlen hok hlevEq hps).2 hval
      have htake1 : ((xs1.reverse ++ ((fields.take m).reverse ++
        ps.reverse)).take recArgs.length).reverse = xs1 := by
        rw [← hxs.length_left, take_reverse_append_len]
      have htake2 : ((xs2.reverse ++ ((fields.take m).reverse ++
        ps.reverse)).take recArgs.length).reverse = xs2 := by
        rw [← hxs.length_right, take_reverse_append_len]
      rw [← List.append_assoc, ← List.append_assoc, hev1, hev2, ← hcan12]
      refine ⟨rfl, ?_, ?_⟩
      · dsimp only [indFamilyX]
        rw [ite_eq_right hlev0, List.reverse_reverse, ← hpsCan]
        exact H.isSetoid_sDisc (H.groth_UTop.2.2.2.2.2.1 _ _ hWtop)
      · dsimp only [indFamilyX]
        rw [ite_eq_right hlev0, List.reverse_reverse, List.reverse_reverse, ← hpsCan,
          H.sEq_sDisc, H.mem_sep]
        have hIdem' : canonTele H M v ps.reverse (decl.types.getD j ⟨.anonymous, [], []⟩).indices
            (canonTele H M v ps.reverse (decl.types.getD j ⟨.anonymous, [], []⟩).indices
              (recIdxs.map (evalExpr H M v
                ((canonTele H M v (nrRev.drop (c.fields.length - m) ++
                  ps.reverse) recArgs xs1).reverse ++
                  nrRev.drop (c.fields.length - m) ++ ps.reverse)))) = _ := hIdem
        rw [hIdem']
        have htk1 : ((xs1.reverse ++ (fields.take m).reverse ++
          ps.reverse).take recArgs.length).reverse = xs1 := by
          rw [List.append_assoc]; exact htake1
        have htk2 : ((xs2.reverse ++ (fields.take m).reverse ++
          ps.reverse).take recArgs.length).reverse = xs2 := by
          rw [List.append_assoc]; exact htake2
        rw [htk1, htk2, ← hcan12]
        exact ⟨⟨hWmem, hval⟩, rfl⟩)
    (fun i hi xs1 xs2 hxs => by
      have h := hRecDomSelf i hi xs1 xs2 hxs
      simpa only [List.append_assoc] using h)
  rw [hPiIndEq, hLamEq, hnrM]
  refine ⟨hLam1.2.1, hLam1.2.2, ?_⟩
  rw [hTotPiEq]
  have hsubMem : H.mem (curriedLam H M v ((fields.take m).reverse ++ ps.reverse) recArgs fun ρ' =>
      let xs := canonTele H M v (nrRev.drop (c.fields.length - m) ++ ps.reverse) recArgs
        (ρ'.take recArgs.length).reverse
      child xs)
      (H.car (curriedPi H M v ((fields.take m).reverse ++ ps.reverse) recArgs fun _ =>
        H.sTotal W_tot)) := by
    apply curriedPi_mem_sub_sTotal hLam1.2.1 (hTotPiEq ▸ hFS_tot) _
      (hLam1.2.1.sEq_mem_left hLam1.2.2)
    intro xs hxsLen hBS y hy
    rw [evalExpr_apps_foldApps, evalExpr_const_indLvls H M_ind decl hlen] at hy hBS
    have hfindJ := findIndIdx_getElem hwfb.wf hjLt
    have hHeadJ : M_ind.val decl.types[j].name us =
        curriedLam H M v [] (decl.params ++ decl.types[j].indices) (fun fullRev =>
          indFamilyX H M decl j us (fullRev.drop decl.types[j].indices.length)
            (fullRev.take decl.types[j].indices.length)) := by
      dsimp only [M_ind, addIndTypesInterp]; rw [hfindJ]; dsimp only
      rw [List.getElem?_eq_getElem hjLt]
    rw [hHeadJ] at hy hBS
    have hlenA : ((VExpr.bvars decl.numParams (m + recArgs.length) ++ recIdxs).map
        (evalExpr H M_ind v (xs.reverse ++ ((fields.take m).reverse ++ ps.reverse)))).length =
        (decl.params ++ decl.types[j].indices).length := by
      rw [List.length_map, List.length_append, bvars_length, List.length_append]
      exact congrArg (decl.params.length + ·) hRecIdxsLen
    have hcomb := vTelescopeWFB_append hPwf (by simpa using hIwfJ)
    have hinv := isSetoid_foldApps_curriedLam_inv hlenA
      (fun k hk ys hys => (hcomb.sound hcl hM k hk .nil hys).2) hBS
    rw [hinv.2] at hy
    have hsub := indFamilyX_car_sub_total hy
    have htakeMLen : (fields.take m).length = m := by
      rw [List.length_take, hflen]; exact Nat.min_eq_left (Nat.le_of_lt hlt)
    have hbvsInd : (VExpr.bvars decl.numParams (m + recArgs.length)).map
        (evalExpr H M_ind v (xs.reverse ++ ((fields.take m).reverse ++ ps.reverse))) = ps := by
      rw [← List.append_assoc]
      have htl : (xs.reverse ++ (fields.take m).reverse).length = m + recArgs.length := by
        rw [List.length_append, List.length_reverse, List.length_reverse, hxsLen,
          htakeMLen, Nat.add_comm]
      have htotLen : (xs.reverse ++ (fields.take m).reverse ++ ps.reverse).length =
          (m + recArgs.length) + decl.numParams := by
        rw [List.length_append, htl, List.length_reverse, hps.length_left]; rfl
      rw [evalExpr_bvars H M_ind v _ decl.numParams (m + recArgs.length) (by omega),
        List.drop_left' htl,
        List.take_of_length_le (by rw [List.length_reverse, hps.length_left]; exact Nat.le_refl _),
        List.reverse_reverse]
    have hdropP : List.drop decl.types[j].indices.length
        (((VExpr.bvars decl.numParams (m + recArgs.length) ++ recIdxs).map
          (evalExpr H M_ind v (xs.reverse ++ ((fields.take m).reverse ++ ps.reverse)))).reverse ++
            []) =
        ps.reverse := by
      rw [List.append_nil, List.map_append, hbvsInd, List.reverse_append,
        List.drop_left' (by rw [List.length_reverse, List.length_map]; exact hRecIdxsLen)]
    rw [hdropP] at hsub
    dsimp only [totalFamilyXAt, W_tot] at hsub ⊢
    rw [ite_eq_right hlev0, List.reverse_reverse, ← hpsCan,
      SemHierarchy.sTotal, H.car_mkSetoid] at hsub
    rw [ite_eq_right hlev0]
    exact hsub
  exact curriedPi_sTotal_all_sEq_of_isSetoid (hTotPiEq ▸ hFS_tot) _ _ hsubMem
    (empty_mem_curriedPi_sTotal_of_isSetoid heWtot (hTotPiEq ▸ hFS_tot))

/-- Helper for `unpackFields_sound`: domain setoid congruence for `VExpr.foralls ts body`
when `ts` has no inductive occurrences. -/
private theorem semTyped_foralls_dom_noOcc {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {env : VEnv} {M : ConstInterp H} {decl : VInductDecl} {v : Nat → Nat}
    (ts : List VExpr) (body : VExpr) (ρ1 ρ1' ρ2 ρT : List H.Val) (T : H.Val)
    (hno : ∀ e ∈ ts, decl.hasIndOcc e = false)
    (hsem : SemTyped H (decl.addIndTypes env)
      (addIndTypesInterp H M decl (totalFamilyXAt H M decl)) v ρ1 ρ2 ρT
      (VExpr.foralls ts body) T) :
    ∀ (i : Nat) (hi : i < ts.length) (xs1 xs2 : List H.Val),
      TeleRel H M v ρ1 ρ1' (ts.take i) xs1 xs2 →
      evalExpr H M v (xs1.reverse ++ ρ1) ts[i] = evalExpr H M v (xs2.reverse ++ ρ2) ts[i] ∧
      H.IsSetoid (evalExpr H M v (xs1.reverse ++ ρ1) ts[i]) := by
  induction ts generalizing body ρ1 ρ1' ρ2 ρT T with
  | nil => intro i hi; cases hi
  | cons A rs ihs =>
    rcases hsem with ⟨hAeq, hAS, hB⟩
    intro i hi xs1 xs2 hxs
    have hAno := hno A List.mem_cons_self
    rw [evalExpr_addIndTypesInterp_noOcc v ρ1 hAno,
      evalExpr_addIndTypesInterp_noOcc v ρ2 hAno] at hAeq
    rw [evalExpr_addIndTypesInterp_noOcc v ρ1 hAno] at hAS
    cases i with
    | zero => cases hxs; exact ⟨hAeq, hAS⟩
    | succ k =>
      cases hxs with
      | cons _ _ hx12 htl =>
        obtain ⟨T_B, _, hTB⟩ := hB _ _ (by rwa [evalExpr_addIndTypesInterp_noOcc v ρ1 hAno])
        have h1 := ihs body _ _ _ _ T_B (fun e he => hno e (List.mem_cons_of_mem _ he))
          hTB k (Nat.lt_of_succ_lt_succ hi) _ _ htl
        simpa [List.reverse_cons, List.append_assoc] using h1

/-- Unified unpacking soundness theorem (`unpackFields_sound`) for BOTH `level = 0` and
`level ≥ 1`! Reconstructs a full `TeleRel` field list `fields` matching `nrRev` and `c.indices`! -/
theorem unpackFields_sound {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us.length = decl.uvars) (hok : okInd us)
    {d : Nat} (hd : d < decl.types.length)
    {ci : Nat} (hci : ci < decl.types[d].ctors.length)
    {ps nrRev : List H.Val}
    (hps : TeleRel H M (fun i => us.getD i 0) [] [] decl.params ps ps)
    (hpsCan : ps = canonTele H M (fun i => us.getD i 0) [] decl.params ps)
    (hnr : ValidNR H M decl (fun i => us.getD i 0) ps.reverse decl.types[d].ctors[ci] nrRev)
    (childFn : ∀ (t : Nat), t < (decl.recFieldsOf decl.types[d].ctors[ci]).length →
      List H.Val → H.Val)
    (hchOk : ∀ (t : Nat) (ht : t < (decl.recFieldsOf decl.types[d].ctors[ci]).length),
      let c := decl.types[d].ctors[ci]
      let entry := (decl.recFieldsOf c)[t]
      let prevRev := nrRev.drop (c.fields.length - entry.1)
      ∀ (xs : List H.Val), IsCanonTuple H M (fun i =>
        us.getD i 0) (prevRev ++ ps.reverse) entry.2.1 xs →
        let j := entry.2.2.1
        let itJ := decl.types.getD j ⟨.anonymous, [], []⟩
        let recIdxsCanon := canonTele H M (fun i => us.getD i 0) ps.reverse itJ.indices
          (entry.2.2.2.map (evalExpr H M (fun i =>
            us.getD i 0) (xs.reverse ++ prevRev ++ ps.reverse)))
        if decl.level.eval (fun i => us.getD i 0) = 0 then
          Nonempty (PropNode H M decl (fun i => us.getD i 0) ps.reverse j recIdxsCanon)
        else
          ValidNode H M decl (fun i => us.getD i 0) ps.reverse (childFn t ht xs) j recIdxsCanon) :
    let v := fun i => us.getD i 0
    let c := decl.types[d].ctors[ci]
    let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
    let fields := unpackFields H M decl v ps.reverse c nrRev childFn
    TeleRel H M_ind v ps.reverse ps.reverse c.fields fields fields ∧
    packNR H M decl v ps.reverse c fields = nrRev ∧
    canonTele H M v ps.reverse decl.types[d].indices
      (c.indices.map (evalExpr H M_ind v (fields.reverse ++ ps.reverse))) =
      canonTele H M v ps.reverse decl.types[d].indices
        (c.indices.map (evalExpr H M v (nrRev ++ ps.reverse))) := by
  intro v c M_ind fields
  let M_tot := addIndTypesInterp H M decl (totalFamilyXAt H M decl)
  let env1 := decl.addIndTypes env
  let bud1 := addIndTypesBudget bud decl okInd
  have hcl1 : env1.Closed := VInductDecl.closed_addIndTypes hcl hwfb.wf.synth_closed
  have hMtot : EnvModel H bud1 env1 M_tot := envModel_addIndTypes_totalAt hcl huses hM hwfb
  have hsub1 : DefEqSubtermOk H bud1 env1 M_tot := defEqSubtermOk_addIndTypes huses hwfb.wf hsub
  have hParamsNo : ∀ A ∈ decl.params, decl.hasIndOcc A = false :=
    decl_params_hasIndOcc_false huses hwfb.wf
  have hPwf := (hwfb.ok_valid us hlen hok).2.1
  have hcf := ((hwfb.ok_valid us hlen hok).2.2.2 decl.types[d] (List.getElem_mem hd)
    c (List.getElem_mem hci)).1
  have hnrCtx := validNR_to_ctxRel_totalAt hcl huses hM hwfb hlen hok hd hci hps hpsCan hnr
  let W_tot := if decl.level.eval v = 0 then H.singleton H.empty
    else H.insert H.empty (indW H M decl v ps.reverse)
  have heWtot : H.mem H.empty W_tot := by
    dsimp only [W_tot]; split
    · exact H.mem_singleton.mpr rfl
    · exact H.mem_insert.mpr (Or.inl rfl)
  have hflen : fields.length = c.fields.length :=
    unpackFields_length H M decl v ps.reverse c nrRev childFn
  -- Inductive invariant over prefix `k ≤ c.fields.length`!
  have hpref : ∀ (k : Nat), k ≤ c.fields.length →
      TeleRel H M_ind v ps.reverse ps.reverse (c.fields.take k) (fields.take k) (fields.take k) ∧
      CtxRel H M_tot v ((c.fields.take k).reverse ++ decl.params.reverse)
        ((fields.take k).reverse ++ ps.reverse) (nrRev.drop (c.fields.length - k) ++ ps.reverse) :=
          by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨.nil, ?_⟩
      rw [List.take_zero, List.reverse_nil, List.nil_append, Nat.sub_zero,
        List.drop_eq_nil_of_le (Nat.le_of_eq hnr.1), List.nil_append]
      have h0 := (teleRel_congr_M (M1 := M) (M2 := M_tot) (fun e he ρ =>
        (evalExpr_addIndTypesInterp_noOcc v ρ (hParamsNo e he)).symm) hps).toCtxRel .nil
      simpa [List.append_nil] using h0
    | succ m ih =>
      intro hm
      have hlt : m < c.fields.length := hm
      obtain ⟨hTeleM, hTotM⟩ := ih (Nat.le_of_lt hlt)
      obtain ⟨_, hBs, hFty⟩ := vCtorFieldsWFB_getElem hcf m hlt
      have hFsd := (hFty.sound hcl1 hMtot hTotM).2.2
      rw [evalExpr_sort_inBound H M_tot v _ _ hBs, H.sEq_USetoid] at hFsd
      have hFS_tot : H.IsSetoid (evalExpr H M_tot v ((fields.take m).reverse ++
        ps.reverse) c.fields[m]) :=
        H.isSetoid_of_mem_USetoid hFsd.1
      have hFtotEq : evalExpr H M_tot v ((fields.take m).reverse ++ ps.reverse) c.fields[m] =
          evalExpr H M_tot v (nrRev.drop (c.fields.length - m) ++ ps.reverse) c.fields[m] := hFsd.2
      have hfmVal : fields[m]'(by rw [hflen]; exact hlt) =
          let F := c.fields[m]
          if decl.hasIndOcc F then
            if decl.level.eval v = 0 then H.empty
            else
              match findRecFieldIdx decl c m with
              | some t =>
                if ht : t < (decl.recFieldsOf c).length then
                  let entry := (decl.recFieldsOf c)[t]
                  let prevRev := nrRev.drop (c.fields.length - entry.1)
                  curriedLam H M v (prevRev ++ ps.reverse) entry.2.1 fun ρ' =>
                    let xs := canonTele H M v (prevRev ++ ps.reverse) entry.2.1
                      (ρ'.take entry.2.1.length).reverse
                    childFn t ht xs
                else H.empty
              | none => H.empty
          else nrRev.getD (c.fields.length - 1 - m) H.empty := by
        simp only [fields, unpackFields, List.getElem_map, List.getElem_range]
        have hget : c.fields.getD m (.sort .zero) = c.fields[m] := by
          rw [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        rw [hget]; rfl
      -- Prove `fields[m]` is well-typed in `M_ind` AND `H.sEq` to `nrRev[F - 1 - m]` in `M_tot`!
      have hStep :
          H.IsSetoid (evalExpr H M_ind v ((fields.take m).reverse ++ ps.reverse) c.fields[m]) ∧
          H.sEq (evalExpr H M_ind v ((fields.take m).reverse ++ ps.reverse) c.fields[m])
            (fields[m]'(by rw [hflen]; exact hlt)) (fields[m]'(by rw [hflen]; exact hlt)) ∧
          H.sEq (evalExpr H M_tot v ((fields.take m).reverse ++ ps.reverse) c.fields[m])
            (fields[m]'(by rw [hflen]; exact hlt)) (nrRev.getD (c.fields.length - 1 - m) H.empty) :=
              by
        have hnrM := hnr.2 m hlt
        dsimp only at hnrM
        by_cases hocc : decl.hasIndOcc c.fields[m] = true
        · rw [ite_eq_left hocc] at hnrM
          -- Extract `parseRecField m c.fields[m] = some (recArgs, j, recIdxs)` from
          -- `VCtorFieldsWFB`!
          have hposM : decl.IsPosField m c.fields[m] := by
            suffices ∀ {fi0 : Nat} {Γ0 fs0 : List VExpr} {ss0 : List VLevel},
                VCtorFieldsWFB InBound bud1 decl env1 v fi0 Γ0 fs0 ss0 →
                ∀ (k : Nat) (hk : k < fs0.length), decl.IsPosField (fi0 + k) fs0[k] by
              simpa using this hcf m hlt
            intro fi0 Γ0 fs0 ss0 h0
            induction h0 with
            | nil => intro k hk; cases hk
            | cons _ _ _ _ hp _ ih0 =>
              intro k hk
              cases k with
              | zero => simpa using hp
              | succ r => simpa [Nat.add_assoc,
                  Nat.add_comm 1] using ih0 r (Nat.lt_of_succ_lt_succ hk)
          rcases hposM with hno | hsome
          · rw [hno] at hocc; cases hocc
          · cases hp : decl.parseRecField m c.fields[m] with
            | none => rw [hp] at hsome; cases hsome
            | some res =>
              rcases res with ⟨recArgs, j, recIdxs⟩
              obtain ⟨hjLt, hRecArgsNo, hFeq, hRecIdxsLen, hRecIdxsNo⟩ := parseRecField_spec hp
              obtain ⟨t, ht, hfindT, hentryEq⟩ :=
                findRecFieldIdx_spec decl c m hlt recArgs j recIdxs hocc hp
              have hsem := (hFty.semTyped hcl1 hMtot hsub1 hTotM).1
              rw [evalExpr_sort_inBound H M_tot v _ _ hBs, hFeq] at hsem
              -- Helper: for any `xs1, xs2` in `recArgs` over `(fields.take m).reverse ++
              -- ps.reverse`,
              -- evaluate the target `I_j params recIdxs` and relate `xs1, xs2` to `xsCanon`!
              have hPwf1 := vTelescopeWFB_addIndTypes (okInd := okInd) hwfb.wf hPwf
              have hIwfJ := (hwfb.ok_valid us hlen hok).2.2.1 decl.types[j] (List.getElem_mem hjLt)
              have hJwf_comb : VTelescopeWFB InBound bud1 env1 decl.uvars v []
                  (decl.params ++ decl.types[j].indices) :=
                vTelescopeWFB_append hPwf1
                  (by have h := vTelescopeWFB_addIndTypes (okInd := okInd) hwfb.wf hIwfJ
                      rwa [List.append_nil])
              have hLookupJ : env1.constants decl.types[j].name =
                  some ⟨decl.uvars, decl.indTypeExpr decl.types[j]⟩ :=
                addIndTypes_lookup_getElem hwfb.wf hjLt
              have hlevB : InBound (decl.level.eval v) := (hwfb.ok_valid us hlen hok).1
              have hIndTyEq : ∀ ρ,
                evalExpr H M_tot v ρ ((decl.indTypeExpr decl.types[j]).instL decl.indLvls) =
                  curriedPi H M_tot v [] (decl.params ++ decl.types[j].indices)
                    (fun _ => H.USetoid (decl.level.eval v) hlevB) := fun ρ => by
                have hwfInd := hcl1.1 _ _ hLookupJ
                have hcl0 := evalExpr_closedN H M_tot v (ρ := []) (ρ' := ρ)
                  (VExpr.closedN_instL (ls := decl.indLvls) hwfInd.2)
                simp only [List.nil_append] at hcl0
                rw [hcl0, evalExpr_instL]
                have hlId : evalExpr H M_tot (fun i => (decl.indLvls.getD i .zero).eval v) []
                    (decl.indTypeExpr decl.types[j]) =
                      evalExpr H M_tot v [] (decl.indTypeExpr decl.types[j]) :=
                  evalExpr_levelWF H M_tot hwfInd.1 (fun i hi => by
                    simp only [VInductDecl.indLvls, VLevel.params, List.getD, List.getElem?_map,
                      List.getElem?_range hi, Option.map_some, Option.getD_some, VLevel.eval]) []
                rw [hlId]; unfold VInductDecl.indTypeExpr; rw [evalExpr_foralls]
                suffices ∀ (ts : List VExpr) (ρ0 : List H.Val),
                    curriedPi H M_tot v ρ0 ts (fun ρ' => evalExpr H M_tot v ρ' (.sort decl.level)) =
                    curriedPi H M_tot v ρ0 ts (fun _ => H.USetoid (decl.level.eval v) hlevB) from
                  this (decl.params ++ decl.types[j].indices) []
                intro ts; induction ts with
                | nil => intro ρ0; exact evalExpr_sort_inBound H M_tot v ρ0 decl.level hlevB
                | cons _ _ ih0 =>
                  intro ρ0; simp only [curriedPi]; congr 1; funext x
                  exact ih0 (x :: ρ0)
              have hcurS : H.IsSetoid (curriedPi H M_tot v [] (decl.params ++ decl.types[j].indices)
                  (fun _ => H.USetoid (decl.level.eval v) hlevB)) := by
                have hmemJ : decl.indNames.contains decl.types[j].name = true :=
                  List.contains_iff_mem.mpr (List.mem_map.mpr ⟨decl.types[j], List.getElem_mem hjLt,
                    rfl⟩)
                have hokJ : bud1.okConst decl.types[j].name us := by
                  dsimp only [bud1, addIndTypesBudget]; rw [ite_eq_left hmemJ]; exact hok
                obtain ⟨hS, _⟩ := hMtot.consts_ok decl.types[j].name _ us hLookupJ hlen hokJ
                have h0 := hIndTyEq []
                rw [evalExpr_instL] at h0
                have hlId : evalExpr H M_tot (fun i => (decl.indLvls.getD i .zero).eval v) []
                    (decl.indTypeExpr decl.types[j]) =
                      evalExpr H M_tot v [] (decl.indTypeExpr decl.types[j]) :=
                  evalExpr_levelWF H M_tot (hcl1.1 _ _ hLookupJ).1 (fun i hi => by
                    simp only [VInductDecl.indLvls, VLevel.params, List.getD, List.getElem?_map,
                      List.getElem?_range hi, Option.map_some, Option.getD_some, VLevel.eval]) []
                rw [hlId] at h0; rwa [← h0]
              have hRecDom : ∀ (i : Nat) (hi : i < recArgs.length) (xs1 xs2 : List H.Val),
                  TeleRel H M v ((fields.take m).reverse ++ ps.reverse)
                    ((fields.take m).reverse ++ ps.reverse) (recArgs.take i) xs1 xs2 →
                  evalExpr H M v (xs1.reverse ++ (fields.take m).reverse ++ ps.reverse) recArgs[i] =
                    evalExpr H M v (xs2.reverse ++ nrRev.drop (c.fields.length - m) ++
                      ps.reverse) recArgs[i] ∧
                  H.IsSetoid (evalExpr H M v (xs1.reverse ++ (fields.take m).reverse ++
                    ps.reverse) recArgs[i]) := by
                intro i hi xs1 xs2 hxs
                have h := semTyped_foralls_dom_noOcc recArgs _ _ _ _ _ _ hRecArgsNo hsem
                  i hi xs1 xs2 hxs
                simpa only [List.append_assoc] using h
              have hRecDomSelf : ∀ (i : Nat) (hi : i < recArgs.length) (xs1 xs2 : List H.Val),
                  TeleRel H M v ((fields.take m).reverse ++ ps.reverse)
                    ((fields.take m).reverse ++ ps.reverse) (recArgs.take i) xs1 xs2 →
                  evalExpr H M v (xs1.reverse ++ (fields.take m).reverse ++ ps.reverse) recArgs[i] =
                    evalExpr H M v (xs2.reverse ++ (fields.take m).reverse ++
                      ps.reverse) recArgs[i] ∧
                  H.IsSetoid (evalExpr H M v (xs1.reverse ++ (fields.take m).reverse ++
                    ps.reverse) recArgs[i]) := by
                intro i hi xs1 xs2 hxs
                have h1 := hRecDom i hi xs1 xs2 hxs
                have h2 := hRecDom i hi xs2 xs2 hxs.symm.refl_left
                exact ⟨h1.1.trans h2.1.symm, h1.2⟩
              have hRecDomPrev : ∀ (i : Nat) (hi : i < recArgs.length) (xs1 xs2 : List H.Val),
                  TeleRel H M v (nrRev.drop (c.fields.length - m) ++ ps.reverse)
                    (nrRev.drop (c.fields.length - m) ++ ps.reverse) (recArgs.take i) xs1 xs2 →
                  evalExpr H M v (xs1.reverse ++ nrRev.drop (c.fields.length - m) ++
                    ps.reverse) recArgs[i] =
                    evalExpr H M v (xs2.reverse ++ nrRev.drop (c.fields.length - m) ++
                      ps.reverse) recArgs[i] ∧
                  H.IsSetoid (evalExpr H M v (xs1.reverse ++ nrRev.drop (c.fields.length - m) ++
                    ps.reverse) recArgs[i]) := by
                have hsemSym := semTyped_symm hsem
                intro i hi xs1 xs2 hxs
                have h1 := semTyped_foralls_dom_noOcc recArgs _ _ _ _ _ _ hRecArgsNo hsemSym
                  i hi xs1 xs2 hxs
                have h2 := semTyped_foralls_dom_noOcc recArgs _ _ _ _ _ _ hRecArgsNo hsemSym
                  i hi xs2 xs2 hxs.symm.refl_left
                exact ⟨by simpa only [List.append_assoc] using h1.1.trans h2.1.symm,
                  by simpa only [List.append_assoc] using h1.2⟩
              have hRecRet := unpackFields_rec_ret hcl huses hM hwfb hlen hlt hflen hnr.1 hjLt
                hRecArgsNo hRecIdxsLen hRecIdxsNo hps hBs hcl1 hMtot hJwf_comb hIwfJ hLookupJ hlevB
                hIndTyEq hcurS hsem hRecDom hRecDomPrev
              -- Now prove `hStep` in BOTH `level = 0` and `level ≥ 1`!
              have hPiIndEq : evalExpr H M_ind v ((fields.take m).reverse ++
                ps.reverse) c.fields[m] =
                  curriedPi H M v ((fields.take m).reverse ++ ps.reverse) recArgs (fun ρ' =>
                    evalExpr H M_ind v ρ' (VExpr.apps (.const decl.types[j].name decl.indLvls)
                      (VExpr.bvars decl.numParams (m + recArgs.length) ++ recIdxs))) := by
                rw [hFeq, evalExpr_foralls]
                suffices ∀ {ts : List VExpr} {ρ0 : List H.Val} {B : List H.Val → H.Val},
                    (∀ e ∈ ts, decl.hasIndOcc e = false) →
                    curriedPi H M_ind v ρ0 ts B = curriedPi H M v ρ0 ts B from this hRecArgsNo
                intro ts; induction ts with
                | nil => intro _ _ _; rfl
                | cons A rs ihs =>
                  intro ρ0 B hno; simp only [curriedPi]
                  rw [evalExpr_addIndTypesInterp_noOcc v ρ0 (hno A List.mem_cons_self)]
                  congr 1; funext x; exact ihs (fun e he => hno e (List.mem_cons_of_mem _ he))
              have hTotPiEq : evalExpr H M_tot v ((fields.take m).reverse ++
                ps.reverse) c.fields[m] =
                  curriedPi H M v ((fields.take m).reverse ++ ps.reverse) recArgs (fun _ =>
                    H.sTotal W_tot) := by
                have htakeMLen : (fields.take m).length = m := by
                  rw [List.length_take, hflen]; exact Nat.min_eq_left (Nat.le_of_lt hlt)
                have h1 := evalExpr_recField_totalAt hcl hM hwfb hlen hok hps hp
                  (pre := (fields.take m).reverse) (by rw [List.length_reverse]; exact htakeMLen)
                    hFS_tot
                dsimp only at h1; rw [← hpsCan] at h1; exact h1
              by_cases hlev0 : decl.level.eval v = 0
              · have hfm0 : fields[m]'(by rw [hflen]; exact hlt) = H.empty := by
                  rw [hfmVal, ite_eq_left hocc, ite_eq_left hlev0]
                have hLam0 := curriedLam_sEq_curriedPi (H := H) (M := M) (v := v)
                  (ρ1 := (fields.take m).reverse ++ ps.reverse)
                  (ρ2 := (fields.take m).reverse ++ ps.reverse)
                  (tele := recArgs)
                  (ty := fun ρ' => evalExpr H M_ind v ρ'
                    (VExpr.apps (.const decl.types[j].name decl.indLvls)
                      (VExpr.bvars decl.numParams (m + recArgs.length) ++ recIdxs)))
                  (body1 := fun _ => H.empty) (body2 := fun _ => H.empty)
                  (fun xs1 xs2 hxs => by
                    obtain ⟨hcan1, hcan12, hIdem, hev1⟩ := hRecRet xs1 xs2 hxs
                    obtain ⟨_, _, _, hev2⟩ := hRecRet xs2 xs2 hxs.symm.refl_left
                    have hentry1 : (decl.recFieldsOf c)[t].1 = m := congrArg Prod.fst hentryEq
                    have hentry21 : (decl.recFieldsOf c)[t].2.1 = recArgs := congrArg (fun e =>
                      e.2.1) hentryEq
                    have hentry221 : (decl.recFieldsOf c)[t].2.2.1 = j := congrArg (fun e =>
                      e.2.2.1) hentryEq
                    have hentry222 : (decl.recFieldsOf c)[t].2.2.2 = recIdxs := congrArg (fun e =>
                      e.2.2.2) hentryEq
                    have hcan1' : IsCanonTuple H M (fun i => us.getD i 0)
                        (nrRev.drop (c.fields.length - (decl.recFieldsOf c)[t].1) ++ ps.reverse)
                        (decl.recFieldsOf c)[t].2.1
                        (canonTele H M v (nrRev.drop (c.fields.length - m) ++
                          ps.reverse) recArgs xs1) := by
                      rw [hentry1, hentry21]; exact hcan1
                    have hch := hchOk t ht _ hcan1'
                    dsimp only at hch
                    have hlev0' : decl.level.eval (fun i => us.getD i 0) = 0 := hlev0
                    rw [ite_eq_left hlev0'] at hch
                    have hpn : Nonempty (PropNode H M decl v ps.reverse j
                        (canonTele H M v ps.reverse (decl.types.getD j ⟨.anonymous, [], []⟩).indices
                          (recIdxs.map (evalExpr H M v
                            ((canonTele H M v (nrRev.drop (c.fields.length - m) ++
                              ps.reverse) recArgs xs1).reverse ++
                              nrRev.drop (c.fields.length - m) ++ ps.reverse))))) := by
                      change Nonempty (PropNode H M decl v ps.reverse (decl.recFieldsOf c)[t].2.2.1
                        (canonTele H M v ps.reverse
                          (decl.types.getD (decl.recFieldsOf c)[t].2.2.1 ⟨.anonymous, [],
                            []⟩).indices
                          ((decl.recFieldsOf c)[t].2.2.2.map (evalExpr H M v
                            ((canonTele H M v (nrRev.drop (c.fields.length - m) ++
                              ps.reverse) recArgs xs1).reverse ++
                              nrRev.drop (c.fields.length - (decl.recFieldsOf c)[t].1) ++
                                ps.reverse))))) at hch
                      rwa [hentry1, hentry221, hentry222] at hch
                    have hindTrue : indFamilyX H M decl j us ps.reverse
                        (canonTele H M v ps.reverse (decl.types.getD j ⟨.anonymous, [], []⟩).indices
                          (recIdxs.map (evalExpr H M v
                            ((canonTele H M v (nrRev.drop (c.fields.length - m) ++
                              ps.reverse) recArgs xs1).reverse ++
                              nrRev.drop (c.fields.length - m) ++ ps.reverse)))).reverse =
                                H.propTrue := by
                      dsimp only [indFamilyX]
                      rw [ite_eq_left hlev0', List.reverse_reverse, List.reverse_reverse, ← hpsCan]
                      have hIdem' : canonTele H M v ps.reverse (decl.types.getD j ⟨.anonymous, [],
                        []⟩).indices
                          (canonTele H M v ps.reverse (decl.types.getD j ⟨.anonymous, [],
                            []⟩).indices
                            (recIdxs.map (evalExpr H M v
                              ((canonTele H M v (nrRev.drop (c.fields.length - m) ++
                                ps.reverse) recArgs xs1).reverse ++
                                nrRev.drop (c.fields.length - m) ++ ps.reverse)))) = _ := hIdem
                      rw [hIdem']; exact propOfPred_pos H hpn
                    rw [← List.append_assoc, ← List.append_assoc, hev1, hev2, ← hcan12, hindTrue]
                    exact ⟨rfl, H.isSetoid_propTrue,
                      H.isSetoid_propTrue.sEq_refl (by
                        rw [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid,
                          H.mem_singleton])⟩)
                  (fun i hi xs1 xs2 hxs => by
                    have h := hRecDomSelf i hi xs1 xs2 hxs
                    simpa only [List.append_assoc] using h)
                rw [hPiIndEq, hfm0, hnrM]
                refine ⟨hLam0.2.1, ?_, ?_⟩
                · rw [← curriedLam_const_empty H M v ((fields.take m).reverse ++
                    ps.reverse) recArgs]
                  exact hLam0.2.2
                · rw [hTotPiEq]
                  exact curriedPi_sTotal_all_sEq_of_isSetoid (hTotPiEq ▸ hFS_tot) _ _
                    (empty_mem_curriedPi_sTotal_of_isSetoid heWtot (hTotPiEq ▸ hFS_tot))
                    (empty_mem_curriedPi_sTotal_of_isSetoid heWtot (hTotPiEq ▸ hFS_tot))
              · obtain ⟨lev, hlevEq⟩ := Nat.exists_eq_succ_of_ne_zero hlev0
                have hfm1 : fields[m]'(by rw [hflen]; exact hlt) =
                    curriedLam H M v (nrRev.drop (c.fields.length - m) ++
                      ps.reverse) recArgs fun ρ' =>
                      let xs := canonTele H M v (nrRev.drop (c.fields.length - m) ++
                        ps.reverse) recArgs
                        (ρ'.take recArgs.length).reverse
                      childFn t ht xs := by
                  rw [hfmVal, ite_eq_left hocc, ite_eq_right hlev0, hfindT]
                  dsimp only; rw [dite_eq_left ht]; simp only [hentryEq]
                have hchT : ∀ xs, IsCanonTuple H M v (nrRev.drop (c.fields.length - m) ++
                  ps.reverse)
                    recArgs xs → ValidNode H M decl v ps.reverse (childFn t ht xs) j
                      (canonTele H M v ps.reverse (decl.types.getD j ⟨.anonymous, [], []⟩).indices
                        (recIdxs.map (evalExpr H M v
                          (xs.reverse ++ nrRev.drop (c.fields.length - m) ++ ps.reverse)))) := by
                  intro xs hcan
                  have hentry1 : (decl.recFieldsOf c)[t].1 = m := congrArg Prod.fst hentryEq
                  have hentry21 : (decl.recFieldsOf c)[t].2.1 = recArgs := congrArg (fun e =>
                    e.2.1) hentryEq
                  have hentry221 : (decl.recFieldsOf c)[t].2.2.1 = j := congrArg (fun e =>
                    e.2.2.1) hentryEq
                  have hentry222 : (decl.recFieldsOf c)[t].2.2.2 = recIdxs := congrArg (fun e =>
                    e.2.2.2) hentryEq
                  have hch := hchOk t ht xs (by rw [hentry1, hentry21]; exact hcan)
                  dsimp only at hch; rw [ite_eq_right hlev0] at hch
                  rwa [hentry1, hentry221, hentry222] at hch
                exact unpackFields_rec_pos hcl huses hM hwfb hlen hok hd hci hlt hflen hlev0 hlevEq
                  hjLt hRecIdxsLen hps hpsCan hPwf hIwfJ hnrM (childFn t ht) hchT hfm1
                  hFS_tot heWtot hRecDom hRecDomSelf hRecRet hPiIndEq hTotPiEq
        · have hno : decl.hasIndOcc c.fields[m] = false := by
            cases h0 : decl.hasIndOcc c.fields[m] with | false => rfl | true =>
              exact False.elim (hocc h0)
          rw [ite_eq_right (by rw [hno]; decide)] at hnrM
          have hfmNo : fields[m]'(by rw [hflen]; exact hlt) = nrRev.getD (c.fields.length - 1 -
            m) H.empty := by
            rw [hfmVal, ite_eq_right (by rw [hno]; decide)]
          have hEqM : evalExpr H M_ind v ((fields.take m).reverse ++ ps.reverse) c.fields[m] =
              evalExpr H M v (nrRev.drop (c.fields.length - m) ++ ps.reverse) c.fields[m] := by
            rw [evalExpr_addIndTypesInterp_noOcc v _ hno]
            have h := hFtotEq
            rw [evalExpr_addIndTypesInterp_noOcc v _ hno,
              evalExpr_addIndTypesInterp_noOcc v _ hno] at h
            exact h
          have hST : H.IsSetoid (evalExpr H M v (nrRev.drop (c.fields.length - m) ++
            ps.reverse) c.fields[m]) := by
            have h := hFS_tot
            rw [hFtotEq, evalExpr_addIndTypesInterp_noOcc v _ hno] at h
            exact h
          rw [hfmNo, hEqM]
          refine ⟨hST, hST.sEq_refl hnrM.1, ?_⟩
          rw [hFtotEq, evalExpr_addIndTypesInterp_noOcc v _ hno]
          exact hST.sEq_refl hnrM.1
      -- Advance `hpref` from `m` to `m + 1`!
      have hnrLen : nrRev.length = c.fields.length := hnr.1
      have hposNR : c.fields.length - (m + 1) < nrRev.length := by omega
      have hdropNR : nrRev.drop (c.fields.length - (m + 1)) =
          nrRev.getD (c.fields.length - 1 - m) H.empty :: nrRev.drop (c.fields.length - m) := by
        have h1 := List.drop_eq_getElem_cons hposNR
        have h2 : c.fields.length - (m + 1) + 1 = c.fields.length - m := by omega
        have h3 : c.fields.length - 1 - m = c.fields.length - (m + 1) := by omega
        rw [h2] at h1; rw [h3, List.getD, List.getElem?_eq_getElem hposNR, Option.getD_some];
          exact h1
      refine ⟨?_, ?_⟩
      · rw [List.take_succ_eq_append_getElem hlt,
          List.take_succ_eq_append_getElem (by rw [hflen]; exact hlt)]
        exact hTeleM.append (.cons rfl hStep.1 hStep.2.1 .nil)
      · rw [List.take_succ_eq_append_getElem hlt,
          List.take_succ_eq_append_getElem (by rw [hflen]; exact hlt),
          List.reverse_append, List.reverse_append, List.reverse_singleton, List.reverse_singleton,
          List.singleton_append, List.singleton_append, List.cons_append, List.cons_append,
          hdropNR, List.cons_append]
        exact .cons hTotM hFtotEq hFS_tot hStep.2.2
  obtain ⟨hTeleFull, hTotFull⟩ := hpref c.fields.length (Nat.le_refl _)
  rw [List.take_length, List.take_of_length_le (Nat.le_of_eq hflen)] at hTeleFull
  have hpackNR : packNR H M decl v ps.reverse c fields = nrRev :=
    packNR_unpackFields hnr childFn
  have hPack := ctor_pack_sound hcl huses hM hsub hwfb hlen hok hd hci hps hTeleFull
  refine ⟨hTeleFull, hpackNR, ?_⟩
  have h1 := hPack.2.2.1
  rw [← hpsCan, hpackNR] at h1
  exact h1

end

end LeanQbe.T.Examples.LeanKernel.Spec.Model
