/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.ModelIndRecEval

/-!
# Recursor Telescope Semantics, Structural Recursion Soundness, & `addInductInterp`
(`Spec/ModelIndRecSound`)

Proves (`0` `sorry`, `<= std3`):
1. `addCtorsInterp_not_ctor`: `addCtorsInterp` agrees with `M_ind` on all non-constructors.
2. `evalExpr_motiveBase`, `evalExpr_ihBase`, `evalExpr_minorBase`, `recTele_sound`:
   semantic evaluation and setoid well-formedness of the recursor telescope
   `paramsRec ++ motiveTele ++ minorTele ++ shiftedIdxs ++ [majorTy]`.
3. `recValidNode_unfold`, `recValidNode_sEq`, `recPropNode_sEq`, `propNode_smallElim_true`:
   structural recursion soundness across `level ≥ 1`, `level = 0 ∧ largeElim`, and
   `level = 0 ∧ !largeElim`.
4. `addInductInterp`, `addInductBudget`, and `rec_typing_ok`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.Model

open LeanQbe.T.Examples.LeanKernel.Spec

public section

/-! ## 1. `addCtorsInterp` Preservation & Recursor Valuation Helpers -/

theorem addCtorsInterp_not_ctor {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M M_ind : ConstInterp H} {decl : VInductDecl} {nm : VName} {us : List Nat}
    (hnot : nm ∉ decl.types.flatMap fun it => it.ctors.map VInductCtor.name) :
    (addCtorsInterp H M M_ind decl).val nm us = M_ind.val nm us := by
  have hnone : ∀ (d0 : Nat) (ts : List VInductType),
      nm ∉ ts.flatMap (fun it => it.ctors.map VInductCtor.name) →
      addCtorsInterp.goT nm d0 ts = none := by
    intro d0 ts
    induction ts generalizing d0 with
    | nil => intro _; unfold addCtorsInterp.goT; rfl
    | cons it rest ih =>
      intro hnm
      simp only [List.flatMap_cons, List.mem_append, not_or] at hnm
      have hskip : ∀ (ci0 : Nat) (cs : List VInductCtor),
          nm ∉ cs.map VInductCtor.name →
          addCtorsInterp.goT.goC nm d0 rest ci0 cs = addCtorsInterp.goT nm (d0 + 1) rest := by
        intro ci0 cs
        induction cs generalizing ci0 with
        | nil => intro _; unfold addCtorsInterp.goT.goC; rfl
        | cons c0 rs ihs =>
          intro hcs
          simp only [List.map_cons, List.mem_cons, not_or] at hcs
          simp only [addCtorsInterp.goT.goC, beq_eq_false_iff_ne.mpr (Ne.symm hcs.1),
            Bool.false_eq_true, ↓reduceIte]
          exact ihs (ci0 + 1) hcs.2
      simp only [addCtorsInterp.goT]
      rw [hskip 0 it.ctors hnm.1]
      exact ih (d0 + 1) hnm.2
  dsimp only [addCtorsInterp]
  rw [hnone 0 decl.types hnot]

/-- Evaluation of any `decl.addIndTypes`-only expression agrees between `M_ctors` and `M_ind`. -/
theorem evalExpr_addCtorsInterp_indOnly {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {env : VEnv} {M M_ind : ConstInterp H} {decl : VInductDecl}
    (hwf : decl.WF env) (v : Nat → Nat) (ρ : List H.Val) {e : VExpr}
    (hno : e.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false) :
    evalExpr H (addCtorsInterp H M M_ind decl) v ρ e = evalExpr H M_ind v ρ e := by
  apply evalExpr_hasConst_false H v hno
  intro c us hc
  have hsome : ((decl.addIndTypes env).constants c).isSome = true := by
    cases h0 : (decl.addIndTypes env).constants c <;> simp_all
  apply addCtorsInterp_not_ctor
  intro hmem
  have hnd := hwf.names_nodup
  simp only [VInductDecl.allDeclaredNames, List.nodup_append] at hnd
  have hnotInd : decl.indNames.contains c = false := by
    cases h0 : decl.indNames.contains c with
    | false => rfl
    | true =>
      have hm1 : c ∈ decl.types.map VInductType.name := List.contains_iff_mem.mp h0
      exact False.elim (hnd.1.2.2 c hm1 c hmem rfl)
  rw [addIndTypes_lookup_none_of_not_ind hnotInd] at hsome
  have hall : c ∈ decl.allDeclaredNames := by
    simp only [VInductDecl.allDeclaredNames, List.mem_append]
    exact Or.inl (Or.inr hmem)
  rw [hwf.names_fresh c hall] at hsome
  cases hsome

/-- For `us_rec` of length `decl.recUvars`, define the underlying inductive universe list
`usIndOfRec`. -/
@[expose] def usIndOfRec (decl : VInductDecl) (us_rec : List Nat) : List Nat :=
  if decl.largeElim then us_rec.drop 1 else us_rec

@[expose] def elimUnivOfRec (decl : VInductDecl) (us_rec : List Nat) : Nat :=
  if decl.largeElim then us_rec.getD 0 0 else 0

theorem usIndOfRec_length (decl : VInductDecl) {us_rec : List Nat}
    (hlen : us_rec.length = decl.recUvars) :
    (usIndOfRec decl us_rec).length = decl.uvars := by
  unfold usIndOfRec
  unfold VInductDecl.recUvars at hlen
  cases hle : decl.largeElim <;> simp [hle] at hlen ⊢ <;> omega

theorem elimLevel_eval_eq (decl : VInductDecl) (us_rec : List Nat) :
    decl.elimLevel.eval (fun i => us_rec.getD i 0) = elimUnivOfRec decl us_rec := by
  unfold VInductDecl.elimLevel elimUnivOfRec
  cases decl.largeElim <;> rfl

theorem evalExpr_shiftRec_eq {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {decl : VInductDecl} {us_rec : List Nat}
    (hlen : us_rec.length = decl.recUvars) {e : VExpr} (hlwf : e.LevelWF decl.uvars)
    (ρ : List H.Val) :
    evalExpr H M (fun i => us_rec.getD i 0) ρ (decl.shiftRec e) =
      evalExpr H M (fun i => (usIndOfRec decl us_rec).getD i 0) ρ e := by
  have hvEq : ∀ i, i < decl.uvars →
      vIndOfRec decl (fun k => us_rec.getD k 0) i = (usIndOfRec decl us_rec).getD i 0 := by
    intro i hi
    unfold vIndOfRec usIndOfRec
    by_cases hle : decl.largeElim = true
    · rw [ite_eq_left hle, ite_eq_left hle]
      have hlen1 : us_rec.length = decl.uvars + 1 := by
        unfold VInductDecl.recUvars at hlen; rwa [ite_eq_left hle] at hlen
      have hi1 : i + 1 < us_rec.length := by omega
      have hi2 : i < (us_rec.drop 1).length := by simp [hlen1]; omega
      simp only [List.getD, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
        List.getElem_drop, Option.getD_some, Nat.add_comm 1]
    · rw [ite_eq_right hle, ite_eq_right hle]
  rw [evalExpr_shiftRec H M decl (fun k => us_rec.getD k 0) ρ hlwf]
  exact evalExpr_levelWF H M hlwf hvEq ρ

theorem evalExpr_const_indLvlsInRec {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {decl : VInductDecl} {us_rec : List Nat}
    (hlen : us_rec.length = decl.recUvars) (ρ : List H.Val) (nm : VName) :
    evalExpr H M (fun i => us_rec.getD i 0) ρ (.const nm decl.indLvlsInRec) =
      M.val nm (usIndOfRec decl us_rec) := by
  simp only [evalExpr]
  congr 1
  rw [map_eval_indLvlsInRec decl (fun i => us_rec.getD i 0)]
  apply List.ext_getElem (by simp [usIndOfRec_length decl hlen])
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_range]
  unfold vIndOfRec usIndOfRec
  by_cases hle : decl.largeElim = true
  · rw [ite_eq_left hle]
    have hlen1 : us_rec.length = decl.uvars + 1 := by
      unfold VInductDecl.recUvars at hlen; rwa [ite_eq_left hle] at hlen
    have hi3 : i + 1 < us_rec.length := by
      have : i < decl.uvars := by
        rw [usIndOfRec, ite_eq_left hle] at hi2; simp [hlen1] at hi2; omega
      omega
    have hdrop : (if decl.largeElim = true then us_rec.drop 1 else us_rec)[i]'hi2 = us_rec[i +
      1]'hi3 := by
      simp only [ite_eq_left hle, List.getElem_drop, Nat.add_comm 1]
    rw [hdrop]
    simp only [List.getD, List.getElem?_eq_getElem hi3, Option.getD_some]
  · rw [ite_eq_right hle]
    have hi3 : i < us_rec.length := by
      have : us_rec.length = decl.uvars := by
        unfold VInductDecl.recUvars at hlen; rwa [ite_eq_right hle] at hlen
      rw [usIndOfRec, ite_eq_right hle] at hi2; exact hi2
    have hnodrop : (if decl.largeElim = true then us_rec.drop 1 else us_rec)[i]'hi2 =
      us_rec[i]'hi3 := by
      simp only [ite_eq_right hle]
    rw [hnodrop]
    simp only [List.getD, List.getElem?_eq_getElem hi3, Option.getD_some]

/-- Helper: `evalExpr` of `VExpr.map decl.shiftRec` on a telescope preserves `TeleRel`. -/
theorem teleRel_shiftRec {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {decl : VInductDecl} {us_rec : List Nat}
    (hlen : us_rec.length = decl.recUvars) :
    ∀ {ρ1 ρ2 : List H.Val} {tele : List VExpr} {xs1 xs2 : List H.Val},
      (∀ e ∈ tele, e.LevelWF decl.uvars) →
      (TeleRel H M (fun i => us_rec.getD i 0) ρ1 ρ2 (tele.map decl.shiftRec) xs1 xs2 ↔
       TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0) ρ1 ρ2 tele xs1 xs2) := by
  intro ρ1 ρ2 tele
  induction tele generalizing ρ1 ρ2 with
  | nil =>
    intro xs1 xs2 _
    constructor <;> (intro h; cases h; exact .nil)
  | cons A rest ih =>
    intro xs1 xs2 hlwf
    have hAlwf := hlwf A List.mem_cons_self
    have hRlwf := fun e he => hlwf e (List.mem_cons_of_mem _ he)
    simp only [List.map_cons]
    constructor
    · intro h
      cases h with
      | cons hA hS hx htl =>
        rw [evalExpr_shiftRec_eq hlen hAlwf, evalExpr_shiftRec_eq hlen hAlwf] at hA
        rw [evalExpr_shiftRec_eq hlen hAlwf] at hS hx
        exact .cons hA hS hx ((ih hRlwf).mp htl)
    · intro h
      cases h with
      | cons hA hS hx htl =>
        refine .cons ?_ ?_ ?_ ((ih hRlwf).mpr htl)
        · rw [evalExpr_shiftRec_eq hlen hAlwf, evalExpr_shiftRec_eq hlen hAlwf]; exact hA
        · rw [evalExpr_shiftRec_eq hlen hAlwf]; exact hS
        · rw [evalExpr_shiftRec_eq hlen hAlwf]; exact hx

/-- Generalized `mapIdx`-liftN `TeleRel` equivalence with distinct `ρ1a, ρ2a` / `ρ1mid, ρ2mid` /
`ρ1b, ρ2b`. -/
theorem teleRel_mapIdx_liftN_iff {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {tele : List VExpr} {ρ1a ρ1mid ρ1b ρ2a ρ2mid ρ2b : List H.Val} {xs1 xs2 : List H.Val},
      ρ1a.length = ρ2a.length → ρ1mid.length = ρ2mid.length →
      (TeleRel H M v (ρ1a ++ ρ1mid ++ ρ1b) (ρ2a ++ ρ2mid ++ ρ2b)
        (tele.mapIdx fun i e => e.liftN ρ1mid.length (ρ1a.length + i)) xs1 xs2 ↔
       TeleRel H M v (ρ1a ++ ρ1b) (ρ2a ++ ρ2b) tele xs1 xs2) := by
  intro tele
  induction tele with
  | nil =>
    intro _ _ _ _ _ _ _ _ _ _
    constructor <;> (intro h; cases h; exact .nil)
  | cons A rest ih =>
    intro ρ1a ρ1mid ρ1b ρ2a ρ2mid ρ2b xs1 xs2 ha hm
    have hmap : ((A :: rest).mapIdx fun i e => e.liftN ρ1mid.length (ρ1a.length + i)) =
        A.liftN ρ1mid.length ρ1a.length ::
        rest.mapIdx (fun i e => e.liftN ρ1mid.length ((ρ1a.length + 1) + i)) := by
      simp only [List.mapIdx_cons, Nat.add_zero]
      congr 1; apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp only [List.getElem_mapIdx, Nat.add_assoc, Nat.add_comm 1]
    rw [hmap]
    have h1 := evalExpr_liftN H M v A ρ1a ρ1mid ρ1b
    have h2 : evalExpr H M v (ρ2a ++ ρ2mid ++ ρ2b) (A.liftN ρ1mid.length ρ1a.length) =
        evalExpr H M v (ρ2a ++ ρ2b) A := by
      rw [ha, hm]; exact evalExpr_liftN H M v A ρ2a ρ2mid ρ2b
    constructor
    · intro h
      cases h with
      | @cons _ _ _ _ x1 x2 ys1 ys2 hA hS hx htl =>
        rw [h1, h2] at hA; rw [h1] at hS hx
        have htl' : TeleRel H M v ((x1 :: ρ1a) ++ ρ1mid ++ ρ1b) ((x2 :: ρ2a) ++ ρ2mid ++ ρ2b)
            (rest.mapIdx fun i e => e.liftN ρ1mid.length ((x1 :: ρ1a).length + i)) ys1 ys2 := by
          simpa [List.length_cons, Nat.add_comm 1] using htl
        exact .cons hA hS hx ((ih (by simp [ha]) hm).mp htl')
    · intro h
      cases h with
      | @cons _ _ _ _ x1 x2 ys1 ys2 hA hS hx htl =>
        have htl' := (ih (ρ1a := x1 :: ρ1a) (ρ1mid := ρ1mid) (ρ1b := ρ1b)
          (ρ2a := x2 :: ρ2a) (ρ2mid := ρ2mid) (ρ2b := ρ2b) (by simp [ha]) hm).mpr htl
        refine .cons (by rw [h1, h2]; exact hA) (by rw [h1]; exact hS) (by rw [h1]; exact hx) ?_
        simpa [List.length_cons, Nat.add_comm 1] using htl'

/-- `curriedPi` over a `mapIdx`-lifted telescope strips the middle list `ρmid`! -/
theorem curriedPi_mapIdx_liftN {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} :
    ∀ (tele : List VExpr) (ρa ρmid ρb : List H.Val) (B1 B2 : List H.Val → H.Val),
      (∀ (xs : List H.Val), xs.length = tele.length →
        B1 (xs.reverse ++ ρa ++ ρmid ++ ρb) = B2 (xs.reverse ++ ρa ++ ρb)) →
      curriedPi H M v (ρa ++ ρmid ++ ρb)
        (tele.mapIdx fun i e => e.liftN ρmid.length (ρa.length + i)) B1 =
      curriedPi H M v (ρa ++ ρb) tele B2 := by
  intro tele
  induction tele with
  | nil =>
    intro ρa ρmid ρb B1 B2 hB
    simp only [List.mapIdx_nil, curriedPi]
    simpa using hB [] rfl
  | cons A rest ih =>
    intro ρa ρmid ρb B1 B2 hB
    have hmap : ((A :: rest).mapIdx fun i e => e.liftN ρmid.length (ρa.length + i)) =
        A.liftN ρmid.length ρa.length ::
        rest.mapIdx (fun i e => e.liftN ρmid.length ((ρa.length + 1) + i)) := by
      simp only [List.mapIdx_cons, Nat.add_zero]
      congr 1; apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp only [List.getElem_mapIdx, Nat.add_assoc, Nat.add_comm 1]
    rw [hmap]
    simp only [curriedPi, evalExpr_liftN H M v A ρa ρmid ρb]
    congr 1; funext x
    have h1 := ih (x :: ρa) ρmid ρb B1 B2 (fun xs hxs => by
      have h := hB (x :: xs) (by simp [hxs])
      simpa [List.reverse_cons, List.append_assoc] using h)
    simpa [List.length_cons, Nat.add_comm 1] using h1

/-- `curriedPi` over `tele.map decl.shiftRec` equals `curriedPi` at `usIndOfRec`. -/
theorem curriedPi_shiftRec {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {decl : VInductDecl} {us_rec : List Nat}
    (hlen : us_rec.length = decl.recUvars) :
    ∀ (tele : List VExpr) (ρ : List H.Val) (B1 B2 : List H.Val → H.Val),
      (∀ e ∈ tele, e.LevelWF decl.uvars) →
      (∀ (xs : List H.Val), xs.length = tele.length → B1 (xs.reverse ++ ρ) = B2 (xs.reverse ++ ρ)) →
      curriedPi H M (fun i => us_rec.getD i 0) ρ (tele.map decl.shiftRec) B1 =
      curriedPi H M (fun i => (usIndOfRec decl us_rec).getD i 0) ρ tele B2 := by
  intro tele
  induction tele with
  | nil => intro ρ B1 B2 _ hB; simp only [List.map_nil, curriedPi]; simpa using hB [] rfl
  | cons A rest ih =>
    intro ρ B1 B2 hlwf hB
    simp only [List.map_cons, curriedPi,
      evalExpr_shiftRec_eq hlen (hlwf A List.mem_cons_self)]
    congr 1; funext x
    exact ih (x :: ρ) B1 B2 (fun e he => hlwf e (List.mem_cons_of_mem _ he)) (fun xs hxs => by
      have h := hB (x :: xs) (by simp [hxs])
      simpa [List.reverse_cons, List.append_assoc] using h)

/-! ## 2. Exact Semantic Evaluation of `motiveBase`, `ihBase`, & `minorBase` -/

/-- Exact evaluation of `decl.motiveBase it` in `M_ctors` over parameter stack `psRev`! -/
theorem evalExpr_motiveBase {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {env : VEnv} {M : ConstInterp H} {decl : VInductDecl} {us_rec : List Nat}
    (huses : EnvUsesOnlyDeclared env) (hwf : decl.WF env)
    (hlen : us_rec.length = decl.recUvars)
    (hBelim : InBound (elimUnivOfRec decl us_rec))
    {d : Nat} (hd : d < decl.types.length)
    (psRev : List H.Val) :
    let v_rec := fun i => us_rec.getD i 0
    let us_ind := usIndOfRec decl us_rec
    let v_ind := fun i => us_ind.getD i 0
    let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
    let M_ctors := addCtorsInterp H M M_ind decl
    evalExpr H M_ctors v_rec psRev (decl.motiveBase decl.types[d]) =
      curriedPi H M v_ind psRev decl.types[d].indices fun ρIdx =>
        H.sPi (evalExpr H M_ind v_ind ρIdx (VExpr.apps (.const decl.types[d].name decl.indLvls)
            (VExpr.bvars decl.numParams decl.types[d].indices.length ++
              VExpr.bvars decl.types[d].indices.length 0)))
          (fun _ => H.USetoid (elimUnivOfRec decl us_rec) hBelim) := by
  intro v_rec us_ind v_ind M_ind M_ctors
  have hItLwf : ∀ e ∈ decl.types[d].indices, e.LevelWF decl.uvars := by
    have h0 := hwf.synth_closed.1 decl.types[d] (List.getElem_mem hd)
    have h1 := h0.1
    unfold VInductDecl.indTypeExpr at h1
    suffices ∀ (ts : List VExpr) (body : VExpr), (VExpr.foralls ts body).LevelWF decl.uvars →
        ∀ e ∈ ts, e.LevelWF decl.uvars by
      intro e he
      exact this (decl.params ++
        decl.types[d].indices) (.sort decl.level) h1 e (List.mem_append_right _ he)
    intro ts
    induction ts with
    | nil => intro _ _ _ h; cases h
    | cons A rs ih =>
      intro body hw e he
      rcases List.mem_cons.mp he with rfl | htl
      · exact hw.1
      · exact ih body hw.2 e htl
  have hItNo := decl_indices_hasIndOcc_false huses hwf decl.types[d] (List.getElem_mem hd)
  unfold VInductDecl.motiveBase
  rw [evalExpr_foralls]
  have hShift : curriedPi H M_ctors v_rec psRev (decl.types[d].indices.map decl.shiftRec)
      (fun ρIdx => evalExpr H M_ctors v_rec ρIdx (.forallE
        (VExpr.apps (.const decl.types[d].name decl.indLvlsInRec)
          (VExpr.bvars decl.numParams (decl.types[d].indices.map decl.shiftRec).length ++
            VExpr.bvars (decl.types[d].indices.map decl.shiftRec).length 0))
        (.sort decl.elimLevel))) =
      curriedPi H M_ctors v_ind psRev decl.types[d].indices fun ρIdx =>
        H.sPi (evalExpr H M_ind v_ind ρIdx (VExpr.apps (.const decl.types[d].name decl.indLvls)
            (VExpr.bvars decl.numParams decl.types[d].indices.length ++
              VExpr.bvars decl.types[d].indices.length 0)))
          (fun _ => H.USetoid (elimUnivOfRec decl us_rec) hBelim) := by
    apply curriedPi_shiftRec hlen _ _ _ _ hItLwf
    intro xs hxs
    simp only [evalExpr, List.length_map]
    congr 1
    · rw [evalExpr_apps_foldApps, evalExpr_apps_foldApps,
        evalExpr_const_indLvlsInRec hlen,
        evalExpr_const_indLvls H M_ind decl (usIndOfRec_length decl hlen)]
      have hNotCtor : decl.types[d].name ∉ decl.types.flatMap (fun it =>
        it.ctors.map VInductCtor.name) := by
        intro hmem
        have hnd := hwf.names_nodup
        simp only [VInductDecl.allDeclaredNames, List.nodup_append] at hnd
        exact hnd.1.2.2 _ (List.mem_map.mpr ⟨decl.types[d], List.getElem_mem hd, rfl⟩) _ hmem rfl
      rw [addCtorsInterp_not_ctor hNotCtor]
      congr 1
      apply List.map_congr_left
      intro e he
      rcases List.mem_append.mp he with h1 | h2
      · have hb : ∃ k, e = .bvar k := by
          suffices ∀ n k x, x ∈ VExpr.bvars n k → ∃ j, x = .bvar j from this _ _ e h1
          intro n; induction n with
          | zero => intro _ _ h; cases h
          | succ m ihm =>
            intro k x hx; simp only [VExpr.bvars, List.mem_cons] at hx
            rcases hx with rfl | htl
            · exact ⟨_, rfl⟩
            · exact ihm k x htl
        obtain ⟨k, rfl⟩ := hb; rfl
      · have hb : ∃ k, e = .bvar k := by
          suffices ∀ n k x, x ∈ VExpr.bvars n k → ∃ j, x = .bvar j from this _ _ e h2
          intro n; induction n with
          | zero => intro _ _ h; cases h
          | succ m ihm =>
            intro k x hx; simp only [VExpr.bvars, List.mem_cons] at hx
            rcases hx with rfl | htl
            · exact ⟨_, rfl⟩
            · exact ihm k x htl
        obtain ⟨k, rfl⟩ := hb; rfl
    · funext _
      have hB' : InBound (decl.elimLevel.eval v_rec) := by rwa [elimLevel_eval_eq]
      rw [evalSort_inBound H hB']
      congr 1
      exact elimLevel_eval_eq decl us_rec
  rw [hShift]
  suffices ∀ (ts : List VExpr) (ρ0 : List H.Val) (B : List H.Val → H.Val),
      (∀ e ∈ ts, decl.hasIndOcc e = false) →
      (∀ e ∈ ts, e.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false) →
      curriedPi H M_ctors v_ind ρ0 ts B = curriedPi H M v_ind ρ0 ts B by
    apply this decl.types[d].indices psRev _ hItNo
    intro e he
    have hu := vTelescopeWF_usesOnlyDeclared huses (fun T hT =>
      vTelescopeWF_usesOnlyDeclared huses (fun _ h => False.elim (List.not_mem_nil h))
        hwf.params_wf T (List.mem_reverse.mp hT))
      (hwf.indices_wf decl.types[d] (List.getElem_mem hd)) e he
    apply hasConst_mono (q := fun n => (env.constants n).isNone) _ hu
    intro n hn
    cases h0 : env.constants n with
    | none => rfl
    | some ci =>
      have hnoInd : decl.indNames.contains n = false := by
        cases h1 : decl.indNames.contains n with
        | false => rfl
        | true =>
          have hall : n ∈ decl.allDeclaredNames := by
            simp only [VInductDecl.allDeclaredNames, List.mem_append]
            exact Or.inl (Or.inl (List.contains_iff_mem.mp h1))
          rw [hwf.names_fresh n hall] at h0; cases h0
      rw [addIndTypes_lookup_none_of_not_ind hnoInd, h0] at hn; cases hn
  intro ts
  induction ts with
  | nil => intro _ _ _ _; rfl
  | cons A rs ih =>
    intro ρ0 B hno huse
    simp only [curriedPi]
    rw [evalExpr_addCtorsInterp_indOnly hwf v_ind ρ0 (huse A List.mem_cons_self),
      evalExpr_addIndTypesInterp_noOcc v_ind ρ0 (hno A List.mem_cons_self)]
    congr 1; funext x
    exact ih (x :: ρ0) B (fun e he => hno e (List.mem_cons_of_mem _ he))
      (fun e he => huse e (List.mem_cons_of_mem _ he))

/-- Extracting semantic equality & universe membership for a motive `ms[d]` from `TeleRel` on
`decl.motiveTele`! -/
theorem motiveTele_sEq {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {env : VEnv} {M : ConstInterp H} {decl : VInductDecl} {us_rec : List Nat}
    (huses : EnvUsesOnlyDeclared env) (hwf : decl.WF env)
    (hlen : us_rec.length = decl.recUvars)
    (hBelim : InBound (elimUnivOfRec decl us_rec))
    {ps1 ps2 ms1 ms2 : List H.Val}
    (hps : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0) [] [] decl.params ps1 ps2)
    (hms : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) ps1.reverse ps2.reverse decl.motiveTele ms1 ms2)
    {d : Nat} (hd : d < decl.types.length)
    {idxs1 idxs2 : List H.Val}
    (hidxs : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0)
      ps1.reverse ps2.reverse decl.types[d].indices idxs1 idxs2)
    {w1 w2 : H.Val}
    (hw : H.sEq (indFamilyX H M decl d (usIndOfRec decl us_rec) ps1.reverse idxs1.reverse) w1 w2) :
    foldApps H (ms1.getD d H.empty) (idxs1 ++ [w1]) =
      foldApps H (ms2.getD d H.empty) (idxs2 ++ [w2]) ∧
    H.mem (foldApps H (ms1.getD d H.empty) (idxs1 ++ [w1]))
      (H.car (H.USetoid (elimUnivOfRec decl us_rec) hBelim)) ∧
    H.IsSetoid (foldApps H (ms1.getD d H.empty) (idxs1 ++ [w1])) := by
  let us_ind := usIndOfRec decl us_rec
  let v_ind := fun i => us_ind.getD i 0
  let v_rec := fun i => us_rec.getD i 0
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  let M_ctors := addCtorsInterp H M M_ind decl
  have hdLen : d < decl.motiveTele.length := by simp [VInductDecl.motiveTele, hd]
  obtain ⟨hMS, hmEq⟩ := teleRel_getElem_sEq hms d hdLen
  have hgetTele : decl.motiveTele[d]'hdLen = (decl.motiveBase decl.types[d]).liftN d 0 := by
    simp [VInductDecl.motiveTele]
  rw [hgetTele] at hMS hmEq
  have htakeLen : (ms1.take d).length = d := by
    rw [List.length_take, hms.length_left]; simp [VInductDecl.motiveTele]; omega
  have hstrip := evalExpr_liftN H M_ctors v_rec (decl.motiveBase decl.types[d]) []
    (ms1.take d).reverse ps1.reverse
  rw [List.nil_append, List.nil_append, List.length_nil, List.length_reverse, htakeLen] at hstrip
  rw [hstrip, evalExpr_motiveBase huses hwf hlen hBelim hd ps1.reverse] at hMS hmEq
  obtain ⟨hS1, hApp1⟩ := foldApps_sEq_curriedPi hMS hmEq hidxs
  have hMajorEq : evalExpr H M_ind v_ind (idxs1.reverse ++ ps1.reverse)
      (VExpr.apps (.const decl.types[d].name decl.indLvls)
        (VExpr.bvars decl.numParams decl.types[d].indices.length ++
          VExpr.bvars decl.types[d].indices.length 0)) =
      indFamilyX H M decl d us_ind ps1.reverse idxs1.reverse := by
    rw [evalExpr_apps_foldApps, evalExpr_const_indLvls H M_ind decl (usIndOfRec_length decl hlen)]
    have hfindD := findIndIdx_getElem hwf hd
    have hHead : M_ind.val decl.types[d].name us_ind =
        curriedLam H M v_ind [] (decl.params ++ decl.types[d].indices) (fun fullRev =>
          indFamilyX H M decl d us_ind (fullRev.drop decl.types[d].indices.length)
            (fullRev.take decl.types[d].indices.length)) := by
      dsimp only [M_ind, addIndTypesInterp]; rw [hfindD]; dsimp only
      rw [List.getElem?_eq_getElem hd]
    rw [hHead, List.map_append]
    have htotLen : (idxs1.reverse ++ ps1.reverse).length =
        decl.types[d].indices.length + decl.numParams := by
      rw [List.length_append, List.length_reverse, List.length_reverse, hidxs.length_left,
        hps.length_left]; rfl
    have hbvsP : (VExpr.bvars decl.numParams decl.types[d].indices.length).map
        (evalExpr H M_ind v_ind (idxs1.reverse ++ ps1.reverse)) = ps1 := by
      rw [evalExpr_bvars H M_ind v_ind _ decl.numParams decl.types[d].indices.length (by omega),
        List.drop_left' (by rw [List.length_reverse, hidxs.length_left]),
        List.take_of_length_le (by rw [List.length_reverse, hps.length_left]; exact Nat.le_refl _),
        List.reverse_reverse]
    have hbvsJ : (VExpr.bvars decl.types[d].indices.length 0).map
        (evalExpr H M_ind v_ind (idxs1.reverse ++ ps1.reverse)) = idxs1 := by
      rw [evalExpr_bvars H M_ind v_ind _ decl.types[d].indices.length 0 (by omega),
        List.drop_zero,
        List.take_left' (by rw [List.length_reverse, hidxs.length_left]),
        List.reverse_reverse]
    rw [hbvsP, hbvsJ]
    have hPInd := hps.refl_left.append (by rw [List.append_nil]; exact hidxs.refl_left)
    rw [foldApps_curriedLam H M v_ind hPInd, List.append_nil, List.reverse_append,
      List.drop_left' (by rw [List.length_reverse, hidxs.length_left]),
      List.take_left' (by rw [List.length_reverse, hidxs.length_left])]
  rw [hMajorEq] at hS1 hApp1
  have hR := H.isSetoid_sPi_iff.mp hS1
  have hFinal := H.sApp_sEq hR hApp1 hw
  rw [H.sEq_USetoid] at hFinal
  have hfold : ∀ (m : H.Val) (is : List H.Val) (w : H.Val),
      H.rawApp (foldApps H m is) w = foldApps H m (is ++ [w]) := fun m is w => by
    rw [foldApps_append]; rfl
  rw [hfold, hfold] at hFinal
  exact ⟨hFinal.2, hFinal.1, H.isSetoid_of_mem_USetoid hFinal.1⟩

/-- Helper: double `liftN` + `shiftRec` strips `(fs.drop r).reverse` and `ms.reverse` from `e`! -/
private theorem evalExpr_ihShift {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {env : VEnv} {M : ConstInterp H} {decl : VInductDecl} {us_rec : List Nat}
    (hwf : decl.WF env) (hlen : us_rec.length = decl.recUvars)
    {e : VExpr} (hlwf : e.LevelWF decl.uvars) (hno : decl.hasIndOcc e = false)
    (huse : e.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false)
    {F r : Nat} (hr : r ≤ F)
    {xs fs ms ps : List H.Val} (hflen : fs.length = F) (hmlen : ms.length = decl.types.length) :
    let v_rec := fun i => us_rec.getD i 0
    let v_ind := fun i => (usIndOfRec decl us_rec).getD i 0
    let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
    let M_ctors := addCtorsInterp H M M_ind decl
    evalExpr H M_ctors v_rec (xs.reverse ++ fs.reverse ++ ms.reverse ++ ps.reverse)
      (((decl.shiftRec e).liftN decl.types.length (r + xs.length)).liftN (F - r) xs.length) =
      evalExpr H M v_ind (xs.reverse ++ (fs.take r).reverse ++ ps.reverse) e := by
  intro v_rec v_ind M_ind M_ctors
  have hfsSplit : fs.reverse = (fs.drop r).reverse ++ (fs.take r).reverse := by
    rw [← List.reverse_append, List.take_append_drop]
  have hdropLen : (fs.drop r).reverse.length = F - r := by
    rw [List.length_reverse, List.length_drop, hflen]
  have htakeLen : (fs.take r).reverse.length = r := by
    rw [List.length_reverse, List.length_take, hflen, Nat.min_eq_left hr]
  have h1 := evalExpr_liftN H M_ctors v_rec
    ((decl.shiftRec e).liftN decl.types.length (r + xs.length))
    xs.reverse (fs.drop r).reverse ((fs.take r).reverse ++ ms.reverse ++ ps.reverse)
  rw [hdropLen, List.length_reverse] at h1
  have hstack1 : xs.reverse ++ fs.reverse ++ ms.reverse ++ ps.reverse =
      xs.reverse ++ (fs.drop r).reverse ++ ((fs.take r).reverse ++ ms.reverse ++ ps.reverse) := by
    rw [hfsSplit]; simp only [List.append_assoc]
  rw [hstack1, h1]
  have h2 := evalExpr_liftN H M_ctors v_rec (decl.shiftRec e)
    (xs.reverse ++ (fs.take r).reverse) ms.reverse ps.reverse
  have hlen2 : (xs.reverse ++ (fs.take r).reverse).length = r + xs.length := by
    rw [List.length_append, List.length_reverse, htakeLen, Nat.add_comm]
  rw [hlen2, List.length_reverse, hmlen] at h2
  have hstack2 : xs.reverse ++ ((fs.take r).reverse ++ ms.reverse ++ ps.reverse) =
      (xs.reverse ++ (fs.take r).reverse) ++ ms.reverse ++ ps.reverse := by
    simp only [List.append_assoc]
  rw [hstack2, h2, evalExpr_shiftRec_eq hlen hlwf,
    evalExpr_addCtorsInterp_indOnly hwf v_ind _ huse,
    evalExpr_addIndTypesInterp_noOcc v_ind _ hno]

/-- Helper: every `e` in `c.fields` or its `parseRecField` parts only uses `addIndTypes env`
constants
and is `LevelWF decl.uvars`. -/
theorem decl_ctorFields_levelWF_and_indOnly {env : VEnv} {decl : VInductDecl}
    (huses : EnvUsesOnlyDeclared env) (hwf : decl.WF env)
    {d : Nat} (hd : d < decl.types.length) {ci : Nat} (hci : ci < decl.types[d].ctors.length) :
    let c := decl.types[d].ctors[ci]
    (∀ e ∈ c.fields, e.LevelWF decl.uvars ∧
      e.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false) ∧
    (∀ e ∈ c.indices, e.LevelWF decl.uvars ∧
      e.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false) := by
  intro c
  have hsc := (hwf.synth_closed.2.1 decl.types[d] (List.getElem_mem hd) c (List.getElem_mem hci)).1
  unfold VInductDecl.ctorTypeExpr at hsc
  have hForallsLwf : ∀ (ts : List VExpr) (body : VExpr),
    (VExpr.foralls ts body).LevelWF decl.uvars →
      (∀ e ∈ ts, e.LevelWF decl.uvars) ∧ body.LevelWF decl.uvars := by
    intro ts; induction ts with
    | nil => intro body hw; exact ⟨fun _ h => False.elim (List.not_mem_nil h), hw⟩
    | cons A rs ih =>
      intro body hw
      obtain ⟨h1, h2⟩ := ih body hw.2
      exact ⟨fun e he => by rcases List.mem_cons.mp he with rfl | htl; exact hw.1; exact h1 e htl,
        h2⟩
  obtain ⟨hPF_lwf, hApp_lwf⟩ := hForallsLwf _ _ hsc
  have hAppsLwf : ∀ (f : VExpr) (args : List VExpr), (VExpr.apps f args).LevelWF decl.uvars →
      ∀ e ∈ args, e.LevelWF decl.uvars := by
    intro f args; induction args generalizing f with
    | nil => intro _ _ h; cases h
    | cons a0 as iha =>
      intro hw e he
      have hsub := iha (.app f a0) hw
      rcases List.mem_cons.mp he with rfl | htl
      · suffices ∀ (g : VExpr) (bs : List VExpr),
          (VExpr.apps g bs).LevelWF decl.uvars → g.LevelWF decl.uvars by
          exact (this (.app f e) as hw).2
        intro g bs; induction bs generalizing g with
        | nil => intro h0; exact h0
        | cons b bs' ihb => intro h0; exact (ihb (.app g b) h0).1
      · exact hsub e htl
  have hIdxs_lwf : ∀ e ∈ c.indices, e.LevelWF decl.uvars := fun e he =>
    hAppsLwf _ _ hApp_lwf e (List.mem_append_right _ he)
  -- `hasConst` in `decl.addIndTypes env` from `envUsesOnlyDeclared_addIndTypes` + `ctors_wf`!
  have huses1 : EnvUsesOnlyDeclared (decl.addIndTypes env) := by
    refine ⟨fun nm ci0 hnm => ?_, fun df hdf => ?_⟩
    · by_cases hInd : decl.indNames.contains nm = true
      · obtain ⟨k, hk, hnmEq⟩ := List.getElem_of_mem (List.contains_iff_mem.mp hInd)
        simp only [VInductDecl.indNames, List.length_map, List.getElem_map] at hk hnmEq
        have hlk := addIndTypes_lookup_getElem hwf hk
        rw [hnmEq] at hlk; rw [hlk] at hnm; injection hnm with hciEq; subst hciEq
        -- `indTypeExpr` only mentions `params ++ indices` (which are in `env`!).
        unfold VInductDecl.indTypeExpr
        have hP := vTelescopeWF_usesOnlyDeclared huses
          (fun _ h => False.elim (List.not_mem_nil h)) hwf.params_wf
        have hI := vTelescopeWF_usesOnlyDeclared huses
          (fun T hT => hP T (List.mem_reverse.mp hT)) (hwf.indices_wf decl.types[k]
            (List.getElem_mem hk))
        have hForallNo : ∀ (ts : List VExpr), (∀ e ∈ ts, e.hasConst (fun n =>
          (env.constants n).isNone) = false) →
            (VExpr.foralls ts (.sort decl.level)).hasConst (fun n =>
              ((decl.addIndTypes env).constants n).isNone) = false := by
          intro ts; induction ts with
          | nil => intro _; rfl
          | cons A rs ihr =>
            intro hall
            simp only [VExpr.foralls, List.foldr_cons, VExpr.hasConst, Bool.or_eq_false_iff]
            refine ⟨hasConst_mono (q := fun n => (env.constants n).isNone) (fun n hn =>
              ?_) (hall A List.mem_cons_self),
              ihr fun e he => hall e (List.mem_cons_of_mem _ he)⟩
            cases h0 : env.constants n with
            | none => rfl
            | some _ =>
              have hnoI : decl.indNames.contains n = false := by
                cases h1 : decl.indNames.contains n with
                | false => rfl
                | true =>
                  have hallN : n ∈ decl.allDeclaredNames := by
                    simp only [VInductDecl.allDeclaredNames, List.mem_append]
                    exact Or.inl (Or.inl (List.contains_iff_mem.mp h1))
                  rw [hwf.names_fresh n hallN] at h0; cases h0
              rw [addIndTypes_lookup_none_of_not_ind hnoI, h0] at hn; cases hn
        exact hForallNo _ (fun e he => by
          rcases List.mem_append.mp he with h1 | h2; exact hP e h1; exact hI e h2)
      · have hnoI : decl.indNames.contains nm = false := by
          cases h1 : decl.indNames.contains nm with | false => rfl | true =>
            exact False.elim (hInd h1)
        rw [addIndTypes_lookup_none_of_not_ind hnoI] at hnm
        apply hasConst_mono (q := fun n => (env.constants n).isNone) (fun n hn =>
          ?_) (huses.1 nm ci0 hnm)
        cases h0 : env.constants n with
        | none => rfl
        | some _ =>
          have hnoN : decl.indNames.contains n = false := by
            cases h1 : decl.indNames.contains n with
            | false => rfl
            | true =>
              have hallN : n ∈ decl.allDeclaredNames := by
                simp only [VInductDecl.allDeclaredNames, List.mem_append]
                exact Or.inl (Or.inl (List.contains_iff_mem.mp h1))
              rw [hwf.names_fresh n hallN] at h0; cases h0
          rw [addIndTypes_lookup_none_of_not_ind hnoN, h0] at hn; cases hn
    · have hdf0 : env.defeqs df := by
        unfold VInductDecl.addIndTypes at hdf
        suffices ∀ (ts : List VInductType) (acc : VEnv),
            (ts.foldl (fun a it =>
              a.addConstRaw it.name ⟨decl.uvars, decl.indTypeExpr it⟩) acc).defeqs df →
            acc.defeqs df from this decl.types env hdf
        intro ts; induction ts with
        | nil => intro _ h; exact h
        | cons _ _ ih => intro acc h; exact ih (acc.addConstRaw _ _) h
      obtain ⟨h1, h2, h3⟩ := huses.2 df hdf0
      have hmon : ∀ (e : VExpr), e.hasConst (fun n => (env.constants n).isNone) = false →
          e.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false := fun e he =>
        hasConst_mono (q := fun n => (env.constants n).isNone) (fun n hn => by
          cases h0 : env.constants n with
          | none => rfl
          | some _ =>
            have hnoN : decl.indNames.contains n = false := by
              cases h1 : decl.indNames.contains n with
              | false => rfl
              | true =>
                have hallN : n ∈ decl.allDeclaredNames := by
                  simp only [VInductDecl.allDeclaredNames, List.mem_append]
                  exact Or.inl (Or.inl (List.contains_iff_mem.mp h1))
                rw [hwf.names_fresh n hallN] at h0; cases h0
            rw [addIndTypes_lookup_none_of_not_ind hnoN, h0] at hn; cases hn) he
      exact ⟨hmon _ h1, hmon _ h2, hmon _ h3⟩
  have hP1 : ∀ T ∈ decl.params.reverse,
      T.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false := fun T hT => by
    have h0 := vTelescopeWF_usesOnlyDeclared huses (fun _ h => False.elim (List.not_mem_nil h))
      hwf.params_wf T (List.mem_reverse.mp hT)
    exact hasConst_mono (q := fun n => (env.constants n).isNone) (fun n hn => by
      cases h1 : env.constants n with
      | none => rfl
      | some _ =>
        have hnoN : decl.indNames.contains n = false := by
          cases h2 : decl.indNames.contains n with
          | false => rfl
          | true =>
            have hallN : n ∈ decl.allDeclaredNames := by
              simp only [VInductDecl.allDeclaredNames, List.mem_append]
              exact Or.inl (Or.inl (List.contains_iff_mem.mp h2))
            rw [hwf.names_fresh n hallN] at h1; cases h1
        rw [addIndTypes_lookup_none_of_not_ind hnoN, h1] at hn; cases hn) h0
  obtain ⟨hcf, _, hidxwf⟩ :=
    hwf.ctors_wf decl.types[d] (List.getElem_mem hd) c (List.getElem_mem hci)
  have hcfUses : ∀ e ∈ c.fields, e.hasConst (fun n =>
    ((decl.addIndTypes env).constants n).isNone) = false := by
    suffices ∀ {fi : Nat} {Γ fs : List VExpr} {ss : List VLevel},
        (∀ T ∈ Γ, T.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false) →
        VCtorFieldsWF decl (decl.addIndTypes env) fi Γ fs ss →
        ∀ e ∈ fs, e.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false from
      this hP1 hcf
    intro fi Γ fs ss hΓ h0
    induction h0 with
    | nil => intro _ h; cases h
    | cons _ _ hF _ _ ih =>
      have hFu := (isDefEq_usesOnlyDeclared huses1 hΓ hF).1
      intro e he
      rcases List.mem_cons.mp he with rfl | htl
      · exact hFu
      · exact ih (fun T hT =>
          by rcases List.mem_cons.mp hT with rfl | hT'; exact hFu; exact hΓ T hT') e htl
  have hidxUses : ∀ e ∈ c.indices, e.hasConst (fun n =>
    ((decl.addIndTypes env).constants n).isNone) = false := by
    have hΓFull : ∀ T ∈ c.fields.reverse ++ decl.params.reverse,
        T.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false := fun T hT => by
      rcases List.mem_append.mp hT with h1 | h2
      · exact hcfUses T (List.mem_reverse.mp h1)
      · exact hP1 T h2
    suffices ∀ {prev args Js : List VExpr},
        VIndexArgsWF (decl.addIndTypes env) decl.uvars decl.numParams c.fields.length
          (c.fields.reverse ++ decl.params.reverse) prev args Js →
        ∀ e ∈ args, e.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false from
      this hidxwf
    intro prev args Js hiw
    induction hiw with
    | nil => intro _ h; cases h
    | cons ha _ ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | htl
      · exact (isDefEq_usesOnlyDeclared huses1 hΓFull ha).1
      · exact ih e htl
  exact ⟨fun e he => ⟨hPF_lwf e (List.mem_append_right _ he), hcfUses e he⟩,
    fun e he => ⟨hIdxs_lwf e he, hidxUses e he⟩⟩

/-- Exact evaluation of `decl.ihBase` in `M_ctors` over `fs.reverse ++ ms.reverse ++ ps.reverse`! -/
theorem evalExpr_ihBase {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {env : VEnv} {M : ConstInterp H} {decl : VInductDecl} {us_rec : List Nat}
    (huses : EnvUsesOnlyDeclared env) (hwf : decl.WF env)
    (hlen : us_rec.length = decl.recUvars)
    {d : Nat} (hd : d < decl.types.length) {ci : Nat} (hci : ci < decl.types[d].ctors.length)
    {t : Nat} (ht : t < (decl.recFieldsOf decl.types[d].ctors[ci]).length)
    {fs ms ps : List H.Val}
    (hflen : fs.length = decl.types[d].ctors[ci].fields.length)
    (hmlen : ms.length = decl.types.length) :
    let v_rec := fun i => us_rec.getD i 0
    let v_ind := fun i => (usIndOfRec decl us_rec).getD i 0
    let c := decl.types[d].ctors[ci]
    let entry := (decl.recFieldsOf c)[t]
    let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
    let M_ctors := addCtorsInterp H M M_ind decl
    evalExpr H M_ctors v_rec (fs.reverse ++ ms.reverse ++ ps.reverse)
      (decl.ihBase c.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2) =
      curriedPi H M v_ind ((fs.take entry.1).reverse ++ ps.reverse) entry.2.1 fun ρ' =>
        let xs := (ρ'.take entry.2.1.length).reverse
        foldApps H (ms.getD entry.2.2.1 H.empty)
          (entry.2.2.2.map (evalExpr H M v_ind ρ') ++ [foldApps H (fs.getD entry.1 H.empty) xs]) :=
            by
  intro v_rec v_ind c entry M_ind M_ctors
  obtain ⟨hfi, _, hparse⟩ := recFieldsOf_spec decl c t ht
  obtain ⟨hjLt, hRecArgsNo, hFeq, _, hRecIdxsNo⟩ := parseRecField_spec hparse
  obtain ⟨hF_meta, _⟩ := decl_ctorFields_levelWF_and_indOnly huses hwf hd hci
  obtain ⟨hF_lwf, hF_use⟩ := hF_meta c.fields[entry.1] (List.getElem_mem hfi)
  rw [hFeq] at hF_lwf hF_use
  -- Extract `LevelWF` and `hasConst = false` for `entry.2.1` (`recArgs`) and `entry.2.2.2`
  -- (`recIdxs`)!
  have hRecParts : (∀ e ∈ entry.2.1, e.LevelWF decl.uvars ∧
      e.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false) ∧
    (∀ e ∈ entry.2.2.2, e.LevelWF decl.uvars ∧
      e.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false) := by
    have hPeel : ∀ (ts : List VExpr) (body : VExpr),
        (VExpr.foralls ts body).LevelWF decl.uvars →
        (VExpr.foralls ts body).hasConst (fun n =>
          ((decl.addIndTypes env).constants n).isNone) = false →
        (∀ e ∈ ts, e.LevelWF decl.uvars ∧
          e.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false) ∧
        body.LevelWF decl.uvars ∧
        body.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false := by
      intro ts; induction ts with
      | nil => intro body h1 h2; exact ⟨fun _ h => False.elim (List.not_mem_nil h), h1, h2⟩
      | cons A rs ihr =>
        intro body h1 h2
        simp only [VExpr.foralls, List.foldr_cons, VExpr.hasConst, Bool.or_eq_false_iff] at h2
        obtain ⟨hR, hb1, hb2⟩ := ihr body h1.2 h2.2
        exact ⟨fun e he => by
          rcases List.mem_cons.mp he with rfl | htl
          · exact ⟨h1.1, h2.1⟩
          · exact hR e htl, hb1, hb2⟩
    obtain ⟨hArgs, hbLwf, hbUse⟩ := hPeel _ _ hF_lwf hF_use
    have hApps : ∀ (f : VExpr) (args : List VExpr),
        (VExpr.apps f args).LevelWF decl.uvars →
        (VExpr.apps f args).hasConst (fun n =>
          ((decl.addIndTypes env).constants n).isNone) = false →
        ∀ e ∈ args, e.LevelWF decl.uvars ∧
          e.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false := by
      intro f args; induction args generalizing f with
      | nil => intro _ _ _ h; cases h
      | cons a0 as iha =>
        intro h1 h2 e he
        rcases List.mem_cons.mp he with rfl | htl
        · suffices ∀ (g : VExpr) (bs : List VExpr),
              (VExpr.apps g bs).LevelWF decl.uvars →
              (VExpr.apps g bs).hasConst (fun n =>
                ((decl.addIndTypes env).constants n).isNone) = false →
              g.LevelWF decl.uvars ∧
              g.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false by
            have h0 := this (.app f e) as h1 h2
            simp only [VExpr.hasConst, Bool.or_eq_false_iff] at h0
            exact ⟨h0.1.2, h0.2.2⟩
          intro g bs; induction bs generalizing g with
          | nil => intro a1 a2; exact ⟨a1, a2⟩
          | cons b bs' ihb =>
            intro a1 a2
            have h0 := ihb (.app g b) a1 a2
            simp only [VExpr.hasConst, Bool.or_eq_false_iff] at h0
            exact ⟨h0.1.1, h0.2.1⟩
        · exact iha (.app f a0) h1 h2 e htl
    exact ⟨hArgs, fun e he => hApps _ _ hbLwf hbUse e (List.mem_append_right _ he)⟩
  unfold VInductDecl.ihBase
  rw [evalExpr_foralls]
  suffices ∀ (ts : List VExpr) (xsRev : List H.Val),
      xsRev.length + ts.length = entry.2.1.length →
      (∀ e ∈ ts, decl.hasIndOcc e = false ∧ e.LevelWF decl.uvars ∧
        e.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false) →
      curriedPi H M_ctors v_rec (xsRev ++ fs.reverse ++ ms.reverse ++ ps.reverse)
        (ts.mapIdx fun a dom => ((decl.shiftRec dom).liftN decl.types.length
          (entry.1 + (xsRev.length + a))).liftN (c.fields.length - entry.1) (xsRev.length + a))
        (fun ρ' => evalExpr H M_ctors v_rec ρ' (VExpr.apps
          (.bvar (entry.2.1.length + c.fields.length + (decl.types.length - 1 - entry.2.2.1)))
          (entry.2.2.2.map (fun idx => ((decl.shiftRec idx).liftN decl.types.length
            (entry.1 + entry.2.1.length)).liftN (c.fields.length - entry.1) entry.2.1.length) ++
           [VExpr.apps (.bvar (entry.2.1.length + (c.fields.length - 1 - entry.1)))
             (VExpr.bvars entry.2.1.length 0)]))) =
      curriedPi H M v_ind (xsRev ++ (fs.take entry.1).reverse ++ ps.reverse) ts (fun ρ' =>
        let xs := (ρ'.take entry.2.1.length).reverse
        foldApps H (ms.getD entry.2.2.1 H.empty)
          (entry.2.2.2.map (evalExpr H M v_ind ρ') ++ [foldApps H (fs.getD entry.1 H.empty) xs])) by
    have h0 := this entry.2.1 [] (by simp)
      (fun e he => ⟨hRecArgsNo e he, (hRecParts.1 e he).1, (hRecParts.1 e he).2⟩)
    simpa only [List.nil_append, List.length_nil, Nat.zero_add] using h0
  intro ts
  induction ts with
  | nil =>
    intro xsRev hlenX _
    have hflC : fs.length = c.fields.length := hflen
    have hjLt' : entry.2.2.1 < decl.types.length := hjLt
    have hfi' : entry.1 < c.fields.length := hfi
    simp only [List.length_nil, Nat.add_zero] at hlenX
    simp only [List.mapIdx_nil, curriedPi, evalExpr_apps_foldApps, List.map_append,
      List.map_singleton]
    have hmsVar : evalExpr H M_ctors v_rec (xsRev ++ fs.reverse ++ ms.reverse ++ ps.reverse)
        (.bvar (entry.2.1.length + c.fields.length + (decl.types.length - 1 - entry.2.2.1))) =
        ms.getD entry.2.2.1 H.empty := by
      have hpos : decl.types.length - 1 - entry.2.2.1 < ms.reverse.length := by
        rw [List.length_reverse, hmlen]; omega
      have hlt1 : entry.2.1.length + c.fields.length + (decl.types.length - 1 - entry.2.2.1) <
          (xsRev ++ fs.reverse ++ ms.reverse).length := by
        simp only [List.length_append, List.length_reverse, hlenX, hflC, hmlen]; omega
      simp only [evalExpr, List.getD, List.getElem?_append_left hlt1]
      rw [List.getElem?_append_right
        (by simp only [List.length_append, List.length_reverse, hlenX, hflC]; omega)]
      have hsub : entry.2.1.length + c.fields.length + (decl.types.length - 1 - entry.2.2.1) -
          (xsRev ++ fs.reverse).length = decl.types.length - 1 - entry.2.2.1 := by
        simp only [List.length_append, List.length_reverse, hlenX, hflC]; omega
      rw [hsub, List.getElem?_eq_getElem hpos, List.getElem_reverse,
        List.getElem?_eq_getElem (by rw [hmlen]; exact hjLt')]
      simp only [Option.getD_some]; congr 1; omega
    have hfsVar : evalExpr H M_ctors v_rec (xsRev ++ fs.reverse ++ ms.reverse ++ ps.reverse)
        (.bvar (entry.2.1.length + (c.fields.length - 1 - entry.1))) =
        fs.getD entry.1 H.empty := by
      have hpos : c.fields.length - 1 - entry.1 < fs.reverse.length := by
        rw [List.length_reverse, hflC]; omega
      have hlt1 : entry.2.1.length + (c.fields.length - 1 - entry.1) <
          (xsRev ++ fs.reverse).length := by
        simp only [List.length_append, List.length_reverse, hlenX, hflC]; omega
      have hlt2 : entry.2.1.length + (c.fields.length - 1 - entry.1) <
          (xsRev ++ fs.reverse ++ ms.reverse).length := by
        simp only [List.length_append]; omega
      simp only [evalExpr, List.getD, List.getElem?_append_left hlt2,
        List.getElem?_append_left hlt1]
      rw [List.getElem?_append_right (by rw [hlenX]; omega)]
      have hsub : entry.2.1.length + (c.fields.length - 1 - entry.1) - xsRev.length =
          c.fields.length - 1 - entry.1 := by omega
      rw [hsub, List.getElem?_eq_getElem hpos, List.getElem_reverse,
        List.getElem?_eq_getElem (by rw [hflC]; exact hfi')]
      simp only [Option.getD_some]; congr 1; omega
    have hxsBvars : (VExpr.bvars entry.2.1.length 0).map
        (evalExpr H M_ctors v_rec (xsRev ++ fs.reverse ++ ms.reverse ++ ps.reverse)) =
          xsRev.reverse := by
      rw [evalExpr_bvars H M_ctors v_rec _ entry.2.1.length 0
        (by simp only [List.length_append, hlenX]; omega),
        List.drop_zero, List.append_assoc, List.append_assoc, List.take_left' hlenX]
    have hxsTake : ((xsRev ++ (fs.take entry.1).reverse ++
      ps.reverse).take entry.2.1.length).reverse =
        xsRev.reverse := by
      rw [List.append_assoc, List.take_left' hlenX]
    have hIdxsMap : (entry.2.2.2.map (fun idx => ((decl.shiftRec idx).liftN decl.types.length
          (entry.1 + entry.2.1.length)).liftN (c.fields.length - entry.1) entry.2.1.length)).map
        (evalExpr H M_ctors v_rec (xsRev ++ fs.reverse ++ ms.reverse ++ ps.reverse)) =
        entry.2.2.2.map (evalExpr H M v_ind (xsRev ++ (fs.take entry.1).reverse ++ ps.reverse)) :=
          by
      rw [List.map_map]
      apply List.map_congr_left
      intro e he
      have h1 := evalExpr_ihShift (M := M) hwf hlen (hRecParts.2 e he).1 (hRecIdxsNo e he)
        (hRecParts.2 e he).2 (Nat.le_of_lt hfi) (xs := xsRev.reverse) (ps := ps) hflC hmlen
      simp only [List.reverse_reverse, List.length_reverse, hlenX] at h1
      exact h1
    rw [hmsVar, hfsVar, hxsBvars, hxsTake, hIdxsMap]
  | cons A rest ih =>
    intro xsRev hlenX hall
    have hmap : ((A :: rest).mapIdx fun a dom => ((decl.shiftRec dom).liftN decl.types.length
          (entry.1 + (xsRev.length + a))).liftN (c.fields.length - entry.1) (xsRev.length + a)) =
        (((decl.shiftRec A).liftN decl.types.length (entry.1 + xsRev.length)).liftN
          (c.fields.length - entry.1) xsRev.length) ::
        rest.mapIdx (fun a dom => ((decl.shiftRec dom).liftN decl.types.length
          (entry.1 + ((xsRev.length + 1) + a))).liftN (c.fields.length - entry.1) ((xsRev.length +
            1) + a)) := by
      simp only [List.mapIdx_cons, Nat.add_zero]
      congr 1; apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp only [List.getElem_mapIdx]
      congr 1
      · congr 1; omega
      · omega
    rw [hmap]
    simp only [curriedPi]
    have hA := hall A List.mem_cons_self
    have hDom := evalExpr_ihShift (M := M) hwf hlen hA.2.1 hA.1 hA.2.2 (Nat.le_of_lt hfi)
      (xs := xsRev.reverse) (ps := ps) hflen hmlen
    simp only [List.reverse_reverse, List.length_reverse] at hDom
    rw [hDom]
    congr 1; funext x
    have h1 := ih (x :: xsRev) (by simp only [List.length_cons] at hlenX ⊢; omega)
      (fun e he => hall e (List.mem_cons_of_mem _ he))
    simpa only [List.cons_append, List.length_cons] using h1

/-- Extracting semantic equality for minor premise `mns[decl.minorIdxOf d ci]` applied to
`fs1 ++ ihs1` vs `fs2 ++ ihs2` from `TeleRel` on `decl.minorTele`! -/
theorem minorTele_sEq {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {env : VEnv} {M : ConstInterp H} {decl : VInductDecl} {us_rec : List Nat}
    (huses : EnvUsesOnlyDeclared env) (hwf : decl.WF env)
    (hlen : us_rec.length = decl.recUvars)
    {ps1 ps2 ms1 ms2 mns1 mns2 : List H.Val}
    (hps : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0) [] [] decl.params ps1 ps2)
    (hmsLen1 : ms1.length = decl.types.length)
    (hmsLen2 : ms2.length = decl.types.length)
    (hmns : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) (ms1.reverse ++ ps1.reverse) (ms2.reverse ++ ps2.reverse)
      decl.minorTele mns1 mns2)
    {d : Nat} (hd : d < decl.types.length)
    {ci : Nat} (hci : ci < decl.types[d].ctors.length)
    {fs1 fs2 ihs1 ihs2 : List H.Val}
    (hfs : TeleRel H (addIndTypesInterp H M decl (indFamilyX H M decl))
      (fun i => (usIndOfRec decl us_rec).getD i 0) ps1.reverse ps2.reverse
      decl.types[d].ctors[ci].fields fs1 fs2)
    (hihs : ihs1.length = (decl.recFieldsOf decl.types[d].ctors[ci]).length ∧
      ihs2.length = (decl.recFieldsOf decl.types[d].ctors[ci]).length ∧
      ∀ (t : Nat) (ht : t < (decl.recFieldsOf decl.types[d].ctors[ci]).length),
        let v_ind := fun i => (usIndOfRec decl us_rec).getD i 0
        let c := decl.types[d].ctors[ci]
        let entry := (decl.recFieldsOf c)[t]
        let ty1 := curriedPi H M v_ind ((fs1.take entry.1).reverse ++
          ps1.reverse) entry.2.1 fun ρ' =>
          let xs := (ρ'.take entry.2.1.length).reverse
          foldApps H (ms1.getD entry.2.2.1 H.empty)
            (entry.2.2.2.map (evalExpr H M v_ind ρ') ++ [foldApps H (fs1.getD entry.1 H.empty) xs])
        let ty2 := curriedPi H M v_ind ((fs2.take entry.1).reverse ++
          ps2.reverse) entry.2.1 fun ρ' =>
          let xs := (ρ'.take entry.2.1.length).reverse
          foldApps H (ms2.getD entry.2.2.1 H.empty)
            (entry.2.2.2.map (evalExpr H M v_ind ρ') ++ [foldApps H (fs2.getD entry.1 H.empty) xs])
        ty1 = ty2 ∧ H.IsSetoid ty1 ∧ H.sEq ty1 (ihs1.getD t H.empty) (ihs2.getD t H.empty)) :
    let us_ind := usIndOfRec decl us_rec
    let v_ind := fun i => us_ind.getD i 0
    let c := decl.types[d].ctors[ci]
    let idxs1 := c.indices.map (evalExpr H M v_ind (fs1.reverse ++ ps1.reverse))
    let ctorVal1 := if decl.level.eval v_ind = 0 then H.empty
      else packNode H M decl v_ind (canonTele H M v_ind [] decl.params ps1).reverse d ci c fs1
    let retTy := foldApps H (ms1.getD d H.empty) (idxs1 ++ [ctorVal1])
    H.IsSetoid retTy ∧
    H.sEq retTy
      (foldApps H (mns1.getD (decl.minorIdxOf d ci) H.empty) (fs1 ++ ihs1))
      (foldApps H (mns2.getD (decl.minorIdxOf d ci) H.empty) (fs2 ++ ihs2)) := by
  intro us_ind v_ind c idxs1 ctorVal1 retTy
  let v_rec := fun i => us_rec.getD i 0
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  let M_ctors := addCtorsInterp H M M_ind decl
  obtain ⟨hmi, hallAt⟩ := allCtors_minorIdxOf decl hd hci
  have hmiTele : decl.minorIdxOf d ci < decl.minorTele.length := by
    simp [VInductDecl.minorTele, hmi]
  obtain ⟨hMnS, hMnEq⟩ := teleRel_getElem_sEq hmns (decl.minorIdxOf d ci) hmiTele
  have hgetMn : decl.minorTele[decl.minorIdxOf d ci]'hmiTele =
      (decl.minorBase d c).liftN (decl.minorIdxOf d ci) 0 := by
    simp only [VInductDecl.minorTele, List.getElem_mapIdx, hallAt]; rfl
  rw [hgetMn] at hMnS hMnEq
  have htakeMn : (mns1.take (decl.minorIdxOf d ci)).length = decl.minorIdxOf d ci := by
    rw [List.length_take, hmns.length_left]; simp [VInductDecl.minorTele]; omega
  have hstripMn := evalExpr_liftN H M_ctors v_rec (decl.minorBase d c) []
    (mns1.take (decl.minorIdxOf d ci)).reverse (ms1.reverse ++ ps1.reverse)
  rw [List.nil_append, List.nil_append, List.length_nil, List.length_reverse, htakeMn] at hstripMn
  rw [hstripMn] at hMnS hMnEq
  unfold VInductDecl.minorBase at hMnS hMnEq
  rw [evalExpr_foralls] at hMnS hMnEq
  obtain ⟨hF_meta, hI_meta⟩ := decl_ctorFields_levelWF_and_indOnly huses hwf hd hci
  have hShiftedFieldsRel : TeleRel H M_ctors v_rec (ms1.reverse ++ ps1.reverse) (ms2.reverse ++
    ps2.reverse)
      (c.fields.mapIdx fun i fi => (decl.shiftRec fi).liftN decl.types.length i) fs1 fs2 := by
    have hmapEq : (c.fields.mapIdx fun i fi => (decl.shiftRec fi).liftN decl.types.length i) =
        (c.fields.map decl.shiftRec).mapIdx fun i fi =>
          fi.liftN ms1.reverse.length (([] : List H.Val).length + i) := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp only [List.getElem_mapIdx, List.getElem_map, List.length_nil, Nat.zero_add,
        List.length_reverse, hmsLen1]
    rw [hmapEq]
    have h1 : TeleRel H M_ctors v_rec ([] ++ ps1.reverse) ([] ++ ps2.reverse)
        (c.fields.map decl.shiftRec) fs1 fs2 := by
      rw [List.nil_append, List.nil_append]
      rw [teleRel_shiftRec hlen (fun e he => (hF_meta e he).1)]
      exact teleRel_congr_M (fun e he ρ =>
        (evalExpr_addCtorsInterp_indOnly hwf v_ind ρ (hF_meta e he).2).symm) hfs
    have h2 := (teleRel_mapIdx_liftN_iff (H := H) (M := M_ctors) (v := v_rec)
      (tele := c.fields.map decl.shiftRec) (ρ1a := []) (ρ1mid := ms1.reverse) (ρ1b := ps1.reverse)
      (ρ2a := []) (ρ2mid := ms2.reverse) (ρ2b :=
        ps2.reverse) rfl (by simp [hmsLen1, hmsLen2])).mpr h1
    simpa only [List.nil_append] using h2
  have hIhsRel : TeleRel H M_ctors v_rec (fs1.reverse ++ (ms1.reverse ++ ps1.reverse))
      (fs2.reverse ++ (ms2.reverse ++ ps2.reverse))
      ((decl.recFieldsOf c).mapIdx fun t entry =>
        (decl.ihBase c.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN t 0)
      ihs1 ihs2 := by
    suffices ∀ (k : Nat) (hk : k ≤ (decl.recFieldsOf c).length),
        TeleRel H M_ctors v_rec (fs1.reverse ++ ms1.reverse ++ ps1.reverse)
          (fs2.reverse ++ ms2.reverse ++ ps2.reverse)
          (((decl.recFieldsOf c).mapIdx fun t entry =>
            (decl.ihBase c.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN t 0).take
              k)
          (ihs1.take k) (ihs2.take k) by
      have h := this (decl.recFieldsOf c).length (Nat.le_refl _)
      rw [List.take_of_length_le (by simp), List.take_of_length_le (Nat.le_of_eq hihs.1),
        List.take_of_length_le (Nat.le_of_eq hihs.2.1)] at h
      simpa only [List.append_assoc] using h
    intro k
    induction k with
    | zero => intro _; exact .nil
    | succ r ihr =>
      intro hr
      have hprev := ihr (Nat.le_of_lt hr)
      have hltM : r < ((decl.recFieldsOf c).mapIdx fun t entry =>
          (decl.ihBase c.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN t
            0).length := by
        rw [List.length_mapIdx]; exact hr
      have hlt1 : r < ihs1.length := by rw [hihs.1]; exact hr
      have hlt2 : r < ihs2.length := by rw [hihs.2.1]; exact hr
      rw [List.take_succ_eq_append_getElem hltM, List.take_succ_eq_append_getElem hlt1,
        List.take_succ_eq_append_getElem hlt2]
      refine hprev.append (.cons ?_ ?_ ?_ .nil)
      · simp only [List.getElem_mapIdx]
        have htk1 : (ihs1.take r).reverse.length = r := by
          rw [List.length_reverse, List.length_take, hihs.1, Nat.min_eq_left (Nat.le_of_lt hr)]
        have htk2 : (ihs2.take r).reverse.length = r := by
          rw [List.length_reverse, List.length_take, hihs.2.1, Nat.min_eq_left (Nat.le_of_lt hr)]
        have hs1 := evalExpr_liftN H M_ctors v_rec
          (decl.ihBase c.fields.length (decl.recFieldsOf c)[r].1 (decl.recFieldsOf c)[r].2.1
            (decl.recFieldsOf c)[r].2.2.1 (decl.recFieldsOf c)[r].2.2.2)
          [] (ihs1.take r).reverse (fs1.reverse ++ ms1.reverse ++ ps1.reverse)
        have hs2 := evalExpr_liftN H M_ctors v_rec
          (decl.ihBase c.fields.length (decl.recFieldsOf c)[r].1 (decl.recFieldsOf c)[r].2.1
            (decl.recFieldsOf c)[r].2.2.1 (decl.recFieldsOf c)[r].2.2.2)
          [] (ihs2.take r).reverse (fs2.reverse ++ ms2.reverse ++ ps2.reverse)
        rw [List.nil_append, List.nil_append, List.length_nil, htk1] at hs1
        rw [List.nil_append, List.nil_append, List.length_nil, htk2] at hs2
        rw [hs1, hs2,
          evalExpr_ihBase huses hwf hlen hd hci hr hfs.length_left hmsLen1,
          evalExpr_ihBase huses hwf hlen hd hci hr hfs.length_right hmsLen2]
        exact (hihs.2.2 r hr).1
      · simp only [List.getElem_mapIdx]
        have htk1 : (ihs1.take r).reverse.length = r := by
          rw [List.length_reverse, List.length_take, hihs.1, Nat.min_eq_left (Nat.le_of_lt hr)]
        have hs1 := evalExpr_liftN H M_ctors v_rec
          (decl.ihBase c.fields.length (decl.recFieldsOf c)[r].1 (decl.recFieldsOf c)[r].2.1
            (decl.recFieldsOf c)[r].2.2.1 (decl.recFieldsOf c)[r].2.2.2)
          [] (ihs1.take r).reverse (fs1.reverse ++ ms1.reverse ++ ps1.reverse)
        rw [List.nil_append, List.nil_append, List.length_nil, htk1] at hs1
        rw [hs1, evalExpr_ihBase huses hwf hlen hd hci hr hfs.length_left hmsLen1]
        exact (hihs.2.2 r hr).2.1
      · simp only [List.getElem_mapIdx]
        have htk1 : (ihs1.take r).reverse.length = r := by
          rw [List.length_reverse, List.length_take, hihs.1, Nat.min_eq_left (Nat.le_of_lt hr)]
        have hs1 := evalExpr_liftN H M_ctors v_rec
          (decl.ihBase c.fields.length (decl.recFieldsOf c)[r].1 (decl.recFieldsOf c)[r].2.1
            (decl.recFieldsOf c)[r].2.2.1 (decl.recFieldsOf c)[r].2.2.2)
          [] (ihs1.take r).reverse (fs1.reverse ++ ms1.reverse ++ ps1.reverse)
        rw [List.nil_append, List.nil_append, List.length_nil, htk1] at hs1
        rw [hs1, evalExpr_ihBase huses hwf hlen hd hci hr hfs.length_left hmsLen1]
        have hget1 : ihs1.getD r H.empty = ihs1[r]'hlt1 := by
          rw [List.getD, List.getElem?_eq_getElem hlt1, Option.getD_some]
        have hget2 : ihs2.getD r H.empty = ihs2[r]'hlt2 := by
          rw [List.getD, List.getElem?_eq_getElem hlt2, Option.getD_some]
        rw [← hget1, ← hget2]; exact (hihs.2.2 r hr).2.2
  have hCombRel := hShiftedFieldsRel.append hIhsRel
  obtain ⟨hRetS, hRetEq⟩ := foldApps_sEq_curriedPi hMnS hMnEq hCombRel
  have hRetEval : evalExpr H M_ctors v_rec ((fs1 ++ ihs1).reverse ++ (ms1.reverse ++ ps1.reverse))
      (VExpr.apps (.bvar ((decl.recFieldsOf c).length + c.fields.length + (decl.types.length - 1 -
        d)))
        (c.indices.map (fun idx =>
          ((decl.shiftRec idx).liftN decl.types.length c.fields.length).liftN
            (decl.recFieldsOf c).length 0) ++
         [VExpr.apps (.const c.name decl.indLvlsInRec)
           (VExpr.bvars decl.numParams ((decl.recFieldsOf c).length + c.fields.length +
             decl.types.length) ++
            VExpr.bvars c.fields.length (decl.recFieldsOf c).length)])) = retTy := by
    rw [List.reverse_append, evalExpr_apps_foldApps, List.map_append, List.map_singleton]
    have hStack : ihs1.reverse ++ fs1.reverse ++ (ms1.reverse ++ ps1.reverse) =
        ihs1.reverse ++ fs1.reverse ++ ms1.reverse ++ ps1.reverse := by
          simp only [List.append_assoc]
    rw [hStack]
    have hRlen : ihs1.reverse.length = (decl.recFieldsOf c).length := by
      rw [List.length_reverse, hihs.1]
    have hFlen : fs1.reverse.length = c.fields.length := by
      rw [List.length_reverse, hfs.length_left]
    have hMlen : ms1.reverse.length = decl.types.length := by rw [List.length_reverse, hmsLen1]
    have hPlen : ps1.reverse.length = decl.numParams := by
      rw [List.length_reverse, hps.length_left]; rfl
    have hmsD : evalExpr H M_ctors v_rec (ihs1.reverse ++ fs1.reverse ++ ms1.reverse ++ ps1.reverse)
        (.bvar ((decl.recFieldsOf c).length + c.fields.length + (decl.types.length - 1 - d))) =
        ms1.getD d H.empty := by
      have hpos : decl.types.length - 1 - d < ms1.reverse.length := by rw [hMlen]; omega
      have hlt1 : (decl.recFieldsOf c).length + c.fields.length + (decl.types.length - 1 - d) <
          (ihs1.reverse ++ fs1.reverse ++ ms1.reverse).length := by
        simp only [List.length_append, hRlen, hFlen, hMlen]; omega
      simp only [evalExpr, List.getD, List.getElem?_append_left hlt1]
      rw [List.getElem?_append_right (by simp only [List.length_append, hRlen, hFlen]; omega)]
      have hsub : (decl.recFieldsOf c).length + c.fields.length + (decl.types.length - 1 - d) -
          (ihs1.reverse ++ fs1.reverse).length = decl.types.length - 1 - d := by
        simp only [List.length_append, hRlen, hFlen]; omega
      rw [hsub, List.getElem?_eq_getElem hpos, List.getElem_reverse,
        List.getElem?_eq_getElem (by rw [hmsLen1]; exact hd)]
      simp only [Option.getD_some]; congr 1; omega
    have hCIdxsNo := (hwf.ctors_wf decl.types[d] (List.getElem_mem hd) c (List.getElem_mem hci)).2.1
    have hIdxsMap : (c.indices.map (fun idx =>
          ((decl.shiftRec idx).liftN decl.types.length c.fields.length).liftN (decl.recFieldsOf
            c).length 0)).map
        (evalExpr H M_ctors v_rec (ihs1.reverse ++ fs1.reverse ++ ms1.reverse ++ ps1.reverse)) =
          idxs1 := by
      rw [List.map_map]
      apply List.map_congr_left
      intro e he
      have h1 := evalExpr_liftN H M_ctors v_rec ((decl.shiftRec e).liftN decl.types.length
        c.fields.length)
        [] ihs1.reverse (fs1.reverse ++ ms1.reverse ++ ps1.reverse)
      rw [List.nil_append, List.nil_append, List.length_nil, hRlen] at h1
      have h2 := evalExpr_liftN H M_ctors v_rec (decl.shiftRec e) fs1.reverse ms1.reverse
        ps1.reverse
      rw [hFlen, hMlen] at h2
      have hst : ihs1.reverse ++ fs1.reverse ++ ms1.reverse ++ ps1.reverse =
          ihs1.reverse ++ (fs1.reverse ++ ms1.reverse ++ ps1.reverse) := by
            simp only [List.append_assoc]
      simp only [Function.comp_apply]
      rw [hst, h1, h2, evalExpr_shiftRec_eq hlen (hI_meta e he).1,
        evalExpr_addCtorsInterp_indOnly hwf v_ind _ (hI_meta e he).2,
        evalExpr_addIndTypesInterp_noOcc v_ind _ (hCIdxsNo e he)]
    have hCtorApp : evalExpr H M_ctors v_rec (ihs1.reverse ++ fs1.reverse ++ ms1.reverse ++
      ps1.reverse)
        (VExpr.apps (.const c.name decl.indLvlsInRec)
          (VExpr.bvars decl.numParams ((decl.recFieldsOf c).length + c.fields.length +
            decl.types.length) ++
           VExpr.bvars c.fields.length (decl.recFieldsOf c).length)) = ctorVal1 := by
      rw [evalExpr_apps_foldApps, evalExpr_const_indLvlsInRec hlen,
        addCtorsInterp_ctor_val hwf hd hci us_ind, List.map_append]
      have htotLen : (ihs1.reverse ++ fs1.reverse ++ ms1.reverse ++ ps1.reverse).length =
          ((decl.recFieldsOf c).length + c.fields.length + decl.types.length) + decl.numParams := by
        simp only [List.length_append, hRlen, hFlen, hMlen, hPlen]
      have hbvsP : (VExpr.bvars decl.numParams ((decl.recFieldsOf c).length + c.fields.length +
        decl.types.length)).map
          (evalExpr H M_ctors v_rec (ihs1.reverse ++ fs1.reverse ++ ms1.reverse ++ ps1.reverse)) =
            ps1 := by
        rw [evalExpr_bvars H M_ctors v_rec _ _ _ (by omega),
          List.drop_left' (by simp only [List.length_append, hRlen, hFlen, hMlen]),
          List.take_of_length_le (by rw [hPlen]; exact Nat.le_refl _), List.reverse_reverse]
      have hbvsF : (VExpr.bvars c.fields.length (decl.recFieldsOf c).length).map
          (evalExpr H M_ctors v_rec (ihs1.reverse ++ fs1.reverse ++ ms1.reverse ++ ps1.reverse)) =
            fs1 := by
        rw [evalExpr_bvars H M_ctors v_rec _ _ _ (by omega),
          List.append_assoc, List.append_assoc, List.drop_left' hRlen,
          List.take_left' hFlen, List.reverse_reverse]
      rw [hbvsP, hbvsF]
      have hParamsNo := decl_params_hasIndOcc_false huses hwf
      have hpInd : TeleRel H M_ind v_ind [] [] decl.params ps1 ps1 :=
        teleRel_congr_M (fun e he ρ =>
          (evalExpr_addIndTypesInterp_noOcc v_ind ρ (hParamsNo e he)).symm)
          hps.refl_left
      have hPF := hpInd.append (by rw [List.append_nil]; exact hfs.refl_left)
      rw [foldApps_curriedLam H M_ind v_ind hPF, List.append_nil, List.reverse_append,
        List.drop_left' hFlen, List.take_left' hFlen]
      simp only [List.reverse_reverse]
      rfl
    rw [hmsD, hIdxsMap, hCtorApp]
  rw [hRetEval] at hRetS hRetEq
  exact ⟨hRetS, hRetEq⟩

end

end LeanQbe.T.Examples.LeanKernel.Spec.Model
