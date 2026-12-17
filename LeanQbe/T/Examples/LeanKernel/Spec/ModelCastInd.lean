/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Inductive `DefEqSemHasType` Preservation (`LeanKernel/Spec/ModelCastInd`)

Completes `DefEqSemHasType` preservation across inductive declarations (`0` `sorry`,
`0` custom axioms, `<= std3`, `0` ISA imports, `0` edits to `ModelInd*`):
- Shared helpers (`recPrefix_noRec`, `split_recPrefix`, `ctor_indices_teleRel`,
  `minorBase_teleMem_and_ret`, `isDiscrete_empty`, `recName_okConst`),
- `projRedDefEqs_semHasType`: head-spine `SemHasType` on `decl.projRedDefEqs`,
- `iotaDefEqs_semHasType`: head-spine `SemHasType` on `decl.iotaDefEqs`,
- `defEqSemHasType_addInduct`: full `DefEqSemHasType` preservation across `VInductDecl.addInduct`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.ModelCastInd

open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase

-- Architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Spec.ModelCastInd leaked arch imports: {arch.toList}"

public section

/-! ## 1. Shared Inductive Helpers -/

theorem recPrefix_noRec {env : VEnv} {decl : VInductDecl}
    (huses : EnvUsesOnlyDeclared env) (hwf : decl.WF env) :
    ∀ A ∈ decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele,
      A.hasConst (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false := by
  intro A hA
  rcases List.mem_append.mp hA with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
      rw [hasConst_shiftRec]
      exact hasConst_noRec_of_indOnly hwf (decl_params_levelWF_and_indOnly huses hwf e he).2
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h2
      simp only [VInductDecl.motiveTele, List.length_mapIdx] at hk
      simp only [VInductDecl.motiveTele, List.getElem_mapIdx, hasConst_liftN]
      exact motiveBase_noRec huses hwf hk
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h3
    simp only [VInductDecl.minorTele, List.length_mapIdx] at hk
    simp only [VInductDecl.minorTele, List.getElem_mapIdx, hasConst_liftN]
    obtain ⟨d, hd, ci, hci, hall⟩ := allCtors_getElem_spec decl hk
    rw [hall]
    exact minorBase_noRec huses hwf hd hci

theorem split_recPrefix {InBound : Nat → Prop} {H : SemHierarchy InBound}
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

theorem ctor_indices_teleRel {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us.length = decl.uvars) (hok : okInd us)
    {d : Nat} (hd : d < decl.types.length) {ci : Nat} (hci : ci < decl.types[d].ctors.length)
    {ps1 ps2 fs1 fs2 : List H.Val}
    (hps : TeleRel H M (fun i => us.getD i 0) [] [] decl.params ps1 ps2)
    (hfs : TeleRel H (addIndTypesInterp H M decl (indFamilyX H M decl)) (fun i => us.getD i 0)
      ps1.reverse ps2.reverse decl.types[d].ctors[ci].fields fs1 fs2) :
    let v := fun i => us.getD i 0
    TeleRel H M v ps1.reverse ps2.reverse decl.types[d].indices
      (decl.types[d].ctors[ci].indices.map (evalExpr H M v (fs1.reverse ++ ps1.reverse)))
      (decl.types[d].ctors[ci].indices.map (evalExpr H M v (fs2.reverse ++ ps2.reverse))) := by
  intro v
  let c := decl.types[d].ctors[ci]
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

private theorem liftN_liftN_zero_mc (e : VExpr) (n m : Nat) :
    (e.liftN n 0).liftN m 0 = e.liftN (n + m) 0 := by
  suffices ∀ (e : VExpr) (c : Nat), (e.liftN n c).liftN m c = e.liftN (n + m) c from this e 0
  intro e0
  induction e0 with
  | bvar i =>
    intro c
    simp only [VExpr.liftN]
    split
    · rename_i hle
      have hle2 : c ≤ i + n := by omega
      simp only [VExpr.liftN, ite_eq_left hle2]; congr 1; omega
    · rename_i hlt
      simp only [VExpr.liftN, ite_eq_right hlt]
  | sort _ => intro _; rfl
  | const _ _ => intro _; rfl
  | app f a ihf iha => intro c; simp only [VExpr.liftN, ihf c, iha c]
  | lam A b ihA ihb => intro c; simp only [VExpr.liftN, ihA c, ihb (c + 1)]
  | forallE A B ihA ihB => intro c; simp only [VExpr.liftN, ihA c, ihB (c + 1)]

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

theorem field_closedN {env : VEnv} {decl : VInductDecl} (hwf : decl.WF env)
    {it : VInductType} {c : VInductCtor} (hit : it ∈ decl.types) (hc : c ∈ it.ctors)
    {k : Nat} (hk : k < c.fields.length) :
    c.fields[k].ClosedN (decl.numParams + k) := by
  have hCwf := (hwf.synth_closed.2.1 it hit c hc).2
  have hPeel : ∀ (ts : List VExpr) (b : VExpr) (depth : Nat),
      (VExpr.foralls ts b).ClosedN depth →
      ∀ (m : Nat) (hm : m < ts.length), ts[m].ClosedN (depth + m) := by
    intro ts b
    induction ts with
    | nil => intro _ _ m hm; cases hm
    | cons A rs ih =>
      intro depth hcl m hm
      simp only [VExpr.foralls, List.foldr_cons, VExpr.ClosedN] at hcl
      cases m with
      | zero => simpa using hcl.1
      | succ m' =>
        have h1 := ih (depth + 1) hcl.2 m' (Nat.lt_of_succ_lt_succ hm)
        simpa [Nat.add_assoc, Nat.add_comm 1] using h1
  have h1 := hPeel (decl.params ++ c.fields) _ 0 hCwf (decl.params.length + k)
    (by rw [List.length_append]; exact Nat.add_lt_add_left hk _)
  simp only [List.getElem_append_right (Nat.le_add_right _ k), Nat.add_sub_cancel_left] at h1
  simpa only [VInductDecl.numParams, Nat.zero_add] using h1

private theorem vCtorFieldsWFB_sort_wf {InBound : Nat → Prop} {bud : VBudget}
    {decl : VInductDecl} {envInd : VEnv} {v : Nat → Nat} :
    ∀ {fi : Nat} {Γ fs : List VExpr} {ss : List VLevel},
      VCtorFieldsWFB InBound bud decl envInd v fi Γ fs ss →
      ∀ (m : Nat) (hm : m < ss.length), ss[m].WF decl.uvars
  | _, _, _, _, .nil, _, hm => by cases hm
  | _, _, _, _, .cons hwfU _ _ _ _ _, 0, _ => hwfU
  | _, _, _, _, .cons _ _ _ _ _ hrest, k + 1, hk =>
    vCtorFieldsWFB_sort_wf hrest k (Nat.lt_of_succ_lt_succ hk)

private theorem rawLam_empty_dom {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (f : H.Val → H.Val) : H.rawLam H.empty f = H.empty := by
  apply H.ext; intro p
  simp [H.mem_rawLam, H.not_mem_empty]

private theorem foralls_instL_mc (ls : List VLevel) :
    ∀ (tele : List VExpr) (ret : VExpr),
      (VExpr.foralls tele ret).instL ls = VExpr.foralls (tele.map (·.instL ls)) (ret.instL ls)
  | [], _ => rfl
  | A :: rest, ret => by
    simp only [VExpr.foralls, List.foldr_cons, List.map_cons, VExpr.instL]
    congr 1; exact foralls_instL_mc ls rest ret

private theorem teleMem_congr_instL {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v v' : Nat → Nat} {ls : List VLevel}
    (hv : ∀ k, (ls.map (VLevel.eval v)).getD k 0 = v' k) :
    ∀ {ρ : List H.Val} {tele : List VExpr} {xs : List H.Val},
      TeleMem H M v' ρ tele xs →
      TeleMem H M v ρ (tele.map (·.instL ls)) xs
  | _, [], [], .nil => .nil
  | ρ, A :: rest, x :: xs, .cons hx htl => by
    simp only [List.map_cons]
    have hEv : evalExpr H M v ρ (A.instL ls) = evalExpr H M v' ρ A := by
      rw [evalExpr_instL]; congr 1; funext k; rw [← getD_map_eval_mc, hv k]
    exact .cons (hEv.symm ▸ hx) (teleMem_congr_instL hv htl)

theorem isDiscrete_empty {InBound : Nat → Prop} (H : SemHierarchy InBound) :
    H.IsDiscrete H.empty := by
  intro x y hxy
  have hSnd : H.snd H.empty = H.empty := by
    unfold SemHierarchy.snd
    rw [dite_eq_right]
    rintro ⟨a, b, hab⟩
    exact H.pair_ne_empty a b hab.symm
  rw [SemHierarchy.sEq, SemHierarchy.rel, hSnd] at hxy
  exact False.elim (H.not_mem_empty _ hxy)

theorem recName_okConst {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {decl : VInductDecl} {okInd : List Nat → Prop} (hwf : decl.WF env)
    {d : Nat} (hd : d < decl.types.length) {us_rec : List Nat}
    (hok : okInd (usIndOfRec decl us_rec)) (hBelim : InBound (elimUnivOfRec decl us_rec)) :
    (addInductBudget (InBound := InBound) bud decl okInd).okConst
      decl.types[d].name.mkRec us_rec := by
  dsimp only [addInductBudget]
  have hnc : decl.indNames.contains decl.types[d].name.mkRec = false := by
    rw [← findIndIdx_none_iff]
    cases h0 : decl.findIndIdx decl.types[d].name.mkRec with
    | none => rfl
    | some d' =>
      obtain ⟨hd', hnm'⟩ := findIndIdx_some_getElem decl decl.types[d].name.mkRec h0
      exact False.elim (ind_not_rec_name hwf hd'
        (List.mem_map.mpr ⟨decl.types[d], List.getElem_mem hd, hnm'.symm⟩))
  have hncC : (decl.types.flatMap fun it' =>
      it'.ctors.map VInductCtor.name).contains decl.types[d].name.mkRec = false := by
    cases h0 : (decl.types.flatMap fun it' =>
        it'.ctors.map VInductCtor.name).contains decl.types[d].name.mkRec with
    | false => rfl
    | true =>
      have hm := List.contains_iff_mem.mp h0
      obtain ⟨it', hit', hc'⟩ := List.mem_flatMap.mp hm
      obtain ⟨d', hd', rfl⟩ := List.mem_iff_getElem.mp hit'
      obtain ⟨ci', hci', hEq⟩ := List.mem_iff_getElem.mp hc'
      simp only [List.length_map] at hci'
      simp only [List.getElem_map] at hEq
      exact False.elim (ctor_not_rec_name hwf hd' hci'
        (List.mem_map.mpr ⟨decl.types[d], List.getElem_mem hd, hEq.symm⟩))
  have hrc : (decl.types.map fun it' => it'.name.mkRec).contains
      decl.types[d].name.mkRec = true :=
    List.contains_iff_mem.mpr
      (List.mem_map.mpr ⟨decl.types[d], List.getElem_mem hd, rfl⟩)
  simp only [hnc, hncC, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hrc]
  exact ⟨hok, hBelim⟩

/-- Shared `minorBase` telescope membership and return-type evaluation helper used by both
`iotaDefEqs_semHasType` and `oneCtorProjSem_addInduct`. -/
theorem minorBase_teleMem_and_ret {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {env : VEnv} {M : ConstInterp H} {decl : VInductDecl} {us_rec : List Nat}
    (huses : EnvUsesOnlyDeclared env) (hwf : decl.WF env)
    (hlen : us_rec.length = decl.recUvars)
    {d : Nat} (hd : d < decl.types.length) {ci : Nat} (hci : ci < decl.types[d].ctors.length)
    {ps ms fs ihs : List H.Val}
    (hps : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0) [] [] decl.params ps ps)
    (hmsLen : ms.length = decl.types.length)
    (hfs : TeleRel H (addIndTypesInterp H M decl (indFamilyX H M decl))
      (fun i => (usIndOfRec decl us_rec).getD i 0) ps.reverse ps.reverse
      decl.types[d].ctors[ci].fields fs fs)
    (hihsLen : ihs.length = (decl.recFieldsOf decl.types[d].ctors[ci]).length)
    (hihsMem : ∀ (t : Nat) (ht : t < (decl.recFieldsOf decl.types[d].ctors[ci]).length),
      let v_ind := fun i => (usIndOfRec decl us_rec).getD i 0
      let c := decl.types[d].ctors[ci]
      let entry := (decl.recFieldsOf c)[t]
      let ty := curriedPi H M v_ind ((fs.take entry.1).reverse ++ ps.reverse) entry.2.1 fun ρ' =>
        let xs := (ρ'.take entry.2.1.length).reverse
        foldApps H (ms.getD entry.2.2.1 H.empty)
          (entry.2.2.2.map (evalExpr H M v_ind ρ') ++ [foldApps H (fs.getD entry.1 H.empty) xs])
      H.mem (ihs[t]'(hihsLen ▸ ht)) (H.car ty)) :
    let us_ind := usIndOfRec decl us_rec
    let v_ind := fun i => us_ind.getD i 0
    let v_rec := fun i => us_rec.getD i 0
    let M_rec := addInductInterp H M decl
    let c := decl.types[d].ctors[ci]
    let mTele := (c.fields.mapIdx fun i fi => (decl.shiftRec fi).liftN decl.types.length i) ++
      ((decl.recFieldsOf c).mapIdx fun t entry =>
        (decl.ihBase c.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN t 0)
    let mRet := VExpr.apps
      (.bvar ((decl.recFieldsOf c).length + c.fields.length + (decl.types.length - 1 - d)))
      (c.indices.map (fun idx =>
        ((decl.shiftRec idx).liftN decl.types.length c.fields.length).liftN
          (decl.recFieldsOf c).length 0) ++
       [VExpr.apps (.const c.name decl.indLvlsInRec)
         (VExpr.bvars decl.numParams
            ((decl.recFieldsOf c).length + c.fields.length + decl.types.length) ++
          VExpr.bvars c.fields.length (decl.recFieldsOf c).length)])
    TeleMem H M_rec v_rec (ms.reverse ++ ps.reverse) mTele (fs ++ ihs) ∧
    evalExpr H M_rec v_rec ((fs ++ ihs).reverse ++ (ms.reverse ++ ps.reverse)) mRet =
      foldApps H (ms.getD d H.empty)
        (c.indices.map (evalExpr H M v_ind (fs.reverse ++ ps.reverse)) ++
          [if decl.level.eval v_ind = 0 then H.empty
           else packNode H M decl v_ind (canonTele H M v_ind [] decl.params ps).reverse
             d ci c fs]) := by
  intro us_ind v_ind v_rec M_rec c mTele mRet
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  let M_ctors := addCtorsInterp H M M_ind decl
  obtain ⟨hF_meta, hI_meta⟩ := decl_ctorFields_levelWF_and_indOnly huses hwf hd hci
  have hMinNoRec := minorBase_noRec huses hwf hd hci
  unfold VInductDecl.minorBase at hMinNoRec
  obtain ⟨hTeleNoRec, hRetNoRec⟩ := hasConst_foralls_false hMinNoRec
  have hShiftedFieldsRel : TeleRel H M_ctors v_rec (ms.reverse ++ ps.reverse)
      (ms.reverse ++ ps.reverse)
      (c.fields.mapIdx fun i fi => (decl.shiftRec fi).liftN decl.types.length i) fs fs := by
    have hmapEq : (c.fields.mapIdx fun i fi => (decl.shiftRec fi).liftN decl.types.length i) =
        (c.fields.map decl.shiftRec).mapIdx fun i fi =>
          fi.liftN ms.reverse.length (([] : List H.Val).length + i) := by
      apply List.ext_getElem (by simp)
      intro i _ _
      simp only [List.getElem_mapIdx, List.getElem_map, List.length_nil, Nat.zero_add,
        List.length_reverse, hmsLen]
    rw [hmapEq]
    have h1 : TeleRel H M_ctors v_rec ([] ++ ps.reverse) ([] ++ ps.reverse)
        (c.fields.map decl.shiftRec) fs fs := by
      rw [List.nil_append, teleRel_shiftRec hlen (fun e he => (hF_meta e he).1)]
      exact teleRel_congr_M (fun e he ρ =>
        (evalExpr_addCtorsInterp_indOnly hwf v_ind ρ (hF_meta e he).2).symm) hfs
    have h2 := (teleRel_mapIdx_liftN_iff (H := H) (M := M_ctors) (v := v_rec)
      (tele := c.fields.map decl.shiftRec) (ρ1a := []) (ρ1mid := ms.reverse) (ρ1b := ps.reverse)
      (ρ2a := []) (ρ2mid := ms.reverse) (ρ2b := ps.reverse) rfl rfl).mpr h1
    simpa only [List.nil_append] using h2
  have hIhsTM : TeleMem H M_ctors v_rec (fs.reverse ++ (ms.reverse ++ ps.reverse))
      ((decl.recFieldsOf c).mapIdx fun t entry =>
        (decl.ihBase c.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN t 0)
      ihs := by
    suffices ∀ (k : Nat) (hk : k ≤ (decl.recFieldsOf c).length),
        TeleMem H M_ctors v_rec (fs.reverse ++ ms.reverse ++ ps.reverse)
          (((decl.recFieldsOf c).mapIdx fun t entry =>
            (decl.ihBase c.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN t
              0).take k)
          (ihs.take k) by
      have h := this (decl.recFieldsOf c).length (Nat.le_refl _)
      rw [List.take_of_length_le (by simp), List.take_of_length_le (Nat.le_of_eq hihsLen)] at h
      simpa only [List.append_assoc] using h
    intro k
    induction k with
    | zero => intro _; exact .nil
    | succ r ihr =>
      intro hr
      have hprev := ihr (Nat.le_of_lt hr)
      have hltM : r < ((decl.recFieldsOf c).mapIdx fun t entry =>
          (decl.ihBase c.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN t
            0).length := by rw [List.length_mapIdx]; exact hr
      have hltI : r < ihs.length := by rw [hihsLen]; exact hr
      rw [List.take_succ_eq_append_getElem hltM, List.take_succ_eq_append_getElem hltI]
      refine teleMem_append hprev (.cons ?_ .nil)
      simp only [List.getElem_mapIdx]
      have htk : (ihs.take r).reverse.length = r := by
        rw [List.length_reverse, List.length_take, hihsLen, Nat.min_eq_left (Nat.le_of_lt hr)]
      have hs := evalExpr_liftN H M_ctors v_rec
        (decl.ihBase c.fields.length (decl.recFieldsOf c)[r].1 (decl.recFieldsOf c)[r].2.1
          (decl.recFieldsOf c)[r].2.2.1 (decl.recFieldsOf c)[r].2.2.2)
        [] (ihs.take r).reverse (fs.reverse ++ ms.reverse ++ ps.reverse)
      rw [List.nil_append, List.nil_append, List.length_nil, htk] at hs
      rw [hs, evalExpr_ihBase huses hwf hlen hd hci hr hfs.length_left hmsLen]
      exact hihsMem r hr
  have hCombTM : TeleMem H M_rec v_rec (ms.reverse ++ ps.reverse) mTele (fs ++ ihs) := by
    have h0 := teleMem_append (teleMem_of_teleRel hShiftedFieldsRel) hIhsTM
    exact teleMem_congr_M (fun A hA ρ' =>
      (evalExpr_addInductInterp_noRec v_rec ρ' (hTeleNoRec A hA)).symm) h0
  have hRetEval : evalExpr H M_rec v_rec ((fs ++ ihs).reverse ++ (ms.reverse ++ ps.reverse)) mRet =
      foldApps H (ms.getD d H.empty)
        (c.indices.map (evalExpr H M v_ind (fs.reverse ++ ps.reverse)) ++
          [if decl.level.eval v_ind = 0 then H.empty
           else packNode H M decl v_ind (canonTele H M v_ind [] decl.params ps).reverse
             d ci c fs]) := by
    rw [evalExpr_addInductInterp_noRec v_rec _ hRetNoRec]
    rw [List.reverse_append, evalExpr_apps_foldApps, List.map_append, List.map_singleton]
    have hStack : ihs.reverse ++ fs.reverse ++ (ms.reverse ++ ps.reverse) =
        ihs.reverse ++ fs.reverse ++ ms.reverse ++ ps.reverse := by
      simp only [List.append_assoc]
    rw [hStack]
    have hRlen : ihs.reverse.length = (decl.recFieldsOf c).length := by
      rw [List.length_reverse, hihsLen]
    have hFlen : fs.reverse.length = c.fields.length := by
      rw [List.length_reverse, hfs.length_left]
    have hMlen : ms.reverse.length = decl.types.length := by rw [List.length_reverse, hmsLen]
    have hPlen : ps.reverse.length = decl.numParams := by
      rw [List.length_reverse, hps.length_left]; rfl
    have hmsD : evalExpr H M_ctors v_rec (ihs.reverse ++ fs.reverse ++ ms.reverse ++ ps.reverse)
        (.bvar ((decl.recFieldsOf c).length + c.fields.length + (decl.types.length - 1 - d))) =
        ms.getD d H.empty := by
      have hpos : decl.types.length - 1 - d < ms.reverse.length := by rw [hMlen]; omega
      have hlt1 : (decl.recFieldsOf c).length + c.fields.length + (decl.types.length - 1 - d) <
          (ihs.reverse ++ fs.reverse ++ ms.reverse).length := by
        simp only [List.length_append, hRlen, hFlen, hMlen]; omega
      simp only [evalExpr, List.getD, List.getElem?_append_left hlt1]
      rw [List.getElem?_append_right (by simp only [List.length_append, hRlen, hFlen]; omega)]
      have hsub : (decl.recFieldsOf c).length + c.fields.length + (decl.types.length - 1 - d) -
          (ihs.reverse ++ fs.reverse).length = decl.types.length - 1 - d := by
        simp only [List.length_append, hRlen, hFlen]; omega
      rw [hsub, List.getElem?_eq_getElem hpos, List.getElem_reverse,
        List.getElem?_eq_getElem (by rw [hmsLen]; exact hd)]
      simp only [Option.getD_some]; congr 1; omega
    have hCIdxsNo := (hwf.ctors_wf decl.types[d] (List.getElem_mem hd) c (List.getElem_mem hci)).2.1
    have hIdxsMap : (c.indices.map (fun idx =>
          ((decl.shiftRec idx).liftN decl.types.length c.fields.length).liftN
            (decl.recFieldsOf c).length 0)).map
        (evalExpr H M_ctors v_rec (ihs.reverse ++ fs.reverse ++ ms.reverse ++ ps.reverse)) =
          c.indices.map (evalExpr H M v_ind (fs.reverse ++ ps.reverse)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro e he
      have h1 := evalExpr_liftN H M_ctors v_rec ((decl.shiftRec e).liftN decl.types.length
        c.fields.length) [] ihs.reverse (fs.reverse ++ ms.reverse ++ ps.reverse)
      rw [List.nil_append, List.nil_append, List.length_nil, hRlen] at h1
      have h2 := evalExpr_liftN H M_ctors v_rec (decl.shiftRec e) fs.reverse ms.reverse ps.reverse
      rw [hFlen, hMlen] at h2
      have hst : ihs.reverse ++ fs.reverse ++ ms.reverse ++ ps.reverse =
          ihs.reverse ++ (fs.reverse ++ ms.reverse ++ ps.reverse) := by
        simp only [List.append_assoc]
      simp only [Function.comp_apply]
      rw [hst, h1, h2, evalExpr_shiftRec_eq hlen (hI_meta e he).1,
        evalExpr_addCtorsInterp_indOnly hwf v_ind _ (hI_meta e he).2,
        evalExpr_addIndTypesInterp_noOcc v_ind _ (hCIdxsNo e he)]
    have hCtorApp : evalExpr H M_ctors v_rec (ihs.reverse ++ fs.reverse ++ ms.reverse ++ ps.reverse)
        (VExpr.apps (.const c.name decl.indLvlsInRec)
          (VExpr.bvars decl.numParams
             ((decl.recFieldsOf c).length + c.fields.length + decl.types.length) ++
           VExpr.bvars c.fields.length (decl.recFieldsOf c).length)) =
        (if decl.level.eval v_ind = 0 then H.empty
         else packNode H M decl v_ind (canonTele H M v_ind [] decl.params ps).reverse
           d ci c fs) := by
      rw [evalExpr_apps_foldApps, evalExpr_const_indLvlsInRec hlen,
        addCtorsInterp_ctor_val hwf hd hci us_ind, List.map_append]
      have htotLen : (ihs.reverse ++ fs.reverse ++ ms.reverse ++ ps.reverse).length =
          ((decl.recFieldsOf c).length + c.fields.length + decl.types.length) + decl.numParams := by
        simp only [List.length_append, hRlen, hFlen, hMlen, hPlen]
      have hbvsP : (VExpr.bvars decl.numParams
          ((decl.recFieldsOf c).length + c.fields.length + decl.types.length)).map
          (evalExpr H M_ctors v_rec (ihs.reverse ++ fs.reverse ++ ms.reverse ++ ps.reverse)) =
            ps := by
        rw [evalExpr_bvars H M_ctors v_rec _ _ _ (by omega),
          List.drop_left' (by simp only [List.length_append, hRlen, hFlen, hMlen]),
          List.take_of_length_le (by rw [hPlen]; exact Nat.le_refl _), List.reverse_reverse]
      have hbvsF : (VExpr.bvars c.fields.length (decl.recFieldsOf c).length).map
          (evalExpr H M_ctors v_rec (ihs.reverse ++ fs.reverse ++ ms.reverse ++ ps.reverse)) =
            fs := by
        rw [evalExpr_bvars H M_ctors v_rec _ _ _ (by omega),
          List.append_assoc, List.append_assoc, List.drop_left' hRlen,
          List.take_left' hFlen, List.reverse_reverse]
      rw [hbvsP, hbvsF]
      have hParamsNo := decl_params_hasIndOcc_false huses hwf
      have hpInd : TeleRel H M_ind v_ind [] [] decl.params ps ps :=
        teleRel_congr_M (fun e he ρ =>
          (evalExpr_addIndTypesInterp_noOcc v_ind ρ (hParamsNo e he)).symm) hps
      have hPF := hpInd.append (by rw [List.append_nil]; exact hfs)
      rw [foldApps_curriedLam H M_ind v_ind hPF, List.append_nil, List.reverse_append,
        List.drop_left' hFlen, List.take_left' hFlen]
      simp only [List.reverse_reverse]
      rfl
    rw [hmsD, hIdxsMap, hCtorApp]
  exact ⟨hCombTM, hRetEval⟩

/-! ## 2. `projRedDefEqs_semHasType` -/

private theorem projRedDefEqs_motive_mem {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat} {it : VInductType} {c : VInductCtor}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us.length = decl.uvars) (hok : okInd us)
    (hts : decl.types = [it]) (hidxs : it.indices = []) (hcs : it.ctors = [c])
    (hnoRec : decl.isRec = false) (hle : decl.largeElim = true)
    {i : Nat} (hi : i < c.fields.length)
    {ps fs : List H.Val}
    (hpsM : TeleRel H M (fun k => us.getD k 0) [] [] decl.params ps ps)
    (hfsM : TeleRel H M (fun k => us.getD k 0) ps.reverse ps.reverse c.fields fs fs) :
    let v := fun k => us.getD k 0
    let M_rec := addInductInterp H M decl
    let ρ := fs.reverse ++ ps.reverse
    let paramsF := VExpr.bvars decl.numParams c.fields.length
    let params1 := paramsF.map fun p => p.liftN 1 0
    let prev1 := mkStructProjs it.name c.fields c.fieldSorts params1 decl.indLvls (.bvar 0) i
    let indApp := VExpr.apps (.const it.name decl.indLvls) paramsF
    let motiveBody := ((c.fields.getD i (.sort .zero)).instL decl.indLvls).instList
      (params1 ++ prev1)
    let motiveExpr := VExpr.lam indApp motiveBody
    let us_rec := (c.fieldSorts.getD i .zero).eval v :: us
    let v_rec := fun k => us_rec.getD k 0
    let psCanon := canonTele H M v [] decl.params ps
    H.mem (evalExpr H M_rec v ρ motiveExpr)
      (H.car (evalExpr H M_rec v_rec ps.reverse (decl.motiveBase it))) ∧
    (∀ (x : H.Val), H.mem x (H.car (indFamilyX H M decl 0 us ps.reverse [])) →
      ∀ nrX, ValidNR H M decl v psCanon.reverse c nrX →
        (if decl.level.eval v = 0 then True
         else x = H.pair (H.pair (H.pair (H.natVal 0) (H.natVal 0))
           (encodeList H nrX)) H.empty) →
        H.rawApp (evalExpr H M_rec v ρ motiveExpr) x =
          evalExpr H M v ((nrX.reverse.take i).reverse ++ ps.reverse) c.fields[i]) := by
  intro v M_rec ρ paramsF params1 prev1 indApp motiveBody motiveExpr us_rec v_rec psCanon
  have hd0 : 0 < decl.types.length := by rw [hts]; exact Nat.zero_lt_one
  have hit0 : decl.types[0]'hd0 = it := by simp [hts]
  have hci0 : 0 < (decl.types[0]'hd0).ctors.length := by rw [hit0, hcs]; exact Nat.zero_lt_one
  have hc0 : (decl.types[0]'hd0).ctors[0]'hci0 = c := by simp [hts, hcs]
  obtain ⟨hNoOcc, _⟩ := nonRec_fields_noOcc hnoRec
    (by rw [hts]; exact List.mem_cons_self) (by rw [hcs]; exact List.mem_cons_self)
  have hParamsNo := decl_params_hasIndOcc_false huses hwfb.wf
  have hF_meta := decl_ctorFields_levelWF_and_indOnly huses hwfb.wf hd0 hci0
  rw [hc0] at hF_meta
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  have hcl1 : (decl.addIndTypes env).Closed :=
    VInductDecl.closed_addIndTypes hcl hwfb.wf.synth_closed
  have hMind : EnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env) M_ind :=
    envModel_addIndTypes_final hcl huses hM hwfb
  have hctorsWfb := (hwfb.ok_valid us hlen hok).2.2.2 it
    (by rw [hts]; exact List.mem_cons_self) c (by rw [hcs]; exact List.mem_cons_self)
  obtain ⟨hiSort, hBu, _⟩ := vCtorFieldsWFB_getElem hctorsWfb.1 i hi
  have hgetF : c.fields.getD i (.sort .zero) = c.fields[i] := by
    rw [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hgetU : c.fieldSorts.getD i .zero = c.fieldSorts[i] := by
    rw [List.getD, List.getElem?_eq_getElem hiSort, Option.getD_some]
  have hFteleM : ∀ A ∈ c.fields, ∀ ρ',
      evalExpr H M_rec v ρ' A = evalExpr H M v ρ' A := fun A hA ρ' =>
    (evalExpr_addInductInterp_noRec v ρ'
      (hasConst_noRec_of_indOnly hwfb.wf (hF_meta.1 A hA).2)).trans
      ((evalExpr_addCtorsInterp_indOnly hwfb.wf v ρ' (hF_meta.1 A hA).2).trans
        (evalExpr_addIndTypesInterp_noOcc v ρ' (hNoOcc A hA)))
  have hNotCtor0 : it.name ∉ decl.types.flatMap fun it' => it'.ctors.map VInductCtor.name := by
    have hnd := hwfb.wf.names_nodup
    simp only [VInductDecl.allDeclaredNames, List.nodup_append] at hnd
    intro hm
    exact hnd.1.2.2 it.name
      (List.mem_map.mpr ⟨it, by rw [hts]; exact List.mem_cons_self, rfl⟩) it.name hm rfl
  have hIndNotRec : it.name ∉ decl.types.map fun it' => it'.name.mkRec := by
    have h0 := ind_not_rec_name hwfb.wf hd0; rwa [hit0] at h0
  have hRecLen : us_rec.length = decl.recUvars := by
    simp [us_rec, VInductDecl.recUvars, hle, hlen]
  have hUsInd : usIndOfRec decl us_rec = us := by simp [usIndOfRec, us_rec, hle]
  have hpEv : ∀ extra : List H.Val,
      (paramsF.map fun p => p.liftN extra.length 0).map
        (evalExpr H M_rec v (extra ++ ρ)) = ps :=
    fun extra => evalExpr_bvars_liftN_ps H M_rec v (by simp [hfsM.length_left])
      hpsM.length_left extra
  have hpEv0 : paramsF.map (evalExpr H M_rec v ρ) = ps := by
    have h := evalExpr_bvars_slice H M_rec v (pre := fs.reverse) (mid := ps) (post := [])
    simpa only [List.append_nil, List.length_reverse, hfsM.length_left, hpsM.length_left,
      VInductDecl.numParams, paramsF, ρ] using h
  have hIndHead : M_ind.val it.name us =
      curriedLam H M v [] (decl.params ++ []) fun fullRev =>
        indFamilyX H M decl 0 us (fullRev.drop 0) (fullRev.take 0) := by
    have hf0 := findIndIdx_getElem hwfb.wf hd0
    rw [hit0] at hf0
    dsimp only [M_ind, addIndTypesInterp]
    rw [hf0]; dsimp only
    rw [List.getElem?_eq_getElem hd0, hit0]; dsimp only
    rw [hidxs]; rfl
  have hEvalInd : evalExpr H M_rec v ρ indApp = indFamilyX H M decl 0 us ps.reverse [] := by
    dsimp only [indApp]
    rw [evalExpr_apps_foldApps, hpEv0, evalExpr_const_indLvls H M_rec decl hlen,
      addInductInterp_not_rec hIndNotRec, addCtorsInterp_not_ctor hNotCtor0, hIndHead,
      List.append_nil, foldApps_curriedLam H M v hpsM, List.append_nil, List.drop_zero,
      List.take_zero]
  have hIndS : H.IsSetoid (indFamilyX H M decl 0 us ps.reverse []) := by
    have h0 := (indFamilyX_eq_and_isSetoid hcl huses hM hwfb hlen hok hd0 hpsM
      (by rw [hit0, hidxs]; exact .nil)).2
    rwa [List.reverse_nil] at h0
  have hMotBodyOf : ∀ (x : H.Val),
      H.mem x (H.car (indFamilyX H M decl 0 us ps.reverse [])) →
      ∀ nrX, ValidNR H M decl v psCanon.reverse c nrX →
        (if decl.level.eval v = 0 then True
         else x = H.pair (H.pair (H.pair (H.natVal 0) (H.natVal 0))
           (encodeList H nrX)) H.empty) →
        evalExpr H M_rec v (x :: ρ) motiveBody =
          evalExpr H M v ((nrX.reverse.take i).reverse ++ ps.reverse) c.fields[i] := by
    intro x hx nrX hnrX hStrX
    have hp1 : ∀ extra : List H.Val,
        (params1.map fun p => p.liftN extra.length 0).map
          (evalExpr H M_rec v (extra ++ (x :: ρ))) = ps := by
      intro extra
      have h1 := hpEv (extra ++ [x])
      have hmap : params1.map (fun p => p.liftN extra.length 0) =
          paramsF.map (fun p => p.liftN (extra ++ [x]).length 0) := by
        dsimp only [params1]; rw [List.map_map]
        apply List.map_congr_left; intro p _
        dsimp only [Function.comp]
        rw [liftN_liftN_zero_mc, List.length_append, List.length_singleton, Nat.add_comm]
      rw [hmap]
      simpa only [List.append_assoc, List.singleton_append] using h1
    have hPrevX : prev1.map (evalExpr H M_rec v (x :: ρ)) = nrX.reverse.take i :=
      evalExpr_mkStructProjs hcl huses hM hsub hwfb hlen hok hts hidxs hcs hnoRec hle
        hpsM i (Nat.le_of_lt hi) (x :: ρ) params1 (.bvar 0) x nrX hp1 rfl hx hnrX hStrX
    have hParX : params1.map (evalExpr H M_rec v (x :: ρ)) = ps := by
      have h0 := hp1 []
      have hmap : params1.map (fun p => p.liftN ([] : List H.Val).length 0) = params1 := by
        apply List.ext_getElem (by simp); intro k _ _; simp [VExpr.liftN_zero]
      rwa [hmap, List.nil_append] at h0
    dsimp only [motiveBody]
    rw [hgetF, VInductDecl.indLvls, VExpr.instL_id (hF_meta.1 _ (List.getElem_mem hi)).1,
      evalExpr_instList H M_rec v, List.map_append, hParX, hPrevX, List.reverse_append]
    have hlenPre : ((nrX.reverse.take i).reverse ++ ps.reverse).length = decl.numParams + i := by
      rw [List.length_append, List.length_reverse, List.length_reverse, List.length_take,
        List.length_reverse, hnrX.1, hpsM.length_left]
      dsimp only [VInductDecl.numParams]; omega
    rw [evalExpr_closedN H M_rec v (ρ := (nrX.reverse.take i).reverse ++ ps.reverse)
        (ρ' := x :: ρ) (by rw [hlenPre]
                           exact field_closedN hwfb.wf (by rw [hts]; exact List.mem_cons_self)
                             (by rw [hcs]; exact List.mem_cons_self) hi),
      hFteleM _ (List.getElem_mem hi)]
  have hMotApp : ∀ (x : H.Val),
      H.mem x (H.car (indFamilyX H M decl 0 us ps.reverse [])) →
      ∀ nrX, ValidNR H M decl v psCanon.reverse c nrX →
        (if decl.level.eval v = 0 then True
         else x = H.pair (H.pair (H.pair (H.natVal 0) (H.natVal 0))
           (encodeList H nrX)) H.empty) →
        H.rawApp (evalExpr H M_rec v ρ motiveExpr) x =
          evalExpr H M v ((nrX.reverse.take i).reverse ++ ps.reverse) c.fields[i] := by
    intro x hx nrX hnrX hStrX
    dsimp only [motiveExpr, evalExpr]
    rw [hEvalInd, H.rawApp_rawLam hx]
    exact hMotBodyOf x hx nrX hnrX hStrX
  have hBu' : InBound (v_rec 0) := by
    change InBound ((c.fieldSorts.getD i .zero).eval v)
    rw [hgetU]; exact hBu
  have hMotEv : evalExpr H M_rec v_rec ps.reverse (decl.motiveBase it) =
      H.sPi (indFamilyX H M decl 0 us ps.reverse []) (fun _ => H.USetoid (v_rec 0) hBu') := by
    dsimp only [VInductDecl.motiveBase]
    rw [hidxs]
    simp only [List.map_nil, List.length_nil, VExpr.foralls, List.foldr_nil, VExpr.bvars,
      List.append_nil, evalExpr]
    have hI : evalExpr H M_rec v_rec ps.reverse
        (VExpr.apps (.const it.name decl.indLvlsInRec) (VExpr.bvars decl.numParams 0)) =
        indFamilyX H M decl 0 us ps.reverse [] := by
      rw [evalExpr_apps_foldApps, evalExpr_const_indLvlsInRec hRecLen, hUsInd,
        addInductInterp_not_rec hIndNotRec, addCtorsInterp_not_ctor hNotCtor0]
      have hbP : (VExpr.bvars decl.numParams 0).map (evalExpr H M_rec v_rec ps.reverse) = ps := by
        have h := evalExpr_bvars_slice H M_rec v_rec (pre := []) (mid := ps) (post := [])
        simpa [hpsM.length_left, VInductDecl.numParams] using h
      rw [hbP, hIndHead, List.append_nil, foldApps_curriedLam H M v hpsM, List.append_nil,
        List.drop_zero, List.take_zero]
    rw [hI]
    congr 1; funext x
    simp only [VInductDecl.elimLevel, hle, ↓reduceIte, VLevel.eval]
    exact evalSort_inBound H hBu'
  have hpsInd : TeleRel H M_ind v [] [] decl.params ps ps :=
    teleRel_congr_M (fun e he ρ' =>
      (evalExpr_addIndTypesInterp_noOcc v ρ' (hParamsNo e he)).symm) hpsM
  have hctxP : CtxRel H M_ind v decl.params.reverse ps.reverse ps.reverse := by
    have h0 := hpsInd.toCtxRel .nil
    simpa [List.append_nil] using h0
  have hMotMem : H.mem (evalExpr H M_rec v ρ motiveExpr)
      (H.car (evalExpr H M_rec v_rec ps.reverse (decl.motiveBase it))) := by
    rw [hMotEv]
    have hR : H.IsRespFam (indFamilyX H M decl 0 us ps.reverse [])
        (fun _ => H.USetoid (v_rec 0) hBu') :=
      ⟨hIndS, fun _ _ => H.isSetoid_USetoid (v_rec 0) hBu', fun _ _ _ => rfl⟩
    have hMemU : ∀ x, H.mem x (H.car (indFamilyX H M decl 0 us ps.reverse [])) →
        H.mem (evalExpr H M_rec v (x :: ρ) motiveBody)
          (H.car (H.USetoid (v_rec 0) hBu')) := by
      intro x hx
      obtain ⟨nrX, hnrX, _, _, hTpsX, hSpecX⟩ :=
        struct_elem_unpack hcl huses hM hsub hwfb hlen hok hts hidxs hcs hnoRec hle hpsM hx
      have hStrX : if decl.level.eval v = 0 then True
          else x = H.pair (H.pair (H.pair (H.natVal 0) (H.natVal 0))
            (encodeList H nrX)) H.empty := by
        by_cases hlv : decl.level.eval v = 0
        · rw [ite_eq_left hlv]; trivial
        · rw [ite_eq_right hlv]; rw [ite_eq_right hlv] at hSpecX; exact hSpecX.choose_spec.1
      rw [hMotBodyOf x hx nrX hnrX hStrX]
      have hTpsInd : TeleRel H M_ind v ps.reverse ps.reverse (c.fields.take i)
          (nrX.reverse.take i) (nrX.reverse.take i) :=
        teleRel_congr_M (fun e he ρ' =>
          (evalExpr_addIndTypesInterp_noOcc v ρ' (hNoOcc e (List.mem_of_mem_take he))).symm)
          (teleRel_take hTpsX)
      obtain ⟨hiS', hBuS, hmU, _⟩ :=
        vCtorFieldsWFB_mem_USetoid hcl1 hMind hctorsWfb.1 i hi hctxP hTpsInd
      rw [evalExpr_addIndTypesInterp_noOcc v _ (hNoOcc _ (List.getElem_mem hi))] at hmU
      have hUeq : H.USetoid (c.fieldSorts[i].eval v) hBuS = H.USetoid (v_rec 0) hBu' := by
        congr 1; change c.fieldSorts[i].eval v = (c.fieldSorts.getD i .zero).eval v; rw [hgetU]
      rwa [hUeq] at hmU
    rw [H.mem_car_sPi hR]
    dsimp only [motiveExpr, evalExpr]; rw [hEvalInd]
    refine ⟨H.rawLam_mem_rawPi hMemU, fun x y hxy => ?_⟩
    have hxyEq := isDiscrete_indFamilyX M decl 0 us ps.reverse [] x y hxy
    subst hxyEq
    have hx := hIndS.sEq_mem_left hxy
    rw [H.rawApp_rawLam hx]
    exact (H.isSetoid_USetoid (v_rec 0) hBu').sEq_refl (hMemU x hx)
  exact ⟨hMotMem, hMotApp⟩

private theorem projRedDefEqs_minor_mem {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat} {it : VInductType} {c : VInductCtor}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us.length = decl.uvars) (hok : okInd us)
    (hts : decl.types = [it]) (hidxs : it.indices = []) (hcs : it.ctors = [c])
    (hnoRec : decl.isRec = false) (hle : decl.largeElim = true)
    {i : Nat} (hi : i < c.fields.length)
    {ps fs : List H.Val} {mVal : H.Val}
    (hpsM : TeleRel H M (fun k => us.getD k 0) [] [] decl.params ps ps)
    (hfsM : TeleRel H M (fun k => us.getD k 0) ps.reverse ps.reverse c.fields fs fs)
    (hMotApp : ∀ (x : H.Val),
      H.mem x (H.car (indFamilyX H M decl 0 us ps.reverse [])) →
      ∀ nrX, ValidNR H M decl (fun k => us.getD k 0)
        (canonTele H M (fun k => us.getD k 0) [] decl.params ps).reverse c nrX →
        (if decl.level.eval (fun k => us.getD k 0) = 0 then True
         else x = H.pair (H.pair (H.pair (H.natVal 0) (H.natVal 0))
           (encodeList H nrX)) H.empty) →
        H.rawApp mVal x =
          evalExpr H M (fun k => us.getD k 0) ((nrX.reverse.take i).reverse ++ ps.reverse)
            c.fields[i]) :
    let v := fun k => us.getD k 0
    let M_rec := addInductInterp H M decl
    let ρ := fs.reverse ++ ps.reverse
    let paramsF := VExpr.bvars decl.numParams c.fields.length
    let fieldsAtParams := c.fields.mapIdx fun k fk =>
      (fk.instL decl.indLvls).instList (paramsF.map (fun p => p.liftN k 0) ++ VExpr.bvars k 0)
    let minorExpr := VExpr.lams fieldsAtParams (.bvar (c.fields.length - 1 - i))
    let us_rec := (c.fieldSorts.getD i .zero).eval v :: us
    let v_rec := fun k => us_rec.getD k 0
    H.mem (evalExpr H M_rec v ρ minorExpr)
      (H.car (evalExpr H M_rec v_rec (mVal :: ps.reverse) (decl.minorBase 0 c))) := by
  intro v M_rec ρ paramsF fieldsAtParams minorExpr us_rec v_rec
  have hd0 : 0 < decl.types.length := by rw [hts]; exact Nat.zero_lt_one
  have hit0 : decl.types[0]'hd0 = it := by simp [hts]
  have hci0 : 0 < (decl.types[0]'hd0).ctors.length := by rw [hit0, hcs]; exact Nat.zero_lt_one
  have hc0 : (decl.types[0]'hd0).ctors[0]'hci0 = c := by simp [hts, hcs]
  obtain ⟨hNoOcc, hRecNil⟩ := nonRec_fields_noOcc hnoRec
    (by rw [hts]; exact List.mem_cons_self) (by rw [hcs]; exact List.mem_cons_self)
  have hParamsNo := decl_params_hasIndOcc_false huses hwfb.wf
  have hF_meta := decl_ctorFields_levelWF_and_indOnly huses hwfb.wf hd0 hci0
  rw [hc0] at hF_meta
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  let P := decl.numParams
  let F := c.fields.length
  let psCanon := canonTele H M v [] decl.params ps
  have hcl1 : (decl.addIndTypes env).Closed :=
    VInductDecl.closed_addIndTypes hcl hwfb.wf.synth_closed
  have hMind : EnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env) M_ind :=
    envModel_addIndTypes_final hcl huses hM hwfb
  have hctorsWfb := (hwfb.ok_valid us hlen hok).2.2.2 it
    (by rw [hts]; exact List.mem_cons_self) c (by rw [hcs]; exact List.mem_cons_self)
  have hFteleM : ∀ A ∈ c.fields, ∀ ρ',
      evalExpr H M_rec v ρ' A = evalExpr H M v ρ' A := fun A hA ρ' =>
    (evalExpr_addInductInterp_noRec v ρ'
      (hasConst_noRec_of_indOnly hwfb.wf (hF_meta.1 A hA).2)).trans
      ((evalExpr_addCtorsInterp_indOnly hwfb.wf v ρ' (hF_meta.1 A hA).2).trans
        (evalExpr_addIndTypesInterp_noOcc v ρ' (hNoOcc A hA)))
  have hCtorNotRec : c.name ∉ decl.types.map fun it' => it'.name.mkRec := by
    have h0 := ctor_not_rec_name hwfb.wf hd0 hci0; rwa [hc0] at h0
  have hRecLen : us_rec.length = decl.recUvars := by
    simp [us_rec, VInductDecl.recUvars, hle, hlen]
  have hUsInd : usIndOfRec decl us_rec = us := by simp [usIndOfRec, us_rec, hle]
  have hpEv : ∀ extra : List H.Val,
      (paramsF.map fun p => p.liftN extra.length 0).map
        (evalExpr H M_rec v (extra ++ ρ)) = ps :=
    fun extra => evalExpr_bvars_liftN_ps H M_rec v (by simp [hfsM.length_left])
      hpsM.length_left extra
  have hpsInd : TeleRel H M_ind v [] [] decl.params ps ps :=
    teleRel_congr_M (fun e he ρ' =>
      (evalExpr_addIndTypesInterp_noOcc v ρ' (hParamsNo e he)).symm) hpsM
  have hctxP : CtxRel H M_ind v decl.params.reverse ps.reverse ps.reverse := by
    have h0 := hpsInd.toCtxRel .nil; simpa [List.append_nil] using h0
  have hEvalMinor : evalExpr H M_rec v ρ minorExpr =
      curriedLam H M v ps.reverse c.fields fun ρ' => ρ'.getD (F - 1 - i) H.empty := by
    have hInd : ∀ (m k : Nat), k ≤ F → m = F - k →
        ∀ (ysRev : List H.Val), ysRev.length = k →
          evalExpr H M_rec v (ysRev ++ ρ)
            (VExpr.lams (fieldsAtParams.drop k) (.bvar (F - 1 - i))) =
          curriedLam H M v (ysRev ++ ps.reverse) (c.fields.drop k)
            fun ρ' => ρ'.getD (F - 1 - i) H.empty := by
      intro m
      induction m with
      | zero =>
        intro k hkLe hm ysRev hky
        have hkEq : k = F := by omega
        subst hkEq
        rw [List.drop_of_length_le (by simp [fieldsAtParams, F]),
          List.drop_of_length_le (Nat.le_refl _), VExpr.lams, List.foldr_nil, curriedLam]
        simp only [evalExpr]
        have hlt : F - 1 - i < ysRev.length := by omega
        simp only [List.getD, List.getElem?_append_left hlt]
      | succ m' ihM =>
        intro k hkLe hm ysRev hky
        have hkLt : k < F := by omega
        have hfkLt : k < fieldsAtParams.length := by simp [fieldsAtParams, F, hkLt]
        rw [List.drop_eq_getElem_cons hfkLt, List.drop_eq_getElem_cons hkLt, VExpr.lams,
          List.foldr_cons, evalExpr, curriedLam]
        have hDomEq : evalExpr H M_rec v (ysRev ++ ρ) (fieldsAtParams[k]'hfkLt) =
            evalExpr H M v (ysRev ++ ps.reverse) (c.fields[k]'hkLt) := by
          simp only [fieldsAtParams, List.getElem_mapIdx]
          dsimp only [VInductDecl.indLvls]
          rw [VExpr.instL_id (hF_meta.1 _ (List.getElem_mem hkLt)).1,
            evalExpr_instList H M_rec v, List.map_append]
          have hpK : (paramsF.map fun p => p.liftN k 0).map
              (evalExpr H M_rec v (ysRev ++ ρ)) = ps := by
            have h0 := hpEv ysRev; rwa [hky] at h0
          have hbK : (VExpr.bvars k 0).map (evalExpr H M_rec v (ysRev ++ ρ)) = ysRev.reverse := by
            rw [evalExpr_bvars H M_rec v _ _ _ (by rw [List.length_append, hky]; omega),
              List.drop_zero, List.take_left' hky]
          rw [hpK, hbK, List.reverse_append, List.reverse_reverse]
          have hlenPre : (ysRev ++ ps.reverse).length = decl.numParams + k := by
            rw [List.length_append, List.length_reverse, hky, hpsM.length_left]
            dsimp only [VInductDecl.numParams]; omega
          rw [evalExpr_closedN H M_rec v (ρ := ysRev ++ ps.reverse) (ρ' := ysRev ++ ρ)
              (by rw [hlenPre]
                  exact field_closedN hwfb.wf (by rw [hts]; exact List.mem_cons_self)
                    (by rw [hcs]; exact List.mem_cons_self) hkLt),
            hFteleM _ (List.getElem_mem hkLt)]
        rw [hDomEq]; congr 1; funext x
        simpa only [VExpr.lams, List.cons_append] using ihM (k + 1) (by omega) (by omega)
          (x :: ysRev) (by simp [hky])
    simpa only [List.nil_append, List.drop_zero] using hInd F 0 (Nat.zero_le _) (by omega) [] rfl
  have hCIdxsEmpty : c.indices = [] := by
    cases hcI : c.indices with
    | nil => rfl
    | cons _ _ => have h0 := hctorsWfb.2; rw [hidxs, hcI] at h0; cases h0
  have hMinEv : evalExpr H M_rec v_rec (mVal :: ps.reverse) (decl.minorBase 0 c) =
      curriedPi H M v ps.reverse c.fields fun fullRev =>
        H.rawApp mVal (evalExpr H M_rec v_rec (fullRev.take F ++ mVal :: ps.reverse)
          (VExpr.apps (.const c.name decl.indLvlsInRec)
            (VExpr.bvars P (F + 1) ++ VExpr.bvars F 0))) := by
    dsimp only [VInductDecl.minorBase]
    rw [hRecNil, hts, hCIdxsEmpty]
    simp only [List.mapIdx_nil, List.append_nil, List.length_cons, List.length_nil,
      List.map_nil, List.nil_append, Nat.zero_add, Nat.sub_self, Nat.add_zero, evalExpr_foralls]
    have hInd : ∀ (m k : Nat), k ≤ F → m = F - k →
        ∀ (ysRev : List H.Val), ysRev.length = k →
          curriedPi H M_rec v_rec (ysRev ++ mVal :: ps.reverse)
            ((c.fields.mapIdx fun j fi => (decl.shiftRec fi).liftN 1 j).drop k)
            (fun fullRev => evalExpr H M_rec v_rec fullRev
              (VExpr.apps (.bvar F)
                [VExpr.apps (.const c.name decl.indLvlsInRec)
                  (VExpr.bvars P (F + 1) ++ VExpr.bvars F 0)])) =
          curriedPi H M v (ysRev ++ ps.reverse) (c.fields.drop k)
            (fun fullRev => H.rawApp mVal (evalExpr H M_rec v_rec
              (fullRev.take F ++ mVal :: ps.reverse)
              (VExpr.apps (.const c.name decl.indLvlsInRec)
                (VExpr.bvars P (F + 1) ++ VExpr.bvars F 0)))) := by
      intro m
      induction m with
      | zero =>
        intro k hkLe hm ysRev hky
        have hkEq : k = F := by omega
        subst hkEq
        rw [List.drop_of_length_le (by simp [F]), List.drop_of_length_le (Nat.le_refl _),
          curriedPi, curriedPi, evalExpr_apps_foldApps, List.map_singleton, foldApps_cons,
          foldApps_nil]
        have hBvar : evalExpr H M_rec v_rec (ysRev ++ mVal :: ps.reverse) (.bvar F) = mVal := by
          simp only [evalExpr, List.getD]
          rw [List.getElem?_append_right (by rw [hky]; exact Nat.le_refl _), hky, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
        rw [hBvar, List.take_left' hky]
      | succ m' ihM =>
        intro k hkLe hm ysRev hky
        have hkLt : k < F := by omega
        have hmfLt : k < (c.fields.mapIdx fun j fi => (decl.shiftRec fi).liftN 1 j).length := by
          simp [F, hkLt]
        rw [List.drop_eq_getElem_cons hmfLt, List.drop_eq_getElem_cons hkLt,
          curriedPi, curriedPi]
        simp only [List.getElem_mapIdx]
        have hDom : evalExpr H M_rec v_rec (ysRev ++ mVal :: ps.reverse)
            ((decl.shiftRec (c.fields[k]'hkLt)).liftN 1 k) =
            evalExpr H M v (ysRev ++ ps.reverse) (c.fields[k]'hkLt) := by
          have hl := evalExpr_liftN H M_rec v_rec (decl.shiftRec (c.fields[k]'hkLt))
            ysRev [mVal] ps.reverse
          rw [hky, List.length_singleton, List.append_assoc, List.singleton_append] at hl
          rw [hl, evalExpr_shiftRec_eq hRecLen (hF_meta.1 _ (List.getElem_mem hkLt)).1,
            hUsInd, hFteleM _ (List.getElem_mem hkLt)]
        rw [hDom]; congr 1; funext x
        simpa only [List.cons_append] using ihM (k + 1) (by omega) (by omega) (x :: ysRev)
          (by simp [hky])
    simpa only [List.nil_append, List.drop_zero] using hInd F 0 (Nat.zero_le _) (by omega) [] rfl
  rw [hEvalMinor, hMinEv]
  have hCtorTele := vCtorFieldsWFB_to_tele hctorsWfb.1
  have hEvalC : ∀ (ys : List H.Val),
      TeleRel H M v ps.reverse ps.reverse c.fields ys ys →
      H.rawApp mVal (evalExpr H M_rec v_rec (ys.reverse ++ mVal :: ps.reverse)
        (VExpr.apps (.const c.name decl.indLvlsInRec) (VExpr.bvars P (F + 1) ++ VExpr.bvars F 0))) =
      evalExpr H M v ((ys.take i).reverse ++ ps.reverse) c.fields[i] := by
    intro ys hys
    have hysInd : TeleRel H M_ind v ps.reverse ps.reverse c.fields ys ys :=
      teleRel_congr_M (fun e he ρ' =>
        (evalExpr_addIndTypesInterp_noOcc v ρ' (hNoOcc e he)).symm) hys
    have hPackY := ctor_pack_sound hcl huses hM hsub hwfb hlen hok hd0 hci0 hpsM
      (hc0.symm ▸ hysInd)
    rw [hc0] at hPackY
    let nrY := packNR H M decl v psCanon.reverse c ys
    have hBempty : branchSetOfCtor H M decl v psCanon.reverse c nrY = H.empty := by
      simp [branchSetOfCtor, hRecNil, listUnion]
    have hPeq : packNode H M decl v psCanon.reverse 0 0 c ys =
        H.pair (H.pair (H.pair (H.natVal 0) (H.natVal 0)) (encodeList H nrY)) H.empty := by
      simp only [packNode, nrY, psCanon]; congr 1
      dsimp only [packBranch]; rw [hBempty, rawLam_empty_dom]
    let cY := if decl.level.eval v = 0 then H.empty
      else H.pair (H.pair (H.pair (H.natVal 0) (H.natVal 0)) (encodeList H nrY)) H.empty
    have hEv : evalExpr H M_rec v_rec (ys.reverse ++ mVal :: ps.reverse)
        (VExpr.apps (.const c.name decl.indLvlsInRec)
          (VExpr.bvars P (F + 1) ++ VExpr.bvars F 0)) = cY := by
      rw [evalExpr_apps_foldApps, List.map_append, evalExpr_const_indLvlsInRec hRecLen, hUsInd,
        addInductInterp_not_rec hCtorNotRec, ← hc0, addCtorsInterp_ctor_val hwfb.wf hd0 hci0 us,
        hc0]
      have hbP : (VExpr.bvars P (F + 1)).map
          (evalExpr H M_rec v_rec (ys.reverse ++ mVal :: ps.reverse)) = ps := by
        have h := evalExpr_bvars_slice H M_rec v_rec (pre := ys.reverse ++ [mVal]) (mid := ps)
          (post := [])
        simpa [List.append_assoc, hys.length_left, hpsM.length_left, F, P,
          VInductDecl.numParams] using h
      have hbF : (VExpr.bvars F 0).map
          (evalExpr H M_rec v_rec (ys.reverse ++ mVal :: ps.reverse)) = ys := by
        have h := evalExpr_bvars_slice H M_rec v_rec (pre := []) (mid := ys)
          (post := mVal :: ps.reverse)
        simpa [hys.length_left, F] using h
      rw [hbP, hbF]
      have hPF := hpsInd.append (by rw [List.append_nil]; exact hysInd)
      rw [foldApps_curriedLam H M_ind v hPF, List.append_nil, List.reverse_append,
        List.drop_left' (by rw [List.length_reverse, hys.length_left]),
        List.take_left' (by rw [List.length_reverse, hys.length_left])]
      simp only [List.reverse_reverse]
      by_cases hlv : decl.level.eval v = 0
      · dsimp only [cY]; rw [ite_eq_left hlv, ite_eq_left hlv]
      · dsimp only [cY]; rw [ite_eq_right hlv, ite_eq_right hlv]; exact hPeq
    have hMem : H.mem cY (H.car (indFamilyX H M decl 0 us ps.reverse [])) := by
      have h2 := hPackY.2.2.2.2
      rw [hCIdxsEmpty] at h2; simp only [List.map_nil, List.reverse_nil] at h2
      by_cases hlv : decl.level.eval v = 0
      · rw [ite_eq_left hlv] at h2
        simp only [cY, hlv, ↓reduceIte, h2.2, SemHierarchy.propTrue,
          SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton]
      · rw [ite_eq_right hlv] at h2
        simp only [cY, hlv, ↓reduceIte]; rw [← hPeq]; exact h2.2.2
    have hStrY : if decl.level.eval v = 0 then True
        else cY = H.pair (H.pair (H.pair (H.natVal 0) (H.natVal 0))
          (encodeList H nrY)) H.empty := by
      by_cases hlv : decl.level.eval v = 0
      · rw [ite_eq_left hlv]; trivial
      · rw [ite_eq_right hlv]; simp [cY, hlv]
    rw [hEv, hMotApp cY hMem nrY hPackY.2.1 hStrY]
    have hUnp := unpackFields_teleRel_orig hcl huses hM hsub hwfb hlen hok hd0 hci0 hpsM
      (hc0.symm ▸ hysInd)
    rw [hc0] at hUnp
    have hnrYLen : nrY.length = c.fields.length :=
      packNR_length H M decl v psCanon.reverse c ys hys.length_left
    have hUnpEq : ∀ childFn, unpackFields H M decl v psCanon.reverse c nrY childFn =
        nrY.reverse := fun childFn => by
      apply List.ext_getElem
      · rw [unpackFields_length, List.length_reverse, hnrYLen]
      · intro k _ hk2
        simp only [unpackFields, List.getElem_map, List.getElem_range]
        have hkF : k < c.fields.length := by rw [List.length_reverse, hnrYLen] at hk2; exact hk2
        have hgf : c.fields.getD k (.sort .zero) = c.fields[k] := by
          rw [List.getD, List.getElem?_eq_getElem hkF, Option.getD_some]
        rw [hgf, hNoOcc _ (List.getElem_mem hkF)]
        simp only [Bool.false_eq_true, ↓reduceIte, List.getD, List.getElem_reverse]
        rw [List.getElem?_eq_getElem (by rw [hnrYLen]; omega), Option.getD_some]
        congr 1; rw [hnrYLen]
    dsimp only at hUnp
    rw [hUnpEq] at hUnp
    have hPwf := (hwfb.ok_valid us hlen hok).2.1
    have hpsCanRel : TeleRel H M v [] [] decl.params ps psCanon :=
      teleRel_canonTele (fun k hk ys1 ys2 hys' => (hPwf.sound hcl hM k hk .nil hys').1) hpsM
    have hctxPCan : CtxRel H M_ind v decl.params.reverse ps.reverse psCanon.reverse := by
      have h0 := (teleRel_congr_M (M1 := M) (M2 := M_ind) (fun e he ρ' =>
        (evalExpr_addIndTypesInterp_noOcc v ρ' (hParamsNo e he)).symm) hpsCanRel).toCtxRel .nil
      simpa [List.append_nil] using h0
    have hUnp2 := vTelescopeWFB_teleRel_recontext hcl1 hMind hCtorTele hctxPCan
      hctxPCan.symm.refl_left hUnp.refl_left
    have hEq1 := (hCtorTele.sound hcl1 hMind i hi hctxPCan (teleRel_take hUnp2)).1
    have hEq2 := (hCtorTele.sound hcl1 hMind i hi hctxPCan.symm (teleRel_take hUnp)).1
    have hEq := hEq1.trans hEq2
    rw [evalExpr_addIndTypesInterp_noOcc v _ (hNoOcc _ (List.getElem_mem hi)),
      evalExpr_addIndTypesInterp_noOcc v _ (hNoOcc _ (List.getElem_mem hi))] at hEq
    exact hEq
  have hLam := curriedLam_sEq_curriedPi (H := H) (M := M) (v := v)
    (ρ1 := ps.reverse) (ρ2 := ps.reverse) (tele := c.fields)
    (ty := fun fullRev => H.rawApp mVal (evalExpr H M_rec v_rec
      (fullRev.take F ++ mVal :: ps.reverse)
      (VExpr.apps (.const c.name decl.indLvlsInRec) (VExpr.bvars P (F + 1) ++ VExpr.bvars F 0))))
    (body1 := fun fullRev => fullRev.getD (F - 1 - i) H.empty)
    (body2 := fun fullRev => fullRev.getD (F - 1 - i) H.empty)
    (fun xs1 xs2 hxs' => by
      rw [List.take_left' (by rw [List.length_reverse, hxs'.length_left]),
        List.take_left' (by rw [List.length_reverse, hxs'.length_right]),
        hEvalC xs1 hxs'.refl_left, hEvalC xs2 hxs'.symm.refl_left]
      have htk12 : TeleRel H M_ind v ps.reverse ps.reverse (c.fields.take i)
          (xs1.take i) (xs2.take i) :=
        teleRel_congr_M (fun e he ρ' =>
          (evalExpr_addIndTypesInterp_noOcc v ρ' (hNoOcc e (List.mem_of_mem_take he))).symm)
          (teleRel_take hxs')
      have hSnd := hCtorTele.sound hcl1 hMind i hi hctxP htk12
      rw [evalExpr_addIndTypesInterp_noOcc v _ (hNoOcc _ (List.getElem_mem hi)),
        evalExpr_addIndTypesInterp_noOcc v _ (hNoOcc _ (List.getElem_mem hi))] at hSnd
      obtain ⟨hSF, hsEqF⟩ := teleRel_getElem_sEq hxs' i hi
      have hget1 : (xs1.reverse ++ ps.reverse).getD (F - 1 - i) H.empty = xs1.getD i H.empty := by
        have hl1 : F - 1 - i < xs1.reverse.length := by
          rw [List.length_reverse, hxs'.length_left]; omega
        rw [List.getD, List.getElem?_append_left hl1, List.getElem?_eq_getElem hl1,
          List.getElem_reverse, List.getD,
          List.getElem?_eq_getElem (by rw [hxs'.length_left]; exact hi)]
        simp only [Option.getD_some]; congr 1; rw [hxs'.length_left]; omega
      have hget2 : (xs2.reverse ++ ps.reverse).getD (F - 1 - i) H.empty = xs2.getD i H.empty := by
        have hl2 : F - 1 - i < xs2.reverse.length := by
          rw [List.length_reverse, hxs'.length_right]; omega
        rw [List.getD, List.getElem?_append_left hl2, List.getElem?_eq_getElem hl2,
          List.getElem_reverse, List.getD,
          List.getElem?_eq_getElem (by rw [hxs'.length_right]; exact hi)]
        simp only [Option.getD_some]; congr 1; rw [hxs'.length_right]; omega
      rw [hget1, hget2]
      exact ⟨hSnd.1, hSF, hsEqF⟩)
    (fun k hk ys1 ys2 hys => by
      have hysInd : TeleRel H M_ind v ps.reverse ps.reverse (c.fields.take k) ys1 ys2 :=
        teleRel_congr_M (fun e he ρ' =>
          (evalExpr_addIndTypesInterp_noOcc v ρ' (hNoOcc e (List.mem_of_mem_take he))).symm) hys
      have hSnd := hCtorTele.sound hcl1 hMind k hk hctxP hysInd
      rw [evalExpr_addIndTypesInterp_noOcc v _ (hNoOcc _ (List.getElem_mem hk)),
        evalExpr_addIndTypesInterp_noOcc v _ (hNoOcc _ (List.getElem_mem hk))] at hSnd
      exact hSnd)
  exact hLam.2.1.sEq_mem_left hLam.2.2

/-- Head-spine `SemHasType` on both endpoints of every projection-reduction `VDefEq`
(`df ∈ decl.projRedDefEqs`)! -/
theorem projRedDefEqs_semHasType {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {df : VDefEq} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hdf : df ∈ decl.projRedDefEqs)
    (hlen : us.length = df.uvars) (hok : okInd us) :
    let v := fun i => us.getD i 0
    let M_rec := addInductInterp H M decl
    let env' := decl.addInduct env
    SemHasType H env' M_rec v [] [] df.lhs (evalExpr H M_rec v [] df.type) ∧
    SemHasType H env' M_rec v [] [] df.rhs (evalExpr H M_rec v [] df.type) := by
  intro v M_rec env'
  have hOk := projRedDefEqs_ok hcl huses hM hsub hwfb hdf hlen hok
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
        rw [hts] at hdf; dsimp only at hdf
        cases hcs : it.ctors with
        | nil => rw [hcs] at hdf; cases hdf
        | cons c restC =>
          cases restC with
          | cons _ _ => rw [hcs] at hdf; cases hdf
          | nil =>
            rw [hcs] at hdf; dsimp only at hdf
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
            have hM_rec := envModel_addInduct (okInd := okInd) hcl huses hM hsub hwfb
            have hcl1 : (decl.addIndTypes env).Closed :=
              VInductDecl.closed_addIndTypes hcl hwfb.wf.synth_closed
            have hMind : EnvModel H (addIndTypesBudget bud decl okInd)
                (decl.addIndTypes env) M_ind :=
              envModel_addIndTypes_final hcl huses hM hwfb
            have hctorsWfb := (hwfb.ok_valid us hlen hok).2.2.2 it
              (by rw [hts]; exact List.mem_cons_self)
              c (by rw [hcs]; exact List.mem_cons_self)
            obtain ⟨hiSort, hBu, _⟩ := vCtorFieldsWFB_getElem hctorsWfb.1 i hi
            have hUwf : c.fieldSorts[i].WF decl.uvars :=
              vCtorFieldsWFB_sort_wf hctorsWfb.1 i hiSort
            have hgetF : c.fields.getD i (.sort .zero) = c.fields[i] := by
              rw [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
            have hgetU : c.fieldSorts.getD i .zero = c.fieldSorts[i] := by
              rw [List.getD, List.getElem?_eq_getElem hiSort, Option.getD_some]
            have hPteleM : ∀ A ∈ decl.params, ∀ ρ',
                evalExpr H M_rec v ρ' A = evalExpr H M v ρ' A := fun A hA ρ' =>
              (evalExpr_addInductInterp_noRec v ρ'
                (hasConst_noRec_of_indOnly hwfb.wf (hP_meta A hA).2)).trans
                ((evalExpr_addCtorsInterp_indOnly hwfb.wf v ρ' (hP_meta A hA).2).trans
                  (evalExpr_addIndTypesInterp_noOcc v ρ' (hParamsNo A hA)))
            have hFteleM : ∀ A ∈ c.fields, ∀ ρ',
                evalExpr H M_rec v ρ' A = evalExpr H M v ρ' A := fun A hA ρ' =>
              (evalExpr_addInductInterp_noRec v ρ'
                (hasConst_noRec_of_indOnly hwfb.wf (hF_meta.1 A hA).2)).trans
                ((evalExpr_addCtorsInterp_indOnly hwfb.wf v ρ' (hF_meta.1 A hA).2).trans
                  (evalExpr_addIndTypesInterp_noOcc v ρ' (hNoOcc A hA)))
            have hNotCtor0 : it.name ∉ decl.types.flatMap fun it' =>
                it'.ctors.map VInductCtor.name := by
              have hnd := hwfb.wf.names_nodup
              simp only [VInductDecl.allDeclaredNames, List.nodup_append] at hnd
              intro hm
              exact hnd.1.2.2 it.name
                (List.mem_map.mpr ⟨it, by rw [hts]; exact List.mem_cons_self, rfl⟩)
                it.name hm rfl
            have hIndNotRec : it.name ∉ decl.types.map fun it' => it'.name.mkRec := by
              have h0 := ind_not_rec_name hwfb.wf hd0; rwa [hit0] at h0
            have hCtorNotRec : c.name ∉ decl.types.map fun it' => it'.name.mkRec := by
              have h0 := ctor_not_rec_name hwfb.wf hd0 hci0; rwa [hc0] at h0
            refine ⟨semHasType_lams_of_isSetoid_foralls hOk.1 (hOk.1.sEq_mem_left hOk.2)
                fun xs hxs => ?_,
              semHasType_lams_of_isSetoid_foralls hOk.1 (hOk.1.sEq_mem_right hOk.2)
                fun xs hxs => ?_⟩
            · have hxsRel : TeleRel H M_rec v [] [] tele xs xs := teleMem_to_teleRel hOk.1 hxs
              obtain ⟨ps, ps', fs, fs', hsp1, hsp2, hpsRec0, hfsRec0⟩ := hxsRel.split_append
              have hpsEq : ps = ps' := List.append_inj_left (hsp1.symm.trans hsp2)
                (by rw [hpsRec0.length_left, hpsRec0.length_right])
              have hfsEq : fs = fs' := List.append_inj_right (hsp1.symm.trans hsp2)
                (by rw [hpsRec0.length_left, hpsRec0.length_right])
              subst hpsEq; subst hfsEq
              rw [List.append_nil] at hfsRec0
              have hpsM : TeleRel H M v [] [] decl.params ps ps := teleRel_congr_M hPteleM hpsRec0
              have hfsM : TeleRel H M v ps.reverse ps.reverse c.fields fs fs :=
                teleRel_congr_M hFteleM hfsRec0
              have hfsInd : TeleRel H M_ind v ps.reverse ps.reverse c.fields fs fs :=
                teleRel_congr_M (fun e he ρ' =>
                  (evalExpr_addIndTypesInterp_noOcc v ρ' (hNoOcc e he)).symm) hfsM
              let ρ := fs.reverse ++ ps.reverse
              have hStack : xs.reverse ++ [] = ρ := by
                rw [hsp1, List.append_nil, List.reverse_append]
              rw [hStack]
              let recLs := (c.fieldSorts.getD i .zero).inst decl.indLvls :: decl.indLvls
              let us_rec := (c.fieldSorts.getD i .zero).eval v :: us
              let v_rec := fun k => us_rec.getD k 0
              have hRecLen : us_rec.length = decl.recUvars := by
                simp [us_rec, VInductDecl.recUvars, hle, hlen]
              have hUsInd : usIndOfRec decl us_rec = us := by simp [usIndOfRec, us_rec, hle]
              have hRecLvls : recLs.map (VLevel.eval v) = us_rec := by
                dsimp only [recLs, us_rec]
                rw [hgetU, List.map_cons, VInductDecl.indLvls, VLevel.inst_id hUwf]
                congr 1
                apply List.ext_getElem (by simp [VLevel.params, hlen])
                intro k _ hk2
                simp only [List.getElem_map, VLevel.params, List.getElem_range, VLevel.eval,
                  v, List.getD, List.getElem?_eq_getElem hk2, Option.getD_some]
              have hRecLook : env'.constants it.name.mkRec =
                  some ⟨decl.recUvars, decl.recTypeExpr 0 it⟩ := by
                have h0 := (addInduct_const_lookup hwfb.wf).2.2 0 hd0
                rwa [hit0] at h0
              have hokRec : (addInductBudget (InBound := InBound) bud decl okInd).okConst
                  it.name.mkRec us_rec := by
                have hBel : InBound (elimUnivOfRec decl us_rec) := by
                  rw [elimUnivOfRec, ite_eq_left hle]
                  change InBound ((c.fieldSorts.getD i .zero).eval v)
                  rw [hgetU]; exact hBu
                have h0 := recName_okConst (bud := bud) (okInd := okInd) hwfb.wf hd0
                  (by rw [hUsInd]; exact hok) hBel
                rwa [hit0] at h0
              have hRecOk := hM_rec.consts_ok it.name.mkRec ⟨decl.recUvars, decl.recTypeExpr 0 it⟩
                us_rec hRecLook hRecLen hokRec
              have hRecInstL : evalExpr H M_rec v [] ((decl.recTypeExpr 0 it).instL recLs) =
                  evalExpr H M_rec v_rec [] (decl.recTypeExpr 0 it) := by
                rw [evalExpr_instL]; congr 1; funext k; rw [← getD_map_eval_mc, hRecLvls]
              have hRecConst : SemHasType H env' M_rec v ρ (teleTypes H M_rec v [] tele xs ++ [])
                  (.const it.name.mkRec recLs)
                  (evalExpr H M_rec v_rec [] (decl.recTypeExpr 0 it)) := by
                simp only [SemHasType, hRecLook, hRecInstL]; exact .refl
              have hRecMem : H.mem (evalExpr H M_rec v ρ (.const it.name.mkRec recLs))
                  (H.car (evalExpr H M_rec v_rec [] (decl.recTypeExpr 0 it))) := by
                simp only [evalExpr, hRecLvls]; exact hRecOk.2
              obtain ⟨hMotMem, hMotApp⟩ :=
                projRedDefEqs_motive_mem hcl huses hM hsub hwfb hlen hok hts hidxs hcs
                  hnoRec hle hi hpsM hfsM
              have hMinorMem :=
                projRedDefEqs_minor_mem hcl huses hM hsub hwfb hlen hok hts hidxs hcs
                  hnoRec hle hi hpsM hfsM hMotApp
              let paramsF := VExpr.bvars P F
              let ctorApp := VExpr.apps (.const c.name decl.indLvls) (paramsF ++ VExpr.bvars F 0)
              let params1 := paramsF.map fun p => p.liftN 1 0
              let prev1 := mkStructProjs it.name c.fields c.fieldSorts params1 decl.indLvls
                (.bvar 0) i
              let indApp := VExpr.apps (.const it.name decl.indLvls) paramsF
              let motiveBody := ((c.fields.getD i (.sort .zero)).instL decl.indLvls).instList
                (params1 ++ prev1)
              let motiveExpr := VExpr.lam indApp motiveBody
              let fieldsAtParams := c.fields.mapIdx fun k fk =>
                (fk.instL decl.indLvls).instList
                  (paramsF.map (fun p => p.liftN k 0) ++ VExpr.bvars k 0)
              let minorExpr := VExpr.lams fieldsAtParams (.bvar (F - 1 - i))
              have hpEv0 : paramsF.map (evalExpr H M_rec v ρ) = ps := by
                have h := evalExpr_bvars_slice H M_rec v (pre := fs.reverse) (mid := ps)
                  (post := [])
                simpa only [List.append_nil, List.length_reverse, hfsM.length_left,
                  hpsM.length_left, F, P, VInductDecl.numParams, paramsF, ρ] using h
              have hfEv0 : (VExpr.bvars F 0).map (evalExpr H M_rec v ρ) = fs := by
                have h := evalExpr_bvars_slice H M_rec v (pre := []) (mid := fs)
                  (post := ps.reverse)
                simpa [hfsM.length_left, F] using h
              let psCanon := canonTele H M v [] decl.params ps
              let nrRev := packNR H M decl v psCanon.reverse c fs
              let ctorVal := if decl.level.eval v = 0 then H.empty
                else H.pair (H.pair (H.pair (H.natVal 0) (H.natVal 0))
                  (encodeList H nrRev)) H.empty
              have hBempty : branchSetOfCtor H M decl v psCanon.reverse c nrRev = H.empty := by
                simp [branchSetOfCtor, hRecNil, listUnion]
              have hPeq : packNode H M decl v psCanon.reverse 0 0 c fs =
                  H.pair (H.pair (H.pair (H.natVal 0) (H.natVal 0))
                    (encodeList H nrRev)) H.empty := by
                simp only [packNode, nrRev, psCanon]; congr 1
                dsimp only [packBranch]; rw [hBempty, rawLam_empty_dom]
              have hEvalCtor : evalExpr H M_rec v ρ ctorApp = ctorVal := by
                dsimp only [ctorApp]
                rw [evalExpr_apps_foldApps, List.map_append, hpEv0, hfEv0,
                  evalExpr_const_indLvls H M_rec decl hlen,
                  addInductInterp_not_rec hCtorNotRec, ← hc0,
                  addCtorsInterp_ctor_val hwfb.wf hd0 hci0 us, hc0]
                have hpsInd : TeleRel H M_ind v [] [] decl.params ps ps :=
                  teleRel_congr_M (fun e he ρ' =>
                    (evalExpr_addIndTypesInterp_noOcc v ρ' (hParamsNo e he)).symm) hpsM
                have hPF := hpsInd.append (by rw [List.append_nil]; exact hfsInd)
                rw [foldApps_curriedLam H M_ind v hPF, List.append_nil, List.reverse_append,
                  List.drop_left' (by rw [List.length_reverse, hfsM.length_left]),
                  List.take_left' (by rw [List.length_reverse, hfsM.length_left])]
                simp only [List.reverse_reverse]
                by_cases hlv : decl.level.eval v = 0
                · dsimp only [ctorVal]; rw [ite_eq_left hlv, ite_eq_left hlv]
                · dsimp only [ctorVal]; rw [ite_eq_right hlv, ite_eq_right hlv]; exact hPeq
              have hPack := ctor_pack_sound hcl huses hM hsub hwfb hlen hok hd0 hci0 hpsM
                (hc0.symm ▸ hfsInd)
              rw [hc0] at hPack
              have hCtorMemInd :
                  H.mem ctorVal (H.car (indFamilyX H M decl 0 us ps.reverse [])) := by
                have h2 := hPack.2.2.2.2
                have hCIdxsEmpty : c.indices = [] := by
                  cases hcI : c.indices with
                  | nil => rfl
                  | cons _ _ => have h0 := hctorsWfb.2; rw [hidxs, hcI] at h0; cases h0
                rw [hCIdxsEmpty] at h2; simp only [List.map_nil, List.reverse_nil] at h2
                by_cases hlv : decl.level.eval v = 0
                · rw [ite_eq_left hlv] at h2
                  simp only [ctorVal, hlv, ↓reduceIte, h2.2, SemHierarchy.propTrue,
                    SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton]
                · rw [ite_eq_right hlv] at h2
                  simp only [ctorVal, hlv, ↓reduceIte]; rw [← hPeq]; exact h2.2.2
              let paramsRec := decl.params.map decl.shiftRec
              let motive0 := decl.motiveBase it
              let minor0 := decl.minorBase 0 c
              let majorTy := VExpr.apps (.const it.name decl.indLvlsInRec)
                (VExpr.bvars P (0 + 1 + 1) ++ VExpr.bvars 0 0)
              have hRecTyUnf : decl.recTypeExpr 0 it =
                  VExpr.foralls (paramsRec ++ [motive0, minor0, majorTy])
                    (VExpr.apps (.bvar (1 + 0 + 1 + (1 - 1 - 0)))
                      (VExpr.bvars 0 1 ++ [.bvar 0])) := by
                unfold VInductDecl.recTypeExpr VInductDecl.motiveTele VInductDecl.minorTele
                simp [hts, hcs, hidxs, VInductDecl.allCtors, VInductDecl.allCtors.go,
                  paramsRec, motive0, minor0, majorTy, P, VExpr.liftN_zero, List.append_assoc]
              have hpsRecTM : TeleMem H M_rec v_rec [] paramsRec ps := by
                have hpsCtors : TeleRel H M_ctors (fun k => (usIndOfRec decl us_rec).getD k 0)
                    [] [] decl.params ps ps := by
                  rw [hUsInd]
                  exact teleRel_congr_M (M1 := M) (M2 := M_ctors) (fun e he ρ' =>
                    ((evalExpr_addCtorsInterp_indOnly hwfb.wf v ρ' (hP_meta e he).2).trans
                      (evalExpr_addIndTypesInterp_noOcc v ρ' (hParamsNo e he))).symm) hpsM
                have h1 : TeleRel H M_ctors v_rec [] [] paramsRec ps ps :=
                  (teleRel_shiftRec (M := M_ctors) hRecLen
                    (fun e he => (hP_meta e he).1)).mpr hpsCtors
                refine teleMem_congr_M (fun A hA ρ' => ?_) (teleMem_of_teleRel h1)
                obtain ⟨e, he, rfl⟩ := List.mem_map.mp hA
                exact (evalExpr_addInductInterp_noRec v_rec ρ'
                  (by rw [hasConst_shiftRec]
                      exact hasConst_noRec_of_indOnly hwfb.wf (hP_meta e he).2)).symm
              let mVal := evalExpr H M_rec v ρ motiveExpr
              let mnVal := evalExpr H M_rec v ρ minorExpr
              have hMajEv : evalExpr H M_rec v_rec (mnVal :: mVal :: ps.reverse) majorTy =
                  indFamilyX H M decl 0 us ps.reverse [] := by
                dsimp only [majorTy]
                rw [VExpr.bvars, List.append_nil, evalExpr_apps_foldApps,
                  evalExpr_const_indLvlsInRec hRecLen, hUsInd,
                  addInductInterp_not_rec hIndNotRec, addCtorsInterp_not_ctor hNotCtor0]
                have hbP : (VExpr.bvars P (0 + 1 + 1)).map
                    (evalExpr H M_rec v_rec (mnVal :: mVal :: ps.reverse)) = ps := by
                  have h := evalExpr_bvars_slice H M_rec v_rec
                    (pre := [mnVal, mVal]) (mid := ps) (post := [])
                  simpa [hpsM.length_left, P, VInductDecl.numParams] using h
                have hHead : M_ind.val it.name us =
                    curriedLam H M v [] (decl.params ++ []) fun fullRev =>
                      indFamilyX H M decl 0 us (fullRev.drop 0) (fullRev.take 0) := by
                  have hf0 := findIndIdx_getElem hwfb.wf hd0
                  rw [hit0] at hf0
                  dsimp only [M_ind, addIndTypesInterp]
                  rw [hf0]; dsimp only
                  rw [List.getElem?_eq_getElem hd0, hit0]; dsimp only
                  rw [hidxs]; rfl
                rw [hbP, hHead, List.append_nil, foldApps_curriedLam H M v hpsM, List.append_nil,
                  List.drop_zero, List.take_zero]
              have hTmRec : TeleMem H M_rec v_rec [] (paramsRec ++ [motive0, minor0, majorTy])
                  ((paramsF ++ [motiveExpr, minorExpr, ctorApp]).map (evalExpr H M_rec v ρ)) := by
                simp only [List.map_append, List.map_cons, List.map_nil, hpEv0]
                have h12 : TeleMem H M_rec v_rec [] (paramsRec ++ [motive0]) (ps ++ [mVal]) :=
                  teleMem_append hpsRecTM
                    (by simpa only [List.append_nil] using TeleMem.cons hMotMem .nil)
                have h123 : TeleMem H M_rec v_rec [] ((paramsRec ++ [motive0]) ++ [minor0])
                    ((ps ++ [mVal]) ++ [mnVal]) :=
                  teleMem_append h12
                    (by simpa only [List.append_nil, List.reverse_append, List.reverse_singleton,
                      List.singleton_append] using TeleMem.cons hMinorMem .nil)
                have hMajMem : H.mem (evalExpr H M_rec v ρ ctorApp)
                    (H.car (evalExpr H M_rec v_rec (mnVal :: mVal :: ps.reverse) majorTy)) := by
                  rw [hMajEv, hEvalCtor]; exact hCtorMemInd
                have hRev2 : ((ps ++ [mVal]) ++ [mnVal]).reverse ++ [] =
                    mnVal :: mVal :: ps.reverse := by
                  simp [List.reverse_append]
                simpa only [List.append_assoc, List.cons_append, List.nil_append, mVal, mnVal]
                  using teleMem_append h123 (hRev2.symm ▸ TeleMem.cons hMajMem .nil)
              have hvRec : ∀ k, (recLs.map (VLevel.eval v)).getD k 0 = v_rec k := fun k => by
                rw [hRecLvls]
              have hTmRecV := teleMem_congr_instL hvRec hTmRec
              have hRecInstForalls : evalExpr H M_rec v_rec [] (decl.recTypeExpr 0 it) =
                  evalExpr H M_rec v []
                    (VExpr.foralls ((paramsRec ++ [motive0, minor0, majorTy]).map (·.instL recLs))
                      ((VExpr.apps (.bvar (1 + 0 + 1 + (1 - 1 - 0)))
                        (VExpr.bvars 0 1 ++ [.bvar 0])).instL recLs)) := by
                rw [← foralls_instL_mc, ← hRecTyUnf, hRecInstL]
              dsimp only at hRecOk
              rw [hRecInstForalls] at hRecOk hRecMem hRecConst
              have hApp := semHasType_apps_of_foralls hRecOk.1 hRecMem hRecConst hTmRecV
              have hRetEq : evalExpr H M_rec v
                  (((paramsF ++ [motiveExpr, minorExpr, ctorApp]).map
                    (evalExpr H M_rec v ρ)).reverse ++ [])
                  ((VExpr.apps (.bvar (1 + 0 + 1 + (1 - 1 - 0)))
                    (VExpr.bvars 0 1 ++ [.bvar 0])).instL recLs) =
                  evalExpr H M_rec v ρ ((c.fields.getD i (.sort .zero)).liftN (F - i) 0) := by
                rw [evalExpr_instL]
                have hvf : (fun k => (recLs.getD k .zero).eval v) = v_rec := by
                  funext k; rw [← getD_map_eval_mc, hRecLvls]
                rw [hvf]
                simp only [List.map_append, List.map_cons, List.map_nil, hpEv0, hEvalCtor,
                  List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
                  List.cons_append, List.append_nil, VExpr.bvars, evalExpr_apps_foldApps,
                  foldApps_cons, foldApps_nil]
                change H.rawApp mVal ctorVal = _
                have hStrC : if decl.level.eval v = 0 then True
                    else ctorVal = H.pair (H.pair (H.pair (H.natVal 0) (H.natVal 0))
                      (encodeList H nrRev)) H.empty := by
                  by_cases hlv : decl.level.eval v = 0
                  · rw [ite_eq_left hlv]; trivial
                  · rw [ite_eq_right hlv]; simp [ctorVal, hlv]
                rw [hMotApp ctorVal hCtorMemInd nrRev hPack.2.1 hStrC]
                have hUnp := unpackFields_teleRel_orig hcl huses hM hsub hwfb hlen hok
                  hd0 hci0 hpsM (hc0.symm ▸ hfsInd)
                rw [hc0] at hUnp
                have hnrLen : nrRev.length = c.fields.length :=
                  packNR_length H M decl v psCanon.reverse c fs hfsM.length_left
                have hUnpEq : ∀ childFn, unpackFields H M decl v psCanon.reverse c nrRev
                    childFn = nrRev.reverse := fun childFn => by
                  apply List.ext_getElem
                  · rw [unpackFields_length, List.length_reverse, hnrLen]
                  · intro k _ hk2
                    simp only [unpackFields, List.getElem_map, List.getElem_range]
                    have hkF : k < c.fields.length := by
                      rw [List.length_reverse, hnrLen] at hk2; exact hk2
                    have hgf : c.fields.getD k (.sort .zero) = c.fields[k] := by
                      rw [List.getD, List.getElem?_eq_getElem hkF, Option.getD_some]
                    rw [hgf, hNoOcc _ (List.getElem_mem hkF)]
                    simp only [Bool.false_eq_true, ↓reduceIte, List.getD, List.getElem_reverse]
                    rw [List.getElem?_eq_getElem (by rw [hnrLen]; omega), Option.getD_some]
                    congr 1; rw [hnrLen]
                dsimp only at hUnp
                rw [hUnpEq] at hUnp
                have hCtorTele := vCtorFieldsWFB_to_tele hctorsWfb.1
                have hPwf := (hwfb.ok_valid us hlen hok).2.1
                have hpsCanRel : TeleRel H M v [] [] decl.params ps psCanon :=
                  teleRel_canonTele
                    (fun k hk ys1 ys2 hys' => (hPwf.sound hcl hM k hk .nil hys').1) hpsM
                have hctxPCan :
                    CtxRel H M_ind v decl.params.reverse ps.reverse psCanon.reverse := by
                  have h0 := (teleRel_congr_M (M1 := M) (M2 := M_ind) (fun e he ρ' =>
                    (evalExpr_addIndTypesInterp_noOcc v ρ' (hParamsNo e he)).symm)
                      hpsCanRel).toCtxRel .nil
                  simpa [List.append_nil] using h0
                have hUnp2 := vTelescopeWFB_teleRel_recontext hcl1 hMind hCtorTele hctxPCan
                  hctxPCan.symm.refl_left hUnp.refl_left
                have hEq1 := (hCtorTele.sound hcl1 hMind i hi hctxPCan (teleRel_take hUnp2)).1
                have hEq2 := (hCtorTele.sound hcl1 hMind i hi hctxPCan.symm (teleRel_take hUnp)).1
                have hEqField := hEq1.trans hEq2
                rw [evalExpr_addIndTypesInterp_noOcc v _ (hNoOcc _ (List.getElem_mem hi)),
                  evalExpr_addIndTypesInterp_noOcc v _ (hNoOcc _ (List.getElem_mem hi))]
                  at hEqField
                rw [hEqField]
                have hsplit : fs.reverse ++ ps.reverse =
                    [] ++ fs.reverse.take (F - i) ++ ((fs.take i).reverse ++ ps.reverse) := by
                  have hdrop : fs.reverse.drop (F - i) = (fs.take i).reverse := by
                    dsimp only [F]; rw [← hfsM.length_left, ← List.reverse_take]
                  rw [List.nil_append, ← List.append_assoc, ← hdrop, List.take_append_drop]
                dsimp only [ρ]
                rw [hgetF, hsplit]
                have hl := evalExpr_liftN H M_rec v c.fields[i] [] (fs.reverse.take (F - i))
                  ((fs.take i).reverse ++ ps.reverse)
                have htkL : (fs.reverse.take (F - i)).length = F - i := by
                  rw [List.length_take, List.length_reverse, hfsM.length_left]
                  dsimp only [F]; omega
                simp only [List.length_nil, htkL, List.nil_append] at hl
                rw [List.nil_append, hl, hFteleM _ (List.getElem_mem hi)]
              rw [hRetEq] at hApp
              exact hApp
            · obtain ⟨ps, fs, rfl, hps, hfs⟩ := teleMem_split_append hxs
              have hlenF : fs.length = F := teleMem_length hfs
              intro hi'
              have hta := teleTypes_append hps (t2 := c.fields) (x2 := fs)
              have hltF : F - 1 - i <
                  (teleTypes H M_rec v (ps.reverse ++ []) c.fields fs).length := by
                rw [teleTypes_length hfs]; omega
              have hEq : (teleTypes H M_rec v [] (decl.params ++ c.fields) (ps ++ fs) ++
                  [])[F - 1 - i]'hi' =
                  evalExpr H M_rec v ((fs.take i).reverse ++ ps.reverse) c.fields[i] := by
                simp only [List.append_nil, hta]
                rw [List.getElem_append_left (by simpa only [List.append_nil] using hltF)]
                have htg := teleTypes_getElem_eq hfs (k := i) hi
                simpa only [List.append_nil] using htg
              rw [hEq]
              simp only [List.reverse_append, List.append_nil]
              have hsplit : fs.reverse ++ ps.reverse =
                  [] ++ fs.reverse.take (F - i) ++ ((fs.take i).reverse ++ ps.reverse) := by
                have hdrop : fs.reverse.drop (F - i) = (fs.take i).reverse := by
                  rw [← hlenF, ← List.reverse_take]
                rw [List.nil_append, ← List.append_assoc, ← hdrop, List.take_append_drop]
              rw [hgetF, hsplit]
              have hl := evalExpr_liftN H M_rec v c.fields[i] [] (fs.reverse.take (F - i))
                ((fs.take i).reverse ++ ps.reverse)
              have htkL : (fs.reverse.take (F - i)).length = F - i := by
                rw [List.length_take, List.length_reverse, hlenF]; dsimp only [F]; omega
              simp only [List.length_nil, htkL, List.nil_append] at hl
              rw [List.nil_append, hl]
              exact .refl

/-! ## 3. `iotaDefEqs_semHasType` -/

private theorem iota_extract_tele {InBound : Nat → Prop} {H : SemHierarchy InBound}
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
    {xs : List H.Val}
    (hxs : TeleMem H (addInductInterp H M decl) (fun i => us_rec.getD i 0) []
      (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
        (decl.types[d].ctors[ci].fields.mapIdx fun i fi =>
          (decl.shiftRec fi).liftN (decl.types.length + decl.allCtors.length) i)) xs) :
    let v_rec := fun i => us_rec.getD i 0
    let v_ind := fun i => (usIndOfRec decl us_rec).getD i 0
    let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
    let M_ctors := addCtorsInterp H M M_ind decl
    let M_rec := addInductInterp H M decl
    ∃ ps ms mns fs,
      xs = ps ++ ms ++ mns ++ fs ∧
      TeleMem H M_rec v_rec []
        (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele) (ps ++ ms ++ mns) ∧
      TeleRel H M v_ind [] [] decl.params ps ps ∧
      TeleRel H M_ctors v_rec ps.reverse ps.reverse decl.motiveTele ms ms ∧
      TeleRel H M_ctors v_rec (ms.reverse ++ ps.reverse) (ms.reverse ++ ps.reverse)
        decl.minorTele mns mns ∧
      TeleRel H M_ind v_ind ps.reverse ps.reverse decl.types[d].ctors[ci].fields fs fs := by
  intro v_rec v_ind M_ind M_ctors M_rec
  have hOk := mkIotaDefEq_ok hcl huses hM hsub hwfb hlen hok hBelim hd hci
  let c := decl.types[d].ctors[ci]
  let M_len := decl.types.length
  let N := decl.allCtors.length
  let preTele := decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele
  let shiftedFields := c.fields.mapIdx fun i fi => (decl.shiftRec fi).liftN (M_len + N) i
  have hF_meta := decl_ctorFields_levelWF_and_indOnly huses hwfb.wf hd hci
  have hPreNoRec := recPrefix_noRec huses hwfb.wf
  have hShNoRec : ∀ A ∈ shiftedFields,
      A.hasConst (fun n => (decl.types.map fun it' => it'.name.mkRec).contains n) = false := by
    intro A hA
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hA
    simp only [shiftedFields, List.length_mapIdx] at hk
    simp only [shiftedFields, List.getElem_mapIdx, hasConst_liftN, hasConst_shiftRec]
    exact hasConst_noRec_of_indOnly hwfb.wf (hF_meta.1 _ (List.getElem_mem hk)).2
  have hTeleNoRec : ∀ A ∈ preTele ++ shiftedFields,
      A.hasConst (fun n => (decl.types.map fun it' => it'.name.mkRec).contains n) = false := by
    intro A hA
    rcases List.mem_append.mp hA with h1 | h2
    · exact hPreNoRec A h1
    · exact hShNoRec A h2
  have hxsRel : TeleRel H M_rec v_rec [] [] (preTele ++ shiftedFields) xs xs :=
    teleMem_to_teleRel hOk.1 hxs
  have hxsCtors : TeleRel H M_ctors v_rec [] [] (preTele ++ shiftedFields) xs xs :=
    teleRel_congr_M (fun A hA ρ' => evalExpr_addInductInterp_noRec v_rec ρ' (hTeleNoRec A hA))
      hxsRel
  obtain ⟨pmn, pmn', fs, fs', hsp1, hsp2, hpmn, hfsSh⟩ := hxsCtors.split_append
  have hpmnEq : pmn = pmn' := List.append_inj_left (hsp1.symm.trans hsp2)
    (by rw [hpmn.length_left, hpmn.length_right])
  have hfsEq : fs = fs' := List.append_inj_right (hsp1.symm.trans hsp2)
    (by rw [hpmn.length_left, hpmn.length_right])
  subst hpmnEq; subst hfsEq
  obtain ⟨ps, ps', ms, ms', mns, mns', h1, h2, hpsM, hms, hmns⟩ :=
    split_recPrefix huses hwfb.wf hlen hpmn
  have hpsEq : ps = ps' := List.append_inj_left
    (by simpa [List.append_assoc] using h1.symm.trans h2)
    (by rw [hpsM.length_left, hpsM.length_right])
  have hmsEq : ms = ms' := by
    have h2' := List.append_inj_right (by simpa [List.append_assoc] using h1.symm.trans h2)
      (by rw [hpsM.length_left, hpsM.length_right])
    exact List.append_inj_left h2' (by rw [hms.length_left, hms.length_right])
  have hmnsEq : mns = mns' := by
    have h2' := List.append_inj_right (by simpa [List.append_assoc] using h1.symm.trans h2)
      (by rw [hpsM.length_left, hpsM.length_right])
    exact List.append_inj_right h2' (by rw [hms.length_left, hms.length_right])
  subst hpsEq; subst hmsEq; subst hmnsEq
  have hmLen : ms.length = M_len := by rw [hms.length_left]; simp [VInductDecl.motiveTele, M_len]
  have hnLen : mns.length = N := by rw [hmns.length_left]; simp [VInductDecl.minorTele, N]
  rw [h1, List.append_nil, List.reverse_append, List.reverse_append] at hfsSh
  have hfsInd : TeleRel H M_ind v_ind ps.reverse ps.reverse c.fields fs fs := by
    have hmapEq : shiftedFields = (c.fields.map decl.shiftRec).mapIdx
        (fun j A => A.liftN (mns.reverse ++ ms.reverse).length (([] : List H.Val).length + j)) := by
      apply List.ext_getElem (by simp [shiftedFields])
      intro j _ _
      simp only [shiftedFields, List.getElem_mapIdx, List.getElem_map, List.length_nil,
        List.length_append, List.length_reverse, hmLen, hnLen, Nat.add_comm, Nat.add_zero]
    rw [hmapEq] at hfsSh
    have h3 := (teleRel_mapIdx_liftN_iff (H := H) (M := M_ctors) (v := v_rec)
      (tele := c.fields.map decl.shiftRec)
      (ρ1a := []) (ρ1mid := mns.reverse ++ ms.reverse) (ρ1b := ps.reverse)
      (ρ2a := []) (ρ2mid := mns.reverse ++ ms.reverse) (ρ2b := ps.reverse)
      rfl rfl).mp (by simpa only [List.nil_append, List.append_assoc] using hfsSh)
    rw [List.nil_append, teleRel_shiftRec hlen (fun e he => (hF_meta.1 e he).1)] at h3
    exact teleRel_congr_M (fun e he ρ' =>
      evalExpr_addCtorsInterp_indOnly hwfb.wf v_ind ρ' (hF_meta.1 e he).2) h3
  have hPreTM : TeleMem H M_rec v_rec [] preTele (ps ++ ms ++ mns) :=
    teleMem_congr_M (fun A hA ρ' => (evalExpr_addInductInterp_noRec v_rec ρ' (hPreNoRec A hA)).symm)
      (h1 ▸ teleMem_of_teleRel hpmn)
  exact ⟨ps, ms, mns, fs, by rw [hsp1, h1], hPreTM, hpsM, hms, hmns, hfsInd⟩

private theorem mkIotaDefEq_lhs_semHasType {InBound : Nat → Prop} {H : SemHierarchy InBound}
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
    let env' := decl.addInduct env
    let df := decl.mkIotaDefEq d (decl.minorIdxOf d ci) decl.types[d] decl.types[d].ctors[ci]
    SemHasType H env' M_rec v_rec [] [] df.lhs (evalExpr H M_rec v_rec [] df.type) := by
  intro v_rec M_rec env' df
  have hOk := mkIotaDefEq_ok hcl huses hM hsub hwfb hlen hok hBelim hd hci
  let us_ind := usIndOfRec decl us_rec
  let v_ind := fun i => us_ind.getD i 0
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  let M_ctors := addCtorsInterp H M M_ind decl
  let it := decl.types[d]
  let c := it.ctors[ci]
  let P := decl.numParams
  let M_len := decl.types.length
  let N := decl.allCtors.length
  let F := c.fields.length
  let J := it.indices.length
  let paramsRec := decl.params.map decl.shiftRec
  let motives := decl.motiveTele
  let minors := decl.minorTele
  let preTele := paramsRec ++ motives ++ minors
  let shiftedFields := c.fields.mapIdx fun i fi => (decl.shiftRec fi).liftN (M_len + N) i
  let fullTele := preTele ++ shiftedFields
  have hlenInd : us_ind.length = decl.uvars := usIndOfRec_length decl hlen
  have hM_rec := envModel_addInduct (okInd := okInd) hcl huses hM hsub hwfb
  have hI_meta := decl_indices_levelWF_and_indOnly huses hwfb.wf hd
  have hF_meta := decl_ctorFields_levelWF_and_indOnly huses hwfb.wf hd hci
  have hParamsNo := decl_params_hasIndOcc_false huses hwfb.wf
  have hItDNo := decl_indices_hasIndOcc_false huses hwfb.wf it (List.getElem_mem hd)
  have hCIdxsNo := (hwfb.wf.ctors_wf it (List.getElem_mem hd) c (List.getElem_mem hci)).2.1
  have hCtorNotRec : c.name ∉ decl.types.map fun it' => it'.name.mkRec :=
    ctor_not_rec_name hwfb.wf hd hci
  have hIndNotRec : it.name ∉ decl.types.map fun it' => it'.name.mkRec :=
    ind_not_rec_name hwfb.wf hd
  have hNotCtorD : it.name ∉ decl.types.flatMap fun it' => it'.ctors.map VInductCtor.name := by
    have hnd := hwfb.wf.names_nodup
    simp only [VInductDecl.allDeclaredNames, List.nodup_append] at hnd
    intro hm
    exact hnd.1.2.2 it.name (List.mem_map.mpr ⟨it, List.getElem_mem hd, rfl⟩) it.name hm rfl
  dsimp only [df, VInductDecl.mkIotaDefEq]
  refine semHasType_lams_of_isSetoid_foralls hOk.1 (hOk.1.sEq_mem_left hOk.2) fun xs hxs => ?_
  obtain ⟨ps, ms, mns, fs, rfl, hPreTM, hpsM, hms, hmns, hfsInd⟩ :=
    iota_extract_tele hcl huses hM hsub hwfb hlen hok hBelim hd hci hxs
  have hmLen : ms.length = M_len := by rw [hms.length_left]; simp [VInductDecl.motiveTele, M_len]
  have hnLen : mns.length = N := by rw [hmns.length_left]; simp [VInductDecl.minorTele, N]
  have hfLen : fs.length = F := hfsInd.length_left
  have hpLen : ps.length = P := hpsM.length_left
  let ρ := fs.reverse ++ mns.reverse ++ ms.reverse ++ ps.reverse
  have hStack : (ps ++ ms ++ mns ++ fs).reverse ++ [] = ρ := by
    simp only [List.append_nil, List.reverse_append, List.append_assoc, ρ]
  rw [hStack]
  have hRecLook : env'.constants it.name.mkRec = some ⟨decl.recUvars, decl.recTypeExpr d it⟩ :=
    (addInduct_const_lookup hwfb.wf).2.2 d hd
  have hRecOk := hM_rec.consts_ok it.name.mkRec ⟨decl.recUvars, decl.recTypeExpr d it⟩ us_rec
    hRecLook hlen (recName_okConst hwfb.wf hd hok hBelim)
  have hRecInstL : evalExpr H M_rec v_rec []
      ((decl.recTypeExpr d it).instL (VLevel.params decl.recUvars)) =
      evalExpr H M_rec v_rec [] (decl.recTypeExpr d it) := by
    rw [evalExpr_instL]; congr 1; funext k
    rw [← getD_map_eval_mc]
    have hpm : (VLevel.params decl.recUvars).map (VLevel.eval v_rec) = us_rec := by
      apply List.ext_getElem (by simp [VLevel.params, hlen])
      intro k _ hk2
      simp only [List.getElem_map, VLevel.params, List.getElem_range, VLevel.eval, v_rec,
        List.getD, List.getElem?_eq_getElem hk2, Option.getD_some]
    rw [hpm]
  have hRecConst : SemHasType H env' M_rec v_rec ρ
      (teleTypes H M_rec v_rec [] fullTele (ps ++ ms ++ mns ++ fs) ++ [])
      (.const it.name.mkRec (VLevel.params decl.recUvars))
      (evalExpr H M_rec v_rec [] (decl.recTypeExpr d it)) := by
    simp only [SemHasType, hRecLook, hRecInstL]; exact .refl
  have hRecMem : H.mem (evalExpr H M_rec v_rec ρ
      (.const it.name.mkRec (VLevel.params decl.recUvars)))
      (H.car (evalExpr H M_rec v_rec [] (decl.recTypeExpr d it))) := by
    rw [evalExpr_const_params H M_rec hlen]; exact hRecOk.2
  have hbP : (VExpr.bvars P (F + N + M_len)).map (evalExpr H M_rec v_rec ρ) = ps := by
    have h := evalExpr_bvars_slice H M_rec v_rec
      (pre := fs.reverse ++ mns.reverse ++ ms.reverse) (mid := ps) (post := [])
    have hl : (fs.reverse ++ mns.reverse ++ ms.reverse).length = F + N + M_len := by
      simp [hfLen, hnLen, hmLen]; omega
    rw [hl, hpLen, List.append_nil] at h
    simpa only [List.append_assoc, ρ] using h
  have hbM : (VExpr.bvars M_len (F + N)).map (evalExpr H M_rec v_rec ρ) = ms := by
    have h := evalExpr_bvars_slice H M_rec v_rec
      (pre := fs.reverse ++ mns.reverse) (mid := ms) (post := ps.reverse)
    have hl : (fs.reverse ++ mns.reverse).length = F + N := by simp [hfLen, hnLen]
    rw [hl, hmLen] at h
    simpa only [List.append_assoc, ρ] using h
  have hbN : (VExpr.bvars N F).map (evalExpr H M_rec v_rec ρ) = mns := by
    have h := evalExpr_bvars_slice H M_rec v_rec
      (pre := fs.reverse) (mid := mns) (post := ms.reverse ++ ps.reverse)
    simpa only [List.length_reverse, hfLen, hnLen, List.append_assoc, ρ] using h
  have hbF : (VExpr.bvars F 0).map (evalExpr H M_rec v_rec ρ) = fs := by
    have h := evalExpr_bvars_slice H M_rec v_rec
      (pre := []) (mid := fs) (post := mns.reverse ++ ms.reverse ++ ps.reverse)
    simpa only [List.length_nil, List.nil_append, hfLen, List.append_assoc, ρ] using h
  let idxsVals := c.indices.map (evalExpr H M v_ind (fs.reverse ++ ps.reverse))
  have hEvalIdxs : (c.indices.map fun idx => (decl.shiftRec idx).liftN (M_len + N) F).map
      (evalExpr H M_rec v_rec ρ) = idxsVals := by
    rw [List.map_map]; apply List.map_congr_left; intro e he
    simp only [Function.comp_apply]
    have hl := evalExpr_liftN H M_rec v_rec (decl.shiftRec e) fs.reverse
      (mns.reverse ++ ms.reverse) ps.reverse
    have hmid : (mns.reverse ++ ms.reverse).length = M_len + N := by
      simp [hnLen, hmLen, Nat.add_comm]
    rw [List.length_reverse, hfLen, hmid] at hl
    have hst : ρ = fs.reverse ++ (mns.reverse ++ ms.reverse) ++ ps.reverse := by
      simp only [ρ, List.append_assoc]
    rw [hst, hl, evalExpr_shiftRec_eq hlen (hF_meta.2 e he).1,
      evalExpr_addInductInterp_noRec v_ind _ (hasConst_noRec_of_indOnly hwfb.wf (hF_meta.2 e he).2),
      evalExpr_addCtorsInterp_indOnly hwfb.wf v_ind _ (hF_meta.2 e he).2,
      evalExpr_addIndTypesInterp_noOcc v_ind _ (hCIdxsNo e he)]
  let ctorVal := if decl.level.eval v_ind = 0 then H.empty
    else packNode H M decl v_ind (canonTele H M v_ind [] decl.params ps).reverse d ci c fs
  have hEvalCtor : evalExpr H M_rec v_rec ρ
      (VExpr.apps (.const c.name decl.indLvlsInRec)
        (VExpr.bvars P (F + N + M_len) ++ VExpr.bvars F 0)) = ctorVal := by
    rw [evalExpr_apps_foldApps, List.map_append, hbP, hbF,
      evalExpr_const_indLvlsInRec hlen, addInductInterp_not_rec hCtorNotRec,
      addCtorsInterp_ctor_val hwfb.wf hd hci us_ind]
    have hpInd : TeleRel H M_ind v_ind [] [] decl.params ps ps :=
      teleRel_congr_M (fun e he ρ' =>
        (evalExpr_addIndTypesInterp_noOcc v_ind ρ' (hParamsNo e he)).symm) hpsM
    have hPF := hpInd.append (by rw [List.append_nil]; exact hfsInd)
    rw [foldApps_curriedLam H M_ind v_ind hPF, List.append_nil, List.reverse_append,
      List.drop_left' (by rw [List.length_reverse, hfLen]),
      List.take_left' (by rw [List.length_reverse, hfLen])]
    simp only [List.reverse_reverse]
    rfl
  have hIdxsRel : TeleRel H M v_ind ps.reverse ps.reverse it.indices idxsVals idxsVals :=
    ctor_indices_teleRel hcl huses hM hwfb hlenInd hok hd hci hpsM hfsInd
  have hIdxsLen : idxsVals.length = J := hIdxsRel.length_left
  have hShIdxsTM : TeleMem H M_rec v_rec ((ps ++ ms ++ mns).reverse ++ [])
      (it.indices.mapIdx fun j idx => (decl.shiftRec idx).liftN (M_len + N) j) idxsVals := by
    have h1 : TeleRel H M_ctors v_rec ps.reverse ps.reverse (it.indices.map decl.shiftRec)
        idxsVals idxsVals :=
      (teleRel_shiftRec (M := M_ctors) hlen (fun e he => (hI_meta e he).1)).mpr
        (teleRel_congr_M (fun e he ρ' =>
          ((evalExpr_addCtorsInterp_indOnly hwfb.wf v_ind ρ' (hI_meta e he).2).trans
            (evalExpr_addIndTypesInterp_noOcc v_ind ρ' (hItDNo e he))).symm) hIdxsRel)
    have h2 := (teleRel_mapIdx_liftN_iff (H := H) (M := M_ctors) (v := v_rec)
      (tele := it.indices.map decl.shiftRec)
      (ρ1a := []) (ρ1mid := mns.reverse ++ ms.reverse) (ρ1b := ps.reverse)
      (ρ2a := []) (ρ2mid := mns.reverse ++ ms.reverse) (ρ2b := ps.reverse) rfl rfl).mpr
      (by simpa only [List.nil_append] using h1)
    have hmapEq : (it.indices.map decl.shiftRec).mapIdx
        (fun j A => A.liftN (mns.reverse ++ ms.reverse).length (([] : List H.Val).length + j)) =
        it.indices.mapIdx fun j idx => (decl.shiftRec idx).liftN (M_len + N) j := by
      apply List.ext_getElem (by simp)
      intro k _ _
      simp [hnLen, hmLen, Nat.add_comm]
    rw [hmapEq] at h2
    have hrev : (ps ++ ms ++ mns).reverse ++ [] = (mns.reverse ++ ms.reverse) ++ ps.reverse := by
      simp [List.reverse_append, List.append_assoc]
    rw [hrev]
    refine teleMem_congr_M (fun A hA ρ' => ?_) (teleMem_of_teleRel h2)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hA
    simp only [List.length_mapIdx] at hj
    simp only [List.getElem_mapIdx]
    exact (evalExpr_addInductInterp_noRec v_rec ρ'
      (by rw [hasConst_liftN, hasConst_shiftRec]
          exact hasConst_noRec_of_indOnly hwfb.wf (hI_meta _ (List.getElem_mem hj)).2)).symm
  have hPack := ctor_pack_sound hcl huses hM hsub hwfb hlenInd hok hd hci hpsM hfsInd
  have hCtorMemInd : H.mem ctorVal (H.car (indFamilyX H M decl d us_ind ps.reverse
      idxsVals.reverse)) := by
    have h2 := hPack.2.2.2.2
    have hmap1 : c.indices.map (evalExpr H M_ind v_ind (fs.reverse ++ ps.reverse)) = idxsVals :=
      List.map_congr_left fun e he => evalExpr_addIndTypesInterp_noOcc v_ind _ (hCIdxsNo e he)
    rw [hmap1] at h2
    by_cases hlv : decl.level.eval v_ind = 0
    · rw [ite_eq_left hlv] at h2
      simp only [ctorVal, hlv, ↓reduceIte, h2.2, SemHierarchy.propTrue,
        SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton]
    · rw [ite_eq_right hlv] at h2
      simpa only [ctorVal, hlv, ↓reduceIte] using h2.2.2
  have hMajEv : evalExpr H M_rec v_rec (idxsVals.reverse ++ ((ps ++ ms ++ mns).reverse ++ []))
      (VExpr.apps (.const it.name decl.indLvlsInRec)
        (VExpr.bvars P (J + M_len + N) ++ VExpr.bvars J 0)) =
      indFamilyX H M decl d us_ind ps.reverse idxsVals.reverse := by
    rw [evalExpr_apps_foldApps, List.map_append, evalExpr_const_indLvlsInRec hlen,
      addInductInterp_not_rec hIndNotRec, addCtorsInterp_not_ctor hNotCtorD]
    have hst : idxsVals.reverse ++ ((ps ++ ms ++ mns).reverse ++ []) =
        (idxsVals.reverse ++ mns.reverse ++ ms.reverse) ++ ps.reverse := by
      simp [List.reverse_append, List.append_assoc]
    have hbP' : (VExpr.bvars P (J + M_len + N)).map
        (evalExpr H M_rec v_rec (idxsVals.reverse ++ ((ps ++ ms ++ mns).reverse ++ []))) = ps := by
      rw [hst]
      have h := evalExpr_bvars_slice H M_rec v_rec
        (pre := idxsVals.reverse ++ mns.reverse ++ ms.reverse) (mid := ps) (post := [])
      have hl : (idxsVals.reverse ++ mns.reverse ++ ms.reverse).length = J + M_len + N := by
        simp [hIdxsLen, hnLen, hmLen]; omega
      rw [hl, hpLen, List.append_nil] at h
      exact h
    have hbI' : (VExpr.bvars J 0).map
        (evalExpr H M_rec v_rec (idxsVals.reverse ++ ((ps ++ ms ++ mns).reverse ++ []))) =
        idxsVals := by
      have h := evalExpr_bvars_slice H M_rec v_rec (pre := []) (mid := idxsVals)
        (post := (ps ++ ms ++ mns).reverse ++ [])
      simpa [hIdxsLen] using h
    rw [hbP', hbI']
    have hHead : M_ind.val it.name us_ind =
        curriedLam H M v_ind [] (decl.params ++ it.indices) fun fullRev =>
          indFamilyX H M decl d us_ind (fullRev.drop J) (fullRev.take J) := by
      have hf := findIndIdx_getElem hwfb.wf hd
      dsimp only [M_ind, addIndTypesInterp]
      rw [hf]; dsimp only
      rw [List.getElem?_eq_getElem hd]
    rw [hHead]
    have hPI := hpsM.append (by rw [List.append_nil]; exact hIdxsRel)
    rw [foldApps_curriedLam H M v_ind hPI, List.append_nil, List.reverse_append,
      List.drop_left' (by rw [List.length_reverse, hIdxsLen]),
      List.take_left' (by rw [List.length_reverse, hIdxsLen])]
  have hTmRec : TeleMem H M_rec v_rec []
      (paramsRec ++ motives ++ minors ++
        (it.indices.mapIdx fun j idx => (decl.shiftRec idx).liftN (M_len + N) j) ++
        [VExpr.apps (.const it.name decl.indLvlsInRec)
          (VExpr.bvars P (J + M_len + N) ++ VExpr.bvars J 0)])
      ((VExpr.bvars P (F + N + M_len) ++ VExpr.bvars M_len (F + N) ++ VExpr.bvars N F ++
        c.indices.map (fun idx => (decl.shiftRec idx).liftN (M_len + N) F) ++
        [VExpr.apps (.const c.name decl.indLvlsInRec)
          (VExpr.bvars P (F + N + M_len) ++ VExpr.bvars F 0)]).map
        (evalExpr H M_rec v_rec ρ)) := by
    simp only [List.map_append, List.map_singleton, hbP, hbM, hbN, hEvalIdxs, hEvalCtor]
    have h1234 := teleMem_append hPreTM hShIdxsTM
    have hMajM : H.mem ctorVal (H.car (evalExpr H M_rec v_rec
        (((ps ++ ms ++ mns) ++ idxsVals).reverse ++ [])
        (VExpr.apps (.const it.name decl.indLvlsInRec)
          (VExpr.bvars P (J + M_len + N) ++ VExpr.bvars J 0)))) := by
      have hrv : ((ps ++ ms ++ mns) ++ idxsVals).reverse ++ [] =
          idxsVals.reverse ++ ((ps ++ ms ++ mns).reverse ++ []) := by
        simp [List.reverse_append, List.append_assoc]
      rw [hrv, hMajEv]; exact hCtorMemInd
    exact teleMem_append h1234 (.cons hMajM .nil)
  dsimp only [VInductDecl.recTypeExpr] at hRecOk hRecMem hRecConst
  have hApp := semHasType_apps_of_foralls hRecOk.1 hRecMem hRecConst hTmRec
  have hRetEq : evalExpr H M_rec v_rec
      (((VExpr.bvars P (F + N + M_len) ++ VExpr.bvars M_len (F + N) ++ VExpr.bvars N F ++
        c.indices.map (fun idx => (decl.shiftRec idx).liftN (M_len + N) F) ++
        [VExpr.apps (.const c.name decl.indLvlsInRec)
          (VExpr.bvars P (F + N + M_len) ++ VExpr.bvars F 0)]).map
        (evalExpr H M_rec v_rec ρ)).reverse ++ [])
      (VExpr.apps (.bvar (1 + J + N + (M_len - 1 - d))) (VExpr.bvars J 1 ++ [.bvar 0])) =
      evalExpr H M_rec v_rec ρ
        (VExpr.apps (.bvar (F + N + (M_len - 1 - d)))
          (c.indices.map (fun idx => (decl.shiftRec idx).liftN (M_len + N) F) ++
            [VExpr.apps (.const c.name decl.indLvlsInRec)
              (VExpr.bvars P (F + N + M_len) ++ VExpr.bvars F 0)])) := by
    simp only [List.map_append, List.map_singleton, hbP, hbM, hbN, hEvalIdxs, hEvalCtor,
      List.append_nil, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.append_assoc, evalExpr_apps_foldApps]
    have hMd1 : evalExpr H M_rec v_rec
        (ctorVal :: idxsVals.reverse ++ (mns.reverse ++ (ms.reverse ++ ps.reverse)))
        (.bvar (1 + J + N + (M_len - 1 - d))) = ms.getD d H.empty := by
      have hpos : M_len - 1 - d < ms.reverse.length := by rw [List.length_reverse, hmLen]; omega
      have hlt1 : 1 + J + N + (M_len - 1 - d) <
          ((ctorVal :: idxsVals.reverse ++ mns.reverse) ++ ms.reverse).length := by
        simp [hIdxsLen, hnLen, hmLen]; omega
      have hst : ctorVal :: idxsVals.reverse ++ (mns.reverse ++ (ms.reverse ++ ps.reverse)) =
          ((ctorVal :: idxsVals.reverse ++ mns.reverse) ++ ms.reverse) ++ ps.reverse := by
        simp [List.append_assoc]
      rw [hst]
      simp only [evalExpr, List.getD, List.getElem?_append_left hlt1]
      rw [List.getElem?_append_right (by simp [hIdxsLen, hnLen]; omega)]
      have hsub : 1 + J + N + (M_len - 1 - d) -
          (ctorVal :: idxsVals.reverse ++ mns.reverse).length = M_len - 1 - d := by
        simp [hIdxsLen, hnLen]; omega
      rw [hsub, List.getElem?_eq_getElem hpos, List.getElem_reverse,
        List.getElem?_eq_getElem (by rw [hmLen]; exact hd)]
      simp only [Option.getD_some]; congr 1; omega
    have hMd2 : evalExpr H M_rec v_rec ρ (.bvar (F + N + (M_len - 1 - d))) =
        ms.getD d H.empty := by
      have hpos : M_len - 1 - d < ms.reverse.length := by rw [List.length_reverse, hmLen]; omega
      have hlt1 : F + N + (M_len - 1 - d) <
          ((fs.reverse ++ mns.reverse) ++ ms.reverse).length := by
        simp [hfLen, hnLen, hmLen]; omega
      have hst : ρ = ((fs.reverse ++ mns.reverse) ++ ms.reverse) ++ ps.reverse := by
        simp only [ρ, List.append_assoc]
      rw [hst]
      simp only [evalExpr, List.getD, List.getElem?_append_left hlt1]
      rw [List.getElem?_append_right (by simp [hfLen, hnLen])]
      have hsub : F + N + (M_len - 1 - d) - (fs.reverse ++ mns.reverse).length =
          M_len - 1 - d := by simp [hfLen, hnLen]
      rw [hsub, List.getElem?_eq_getElem hpos, List.getElem_reverse,
        List.getElem?_eq_getElem (by rw [hmLen]; exact hd)]
      simp only [Option.getD_some]; congr 1; omega
    have hbI : (VExpr.bvars J 1).map
        (evalExpr H M_rec v_rec
          (ctorVal :: idxsVals.reverse ++ (mns.reverse ++ (ms.reverse ++ ps.reverse)))) =
        idxsVals := by
      have h := evalExpr_bvars_slice H M_rec v_rec (pre := [ctorVal]) (mid := idxsVals)
        (post := mns.reverse ++ ms.reverse ++ ps.reverse)
      simpa only [List.length_singleton, List.singleton_append, List.append_assoc, hIdxsLen] using h
    have hb0 : evalExpr H M_rec v_rec
        (ctorVal :: idxsVals.reverse ++ (mns.reverse ++ (ms.reverse ++ ps.reverse)))
        (.bvar 0) = ctorVal := rfl
    rw [hMd1, hMd2, hbI, hb0]
  rw [hRetEq] at hApp
  exact hApp

private theorem mkIotaDefEq_rhs_semHasType {InBound : Nat → Prop} {H : SemHierarchy InBound}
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
    let env' := decl.addInduct env
    let df := decl.mkIotaDefEq d (decl.minorIdxOf d ci) decl.types[d] decl.types[d].ctors[ci]
    SemHasType H env' M_rec v_rec [] [] df.rhs (evalExpr H M_rec v_rec [] df.type) := by
  intro v_rec M_rec env' df
  have hOk := mkIotaDefEq_ok hcl huses hM hsub hwfb hlen hok hBelim hd hci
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
  have hF_meta := decl_ctorFields_levelWF_and_indOnly huses hwfb.wf hd hci
  have hParamsNo := decl_params_hasIndOcc_false huses hwfb.wf
  have hCIdxsNo := (hwfb.wf.ctors_wf it (List.getElem_mem hd) c (List.getElem_mem hci)).2.1
  have hCtorNotRec : c.name ∉ decl.types.map fun it' => it'.name.mkRec :=
    ctor_not_rec_name hwfb.wf hd hci
  dsimp only [df, VInductDecl.mkIotaDefEq]
  refine semHasType_lams_of_isSetoid_foralls hOk.1 (hOk.1.sEq_mem_right hOk.2) fun xs hxs => ?_
  obtain ⟨ps, ms, mns, fs, rfl, _, hpsM, hms, hmns, hfsInd⟩ :=
    iota_extract_tele hcl huses hM hsub hwfb hlen hok hBelim hd hci hxs
  have hmLen : ms.length = M_len := by rw [hms.length_left]; simp [VInductDecl.motiveTele, M_len]
  have hnLen : mns.length = N := by rw [hmns.length_left]; simp [VInductDecl.minorTele, N]
  have hfLen : fs.length = F := hfsInd.length_left
  have hpLen : ps.length = P := hpsM.length_left
  let ρ := fs.reverse ++ mns.reverse ++ ms.reverse ++ ps.reverse
  have hStack : (ps ++ ms ++ mns ++ fs).reverse ++ [] = ρ := by
    simp only [List.append_nil, List.reverse_append, List.append_assoc, ρ]
  rw [hStack]
  obtain ⟨hmiLt, hallAt⟩ := allCtors_minorIdxOf decl hd hci
  have hmiTele : mi < minors.length := by simp [minors, VInductDecl.minorTele, hmiLt, mi]
  obtain ⟨hMnS, hMnEq⟩ := teleRel_getElem_sEq hmns mi hmiTele
  have hgetMn : minors[mi]'hmiTele = (decl.minorBase d c).liftN mi 0 := by
    simp only [minors, VInductDecl.minorTele, List.getElem_mapIdx]
    change (decl.minorBase decl.allCtors[mi].1 decl.allCtors[mi].2).liftN mi 0 = _
    rw [hallAt]
  rw [hgetMn] at hMnS hMnEq
  have htakeMn : (mns.take mi).length = mi := by rw [List.length_take, hnLen]; omega
  have hstripMn := evalExpr_liftN H M_ctors v_rec (decl.minorBase d c) []
    (mns.take mi).reverse (ms.reverse ++ ps.reverse)
  rw [List.nil_append, List.nil_append, List.length_nil, List.length_reverse, htakeMn] at hstripMn
  rw [hstripMn] at hMnS hMnEq
  have hMinNoRec := minorBase_noRec huses hwfb.wf hd hci
  have hMinEqRec : evalExpr H M_rec v_rec (ms.reverse ++ ps.reverse) (decl.minorBase d c) =
      evalExpr H M_ctors v_rec (ms.reverse ++ ps.reverse) (decl.minorBase d c) :=
    evalExpr_addInductInterp_noRec v_rec _ hMinNoRec
  have hMnS' : H.IsSetoid (evalExpr H M_rec v_rec (ms.reverse ++ ps.reverse)
      (decl.minorBase d c)) := hMinEqRec.symm ▸ hMnS
  have hMnMem' : H.mem (evalExpr H M_rec v_rec ρ (.bvar (F + (N - 1 - mi))))
      (H.car (evalExpr H M_rec v_rec (ms.reverse ++ ps.reverse) (decl.minorBase d c))) := by
    have hEvHead : evalExpr H M_rec v_rec ρ (.bvar (F + (N - 1 - mi))) =
        mns.getD mi H.empty := by
      have hlt1 : F + (N - 1 - mi) < (fs.reverse ++ mns.reverse).length := by
        simp [hfLen, hnLen]; omega
      have hst : ρ = (fs.reverse ++ mns.reverse) ++ (ms.reverse ++ ps.reverse) := by
        simp only [ρ, List.append_assoc]
      rw [hst]
      simp only [evalExpr, List.getD, List.getElem?_append_left hlt1]
      rw [List.getElem?_append_right (by simp [hfLen])]
      have hsub : F + (N - 1 - mi) - fs.reverse.length = N - 1 - mi := by simp [hfLen]
      have hpos : N - 1 - mi < mns.reverse.length := by simp [hnLen]; omega
      rw [hsub, List.getElem?_eq_getElem hpos, List.getElem_reverse,
        List.getElem?_eq_getElem (by rw [hnLen]; exact hmiLt)]
      simp only [Option.getD_some]; congr 1; rw [hnLen]; omega
    rw [hEvHead, hMinEqRec]
    exact hMnS.sEq_mem_left hMnEq
  have hMnHead : SemHasType H env' M_rec v_rec ρ
      (teleTypes H M_rec v_rec [] fullTele (ps ++ ms ++ mns ++ fs) ++ [])
      (.bvar (F + (N - 1 - mi)))
      (evalExpr H M_rec v_rec (ms.reverse ++ ps.reverse) (decl.minorBase d c)) := by
    intro hi'
    obtain ⟨pmn, fs', hEq1, hpmnTM, hfsTM⟩ := teleMem_split_append hxs
    have hPreL : (ps ++ ms ++ mns).length = preTele.length := by
      simp [preTele, paramsRec, motives, minors, VInductDecl.motiveTele, VInductDecl.minorTele,
        hpLen, hmLen, hnLen, P, M_len, N, VInductDecl.numParams]
    have hpmnEq : pmn = ps ++ ms ++ mns :=
      List.append_inj_left hEq1.symm (by rw [teleMem_length hpmnTM, hPreL])
    have hfsEq : fs' = fs :=
      List.append_inj_right hEq1.symm (by rw [teleMem_length hpmnTM, hPreL])
    rw [hpmnEq] at hpmnTM hfsTM; rw [hfsEq] at hfsTM
    obtain ⟨pm, mns', hEq2, hpmTM, hmnsTM⟩ := teleMem_split_append hpmnTM
    have hPML : (ps ++ ms).length = (paramsRec ++ motives).length := by
      simp [paramsRec, motives, VInductDecl.motiveTele, hpLen, hmLen, P, M_len,
        VInductDecl.numParams]
    have hpmEq : pm = ps ++ ms :=
      List.append_inj_left hEq2.symm (by rw [teleMem_length hpmTM, hPML])
    have hmnsEq : mns' = mns :=
      List.append_inj_right hEq2.symm (by rw [teleMem_length hpmTM, hPML])
    rw [hpmEq] at hpmTM hmnsTM; rw [hmnsEq] at hmnsTM
    have hta1 := teleTypes_append hpmnTM (t2 := shiftedFields) (x2 := fs)
    have hta2 := teleTypes_append hpmTM (t2 := minors) (x2 := mns)
    have hFtl : (teleTypes H M_rec v_rec ((ps ++ ms ++ mns).reverse ++ []) shiftedFields fs).length
        = F := by rw [teleTypes_length hfsTM]; simp [F, c, it]
    have hNtl : (teleTypes H M_rec v_rec ((ps ++ ms).reverse ++ []) minors mns).length = N := by
      rw [teleTypes_length hmnsTM]; simp [VInductDecl.minorTele, N]
    have hEqIdx : (teleTypes H M_rec v_rec [] fullTele (ps ++ ms ++ mns ++ fs) ++
        [])[F + (N - 1 - mi)]'hi' =
        evalExpr H M_rec v_rec (ms.reverse ++ ps.reverse) (decl.minorBase d c) := by
      have hta1' : teleTypes H M_rec v_rec [] fullTele (ps ++ ms ++ mns ++ fs) =
          teleTypes H M_rec v_rec ((ps ++ ms ++ mns).reverse ++ []) shiftedFields fs ++
            (teleTypes H M_rec v_rec ((ps ++ ms).reverse ++ []) minors mns ++
              teleTypes H M_rec v_rec [] (paramsRec ++ motives) (ps ++ ms)) := by
        change teleTypes H M_rec v_rec [] (preTele ++ shiftedFields) ((ps ++ ms ++ mns) ++ fs) = _
        rw [hta1]; exact congrArg _ hta2
      have hsub : F + (N - 1 - mi) -
          (teleTypes H M_rec v_rec ((ps ++ ms ++ mns).reverse ++ []) shiftedFields fs).length =
          N - 1 - mi := by rw [hFtl]; omega
      have h0 : (teleTypes H M_rec v_rec [] fullTele (ps ++ ms ++ mns ++ fs) ++
          [])[F + (N - 1 - mi)]'hi' =
          evalExpr H M_rec v_rec ((mns.take mi).reverse ++ ((ps ++ ms).reverse ++ []))
            (minors[mi]'hmiTele) := by
        have hEqL : (teleTypes H M_rec v_rec [] fullTele (ps ++ ms ++ mns ++ fs) ++
            [])[F + (N - 1 - mi)]'hi' =
            (teleTypes H M_rec v_rec ((ps ++ ms ++ mns).reverse ++ []) shiftedFields fs ++
              (teleTypes H M_rec v_rec ((ps ++ ms).reverse ++ []) minors mns ++
                teleTypes H M_rec v_rec [] (paramsRec ++ motives) (ps ++ ms)))[
              F + (N - 1 - mi)]'(by
                simpa only [List.append_nil, hta1'] using hi') := by
          simp only [List.append_nil, hta1']
        rw [hEqL, List.getElem_append_right (by rw [hFtl]; omega),
          List.getElem_append_left (by rw [hsub, hNtl]; omega)]
        have htg := teleTypes_getElem_eq hmnsTM (k := mi) hmiTele
        have hIdxEq : F + (N - 1 - mi) -
            (teleTypes H M_rec v_rec ((ps ++ ms ++ mns).reverse ++ []) shiftedFields fs).length =
            decl.minorTele.length - 1 - mi := by
          rw [hsub]; simp [VInductDecl.minorTele, N]
        have hCongr : ∀ {l : List H.Val} {a b : Nat} (ha : a < l.length) (hb : b < l.length),
            a = b → l[a]'ha = l[b]'hb := fun _ _ h => by subst h; rfl
        exact (hCongr _ _ hIdxEq).trans htg
      rw [h0, hgetMn]
      have hrev : (ps ++ ms).reverse ++ [] = ms.reverse ++ ps.reverse := by
        simp [List.reverse_append]
      rw [hrev]
      have hl := evalExpr_liftN H M_rec v_rec (decl.minorBase d c) []
        (mns.take mi).reverse (ms.reverse ++ ps.reverse)
      rw [List.nil_append, List.nil_append, List.length_nil, List.length_reverse, htakeMn] at hl
      exact hl
    rw [hEqIdx]; exact .refl
  let rcVals := (decl.recFieldsOf c).map fun entry =>
    evalExpr H M_rec v_rec ρ (decl.mkRecCall F entry.1 entry.2.1 entry.2.2.1 entry.2.2.2)
  have hihsMem : ∀ (t : Nat) (ht : t < (decl.recFieldsOf c).length),
      let entry := (decl.recFieldsOf c)[t]
      let ty := curriedPi H M v_ind ((fs.take entry.1).reverse ++ ps.reverse) entry.2.1 fun ρ' =>
        let xs := (ρ'.take entry.2.1.length).reverse
        foldApps H (ms.getD entry.2.2.1 H.empty)
          (entry.2.2.2.map (evalExpr H M v_ind ρ') ++ [foldApps H (fs.getD entry.1 H.empty) xs])
      H.mem (rcVals[t]'(by simp [rcVals, ht])) (H.car ty) := by
    intro t ht
    have hrc := mkRecCall_sEq_unpacked hcl huses hM hsub hwfb hlen hok hBelim hd hci ht
      hpsM hms hmns hfsInd
    have hS := hrc.2.1
    have hEq := hrc.2.2.2.2
    rw [hrc.1] at hS
    have hm := hS.sEq_mem_left hEq
    simpa only [rcVals, List.getElem_map, ρ, F, c, M_rec, v_rec, v_ind, us_ind,
      List.append_assoc] using hm
  obtain ⟨hCombTM, hRetMinor⟩ := minorBase_teleMem_and_ret huses hwfb.wf hlen hd hci
    hpsM hmLen hfsInd (by simp [rcVals, c, it]) hihsMem
  have hArgsMap : (VExpr.bvars F 0 ++ (decl.recFieldsOf c).map fun entry =>
        decl.mkRecCall F entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).map
      (evalExpr H M_rec v_rec ρ) = fs ++ rcVals := by
    rw [List.map_append, List.map_map]
    have hbF : (VExpr.bvars F 0).map (evalExpr H M_rec v_rec ρ) = fs := by
      have h := evalExpr_bvars_slice H M_rec v_rec (pre := []) (mid := fs)
        (post := mns.reverse ++ ms.reverse ++ ps.reverse)
      simpa only [List.length_nil, List.nil_append, hfLen, List.append_assoc, ρ] using h
    rw [hbF]; rfl
  dsimp only [VInductDecl.minorBase] at hMnS' hMnMem' hMnHead
  have hApp := semHasType_apps_of_foralls hMnS' hMnMem' hMnHead (hArgsMap.symm ▸ hCombTM)
  have hRetMatch : evalExpr H M_rec v_rec
      (((VExpr.bvars F 0 ++ (decl.recFieldsOf c).map fun entry =>
          decl.mkRecCall F entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).map
        (evalExpr H M_rec v_rec ρ)).reverse ++ (ms.reverse ++ ps.reverse))
      (VExpr.apps (.bvar ((decl.recFieldsOf c).length + F + (M_len - 1 - d)))
        (c.indices.map (fun idx =>
          ((decl.shiftRec idx).liftN M_len F).liftN (decl.recFieldsOf c).length 0) ++
         [VExpr.apps (.const c.name decl.indLvlsInRec)
           (VExpr.bvars P ((decl.recFieldsOf c).length + F + M_len) ++
            VExpr.bvars F (decl.recFieldsOf c).length)])) =
      evalExpr H M_rec v_rec ρ
        (VExpr.apps (.bvar (F + N + (M_len - 1 - d)))
          (c.indices.map (fun idx => (decl.shiftRec idx).liftN (M_len + N) F) ++
            [VExpr.apps (.const c.name decl.indLvlsInRec)
              (VExpr.bvars P (F + N + M_len) ++ VExpr.bvars F 0)])) := by
    rw [hArgsMap, hRetMinor]
    rw [evalExpr_apps_foldApps, List.map_append, List.map_singleton]
    have hMd2 : evalExpr H M_rec v_rec ρ (.bvar (F + N + (M_len - 1 - d))) =
        ms.getD d H.empty := by
      have hpos : M_len - 1 - d < ms.reverse.length := by rw [List.length_reverse, hmLen]; omega
      have hlt1 : F + N + (M_len - 1 - d) <
          ((fs.reverse ++ mns.reverse) ++ ms.reverse).length := by
        simp [hfLen, hnLen, hmLen]; omega
      have hst : ρ = ((fs.reverse ++ mns.reverse) ++ ms.reverse) ++ ps.reverse := by
        simp only [ρ, List.append_assoc]
      rw [hst]
      simp only [evalExpr, List.getD, List.getElem?_append_left hlt1]
      rw [List.getElem?_append_right (by simp [hfLen, hnLen])]
      have hsub : F + N + (M_len - 1 - d) - (fs.reverse ++ mns.reverse).length =
          M_len - 1 - d := by simp [hfLen, hnLen]
      rw [hsub, List.getElem?_eq_getElem hpos, List.getElem_reverse,
        List.getElem?_eq_getElem (by rw [hmLen]; exact hd)]
      simp only [Option.getD_some]; congr 1; omega
    have hEvalIdxs : (c.indices.map fun idx => (decl.shiftRec idx).liftN (M_len + N) F).map
        (evalExpr H M_rec v_rec ρ) =
        c.indices.map (evalExpr H M v_ind (fs.reverse ++ ps.reverse)) := by
      rw [List.map_map]; apply List.map_congr_left; intro e he
      simp only [Function.comp_apply]
      have hl := evalExpr_liftN H M_rec v_rec (decl.shiftRec e) fs.reverse
        (mns.reverse ++ ms.reverse) ps.reverse
      have hmid : (mns.reverse ++ ms.reverse).length = M_len + N := by
        simp [hnLen, hmLen, Nat.add_comm]
      rw [List.length_reverse, hfLen, hmid] at hl
      have hst : ρ = fs.reverse ++ (mns.reverse ++ ms.reverse) ++ ps.reverse := by
        simp only [ρ, List.append_assoc]
      rw [hst, hl, evalExpr_shiftRec_eq hlen (hF_meta.2 e he).1,
        evalExpr_addInductInterp_noRec v_ind _
          (hasConst_noRec_of_indOnly hwfb.wf (hF_meta.2 e he).2),
        evalExpr_addCtorsInterp_indOnly hwfb.wf v_ind _ (hF_meta.2 e he).2,
        evalExpr_addIndTypesInterp_noOcc v_ind _ (hCIdxsNo e he)]
    have hEvalCtor : evalExpr H M_rec v_rec ρ
        (VExpr.apps (.const c.name decl.indLvlsInRec)
          (VExpr.bvars P (F + N + M_len) ++ VExpr.bvars F 0)) =
        (if decl.level.eval v_ind = 0 then H.empty
         else packNode H M decl v_ind (canonTele H M v_ind [] decl.params ps).reverse
           d ci c fs) := by
      have hbP : (VExpr.bvars P (F + N + M_len)).map (evalExpr H M_rec v_rec ρ) = ps := by
        have h := evalExpr_bvars_slice H M_rec v_rec
          (pre := fs.reverse ++ mns.reverse ++ ms.reverse) (mid := ps) (post := [])
        have hl : (fs.reverse ++ mns.reverse ++ ms.reverse).length = F + N + M_len := by
          simp [hfLen, hnLen, hmLen]; omega
        rw [hl, hpLen, List.append_nil] at h
        simpa only [List.append_assoc, ρ] using h
      have hbF : (VExpr.bvars F 0).map (evalExpr H M_rec v_rec ρ) = fs := by
        have h := evalExpr_bvars_slice H M_rec v_rec (pre := []) (mid := fs)
          (post := mns.reverse ++ ms.reverse ++ ps.reverse)
        simpa only [List.length_nil, List.nil_append, hfLen, List.append_assoc, ρ] using h
      rw [evalExpr_apps_foldApps, List.map_append, hbP, hbF,
        evalExpr_const_indLvlsInRec hlen, addInductInterp_not_rec hCtorNotRec,
        addCtorsInterp_ctor_val hwfb.wf hd hci us_ind]
      have hpInd : TeleRel H M_ind v_ind [] [] decl.params ps ps :=
        teleRel_congr_M (fun e he ρ' =>
          (evalExpr_addIndTypesInterp_noOcc v_ind ρ' (hParamsNo e he)).symm) hpsM
      have hPF := hpInd.append (by rw [List.append_nil]; exact hfsInd)
      rw [foldApps_curriedLam H M_ind v_ind hPF, List.append_nil, List.reverse_append,
        List.drop_left' (by rw [List.length_reverse, hfLen]),
        List.take_left' (by rw [List.length_reverse, hfLen])]
      simp only [List.reverse_reverse]
      rfl
    rw [hMd2, hEvalIdxs, hEvalCtor]
  rw [hRetMatch] at hApp
  exact hApp

/-- Head-spine `SemHasType` on both endpoints of EVERY $\iota$-reduction `VDefEq`
(`df ∈ decl.iotaDefEqs`)! -/
theorem iotaDefEqs_semHasType {InBound : Nat → Prop} {H : SemHierarchy InBound}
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
    let env' := decl.addInduct env
    SemHasType H env' M_rec v_rec [] [] df.lhs (evalExpr H M_rec v_rec [] df.type) ∧
    SemHasType H env' M_rec v_rec [] [] df.rhs (evalExpr H M_rec v_rec [] df.type) := by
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
      intro h; cases p with
      | mk d c =>
        simp only [VInductDecl.iotaDefEqs.go] at h
        cases hget : decl.types[d]? with
        | none =>
          rw [hget] at h
          obtain ⟨k, hk, h1⟩ := ih (base + 1) h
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
          simp only [VInductDecl.allCtors.go, List.map_append, List.map_map,
            List.flatMap_cons, ih (d0 + 1)]
          rfl
      rw [hmapEq]; exact h1.1.2.1
    have heqName : (decl.allCtors.map fun p => p.2.name)[mi]'(by simp [hmi]) =
        (decl.allCtors.map fun p => p.2.name)[decl.minorIdxOf d ci]'(by simp [hmi2]) := by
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
            exact congrArg Nat.succ (ih hnd.2 (Nat.lt_of_succ_lt_succ hi)
              (Nat.lt_of_succ_lt_succ hj) heq)
    exact hnodupInj hndC (by simpa using hmi) (by simpa using hmi2) heqName
  rw [hallEq, List.getElem?_eq_getElem hd] at hmatch
  dsimp only at hmatch
  subst hmatch
  rw [hmiEq] at hlen ⊢
  exact ⟨mkIotaDefEq_lhs_semHasType hcl huses hM hsub hwfb hlen hok hBelim hd hci,
    mkIotaDefEq_rhs_semHasType hcl huses hM hsub hwfb hlen hok hBelim hd hci⟩

/-! ## 4. `defEqSemHasType_addInduct` -/

private theorem iota_or_k_uvars {decl : VInductDecl} {df : VDefEq}
    (h : df ∈ decl.iotaDefEqs ∨ df ∈ decl.kDefEq?.toList) : df.uvars = decl.recUvars := by
  rcases h with hI | hKm
  · unfold VInductDecl.iotaDefEqs at hI
    suffices ∀ base xs, df ∈ VInductDecl.iotaDefEqs.go decl base xs →
        df.uvars = decl.recUvars from this 0 decl.allCtors hI
    intro base xs
    induction xs generalizing base with
    | nil => intro hm; cases hm
    | cons p rest ih =>
      intro hm; cases p with | mk d c =>
      simp only [VInductDecl.iotaDefEqs.go] at hm
      cases hget : decl.types[d]? with
      | none => rw [hget] at hm; exact ih _ hm
      | some it =>
        rw [hget] at hm
        rcases List.mem_cons.mp hm with rfl | htl
        · rfl
        · exact ih _ htl
  · have hK' := Option.mem_toList.mp hKm
    unfold VInductDecl.kDefEq? at hK'
    split at hK'
    · cases hK'
    · split at hK'
      · split at hK'
        · injection hK' with hEq; subst hEq; rfl
        · cases hK'
      · cases hK'

/-- Preservation of `DefEqSemHasType` across ANY well-formed inductive declaration `decl`! -/
theorem defEqSemHasType_addInduct {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hDef : DefEqSemHasType H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd) :
    DefEqSemHasType H (addInductBudget (InBound := InBound) bud decl okInd) (decl.addInduct env)
      (addInductInterp H M decl) := by
  obtain ⟨_, hFreshDF⟩ := allDefEqs_lam_headed_and_fresh huses hwfb.wf
  intro df us hdf hlen hok
  simp only [VInductDecl.addInduct, VEnv.addDefEqList] at hdf
  rcases hdf with hdfOld | hdfNew
  · have heqDef : (decl.addRecs (decl.addCtors (decl.addIndTypes env))).defeqs = env.defeqs := by
      have h1 : ∀ (ts : List VInductType) (e : VEnv),
          (ts.foldl (fun acc it =>
            acc.addConstRaw it.name ⟨decl.uvars, decl.indTypeExpr it⟩) e).defeqs = e.defeqs := by
        intro ts; induction ts with | nil => intro _; rfl | cons _ _ ih => intro e; exact ih _
      have h2 : ∀ (ts : List VInductType) (e : VEnv),
          (ts.foldl (fun acc it => it.ctors.foldl (fun acc' c =>
            acc'.addConstRaw c.name ⟨decl.uvars, decl.ctorTypeExpr it c⟩) acc) e).defeqs =
          e.defeqs := by
        intro ts; induction ts with
        | nil => intro _; rfl
        | cons it _ ih =>
          intro e; rw [List.foldl_cons, ih]; generalize it.ctors = cs
          induction cs generalizing e with | nil => rfl | cons _ _ ihc => exact ihc _
      have h3 : ∀ (d0 : Nat) (e : VEnv) (ts : List VInductType),
          (VInductDecl.addRecs.go decl d0 e ts).defeqs = e.defeqs := by
        intro d0 e ts
        induction ts generalizing d0 e with | nil => rfl | cons _ _ ih => exact ih (d0 + 1) _
      exact (h3 0 _ decl.types).trans ((h2 decl.types _).trans (h1 decl.types env))
    rw [heqDef] at hdfOld
    have hnotNew := hFreshDF df hdfOld
    simp only [VInductDecl.allDefEqs, List.mem_append, not_or] at hnotNew
    have hokOld : bud.okDefEq df us := by
      dsimp only [addInductBudget] at hok
      rw [ite_eq_right (by rintro (h | h); exact hnotNew.1.1.1.1 h; exact hnotNew.1.1.1.2 h),
        ite_eq_right
          (by rintro (h | h | h); exact hnotNew.1.1.2 h; exact hnotNew.1.2 h;
              exact hnotNew.2 h)] at hok
      exact hok
    obtain ⟨hL, hR⟩ := hDef df us hdfOld hlen hokOld
    have hle := VInductDecl.le_addInduct hwfb.wf
    have hAgree : ∀ c vs, (env.constants c).isNone = false →
        (addInductInterp H M decl).val c vs = M.val c vs := by
      intro c vs hc
      apply addInductInterp_old
      intro hmem; rw [hwfb.wf.names_fresh c hmem] at hc; cases hc
    have hu := huses.2 df hdfOld
    have hTyEq : evalExpr H (addInductInterp H M decl) (fun i => us.getD i 0) [] df.type =
        evalExpr H M (fun i => us.getD i 0) [] df.type :=
      evalExpr_hasConst_false H _ hu.2.2 hAgree []
    have hleC : ∀ c, (env.constants c).isSome = true →
        (decl.addInduct env).constants c = env.constants c := by
      intro c hc; cases h0 : env.constants c with
      | none => simp [h0] at hc
      | some ci => exact hle.1 c ci h0
    have hAgreeSome : ∀ c vs, (env.constants c).isSome = true →
        (addInductInterp H M decl).val c vs = M.val c vs := by
      intro c vs hc; cases h0 : env.constants c with
      | none => simp [h0] at hc
      | some _ => exact hAgree c vs (by simp [h0])
    dsimp only; rw [hTyEq]
    exact ⟨semHasType_congr_env hleC hAgreeSome huses hu.1 hL,
      semHasType_congr_env hleC hAgreeSome huses hu.2.1 hR⟩
  · simp only [VInductDecl.allDefEqs, List.mem_append, Option.mem_toList] at hdfNew
    rcases hdfNew with (((hIota | hK) | hEta) | hProj) | hUnit
    · have hokR : okInd (usIndOfRec decl us) ∧ InBound (elimUnivOfRec decl us) := by
        dsimp only [addInductBudget] at hok
        rwa [ite_eq_left (Or.inl hIota)] at hok
      exact iotaDefEqs_semHasType hcl huses hM hsub hwfb hIota hlen hokR.1 hokR.2
    · have hokR : okInd (usIndOfRec decl us) ∧ InBound (elimUnivOfRec decl us) := by
        dsimp only [addInductBudget] at hok
        rwa [ite_eq_left (Or.inr (Option.mem_toList.mpr hK))] at hok
      exact kDefEq_semHasType hcl huses hM hsub hwfb hK hlen hokR.1 hokR.2
    · have hokI : okInd us := by
        dsimp only [addInductBudget] at hok
        by_cases h1 : df ∈ decl.iotaDefEqs ∨ df ∈ decl.kDefEq?.toList
        · cases hle : decl.largeElim with
          | false => unfold VInductDecl.structEtaDefEq? at hEta; simp [hle] at hEta
          | true =>
            exfalso
            have hlen1 : df.uvars = decl.uvars := by
              unfold VInductDecl.structEtaDefEq? at hEta
              split at hEta
              · cases hEta
              · split at hEta
                · split at hEta
                  · injection hEta with hEq; subst hEq; rfl
                  · cases hEta
                · cases hEta
            have hlen2 := iota_or_k_uvars h1
            simp only [VInductDecl.recUvars, hle, ↓reduceIte] at hlen2; omega
        · rw [ite_eq_right h1, ite_eq_left (Or.inl (Option.mem_toList.mpr hEta))] at hok
          exact hok
      exact structEtaDefEq_semHasType hcl huses hM hsub hwfb hEta hlen hokI
    · have hokI : okInd us := by
        dsimp only [addInductBudget] at hok
        by_cases h1 : df ∈ decl.iotaDefEqs ∨ df ∈ decl.kDefEq?.toList
        · cases hle : decl.largeElim with
          | false => unfold VInductDecl.projRedDefEqs at hProj; simp [hle] at hProj
          | true =>
            exfalso
            have hlen1 : df.uvars = decl.uvars := by
              unfold VInductDecl.projRedDefEqs at hProj
              split at hProj
              · cases hProj
              · split at hProj
                · split at hProj
                  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hProj; rfl
                  · cases hProj
                · cases hProj
            have hlen2 := iota_or_k_uvars h1
            simp only [VInductDecl.recUvars, hle, ↓reduceIte] at hlen2; omega
        · rw [ite_eq_right h1, ite_eq_left (Or.inr (Or.inl hProj))] at hok
          exact hok
      exact projRedDefEqs_semHasType hcl huses hM hsub hwfb hProj hlen hokI
    · have hokI : okInd us := by
        dsimp only [addInductBudget] at hok
        by_cases h1 : df ∈ decl.iotaDefEqs ∨ df ∈ decl.kDefEq?.toList
        · rw [ite_eq_left h1] at hok
          cases hle : decl.largeElim with
          | false =>
            have hUs : usIndOfRec decl us = us := by simp [usIndOfRec, hle]
            rw [hUs] at hok; exact hok.1
          | true =>
            exfalso
            have hlen1 : df.uvars = decl.uvars := by
              unfold VInductDecl.unitEqDefEq? at hUnit
              split at hUnit
              · cases hUnit
              · split at hUnit
                · injection hUnit with hEq; subst hEq; rfl
                · cases hUnit
            have hlen2 := iota_or_k_uvars h1
            simp only [VInductDecl.recUvars, hle, ↓reduceIte] at hlen2; omega
        · rw [ite_eq_right h1, ite_eq_left (Or.inr (Or.inr (Option.mem_toList.mpr hUnit)))] at hok
          exact hok
      exact unitEqDefEq_semHasType hcl huses hM hwfb hUnit hlen hokI

#assert_std3 recPrefix_noRec
#assert_std3 split_recPrefix
#assert_std3 ctor_indices_teleRel
#assert_std3 field_closedN
#assert_std3 isDiscrete_empty
#assert_std3 recName_okConst
#assert_std3 minorBase_teleMem_and_ret
#assert_std3 projRedDefEqs_semHasType
#assert_std3 iotaDefEqs_semHasType
#assert_std3 defEqSemHasType_addInduct

end

end LeanQbe.T.Examples.LeanKernel.Spec.ModelCastInd
