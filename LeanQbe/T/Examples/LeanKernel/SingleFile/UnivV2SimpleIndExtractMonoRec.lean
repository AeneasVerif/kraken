/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractMono
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Monomorphization Recursor Equality
(`SingleFile/UnivV2SimpleIndExtractMonoRec`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`maxHeartbeats`, ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`) exact recursor
interpretation equality `v2DeclMono_addInductInterp_rec_eq` connecting `v2DeclMono decl us` at
`[u_m]` to `decl` at `u_m :: us` on both `Prop` (via `propNode_subsingleton_of_canLargeElimSem`)
and `Type` (via leaf `recValidNode`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractMonoRec

open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractMono

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SimpleIndExtractMonoRec leaked arch imports: {arch.toList}"

public section

private theorem unpackFields_nonRec {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) {decl : VInductDecl} {it : VInductType} {c : VInductCtor}
    (v : Nat → Nat) (psRev nrRev : List H.Val)
    (hNR : decl.isRec = false) (hit : it ∈ decl.types) (hc : c ∈ it.ctors)
    (childFn : ∀ (t : Nat), t < (decl.recFieldsOf c).length → List H.Val → H.Val) :
    unpackFields H M decl v psRev c nrRev childFn =
    (List.range c.fields.length).map fun i => nrRev.getD (c.fields.length - 1 - i) H.empty := by
  have hNoF := (nonRec_fields_noOcc hNR hit hc).1
  unfold unpackFields
  apply List.map_congr_left
  intro i hi
  have hiLt : i < c.fields.length := List.mem_range.mp hi
  have hget : c.fields.getD i (.sort .zero) = c.fields[i]'hiLt := by
    rw [List.getD, List.getElem?_eq_getElem hiLt, Option.getD_some]
  dsimp only
  rw [hget, hNoF _ (List.getElem_mem hiLt)]; rfl

private theorem recPropNode_nonRec_eval {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) {decl : VInductDecl} {it : VInductType} {c : VInductCtor}
    {v : Nat → Nat} {psRev mns : List H.Val}
    (hNR : decl.isRec = false) (hts : decl.types = [it]) (hcs : it.ctors = [c])
    {idxs : List H.Val} (pn : PropNode H M decl v psRev 0 idxs)
    {nr : List H.Val} (hnr : ValidNR H M decl v psRev c nr)
    (hsub : ∀ (p1 p2 : PropNode H M decl v psRev 0 idxs), p1 = p2)
    (hId : canonTele H M v psRev it.indices (c.indices.map (evalExpr H M v (nr ++ psRev))) = idxs) :
    recPropNode H M decl v psRev mns pn =
    foldApps H (mns.getD 0 H.empty)
      ((List.range c.fields.length).map fun i => nr.getD (c.fields.length - 1 - i) H.empty) := by
  have hd0 : 0 < decl.types.length := by simp [hts]
  have hci0 : 0 < decl.types[0].ctors.length := by simp [hts, hcs]
  have hrf := (nonRec_fields_noOcc hNR (by rw [hts]; exact List.mem_cons_self)
    (by rw [hcs]; exact List.mem_cons_self)).2
  let pn0 : PropNode H M decl v psRev 0
      (canonTele H M v psRev decl.types[0].indices
        (decl.types[0].ctors[0].indices.map (evalExpr H M v (nr ++ psRev)))) :=
    PropNode.mk hd0 hci0 nr (by simpa [hts, hcs] using hnr)
      (fun t ht =>
        by simp only [hts, hcs, List.getElem_cons_zero] at ht; rw [hrf] at ht; exact nomatch ht)
  have hId' : canonTele H M v psRev decl.types[0].indices
      (decl.types[0].ctors[0].indices.map (evalExpr H M v (nr ++ psRev))) = idxs := by
    simpa [hts, hcs] using hId
  rw [hsub pn (hId' ▸ pn0)]
  have hCast : ∀ {is1 is2 : List H.Val} (heq : is1 = is2) (p : PropNode H M decl v psRev 0 is1),
      recPropNode H M decl v psRev mns (heq ▸ p) = recPropNode H M decl v psRev mns p := by
    rintro _ _ rfl _; rfl
  rw [hCast hId' pn0]
  dsimp only [recPropNode, pn0]
  have hcEq : decl.types[0].ctors[0] = c := by simp [hts, hcs]
  have hMI : decl.minorIdxOf 0 0 = 0 := rfl
  have hrf0 : decl.recFieldsOf (decl.types[0].ctors[0]) = [] := by rw [hcEq]; exact hrf
  have hml : ∀ {α β : Type _} (f : Nat → α → β) (l : List α), l = [] → l.mapIdx f = [] := by
    rintro _ _ _ _ rfl; rfl
  rw [hMI, hml _ _ hrf0, List.append_nil]
  rw [unpackFields_nonRec H M v psRev nr hNR (List.getElem_mem hd0) (List.getElem_mem hci0), hcEq]

private theorem recValidNode_nonRec_eval {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) {decl : VInductDecl} {it : VInductType} {c : VInductCtor}
    {v : Nat → Nat} {psRev mns : List H.Val}
    (hNR : decl.isRec = false) (hts : decl.types = [it]) (hcs : it.ctors = [c])
    {major : H.Val} {idxs : List H.Val}
    (hvn : ValidNode H M decl v psRev major 0 idxs) :
    recValidNode H M decl v psRev mns major hvn.acc =
    foldApps H (mns.getD 0 H.empty)
      ((List.range c.fields.length).map fun i =>
        (decodeList H c.fields.length (H.snd (H.fst major))).getD (c.fields.length - 1 -
          i) H.empty) := by
  cases hvn with
  | @mk _ ci hd hci nrRev f hnr hfGraph _ =>
    have hci0 : ci = 0 := by simp [hts, hcs] at hci; omega
    subst hci0
    let w := H.pair (H.pair (H.pair (H.natVal 0) (H.natVal 0)) (encodeList H nrRev)) f
    have hPair0 : H.fst (H.fst w) = H.pair (H.natVal 0) (H.natVal 0) := by
      dsimp only [w]; rw [H.fst_pair, H.fst_pair]
    have hEx : ∃ (d ci : Nat) (hd : d < decl.types.length) (hci : ci < decl.types[d].ctors.length),
        H.fst (H.fst w) = H.pair (H.natVal d) (H.natVal ci) := ⟨0, 0, hd, hci, hPair0⟩
    unfold recValidNode; rw [WellFounded.fixF_eq]; dsimp only
    rw [dite_eq_left hEx]
    have hEqBoth : H.pair (H.natVal 0) (H.natVal 0) =
        H.pair (H.natVal (Classical.choose hEx))
          (H.natVal (Classical.choose (Classical.choose_spec hEx))) :=
      hPair0.symm.trans (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec hEx))))
    have hInj := H.pair_inj hEqBoth
    have hChD : Classical.choose hEx = 0 := (H.natVal_inj hInj.1).symm
    have hChC : Classical.choose (Classical.choose_spec hEx) = 0 := (H.natVal_inj hInj.2).symm
    have hrf := (nonRec_fields_noOcc hNR (by rw [hts]; exact List.mem_cons_self)
      (by rw [hcs]; exact List.mem_cons_self)).2
    have hCeq : (decl.types[Classical.choose hEx]'(Classical.choose_spec (Classical.choose_spec
      hEx)).1).ctors[
        Classical.choose (Classical.choose_spec hEx)]'(Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec hEx))).1 = c := by
      have h1 : ∀ (d ci : Nat) (hd' : d < decl.types.length) (hci' : ci <
        decl.types[d].ctors.length),
          d = 0 → ci = 0 → (decl.types[d]'hd').ctors[ci]'hci' = c := by
        rintro _ _ _ _ rfl rfl; simp [hts, hcs]
      exact h1 _ _ _ _ hChD hChC
    have hMI : decl.minorIdxOf (Classical.choose hEx)
        (Classical.choose (Classical.choose_spec hEx)) = 0 := by
      have h1 : ∀ d ci, d = 0 → ci = 0 → decl.minorIdxOf d ci = 0 := by rintro _ _ rfl rfl; rfl
      exact h1 _ _ hChD hChC
    have hrfC : decl.recFieldsOf
        ((decl.types[Classical.choose hEx]'(Classical.choose_spec (Classical.choose_spec
          hEx)).1).ctors[
          Classical.choose (Classical.choose_spec hEx)]'(Classical.choose_spec
          (Classical.choose_spec (Classical.choose_spec hEx))).1) = [] := by
      rw [hCeq]; exact hrf
    have hml : ∀ {α β : Type _} (f : Nat → α → β) (l : List α), l = [] → l.mapIdx f = [] := by
      rintro _ _ _ _ rfl; rfl
    rw [hMI, hml _ _ hrfC, List.append_nil]
    rw [unpackFields_nonRec H M v psRev _ hNR
      (List.getElem_mem (Classical.choose_spec (Classical.choose_spec hEx)).1)
      (List.getElem_mem (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        hEx))).1),
      hCeq]

private theorem evalExpr_mono_rec_agree {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {M : ConstInterp H} {decl : VInductDecl} {us : List Nat} {u_m : Nat}
    (hLen : us.length = decl.uvars) (hLE : decl.largeElim = true)
    {it : VInductType} {c : VInductCtor} (hts : decl.types = [it]) (hcs : it.ctors = [c]) :
    let dm := v2DeclMono decl us
    let M_ind_m := addIndTypesInterp H M dm (indFamilyX H M dm)
    let M_ct_m := addCtorsInterp H M M_ind_m dm
    let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
    let M_ct := addCtorsInterp H M M_ind decl
    let v_m := fun i => ([u_m] : List Nat).getD i 0
    let v_r := fun i => (u_m :: us).getD i 0
    ∀ (e0 : VExpr) (ρ : List H.Val),
      e0.hasConst (fun n => (decl.indNames.contains n || (n == c.name))) = false →
      evalExpr H M_ct_m v_m ρ (dm.shiftRec (e0.instL (us.map v2LevelOfNat))) =
      evalExpr H M_ct v_r ρ (decl.shiftRec e0) := by
  intro dm M_ind_m M_ct_m M_ind M_ct v_m v_r e0 ρ hno
  have hEvS : evalExpr H M_ct_m v_m ρ (dm.shiftRec (e0.instL (us.map v2LevelOfNat))) =
      evalExpr H M_ct_m (fun i => us.getD i 0) ρ e0 := by
    unfold VInductDecl.shiftRec; simp only [dm, v2DeclMono, hLE, ↓reduceIte]
    rw [evalExpr_instL, evalExpr_instL]
    congr 1; funext i; simp only [List.getD, List.getElem?_map]
    cases us[i]? with | none => rfl | some n => exact v2LevelOfNat_eval _ n
  have hEvD : evalExpr H M_ct v_r ρ (decl.shiftRec e0) =
      evalExpr H M_ct (fun i => us.getD i 0) ρ e0 := by
    unfold VInductDecl.shiftRec; simp only [hLE, ↓reduceIte]; rw [evalExpr_instL]
    congr 1; funext i
    simp only [VInductDecl.indLvlsInRec, hLE, ↓reduceIte]
    by_cases hi : i < decl.uvars
    · simp only [List.getD, List.getElem?_map, VLevel.params, List.getElem?_range hi,
        Option.map_some, Option.getD_some, VLevel.shift, VLevel.eval, v_r, List.getElem?_cons_succ]
    · have hNone1 : (VLevel.params decl.uvars)[i]? = none :=
        List.getElem?_eq_none (by rw [VLevel.params_length]; omega)
      have hNone2 : us[i]? = none := List.getElem?_eq_none (by omega)
      simp only [List.getD, List.getElem?_map, hNone1, Option.map_none, Option.getD_none,
        VLevel.eval, hNone2]
  rw [hEvS, hEvD]
  apply evalExpr_hasConst_false H _ hno
  intro nm vs hnm
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnm
  have hNeI : nm ≠ it.name := fun h => by subst h; simp [VInductDecl.indNames, hts] at hnm
  have hNeC : nm ≠ c.name := hnm.2
  let ls := us.map v2LevelOfNat
  let cM : VInductCtor := ⟨c.name, c.fields.map (·.instL ls), c.fieldSorts.map (·.inst ls),
    c.indices.map (·.instL ls)⟩
  let itM : VInductType := ⟨it.name, it.indices.map (·.instL ls), [cM]⟩
  have htsM : dm.types = [itM] := by simp [dm, v2DeclMono, itM, cM, ls, hts, hcs]
  rw [addCtorsInterp_single_miss htsM rfl hNeC, addCtorsInterp_single_miss hts hcs hNeC]
  have hIndM : dm.findIndIdx nm = none := by
    simp [VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, htsM, itM,
      beq_eq_false_iff_ne.mpr hNeI.symm]
  have hIndD : decl.findIndIdx nm = none := by
    simp [VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, hts, beq_eq_false_iff_ne.mpr hNeI.symm]
  dsimp only [M_ind_m, M_ind, addIndTypesInterp]; rw [hIndM, hIndD]

private theorem hasConst_or_of_both {p q : VName → Bool} :
    ∀ (e : VExpr), e.hasConst p = false → e.hasConst q = false →
      e.hasConst (fun n => p n || q n) = false
  | .bvar _, _, _ | .sort _, _, _ => rfl
  | .const _ _, hp, hq => by simp [VExpr.hasConst] at hp hq ⊢; exact ⟨hp, hq⟩
  | .app a b, hp, hq | .lam a b, hp, hq | .forallE a b, hp, hq => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hp hq ⊢
    exact ⟨hasConst_or_of_both a hp.1 hq.1, hasConst_or_of_both b hp.2 hq.2⟩

private theorem evApps_congr {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {M1 M2 : ConstInterp H} {v1 v2 : Nat → Nat} {ρ : List H.Val} :
    ∀ {f1 f2 : VExpr} {as1 as2 : List VExpr},
      evalExpr H M1 v1 ρ f1 = evalExpr H M2 v2 ρ f2 →
      as1.length = as2.length →
      (∀ (i : Nat) (h1 : i < as1.length) (h2 : i < as2.length),
        evalExpr H M1 v1 ρ (as1[i]'h1) = evalExpr H M2 v2 ρ (as2[i]'h2)) →
      evalExpr H M1 v1 ρ (VExpr.apps f1 as1) = evalExpr H M2 v2 ρ (VExpr.apps f2 as2)
  | _, _, [], [], hf, _, _ => hf
  | _, _, _ :: _, [], _, hl, _ => by cases hl
  | _, _, [], _ :: _, _, hl, _ => by cases hl
  | f1, f2, a1 :: r1, a2 :: r2, hf, hl, ha =>
    evApps_congr H (f1 := .app f1 a1) (f2 := .app f2 a2)
      (by simp only [evalExpr, hf]; rw [show evalExpr H M1 v1 ρ a1 = evalExpr H M2 v2 ρ a2
        from ha 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)])
      (Nat.succ.inj hl) (fun i h1 h2 => ha (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))

private theorem evForalls_congr {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {M1 M2 : ConstInterp H} {v1 v2 : Nat → Nat} :
    ∀ {ts1 ts2 : List VExpr} {b1 b2 : VExpr} {ρ : List H.Val},
      ts1.length = ts2.length →
      (∀ (k : Nat) (h1 : k < ts1.length) (h2 : k < ts2.length) (σ : List H.Val),
        evalExpr H M1 v1 σ (ts1[k]'h1) = evalExpr H M2 v2 σ (ts2[k]'h2)) →
      (∀ σ, evalExpr H M1 v1 σ b1 = evalExpr H M2 v2 σ b2) →
      evalExpr H M1 v1 ρ (VExpr.foralls ts1 b1) = evalExpr H M2 v2 ρ (VExpr.foralls ts2 b2)
  | [], [], _, _, ρ, _, _, hb => hb ρ
  | _ :: _, [], _, _, _, hl, _, _ => by cases hl
  | [], _ :: _, _, _, _, hl, _, _ => by cases hl
  | t1 :: r1, t2 :: r2, _, _, ρ, hl, hts', hb => by
    simp only [VExpr.foralls, List.foldr_cons, evalExpr]
    rw [show evalExpr H M1 v1 ρ t1 = evalExpr H M2 v2 ρ t2
      from hts' 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) ρ]
    congr 1; funext x
    exact evForalls_congr H (Nat.succ.inj hl)
      (fun k h1 h2 σ => hts' (k + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2) σ) hb

private theorem bvar_mem_of_bvars : ∀ n off x, x ∈ VExpr.bvars n off → ∃ q, x = .bvar q
  | 0, _, _, h => nomatch h
  | m + 1, off, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨_, rfl⟩
    · exact bvar_mem_of_bvars m off x hx'

private theorem evBvars_eq {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {M1 M2 : ConstInterp H} {v1 v2 : Nat → Nat} {a b : List VExpr} (hab : a = b)
    (hBv : ∀ e ∈ b, ∃ q, e = .bvar q) (ρ : List H.Val)
    (i : Nat) (h1 : i < a.length) (h2 : i < b.length) :
    evalExpr H M1 v1 ρ (a[i]'h1) = evalExpr H M2 v2 ρ (b[i]'h2) := by
  subst hab; obtain ⟨q, hq⟩ := hBv _ (List.getElem_mem h2); rw [hq]; rfl

private theorem mono_rec_motive_minor_eq {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {M : ConstInterp H} {decl : VInductDecl} {us : List Nat} {u_m : Nat}
    {it : VInductType} {c : VInductCtor}
    (hNR : decl.isRec = false) (hLE : decl.largeElim = true) (hlen : us.length = decl.uvars)
    (hts : decl.types = [it]) (hcs : it.ctors = [c]) (hNeIC : it.name ≠ c.name)
    (hNoPInd : ∀ p ∈ decl.params, decl.hasIndOcc p = false)
    (hNoI : ∀ idx ∈ it.indices,
      idx.hasConst (fun n => (decl.indNames.contains n || (n == c.name))) = false)
    (hNoFAll : ∀ f ∈ c.fields,
      f.hasConst (fun n => (decl.indNames.contains n || (n == c.name))) = false)
    (hNoCIdx : ∀ idx ∈ c.indices,
      idx.hasConst (fun n => (decl.indNames.contains n || (n == c.name))) = false) :
    let ls := us.map v2LevelOfNat
    let dm := v2DeclMono decl us
    let cM : VInductCtor := ⟨c.name, c.fields.map (·.instL ls), c.fieldSorts.map (·.inst ls),
      c.indices.map (·.instL ls)⟩
    let itM : VInductType := ⟨it.name, it.indices.map (·.instL ls), [cM]⟩
    let M_ct_m := addCtorsInterp H M (addIndTypesInterp H M dm (indFamilyX H M dm)) dm
    let M_ct := addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl
    let v_m := fun i => ([u_m] : List Nat).getD i 0
    let v_r := fun i => (u_m :: us).getD i 0
    (∀ ρ, evalExpr H M_ct_m v_m ρ (.const it.name dm.indLvlsInRec) =
      evalExpr H M_ct v_r ρ (.const it.name decl.indLvlsInRec)) ∧
    (∀ ρ, evalExpr H M_ct_m v_m ρ (dm.motiveBase itM) =
      evalExpr H M_ct v_r ρ (decl.motiveBase it)) ∧
    (∀ ρ, evalExpr H M_ct_m v_m ρ (dm.minorBase 0 cM) =
      evalExpr H M_ct v_r ρ (decl.minorBase 0 c)) := by
  intro ls dm cM itM M_ct_m M_ct v_m v_r
  have hNRm := v2DeclMono_isRec_false us hNR
  have htsM : dm.types = [itM] := by simp [dm, v2DeclMono, itM, cM, ls, hts, hcs]
  have hMctAgreeInd : M_ct_m.val it.name [] = M_ct.val it.name us := by
    rw [addCtorsInterp_single_miss htsM rfl hNeIC, addCtorsInterp_single_miss hts hcs hNeIC]
    exact v2DeclMono_addIndTypesInterp_eq H M us hNR hts
  have hMctAgreeCtor : M_ct_m.val c.name [] = M_ct.val c.name us :=
    v2DeclMono_addCtorsInterp_eq H M us hNR hts hcs hNoPInd
  have hIndLvlsEv : decl.indLvlsInRec.map (VLevel.eval v_r) = us := by
    apply List.ext_getElem
    · simp [VInductDecl.indLvlsInRec, hLE, VLevel.params_length, hlen]
    · intro i _ hi2
      simp only [VInductDecl.indLvlsInRec, hLE, ↓reduceIte, List.getElem_map, VLevel.params,
        List.getElem_range, VLevel.shift, VLevel.eval, v_r, List.getD, List.getElem?_cons_succ,
        List.getElem?_eq_getElem hi2, Option.getD_some]
  have hIndLvlsEvM : dm.indLvlsInRec.map (VLevel.eval v_m) = [] := by
    simp [VInductDecl.indLvlsInRec, dm, v2DeclMono, hLE, VLevel.params]
  have hEvConstI : ∀ ρ, evalExpr H M_ct_m v_m ρ (.const it.name dm.indLvlsInRec) =
      evalExpr H M_ct v_r ρ (.const it.name decl.indLvlsInRec) := fun ρ => by
    simp only [evalExpr, hIndLvlsEvM, hIndLvlsEv]; exact hMctAgreeInd
  have hEvConstC : ∀ ρ, evalExpr H M_ct_m v_m ρ (.const c.name dm.indLvlsInRec) =
      evalExpr H M_ct v_r ρ (.const c.name decl.indLvlsInRec) := fun ρ => by
    simp only [evalExpr, hIndLvlsEvM, hIndLvlsEv]; exact hMctAgreeCtor
  have hEvS := evalExpr_mono_rec_agree H (M := M) (u_m := u_m) hlen hLE hts hcs
  have hEvLift : ∀ (n k : Nat) (e0 : VExpr) (ρ : List H.Val),
      e0.hasConst (fun n => (decl.indNames.contains n || (n == c.name))) = false →
      evalExpr H M_ct_m v_m ρ ((dm.shiftRec (e0.instL ls)).liftN n k) =
      evalExpr H M_ct v_r ρ ((decl.shiftRec e0).liftN n k) := by
    intro n k e0 ρ hno
    have h1 : (dm.shiftRec (e0.instL ls)).liftN n k = dm.shiftRec ((e0.liftN n k).instL ls) := by
      simp [VInductDecl.shiftRec, dm, v2DeclMono, hLE, VExpr.instL_liftN]
    have h2 : (decl.shiftRec e0).liftN n k = decl.shiftRec (e0.liftN n k) := by
      simp [VInductDecl.shiftRec, hLE, VExpr.instL_liftN]
    rw [h1, h2]; exact hEvS (e0.liftN n k) ρ (by rw [hasConst_liftN]; exact hno)
  refine ⟨hEvConstI, fun ρ => ?_, fun ρ => ?_⟩
  · unfold VInductDecl.motiveBase
    apply evForalls_congr H (by simp [itM])
    · intro k _ h2 σ; have hk : k < it.indices.length := by simpa using h2
      simp only [itM, List.getElem_map]; exact hEvS _ σ (hNoI _ (List.getElem_mem hk))
    · intro σ
      have hElEq : dm.elimLevel.eval v_m = decl.elimLevel.eval v_r := by
        simp [VInductDecl.elimLevel, dm, v2DeclMono, hLE, VLevel.eval, v_m, v_r]
      have hNumEq : dm.numParams = decl.numParams := by simp [dm, v2DeclMono, VInductDecl.numParams]
      have hLenI : (itM.indices.map dm.shiftRec).length = (it.indices.map decl.shiftRec).length :=
        by
        simp [itM]
      have hBlist : VExpr.bvars dm.numParams (itM.indices.map dm.shiftRec).length ++
          VExpr.bvars (itM.indices.map dm.shiftRec).length 0 =
          VExpr.bvars decl.numParams (it.indices.map decl.shiftRec).length ++
          VExpr.bvars (it.indices.map decl.shiftRec).length 0 := by rw [hNumEq, hLenI]
      have hMaj := evApps_congr H (hEvConstI σ) (congrArg List.length hBlist)
        (evBvars_eq H hBlist (fun e he => by
          rcases List.mem_append.mp he with h | h <;> exact bvar_mem_of_bvars _ _ e h) σ)
      simp only [evalExpr, itM]; rw [hMaj, hElEq]
  · unfold VInductDecl.minorBase
    have hrfM := (nonRec_fields_noOcc hNRm (by rw [htsM]; exact List.mem_cons_self)
      List.mem_cons_self).2
    have hrfD := (nonRec_fields_noOcc hNR (by rw [hts]; exact List.mem_cons_self)
      (by rw [hcs]; exact List.mem_cons_self)).2
    have hml : ∀ {α β : Type _} (f : Nat → α → β) (l : List α), l = [] → l.mapIdx f = [] := by
      rintro _ _ _ _ rfl; rfl
    have hR1 : (dm.recFieldsOf cM).length = 0 := by rw [hrfM]; rfl
    have hR2 : (decl.recFieldsOf c).length = 0 := by rw [hrfD]; rfl
    dsimp only; rw [hml _ _ hrfM, hml _ _ hrfD, hR1, hR2, List.append_nil, List.append_nil]
    apply evForalls_congr H (by simp [cM])
    · intro k _ h2 σ; have hk : k < c.fields.length := by simpa using h2
      have hT1 : dm.types.length = 1 := by simp [htsM]
      have hT2 : decl.types.length = 1 := by simp [hts]
      simp only [List.getElem_mapIdx, hT1, hT2]
      have hF1 : cM.fields[k]'(by simpa [cM] using hk) = (c.fields[k]'hk).instL ls := by simp [cM]
      rw [hF1]; exact hEvLift 1 k _ σ (hNoFAll _ (List.getElem_mem hk))
    · intro σ
      have hT1 : dm.types.length = 1 := by simp [htsM]
      have hT2 : decl.types.length = 1 := by simp [hts]
      have hFL : cM.fields.length = c.fields.length := by simp [cM]
      apply evApps_congr H (by rw [hT1, hT2, hFL]; rfl) (by simp [cM])
      intro i _ h2
      by_cases hlt : i < c.indices.length
      · rw [List.getElem_append_left (by simp [cM]; omega),
          List.getElem_append_left (by simp; omega)]
        simp only [List.getElem_map, VExpr.liftN_zero, hT1, hT2, hFL]
        have hI1 : cM.indices[i]'(by simpa [cM] using hlt) = (c.indices[i]'hlt).instL ls := by
          simp [cM]
        rw [hI1]; exact hEvLift 1 c.fields.length _ σ (hNoCIdx _ (List.getElem_mem hlt))
      · rw [List.getElem_append_right (by simp [cM]; omega),
          List.getElem_append_right (by simp; omega)]
        have hIL : cM.indices.length = c.indices.length := by simp [cM]
        have heq : i - c.indices.length = 0 := by simp at h2; omega
        simp only [hIL, List.length_map, heq, List.getElem_cons_zero]
        have hBlist : VExpr.bvars dm.numParams (0 + cM.fields.length + dm.types.length) ++
            VExpr.bvars cM.fields.length 0 =
            VExpr.bvars decl.numParams (0 + c.fields.length + decl.types.length) ++
            VExpr.bvars c.fields.length 0 := by
          simp [dm, v2DeclMono, cM, VInductDecl.numParams]
        exact evApps_congr H (hEvConstC σ) (congrArg List.length hBlist)
          (evBvars_eq H hBlist (fun e he => by
            rcases List.mem_append.mp he with h | h <;> exact bvar_mem_of_bvars _ _ e h) σ)

private theorem mono_rec_body_eq {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat} {u_m : Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hwfbSem : v2InductWFBSem InBound bud env decl okInd)
    (hNR : v2NonRecEnvTyped InBound bud env decl okInd)
    (hLE : decl.largeElim = true) (hNo : ¬ decl.CanLargeElim)
    (hlen : us.length = decl.uvars) (hok : okInd us)
    {it : VInductType} {c : VInductCtor} (hts : decl.types = [it]) (hcs : it.ctors = [c])
    (hNoP : ∀ p ∈ decl.params,
      p.hasConst (fun n => (decl.indNames.contains n || (n == c.name))) = false)
    {xs : List H.Val}
    (hxsLen : xs.length = (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
      (it.indices.mapIdx fun j idx =>
        (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j) ++
      [VExpr.apps (.const it.name decl.indLvlsInRec)
        (VExpr.bvars decl.numParams (it.indices.length + decl.types.length +
          decl.allCtors.length) ++
          VExpr.bvars it.indices.length 0)]).length)
    (hxsMem : TeleMem H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => (u_m :: us).getD i 0) []
      (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
        (it.indices.mapIdx fun j idx =>
          (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j) ++
        [VExpr.apps (.const it.name decl.indLvlsInRec)
          (VExpr.bvars decl.numParams (it.indices.length + decl.types.length +
            decl.allCtors.length) ++ VExpr.bvars it.indices.length 0)]) xs) :
    let ls := us.map v2LevelOfNat
    let dm := v2DeclMono decl us
    let cM : VInductCtor := ⟨c.name, c.fields.map (·.instL ls), c.fieldSorts.map (·.inst ls),
      c.indices.map (·.instL ls)⟩
    let itM : VInductType := ⟨it.name, it.indices.map (·.instL ls), [cM]⟩
    let psRevM :=
      (xs.reverse ++ []).drop (1 + itM.indices.length + dm.allCtors.length + dm.types.length)
    let psRevD :=
      (xs.reverse ++ []).drop (1 + it.indices.length + decl.allCtors.length + decl.types.length)
    let vM := fun i => (usIndOfRec dm [u_m]).getD i 0
    let vD := fun i => (usIndOfRec decl (u_m :: us)).getD i 0
    let psCanM := canonTele H M vM [] dm.params psRevM.reverse
    let isCanM :=
      canonTele H M vM psRevM itM.indices (((xs.reverse ++
      []).drop 1).take itM.indices.length).reverse
    let mnsM := (((xs.reverse ++ []).drop (1 + itM.indices.length)).take dm.allCtors.length).reverse
    let psCanD := canonTele H M vD [] decl.params psRevD.reverse
    let isCanD :=
      canonTele H M vD psRevD it.indices (((xs.reverse ++
      []).drop 1).take it.indices.length).reverse
    let mnsD :=
      (((xs.reverse ++ []).drop (1 + it.indices.length)).take decl.allCtors.length).reverse
    (if dm.level.eval vM = 0 then
      if dm.largeElim then
        @dite _ (Nonempty (PropNode H M dm vM psCanM.reverse 0 isCanM)) (Classical.propDecidable _)
          (fun h =>
            recPropNode H M dm vM psCanM.reverse mnsM (Classical.choice h)) (fun _ => H.empty)
      else H.empty
    else
      @dite _ (ValidNode H M dm vM psCanM.reverse ((xs.reverse ++ []).getD 0 H.empty) 0 isCanM)
        (Classical.propDecidable _)
        (fun h =>
          recValidNode H M dm vM psCanM.reverse mnsM ((xs.reverse ++ []).getD 0 H.empty) h.acc)
        (fun _ => H.empty)) =
    (if decl.level.eval vD = 0 then
      if decl.largeElim then
        @dite _ (Nonempty (PropNode H M decl vD psCanD.reverse 0 isCanD)) (Classical.propDecidable
          _)
          (fun h =>
            recPropNode H M decl vD psCanD.reverse mnsD (Classical.choice h)) (fun _ => H.empty)
      else H.empty
    else
      @dite _ (ValidNode H M decl vD psCanD.reverse ((xs.reverse ++ []).getD 0 H.empty) 0 isCanD)
        (Classical.propDecidable _)
        (fun h =>
          recValidNode H M decl vD psCanD.reverse mnsD ((xs.reverse ++ []).getD 0 H.empty) h.acc)
        (fun _ => H.empty)) := by
  intro ls dm cM itM _ _ _ _ _ _ _ _ _ _
  have hNRm := v2DeclMono_isRec_false us hNR.1
  have htsM : dm.types = [itM] := by simp [dm, v2DeclMono, itM, cM, ls, hts, hcs]
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  let M_ct := addCtorsInterp H M M_ind decl
  let v_r := fun i => (u_m :: us).getD i 0
  let v_ind := fun i => us.getD i 0
  have hUsM : usIndOfRec dm [u_m] = [] := by simp [usIndOfRec, dm, v2DeclMono, hLE]
  have hUsD : usIndOfRec decl (u_m :: us) = us := by simp [usIndOfRec, hLE]
  have hEv0 : (fun i : Nat => ([] : List Nat).getD i 0) = fun _ => 0 := by funext _; rfl
  have hDropEq : 1 + itM.indices.length + dm.allCtors.length + dm.types.length =
      1 + it.indices.length + decl.allCtors.length + decl.types.length := by
    simp [htsM, itM, hts, hcs, VInductDecl.allCtors, VInductDecl.allCtors.go]
  have hPsCan : canonTele H M (fun i => (usIndOfRec dm [u_m]).getD i 0) [] dm.params
        ((xs.reverse ++ []).drop (1 + itM.indices.length + dm.allCtors.length +
          dm.types.length)).reverse =
      canonTele H M v_ind [] decl.params
        ((xs.reverse ++ []).drop (1 + it.indices.length + decl.allCtors.length +
          decl.types.length)).reverse := by
    rw [hUsM, hEv0, hDropEq]; exact canonTele_instL_ofNat H M us (fun _ => 0) [] decl.params _
  have hIdxsCan : canonTele H M (fun i => (usIndOfRec dm [u_m]).getD i 0)
        ((xs.reverse ++ []).drop (1 + itM.indices.length + dm.allCtors.length +
          dm.types.length)) itM.indices
        (((xs.reverse ++ []).drop 1).take itM.indices.length).reverse =
      canonTele H M v_ind
        ((xs.reverse ++ []).drop (1 + it.indices.length + decl.allCtors.length +
          decl.types.length)) it.indices
        (((xs.reverse ++ []).drop 1).take it.indices.length).reverse := by
    rw [hUsM, hEv0, hDropEq]; simp only [itM, List.length_map]
    exact canonTele_instL_ofNat H M us (fun _ => 0) _ it.indices _
  have hMnsEq : (((xs.reverse ++ []).drop (1 + itM.indices.length)).take
        dm.allCtors.length).reverse =
      (((xs.reverse ++ []).drop (1 + it.indices.length)).take decl.allCtors.length).reverse := by
    simp [htsM, itM, hts, hcs, VInductDecl.allCtors, VInductDecl.allCtors.go]
  have hBodyEq : ∀ (psC isC mns' : List H.Val) (us1 us2 : List Nat),
      psC = canonTele H M v_ind [] decl.params
        ((xs.reverse ++ []).drop (1 + it.indices.length + decl.allCtors.length +
          decl.types.length)).reverse →
      isC = canonTele H M v_ind
        ((xs.reverse ++ []).drop (1 + it.indices.length + decl.allCtors.length +
          decl.types.length)) it.indices
        (((xs.reverse ++ []).drop 1).take it.indices.length).reverse →
      mns' = (((xs.reverse ++ []).drop (1 + it.indices.length)).take
        decl.allCtors.length).reverse →
      us1 = [] → us = us2 →
      (if dm.level.eval (fun i => us1.getD i 0) = 0 then
        if dm.largeElim then
          @dite _ (Nonempty (PropNode H M dm (fun i => us1.getD i 0) psC.reverse 0 isC))
            (Classical.propDecidable _)
            (fun h => recPropNode H M dm (fun i => us1.getD i 0) psC.reverse mns'
              (Classical.choice h)) (fun _ => H.empty)
        else H.empty
      else
        @dite _ (ValidNode H M dm (fun i => us1.getD i 0) psC.reverse
            ((xs.reverse ++ []).getD 0 H.empty) 0 isC) (Classical.propDecidable _)
          (fun h => recValidNode H M dm (fun i => us1.getD i 0) psC.reverse mns'
            ((xs.reverse ++ []).getD 0 H.empty) h.acc) (fun _ => H.empty)) =
      (if decl.level.eval (fun i => us2.getD i 0) = 0 then
        if decl.largeElim then
          @dite _ (Nonempty (PropNode H M decl (fun i => us2.getD i 0)
            (canonTele H M (fun i => us2.getD i 0) [] decl.params
              ((xs.reverse ++ []).drop (1 + it.indices.length + decl.allCtors.length +
                decl.types.length)).reverse).reverse 0
            (canonTele H M (fun i => us2.getD i 0)
              ((xs.reverse ++ []).drop (1 + it.indices.length + decl.allCtors.length +
                decl.types.length)) it.indices
              (((xs.reverse ++ []).drop 1).take it.indices.length).reverse)))
            (Classical.propDecidable _)
            (fun h => recPropNode H M decl (fun i => us2.getD i 0)
              (canonTele H M (fun i => us2.getD i 0) [] decl.params
                ((xs.reverse ++ []).drop (1 + it.indices.length + decl.allCtors.length +
                  decl.types.length)).reverse).reverse
              (((xs.reverse ++ []).drop (1 + it.indices.length)).take
                decl.allCtors.length).reverse (Classical.choice h)) (fun _ => H.empty)
        else H.empty
      else
        @dite _ (ValidNode H M decl (fun i => us2.getD i 0)
            (canonTele H M (fun i => us2.getD i 0) [] decl.params
              ((xs.reverse ++ []).drop (1 + it.indices.length + decl.allCtors.length +
                decl.types.length)).reverse).reverse
            ((xs.reverse ++ []).getD 0 H.empty) 0
            (canonTele H M (fun i => us2.getD i 0)
              ((xs.reverse ++ []).drop (1 + it.indices.length + decl.allCtors.length +
                decl.types.length)) it.indices
              (((xs.reverse ++ []).drop 1).take it.indices.length).reverse))
          (Classical.propDecidable _)
          (fun h => recValidNode H M decl (fun i => us2.getD i 0)
            (canonTele H M (fun i => us2.getD i 0) [] decl.params
              ((xs.reverse ++ []).drop (1 + it.indices.length + decl.allCtors.length +
                decl.types.length)).reverse).reverse
            (((xs.reverse ++ []).drop (1 + it.indices.length)).take
              decl.allCtors.length).reverse ((xs.reverse ++ []).getD 0 H.empty) h.acc)
          (fun _ => H.empty)) := by
    rintro _ _ _ _ _ rfl rfl rfl rfl rfl
    rw [hEv0, show dm.level.eval (fun _ => 0) = decl.level.eval v_ind from
      v2Level_inst_ofNat_eval us (fun _ => 0) decl.level]
    split
    · rename_i hlev0
      simp only [dm, v2DeclMono, hLE, ↓reduceIte]
      let psRev := (xs.reverse ++ []).drop
        (1 + it.indices.length + decl.allCtors.length + decl.types.length)
      let psCanon := canonTele H M v_ind [] decl.params psRev.reverse
      let idxsCanon := canonTele H M v_ind psRev it.indices
        (((xs.reverse ++ []).drop 1).take it.indices.length).reverse
      let mns :=
        (((xs.reverse ++ []).drop (1 + it.indices.length)).take decl.allCtors.length).reverse
      change @dite _ (Nonempty (PropNode H M dm (fun _ => 0) psCanon.reverse 0 idxsCanon))
          (Classical.propDecidable _)
          (fun h => recPropNode H M dm (fun _ => 0) psCanon.reverse mns (Classical.choice h))
          (fun _ => H.empty) =
        @dite _ (Nonempty (PropNode H M decl v_ind psCanon.reverse 0 idxsCanon))
          (Classical.propDecidable _)
          (fun h => recPropNode H M decl v_ind psCanon.reverse mns (Classical.choice h))
          (fun _ => H.empty)
      have hIff : Nonempty (PropNode H M dm (fun _ => 0) psCanon.reverse 0 idxsCanon) ↔
          Nonempty (PropNode H M decl v_ind psCanon.reverse 0 idxsCanon) :=
        propNode_nonempty_mono_iff H M us psCanon.reverse hNR.1 0 idxsCanon
      by_cases hne : Nonempty (PropNode H M decl v_ind psCanon.reverse 0 idxsCanon)
      · rw [dite_eq_left (hIff.mpr hne), dite_eq_left hne]
        have hPsMem : TeleMem H M v_ind [] decl.params psRev.reverse := by
          have hRest : 1 + it.indices.length + decl.allCtors.length + decl.types.length =
              xs.length - decl.params.length := by
            simp only [List.length_append, List.length_map, List.length_mapIdx,
              List.length_singleton, VInductDecl.motiveTele, VInductDecl.minorTele] at hxsLen
            omega
          have hTake : psRev.reverse = xs.take decl.params.length := by
            have hleP : decl.params.length ≤ xs.length := by
              simp only [List.length_append, List.length_map, List.length_mapIdx,
                List.length_singleton, VInductDecl.motiveTele, VInductDecl.minorTele] at hxsLen
              omega
            simp only [psRev, List.append_nil, hRest, List.drop_reverse, List.reverse_reverse,
              Nat.sub_sub_self hleP]
          rw [hTake]
          have hPsplit : ∀ {t1 t2 : List VExpr} {ρ ys : List H.Val},
              TeleMem H M_ct v_r ρ (t1 ++ t2) ys → TeleMem H M_ct v_r ρ t1 (ys.take t1.length) := by
            intro t1 t2 ρ ys hm; induction t1 generalizing ρ ys with
            | nil => exact .nil
            | cons A r ih => cases hm with | cons hx htl => exact .cons hx (ih htl)
          have hPm1 : TeleMem H M_ct v_r [] (decl.params.map decl.shiftRec)
              (xs.take decl.params.length) := by
            have h1 := hPsplit (t1 := decl.params.map decl.shiftRec)
              (t2 := decl.motiveTele ++ decl.minorTele ++
                (it.indices.mapIdx fun j idx =>
                  (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j) ++
                [VExpr.apps (.const it.name decl.indLvlsInRec)
                  (VExpr.bvars decl.numParams (it.indices.length + decl.types.length +
                    decl.allCtors.length) ++ VExpr.bvars it.indices.length 0)])
              (by simpa [List.append_assoc, M_ct, M_ind, v_r] using hxsMem)
            simpa only [List.length_map] using h1
          have hConv : ∀ {ts : List VExpr} {ρ ys : List H.Val},
              (∀ t ∈ ts,
                t.hasConst (fun n => (decl.indNames.contains n || (n == c.name))) = false) →
              TeleMem H M_ct v_r ρ (ts.map decl.shiftRec) ys → TeleMem H M v_ind ρ ts ys := by
            intro ts; induction ts with
            | nil => intro _ _ _ h; cases h; exact .nil
            | cons A r ih =>
              intro ρ ys hno h; cases h with
              | cons hx htl =>
                have hAeq : evalExpr H M_ct v_r ρ (decl.shiftRec A) = evalExpr H M v_ind ρ A := by
                  unfold VInductDecl.shiftRec; simp only [hLE, ↓reduceIte]; rw [evalExpr_instL]
                  have hfn : (fun i => (decl.indLvlsInRec.getD i .zero).eval v_r) = v_ind := by
                    funext i; simp only [VInductDecl.indLvlsInRec, hLE, ↓reduceIte]
                    by_cases hi : i < decl.uvars
                    · simp only [List.getD, List.getElem?_map, VLevel.params,
                        List.getElem?_range hi, Option.map_some, Option.getD_some, VLevel.shift,
                        VLevel.eval, v_r, v_ind, List.getElem?_cons_succ]
                    · have hNone1 : (VLevel.params decl.uvars)[i]? = none :=
                        List.getElem?_eq_none (by rw [VLevel.params_length]; omega)
                      have hNone2 : us[i]? = none := List.getElem?_eq_none (by omega)
                      simp only [List.getD, List.getElem?_map, hNone1, Option.map_none,
                        Option.getD_none, VLevel.eval, v_ind, hNone2]
                  rw [hfn]
                  apply evalExpr_hasConst_false H _ (hno A List.mem_cons_self)
                  intro nm ws hnm
                  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnm
                  have hNeI : nm ≠ it.name := fun h => by
                    subst h; simp [VInductDecl.indNames, hts] at hnm
                  rw [addCtorsInterp_single_miss hts hcs hnm.2]
                  have hID : decl.findIndIdx nm = none := by
                    simp [VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, hts,
                      beq_eq_false_iff_ne.mpr hNeI.symm]
                  dsimp only [M_ind, addIndTypesInterp]; rw [hID]
                exact .cons (hAeq ▸ hx) (ih (fun t ht => hno t (List.mem_cons_of_mem _ ht)) htl)
          exact hConv hNoP hPm1
        have hPwfB := (hwfbSem.2 us hlen hok).2.1
        have hPsSound := hPwfB.sound hcl hM
        have hMemToRel : ∀ {Γ tele : List VExpr} {ρ xs : List H.Val},
            VTelescopeWFB InBound bud env decl.uvars v_ind Γ tele →
            Spec.Model.CtxRel H M v_ind Γ ρ ρ → TeleMem H M v_ind ρ tele xs →
            TeleRel H M v_ind ρ ρ tele xs xs := by
          intro Γ tele ρ xs htw hΓ hm; induction htw generalizing ρ xs with
          | nil => cases hm; exact .nil
          | @cons _ A u _ hBu hA _ ih =>
            cases hm with
            | cons hx htl =>
              have hAS : H.IsSetoid (evalExpr H M v_ind ρ A) := by
                have h1 := (hA.sound hcl hM hΓ).2.2
                rw [evalExpr_sort_inBound H M v_ind ρ u hBu, H.sEq_USetoid] at h1
                exact H.isSetoid_of_mem_USetoid h1.1
              exact .cons rfl hAS (hAS.sEq_refl hx)
                (ih (.cons hΓ rfl hAS (hAS.sEq_refl hx)) htl)
        have hPsRel := hMemToRel hPwfB .nil hPsMem
        have hPsToCan :=
          teleRel_canonTele (fun i hi ys1 ys2 hys => (hPsSound i hi .nil hys).1) hPsRel
        have hPsCanRel : TeleRel H M v_ind [] [] decl.params psCanon psCanon :=
          hPsToCan.symm.refl_left
        have hPsCanIdemp : psCanon = canonTele H M v_ind [] decl.params psCanon :=
          canonTele_eq_of_teleRel hPsToCan
        let pn_m := Classical.choice (hIff.mpr hne)
        let pn_d := Classical.choice hne
        obtain ⟨ciM, hdM, hciM, nrM, hnrM, hIdxsM⟩ := pn_m.inv
        have hciM0 : ciM = 0 := by simp [dm, v2DeclMono, hts, hcs] at hciM; omega
        subst hciM0
        have hnrM' : ValidNR H M decl v_ind psCanon.reverse c nrM :=
          (validNR_mono_iff H M us psCanon.reverse c nrM).mp (by
            simpa [dm, v2DeclMono, hts, hcs] using hnrM)
        have hIdxsM' : canonTele H M v_ind psCanon.reverse it.indices
            (c.indices.map (evalExpr H M v_ind (nrM ++ psCanon.reverse))) = idxsCanon := by
          rw [hIdxsM]
          have hT0 : dm.types[0]'hdM = itM := by simp [htsM]
          simp only [hT0, itM, List.getElem_cons_zero, cM, List.map_map]
          rw [canonTele_instL_ofNat]; congr 1
          apply List.map_congr_left; intro e _; exact (v2EvalExpr_instL_ofNat H M us _ e _).symm
        have hwfbM := v2DeclMono_inductWFB hwfbSem hNR hLE hNo hlen hok
        have hSubM : ∀ (p1 p2 : PropNode H M dm (fun _ => 0) psCanon.reverse 0 idxsCanon),
          p1 = p2 := by
          have hPsCanRelM : TeleRel H M (fun _ => 0) [] [] dm.params psCanon psCanon := by
            have hT : ∀ {ts : List VExpr} {ρ1 ρ2 xs1 xs2 : List H.Val},
                TeleRel H M v_ind ρ1 ρ2 ts xs1 xs2 →
                TeleRel H M (fun _ => 0) ρ1 ρ2 (ts.map (·.instL ls)) xs1 xs2 := by
              intro ts ρ1 ρ2 xs1 xs2 h; induction h with
              | nil => exact .nil
              | cons hA hS hx _ ih =>
                exact .cons (by rw [v2EvalExpr_instL_ofNat, v2EvalExpr_instL_ofNat]; exact hA)
                  (by rw [v2EvalExpr_instL_ofNat]; exact hS)
                  (by rw [v2EvalExpr_instL_ofNat]; exact hx) ih
            exact hT hPsCanRel
          have hPsCanIdempM : psCanon = canonTele H M (fun _ => 0) [] dm.params psCanon := by
            show psCanon = canonTele H M (fun _ => 0) [] (decl.params.map (·.instL ls)) psCanon
            rw [canonTele_instL_ofNat]; exact hPsCanIdemp
          have hEv0' : (fun i : Nat => ([] : List Nat).getD i 0) = fun _ => 0 := by funext _; rfl
          have hLevM0 : dm.level.eval (fun i => ([] : List Nat).getD i 0) = 0 := by
            rw [hEv0', show dm.level = decl.level.inst ls from rfl, v2Level_inst_ofNat_eval]
            exact hlev0
          have h1 := propNode_subsingleton_of_inductWFB (d := 0) (idxs := idxsCanon) hcl huses hM
            hwfbM rfl rfl hLevM0 hLE (by rw [hEv0']; exact hPsCanRelM)
            (by rw [hEv0']; exact hPsCanIdempM)
          simpa [hEv0'] using h1
        have hSubD : ∀ (p1 p2 : PropNode H M decl v_ind psCanon.reverse 0 idxsCanon), p1 = p2 :=
          propNode_subsingleton_of_canLargeElimSem hcl huses hM hwfbSem hlen hok hlev0 hLE
            hPsCanRel hPsCanIdemp
        have hL := recPropNode_nonRec_eval (mns := mns) H M hNRm htsM rfl pn_m
          (by simpa [dm, v2DeclMono, itM, cM, hts, hcs] using hnrM) hSubM
          (by simpa [dm, v2DeclMono, itM, cM, hts, hcs] using hIdxsM.symm)
        have hR := recPropNode_nonRec_eval (mns := mns) H M hNR.1 hts hcs pn_d hnrM' hSubD hIdxsM'
        rw [hL, hR]; simp only [cM, List.length_map]
      · rw [dite_eq_right (fun h => hne (hIff.mp h)), dite_eq_right hne]
    · rename_i hlevPos
      let major := (xs.reverse ++ []).getD 0 H.empty
      let psRev := (xs.reverse ++ []).drop
        (1 + it.indices.length + decl.allCtors.length + decl.types.length)
      let psCanon := canonTele H M v_ind [] decl.params psRev.reverse
      let idxsCanon := canonTele H M v_ind psRev it.indices
        (((xs.reverse ++ []).drop 1).take it.indices.length).reverse
      let mns :=
        (((xs.reverse ++ []).drop (1 + it.indices.length)).take decl.allCtors.length).reverse
      have hVIff := validNode_mono_iff H M us psCanon.reverse hNR.1 major 0 idxsCanon
      by_cases hvn : ValidNode H M decl v_ind psCanon.reverse major 0 idxsCanon
      · rw [dite_eq_left (hVIff.mpr hvn), dite_eq_left hvn]
        have hL := recValidNode_nonRec_eval (mns := mns) H M hNRm htsM rfl (hVIff.mpr hvn)
        have hR := recValidNode_nonRec_eval (mns := mns) H M hNR.1 hts hcs hvn
        rw [hL, hR]; simp only [cM, List.length_map]
      · rw [dite_eq_right (fun h => hvn (hVIff.mp h)), dite_eq_right hvn]
  exact hBodyEq _ _ _ _ _ hPsCan hIdxsCan hMnsEq hUsM hUsD.symm

/-- **Exact Recursor Equality Between `v2DeclMono decl us` at `[u_m]` and `decl` at `u_m :: us`**:
uses `propNode_subsingleton_of_canLargeElimSem` on the `Prop` branch and leaf `recValidNode` on
the `Type` branch! -/
theorem v2DeclMono_addInductInterp_rec_eq {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : Spec.VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat} {u_m : Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hwfbSem : v2InductWFBSem InBound bud env decl okInd)
    (hNR : v2NonRecEnvTyped InBound bud env decl okInd)
    (hLE : decl.largeElim = true) (hNo : ¬ decl.CanLargeElim)
    (hlen : us.length = decl.uvars) (hok : okInd us)
    {it : VInductType} {c : VInductCtor} (hts : decl.types = [it]) (hcs : it.ctors = [c]) :
    let dm := v2DeclMono decl us
    (addInductInterp H M dm).val it.name.mkRec [u_m] =
    (addInductInterp H M decl).val it.name.mkRec (u_m :: us) := by
  intro dm
  let ls := us.map v2LevelOfNat
  let M_ind_m := addIndTypesInterp H M dm (indFamilyX H M dm)
  let M_ct_m := addCtorsInterp H M M_ind_m dm
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  let M_ct := addCtorsInterp H M M_ind decl
  let v_m := fun i => ([u_m] : List Nat).getD i 0
  let v_r := fun i => (u_m :: us).getD i 0
  have hNoP : ∀ p ∈ decl.params, p.hasConst (fun n => (env.constants n).isNone) = false :=
    vTelescopeWF_usesOnlyDeclared huses (fun _ h => False.elim (List.not_mem_nil h))
      hwfbSem.1.2.2.2.2.1
  have hNoI : ∀ idx ∈ it.indices, idx.hasConst (fun n => (env.constants n).isNone) = false :=
    vTelescopeWF_usesOnlyDeclared huses (fun T hT => hNoP T (List.mem_reverse.mp hT))
      (hwfbSem.1.2.2.2.2.2.1 it (by rw [hts]; exact List.mem_cons_self))
  have hNoC : ∀ f ∈ c.fields, decl.hasIndOcc f = false :=
    (nonRec_fields_noOcc hNR.1 (by rw [hts]; exact List.mem_cons_self)
      (by rw [hcs]; exact List.mem_cons_self)).1
  have hFreshNotIn : ∀ (e : VExpr), e.hasConst (fun n => (env.constants n).isNone) = false →
      e.hasConst (fun n => (decl.indNames.contains n || (n == c.name))) = false := fun e he =>
    hasConst_mono (fun n hn => by
      simp only [Bool.or_eq_true, beq_iff_eq] at hn
      have hmem : n ∈ decl.allDeclaredNames := by
        simp only [VInductDecl.allDeclaredNames, List.mem_append]
        rcases hn with h1 | rfl
        · exact Or.inl (Or.inl (List.contains_iff_mem.mp h1))
        · exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨it, by rw [hts]; exact List.mem_cons_self,
            by rw [hcs]; exact List.mem_cons_self⟩))
      rw [hwfbSem.1.2.2.2.1 n hmem]; rfl) he
  have hNoPInd : ∀ p ∈ decl.params, decl.hasIndOcc p = false := fun p hp => by
    unfold VInductDecl.hasIndOcc
    exact hasConst_mono (fun n hn => (Bool.or_eq_true _ _).mpr (Or.inl hn))
      (hFreshNotIn p (hNoP p hp))
  have hNeIC : it.name ≠ c.name := by
    have hnd := hwfbSem.1.2.2.1
    simp only [VInductDecl.allDeclaredNames, hts, hcs, List.map_cons,
      List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, List.nodup_cons, List.mem_cons, not_or] at hnd
    exact hnd.1.1
  have hNeCInd : ((decl.addIndTypes env).constants c.name).isNone = true := by
    have hFrC : env.constants c.name = none := hwfbSem.1.2.2.2.1 c.name (by
      simp [VInductDecl.allDeclaredNames, hts, hcs])
    simp [VInductDecl.addIndTypes, hts, Spec.VEnv.addConstRaw, hNeIC.symm, hFrC]
  have hWfS := (v2InductWFBSem_to_small_inductWFB hwfbSem hNo).2.wf
  have hds0 : 0 < ({ decl with largeElim := false } : VInductDecl).types.length := by simp [hts]
  have hcs0 : 0 < ({ decl with largeElim := false } : VInductDecl).types[0].ctors.length := by
    simp [hts, hcs]
  have hIndOnly := decl_ctorFields_levelWF_and_indOnly huses hWfS hds0 hcs0
  have hNoFAll : ∀ f ∈ c.fields,
      f.hasConst (fun n => (decl.indNames.contains n || (n == c.name))) = false := fun f hf =>
    hasConst_or_of_both f (hNoC f hf)
      (hasConst_mono (fun n hn => by rw [beq_iff_eq.mp hn]; exact hNeCInd)
        (hIndOnly.1 f (by simpa [hts, hcs] using hf)).2)
  have hNoCIdx : ∀ idx ∈ c.indices,
      idx.hasConst (fun n => (decl.indNames.contains n || (n == c.name))) = false := fun idx hidx =>
    hasConst_or_of_both idx
      ((hwfbSem.1.2.2.2.2.2.2.1 it (by rw [hts]; exact List.mem_cons_self) c
        (by rw [hcs]; exact List.mem_cons_self)).2.1 idx hidx)
      (hasConst_mono (fun n hn => by rw [beq_iff_eq.mp hn]; exact hNeCInd)
        (hIndOnly.2 idx (by simpa [hts, hcs] using hidx)).2)
  let cM : VInductCtor := ⟨c.name, c.fields.map (·.instL ls), c.fieldSorts.map (·.inst ls),
    c.indices.map (·.instL ls)⟩
  let itM : VInductType := ⟨it.name, it.indices.map (·.instL ls), [cM]⟩
  have htsM : dm.types = [itM] := by simp [dm, v2DeclMono, itM, cM, ls, hts, hcs]
  have hEvS := evalExpr_mono_rec_agree H (M := M) (u_m := u_m) hlen hLE hts hcs
  have hEvLift : ∀ (n k : Nat) (e0 : VExpr) (ρ : List H.Val),
      e0.hasConst (fun n => (decl.indNames.contains n || (n == c.name))) = false →
      evalExpr H M_ct_m v_m ρ ((dm.shiftRec (e0.instL ls)).liftN n k) =
      evalExpr H M_ct v_r ρ ((decl.shiftRec e0).liftN n k) := by
    intro n k e0 ρ hno
    have h1 : (dm.shiftRec (e0.instL ls)).liftN n k = dm.shiftRec ((e0.liftN n k).instL ls) := by
      simp [VInductDecl.shiftRec, dm, v2DeclMono, hLE, VExpr.instL_liftN]
    have h2 : (decl.shiftRec e0).liftN n k = decl.shiftRec (e0.liftN n k) := by
      simp [VInductDecl.shiftRec, hLE, VExpr.instL_liftN]
    rw [h1, h2]; exact hEvS (e0.liftN n k) ρ (by rw [hasConst_liftN]; exact hno)
  obtain ⟨hEvConstI, hEvMotive, hEvMinor⟩ := mono_rec_motive_minor_eq H (u_m := u_m) hNR.1 hLE hlen
    hts hcs hNeIC hNoPInd (fun idx h => hFreshNotIn idx (hNoI idx h)) hNoFAll hNoCIdx
  have hFindRecM : findRecIdx dm it.name.mkRec = some 0 := by
    simp [findRecIdx, findRecIdx.go, htsM, itM]
  have hFindRecD : findRecIdx decl it.name.mkRec = some 0 := by
    simp [findRecIdx, findRecIdx.go, hts]
  have hTyM0 : dm.types[0]? = some itM := by simp [htsM]
  have hTyD0 : decl.types[0]? = some it := by simp [hts]
  dsimp only [addInductInterp]
  rw [hFindRecM, hFindRecD]; dsimp only
  rw [hTyM0, hTyD0]; dsimp only
  have hAllLen : (dm.params.map dm.shiftRec ++ dm.motiveTele ++ dm.minorTele ++
      (itM.indices.mapIdx fun j idx =>
        (dm.shiftRec idx).liftN (dm.types.length + dm.allCtors.length) j) ++
      [VExpr.apps (.const itM.name dm.indLvlsInRec)
        (VExpr.bvars dm.numParams (itM.indices.length + dm.types.length +
          dm.allCtors.length) ++ VExpr.bvars itM.indices.length 0)]).length =
      (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
      (it.indices.mapIdx fun j idx =>
        (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j) ++
      [VExpr.apps (.const it.name decl.indLvlsInRec)
        (VExpr.bvars decl.numParams (it.indices.length + decl.types.length +
          decl.allCtors.length) ++
          VExpr.bvars it.indices.length 0)]).length := by
    simp [dm, v2DeclMono, itM, hts, hcs, VInductDecl.motiveTele, VInductDecl.minorTele,
      VInductDecl.allCtors, VInductDecl.allCtors.go]
  apply curriedLam_congr_mem H M_ct_m M_ct v_m v_r hAllLen
  · intro k hk1 hk2 xs _ _
    let P := decl.params.length; let J := it.indices.length
    have hL1 : (dm.params.map dm.shiftRec).length = P := by simp [P, dm, v2DeclMono]
    have hL1' : (decl.params.map decl.shiftRec).length = P := by simp [P]
    have hL2 : dm.motiveTele.length = 1 := by simp [htsM, VInductDecl.motiveTele]
    have hL2' : decl.motiveTele.length = 1 := by simp [hts, VInductDecl.motiveTele]
    have hL3 : dm.minorTele.length = 1 := by
      simp [htsM, itM, VInductDecl.minorTele, VInductDecl.allCtors, VInductDecl.allCtors.go]
    have hL3' : decl.minorTele.length = 1 := by
      simp [hts, hcs, VInductDecl.minorTele, VInductDecl.allCtors, VInductDecl.allCtors.go]
    have hL4 : (itM.indices.mapIdx fun j idx =>
        (dm.shiftRec idx).liftN (dm.types.length + dm.allCtors.length) j).length = J := by
      simp [J, itM]
    have hL4' : (it.indices.mapIdx fun j idx =>
        (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j).length = J := by
      simp [J]
    by_cases h1 : k < P
    · rw [List.getElem_append_left (by simp [hL1, hL2, hL3, hL4]; omega),
        List.getElem_append_left (by simp [hL1, hL2, hL3]; omega),
        List.getElem_append_left (by simp [hL1, hL2]; omega),
        List.getElem_append_left (by simp [hL1]; omega),
        List.getElem_append_left (by simp [hL1', hL2', hL3', hL4']; omega),
        List.getElem_append_left (by simp [hL1', hL2', hL3']; omega),
        List.getElem_append_left (by simp [hL1', hL2']; omega),
        List.getElem_append_left (by simp [hL1']; omega)]
      simp only [List.getElem_map]
      have hkP : k < decl.params.length := h1
      have hkPM : k < dm.params.length := by
        show k < (decl.params.map (·.instL ls)).length; rw [List.length_map]; exact hkP
      have hP1 : dm.params[k]'hkPM = (decl.params[k]'hkP).instL ls := by
        exact List.getElem_map (f := fun x => VExpr.instL ls x)
      rw [hP1]
      exact hEvS _ _ (hFreshNotIn _ (hNoP _ (List.getElem_mem hkP)))
    · by_cases h2 : k = P
      · subst h2
        rw [List.getElem_append_left (by simp [hL1, hL2, hL3, hL4]; omega),
          List.getElem_append_left (by simp [hL1, hL2, hL3]),
          List.getElem_append_left (by simp [hL1, hL2]),
          List.getElem_append_right (by simp [hL1]),
          List.getElem_append_left (by simp [hL1', hL2', hL3', hL4']; omega),
          List.getElem_append_left (by simp [hL1', hL2', hL3']),
          List.getElem_append_left (by simp [hL1', hL2']),
          List.getElem_append_right (by simp [hL1'])]
        simp only [hL1, hL1', Nat.sub_self, VInductDecl.motiveTele, htsM, hts,
          List.mapIdx_cons, List.getElem_cons_zero, VExpr.liftN_zero]
        exact hEvMotive _
      · by_cases h3 : k = P + 1
        · subst h3
          rw [List.getElem_append_left (by simp [hL1, hL2, hL3, hL4]; omega),
            List.getElem_append_left (by simp [hL1, hL2, hL3]),
            List.getElem_append_right (by simp [hL1, hL2]),
            List.getElem_append_left (by simp [hL1', hL2', hL3', hL4']; omega),
            List.getElem_append_left (by simp [hL1', hL2', hL3']),
            List.getElem_append_right (by simp [hL1', hL2'])]
          simp only [List.length_append, hL1, hL1', hL2, hL2', Nat.sub_self, VInductDecl.minorTele,
            VInductDecl.allCtors, VInductDecl.allCtors.go, htsM, hts, itM, hcs, List.map_cons,
            List.map_nil, List.append_nil, List.mapIdx_cons, List.getElem_cons_zero,
            VExpr.liftN_zero]
          exact hEvMinor _
        · by_cases h4 : k < P + 2 + J
          · rw [List.getElem_append_left (by simp [hL1, hL2, hL3, hL4]; omega),
              List.getElem_append_right (by simp [hL1, hL2, hL3]; omega),
              List.getElem_append_left (by simp [hL1', hL2', hL3', hL4']; omega),
              List.getElem_append_right (by simp [hL1', hL2', hL3']; omega)]
            simp only [List.length_append, hL1, hL1', hL2, hL2', hL3, hL3', List.getElem_mapIdx]
            have hT : dm.types.length + dm.allCtors.length =
                decl.types.length + decl.allCtors.length := by
              simp [htsM, itM, hts, hcs, VInductDecl.allCtors, VInductDecl.allCtors.go]
            have hI1 : itM.indices[k - (P + 1 + 1)]'(by simp [itM]; omega) =
                (it.indices[k - (P + 1 + 1)]'(by omega)).instL ls := by simp [itM]
            rw [hI1, hT]
            exact hEvLift _ _ _ _ (hFreshNotIn _ (hNoI _ (List.getElem_mem (by omega))))
          · rw [List.getElem_append_right (by simp [hL1, hL2, hL3, hL4]; omega),
              List.getElem_append_right (by simp [hL1', hL2', hL3', hL4']; omega)]
            have hEq : k - (P + 1 + 1 + J) = 0 := by
              simp only [List.length_append, hL1', hL2', hL3', hL4', List.length_singleton] at hk2
              omega
            simp only [List.length_append, hL1, hL1', hL2, hL2', hL3, hL3', hL4, hL4', hEq,
              List.getElem_cons_zero]
            have hBlist : VExpr.bvars dm.numParams (itM.indices.length + dm.types.length +
                dm.allCtors.length) ++ VExpr.bvars itM.indices.length 0 =
                VExpr.bvars decl.numParams (it.indices.length + decl.types.length +
                decl.allCtors.length) ++ VExpr.bvars it.indices.length 0 := by
              simp [dm, v2DeclMono, itM, VInductDecl.numParams, hts, hcs,
                VInductDecl.allCtors, VInductDecl.allCtors.go]
            exact evApps_congr H (hEvConstI _) (congrArg List.length hBlist)
              (evBvars_eq H hBlist (fun e he => by
                rcases List.mem_append.mp he with h | h <;> exact bvar_mem_of_bvars _ _ e h) _)
  · intro xs hxsLen hxsMem
    exact mono_rec_body_eq H hcl huses hM hwfbSem hNR hLE hNo hlen hok hts hcs
      (fun p hp => hFreshNotIn p (hNoP p hp)) hxsLen hxsMem

end

#assert_std3 v2DeclMono_addInductInterp_rec_eq

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractMonoRec
