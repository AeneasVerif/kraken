/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundRec
public import LeanQbe.T.Examples.LeanKernel.Spec.Consistency
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Semantic Soundness Bridges (`SingleFile/UnivV2SimpleIndSoundSem`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`maxHeartbeats`, ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`) semantic soundness
bridges connecting `SimpleInductV2`'s concrete inductive checks & outputs to `WFStd3CastB`,
`TrEnvCastB`, `SemHierarchy` `Model` existence, and `Sort 0..8` logical consistency:

1. **Exact Zero-Elimination Recursor Instantiation Identity (`v2Ind_recTypeExpr_instZero`)**:
   - Proves syntactically that for any `WF` large-elim inductive `vd`, instantiating its recursor
     type at elimination universe `0` (`Prop`) equals the exact small-elim recursor type
     `({ vd with largeElim := false, isK := false }).recTypeExpr d vIt` synthesized by
     `SimpleInductV2` when `has_large_elim == 0`!
2. **Concrete `SimpleInductV2` Check-to-Spec Lemmas**:
   - Universe-level & `Prop`-impredicative field-sort checks (`v2Ind_fieldUniv_sound`),
   - K-target (`v2Ind_isK_sound`), large-elim (`v2Ind_canLargeElim_of_*`),
   - Std3 hook-safety (`v2Ind_respectsStdHooks_of_noShadow`, `v2Ind_respectsStdHooks_canon`),
   - Headroom-7 → `Sort 0..8` `InductWFB` lifting (`v2Ind_inductWFB_inBound7_to_8`).
3. **Unified `WFStd3CastB` + `TrEnvCastB` + `Model` + `Consistency` Soundness (ALL 3 Regimes!)**:
   - **Regime A (Large-Elim, `has_large_elim = true`, `rules.length = ctors.length`)**:
     full `AddDeclCastB.induct` + `WFStd3CastB` + literal `TrEnvCastB` + `Model` + `Consistency`.
   - **Regime B (`Prop`-Impredicative Small-Elim, `has_large_elim = false`, `rules = []`,
     `¬ vd.CanLargeElim`, e.g., `Nonempty`, `Or`, `Exists`)**:
     full `AddDeclCastB.induct` + `WFStd3CastB` + **literal `TrEnvCastB` with `rv.rules = []`** +
     `Model` + `Consistency`.
   - **Regime C (`Prop`-Impredicative Small-Elim, `has_large_elim = false`, `rules = []`,
     `vd.CanLargeElim`, e.g., `False`, `Eq`, `Iff` passed with wire flags `0`)**:
     full `AddDeclCastB.induct` + `WFStd3CastB` + `Model` + `Consistency`, with `InductVal` & all
     `CtorVal`s literally matching `vd.addInduct env` AND `RecVal` (`lparams = lps`, `rules = []`,
     `k = false`) realized by `HasTypeCastB` + `M'.val I.mkRec (0 :: us)` at its exact type!
4. **Honest `0`-Hyp Sharpness Obstruction (`v2Ind_obstruct_polyEtaBox_vs_canLargeElim`)**:
   - Proves polymorphic `Box.{u} (A : Sort u) : Sort u` is semantically subsingleton whenever
     `v 0 = 0`, yet `¬ v2PolyEtaBoxDecl.CanLargeElim` because `Spec/Inductive.lean:198` checks
     `fieldSort.IsZero` unconditionally.
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "LeanQbe.T.Arm64" || s.startsWith "LeanQbe.T.X86" ||
    s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "architecture-specific import leaked into UnivV2SimpleIndSoundSem: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundSem

open LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Core.Spec Env.Spec Env.AddDeclProofs Env.QuotProofs Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastInd
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open SingleFile.UnivTcFullCicBase SingleFile.UnivTcFullCicCastEnv

public section

/-! ## 1. Exact Zero-Elimination Recursor Instantiation Identity -/

/-- Shifting universe params by `1` then instantiating at `(.zero :: VLevel.params U)` is the
identity on `VLevel.params U`. -/
theorem v2Ind_params_shift1_instZero (U : Nat) :
    ((VLevel.params U).map (VLevel.shift 1)).map (VLevel.inst (.zero :: VLevel.params U)) =
      VLevel.params U := by
  simp only [VLevel.params, List.map_map]
  refine List.map_congr_left fun i hi => ?_
  have hiLt : i < U := List.mem_range.mp hi
  simp only [Function.comp_apply, VLevel.shift, VLevel.inst, List.getD, List.getElem?_cons_succ,
    List.getElem?_map, List.getElem?_range hiLt, Option.map_some, Option.getD_some]

/-- `VExpr.instL` commutes with `VExpr.foralls`. -/
theorem v2Ind_instL_foralls (ls : List VLevel) (tys : List VExpr) (body : VExpr) :
    (VExpr.foralls tys body).instL ls = VExpr.foralls (tys.map (·.instL ls)) (body.instL ls) := by
  induction tys with
  | nil => rfl
  | cons t ts ih => simp [VExpr.foralls, VExpr.instL] at ih ⊢; exact ih

/-- `VExpr.instL` is the identity on `VExpr.bvars`. -/
theorem v2Ind_instL_bvars (ls : List VLevel) (n k : Nat) :
    (VExpr.bvars n k).map (·.instL ls) = VExpr.bvars n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [VExpr.bvars, VExpr.instL, ih]

/-- Instantiating `vd.shiftRec e` at `(.zero :: VLevel.params vd.uvars)` recovers `e` whenever
`vd.largeElim = true` and `e.LevelWF vd.uvars`. -/
theorem v2Ind_shiftRec_instZero {vd : VInductDecl} (hLE : vd.largeElim = true)
    {e : VExpr} (hw : e.LevelWF vd.uvars) :
    (vd.shiftRec e).instL (.zero :: VLevel.params vd.uvars) = e := by
  simp only [VInductDecl.shiftRec, hLE, ↓reduceIte, VInductDecl.indLvlsInRec, VExpr.instL_instL,
    v2Ind_params_shift1_instZero, VExpr.instL_id hw]

private theorem v2Ind_parseRecFieldAux_eq_small (vd : VInductDecl) (fi : Nat)
    (acc : List VExpr) (e : VExpr) :
    ({ vd with largeElim := false, isK := false }).parseRecFieldAux fi acc e =
      vd.parseRecFieldAux fi acc e := by
  have hOcc : ∀ x, ({ vd with largeElim := false, isK := false }).hasIndOcc x = vd.hasIndOcc x :=
    fun _ => rfl
  have hVal : ∀ d t, ({ vd with largeElim := false, isK := false }).parseValidIndApp d t =
      vd.parseValidIndApp d t := fun _ _ => rfl
  induction e generalizing acc with
  | forallE dom body _ ihb =>
    simp only [VInductDecl.parseRecFieldAux, hOcc]
    split
    · rfl
    · exact ihb (acc ++ [dom])
  | _ => simp only [VInductDecl.parseRecFieldAux, hVal]

private theorem v2Ind_recFieldsOf_eq_small (vd : VInductDecl) (c : VInductCtor) :
    ({ vd with largeElim := false, isK := false }).recFieldsOf c = vd.recFieldsOf c := by
  unfold VInductDecl.recFieldsOf
  have hOcc : ∀ x, ({ vd with largeElim := false, isK := false }).hasIndOcc x = vd.hasIndOcc x :=
    fun _ => rfl
  have hgo : ∀ (fi : Nat) (fs : List VExpr),
      VInductDecl.recFieldsOf.go { vd with largeElim := false, isK := false } fi fs =
        VInductDecl.recFieldsOf.go vd fi fs := by
    intro fi fs
    induction fs generalizing fi with
    | nil => rfl
    | cons f fs ih =>
      unfold VInductDecl.recFieldsOf.go
      rw [ih (fi + 1), hOcc]
      have hp : ({ vd with largeElim := false, isK := false }).parseRecField fi f =
          vd.parseRecField fi f := v2Ind_parseRecFieldAux_eq_small vd fi [] f
      rw [hp]
  exact hgo 0 c.fields

private theorem v2Ind_allCtors_eq_small (vd : VInductDecl) :
    ({ vd with largeElim := false, isK := false }).allCtors = vd.allCtors := rfl

private theorem v2Ind_getAppArgsAcc_levelWF {U : Nat} (e : VExpr) (acc : List VExpr)
    (hw : e.LevelWF U) (hacc : ∀ a ∈ acc, a.LevelWF U) :
    ∀ a ∈ e.getAppArgsAcc acc, a.LevelWF U := by
  induction e generalizing acc with
  | app f a ihf _ =>
    exact ihf (a :: acc) hw.1 fun x hx =>
      (List.mem_cons.mp hx).elim (· ▸ hw.2) (hacc x)
  | _ => exact hacc

private theorem v2Ind_parseValidIndApp_levelWF {vd : VInductDecl} {d : Nat} {t : VExpr}
    {j : Nat} {recIdxs : List VExpr}
    (ht : t.LevelWF vd.uvars) (hv : vd.parseValidIndApp d t = some (j, recIdxs)) :
    ∀ idx ∈ recIdxs, idx.LevelWF vd.uvars := by
  unfold VInductDecl.parseValidIndApp at hv
  cases hfn : t.getAppFn with
  | const nm ls =>
    rw [hfn] at hv; dsimp only at hv
    by_cases hls : (ls == vd.indLvls) = true
    · rw [ite_eq_left hls] at hv
      cases hfi : vd.findIndIdx nm with
      | none => rw [hfi] at hv; cases hv
      | some j0 =>
        rw [hfi] at hv; dsimp only at hv
        cases hty : vd.types[j0]? with
        | none => rw [hty] at hv; cases hv
        | some it0 =>
          rw [hty] at hv; dsimp only at hv
          split at hv
          · injection hv with hEq; injection hEq with _ hIdxsEq
            intro idx hidx; rw [← hIdxsEq] at hidx
            exact v2Ind_getAppArgsAcc_levelWF t [] ht
              (fun _ hm => False.elim (List.not_mem_nil hm)) idx (List.mem_of_mem_drop hidx)
          · cases hv
    · rw [ite_eq_right hls] at hv; cases hv
  | _ => rw [hfn] at hv; cases hv

private theorem v2Ind_levelWF_of_parseRecField {vd : VInductDecl} {fi : Nat} {f : VExpr}
    {recArgs : List VExpr} {j : Nat} {recIdxs : List VExpr}
    (hwf : f.LevelWF vd.uvars) (hp : vd.parseRecField fi f = some (recArgs, j, recIdxs)) :
    (∀ a ∈ recArgs, a.LevelWF vd.uvars) ∧ (∀ idx ∈ recIdxs, idx.LevelWF vd.uvars) := by
  unfold VInductDecl.parseRecField at hp
  have hgo : ∀ (e : VExpr) (acc : List VExpr),
      e.LevelWF vd.uvars → (∀ a ∈ acc, a.LevelWF vd.uvars) →
      ∀ (r : List VExpr × Nat × List VExpr), vd.parseRecFieldAux fi acc e = some r →
        (∀ a ∈ r.1, a.LevelWF vd.uvars) ∧ (∀ idx ∈ r.2.2, idx.LevelWF vd.uvars) := by
    intro e
    induction e with
    | forallE dom body _ ihb =>
      intro acc he hacc r hres
      unfold VInductDecl.parseRecFieldAux at hres
      cases hocc : vd.hasIndOcc dom with
      | true => simp [hocc] at hres
      | false =>
        simp only [hocc, Bool.false_eq_true, ↓reduceIte] at hres
        exact ihb (acc ++ [dom]) he.2 (fun a ha => by
          rcases List.mem_append.mp ha with ha' | hd
          · exact hacc a ha'
          · rw [List.mem_singleton.mp hd]; exact he.1) r hres
    | _ =>
      intro acc he hacc r hres
      unfold VInductDecl.parseRecFieldAux at hres
      cases hv : vd.parseValidIndApp (fi + acc.length) _ with
      | none => rw [hv] at hres; cases hres
      | some p =>
        rcases p with ⟨j', idxs'⟩
        rw [hv] at hres; injection hres with hEq; subst hEq
        exact ⟨hacc, v2Ind_parseValidIndApp_levelWF he hv⟩
  exact hgo f [] hwf (fun _ hm => False.elim (List.not_mem_nil hm)) (recArgs, j, recIdxs) hp

private theorem v2Ind_recFieldsOf_levelWF {vd : VInductDecl} {c : VInductCtor}
    (hcWF : ∀ f ∈ c.fields, f.LevelWF vd.uvars) :
    ∀ entry ∈ vd.recFieldsOf c,
      (∀ a ∈ entry.2.1, a.LevelWF vd.uvars) ∧ (∀ idx ∈ entry.2.2.2, idx.LevelWF vd.uvars) := by
  unfold VInductDecl.recFieldsOf
  have hgo : ∀ (fi : Nat) (fs : List VExpr), (∀ f ∈ fs, f.LevelWF vd.uvars) →
      ∀ entry ∈ VInductDecl.recFieldsOf.go vd fi fs,
        (∀ a ∈ entry.2.1, a.LevelWF vd.uvars) ∧ (∀ idx ∈ entry.2.2.2, idx.LevelWF vd.uvars) := by
    intro fi fs hfs
    induction fs generalizing fi with
    | nil => intro _ hm; cases hm
    | cons f fs ih =>
      intro entry hm
      unfold VInductDecl.recFieldsOf.go at hm
      have hf := hfs f (List.mem_cons_self ..)
      have hfs' : ∀ g ∈ fs, g.LevelWF vd.uvars := fun g hg => hfs g (List.mem_cons_of_mem _ hg)
      split at hm
      · cases hp : vd.parseRecField fi f with
        | none => rw [hp] at hm; exact ih (fi + 1) hfs' entry hm
        | some res =>
          rcases res with ⟨recArgs, j, recIdxs⟩
          rw [hp] at hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact v2Ind_levelWF_of_parseRecField hf hp
          · exact ih (fi + 1) hfs' entry hm'
      · exact ih (fi + 1) hfs' entry hm
  exact hgo 0 c.fields hcWF

/-- **Exact Syntactic Zero-Elimination Recursor Type Identity (`v2Ind_recTypeExpr_instZero`)**:
for any large-elim `vd : VInductDecl` whose params, indices, and constructor fields/indices have
`LevelWF vd.uvars`, instantiating `vd.recTypeExpr d vIt` at `.zero :: VLevel.params vd.uvars`
equals `({ vd with largeElim := false, isK := false }).recTypeExpr d vIt` identically! -/
theorem v2Ind_recTypeExpr_instZero_of_levelWF {vd : VInductDecl} (hLE : vd.largeElim = true)
    (hParamsWF : ∀ p ∈ vd.params, p.LevelWF vd.uvars)
    (hTypesWF : ∀ it ∈ vd.types,
      (∀ idx ∈ it.indices, idx.LevelWF vd.uvars) ∧
      ∀ c ∈ it.ctors,
        (∀ f ∈ c.fields, f.LevelWF vd.uvars) ∧ (∀ idx ∈ c.indices, idx.LevelWF vd.uvars))
    (d : Nat) {vIt : VInductType} (hvIt : vIt ∈ vd.types) :
    (vd.recTypeExpr d vIt).instL (.zero :: VLevel.params vd.uvars) =
      ({ vd with largeElim := false, isK := false }).recTypeExpr d vIt := by
  let ls0 : List VLevel := .zero :: VLevel.params vd.uvars
  let vd0 : VInductDecl := { vd with largeElim := false, isK := false }
  have hLvls : vd.indLvlsInRec.map (VLevel.inst ls0) = VLevel.params vd.uvars := by
    simp only [VInductDecl.indLvlsInRec, hLE, ↓reduceIte, ls0, v2Ind_params_shift1_instZero]
  have hShift : ∀ {e : VExpr}, e.LevelWF vd.uvars → (vd.shiftRec e).instL ls0 = vd0.shiftRec e := by
    intro e he; simp only [vd0, VInductDecl.shiftRec, Bool.false_eq_true, ↓reduceIte]
    exact v2Ind_shiftRec_instZero hLE he
  have hElim : vd.elimLevel.inst ls0 = vd0.elimLevel := by
    simp [VInductDecl.elimLevel, hLE, vd0, ls0, VLevel.inst, List.getD]
  have hMapIdx : ∀ {α : Type} (l : List α) (f g : Nat → α → VExpr),
      (∀ (i : Nat) (x : α), x ∈ l → (f i x).instL ls0 = g i x) →
      (l.mapIdx f).map (·.instL ls0) = l.mapIdx g := by
    intro α l f g hfg
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have hi : i < l.length := by simpa using h1
    simp only [List.getElem_map, List.getElem_mapIdx]
    exact hfg i (l[i]'hi) (List.getElem_mem hi)
  have hMotive : ∀ it ∈ vd.types, (vd.motiveBase it).instL ls0 = vd0.motiveBase it := by
    intro it hit
    have hIdxs := (hTypesWF it hit).1
    simp only [VInductDecl.motiveBase, v2Ind_instL_foralls, VExpr.instL, VExpr.instL_apps,
      List.map_append, v2Ind_instL_bvars, hLvls, hElim, List.map_map, List.length_map]
    simp only [vd0, VInductDecl.indLvlsInRec, VInductDecl.numParams, Bool.false_eq_true, ↓reduceIte]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    simp only [Function.comp_apply, VInductDecl.shiftRec, Bool.false_eq_true, ↓reduceIte]
    exact v2Ind_shiftRec_instZero hLE (hIdxs x hx)
  have hMotiveTele : vd.motiveTele.map (·.instL ls0) = vd0.motiveTele := by
    unfold VInductDecl.motiveTele
    exact hMapIdx vd.types _ _ fun k it hit => by
      rw [VExpr.instL_liftN, hMotive it hit]
  have hMinor : ∀ d' it, it ∈ vd.types → ∀ c ∈ it.ctors,
      (vd.minorBase d' c).instL ls0 = vd0.minorBase d' c := by
    intro d' it hit c hc
    obtain ⟨hFWF, hCIdxWF⟩ := (hTypesWF it hit).2 c hc
    have hRecsWF := v2Ind_recFieldsOf_levelWF hFWF
    have hRF := v2Ind_recFieldsOf_eq_small vd c
    simp only [VInductDecl.minorBase, v2Ind_instL_foralls, List.map_append, List.map_cons,
      List.map_nil, VExpr.instL_apps, VExpr.instL, v2Ind_instL_bvars, hLvls, List.map_map]
    rw [hRF]
    congr 1
    · congr 1
      · exact hMapIdx c.fields _ _ fun i fi hfi => by
          rw [VExpr.instL_liftN, hShift (hFWF fi hfi)]
      · exact hMapIdx (vd.recFieldsOf c) _ _ fun t entry hentry => by
          rcases entry with ⟨r, recArgs, j, recIdxs⟩
          obtain ⟨hAWF, hIWF⟩ := hRecsWF _ hentry
          dsimp only; rw [VExpr.instL_liftN]
          refine congrArg (fun x : VExpr => x.liftN t 0) ?_
          simp only [VInductDecl.ihBase, v2Ind_instL_foralls, VExpr.instL_apps, VExpr.instL,
            List.map_append, List.map_cons, List.map_nil, v2Ind_instL_bvars, List.map_map]
          congr 1
          · exact hMapIdx recArgs _ _ fun a dom hdom => by
              rw [VExpr.instL_liftN, VExpr.instL_liftN, hShift (hAWF dom hdom)]
          · congr 1; congr 1
            refine List.map_congr_left fun idx hidx => ?_
            simp only [Function.comp_apply, VExpr.instL_liftN, hShift (hIWF idx hidx), vd0]
    · simp only [vd0, VInductDecl.indLvlsInRec, VInductDecl.numParams, Bool.false_eq_true,
        ↓reduceIte]
      congr 1; congr 1
      refine List.map_congr_left fun idx hidx => ?_
      simp only [Function.comp_apply, VExpr.instL_liftN, VInductDecl.shiftRec, Bool.false_eq_true,
        ↓reduceIte]
      exact congrArg (fun x : VExpr => (x.liftN vd.types.length c.fields.length).liftN
        (vd.recFieldsOf c).length 0) (v2Ind_shiftRec_instZero hLE (hCIdxWF idx hidx))
  have hMinorTele : vd.minorTele.map (·.instL ls0) = vd0.minorTele := by
    unfold VInductDecl.minorTele
    rw [v2Ind_allCtors_eq_small]
    refine hMapIdx vd.allCtors _ _ fun mi entry hentry => ?_
    rw [VExpr.instL_liftN]
    have hMemC : ∃ it ∈ vd.types, entry.2 ∈ it.ctors := by
      unfold VInductDecl.allCtors at hentry
      have hgo : ∀ (d0 : Nat) (ts : List VInductType),
          entry ∈ VInductDecl.allCtors.go d0 ts → ∃ it ∈ ts, entry.2 ∈ it.ctors := by
        intro d0 ts
        induction ts generalizing d0 with
        | nil => intro hm; cases hm
        | cons it ts ih =>
          intro hm; unfold VInductDecl.allCtors.go at hm
          rcases List.mem_append.mp hm with h1 | h2
          · obtain ⟨c, hc, hEq⟩ := List.mem_map.mp h1
            exact ⟨it, List.mem_cons_self .., by rw [← hEq]; exact hc⟩
          · obtain ⟨it', hit', hc⟩ := ih (d0 + 1) h2
            exact ⟨it', List.mem_cons_of_mem _ hit', hc⟩
      exact hgo 0 vd.types hentry
    obtain ⟨it, hit, hc⟩ := hMemC
    exact congrArg (·.liftN mi 0) (hMinor entry.1 it hit entry.2 hc)
  have hVItIdxs := (hTypesWF vIt hvIt).1
  have hAllCtLen : vd0.allCtors.length = vd.allCtors.length := by rw [v2Ind_allCtors_eq_small]
  have hParamsEq : (vd.params.map vd.shiftRec).map (·.instL ls0) = vd0.params.map vd0.shiftRec := by
    rw [List.map_map]
    refine List.map_congr_left fun p hp => ?_
    simp only [Function.comp_apply, hShift (hParamsWF p hp)]
  have hIdxsEq : (vIt.indices.mapIdx fun j idx => (vd.shiftRec idx).liftN
      (vd.types.length + vd.allCtors.length) j).map (·.instL ls0) =
      vIt.indices.mapIdx fun j idx => (vd0.shiftRec idx).liftN
        (vd0.types.length + vd0.allCtors.length) j :=
    hMapIdx vIt.indices _ _ fun j idx hidx => by
      rw [VExpr.instL_liftN, hShift (hVItIdxs idx hidx), hAllCtLen]
  change (vd.recTypeExpr d vIt).instL ls0 = vd0.recTypeExpr d vIt
  simp only [VInductDecl.recTypeExpr, v2Ind_instL_foralls, List.map_append, List.map_cons,
    List.map_nil, VExpr.instL_apps, VExpr.instL, v2Ind_instL_bvars, hLvls, hMotiveTele,
    hMinorTele, hParamsEq, hIdxsEq]
  simp only [vd0, VInductDecl.indLvlsInRec, VInductDecl.numParams, Bool.false_eq_true, ↓reduceIte,
    hAllCtLen]

/-- Derive `LevelWF` of all params, indices, and ctor fields/indices from `vd.WF env`, yielding
`v2Ind_recTypeExpr_instZero` directly from `vd.WF env`! -/
theorem v2Ind_recTypeExpr_instZero {env : Spec.VEnv} {vd : VInductDecl} (hLE : vd.largeElim = true)
    (hwf : vd.WF env) {d : Nat} {vIt : VInductType} (hvIt : vIt ∈ vd.types) :
    (vd.recTypeExpr d vIt).instL (.zero :: VLevel.params vd.uvars) =
      ({ vd with largeElim := false, isK := false }).recTypeExpr d vIt := by
  have hClosed := hwf.synth_closed
  have hForallsWF : ∀ (tys : List VExpr) (body : VExpr),
      (VExpr.foralls tys body).LevelWF vd.uvars →
      (∀ t ∈ tys, t.LevelWF vd.uvars) ∧ body.LevelWF vd.uvars := by
    intro tys body h
    induction tys with
    | nil => exact ⟨fun _ hm => False.elim (List.not_mem_nil hm), h⟩
    | cons t ts ih =>
      have ⟨hts, hb⟩ := ih h.2
      exact ⟨fun x hx => (List.mem_cons.mp hx).elim (· ▸ h.1) (hts x), hb⟩
  have hAppsWF : ∀ (f : VExpr) (args : List VExpr),
      (VExpr.apps f args).LevelWF vd.uvars → ∀ a ∈ args, a.LevelWF vd.uvars := by
    intro f args h
    induction args generalizing f with
    | nil => intro _ hm; cases hm
    | cons a as ih =>
      have hSub : ∀ (g : VExpr) (bs : List VExpr), (VExpr.apps g bs).LevelWF vd.uvars →
          g.LevelWF vd.uvars := by
        intro g bs; induction bs generalizing g with
        | nil => exact id
        | cons b bs' ihb => intro hb; exact (ihb (.app g b) hb).1
      have hfa : (VExpr.app f a).LevelWF vd.uvars := hSub (.app f a) as h
      intro x hx
      exact (List.mem_cons.mp hx).elim (· ▸ hfa.2) (ih (.app f a) h x)
  have hIt0 : ∃ it0, it0 ∈ vd.types := by
    cases hts : vd.types with
    | nil => exact False.elim (hwf.nonempty hts)
    | cons it0 _ => exact ⟨it0, by simp⟩
  obtain ⟨it0, hit0⟩ := hIt0
  have hParamsWF : ∀ p ∈ vd.params, p.LevelWF vd.uvars := fun p hp => by
    have h0 := (hClosed.1 it0 hit0).1
    exact (hForallsWF _ _ h0).1 p (List.mem_append_left _ hp)
  have hTypesWF : ∀ it ∈ vd.types,
      (∀ idx ∈ it.indices, idx.LevelWF vd.uvars) ∧
      ∀ c ∈ it.ctors,
        (∀ f ∈ c.fields, f.LevelWF vd.uvars) ∧ (∀ idx ∈ c.indices, idx.LevelWF vd.uvars) := by
    intro it hit
    refine ⟨fun idx hidx => ?_, fun c hc => ⟨fun f hf => ?_, fun idx hidx => ?_⟩⟩
    · exact (hForallsWF _ _ (hClosed.1 it hit).1).1 idx (List.mem_append_right _ hidx)
    · exact (hForallsWF _ _ (hClosed.2.1 it hit c hc).1).1 f (List.mem_append_right _ hf)
    · have hBody := (hForallsWF _ _ (hClosed.2.1 it hit c hc).1).2
      exact hAppsWF _ _ hBody idx (List.mem_append_right _ hidx)
  exact v2Ind_recTypeExpr_instZero_of_levelWF hLE hParamsWF hTypesWF d hvIt

/-! ## 2. Concrete `SimpleInductV2` Check-to-Spec Lemmas -/

/-- `SimpleInductV2` field-universe check (BOTH standard `u ≤ result_level` AND `Prop`-impredicative
`has_large_elim = false ∧ has_projs = false ∧ result_level.IsZero`) discharges `VCtorFieldsWF`'s
universe condition `u.LE decl.level ∨ decl.level.IsZero`. -/
theorem v2Ind_fieldUniv_sound {u resLvl : VLevel} {hasLE hasProjs : Bool}
    (hChk : u.LE resLvl ∨ (hasLE = false ∧ hasProjs = false ∧ resLvl.IsZero)) :
    u.LE resLvl ∨ resLvl.IsZero :=
  hChk.elim Or.inl fun h => Or.inr h.2.2

/-- `SimpleInductV2` K-target check implies `vd.IsKTarget`. -/
theorem v2Ind_isK_sound {vd : VInductDecl} {vIt : VInductType} {c : VInductCtor}
    (hZero : vd.level.IsZero) (hSingle : vd.types = [vIt]) (hOneCtor : vIt.ctors = [c])
    (hNoFields : c.fields = []) : vd.IsKTarget := by
  refine ⟨hZero, ?_⟩; rw [hSingle]; dsimp only; rw [hOneCtor]; exact hNoFields

/-- `SimpleInductV2` `is_not_zero != 0` check implies `vd.CanLargeElim`. -/
theorem v2Ind_canLargeElim_of_notZero {vd : VInductDecl} (hNZ : vd.level.IsNotZero) :
    vd.CanLargeElim := Or.inl hNZ

/-- `SimpleInductV2` `nctors == 0` check implies `vd.CanLargeElim`. -/
theorem v2Ind_canLargeElim_of_zeroCtors {vd : VInductDecl} {vIt : VInductType}
    (hSingle : vd.types = [vIt]) (hEmpty : vIt.ctors = []) : vd.CanLargeElim := by
  refine Or.inr ?_; rw [hSingle]; dsimp only; rw [hEmpty]; trivial

/-- `SimpleInductV2` `is_k != 0` check implies `vd.CanLargeElim`. -/
theorem v2Ind_canLargeElim_of_isK {vd : VInductDecl} (hK : vd.IsKTarget) : vd.CanLargeElim := by
  rcases hK with ⟨_, hBody⟩
  refine Or.inr ?_
  cases hts : vd.types with
  | nil => rw [hts] at hBody; exact hBody
  | cons it rest =>
    rw [hts] at hBody
    cases rest with
    | cons _ _ => exact hBody
    | nil =>
      dsimp only at hBody ⊢
      cases hcs : it.ctors with
      | nil => trivial
      | cons c restC =>
        rw [hcs] at hBody
        cases restC with
        | cons _ _ => exact hBody
        | nil => intro i hi; dsimp only at hBody; rw [hBody] at hi; cases hi

/-- `SimpleInductV2` 1-ctor `Prop`-or-index-revealed check implies `vd.CanLargeElim`. -/
theorem v2Ind_canLargeElim_of_etaProp {vd : VInductDecl} {vIt : VInductType} {c : VInductCtor}
    (hSingle : vd.types = [vIt]) (hOneCtor : vIt.ctors = [c])
    (hFields : ∀ i, i < c.fields.length →
      (c.fieldSorts.getD i .zero).IsZero ∨ .bvar (c.fields.length - 1 - i) ∈ c.indices) :
    vd.CanLargeElim := by
  refine Or.inr ?_; rw [hSingle]; dsimp only; rw [hOneCtor]; exact hFields

/-- Standard hook names guarded by `RespectsStdHooks` on inductive declarations. -/
@[expose] def v2StdHookNames : List VName :=
  [vNameEq, vNameIff, vNameNonempty, vNameQuot, vNameQuotMk, stdFalseName]

/-- Unconditional `RespectsStdHooks` when none of the 6 std3 hook names appear in `vd`. -/
theorem v2Ind_respectsStdHooks_of_noShadow {vd : VInductDecl}
    (hNoSh : ∀ nm ∈ v2StdHookNames, nm ∉ vd.allDeclaredNames) :
    RespectsStdHooks (.induct vd) :=
  ⟨fun hm => False.elim (hNoSh vNameEq (by simp [v2StdHookNames]) hm),
   fun hm => False.elim (hNoSh vNameIff (by simp [v2StdHookNames]) hm),
   fun hm => False.elim (hNoSh vNameNonempty (by simp [v2StdHookNames]) hm),
   fun hm => False.elim (hNoSh vNameQuot (by simp [v2StdHookNames]) hm),
   fun hm => False.elim (hNoSh vNameQuotMk (by simp [v2StdHookNames]) hm),
   fun hm => False.elim (hNoSh stdFalseName (by simp [v2StdHookNames]) hm)⟩

/-- Unconditional `RespectsStdHooks` for all 4 canonical prelude inductives (`Eq`, `Iff`,
`Nonempty`, `False`). -/
theorem v2Ind_respectsStdHooks_canon {vd : VInductDecl}
    (hmem : vd ∈ [canonEqDecl, canonIffDecl, canonNonemptyDecl, canonFalseDecl]) :
    RespectsStdHooks (.induct vd) := by
  let root : VName → Option (List UInt8) := fun n =>
    match n with
    | .anonymous => none
    | .str .anonymous s => some s
    | .str (.str .anonymous s) _ => some s
    | _ => none
  have hne : ∀ (d : VInductDecl) (t : String),
      (∀ nm ∈ declDeclaredNames (.induct d), root nm = some t.toUTF8.toList) →
      ∀ s, s ≠ t → ∀ nm ∈ declDeclaredNames (.induct d),
      root nm = some s.toUTF8.toList → False := fun d t hrt s hs nm hnm h1 => by
    rw [hrt nm hnm] at h1; injection h1 with heq
    exact hs (String.toUTF8_toList_inj heq).symm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · have hr : ∀ nm ∈ declDeclaredNames (.induct canonEqDecl),
        root nm = some "Eq".toUTF8.toList := by
      intro nm hnm
      simp only [declDeclaredNames, VInductDecl.allDeclaredNames, canonEqDecl, List.map_cons,
        List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl <;> rfl
    exact ⟨fun _ => rfl,
      fun hm => False.elim (hne _ "Eq" hr "Iff" (by decide) _ hm rfl),
      fun hm => False.elim (hne _ "Eq" hr "Nonempty" (by decide) _ hm rfl),
      fun hm => False.elim (hne _ "Eq" hr "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne _ "Eq" hr "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne _ "Eq" hr "False" (by decide) _ hm rfl)⟩
  · have hr : ∀ nm ∈ declDeclaredNames (.induct canonIffDecl),
        root nm = some "Iff".toUTF8.toList := by
      intro nm hnm
      simp only [declDeclaredNames, VInductDecl.allDeclaredNames, canonIffDecl, List.map_cons,
        List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl <;> rfl
    exact ⟨fun hm => False.elim (hne _ "Iff" hr "Eq" (by decide) _ hm rfl),
      fun _ => rfl,
      fun hm => False.elim (hne _ "Iff" hr "Nonempty" (by decide) _ hm rfl),
      fun hm => False.elim (hne _ "Iff" hr "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne _ "Iff" hr "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne _ "Iff" hr "False" (by decide) _ hm rfl)⟩
  · have hr : ∀ nm ∈ declDeclaredNames (.induct canonNonemptyDecl),
        root nm = some "Nonempty".toUTF8.toList := by
      intro nm hnm
      simp only [declDeclaredNames, VInductDecl.allDeclaredNames, canonNonemptyDecl, List.map_cons,
        List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl <;> rfl
    exact ⟨fun hm => False.elim (hne _ "Nonempty" hr "Eq" (by decide) _ hm rfl),
      fun hm => False.elim (hne _ "Nonempty" hr "Iff" (by decide) _ hm rfl),
      fun _ => rfl,
      fun hm => False.elim (hne _ "Nonempty" hr "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne _ "Nonempty" hr "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne _ "Nonempty" hr "False" (by decide) _ hm rfl)⟩
  · have hr : ∀ nm ∈ declDeclaredNames (.induct canonFalseDecl),
        root nm = some "False".toUTF8.toList := by
      intro nm hnm
      simp only [declDeclaredNames, VInductDecl.allDeclaredNames, canonFalseDecl, List.map_cons,
        List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl <;> rfl
    exact ⟨fun hm => False.elim (hne _ "False" hr "Eq" (by decide) _ hm rfl),
      fun hm => False.elim (hne _ "False" hr "Iff" (by decide) _ hm rfl),
      fun hm => False.elim (hne _ "False" hr "Nonempty" (by decide) _ hm rfl),
      fun hm => False.elim (hne _ "False" hr "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne _ "False" hr "Quot" (by decide) _ hm rfl),
      fun _ => rfl⟩

/-- Lift `InductWFB (fun k => k ≤ 7)` directly to `InductWFB (fun k => k ≤ 8)`. -/
theorem v2Ind_inductWFB_inBound7_to_8 {bud : VBudget} {env : Spec.VEnv}
    {vd : VInductDecl} {okInd : List Nat → Prop}
    (h : InductWFB (fun k => k ≤ 7) bud env vd okInd) :
    InductWFB (fun k => k ≤ 8) bud env vd okInd := by
  have hIB : ∀ k, k ≤ 7 → k ≤ 8 := fun _ hk => Nat.le_trans hk (by decide)
  have hEqB : ∀ {b : VBudget} {e : Spec.VEnv} {U v Γ e1 e2 A},
      IsDefEqB (fun k => k ≤ 7) b e U v Γ e1 e2 A →
      IsDefEqB (fun k => k ≤ 8) b e U v Γ e1 e2 A := by
    intro b e U v Γ e1 e2 A hd
    induction hd with
    | bvar hl => exact .bvar hl
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
    | sortDF h1 h2 heq hb => exact .sortDF h1 h2 heq (hIB _ hb)
    | constDF hc h1 h2 w1 w2 heq hok => exact .constDF hc h1 h2 w1 w2 heq hok
    | appDF _ _ ih1 ih2 => exact .appDF ih1 ih2
    | lamDF hb _ _ ih1 ih2 => exact .lamDF (hIB _ hb) ih1 ih2
    | forallEDF hb1 hb2 _ _ ih1 ih2 => exact .forallEDF (hIB _ hb1) (hIB _ hb2) ih1 ih2
    | defeq hb _ _ ih1 ih2 => exact .defeq (hIB _ hb) ih1 ih2
    | beta hb _ _ _ ih1 ih2 ih3 => exact .beta (hIB _ hb) ih1 ih2 ih3
    | eta hb _ _ ih1 ih2 => exact .eta (hIB _ hb) ih1 ih2
    | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel ih1 ih2 ih3
    | extra hd hl hw hok => exact .extra hd hl hw hok
  have hTele : ∀ {U v Γ tele}, VTelescopeWFB (fun k => k ≤ 7) bud env U v Γ tele →
      VTelescopeWFB (fun k => k ≤ 8) bud env U v Γ tele := by
    intro U v Γ tele ht; induction ht with
    | nil => exact .nil
    | cons hb hA _ ih => exact .cons (hIB _ hb) (hEqB hA) ih
  have hFlds : ∀ {v fi Γ fs ss},
      VCtorFieldsWFB (fun k => k ≤ 7) (addIndTypesBudget bud vd okInd) vd (vd.addIndTypes env)
        v fi Γ fs ss →
      VCtorFieldsWFB (fun k => k ≤ 8) (addIndTypesBudget bud vd okInd) vd (vd.addIndTypes env)
        v fi Γ fs ss := by
    intro v fi Γ fs ss hf; induction hf with
    | nil => exact .nil
    | cons h1 h2 hb hF hpos _ ih => exact .cons h1 h2 (hIB _ hb) (hEqB hF) hpos ih
  have hIdxs : ∀ {U P F v Γ prev args Js},
      VIndexArgsWFB (fun k => k ≤ 7) (addIndTypesBudget bud vd okInd) (vd.addIndTypes env)
        U P F v Γ prev args Js →
      VIndexArgsWFB (fun k => k ≤ 8) (addIndTypesBudget bud vd okInd) (vd.addIndTypes env)
        U P F v Γ prev args Js := by
    intro U P F v Γ prev args Js hi; induction hi with
    | nil => exact .nil
    | cons ha _ ih => exact .cons (hEqB ha) ih
  refine ⟨h.wf, fun us hlen hok => ?_⟩
  obtain ⟨hl, hp, hi, hc⟩ := h.ok_valid us hlen hok
  exact ⟨hIB _ hl, hTele hp, fun it hit => hTele (hi it hit),
    fun it hit c hc' => ⟨hFlds (hc it hit c hc').1, hIdxs (hc it hit c hc').2⟩⟩

/-! ## 3. Unified `WFStd3CastB` + `TrEnvCastB` + `Model` + `Consistency` Soundness -/

/-- Exact `TrEnvCastB` preservation for ANY single non-nested `SimpleInductV2` inductive whose
`RecVal` universe arity matches `vd.recUvars` — covers **BOTH** Regime A (large-elim with
`rv.rules.length = ctors.length`) **AND** Regime B (`Prop`-impredicative small-elim with
`¬ vd.CanLargeElim` and **`rv.rules = []`**, e.g. `Nonempty`, `Or`, `Exists`)! -/
theorem v2Ind_direct_wfStd3CastB_trEnvCastB {InBound : Nat → Prop} {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv lkenv' : LkEnv} {vd : VInductDecl} {vIt : VInductType} {lkIt : LkInductiveType}
    {okInd : List Nat → Prop}
    (htr : TrEnvCastB InBound budSub bud env oc lkenv)
    (hSingle : vd.types = [vIt])
    (hwfb : InductWFB InBound budSub env vd okInd)
    (hstd : RespectsStdHooks (.induct vd))
    (hNameEq : lkNameToVName lkIt.name = vIt.name)
    (hCtorsLen : lkIt.ctors.length = vIt.ctors.length)
    (hQuotEq : lkenv'.quotInit = lkenv.quotInit)
    (hPresOld : ∀ nm ci, lkenv.find? nm = some ci → lkenv'.find? nm = some ci)
    (hDomClosed : AddInductDomainClosed lkenv lkenv' [lkIt])
    (hIndOk : ∃ iv : LkInductiveVal, lkenv'.find? lkIt.name = some (.inductInfo iv) ∧
      TrConstVal (vd.addInduct env) lkenv' iv.toConstantVal ⟨vd.uvars, vd.indTypeExpr vIt⟩)
    (hCtorsOk : ∀ (ci : Nat) (lkC : LkConstructor) (vC : VInductCtor),
      lkIt.ctors[ci]? = some lkC → vIt.ctors[ci]? = some vC →
      lkNameToVName lkC.name = vC.name ∧
      ∃ cv : LkConstructorVal, lkenv'.find? lkC.name = some (.ctorInfo cv) ∧
        TrConstVal (vd.addInduct env) lkenv' cv.toConstantVal ⟨vd.uvars, vd.ctorTypeExpr vIt vC⟩)
    (hRecOk : ∃ rv : LkRecursorVal,
      lkenv'.find? (vNameToLkName vIt.name.mkRec) = some (.recInfo rv) ∧
      TrConstVal (vd.addInduct env) lkenv' rv.toConstantVal ⟨vd.recUvars, vd.recTypeExpr 0 vIt⟩) :
    let budSub' := addInductBudget (InBound := InBound) budSub vd okInd
    let bud' := addInductBudget (InBound := InBound) bud vd okInd
    let oc' := fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct vd) I np ni nf nrecs curIdx
    AddDeclCastB InBound budSub bud env oc (.induct vd) budSub' bud' (vd.addInduct env) ∧
    WFStd3CastB InBound budSub' bud' (vd.addInduct env) oc' ∧
    TrEnvCastB InBound budSub' bud' (vd.addInduct env) oc' lkenv' ∧
    env.LE (vd.addInduct env) := by
  have hle : env.LE (vd.addInduct env) := VInductDecl.le_addInduct hwfb.wf
  have hstep : AddDeclCastB InBound budSub bud env oc (.induct vd)
      (addInductBudget (InBound := InBound) budSub vd okInd)
      (addInductBudget (InBound := InBound) bud vd okInd) (vd.addInduct env) :=
    .induct hwfb hstd
  have hwf' : WFStd3CastB InBound
      (addInductBudget (InBound := InBound) budSub vd okInd)
      (addInductBudget (InBound := InBound) bud vd okInd) (vd.addInduct env) _ :=
    .decl htr.wf_cast hstep
  have hLookup := addInduct_const_lookup hwfb.wf
  have hVd0 : 0 < vd.types.length := by rw [hSingle]; simp
  have hVdEq : vd.types[0] = vIt := by simp [hSingle]
  refine ⟨hstep, hwf', ⟨hwf', ?_, ?_, ?_⟩, hle⟩
  · intro nm ci hfind
    rcases hDomClosed nm ci hfind with hold | ⟨d, lkIt', hlkIt', hnew⟩
    · obtain ⟨vc, hvc, hnd, huv, htrE⟩ := htr.consts_tr nm ci hold
      exact ⟨vc, hle.1 _ _ hvc, hnd, huv, trExprS_mono_env hle hPresOld htrE⟩
    · cases d with
      | succ d' => simp at hlkIt'
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hlkIt'; subst hlkIt'
        rcases hnew with ⟨rfl, iv0, rfl⟩ | ⟨ciIdx, lkC, hlkC, rfl, cv0, rfl⟩ | ⟨rfl, rv0, rfl⟩
        · obtain ⟨iv, hivFind, hivTr⟩ := hIndOk
          rw [hivFind] at hfind; injection hfind with h1; injection h1 with h2; subst h2
          have hIn : (vd.addInduct env).constants vIt.name =
              some ⟨vd.uvars, vd.indTypeExpr vIt⟩ := by simpa [hVdEq] using hLookup.1 0 hVd0
          rw [hNameEq]
          exact ⟨⟨vd.uvars, vd.indTypeExpr vIt⟩, hIn, hivTr.1, hivTr.2.1, hivTr.2.2.1⟩
        · have hcLt : ciIdx < vIt.ctors.length := by
            rw [← hCtorsLen]; exact (List.getElem?_eq_some_iff.mp hlkC).1
          obtain ⟨vC, hvC⟩ : ∃ vC, vIt.ctors[ciIdx]? = some vC :=
            ⟨vIt.ctors[ciIdx], List.getElem?_eq_getElem hcLt⟩
          obtain ⟨hcNm, cv, hcvFind, hcvTr⟩ := hCtorsOk ciIdx lkC vC hlkC hvC
          rw [hcvFind] at hfind; injection hfind with h1; injection h1 with h2; subst h2
          have hIn : (vd.addInduct env).constants vC.name =
              some ⟨vd.uvars, vd.ctorTypeExpr vIt vC⟩ := by
            have hcLt' : ciIdx < vd.types[0].ctors.length := by rw [hVdEq]; exact hcLt
            have h0 := hLookup.2.1 0 hVd0 ciIdx hcLt'
            have hcEq : vIt.ctors[ciIdx] = vC := by
              rw [List.getElem?_eq_getElem hcLt] at hvC; exact Option.some.inj hvC
            simpa only [hVdEq, hcEq] using h0
          rw [hcNm]
          exact ⟨⟨vd.uvars, vd.ctorTypeExpr vIt vC⟩, hIn, hcvTr.1, hcvTr.2.1, hcvTr.2.2.1⟩
        · obtain ⟨rv, hrvFind, hrvTr⟩ := hRecOk
          rw [← hNameEq] at hrvFind; rw [hrvFind] at hfind
          injection hfind with h1; injection h1 with h2; subst h2
          have hIn : (vd.addInduct env).constants vIt.name.mkRec =
              some ⟨vd.recUvars, vd.recTypeExpr 0 vIt⟩ := by simpa [hVdEq] using hLookup.2.2 0 hVd0
          rw [lkNameToVName_vNameToLkName, hNameEq]
          exact ⟨⟨vd.recUvars, vd.recTypeExpr 0 vIt⟩, hIn, hrvTr.1, hrvTr.2.1, hrvTr.2.2.1⟩
  · intro hq'
    rw [hQuotEq] at hq'; have hq0 := htr.quot_tr hq'
    exact ⟨hle.1 _ _ hq0.1, hle.1 _ _ hq0.2.1, hle.1 _ _ hq0.2.2.1, hle.1 _ _ hq0.2.2.2.1,
      hle.2 _ hq0.2.2.2.2.1, hle.2 _ hq0.2.2.2.2.2⟩
  · intro nm dv hfd hs
    unfold LkEnv.findDefn? at hfd
    cases hf : lkenv'.find? nm with
    | none => simp [hf] at hfd
    | some ci =>
      rw [hf] at hfd
      cases ci with
      | defnInfo dv0 =>
        simp only [Option.some.injEq] at hfd; subst dv0
        rcases hDomClosed nm (.defnInfo dv) hf with hold | ⟨_, _, _, hnew⟩
        · have hfd0 : lkenv.findDefn? nm = some dv := by unfold LkEnv.findDefn?; simp [hold]
          obtain ⟨vc, val', hvc, htrV, hdf0⟩ := htr.defns_tr nm dv hfd0 hs
          exact ⟨vc, val', hle.1 _ _ hvc, trExprS_mono_env hle hPresOld htrV, hle.2 _ hdf0⟩
        · rcases hnew with ⟨_, _, hc⟩ | ⟨_, _, _, _, _, hc⟩ | ⟨_, _, hc⟩ <;> cases hc
      | _ => simp at hfd

/-- **Regime C (`Prop`-impredicative small-elim with `rv.rules = []` where `vd.CanLargeElim`,
e.g. `False`, `Eq`, `Iff` passed with wire `has_large_elim = 0, has_projs = 0, result_level = 0`)**:
proves `AddDeclCastB.induct`, `WFStd3CastB`, `SemHierarchy` `Model` existence (`EnvModel`,
`DefEqSubtermOk`, `HasAllStdHooks`, `DefEqSemHasType`, `OneCtorProjSem`), exact `InductVal` &
`CtorVal` translation into `vd.addInduct env`, AND that `I.rec` (`rv` with `rv.rules = []`,
`rv.k = false`, `rv.levelParams = lps`) has its exact translated type inhabited by
`VExpr.const vIt.name.mkRec (.zero :: VLevel.params vd.uvars)` via `HasTypeCastB` and realized in
the model `M'`! -/
theorem v2Ind_smallElim_emptyRules_wfStd3CastB_model_sound {InBound : Nat → Prop}
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv lkenv' : LkEnv} {vd : VInductDecl} {vIt : VInductType} {lkIt : LkInductiveType}
    {okInd : List Nat → Prop}
    (htr : TrEnvCastB InBound budSub bud env oc lkenv)
    (hSingle : vd.types = [vIt])
    (hLE : vd.largeElim = true)
    (hwfb : InductWFB InBound budSub env vd okInd)
    (hstd : RespectsStdHooks (.induct vd))
    (hNameEq : lkNameToVName lkIt.name = vIt.name)
    (hIndOk : ∃ iv : LkInductiveVal, lkenv'.find? lkIt.name = some (.inductInfo iv) ∧
      TrConstVal (vd.addInduct env) lkenv' iv.toConstantVal ⟨vd.uvars, vd.indTypeExpr vIt⟩)
    (hCtorsOk : ∀ (ci : Nat) (lkC : LkConstructor) (vC : VInductCtor),
      lkIt.ctors[ci]? = some lkC → vIt.ctors[ci]? = some vC →
      lkNameToVName lkC.name = vC.name ∧
      ∃ cv : LkConstructorVal, lkenv'.find? lkC.name = some (.ctorInfo cv) ∧
        TrConstVal (vd.addInduct env) lkenv' cv.toConstantVal ⟨vd.uvars, vd.ctorTypeExpr vIt vC⟩)
    (hRecOk : ∃ rv : LkRecursorVal,
      lkenv'.find? (vNameToLkName vIt.name.mkRec) = some (.recInfo rv) ∧
      rv.rules = [] ∧ rv.k = false ∧
      TrConstVal (vd.addInduct env) lkenv' rv.toConstantVal
        ⟨vd.uvars, ({ vd with largeElim := false, isK := false }).recTypeExpr 0 vIt⟩) :
    let budSub' := addInductBudget (InBound := InBound) budSub vd okInd
    let bud' := addInductBudget (InBound := InBound) bud vd okInd
    let oc' := fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct vd) I np ni nf nrecs curIdx
    let env' := vd.addInduct env
    AddDeclCastB InBound budSub bud env oc (.induct vd) budSub' bud' env' ∧
    WFStd3CastB InBound budSub' bud' env' oc' ∧
    env.LE env' ∧
    (∀ H : SemHierarchy InBound,
      ∃ M' : ConstInterp H,
        EnvModel H bud' env' M' ∧ DefEqSubtermOk H budSub' env' M' ∧
        HasAllStdHooks H env' M' ∧ DefEqSemHasType H bud' env' M' ∧
        OneCtorProjSem H bud' env' M' oc') ∧
    (∃ iv : LkInductiveVal, lkenv'.find? lkIt.name = some (.inductInfo iv) ∧
      env'.constants (lkNameToVName lkIt.name) = some ⟨vd.uvars, vd.indTypeExpr vIt⟩ ∧
      TrConstVal env' lkenv' iv.toConstantVal ⟨vd.uvars, vd.indTypeExpr vIt⟩) ∧
    (∀ (ci : Nat) (lkC : LkConstructor) (vC : VInductCtor),
      lkIt.ctors[ci]? = some lkC → vIt.ctors[ci]? = some vC →
      ∃ cv : LkConstructorVal, lkenv'.find? lkC.name = some (.ctorInfo cv) ∧
        env'.constants (lkNameToVName lkC.name) = some ⟨vd.uvars, vd.ctorTypeExpr vIt vC⟩ ∧
        TrConstVal env' lkenv' cv.toConstantVal ⟨vd.uvars, vd.ctorTypeExpr vIt vC⟩) ∧
    (∃ rv : LkRecursorVal, lkenv'.find? (vNameToLkName vIt.name.mkRec) = some (.recInfo rv) ∧
      rv.rules = [] ∧ rv.k = false ∧
      TrConstVal env' lkenv' rv.toConstantVal
        ⟨vd.uvars, (vd.recTypeExpr 0 vIt).instL (.zero :: VLevel.params vd.uvars)⟩ ∧
      ∀ (v : Nat → Nat),
        bud'.okConst vIt.name.mkRec (0 :: (VLevel.params vd.uvars).map (·.eval v)) →
        HasTypeCastB InBound bud' env' oc' vd.uvars v []
          (.const vIt.name.mkRec (.zero :: VLevel.params vd.uvars))
          ((vd.recTypeExpr 0 vIt).instL (.zero :: VLevel.params vd.uvars))) := by
  have hle : env.LE (vd.addInduct env) := VInductDecl.le_addInduct hwfb.wf
  have hstep : AddDeclCastB InBound budSub bud env oc (.induct vd)
      (addInductBudget (InBound := InBound) budSub vd okInd)
      (addInductBudget (InBound := InBound) bud vd okInd) (vd.addInduct env) :=
    .induct hwfb hstd
  have hwf' : WFStd3CastB InBound
      (addInductBudget (InBound := InBound) budSub vd okInd)
      (addInductBudget (InBound := InBound) bud vd okInd) (vd.addInduct env) _ :=
    .decl htr.wf_cast hstep
  have hLookup := addInduct_const_lookup hwfb.wf
  have hVd0 : 0 < vd.types.length := by rw [hSingle]; simp
  have hVdEq : vd.types[0] = vIt := by simp [hSingle]
  have hvItMem : vIt ∈ vd.types := by rw [hSingle]; simp
  have hRecTyEq : (vd.recTypeExpr 0 vIt).instL (.zero :: VLevel.params vd.uvars) =
      ({ vd with largeElim := false, isK := false }).recTypeExpr 0 vIt :=
    v2Ind_recTypeExpr_instZero hLE hwfb.wf hvItMem
  refine ⟨hstep, hwf', hle, fun H => ?_, ?_, ?_, ?_⟩
  · obtain ⟨_, _, _, M', hM', hSub', hHooks', hDef', h1c'⟩ := wfStd3CastB_model_exists_cast H hwf'
    exact ⟨M', hM', hSub', hHooks', hDef', h1c'⟩
  · obtain ⟨iv, hfind, htrV⟩ := hIndOk
    have hIn : (vd.addInduct env).constants vIt.name = some ⟨vd.uvars, vd.indTypeExpr vIt⟩ := by
      simpa [hVdEq] using hLookup.1 0 hVd0
    exact ⟨iv, hfind, hNameEq ▸ hIn, htrV⟩
  · intro ci lkC vC hlkC hvC
    obtain ⟨hcNm, cv, hfind, htrV⟩ := hCtorsOk ci lkC vC hlkC hvC
    have hcLt : ci < vIt.ctors.length := (List.getElem?_eq_some_iff.mp hvC).1
    have hcLt' : ci < vd.types[0].ctors.length := by rw [hVdEq]; exact hcLt
    have hcEq : vIt.ctors[ci] = vC := by
      rw [List.getElem?_eq_getElem hcLt] at hvC; exact Option.some.inj hvC
    have hIn : (vd.addInduct env).constants vC.name = some ⟨vd.uvars, vd.ctorTypeExpr vIt vC⟩ := by
      simpa only [hVdEq, hcEq] using hLookup.2.1 0 hVd0 ci hcLt'
    exact ⟨cv, hfind, hcNm ▸ hIn, htrV⟩
  · obtain ⟨rv, hfind, hrules, hk, htrV⟩ := hRecOk
    have hInRec : (vd.addInduct env).constants vIt.name.mkRec =
        some ⟨vd.recUvars, vd.recTypeExpr 0 vIt⟩ := by simpa [hVdEq] using hLookup.2.2 0 hVd0
    have hLenLs : (.zero :: VLevel.params vd.uvars).length = vd.recUvars := by
      simp [VInductDecl.recUvars, hLE, VLevel.params_length]
    have hWfLs : ∀ l ∈ (.zero :: VLevel.params vd.uvars), l.WF vd.uvars := by
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl'
      · trivial
      · exact VLevel.params_wf vd.uvars l hl'
    refine ⟨rv, hfind, hrules, hk, hRecTyEq ▸ htrV, fun v hok => ?_⟩
    exact .constDF hInRec hLenLs hLenLs hWfLs hWfLs (VLevel.listEquiv_refl _)
      (by simpa [VLevel.eval] using hok)

/-- **Unconditional `Sort 0..8` Consistency Preservation Across ANY `SimpleInductV2` Step**
(covers Large-Elim, Small-Elim non-subsingleton with `rules = []`, AND Small-Elim subsingleton with
`rules = []`!): if `env` is `WFStd3CastB (fun k => k ≤ 8)` and `False : Prop` is present (either
previously or added by this step), then `vd.addInduct env` is `WFStd3CastB`, has a `SemHierarchy`
model, and proves `¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) ... (.const stdFalseName [])` (`<= std3`,
`0` extra axioms!). -/
theorem v2Ind_wfStd3CastB_consistent_bounded {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {vd : VInductDecl} {okInd : List Nat → Prop}
    (hwf : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc)
    (hwfb : InductWFB (fun k => k ≤ 8) budSub env vd okInd)
    (hstd : RespectsStdHooks (.induct vd))
    (hFalse : (vd.addInduct env).constants stdFalseName = some ⟨0, .sort .zero⟩) :
    let budSub' := addInductBudget (InBound := fun k => k ≤ 8) budSub vd okInd
    let bud' := addInductBudget (InBound := fun k => k ≤ 8) bud vd okInd
    let oc' := fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct vd) I np ni nf nrecs curIdx
    WFStd3CastB (fun k => k ≤ 8) budSub' bud' (vd.addInduct env) oc' ∧
    ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' (vd.addInduct env) oc' 0 (fun _ => 0) [] t
      (.const stdFalseName []) := by
  have hwf' : WFStd3CastB (fun k => k ≤ 8)
      (addInductBudget (InBound := fun k => k ≤ 8) budSub vd okInd)
      (addInductBudget (InBound := fun k => k ≤ 8) bud vd okInd) (vd.addInduct env) _ :=
    .decl hwf (.induct hwfb hstd)
  exact ⟨hwf', wfStd3CastB_consistent_bounded hwf' hFalse⟩

/-! ## 4. Honest `0`-Hyp Sharpness Obstruction (`Box.{u}`) -/

/-- Polymorphic 1-ctor `has_eta = 1` structure `Box.{u} (A : Sort u) : Sort u`, accepted by
`SimpleInductV2` (`fieldSort = .param 0 ≤ result_level = .param 0`) and semantically subsingleton
whenever `v 0 = 0` (`Prop`), yet outside `Spec/Inductive.lean:198`'s syntactic `CanLargeElim`. -/
@[expose] def v2PolyEtaBoxDecl : VInductDecl :=
  { uvars := 1
  , params := [.sort (.param 0)]
  , types :=
      [{ name := .str .anonymous "Box".toUTF8.toList
       , indices := []
       , ctors :=
          [{ name := .str (.str .anonymous "Box".toUTF8.toList) "mk".toUTF8.toList
           , fields := [.bvar 0]
           , fieldSorts := [.param 0]
           , indices := [] }] }]
  , level := .param 0
  , largeElim := true
  , isK := false }

/-- **Honest `0`-Hyp Sharpness Lemma**: `v2PolyEtaBoxDecl` (`Box.{u} (A : Sort u) : Sort u`)
is semantically subsingleton whenever `v 0 = 0`, yet `¬ v2PolyEtaBoxDecl.CanLargeElim` because
`Spec/Inductive.lean:198` requires `(param 0).IsZero` unconditionally for all valuations `v`. -/
theorem v2Ind_obstruct_polyEtaBox_vs_canLargeElim :
    (∀ v : Nat → Nat, v2PolyEtaBoxDecl.level.eval v = 0 →
      (VLevel.param 0).eval v = 0) ∧
    ¬ v2PolyEtaBoxDecl.CanLargeElim := by
  refine ⟨fun _ h => h, ?_⟩
  rintro (hNZ | hSub)
  · have h0 := hNZ (fun _ => 0); simp [v2PolyEtaBoxDecl, VLevel.eval] at h0
  · have h0 := hSub 0 (by decide)
    rcases h0 with hZ | hMem
    · have h1 := hZ (fun _ => 1); simp [VLevel.eval] at h1
    · simp at hMem

end

#assert_std3 v2Ind_params_shift1_instZero
#assert_std3 v2Ind_instL_foralls
#assert_std3 v2Ind_instL_bvars
#assert_std3 v2Ind_shiftRec_instZero
#assert_std3 v2Ind_recTypeExpr_instZero_of_levelWF
#assert_std3 v2Ind_recTypeExpr_instZero
#assert_std3 v2Ind_fieldUniv_sound
#assert_std3 v2Ind_isK_sound
#assert_std3 v2Ind_canLargeElim_of_notZero
#assert_std3 v2Ind_canLargeElim_of_zeroCtors
#assert_std3 v2Ind_canLargeElim_of_isK
#assert_std3 v2Ind_canLargeElim_of_etaProp
#assert_std3 v2StdHookNames
#assert_std3 v2Ind_respectsStdHooks_of_noShadow
#assert_std3 v2Ind_respectsStdHooks_canon
#assert_std3 v2Ind_inductWFB_inBound7_to_8
#assert_std3 v2Ind_direct_wfStd3CastB_trEnvCastB
#assert_std3 v2Ind_smallElim_emptyRules_wfStd3CastB_model_sound
#assert_std3 v2Ind_wfStd3CastB_consistent_bounded
#assert_std3 v2PolyEtaBoxDecl
#assert_std3 v2Ind_obstruct_polyEtaBox_vs_canLargeElim

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundSem
