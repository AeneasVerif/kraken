/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Per-Valuation Monomorphization (`SingleFile/UnivV2SimpleIndExtractMono`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`maxHeartbeats`, ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`) per-valuation
monomorphization reduction connecting non-recursive `v2CanLargeElimSem` inductives (including
polymorphic `Box.{u}`) to `InductWFB`:

1. **`v2DeclMono_inductWFB`**:
   - Proves that for ANY non-recursive `v2InductWFBSem` declaration with `v2NonRecEnvTyped`,
     `decl.largeElim = true`, and `¬ decl.CanLargeElim`, at EVERY valid valuation `us`,
     `v2DeclMono decl us` satisfies literal `InductWFB InBound bud env (v2DeclMono decl us)
     (fun ws => ws = [])`.
2. **Exact `H.Val` Interpretation Equalities**:
   - `v2DeclMono_indFamilyX_eq`, `v2DeclMono_addIndTypesInterp_eq`, and
     `v2DeclMono_addCtorsInterp_eq` here; the recursor equality
     `v2DeclMono_addInductInterp_rec_eq` (using `propNode_subsingleton_of_canLargeElimSem` on the
     `Prop` branch and leaf `recValidNode` on the `Type` branch) lives in
     `UnivV2SimpleIndExtractMonoRec.lean`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractMono

open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractBase

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SimpleIndExtractMono leaked arch imports: {arch.toList}"

public section

/-! ## 1. Level-Instantiation & `v2DeclMono_inductWFB` -/

theorem v2Level_inst_ofNat_eval (us : List Nat) (w : Nat → Nat) (l : VLevel) :
    (l.inst (us.map v2LevelOfNat)).eval w = l.eval (fun i => us.getD i 0) := by
  rw [VLevel.eval_inst]
  have hfn : (fun i => ((us.map v2LevelOfNat).getD i .zero).eval w) = fun i => us.getD i 0 := by
    funext i; simp only [List.getD, List.getElem?_map]
    cases us[i]? with | none => rfl | some n => exact v2LevelOfNat_eval w n
  rw [hfn]

theorem v2Level_inst_ofNat_wf (U : Nat) (us : List Nat) (l : VLevel) :
    (l.inst (us.map v2LevelOfNat)).WF U := by
  induction l with
  | zero => trivial
  | succ _ ih => exact ih
  | max _ _ iha ihb | imax _ _ iha ihb => exact ⟨iha, ihb⟩
  | param i =>
    simp only [VLevel.inst, List.getD, List.getElem?_map]
    cases us[i]? with | none => trivial | some n => exact v2LevelOfNat_wf U n

theorem v2DeclMono_hasIndOcc (decl : VInductDecl) (us : List Nat) (e : VExpr) :
    (v2DeclMono decl us).hasIndOcc (e.instL (us.map v2LevelOfNat)) = decl.hasIndOcc e := by
  unfold VInductDecl.hasIndOcc; rw [hasConst_instL]
  have hNames : (v2DeclMono decl us).indNames = decl.indNames := by
    simp [VInductDecl.indNames, v2DeclMono, List.map_map]
  rw [hNames]

theorem v2DeclMono_isRec_false {decl : VInductDecl} (us : List Nat)
    (hNR : decl.isRec = false) : (v2DeclMono decl us).isRec = false := by
  unfold VInductDecl.isRec at hNR ⊢
  rw [List.any_eq_false] at hNR ⊢
  intro it hit
  obtain ⟨it0, hit0, rfl⟩ := List.mem_map.mp hit
  have h1 := hNR it0 hit0
  rw [Bool.not_eq_true, List.any_eq_false] at h1 ⊢
  intro c hc
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  have h2 := h1 c0 hc0
  rw [Bool.not_eq_true, List.any_eq_false] at h2 ⊢
  intro f hf
  obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hf
  rw [v2DeclMono_hasIndOcc]; exact h2 f0 hf0

theorem v2DeclMono_allDeclaredNames (decl : VInductDecl) (us : List Nat) :
    (v2DeclMono decl us).allDeclaredNames = decl.allDeclaredNames := by
  simp [VInductDecl.allDeclaredNames, v2DeclMono, List.map_map,
    List.flatMap_map, Function.comp_def]

private theorem v2IsDefEqB_instL {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U U' : Nat} {v' : Nat → Nat} {ls : List VLevel} (hlwf : ∀ l ∈ ls, l.WF U')
    {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : IsDefEqB InBound bud env U (fun i => (ls.getD i .zero).eval v') Γ e1 e2 A) :
    IsDefEqB InBound bud env U' v' (Γ.map (·.instL ls)) (e1.instL ls) (e2.instL ls)
      (A.instL ls) := by
  let v := fun i => (ls.getD i .zero).eval v'
  have hEv : ∀ l : VLevel, (l.inst ls).eval v' = l.eval v := fun l => VLevel.eval_inst v' ls l
  have hWf : ∀ l : VLevel, (l.inst ls).WF U' := fun l => by
    induction l with
    | zero => trivial | succ _ ih => exact ih
    | max _ _ iha ihb | imax _ _ iha ihb => exact ⟨iha, ihb⟩
    | param i =>
      simp only [VLevel.inst, List.getD]
      cases hget : ls[i]? with
      | none => trivial | some a => exact hlwf a (List.mem_of_getElem? hget)
  have hMapEv : ∀ xs : List VLevel, (xs.map (VLevel.inst ls)).map (VLevel.eval v') =
      xs.map (VLevel.eval v) := fun xs => by
    rw [List.map_map]; apply List.map_congr_left; intro l _; exact hEv l
  have hEquiv : ∀ {a b : VLevel}, a.Equiv b → (a.inst ls).Equiv (b.inst ls) :=
    fun heq w => by rw [VLevel.eval_inst, VLevel.eval_inst]; exact heq _
  have hLEq : ∀ {xs ys : List VLevel}, VLevel.ListEquiv xs ys →
      VLevel.ListEquiv (xs.map (VLevel.inst ls)) (ys.map (VLevel.inst ls)) := by
    intro xs ys hq; induction hq with
    | nil => exact .nil | cons h1 _ ih => exact .cons (hEquiv h1) ih
  have hLk : ∀ {Δ i T}, VLookup Δ i T → VLookup (Δ.map (·.instL ls)) i (T.instL ls) := by
    intro Δ i T hl; induction hl with
    | zero => simpa [VExpr.instL_liftN] using VLookup.zero
    | succ _ ih => simpa [VExpr.instL_liftN] using VLookup.succ ih
  induction h with
  | bvar hl => exact .bvar (hLk hl)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF _ _ heq hB => exact .sortDF (hWf _) (hWf _) (hEquiv heq) (by rw [hEv]; exact hB)
  | constDF hc hl1 hl2 _ _ heq hok =>
    rw [VExpr.instL_instL]
    exact .constDF hc (by simpa using hl1) (by simpa using hl2)
      (fun _ hm => by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm; exact hWf a)
      (fun _ hm => by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm; exact hWf a)
      (hLEq heq) (by rw [hMapEv]; exact hok)
  | appDF _ _ ihf iha => rw [VExpr.instL_inst]; exact .appDF ihf iha
  | lamDF hB _ _ ihA ihb => exact .lamDF (by rw [hEv]; exact hB) ihA ihb
  | forallEDF hB1 hB2 _ _ ihA ihB =>
    exact .forallEDF (by rw [hEv]; exact hB1) (by rw [hEv]; exact hB2) ihA ihB
  | defeq hB _ _ ihAB ihe => exact .defeq (by rw [hEv]; exact hB) ihAB ihe
  | beta hB _ _ _ ihA ihb iha =>
    rw [VExpr.instL_inst, VExpr.instL_inst]; exact .beta (by rw [hEv]; exact hB) ihA ihb iha
  | eta hB _ _ ihf ihA =>
    simpa [VExpr.instL, VExpr.instL_liftN] using .eta (by rw [hEv]; exact hB) ihf ihA
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | extra hdf hl _ hok =>
    rw [VExpr.instL_instL, VExpr.instL_instL, VExpr.instL_instL]
    exact .extra hdf (by simpa using hl)
      (fun _ hm => by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm; exact hWf a)
      (by rw [hMapEv]; exact hok)

private theorem isDefEqB_addIndTypes_of_fresh {InBound : Nat → Prop} {bud : VBudget}
    {env : Spec.VEnv} {decl : VInductDecl} {okInd : List Nat → Prop}
    (hFresh : ∀ it ∈ decl.types, env.constants it.name = none)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqB InBound bud env U v Γ e1 e2 T) :
    IsDefEqB InBound (addIndTypesBudget bud decl okInd) (decl.addIndTypes env) U v Γ e1 e2 T := by
  have hconst : ∀ c ci, env.constants c = some ci →
      (decl.addIndTypes env).constants c = some ci ∧ decl.indNames.contains c = false := by
    intro c ci hc
    have hno : decl.indNames.contains c = false := by
      cases h0 : decl.indNames.contains c with
      | false => rfl
      | true =>
        obtain ⟨it, hit, hEq⟩ := List.mem_map.mp (List.contains_iff_mem.mp h0)
        rw [← hEq, hFresh it hit] at hc; cases hc
    have hLk : ∀ (ts : List VInductType) (acc : Spec.VEnv),
        (∀ it ∈ ts, it.name ≠ c) →
        (ts.foldl (fun a it => a.addConstRaw it.name ⟨decl.uvars, decl.indTypeExpr it⟩)
          acc).constants c = acc.constants c := by
      intro ts; induction ts with
      | nil => intro _ _; rfl
      | cons it r ih =>
        intro acc hne
        rw [List.foldl_cons, ih _ (fun x hx => hne x (List.mem_cons_of_mem _ hx))]
        simp [Spec.VEnv.addConstRaw, Ne.symm (hne it List.mem_cons_self)]
    have hne : ∀ it ∈ decl.types, it.name ≠ c := fun it hit hEq => by
      have : decl.indNames.contains c = true :=
        List.contains_iff_mem.mpr (List.mem_map.mpr ⟨it, hit, hEq⟩)
      rw [hno] at this; cases this
    exact ⟨by rw [VInductDecl.addIndTypes, hLk decl.types env hne, hc], hno⟩
  have hdef : ∀ df, env.defeqs df → (decl.addIndTypes env).defeqs df := by
    intro df hdf; unfold VInductDecl.addIndTypes
    have hGo : ∀ (ts : List VInductType) (acc : Spec.VEnv), acc.defeqs df →
        (ts.foldl (fun a it => a.addConstRaw it.name ⟨decl.uvars, decl.indTypeExpr it⟩)
          acc).defeqs df := by
      intro ts; induction ts with
      | nil => intro _ h0; exact h0 | cons _ _ ih => intro _ h0; exact ih _ h0
    exact hGo decl.types env hdf
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq hB => exact .sortDF h1 h2 heq hB
  | constDF hc h1 h2 hw1 hw2 heq hok =>
    obtain ⟨hc', hno⟩ := hconst _ _ hc
    exact .constDF hc' h1 h2 hw1 hw2 heq (by dsimp only [addIndTypesBudget]; rw [hno]; exact hok)
  | appDF _ _ ih1 ih2 => exact .appDF ih1 ih2
  | lamDF hB _ _ ih1 ih2 => exact .lamDF hB ih1 ih2
  | forallEDF hB1 hB2 _ _ ih1 ih2 => exact .forallEDF hB1 hB2 ih1 ih2
  | defeq hB _ _ ih1 ih2 => exact .defeq hB ih1 ih2
  | beta hB _ _ _ ih1 ih2 ih3 => exact .beta hB ih1 ih2 ih3
  | eta hB _ _ ih1 ih2 => exact .eta hB ih1 ih2
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel ih1 ih2 ih3
  | extra hd hl hw hok => exact .extra (hdef _ hd) hl hw hok

private theorem vTelescopeWF_instL {env : Spec.VEnv} {U U' : Nat} {ls : List VLevel}
    (hlwf : ∀ l ∈ ls, l.WF U') :
    ∀ {Γ tele : List VExpr}, VTelescopeWF env U Γ tele →
      VTelescopeWF env U' (Γ.map (·.instL ls)) (tele.map (·.instL ls))
  | _, _, .nil => .nil
  | _, _, .cons hA hrest => .cons (VEnv.IsDefEq.instL hlwf hA) (vTelescopeWF_instL hlwf hrest)

private theorem vTelescopeWFB_instL {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U U' : Nat} {v' : Nat → Nat} {ls : List VLevel} (hlwf : ∀ l ∈ ls, l.WF U') :
    ∀ {Γ tele : List VExpr},
      VTelescopeWFB InBound bud env U (fun i => (ls.getD i .zero).eval v') Γ tele →
      VTelescopeWFB InBound bud env U' v' (Γ.map (·.instL ls)) (tele.map (·.instL ls))
  | _, _, .nil => .nil
  | _, _, .cons hBu hA hrest =>
    .cons (by rw [VLevel.eval_inst]; exact hBu) (v2IsDefEqB_instL hlwf hA)
      (vTelescopeWFB_instL hlwf hrest)

private theorem instL_instList (ls : List VLevel) (e : VExpr) (es : List VExpr) :
    (e.instList es).instL ls = (e.instL ls).instList (es.map (·.instL ls)) := by
  induction es generalizing e with
  | nil => rfl
  | cons x xs ih => simp only [VExpr.instList, List.map_cons, ih, VExpr.instL_inst, List.length_map]

private theorem instL_bvars_m (ls : List VLevel) :
    ∀ (n k : Nat), (VExpr.bvars n k).map (·.instL ls) = VExpr.bvars n k
  | 0, _ => rfl
  | n + 1, k => by simp [VExpr.bvars, VExpr.instL, instL_bvars_m ls n k]

private theorem vIndexArgsWF_instL {env : Spec.VEnv} {U U' P F : Nat} {ls : List VLevel}
    (hlwf : ∀ l ∈ ls, l.WF U') :
    ∀ {Γ prev args tele : List VExpr}, VIndexArgsWF env U P F Γ prev args tele →
      VIndexArgsWF env U' P F (Γ.map (·.instL ls)) (prev.map (·.instL ls))
        (args.map (·.instL ls)) (tele.map (·.instL ls))
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons ha hrest => by
    have h1 := VEnv.IsDefEq.instL hlwf ha
    rw [instL_instList, List.map_append, instL_bvars_m] at h1
    exact .cons h1 (by simpa [List.map_append] using vIndexArgsWF_instL hlwf hrest)

private theorem vIndexArgsWFB_instL {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U U' P F : Nat} {v' : Nat → Nat} {ls : List VLevel} (hlwf : ∀ l ∈ ls, l.WF U') :
    ∀ {Γ prev args tele : List VExpr},
      VIndexArgsWFB InBound bud env U P F (fun i => (ls.getD i .zero).eval v') Γ prev args tele →
      VIndexArgsWFB InBound bud env U' P F v' (Γ.map (·.instL ls)) (prev.map (·.instL ls))
        (args.map (·.instL ls)) (tele.map (·.instL ls))
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons ha hrest => by
    have h1 := v2IsDefEqB_instL hlwf ha
    rw [instL_instList, List.map_append, instL_bvars_m] at h1
    exact .cons h1 (by simpa [List.map_append] using vIndexArgsWFB_instL hlwf hrest)

private theorem vCtorFieldsWF_mono_nonRec {decl : VInductDecl} {env : Spec.VEnv} {us : List Nat}
    (hFresh : ∀ nm ∈ decl.allDeclaredNames, env.constants nm = none) :
    let ls := us.map v2LevelOfNat
    let dm := v2DeclMono decl us
    ∀ {fi Γ fs sorts},
      (∀ f ∈ fs, decl.hasIndOcc f = false) →
      VCtorFieldsWF decl env fi Γ fs sorts →
      VCtorFieldsWF dm (dm.addIndTypes env) fi (Γ.map (·.instL ls))
        (fs.map (·.instL ls)) (sorts.map (·.inst ls)) := by
  intro ls dm
  have hLw0 : ∀ l ∈ ls, l.WF 0 := fun l hl => by
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hl; exact v2LevelOfNat_wf 0 n
  have hFrM : ∀ nm ∈ dm.allDeclaredNames, env.constants nm = none := by
    rw [v2DeclMono_allDeclaredNames]; exact hFresh
  have hLeEnv : env.LE (dm.addIndTypes env) := by
    have hGo : ∀ (ts : List VInductType) (e : Spec.VEnv),
        (∀ it ∈ ts, env.constants it.name = none) →
        (∀ nm c, env.constants nm = some c → e.constants nm = some c) →
        (∀ nm c, env.constants nm = some c →
          (ts.foldl (fun acc it => acc.addConstRaw it.name ⟨dm.uvars, dm.indTypeExpr it⟩)
            e).constants nm = some c) := by
      intro ts; induction ts with
      | nil => intro e _ he; exact he
      | cons it r ih =>
        intro e hfr he; apply ih _ (fun it' hit' => hfr it' (List.mem_cons_of_mem _ hit'))
        intro nm c hnm
        by_cases hEq : nm = it.name
        · subst hEq; rw [hfr it List.mem_cons_self] at hnm; cases hnm
        · simp [Spec.VEnv.addConstRaw, hEq, he nm c hnm]
    refine ⟨hGo dm.types env (fun it hit => hFrM it.name (by
      simp only [VInductDecl.allDeclaredNames, List.mem_append]
      exact Or.inl (Or.inl (List.mem_map.mpr ⟨it, hit, rfl⟩)))) (fun _ _ h => h), ?_⟩
    have hDef : ∀ (ts : List VInductType) (e : Spec.VEnv),
        (ts.foldl (fun acc it => acc.addConstRaw it.name ⟨dm.uvars, dm.indTypeExpr it⟩) e).defeqs =
        e.defeqs := by
      intro ts; induction ts with | nil => intro _; rfl | cons _ _ ih => intro e; exact ih _
    intro df hdf; rw [VInductDecl.addIndTypes, hDef]; exact hdf
  intro fi Γ fs sorts hno hcf
  induction hcf with
  | nil => exact .nil
  | @cons fi0 Γ0 F rest u us0 _ hle hFty _ _ ih =>
    have hnoF := hno F List.mem_cons_self
    have hnoR : ∀ f ∈ rest, decl.hasIndOcc f = false := fun f hf =>
      hno f (List.mem_cons_of_mem _ hf)
    have hleM : (u.inst ls).LE dm.level ∨ dm.level.IsZero := by
      rcases hle with h1 | h0
      · left; intro w; dsimp only [dm, v2DeclMono, ls]
        rw [v2Level_inst_ofNat_eval, v2Level_inst_ofNat_eval]; exact h1 _
      · right; intro w; dsimp only [dm, v2DeclMono, ls]
        rw [v2Level_inst_ofNat_eval]; exact h0 _
    have hTy2 := VEnv.IsDefEq.mono_env hLeEnv (VEnv.IsDefEq.instL hLw0 hFty)
    have hPos : dm.IsPosField fi0 (F.instL ls) := Or.inl (by rw [v2DeclMono_hasIndOcc]; exact hnoF)
    exact .cons (v2Level_inst_ofNat_wf 0 us u) hleM hTy2 hPos (ih hnoR)

private theorem vCtorFieldsWFB_mono_nonRec {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {decl : VInductDecl} {us : List Nat}
    (hFresh : ∀ nm ∈ decl.allDeclaredNames, env.constants nm = none) :
    let ls := us.map v2LevelOfNat
    let dm := v2DeclMono decl us
    let budInd := addIndTypesBudget bud dm (fun ws => ws = [])
    ∀ {fi Γ fs sorts},
      (∀ f ∈ fs, decl.hasIndOcc f = false) →
      VCtorFieldsWFB InBound bud decl env (fun i => us.getD i 0) fi Γ fs sorts →
      VCtorFieldsWFB InBound budInd dm (dm.addIndTypes env) (fun _ => 0) fi
        (Γ.map (·.instL ls)) (fs.map (·.instL ls)) (sorts.map (·.inst ls)) := by
  intro ls dm budInd
  have hLw0 : ∀ l ∈ ls, l.WF 0 := fun l hl => by
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hl; exact v2LevelOfNat_wf 0 n
  have hFrM : ∀ nm ∈ dm.allDeclaredNames, env.constants nm = none := by
    rw [v2DeclMono_allDeclaredNames]; exact hFresh
  have hFrI : ∀ it ∈ dm.types, env.constants it.name = none := fun it hit => hFrM it.name (by
    simp only [VInductDecl.allDeclaredNames, List.mem_append]
    exact Or.inl (Or.inl (List.mem_map.mpr ⟨it, hit, rfl⟩)))
  have hEvFn : (fun i => (ls.getD i .zero).eval (fun _ => 0)) = fun i => us.getD i 0 := by
    funext i; simp only [ls, List.getD, List.getElem?_map]
    cases us[i]? with | none => rfl | some n => exact v2LevelOfNat_eval _ n
  intro fi Γ fs sorts hno hcf
  induction hcf with
  | nil => exact .nil
  | @cons fi0 Γ0 F rest u us0 _ hle hBu hFty _ _ ih =>
    have hnoF := hno F List.mem_cons_self
    have hnoR : ∀ f ∈ rest, decl.hasIndOcc f = false := fun f hf =>
      hno f (List.mem_cons_of_mem _ hf)
    have hleM : (u.inst ls).LE dm.level ∨ dm.level.IsZero := by
      rcases hle with h1 | h0
      · left; intro w; dsimp only [dm, v2DeclMono, ls]
        rw [v2Level_inst_ofNat_eval, v2Level_inst_ofNat_eval]; exact h1 _
      · right; intro w; dsimp only [dm, v2DeclMono, ls]
        rw [v2Level_inst_ofNat_eval]; exact h0 _
    have hFty' : HasTypeB InBound bud env decl.uvars (fun i => (ls.getD i .zero).eval (fun _ => 0))
        Γ0 F (.sort u) := by rw [hEvFn]; exact hFty
    have hTy2 := isDefEqB_addIndTypes_of_fresh (okInd := fun ws => ws = []) hFrI
      (v2IsDefEqB_instL hLw0 hFty')
    have hPos : dm.IsPosField fi0 (F.instL ls) := Or.inl (by rw [v2DeclMono_hasIndOcc]; exact hnoF)
    exact .cons (v2Level_inst_ofNat_wf 0 us u) hleM (by rw [v2Level_inst_ofNat_eval]; exact hBu)
      hTy2 hPos (ih hnoR)

/-- **Per-Valuation Monomorphization `InductWFB` Theorem**: for ANY non-recursive `v2InductWFBSem`
declaration with `decl.largeElim = true`, `¬ decl.CanLargeElim`, and `v2NonRecEnvTyped`, at EVERY
valid valuation `us`, `v2DeclMono decl us` satisfies literal `InductWFB`! -/
theorem v2DeclMono_inductWFB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {decl : VInductDecl} {okInd : List Nat → Prop} {us : List Nat}
    (hwfbSem : v2InductWFBSem InBound bud env decl okInd)
    (hNR : v2NonRecEnvTyped InBound bud env decl okInd)
    (hle : decl.largeElim = true) (hNo : ¬ decl.CanLargeElim)
    (hlen : us.length = decl.uvars) (hok : okInd us) :
    InductWFB InBound bud env (v2DeclMono decl us) (fun ws => ws = []) := by
  let ls := us.map v2LevelOfNat
  let dm := v2DeclMono decl us
  have hLw0 : ∀ l ∈ ls, l.WF 0 := fun l hl => by
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hl; exact v2LevelOfNat_wf 0 n
  have hSem := hwfbSem.1.2.2.2.2.2.2.2.1 hle
  obtain ⟨it, c, hts, hcs, hFne, hNotK⟩ := v2NotCanLargeElim_shape hSem hNo
  have hIsK : decl.isK = false := by
    cases hk : decl.isK with
    | false => rfl
    | true => exact False.elim (hNotK (hwfbSem.1.2.2.2.2.2.2.2.2.1.mp hk))
  have hEvFn : (fun i => (ls.getD i .zero).eval (fun _ => 0)) = fun i => us.getD i 0 := by
    funext i; simp only [ls, List.getD, List.getElem?_map]
    cases us[i]? with | none => rfl | some n => exact v2LevelOfNat_eval _ n
  have hCanM : dm.CanLargeElim := by
    by_cases h0 : decl.level.eval (fun i => us.getD i 0) = 0
    · right
      have hM := hSem (fun i => us.getD i 0) h0
      rw [hts] at hM; dsimp only at hM; rw [hcs] at hM; dsimp only at hM
      simp only [dm, v2DeclMono, hts, hcs, List.map_cons, List.map_nil]
      intro i hi
      have hi' : i < c.fields.length := by simpa using hi
      rcases hM i hi' with hz | hmem
      · left; intro w
        by_cases hiS : i < c.fieldSorts.length
        · rw [List.getD, List.getElem?_map, List.getElem?_eq_getElem hiS, Option.map_some,
            Option.getD_some, v2Level_inst_ofNat_eval]
          have hget : c.fieldSorts.getD i .zero = c.fieldSorts[i]'hiS := by
            rw [List.getD, List.getElem?_eq_getElem hiS, Option.getD_some]
          rw [← hget]; exact hz
        · have hnone : (c.fieldSorts.map (VLevel.inst ls))[i]? = none := by
            rw [List.getElem?_map, List.getElem?_eq_none (Nat.le_of_not_lt hiS)]; rfl
          rw [List.getD, hnone, Option.getD_none]; rfl
      · right; simp only [List.length_map]
        exact List.mem_map.mpr ⟨.bvar (c.fields.length - 1 - i), hmem, rfl⟩
    · left; intro w; rw [show dm.level = decl.level.inst ls from rfl, v2Level_inst_ofNat_eval]
      omega
  have hNotKM : ¬ dm.IsKTarget := by
    intro hK; have h2 := hK.2
    simp only [dm, v2DeclMono, hts, hcs, List.map_cons, List.map_nil] at h2
    exact hFne (List.map_eq_nil_iff.mp h2)
  have hFrM : ∀ nm ∈ dm.allDeclaredNames, env.constants nm = none := by
    rw [v2DeclMono_allDeclaredNames]; exact hwfbSem.1.2.2.2.1
  have hFrI : ∀ it' ∈ dm.types, env.constants it'.name = none := fun it' hit' => hFrM it'.name (by
    simp only [VInductDecl.allDeclaredNames, List.mem_append]
    exact Or.inl (Or.inl (List.mem_map.mpr ⟨it', hit', rfl⟩)))
  have hLeEnv : env.LE (dm.addIndTypes env) := by
    have hGo : ∀ (ts : List VInductType) (e : Spec.VEnv),
        (∀ it' ∈ ts, env.constants it'.name = none) →
        (∀ nm ci, env.constants nm = some ci → e.constants nm = some ci) →
        (∀ nm ci, env.constants nm = some ci →
          (ts.foldl (fun acc it' => acc.addConstRaw it'.name ⟨dm.uvars, dm.indTypeExpr it'⟩)
            e).constants nm = some ci) := by
      intro ts; induction ts with
      | nil => intro e _ he; exact he
      | cons it' r ih =>
        intro e hfr he; apply ih _ (fun x hx => hfr x (List.mem_cons_of_mem _ hx))
        intro nm ci hnm
        by_cases hEq : nm = it'.name
        · subst hEq; rw [hfr it' List.mem_cons_self] at hnm; cases hnm
        · simp [Spec.VEnv.addConstRaw, hEq, he nm ci hnm]
    refine ⟨hGo dm.types env hFrI (fun _ _ h => h), ?_⟩
    have hDef : ∀ (ts : List VInductType) (e : Spec.VEnv),
        (ts.foldl (fun acc it' => acc.addConstRaw it'.name ⟨dm.uvars,
          dm.indTypeExpr it'⟩) e).defeqs =
        e.defeqs := by
      intro ts; induction ts with | nil => intro _; rfl | cons _ _ ih => intro e; exact ih _
    intro df hdf; rw [VInductDecl.addIndTypes, hDef]; exact hdf
  obtain ⟨hPwf0, hIwf0, hCwf0⟩ := v2InductWFSem_wf_parts hwfbSem.1
  have hSCm : dm.SynthClosed := by
    apply v2Ind_synthClosed_of_wf_parts (v2Level_inst_ofNat_wf 0 us decl.level)
    · intro i hi; have hi' : i < decl.params.length := by simpa [dm, v2DeclMono] using hi
      simp only [dm, v2DeclMono, List.getElem_map]
      exact ⟨VExpr.levelWF_instL _ hLw0, VExpr.closedN_instL (hPwf0 i hi').2⟩
    · intro it' hit' j hj; obtain ⟨it0, hit0, rfl⟩ := List.mem_map.mp hit'
      have hj' : j < it0.indices.length := by simpa using hj
      simp only [List.getElem_map]
      exact ⟨VExpr.levelWF_instL _ hLw0, by
        simpa [dm, v2DeclMono, VInductDecl.numParams] using
          VExpr.closedN_instL (ls := ls) (hIwf0 it0 hit0 j hj').2⟩
    · intro it' hit' c' hc'; obtain ⟨it0, hit0, rfl⟩ := List.mem_map.mp hit'
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc'; obtain ⟨hf0, _, hi0⟩ := hCwf0 it0 hit0 c0 hc0
      refine ⟨fun k hk => ?_, fun k hk => ?_, fun idx hidx => ?_⟩
      · have hk' : k < c0.fields.length := by simpa using hk
        simp only [dm, v2DeclMono, List.getElem_map]
        exact ⟨VExpr.levelWF_instL _ hLw0, by
          simpa [VInductDecl.numParams] using VExpr.closedN_instL (ls := ls) (hf0 k hk').2⟩
      · simp only [dm, v2DeclMono, List.getElem_map]; exact v2Level_inst_ofNat_wf 0 us _
      · obtain ⟨idx0, hidx0, rfl⟩ := List.mem_map.mp hidx
        exact ⟨VExpr.levelWF_instL _ hLw0, by
          simpa [dm, v2DeclMono, VInductDecl.numParams] using
            VExpr.closedN_instL (ls := ls) (hi0 idx0 hidx0).2⟩
    · intro hk; simp [dm, v2DeclMono, hIsK] at hk
  have hWF : dm.WF env :=
    { nonempty := by simp [dm, v2DeclMono, hts]
    , level_wf := v2Level_inst_ofNat_wf 0 us decl.level
    , names_nodup := by rw [v2DeclMono_allDeclaredNames]; exact hwfbSem.1.2.2.1
    , names_fresh := hFrM
    , params_wf := by
        simpa [dm, v2DeclMono] using vTelescopeWF_instL hLw0 hwfbSem.1.2.2.2.2.1
    , indices_wf := by
        intro it' hit'; obtain ⟨it0, hit0, rfl⟩ := List.mem_map.mp hit'
        simpa [dm, v2DeclMono, List.map_reverse] using
          vTelescopeWF_instL hLw0 (hwfbSem.1.2.2.2.2.2.1 it0 hit0)
    , ctors_wf := by
        intro it' hit' c' hc'; obtain ⟨it0, hit0, rfl⟩ := List.mem_map.mp hit'
        obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc'
        have hNoOcc : ∀ f ∈ c0.fields, decl.hasIndOcc f = false :=
          (nonRec_fields_noOcc hNR.1 hit0 hc0).1
        obtain ⟨hCF, hIA⟩ := hNR.2.1 it0 hit0 c0 hc0
        have hNoI := (hwfbSem.1.2.2.2.2.2.2.1 it0 hit0 c0 hc0).2.1
        refine ⟨?_, fun idx hidx => ?_, ?_⟩
        · simpa [dm, v2DeclMono, List.map_reverse] using
            vCtorFieldsWF_mono_nonRec hwfbSem.1.2.2.2.1 hNoOcc hCF
        · obtain ⟨idx0, hidx0, rfl⟩ := List.mem_map.mp hidx
          rw [v2DeclMono_hasIndOcc]; exact hNoI idx0 hidx0
        · have hIA1 := vIndexArgsWF_instL hLw0 hIA
          have hIA2 : ∀ {Γ prev args tele : List VExpr},
              VIndexArgsWF env 0 decl.numParams c0.fields.length Γ prev args tele →
              VIndexArgsWF (dm.addIndTypes env) 0 dm.numParams (c0.fields.map (·.instL ls)).length
                Γ prev args tele := by
            intro Γ prev args tele hia; induction hia with
            | nil => exact .nil
            | cons ha _ ih =>
              have hPeq : decl.numParams = dm.numParams :=
                by simp [dm, v2DeclMono, VInductDecl.numParams]
              have hFeq : c0.fields.length = (c0.fields.map (·.instL ls)).length := by simp
              exact .cons (VEnv.IsDefEq.mono_env hLeEnv (by rw [← hPeq, ← hFeq]; exact ha)) ih
          simpa [dm, v2DeclMono, List.map_append, List.map_reverse] using hIA2 hIA1
    , largeElim_iff := ⟨fun _ => hCanM, fun _ => hle⟩
    , isK_iff := ⟨fun hk => by simp [dm, v2DeclMono, hIsK] at hk, fun hk => False.elim (hNotKM hk)⟩
    , synth_closed := hSCm }
  refine ⟨hWF, fun ws _ hws => ?_⟩
  subst hws
  have hOk := hwfbSem.2 us hlen hok
  have hEvW : (fun i : Nat => ([] : List Nat).getD i 0) = fun _ => 0 := by funext _; rfl
  rw [hEvW]
  refine ⟨by rw [show dm.level = decl.level.inst ls from rfl, v2Level_inst_ofNat_eval]; exact hOk.1,
    ?_, ?_, ?_⟩
  · have hp0 : VTelescopeWFB InBound bud env decl.uvars
        (fun i => (ls.getD i .zero).eval (fun _ => 0)) [] decl.params :=
          by rw [hEvFn]; exact hOk.2.1
    simpa [dm, v2DeclMono] using vTelescopeWFB_instL hLw0 hp0
  · intro it' hit'; obtain ⟨it0, hit0, rfl⟩ := List.mem_map.mp hit'
    have hi0 : VTelescopeWFB InBound bud env decl.uvars
        (fun i => (ls.getD i .zero).eval (fun _ => 0)) decl.params.reverse it0.indices := by
      rw [hEvFn]; exact hOk.2.2.1 it0 hit0
    simpa [dm, v2DeclMono, List.map_reverse] using vTelescopeWFB_instL hLw0 hi0
  · intro it' hit' c' hc'; obtain ⟨it0, hit0, rfl⟩ := List.mem_map.mp hit'
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc'
    have hNoOcc : ∀ f ∈ c0.fields, decl.hasIndOcc f = false :=
      (nonRec_fields_noOcc hNR.1 hit0 hc0).1
    obtain ⟨hCFB, hIAB⟩ := hNR.2.2 us hlen hok it0 hit0 c0 hc0
    refine ⟨?_, ?_⟩
    · simpa [dm, v2DeclMono, List.map_reverse] using
        vCtorFieldsWFB_mono_nonRec hwfbSem.1.2.2.2.1 hNoOcc hCFB
    · have hIAB' : VIndexArgsWFB InBound bud env decl.uvars decl.numParams c0.fields.length
          (fun i => (ls.getD i .zero).eval (fun _ => 0))
          (c0.fields.reverse ++ decl.params.reverse) [] c0.indices it0.indices := by
        rw [hEvFn]; exact hIAB
      have h1 := vIndexArgsWFB_instL hLw0 hIAB'
      have h2 : ∀ {Γ prev args tele : List VExpr},
          VIndexArgsWFB InBound bud env 0 decl.numParams c0.fields.length (fun _ => 0)
            Γ prev args tele →
          VIndexArgsWFB InBound (addIndTypesBudget bud dm (fun ws => ws = []))
            (dm.addIndTypes env) 0 dm.numParams (c0.fields.map (·.instL ls)).length (fun _ => 0)
            Γ prev args tele := by
        intro Γ prev args tele hia; induction hia with
        | nil => exact .nil
        | cons ha _ ih =>
          have hPeq : decl.numParams = dm.numParams :=
            by simp [dm, v2DeclMono, VInductDecl.numParams]
          have hFeq : c0.fields.length = (c0.fields.map (·.instL ls)).length := by simp
          exact .cons (isDefEqB_addIndTypes_of_fresh (okInd := fun ws => ws = []) hFrI
            (by rw [← hPeq, ← hFeq]; exact ha)) ih
      simpa [dm, v2DeclMono, List.map_append, List.map_reverse] using h2 h1

/-! ## 2. Exact `H.Val` Interpretation Equalities -/

theorem v2EvalExpr_instL_ofNat {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (us : List Nat) (w : Nat → Nat) (e : VExpr) (ρ : List H.Val) :
    evalExpr H M w ρ (e.instL (us.map v2LevelOfNat)) =
    evalExpr H M (fun i => us.getD i 0) ρ e := by
  rw [evalExpr_instL]
  have hfn : (fun i => ((us.map v2LevelOfNat).getD i .zero).eval w) = fun i => us.getD i 0 := by
    funext i; simp only [List.getD, List.getElem?_map]
    cases us[i]? with | none => rfl | some n => exact v2LevelOfNat_eval w n
  rw [hfn]

theorem canonTele_instL_ofNat {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (us : List Nat) (w : Nat → Nat) :
    ∀ (ρ : List H.Val) (tele : List VExpr) (xs : List H.Val),
      canonTele H M w ρ (tele.map (·.instL (us.map v2LevelOfNat))) xs =
      canonTele H M (fun i => us.getD i 0) ρ tele xs
  | _, [], _ => by simp [canonTele]
  | _, _ :: _, [] => by simp [canonTele]
  | ρ, A :: rest, x :: xs => by
    simp only [List.map_cons, canonTele, v2EvalExpr_instL_ofNat, canonTele_instL_ofNat]

theorem curriedLam_congr_mem {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M1 M2 : ConstInterp H) (v1 v2 : Nat → Nat) :
    ∀ {tele1 tele2 : List VExpr} {ρ : List H.Val} {f1 f2 : List H.Val → H.Val},
      tele1.length = tele2.length →
      (∀ (k : Nat) (hk1 : k < tele1.length) (hk2 : k < tele2.length) (xs : List H.Val),
        xs.length = k → TeleMem H M2 v2 ρ (tele2.take k) xs →
        evalExpr H M1 v1 (xs.reverse ++ ρ) (tele1[k]'hk1) =
        evalExpr H M2 v2 (xs.reverse ++ ρ) (tele2[k]'hk2)) →
      (∀ xs : List H.Val, xs.length = tele2.length → TeleMem H M2 v2 ρ tele2 xs →
        f1 (xs.reverse ++ ρ) = f2 (xs.reverse ++ ρ)) →
      curriedLam H M1 v1 ρ tele1 f1 = curriedLam H M2 v2 ρ tele2 f2
  | [], [], _, _, _, _, _, hf => hf [] rfl .nil
  | _ :: _, [], _, _, _, hlen, _, _ => by cases hlen
  | [], _ :: _, _, _, _, hlen, _, _ => by cases hlen
  | A1 :: r1, A2 :: r2, ρ, f1, f2, hlen, hdom, hf => by
    simp only [curriedLam]
    have hA : evalExpr H M1 v1 ρ A1 = evalExpr H M2 v2 ρ A2 :=
      hdom 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) [] rfl .nil
    rw [hA]
    apply H.rawLam_congr
    intro x hx
    apply curriedLam_congr_mem H M1 M2 v1 v2 (Nat.succ.inj hlen)
    · intro k hk1 hk2 xs hxl hxm
      have h := hdom (k + 1) (Nat.succ_lt_succ hk1) (Nat.succ_lt_succ hk2) (x :: xs)
        (by simp [hxl]) (.cons hx hxm)
      simpa [List.reverse_cons, List.append_assoc] using h
    · intro xs hxl hxm
      have h := hf (x :: xs) (by simp [hxl]) (.cons hx hxm)
      simpa [List.reverse_cons, List.append_assoc] using h

theorem validNR_mono_iff {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) {decl : VInductDecl} (us : List Nat) (psRev : List H.Val)
    (c : VInductCtor) (nrRev : List H.Val) :
    let ls := us.map v2LevelOfNat
    let cM : VInductCtor := ⟨c.name, c.fields.map (·.instL ls), c.fieldSorts.map (·.inst ls),
      c.indices.map (·.instL ls)⟩
    ValidNR H M (v2DeclMono decl us) (fun _ => 0) psRev cM nrRev ↔
    ValidNR H M decl (fun i => us.getD i 0) psRev c nrRev := by
  intro ls cM
  simp only [ValidNR, cM, List.length_map]
  constructor <;> rintro ⟨hl, hall⟩ <;> refine ⟨hl, fun i hi => ?_⟩
  · have h := hall i hi; simp only [List.getElem_map] at h
    rwa [v2DeclMono_hasIndOcc, v2EvalExpr_instL_ofNat] at h
  · have h := hall i hi; simp only [List.getElem_map]
    rwa [v2DeclMono_hasIndOcc, v2EvalExpr_instL_ofNat]

private theorem nrSetAux_mono_eq {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) {decl : VInductDecl} (us : List Nat) (psRev : List H.Val) :
    ∀ (fi : Nat) (fs : List VExpr) (acc : H.Val),
      nrSetAux H M (v2DeclMono decl us) (fun _ => 0) psRev fi
        (fs.map (·.instL (us.map v2LevelOfNat))) acc =
      nrSetAux H M decl (fun i => us.getD i 0) psRev fi fs acc
  | _, [], _ => rfl
  | fi, F :: rest, acc => by
    simp only [List.map_cons, nrSetAux, v2DeclMono_hasIndOcc, v2EvalExpr_instL_ofNat]
    exact nrSetAux_mono_eq H M us psRev (fi + 1) rest _

private theorem branchSetOfCtor_nonRec_empty {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) {decl : VInductDecl} {it : VInductType} {c : VInductCtor}
    (v : Nat → Nat) (psRev nrRev : List H.Val)
    (hNR : decl.isRec = false) (hit : it ∈ decl.types) (hc : c ∈ it.ctors) :
    branchSetOfCtor H M decl v psRev c nrRev = H.empty := by
  have hrf := (nonRec_fields_noOcc hNR hit hc).2
  simp [branchSetOfCtor, hrf, listUnion]

private theorem indW_mono_eq {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) {decl : VInductDecl} (us : List Nat) (psRev : List H.Val)
    (hNR : decl.isRec = false) :
    indW H M (v2DeclMono decl us) (fun _ => 0) psRev =
    indW H M decl (fun i => us.getD i 0) psRev := by
  let dm := v2DeclMono decl us
  have hNRm := v2DeclMono_isRec_false us hNR
  have hK : dm.level.eval (fun _ => 0) = decl.level.eval (fun i => us.getD i 0) :=
    v2Level_inst_ofNat_eval us (fun _ => 0) decl.level
  have hS : shapeSet H M dm (fun _ => 0) psRev =
      shapeSet H M decl (fun i => us.getD i 0) psRev := by
    unfold shapeSet; congr 1
    apply List.ext_getElem (by simp [dm, v2DeclMono])
    intro i hi1 hi2
    have hi2' : i < decl.types.length := by simpa [dm, v2DeclMono] using hi1
    simp only [List.getElem_mapIdx]
    have hIt : dm.types[i]'(by simpa [dm, v2DeclMono] using hi2') =
        ⟨decl.types[i].name, decl.types[i].indices.map (·.instL (us.map v2LevelOfNat)),
          decl.types[i].ctors.map fun c => ⟨c.name, c.fields.map (·.instL (us.map v2LevelOfNat)),
            c.fieldSorts.map (·.inst (us.map v2LevelOfNat)),
            c.indices.map (·.instL (us.map v2LevelOfNat))⟩⟩ := by simp [dm, v2DeclMono]
    rw [hIt]; congr 1
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp only [List.getElem_mapIdx, List.getElem_map, nrSet]
    congr 1; exact nrSetAux_mono_eq H M us psRev 0 _ _
  have hB : branchSet H M dm (fun _ => 0) psRev =
      branchSet H M decl (fun i => us.getD i 0) psRev := by
    funext s; unfold branchSet
    by_cases hEx : ∃ (d ci : Nat) (hd : d < dm.types.length) (hci : ci < dm.types[d].ctors.length),
        H.fst s = H.pair (H.natVal d) (H.natVal ci)
    · have hEx2 : ∃ (d ci : Nat) (hd : d < decl.types.length) (hci : ci <
      decl.types[d].ctors.length),
          H.fst s = H.pair (H.natVal d) (H.natVal ci) := by
        obtain ⟨d, ci, hd, hci, hs⟩ := hEx
        exact ⟨d, ci, by simpa [dm, v2DeclMono] using hd, by simpa [dm, v2DeclMono] using hci, hs⟩
      rw [dite_eq_left hEx, dite_eq_left hEx2]
      let d1 := Classical.choose hEx
      let ci1 := Classical.choose (Classical.choose_spec hEx)
      let hd1 := (Classical.choose_spec (Classical.choose_spec hEx)).1
      let hci1 := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hEx))).1
      let d2 := Classical.choose hEx2
      let ci2 := Classical.choose (Classical.choose_spec hEx2)
      let hd2 := (Classical.choose_spec (Classical.choose_spec hEx2)).1
      let hci2 := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hEx2))).1
      have h1 := branchSetOfCtor_nonRec_empty H M (fun _ => 0) psRev
        (decodeList H dm.types[d1].ctors[ci1].fields.length (H.snd s)) hNRm
        (List.getElem_mem hd1) (List.getElem_mem hci1)
      have h2 := branchSetOfCtor_nonRec_empty H M (fun i => us.getD i 0) psRev
        (decodeList H decl.types[d2].ctors[ci2].fields.length (H.snd s)) hNR
        (List.getElem_mem hd2) (List.getElem_mem hci2)
      exact h1.trans h2.symm
    · have hNotEx2 : ¬ ∃ (d ci : Nat) (hd : d < decl.types.length)
          (hci : ci < decl.types[d].ctors.length),
          H.fst s = H.pair (H.natVal d) (H.natVal ci) := by
        rintro ⟨d, ci, hd, hci, hs⟩
        exact hEx ⟨d, ci, by simpa [dm, v2DeclMono] using hd, by simpa [dm, v2DeclMono] using hci,
          hs⟩
      rw [dite_eq_right hEx, dite_eq_right hNotEx2]
  have hIndW : ∀ (k1 k2 : Nat) (S1 S2 : H.Val) (B1 B2 : H.Val → H.Val),
      k1 = k2 → S1 = S2 → B1 = B2 →
      @dite _ (∃ (hk : 1 ≤ k1) (hb : InBound k1),
          H.mem S1 (H.U k1 hk hb) ∧ ∀ s, H.mem s S1 → H.mem (B1 s) (H.U k1 hk hb))
        (Classical.propDecidable _)
        (fun h =>
          let hk := Classical.choose h
          let h1 := Classical.choose_spec h
          let hb := Classical.choose h1
          let h2 := Classical.choose_spec h1
          Classical.choose (H.wtype_exists (H.U k1 hk hb) (Or.inr ⟨k1, hk, hb,
            rfl⟩) S1 B1 h2.1 h2.2))
        (fun _ => H.empty) =
      @dite _ (∃ (hk : 1 ≤ k2) (hb : InBound k2),
          H.mem S2 (H.U k2 hk hb) ∧ ∀ s, H.mem s S2 → H.mem (B2 s) (H.U k2 hk hb))
        (Classical.propDecidable _)
        (fun h =>
          let hk := Classical.choose h
          let h1 := Classical.choose_spec h
          let hb := Classical.choose h1
          let h2 := Classical.choose_spec h1
          Classical.choose (H.wtype_exists (H.U k2 hk hb) (Or.inr ⟨k2, hk, hb,
            rfl⟩) S2 B2 h2.1 h2.2))
        (fun _ => H.empty) := by rintro _ _ _ _ _ _ rfl rfl rfl; rfl
  exact hIndW _ _ _ _ _ _ hK hS hB

theorem propNode_nonempty_mono_iff {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) {decl : VInductDecl} (us : List Nat) (psRev : List H.Val)
    (hNR : decl.isRec = false) (d : Nat) (idxs : List H.Val) :
    Nonempty (PropNode H M (v2DeclMono decl us) (fun _ => 0) psRev d idxs) ↔
    Nonempty (PropNode H M decl (fun i => us.getD i 0) psRev d idxs) := by
  let dm := v2DeclMono decl us
  have hNRm := v2DeclMono_isRec_false us hNR
  constructor
  · rintro ⟨pn⟩
    obtain ⟨ci, hd, hci, nrRev, hnr, hIdxs⟩ := pn.inv
    have hd' : d < decl.types.length := by simpa [dm, v2DeclMono] using hd
    have hci' : ci < decl.types[d].ctors.length := by simpa [dm, v2DeclMono] using hci
    have hnr' : ValidNR H M decl (fun i => us.getD i 0) psRev decl.types[d].ctors[ci] nrRev :=
      (validNR_mono_iff H M us psRev decl.types[d].ctors[ci] nrRev).mp (by
        simpa [dm, v2DeclMono] using hnr)
    have hIdxs' : canonTele H M (fun i => us.getD i 0) psRev decl.types[d].indices
        (decl.types[d].ctors[ci].indices.map
          (evalExpr H M (fun i => us.getD i 0) (nrRev ++ psRev))) = idxs := by
      rw [hIdxs]; simp only [v2DeclMono, List.getElem_map, List.map_map]
      rw [canonTele_instL_ofNat]; congr 1
      apply List.map_congr_left; intro e _; exact (v2EvalExpr_instL_ofNat H M us _ e _).symm
    have hrf := (nonRec_fields_noOcc hNR (List.getElem_mem hd') (List.getElem_mem hci')).2
    exact ⟨hIdxs' ▸ PropNode.mk hd' hci' nrRev hnr' (fun t ht =>
      by rw [hrf] at ht; exact nomatch ht)⟩
  · rintro ⟨pn⟩
    obtain ⟨ci, hd, hci, nrRev, hnr, hIdxs⟩ := pn.inv
    have hd' : d < dm.types.length := by simpa [dm, v2DeclMono] using hd
    have hci' : ci < dm.types[d].ctors.length := by simpa [dm, v2DeclMono] using hci
    have hnr' : ValidNR H M dm (fun _ => 0) psRev dm.types[d].ctors[ci] nrRev := by
      simpa [dm,
        v2DeclMono] using (validNR_mono_iff H M us psRev decl.types[d].ctors[ci] nrRev).mpr hnr
    have hIdxs' : canonTele H M (fun _ => 0) psRev dm.types[d].indices
        (dm.types[d].ctors[ci].indices.map (evalExpr H M (fun _ => 0) (nrRev ++ psRev))) = idxs :=
          by
      rw [hIdxs]; simp only [dm, v2DeclMono, List.getElem_map, List.map_map]
      rw [canonTele_instL_ofNat]; congr 1
      apply List.map_congr_left; intro e _; exact v2EvalExpr_instL_ofNat H M us _ e _
    have hrf := (nonRec_fields_noOcc hNRm (List.getElem_mem hd') (List.getElem_mem hci')).2
    exact ⟨hIdxs' ▸ PropNode.mk hd' hci' nrRev hnr' (fun t ht =>
      by rw [hrf] at ht; exact nomatch ht)⟩

theorem validNode_mono_iff {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) {decl : VInductDecl} (us : List Nat) (psRev : List H.Val)
    (hNR : decl.isRec = false) (w : H.Val) (d : Nat) (idxs : List H.Val) :
    ValidNode H M (v2DeclMono decl us) (fun _ => 0) psRev w d idxs ↔
    ValidNode H M decl (fun i => us.getD i 0) psRev w d idxs := by
  let dm := v2DeclMono decl us
  have hNRm := v2DeclMono_isRec_false us hNR
  constructor <;> intro h
  · cases h with
    | @mk _ ci hd hci nrRev f hnr hfGraph _ =>
      have hd' : d < decl.types.length := by simpa [dm, v2DeclMono] using hd
      have hci' : ci < decl.types[d].ctors.length := by simpa [dm, v2DeclMono] using hci
      have hnr' := (validNR_mono_iff H M us psRev decl.types[d].ctors[ci] nrRev).mp
        (by simpa [dm, v2DeclMono] using hnr)
      have hrf := (nonRec_fields_noOcc hNR (List.getElem_mem hd') (List.getElem_mem hci')).2
      have hBrEq : branchSetOfCtor H M dm (fun _ => 0) psRev dm.types[d].ctors[ci] nrRev =
          branchSetOfCtor H M decl (fun i => us.getD i 0) psRev decl.types[d].ctors[ci] nrRev := by
        rw [branchSetOfCtor_nonRec_empty H M (fun _ => 0) psRev nrRev hNRm (List.getElem_mem hd)
            (List.getElem_mem hci),
          branchSetOfCtor_nonRec_empty H M (fun i => us.getD i 0) psRev nrRev hNR
            (List.getElem_mem hd') (List.getElem_mem hci')]
      have hIdxs : canonTele H M (fun _ => 0) psRev dm.types[d].indices
          (dm.types[d].ctors[ci].indices.map (evalExpr H M (fun _ => 0) (nrRev ++ psRev))) =
          canonTele H M (fun i => us.getD i 0) psRev decl.types[d].indices
          (decl.types[d].ctors[ci].indices.map
            (evalExpr H M (fun i => us.getD i 0) (nrRev ++ psRev))) := by
        simp only [dm, v2DeclMono, List.getElem_map, List.map_map]
        rw [canonTele_instL_ofNat]; congr 1
        apply List.map_congr_left; intro e _; exact v2EvalExpr_instL_ofNat H M us _ e _
      rw [hIdxs]
      exact .mk hd' hci' hnr' (by rw [← hBrEq]; exact hfGraph)
        (fun t ht => by rw [hrf] at ht; exact nomatch ht)
  · cases h with
    | @mk _ ci hd hci nrRev f hnr hfGraph _ =>
      have hd' : d < dm.types.length := by simpa [dm, v2DeclMono] using hd
      have hci' : ci < dm.types[d].ctors.length := by simpa [dm, v2DeclMono] using hci
      have hnr' : ValidNR H M dm (fun _ => 0) psRev dm.types[d].ctors[ci] nrRev := by
        simpa [dm, v2DeclMono] using
          (validNR_mono_iff H M us psRev decl.types[d].ctors[ci] nrRev).mpr hnr
      have hrf := (nonRec_fields_noOcc hNRm (List.getElem_mem hd') (List.getElem_mem hci')).2
      have hBrEq : branchSetOfCtor H M decl (fun i => us.getD i 0) psRev decl.types[d].ctors[ci]
            nrRev =
          branchSetOfCtor H M dm (fun _ => 0) psRev dm.types[d].ctors[ci] nrRev := by
        rw [branchSetOfCtor_nonRec_empty H M (fun i => us.getD i 0) psRev nrRev hNR
            (List.getElem_mem hd) (List.getElem_mem hci),
          branchSetOfCtor_nonRec_empty H M (fun _ => 0) psRev nrRev hNRm
            (List.getElem_mem hd') (List.getElem_mem hci')]
      have hIdxs : canonTele H M (fun i => us.getD i 0) psRev decl.types[d].indices
          (decl.types[d].ctors[ci].indices.map
            (evalExpr H M (fun i => us.getD i 0) (nrRev ++ psRev))) =
          canonTele H M (fun _ => 0) psRev dm.types[d].indices
          (dm.types[d].ctors[ci].indices.map (evalExpr H M (fun _ => 0) (nrRev ++ psRev))) := by
        simp only [dm, v2DeclMono, List.getElem_map, List.map_map]
        rw [canonTele_instL_ofNat]; congr 1
        apply List.map_congr_left; intro e _; exact (v2EvalExpr_instL_ofNat H M us _ e _).symm
      rw [hIdxs]
      exact .mk hd' hci' hnr' (by rw [← hBrEq]; exact hfGraph)
        (fun t ht => by rw [hrf] at ht; exact nomatch ht)

theorem v2DeclMono_indFamilyX_eq {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) {decl : VInductDecl} (us : List Nat) (hNR : decl.isRec = false)
    (d : Nat) (psRev idxsRev : List H.Val) :
    indFamilyX H M (v2DeclMono decl us) d [] psRev idxsRev =
    indFamilyX H M decl d us psRev idxsRev := by
  have hEv0 : (fun i : Nat => ([] : List Nat).getD i 0) = fun _ => 0 := by funext _; rfl
  unfold indFamilyX; dsimp only; rw [hEv0]
  have hPs : canonTele H M (fun _ => 0) [] (v2DeclMono decl us).params psRev.reverse =
      canonTele H M (fun i => us.getD i 0) [] decl.params psRev.reverse :=
    canonTele_instL_ofNat H M us (fun _ => 0) [] decl.params psRev.reverse
  have hIdxs : canonTele H M (fun _ => 0) psRev
        ((v2DeclMono decl us).types.getD d ⟨.anonymous, [], []⟩).indices idxsRev.reverse =
      canonTele H M (fun i => us.getD i 0) psRev
        (decl.types.getD d ⟨.anonymous, [], []⟩).indices idxsRev.reverse := by
    by_cases hd : d < decl.types.length
    · have hdm : d < (v2DeclMono decl us).types.length := by simpa [v2DeclMono] using hd
      simp only [List.getD, List.getElem?_eq_getElem hd, List.getElem?_eq_getElem hdm,
        Option.getD_some]
      have hIdxEq : ((v2DeclMono decl us).types[d]'hdm).indices =
          (decl.types[d]'hd).indices.map (·.instL (us.map v2LevelOfNat)) := by
        simp [v2DeclMono]
      rw [hIdxEq]
      exact canonTele_instL_ofNat H M us (fun _ =>
        0) psRev (decl.types[d]'hd).indices idxsRev.reverse
    · have hdm : ¬ d < (v2DeclMono decl us).types.length := by simpa [v2DeclMono] using hd
      simp only [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hd),
        List.getElem?_eq_none (Nat.le_of_not_lt hdm), Option.getD_none, canonTele]
  have hLev : (v2DeclMono decl us).level.eval (fun _ => 0) =
      decl.level.eval (fun i => us.getD i 0) := v2Level_inst_ofNat_eval us (fun _ => 0) decl.level
  rw [hPs, hIdxs, hLev]
  split
  · simp only [propOfPred]
    have hIff := propNode_nonempty_mono_iff H M us
      (canonTele H M (fun i => us.getD i 0) [] decl.params psRev.reverse).reverse hNR d
      (canonTele H M (fun i => us.getD i 0) psRev (decl.types.getD d ⟨.anonymous, [], []⟩).indices
        idxsRev.reverse)
    by_cases hne : Nonempty (PropNode H M decl (fun i => us.getD i 0)
        (canonTele H M (fun i => us.getD i 0) [] decl.params psRev.reverse).reverse d
        (canonTele H M (fun i => us.getD i 0) psRev (decl.types.getD d ⟨.anonymous, [], []⟩).indices
          idxsRev.reverse))
    · rw [dite_eq_left (hIff.mpr hne), dite_eq_left hne]
    · rw [dite_eq_right (fun h => hne (hIff.mp h)), dite_eq_right hne]
  · rw [indW_mono_eq H M us _ hNR]; congr 2
    funext w; exact propext (validNode_mono_iff H M us _ hNR w d _)

private theorem map_append_getElem {α β : Type _} (f : α → β) (xs ys : List α) (k : Nat)
    (h1 : k < (xs.map f ++ ys.map f).length) (h2 : k < (xs ++ ys).length) :
    (xs.map f ++ ys.map f)[k]'h1 = f ((xs ++ ys)[k]'h2) := by
  by_cases hlt : k < xs.length
  · rw [List.getElem_append_left (by simpa using hlt), List.getElem_append_left hlt,
      List.getElem_map]
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hlt),
      List.getElem_append_right (Nat.le_of_not_lt hlt)]
    simp only [List.length_map, List.getElem_map]

theorem v2DeclMono_addIndTypesInterp_eq {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) {decl : VInductDecl} (us : List Nat) (hNR : decl.isRec = false)
    {it : VInductType} (hts : decl.types = [it]) :
    let dm := v2DeclMono decl us
    (addIndTypesInterp H M dm (indFamilyX H M dm)).val it.name [] =
    (addIndTypesInterp H M decl (indFamilyX H M decl)).val it.name us := by
  intro dm
  have hEv0 : (fun i : Nat => ([] : List Nat).getD i 0) = fun _ => 0 := by funext _; rfl
  have hFindM : dm.findIndIdx it.name = some 0 := by
    simp [VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, dm, v2DeclMono, hts]
  have hFindD : decl.findIndIdx it.name = some 0 := by
    simp [VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, hts]
  have hTypesM : dm.types[0]? = some ⟨it.name, it.indices.map (·.instL (us.map v2LevelOfNat)),
      it.ctors.map fun c => ⟨c.name, c.fields.map (·.instL (us.map v2LevelOfNat)),
        c.fieldSorts.map (·.inst (us.map v2LevelOfNat)),
        c.indices.map (·.instL (us.map v2LevelOfNat))⟩⟩ := by simp [dm, v2DeclMono, hts]
  have hTypesD : decl.types[0]? = some it := by simp [hts]
  dsimp only [addIndTypesInterp]
  rw [hFindM, hFindD]; dsimp only
  rw [hTypesM, hTypesD]; dsimp only
  rw [hEv0]
  have hParamsM : dm.params = decl.params.map (·.instL (us.map v2LevelOfNat)) := rfl
  rw [hParamsM]
  apply curriedLam_congr_mem H M M (fun _ => 0) (fun i => us.getD i 0) (by simp)
  · intro k hk1 hk2 xs _ _
    rw [map_append_getElem _ decl.params it.indices k hk1 hk2]
    exact v2EvalExpr_instL_ofNat H M us (fun _ => 0) _ _
  · intro xs _ _
    simp only [List.length_map]
    exact v2DeclMono_indFamilyX_eq H M us hNR 0 _ _

theorem addCtorsInterp_single_hit {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M M_ind : ConstInterp H} {decl : VInductDecl} {it : VInductType} {c : VInductCtor}
    (hts : decl.types = [it]) (hcs : it.ctors = [c]) (us : List Nat) :
    (addCtorsInterp H M M_ind decl).val c.name us =
      let v := fun i => us.getD i 0
      curriedLam H M_ind v [] (decl.params ++ c.fields) fun fullRev =>
        if decl.level.eval v = 0 then H.empty
        else
          let psRev := fullRev.drop c.fields.length
          let psCanon := canonTele H M v [] decl.params psRev.reverse
          let vals := (fullRev.take c.fields.length).reverse
          packNode H M decl v psCanon.reverse 0 0 c vals := by
  have hgo : addCtorsInterp.goT c.name 0 decl.types = some (0, 0) := by
    rw [hts]; simp [addCtorsInterp.goT, addCtorsInterp.goT.goC, hcs]
  dsimp only [addCtorsInterp]; rw [hgo, hts]; simp [hcs]

theorem addCtorsInterp_single_miss {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M M_ind : ConstInterp H} {decl : VInductDecl} {it : VInductType} {c : VInductCtor}
    (hts : decl.types = [it]) (hcs : it.ctors = [c]) {nm : VName} (hne : nm ≠ c.name)
    (us : List Nat) :
    (addCtorsInterp H M M_ind decl).val nm us = M_ind.val nm us := by
  have hgo : addCtorsInterp.goT nm 0 decl.types = none := by
    rw [hts]; simp [addCtorsInterp.goT, addCtorsInterp.goT.goC, hcs,
      beq_eq_false_iff_ne.mpr hne.symm]
  dsimp only [addCtorsInterp]; rw [hgo]

private theorem packNRAux_mono_eq {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) {decl : VInductDecl} (us : List Nat) (psRev : List H.Val) :
    ∀ (fs : List VExpr) (vs acc : List H.Val),
      packNRAux H M (v2DeclMono decl us) (fun _ => 0) psRev
        (fs.map (·.instL (us.map v2LevelOfNat))) vs acc =
      packNRAux H M decl (fun i => us.getD i 0) psRev fs vs acc
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | F :: r, x :: xs, acc => by
    simp only [List.map_cons, packNRAux, v2DeclMono_hasIndOcc, v2EvalExpr_instL_ofNat]
    exact packNRAux_mono_eq H M us psRev r xs _

theorem v2DeclMono_addCtorsInterp_eq {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) {decl : VInductDecl} (us : List Nat) (hNR : decl.isRec = false)
    {it : VInductType} {c : VInductCtor} (hts : decl.types = [it]) (hcs : it.ctors = [c])
    (hNoP : ∀ p ∈ decl.params, decl.hasIndOcc p = false) :
    let dm := v2DeclMono decl us
    let M_ind_m := addIndTypesInterp H M dm (indFamilyX H M dm)
    let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
    (addCtorsInterp H M M_ind_m dm).val c.name [] =
    (addCtorsInterp H M M_ind decl).val c.name us := by
  intro dm M_ind_m M_ind
  have hEv0 : (fun i : Nat => ([] : List Nat).getD i 0) = fun _ => 0 := by funext _; rfl
  have hNRm := v2DeclMono_isRec_false us hNR
  have hNoF : ∀ f ∈ c.fields, decl.hasIndOcc f = false :=
    (nonRec_fields_noOcc hNR (by rw [hts]; exact List.mem_cons_self)
      (by rw [hcs]; exact List.mem_cons_self)).1
  let ls := us.map v2LevelOfNat
  let cM : VInductCtor := ⟨c.name, c.fields.map (·.instL ls), c.fieldSorts.map (·.inst ls),
    c.indices.map (·.instL ls)⟩
  let itM : VInductType := ⟨it.name, it.indices.map (·.instL ls), [cM]⟩
  have htsM : dm.types = [itM] := by simp [dm, v2DeclMono, itM, cM, ls, hts, hcs]
  rw [addCtorsInterp_single_hit htsM rfl [], addCtorsInterp_single_hit hts hcs us]
  dsimp only
  rw [hEv0]
  have hParamsM : dm.params = decl.params.map (·.instL ls) := rfl
  rw [hParamsM]
  apply curriedLam_congr_mem H M_ind_m M_ind (fun _ => 0) (fun i => us.getD i 0) (by simp [cM])
  · intro k hk1 hk2 xs _ _
    rw [map_append_getElem _ decl.params c.fields k hk1 hk2]
    have hno : decl.hasIndOcc ((decl.params ++ c.fields)[k]'hk2) = false := by
      rcases List.mem_append.mp (List.getElem_mem hk2) with hp | hf
      · exact hNoP _ hp
      · exact hNoF _ hf
    have hnoM : dm.hasIndOcc (((decl.params ++ c.fields)[k]'hk2).instL ls) = false := by
      rw [v2DeclMono_hasIndOcc]; exact hno
    rw [evalExpr_addIndTypesInterp_noOcc _ _ hnoM, evalExpr_addIndTypesInterp_noOcc _ _ hno,
      v2EvalExpr_instL_ofNat]
  · intro xs _ _
    have hLev : dm.level.eval (fun _ => 0) = decl.level.eval (fun i => us.getD i 0) :=
      v2Level_inst_ofNat_eval us _ decl.level
    rw [hLev]
    split
    · rfl
    · simp only [cM, List.length_map, packNode, packNR]
      have hCanEq : canonTele H M (fun _ => 0) [] (decl.params.map (·.instL ls))
            ((xs.reverse ++ []).drop c.fields.length).reverse =
          canonTele H M (fun i => us.getD i 0) [] decl.params
            ((xs.reverse ++ []).drop c.fields.length).reverse :=
        canonTele_instL_ofNat H M us (fun _ => 0) [] decl.params _
      rw [hCanEq]
      congr 1
      · congr 1; congr 1
        exact packNRAux_mono_eq (decl := decl) H M us
          (canonTele H M (fun i => us.getD i 0) [] decl.params
            ((xs.reverse ++ []).drop c.fields.length).reverse).reverse c.fields
          ((xs.reverse ++ []).take c.fields.length).reverse []
      · dsimp only [packBranch]
        have hB1 := branchSetOfCtor_nonRec_empty H M (fun _ => 0)
          (canonTele H M (fun i => us.getD i 0) [] decl.params
            ((xs.reverse ++ []).drop c.fields.length).reverse).reverse
          (packNR H M dm (fun _ => 0)
            (canonTele H M (fun i => us.getD i 0) [] decl.params
              ((xs.reverse ++ []).drop c.fields.length).reverse).reverse cM
            ((xs.reverse ++ []).take c.fields.length).reverse) hNRm
          (by rw [htsM]; exact List.mem_cons_self) List.mem_cons_self
        have hB2 := branchSetOfCtor_nonRec_empty H M (fun i => us.getD i 0)
          (canonTele H M (fun i => us.getD i 0) [] decl.params
            ((xs.reverse ++ []).drop c.fields.length).reverse).reverse
          (packNR H M decl (fun i => us.getD i 0)
            (canonTele H M (fun i => us.getD i 0) [] decl.params
              ((xs.reverse ++ []).drop c.fields.length).reverse).reverse c
            ((xs.reverse ++ []).take c.fields.length).reverse) hNR
          (by rw [hts]; exact List.mem_cons_self) (by rw [hcs]; exact List.mem_cons_self)
        dsimp only [cM] at hB1
        rw [hB1, hB2]
        apply H.rawLam_congr; intro b hb; exact False.elim (H.not_mem_empty b hb)

end

#assert_std3 v2Level_inst_ofNat_eval
#assert_std3 v2Level_inst_ofNat_wf
#assert_std3 v2DeclMono_hasIndOcc
#assert_std3 v2DeclMono_isRec_false
#assert_std3 v2DeclMono_allDeclaredNames
#assert_std3 v2DeclMono_inductWFB
#assert_std3 v2EvalExpr_instL_ofNat
#assert_std3 canonTele_instL_ofNat
#assert_std3 curriedLam_congr_mem
#assert_std3 validNR_mono_iff
#assert_std3 propNode_nonempty_mono_iff
#assert_std3 validNode_mono_iff
#assert_std3 v2DeclMono_indFamilyX_eq
#assert_std3 v2DeclMono_addIndTypesInterp_eq
#assert_std3 addCtorsInterp_single_hit
#assert_std3 addCtorsInterp_single_miss
#assert_std3 v2DeclMono_addCtorsInterp_eq

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractMono
