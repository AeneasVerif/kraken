/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.MainLinkGen
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.LeanKernel.Spec.VEnv
public import LeanQbe.T.Examples.LeanKernel.Spec.VDecl
public import LeanQbe.T.Examples.LeanKernel.Spec.Quot
public import LeanQbe.T.Examples.LeanKernel.Spec.Typing
public import LeanQbe.T.Examples.LeanKernel.Spec.TrExpr
public import LeanQbe.T.Examples.LeanKernel.Spec.TrEnv
public import LeanQbe.T.Examples.LeanKernel.Spec.ModelEnv
public import LeanQbe.T.Examples.LeanKernel.Spec.Consistency
public import LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
public import LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
public import LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `AddDecl` / `Quot` Core CPS-Walking Soundness Lemmas (`Env/DeclCicBridgeCore`)

Architecture-isolated (`0` X64/Arm64 imports, `0` `Accel/` imports, `XPost := False`, `<= std3`,
`0` `sorry`) core foundation imported and re-exported by `Env/DeclCicBridge`:

1. **Name-Freshness Alignment (`EnvFreshAligned`), Hook Discipline, & Bounded `VBudget`s**:
   - Proves `EnvFreshAligned` is preserved across EVERY declaration kind from
     `({}, Spec.VEnv.empty)`,
   - Proves `RespectsStdHooks` unconditionally for `{propext, Quot.sound, Classical.choice}` and
     `.quot`, and provides bounded `VBudget` constructors (`budAx8`, `budDefn8`, `budThm8`,
     `budQuot8`, `addDeclB_ax8`, `addDeclB_quot8`) + `trEnv'_addConst_cic`.
2. **Direct CPS-Walking Soundness Theorems**:
   - `lkLeanCheckConstantValSpec_cic_sound` & `lkLeanCheckConstantValSpec_cic_sound_bounded`,
   - `lkLeanCheckValHasTypeSpec_cic_sound` & `lkLeanCheckValHasTypeSpec_cic_sound_bounded`,
   - `lkLeanAddMutualSpec_rejects_safe` (proves `vs = []` and `safety = .safeDef` return
     `ok = false ∧ err = 13#32` directly from `lkLeanAddMutualSpec`),
   - `lkEnvAddQuotSpec_cic_sound` (walks `lkEnvAddQuotSpec` → `lkLeanEnvAddQuotSpec` →
     `lkEnvIsQuotInitSpec` + `lkEnvAddQuotPure`).
   Every CPS-walking proof consumes `TcSoundOps[B]` and pure heap-layout contracts
   (`CValHeapFaithful`, `AddConstFaithful`, `QuotHeapFaithful`) with ZERO black-box `HasType`,
   `IsDefEq`, `HasTypeB`, `WFStd3`, or `False` assumptions!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency

-- Architecture & Accel isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / Accel imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then
    throwError "Env.DeclCicBridgeCore leaked forbidden imports: {bad.toList}"

/-! ## 1. Name-Freshness Alignment, Hook Discipline, & Bounded `VBudget` Constructors -/

public section

/-- Name-freshness alignment between `lkenv` and `env`: any name absent from `lkenv` is also
absent from `env`. Preserved inductively across every declaration step from empty
`({}, Spec.VEnv.empty)` by injectivity of `lkNameToVName`. -/
@[expose] def EnvFreshAligned (lkenv : LkEnv) (env : Spec.VEnv) : Prop :=
  ∀ nm : LkName, lkenv.find? nm = none → env.constants (lkNameToVName nm) = none

theorem envFreshAligned_empty : EnvFreshAligned {} Spec.VEnv.empty :=
  fun _ _ => rfl

/-- Extract lookup preservation and freshness from `lkenv.addConst ci = some lkenv'`. -/
theorem lkEnv_addConst_props {lkenv lkenv' : LkEnv} {ci : LkConstInfo}
    (hadd : lkenv.addConst ci = some lkenv') :
    lkenv.find? ci.name = none ∧
    lkenv'.quotInit = lkenv.quotInit ∧
    lkenv'.trustLevel = lkenv.trustLevel ∧
    lkenv'.find? ci.name = some ci ∧
    (∀ nm c, lkenv.find? nm = some c → lkenv'.find? nm = some c) ∧
    (∀ nm, lkenv'.find? nm = none → nm ≠ ci.name ∧ lkenv.find? nm = none) := by
  unfold LkEnv.addConst at hadd
  by_cases hc : lkenv.contains ci.name = true; · simp [hc] at hadd
  have hcF := Bool.eq_false_iff.mpr hc
  simp only [hcF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hadd
  have hnone : lkenv.find? ci.name = none := by
    unfold LkEnv.contains at hcF
    simpa [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] using hcF
  subst hadd
  refine ⟨hnone, rfl, rfl, by unfold LkEnv.find?; simp, ?_, ?_⟩
  · intro nm c hf
    have hne : (ci.name == nm) = false := beq_eq_false_iff_ne.mpr fun h => by
      subst h; rw [hnone] at hf; cases hf
    unfold LkEnv.find? at hf ⊢; simp only [List.find?_cons, hne]; exact hf
  · intro nm hf
    by_cases hEq : ci.name = nm
    · subst hEq; unfold LkEnv.find? at hf; simp at hf
    · have hne : (ci.name == nm) = false := beq_eq_false_iff_ne.mpr hEq
      unfold LkEnv.find? at hf; simp only [List.find?_cons, hne] at hf
      exact ⟨Ne.symm hEq, hf⟩

theorem envFreshAligned_addConstRaw {lkenv lkenv' : LkEnv} {env : Spec.VEnv}
    {ci : LkConstInfo} {vc : VConstant}
    (hal : EnvFreshAligned lkenv env) (hadd : lkenv.addConst ci = some lkenv') :
    EnvFreshAligned lkenv' (env.addConstRaw (lkNameToVName ci.name) vc) := by
  intro nm hnone
  obtain ⟨hne, hnone0⟩ := (lkEnv_addConst_props hadd).2.2.2.2.2 nm hnone
  have hneV : lkNameToVName nm ≠ lkNameToVName ci.name := fun h => hne (lkNameToVName_inj h)
  simp [Spec.VEnv.addConstRaw, hneV, hal nm hnone0]

theorem envFreshAligned_addDefn {lkenv lkenv' : LkEnv} {env : Spec.VEnv}
    {ci : LkConstInfo} {vc : VConstant} {df : VDefEq}
    (hal : EnvFreshAligned lkenv env) (hadd : lkenv.addConst ci = some lkenv') :
    EnvFreshAligned lkenv' ((env.addConstRaw (lkNameToVName ci.name) vc).addDefEq df) :=
  envFreshAligned_addConstRaw hal hadd

theorem envFreshAligned_addQuot {lkenv lkenv' : LkEnv} {env env' : Spec.VEnv}
    (hal : EnvFreshAligned lkenv env) (hadd : AddQuot lkenv env lkenv' env') :
    EnvFreshAligned lkenv' env' := by
  rcases hadd with ⟨_, rfl, rfl⟩ | ⟨_, hvd, _, _, hpres, hQ, hMk, hLift, hInd⟩
  · exact hal
  · cases hvd with
    | quot _ =>
      intro nm hnone
      have hneQ : lkNameToVName nm ≠ vNameQuot := fun h => by
        have heq : nm = lkStrName1 "Quot" :=
          lkNameToVName_inj (h.trans (lkNameToVName_lkStrName1 "Quot").symm)
        subst heq; rcases hQ with ⟨qv, hq, _, _⟩; rw [hq] at hnone; cases hnone
      have hneMk : lkNameToVName nm ≠ vNameQuotMk := fun h => by
        have heq : nm = lkStrName2 "Quot" "mk" :=
          lkNameToVName_inj (h.trans (lkNameToVName_lkStrName2 "Quot" "mk").symm)
        subst heq; rcases hMk with ⟨qv, hq, _, _⟩; rw [hq] at hnone; cases hnone
      have hneL : lkNameToVName nm ≠ vNameQuotLift := fun h => by
        have heq : nm = lkStrName2 "Quot" "lift" :=
          lkNameToVName_inj (h.trans (lkNameToVName_lkStrName2 "Quot" "lift").symm)
        subst heq; rcases hLift with ⟨qv, hq, _, _⟩; rw [hq] at hnone; cases hnone
      have hneI : lkNameToVName nm ≠ vNameQuotInd := fun h => by
        have heq : nm = lkStrName2 "Quot" "ind" :=
          lkNameToVName_inj (h.trans (lkNameToVName_lkStrName2 "Quot" "ind").symm)
        subst heq; rcases hInd with ⟨qv, hq, _, _⟩; rw [hq] at hnone; cases hnone
      have hnone0 : lkenv.find? nm = none := by
        cases hf : lkenv.find? nm with
        | none => rfl
        | some ci => rw [hpres nm ci hf] at hnone; cases hnone
      simp [Spec.VEnv.addQuot, Spec.VEnv.addDefEqList, Spec.VEnv.addConstRaw, hneQ, hneMk, hneL,
        hneI, hal nm hnone0]

theorem envFreshAligned_addInduct {lkenv lkenv' : LkEnv} {env env' : Spec.VEnv}
    {lps : List LkName} {nparams : Nat} {types : List LkInductiveType}
    (hal : EnvFreshAligned lkenv env)
    (hadd : AddInduct lkenv env lps nparams types false lkenv' env') :
    EnvFreshAligned lkenv' env' := by
  obtain ⟨_, _, vd, _, _, hlen, hvd, _, _, hpres, htypes⟩ := hadd
  cases hvd with
  | induct _ =>
    intro nm hnone
    have hnone0 : lkenv.find? nm = none := by
      cases hf : lkenv.find? nm with
      | none => rfl
      | some ci => rw [hpres nm ci hf] at hnone; cases hnone
    have hnotMem : lkNameToVName nm ∉ vd.allDeclaredNames := by
      intro hmem
      simp only [VInductDecl.allDeclaredNames, List.mem_append, List.mem_map,
        List.mem_flatMap] at hmem
      rcases hmem with (⟨vIt, hvMem, hEq⟩ | ⟨vIt, hvMem, vC, hvcMem, hEq⟩) | ⟨vIt, hvMem, hEq⟩
      · obtain ⟨d, hdLt, rfl⟩ := List.mem_iff_getElem.mp hvMem
        have hvIt : vd.types[d]? = some vd.types[d] := List.getElem?_eq_getElem hdLt
        have hdLt' : d < types.length := hlen ▸ hdLt
        obtain ⟨hnmEq, _, _, ⟨iv, hivFind, _⟩, _, _⟩ :=
          htypes d types[d] vd.types[d] (List.getElem?_eq_getElem hdLt') hvIt
        have hnm' : nm = types[d].name := lkNameToVName_inj (hEq.symm.trans hnmEq.symm)
        subst hnm'; rw [hivFind] at hnone; cases hnone
      · obtain ⟨d, hdLt, rfl⟩ := List.mem_iff_getElem.mp hvMem
        obtain ⟨ci, hciLt, rfl⟩ := List.mem_iff_getElem.mp hvcMem
        have hvIt : vd.types[d]? = some vd.types[d] := List.getElem?_eq_getElem hdLt
        have hdLt' : d < types.length := hlen ▸ hdLt
        obtain ⟨_, hctLen, _, _, hctors, _⟩ :=
          htypes d types[d] vd.types[d] (List.getElem?_eq_getElem hdLt') hvIt
        have hciLt' : ci < types[d].ctors.length := hctLen.symm ▸ hciLt
        obtain ⟨hcEq, _, ⟨cv, hcvFind, _⟩⟩ :=
          hctors ci types[d].ctors[ci] vd.types[d].ctors[ci]
            (List.getElem?_eq_getElem hciLt') (List.getElem?_eq_getElem hciLt)
        have hnm' : nm = types[d].ctors[ci].name := lkNameToVName_inj (hEq.symm.trans hcEq.symm)
        subst hnm'; rw [hcvFind] at hnone; cases hnone
      · obtain ⟨d, hdLt, rfl⟩ := List.mem_iff_getElem.mp hvMem
        have hvIt : vd.types[d]? = some vd.types[d] := List.getElem?_eq_getElem hdLt
        have hdLt' : d < types.length := hlen ▸ hdLt
        obtain ⟨_, _, _, _, _, ⟨rv, hrvFind, _⟩⟩ :=
          htypes d types[d] vd.types[d] (List.getElem?_eq_getElem hdLt') hvIt
        have hnm' : nm = vNameToLkName vd.types[d].name.mkRec :=
          lkNameToVName_inj (hEq.symm.trans (lkNameToVName_vNameToLkName _).symm)
        subst hnm'; rw [hrvFind] at hnone; cases hnone
    rw [addInduct_lookup_old hnotMem]
    exact hal nm hnone0

/-- Every canonical `std3` axiom (`propext`, `Quot.sound`, `Classical.choice`) unconditionally
obeys `RespectsStdHooks`! -/
theorem isStd3Safe_ax_respectsStdHooks {nm : VName} {uvars : Nat} {ty : VExpr}
    (hsafe : (VDecl.ax nm uvars ty).IsStd3Safe) :
    RespectsStdHooks (.ax nm uvars ty) := by
  simp only [VDecl.IsStd3Safe] at hsafe
  rcases hsafe with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · intro h; simp only [declDeclaredNames, List.mem_singleton] at h
      first
        | exact absurd h (VName.mkStr1_ne_of_ne (by decide))
        | exact absurd h (VName.mkStr2_ne_mkStr1 _ _ _)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · intro h; simp only [declDeclaredNames, List.mem_singleton] at h
      first
        | exact absurd h (VName.mkStr1_ne_mkStr2 _ _ _)
        | exact absurd h (VName.mkStr2_ne_of_snd_ne (by decide))
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · intro h; simp only [declDeclaredNames, List.mem_singleton] at h
      first
        | exact absurd h (VName.mkStr1_ne_mkStr2 _ _ _)
        | exact absurd h (VName.mkStr2_ne_of_fst_ne (by decide))

/-- `VDecl.quot` unconditionally obeys `RespectsStdHooks`. -/
theorem quot_respectsStdHooks : RespectsStdHooks .quot := by
  have hne : ∀ s : String, s ≠ "Quot" →
      VName.mkStr1 s ∉ [vNameQuot, vNameQuotMk, vNameQuotLift, vNameQuotInd] := by
    intro s hs hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h
    · exact VName.mkStr1_ne_of_ne hs h
    · exact VName.mkStr1_ne_mkStr2 _ _ _ h
    · exact VName.mkStr1_ne_mkStr2 _ _ _ h
    · exact VName.mkStr1_ne_mkStr2 _ _ _ h
  exact ⟨fun h => False.elim (hne "Eq" (by decide) h),
         fun h => False.elim (hne "Iff" (by decide) h),
         fun h => False.elim (hne "Nonempty" (by decide) h),
         fun _ => rfl, fun _ => rfl,
         fun h => False.elim (hne "False" (by decide) h)⟩

/-- Helper proving `RespectsStdHooks` for any single-name `.defn` or `.thm` outside the 6
reserved prelude hook names. -/
theorem singleName_respectsStdHooks {d : VDecl} {nm : VName}
    (hnames : declDeclaredNames d = [nm])
    (h1 : nm ≠ vNameEq) (h2 : nm ≠ vNameIff) (h3 : nm ≠ vNameNonempty)
    (h4 : nm ≠ vNameQuot) (h5 : nm ≠ vNameQuotMk) (h6 : nm ≠ stdFalseName) :
    RespectsStdHooks d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro hm; rw [hnames] at hm; simp only [List.mem_singleton] at hm
    first | exact absurd hm.symm h1 | exact absurd hm.symm h2 | exact absurd hm.symm h3
          | exact absurd hm.symm h4 | exact absurd hm.symm h5 | exact absurd hm.symm h6

/-- Bounded `VBudget` extension for a canonical `std3` axiom (`u ≤ 8`). -/
@[expose] def budAx8 (bud : VBudget) (nm : VName) : VBudget :=
  { okConst := fun c us => if c = nm then (∀ u ∈ us, u ≤ 8) else bud.okConst c us
  , okDefEq := bud.okDefEq }

/-- Bounded `VBudget` extension for a safe `defn` at valuations `okVal`. -/
@[expose] def budDefn8 (bud : VBudget) (nm : VName) (uvars : Nat) (ty val : VExpr)
    (okVal : List Nat → Prop) : VBudget :=
  { okConst := fun c us => if c = nm then okVal us else bud.okConst c us
  , okDefEq := fun df us =>
      if df = ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩ then okVal us
      else bud.okDefEq df us }

/-- Bounded `VBudget` extension for a `thm` at valuations `okVal`. -/
@[expose] def budThm8 (bud : VBudget) (nm : VName) (okVal : List Nat → Prop) : VBudget :=
  { okConst := fun c us => if c = nm then okVal us else bud.okConst c us
  , okDefEq := bud.okDefEq }

/-- Bounded `VBudget` extension for `VDecl.quot` (`u ≤ 8`, `w ≤ 8`). -/
@[expose] def budQuot8 (bud : VBudget) : VBudget :=
  { okConst := fun c us =>
      if c = vNameQuot ∨ c = vNameQuotMk ∨ c = vNameQuotInd then ∃ u, us = [u] ∧ u ≤ 8
      else if c = vNameQuotLift then ∃ u w, us = [u, w] ∧ u ≤ 8 ∧ w ≤ 8
      else bud.okConst c us
  , okDefEq := fun df us =>
      if df = vQuotIndDefEq then ∃ u, us = [u] ∧ u ≤ 8
      else if df = vQuotLiftDefEq then ∃ u w, us = [u, w] ∧ u ≤ 8 ∧ w ≤ 8
      else bud.okDefEq df us }

theorem addDeclB_quot8 {bud : VBudget} {env : Spec.VEnv} (hp : QuotPrecond env) :
    AddDeclB (fun k => k ≤ 8) bud env .quot (budQuot8 bud) env.addQuot := by
  have hLneQ : vNameQuotLift ≠ vNameQuot := VName.mkStr2_ne_mkStr1 "Quot" "lift" "Quot"
  have hLneMk : vNameQuotLift ≠ vNameQuotMk := VName.mkStr2_ne_of_snd_ne (by decide)
  have hLneInd : vNameQuotLift ≠ vNameQuotInd := VName.mkStr2_ne_of_snd_ne (by decide)
  have hDfNe : vQuotLiftDefEq ≠ vQuotIndDefEq := by
    intro h; injection h with hu; cases hu
  refine .quot hp
    (fun c us h1 h2 h3 h4 hok => by
      dsimp only [budQuot8] at hok
      rw [ite_eq_right (by intro hx; rcases hx with rfl | rfl | rfl <;> contradiction),
          ite_eq_right h3] at hok
      exact hok)
    (fun df us h1 h2 hok => by
      dsimp only [budQuot8] at hok
      rw [ite_eq_right h2, ite_eq_right h1] at hok; exact hok)
    (fun u hok => by
      rcases hok with h | h | h | h
      · dsimp only [budQuot8] at h; rw [ite_eq_left (Or.inl rfl)] at h
        rcases h with ⟨u', hu', hle⟩; injection hu' with hEq; subst hEq; exact hle
      · dsimp only [budQuot8] at h; rw [ite_eq_left (Or.inr (Or.inl rfl))] at h
        rcases h with ⟨u', hu', hle⟩; injection hu' with hEq; subst hEq; exact hle
      · dsimp only [budQuot8] at h; rw [ite_eq_left (Or.inr (Or.inr rfl))] at h
        rcases h with ⟨u', hu', hle⟩; injection hu' with hEq; subst hEq; exact hle
      · dsimp only [budQuot8] at h; rw [ite_eq_left rfl] at h
        rcases h with ⟨u', hu', hle⟩; injection hu' with hEq; subst hEq; exact hle)
    (fun u w hok => by
      rcases hok with h | h
      · dsimp only [budQuot8] at h
        have hnot3 : ¬ (vNameQuotLift = vNameQuot ∨ vNameQuotLift = vNameQuotMk ∨
            vNameQuotLift = vNameQuotInd) := by
          rintro (h1 | h2 | h3)
          · exact hLneQ h1
          · exact hLneMk h2
          · exact hLneInd h3
        rw [ite_eq_right hnot3, ite_eq_left rfl] at h
        rcases h with ⟨u', w', hEq, hu, hw⟩
        injection hEq with h1 h2; injection h2 with h3 _; subst h1; subst h3; exact ⟨hu, hw⟩
      · dsimp only [budQuot8] at h
        rw [ite_eq_right hDfNe, ite_eq_left rfl] at h
        rcases h with ⟨u', w', hEq, hu, hw⟩
        injection hEq with h1 h2; injection h2 with h3 _; subst h1; subst h3; exact ⟨hu, hw⟩)

theorem addDeclB_ax8 {bud : VBudget} {env : Spec.VEnv} {nm : VName} {uvars : Nat} {ty : VExpr}
    (hfresh : env.constants nm = none)
    (hsafe : (VDecl.ax nm uvars ty).IsStd3Safe)
    (hUses : ty.hasConst (fun n => (env.constants n).isNone) = false) :
    AddDeclB (fun k => k ≤ 8) bud env (.ax nm uvars ty) (budAx8 bud nm)
      (env.addConstRaw nm ⟨uvars, ty⟩) := by
  simp only [VDecl.IsStd3Safe] at hsafe
  rcases hsafe with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have hEqC : env.constants vNameEq ≠ none := by
      intro h0; simp [vPropextType, VExpr.apps, VExpr.hasConst, h0] at hUses
    have hIffC : env.constants vNameIff ≠ none := by
      intro h0; simp [vPropextType, VExpr.apps, VExpr.hasConst, h0] at hUses
    exact .axPropext hfresh hEqC hIffC
      (fun c us hne hok => by dsimp only [budAx8] at hok; rwa [ite_eq_right hne] at hok)
      (fun _ _ h => h)
  · have hEqC : env.constants vNameEq ≠ none := by
      intro h0; simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hUses
    have hQC : env.constants vNameQuot ≠ none := by
      intro h0; simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hUses
    have hMkC : env.constants vNameQuotMk ≠ none := by
      intro h0; simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hUses
    exact .axQuotSound hfresh hEqC hQC hMkC
      (fun c us hne hok => by dsimp only [budAx8] at hok; rwa [ite_eq_right hne] at hok)
      (fun _ _ h => h)
      (fun u hok => by
        dsimp only [budAx8] at hok; rw [ite_eq_left rfl] at hok; exact hok u List.mem_cons_self)
  · have hNeC : env.constants vNameNonempty ≠ none := by
      intro h0; simp [vClassicalChoiceType, VExpr.hasConst, h0] at hUses
    exact .axClassicalChoice hfresh hNeC
      (fun c us hne hok => by dsimp only [budAx8] at hok; rwa [ite_eq_right hne] at hok)
      (fun _ _ h => h)
      (fun u hok => by
        dsimp only [budAx8] at hok; rw [ite_eq_left rfl] at hok; exact hok u List.mem_cons_self)

/-- `TrEnv'` preservation for adding a single constant (`ax`, `defn`, `thm`, `opaque`). -/
theorem trEnv'_addConst_cic {lkenv lkenv' : LkEnv} {env env' : Spec.VEnv}
    {ci : LkConstInfo} {ty' : VExpr}
    (htr : TrEnv' lkenv env) (hwf' : env'.WF) (hle : env.LE env')
    (hadd : lkenv.addConst ci = some lkenv')
    (hnd : ci.toConstantVal.levelParams.Nodup)
    (htrTy : TrExprS env lkenv ci.toConstantVal.levelParams .empty ci.toConstantVal.type ty')
    (hisTy : env'.IsType ci.toConstantVal.levelParams.length [] ty')
    (hcIn' : env'.constants (lkNameToVName ci.name) =
      some ⟨ci.toConstantVal.levelParams.length, ty'⟩)
    (hNewDefn : ∀ dv, ci = .defnInfo dv → dv.safety = .safeDef →
      ∃ val', TrExprS env' lkenv' dv.toConstantVal.levelParams .empty dv.value val' ∧
        env'.IsDefEq dv.toConstantVal.levelParams.length []
          (.const (lkNameToVName dv.toConstantVal.name)
            (VLevel.params dv.toConstantVal.levelParams.length)) val' ty') :
    TrEnv' lkenv' env' := by
  obtain ⟨hnone, hqi', _, _, hpres, _⟩ := lkEnv_addConst_props hadd
  have hciTr : TrConstVal env' lkenv' ci.toConstantVal
      ⟨ci.toConstantVal.levelParams.length, ty'⟩ :=
    ⟨hnd, rfl, trExprS_mono_env hle hpres htrTy, hisTy⟩
  have hadd' : lkenv' =
      { constants := (ci.name, ci) :: lkenv.constants, quotInit := lkenv.quotInit,
        trustLevel := lkenv.trustLevel } := by
    unfold LkEnv.addConst at hadd
    have hcF : lkenv.contains ci.name = false := by unfold LkEnv.contains; simp [hnone]
    simp only [hcF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hadd; exact hadd.symm
  refine ⟨hwf', ?_, fun hq => by
    rw [hqi'] at hq; have hq0 := htr.quot_tr hq
    exact ⟨hle.1 _ _ hq0.1, hle.1 _ _ hq0.2.1, hle.1 _ _ hq0.2.2.1, hle.1 _ _ hq0.2.2.2.1,
      hle.2 _ hq0.2.2.2.2.1, hle.2 _ hq0.2.2.2.2.2⟩, ?_⟩
  · intro nm c hf; rw [hadd'] at hf; unfold LkEnv.find? at hf
    by_cases heq : ci.name = nm; · subst heq; simp at hf; subst hf; exact ⟨_, hcIn', hciTr⟩
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr heq] at hf
    obtain ⟨vc, hvc, hnd0, huv0, htr0, u0, hu0⟩ := htr.consts_tr nm c hf
    exact ⟨vc, hle.1 _ _ hvc, hnd0, huv0, trExprS_mono_env hle hpres htr0, u0, hu0.mono_env hle⟩
  · intro nm dv hfd hs; rw [hadd'] at hfd; unfold LkEnv.findDefn? LkEnv.find? at hfd
    by_cases heq : ci.name = nm
    · subst heq; simp only [List.find?_cons, beq_self_eq_true, Option.map_some] at hfd
      cases ci with
      | defnInfo dv0 =>
        simp only [Option.some.injEq] at hfd; subst hfd
        obtain ⟨val', htrV, hdeq⟩ := hNewDefn dv0 rfl hs
        exact ⟨⟨dv0.toConstantVal.levelParams.length, ty'⟩, val', hcIn', htrV, hdeq⟩
      | _ => simp at hfd
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr heq] at hfd
    obtain ⟨vc, val', hvc, htrV, hdeq⟩ := htr.defns_tr nm dv hfd hs
    exact ⟨vc, val', hle.1 _ _ hvc, trExprS_mono_env hle hpres htrV, hdeq.mono_env hle⟩

/-- Non-zero `lk_env_add_const` return codes always map to non-zero kernel error codes. -/
theorem lkQuotErrOfEnvRc_ne_zero {rc : BitVec 32} (hne : rc ≠ 0#32) :
    lkQuotErrOfEnvRc rc ≠ 0#32 := by
  unfold lkQuotErrOfEnvRc; rw [ite_eq_right hne]
  by_cases h2 : rc = 2#32
  · rw [ite_eq_left h2]; decide
  rw [ite_eq_right h2]
  by_cases h1 : rc = 1#32
  · rw [ite_eq_left h1]; decide
  rw [ite_eq_right h1]; decide

/-! ## 2. Pure Heap Contracts & Direct CPS-Walking Soundness Theorems -/

/-- Honest, non-tautological heap-realization contract for the pure C0 data-structure helpers
inside `lean__check_constant_val` and `lean__check_val_has_type`. Connects the C0 heap cells of
`(lkenv, cv, ops)` and links `cv.type`'s heap pointer to its `TrExprS env` denotation (`ty_denV`),
with ZERO typing, defeq, or `WFStd3` assumptions (`HasType`, `IsDefEq`, `HasTypeB`, `WFStd3`). -/
structure CValHeapFaithful (den : LkHeapDen) (addrs : LkTcCallbackAddrs)
    (S_st : Spec [i64, i64] [i32]) (rt pool envPtr cvalPtr opsPtr : BitVec 64)
    (env : Spec.VEnv) (lkenv : LkEnv) (cv : LkConstantVal) : Prop where
  ops_slot :
    ∀ {m : Mem 64} {off fnPtr : BitVec 64} {R : Mem 64 → Prop},
      den.denEnv m envPtr lkenv → (cell64 (opsPtr + off) fnPtr ⋆ R) m →
      (off = 0#64 → fnPtr = addrs.checkFn) ∧
      (off = 8#64 → fnPtr = addrs.ensureSortFn) ∧
      (off = 16#64 → fnPtr = addrs.isPropFn) ∧
      (off = 24#64 → fnPtr = addrs.isDefEqFn) ∧
      (off = 32#64 → fnPtr = addrs.addIndFn) ∧
      (off = 40#64 → fnPtr = addrs.tcCtx)
  err_zero_stable :
    ∀ {m mw mR : Mem 64} {oldE : BitVec 32},
      den.denEnv m envPtr lkenv →
      (cell (t := i32) (opsPtr + 48#64) oldE ⋆ Eq mR) m →
      (cell (t := i32) (opsPtr + 48#64) 0#32 ⋆ Eq mR) mw →
      den.denEnv mw envPtr lkenv ∧
      (∀ p e, den.denExpr m p e → den.denExpr mw p e) ∧
      (∀ p v, den.denVExpr m p v → den.denVExpr mw p v) ∧
      (∀ p l, den.denLps m p l → den.denLps mw p l)
  cval_fields :
    ∀ {m : Mem 64} {nmP lpsP tyP : BitVec 64} {R0 R1 R2 : Mem 64 → Prop},
      den.denEnv m envPtr lkenv →
      (cell64 (cvalPtr + 8#64) nmP ⋆ R0) m →
      (cell64 (cvalPtr + 16#64) lpsP ⋆ R1) m →
      (cell64 (cvalPtr + 24#64) tyP ⋆ R2) m →
      den.denName m nmP cv.name ∧ den.denLps m lpsP cv.levelParams ∧ den.denExpr m tyP cv.type
  cval_lps_ty :
    ∀ {m : Mem 64} {lpsP tyP : BitVec 64} {R1 R2 : Mem 64 → Prop},
      den.denEnv m envPtr lkenv →
      (cell64 (cvalPtr + 16#64) lpsP ⋆ R1) m →
      (cell64 (cvalPtr + 24#64) tyP ⋆ R2) m →
      den.denLps m lpsP cv.levelParams ∧ den.denExpr m tyP cv.type
  check_name_faithful :
    ∀ {nmP : BitVec 64} {m : Mem 64} {Q : Post [i32]},
      den.denEnv m envPtr lkenv → den.denName m nmP cv.name →
      lkCheckNameSpec (pool, envPtr, nmP, ()) m Q (fun _ _ _ _ => False) →
      lkCheckNameSpec (pool, envPtr, nmP, ()) m
        (fun (rc, ()) m1 => Q (rc, ()) m1 ∧ (rc = 0#32 → lkenv.find? cv.name = none ∧
          den.denEnv m1 envPtr lkenv ∧
          (∀ p l, den.denLps m p l → den.denLps m1 p l) ∧
          (∀ p e, den.denExpr m p e → den.denExpr m1 p e)))
        (fun _ _ _ _ => False)
  check_dup_faithful :
    ∀ {lpsP : BitVec 64} {xs : List LkName} {m : Mem 64},
      den.denLps m lpsP cv.levelParams → lkUpNameListAt m xs lpsP → xs = cv.levelParams
  struct_faithful :
    ∀ {eP : BitVec 64} {eE : LkExpr} {m : Mem 64} {Q : Post [i32]},
      den.denEnv m envPtr lkenv → den.denExpr m eP eE →
      S_st (rt, eP, ()) m Q (fun _ _ _ _ => False) →
      S_st (rt, eP, ()) m
        (fun (rc, ()) m1 => Q (rc, ()) m1 ∧
          (rc = 0#32 → eE.BVarRangeBounded ∧ den.denEnv m1 envPtr lkenv ∧
            den.denExpr m1 eP eE ∧
            (∀ p l, den.denLps m p l → den.denLps m1 p l) ∧
            (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
            (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
        (fun _ _ _ _ => False)
  expr_data_faithful :
    ∀ {eP : BitVec 64} {eE : LkExpr} {hdr : LeanObjHdr} {d : BitVec 64} {R : Mem 64 → Prop}
      {m : Mem 64},
      den.denExpr m eP eE →
      (LeanObjHdr.bytesRep.atPtr eP hdr ⋆
        cell64 (eP + 8#64 + (hdr.other.setWidth 64 <<< 3)) d ⋆ R) m →
      d = eE.data
  dec_preserves_env :
    ∀ {o : BitVec 64} {m : Mem 64} {Q : Post [i32]},
      den.denEnv m envPtr lkenv →
      (∃ v, den.denVExpr m o v) →
      lkDecCoreSpec (rt, o, ()) m Q (fun _ _ _ _ => False) →
      lkDecCoreSpec (rt, o, ()) m
        (fun r m1 => Q r m1 ∧ den.denEnv m1 envPtr lkenv ∧
          (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
          (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v) ∧
          (∀ p l, den.denLps m p l → den.denLps m1 p l))
        (fun _ _ _ _ => False)
  ty_denV :
    ∀ {m : Mem 64} {tyP : BitVec 64} {ty' : VExpr},
      den.denEnv m envPtr lkenv → den.denExpr m tyP cv.type →
      TrExprS env lkenv cv.levelParams .empty cv.type ty' →
      den.denVExpr m tyP ty'

/-- Pure heap-realization contract for `lk_env_add_const` (`lkEnvInsertCoreSpec`) on a single
`LkConstInfo`: mentions ZERO declarative CIC concepts (`Spec.VEnv`, `HasType`, `IsDefEq`,
`WFStd3`). -/
@[expose] def AddConstFaithful (den : LkHeapDen) (rt pool envPtr declPtr : BitVec 64)
    (lkenv : LkEnv) (ci : LkConstInfo) : Prop :=
  ∀ {m1 : Mem 64} {Q : Post [i32]},
    den.denEnv m1 envPtr lkenv →
    lkenv.find? ci.name = none →
    lkEnvInsertCoreSpec (rt, pool, envPtr, declPtr, 0#32, ()) m1 Q (fun _ _ _ _ => False) →
    lkEnvInsertCoreSpec (rt, pool, envPtr, declPtr, 0#32, ()) m1
      (fun (rc, ()) m2 =>
        Q (rc, ()) m2 ∧
        (rc = 0#32 → ∃ lkenv', den.denEnv m2 envPtr lkenv' ∧ lkenv.addConst ci = some lkenv'))
      (fun _ _ _ _ => False)

/-- Pure heap-preservation contract for `lk_env_update_clean_single`: updating the per-entry
`LK_ENTRY_STD3_CLEAN` bit preserves `den.denEnv m' envPtr lkenv'` (ZERO CIC assumptions). -/
@[expose] def CleanUpdFaithful (den : LkHeapDen)
    (S_upd : Spec [i64, i64, i64, i64] [i32]) (rt pool envPtr declPtr : BitVec 64) : Prop :=
  ∀ {lkenv' : LkEnv} {m2 : Mem 64} {Q : Post [i32]},
    den.denEnv m2 envPtr lkenv' →
    S_upd (rt, pool, envPtr, declPtr, ()) m2 Q (fun _ _ _ _ => False) →
    S_upd (rt, pool, envPtr, declPtr, ()) m2
      (fun r m3 => Q r m3 ∧ den.denEnv m3 envPtr lkenv')
      (fun _ _ _ _ => False)

/-- Pure heap-realization contract for `lk_env_add_quot` (`Env/Quot.lean`): mentions ZERO
declarative CIC concepts (`Spec.VEnv`, `HasType`, `IsDefEq`, `WFStd3`). Connects
`lkEnvIsQuotInitSpec` to `lkenv.quotInit` and (only when `lkenv.quotInit = false`) the
non-idempotent install path of `lkEnvAddQuotSpec` to `lkEnvAddQuotPure`. -/
structure QuotHeapFaithful (den : LkHeapDen)
    (S_eqv S_add : Spec [i64, i64, i64, i64] [i32])
    (S_find : Spec [i64, i64, i64, i64] [i64])
    (rt pool envPtr : BitVec 64) (lkenv : LkEnv) : Prop where
  quot_flag_faithful :
    ∀ {m : Mem 64} {Q : Post [i32]},
      den.denEnv m envPtr lkenv →
      lkEnvIsQuotInitSpec (envPtr, ()) m Q (fun _ _ _ _ => False) →
      lkEnvIsQuotInitSpec (envPtr, ()) m
        (fun (qi, ()) m1 => Q (qi, ()) m1 ∧ m1 = m ∧ (qi ≠ 0#32 ↔ lkenv.quotInit = true))
        (fun _ _ _ _ => False)
  quot_install_faithful :
    lkenv.quotInit = false →
    ∀ {m : Mem 64} {Q : Post [i32]},
      den.denEnv m envPtr lkenv →
      lkEnvAddQuotSpec S_eqv S_add S_find (rt, pool, envPtr, ()) m Q (fun _ _ _ _ => False) →
      lkEnvAddQuotSpec S_eqv S_add S_find (rt, pool, envPtr, ()) m
        (fun (rc, ()) m' =>
          Q (rc, ()) m' ∧
          (rc = 0#32 → ∃ lkenv', den.denEnv m' envPtr lkenv' ∧ lkEnvAddQuotPure lkenv = .ok lkenv'))
        (fun _ _ _ _ => False)

/-- Separation-logic frame tightening: tightens an arbitrary frame `R` around a singleton prefix `P`
and mutable `i32` cell `a` into an exact singleton frame `Eq mR`, while exposing the exact
complement `Eq mOther` of `cell (t := i32) a`! -/
theorem sep_err_zero_frame {P : Mem 64 → Prop} (hSing : ∀ m1 m2, P m1 → P m2 → m1 = m2)
    {a : BitVec 64} {oldE : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (P ⋆ cell (t := i32) a oldE ⋆ R) m) :
    ∃ mR mOther : Mem 64,
      (P ⋆ cell (t := i32) a oldE ⋆ Eq mR) m ∧
      (cell (t := i32) a oldE ⋆ Eq mOther) m ∧
      ∀ mw, (P ⋆ cell (t := i32) a 0#32 ⋆ Eq mR) mw →
        (P ⋆ cell (t := i32) a 0#32 ⋆ R) mw ∧ (cell (t := i32) a 0#32 ⋆ Eq mOther) mw := by
  have hEqSing : ∀ {x y a1 a2 : Mem 64}, (Eq x ⋆ Eq y) a1 → (Eq x ⋆ Eq y) a2 → a1 = a2 := by
    intro x y a1 a2 ha hb
    obtain ⟨_, _, hua, _, rfl, rfl⟩ := sep_iff.mp ha
    obtain ⟨_, _, hub, _, rfl, rfl⟩ := sep_iff.mp hb
    exact hua.symm.trans hub
  obtain ⟨mPC, mR, hu1, hd1, hPC, hR⟩ := sep_iff.mp hm
  obtain ⟨mP, mC, hu2, hd2, hP, hC⟩ := sep_iff.mp hPC
  have hTight : (P ⋆ cell (t := i32) a oldE ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mPC, mR, hu1, hd1, hPC, rfl⟩
  have hSwap : (cell (t := i32) a oldE ⋆ (Eq mP ⋆ Eq mR)) m := by
    have h0 : ((Eq mP ⋆ cell (t := i32) a oldE) ⋆ Eq mR) m :=
      sep_iff.mpr ⟨mPC, mR, hu1, hd1, sep_iff.mpr ⟨mP, mC, hu2, hd2, rfl, hC⟩, rfl⟩
    rw [sep_comm (p := Eq mP), sep_assoc] at h0; exact h0
  obtain ⟨mC0, mOther, huO, hdO, hCO, hMO⟩ := sep_iff.mp hSwap
  refine ⟨mR, mOther, hTight, sep_iff.mpr ⟨mC0, mOther, huO, hdO, hCO, rfl⟩, fun mw hmw => ?_⟩
  obtain ⟨mPC', mR', hu1', hd1', hPC', rfl⟩ := sep_iff.mp hmw
  refine ⟨sep_iff.mpr ⟨mPC', mR, hu1', hd1', hPC', hR⟩, ?_⟩
  obtain ⟨mP', mC', hu2', hd2', hP', hC'⟩ := sep_iff.mp hPC'
  have rflP : mP' = mP := hSing mP' mP hP' hP; subst mP'
  have hSwap' : (cell (t := i32) a 0#32 ⋆ (Eq mP ⋆ Eq mR)) mw := by
    have h0 : ((Eq mP ⋆ cell (t := i32) a 0#32) ⋆ Eq mR) mw :=
      sep_iff.mpr ⟨mPC', mR, hu1', hd1', sep_iff.mpr ⟨mP, mC', hu2', hd2', rfl, hC'⟩, rfl⟩
    rw [sep_comm (p := Eq mP), sep_assoc] at h0; exact h0
  obtain ⟨mC1, mO1, huO1, hdO1, hCO1, hMO1⟩ := sep_iff.mp hSwap'
  exact sep_iff.mpr ⟨mC1, mO1, huO1, hdO1, hCO1, hEqSing hMO hMO1⟩

theorem sep_cell64_pair_sing (a1 v1 a2 v2 : BitVec 64) :
    ∀ m1 m2, (cell64 a1 v1 ⋆ cell64 a2 v2) m1 → (cell64 a1 v1 ⋆ cell64 a2 v2) m2 → m1 = m2 := by
  intro m1 m2 h1 h2
  obtain ⟨_, _, hu1, _, h1a, h1b⟩ := sep_iff.mp h1
  obtain ⟨_, _, hu2, _, h2a, h2b⟩ := sep_iff.mp h2
  have e1 : _ = _ := h1a.symm.trans h2a
  have e2 : _ = _ := h1b.symm.trans h2b
  rw [← hu1, ← hu2, e1, e2]

theorem ops_slot_fn_ctx {den : LkHeapDen} {addrs : LkTcCallbackAddrs}
    {S_st : Spec [i64, i64] [i32]} {rt pool envPtr cvalPtr opsPtr : BitVec 64}
    {env : Spec.VEnv} {lkenv : LkEnv} {cv : LkConstantVal}
    (hfh : CValHeapFaithful den addrs S_st rt pool envPtr cvalPtr opsPtr env lkenv cv)
    {m : Mem 64} {off fnPtr tcCtx : BitVec 64} {oldE : BitVec 32} {R : Mem 64 → Prop}
    (hEnv : den.denEnv m envPtr lkenv)
    (hm : (cell64 (opsPtr + off) fnPtr ⋆ cell64 (opsPtr + 40#64) tcCtx ⋆
           cell (t := i32) (opsPtr + 48#64) oldE ⋆ R) m) :
    ((off = 0#64 → fnPtr = addrs.checkFn) ∧
     (off = 8#64 → fnPtr = addrs.ensureSortFn) ∧
     (off = 16#64 → fnPtr = addrs.isPropFn) ∧
     (off = 24#64 → fnPtr = addrs.isDefEqFn) ∧
     (off = 32#64 → fnPtr = addrs.addIndFn)) ∧
    tcCtx = addrs.tcCtx := by
  have ha : ((cell64 (opsPtr + off) fnPtr ⋆ cell64 (opsPtr + 40#64) tcCtx) ⋆
      (cell (t := i32) (opsPtr + 48#64) oldE ⋆ R)) m := by simpa only [sep_assoc] using hm
  have h1 := hfh.ops_slot hEnv (by simpa only [sep_assoc] using ha)
  have hb : (cell64 (opsPtr + 40#64) tcCtx ⋆
      (cell64 (opsPtr + off) fnPtr ⋆ (cell (t := i32) (opsPtr + 48#64) oldE ⋆ R))) m := by
    rw [sep_comm (p := cell64 (opsPtr + off) fnPtr)] at ha; simpa only [sep_assoc] using ha
  have h2 := hfh.ops_slot hEnv hb
  exact ⟨⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1⟩, h2.2.2.2.2.2 rfl⟩

theorem lkCheckNameSpec_mono_cic : SpecMono lkCheckNameSpec := by
  rintro ⟨pool, env, nm, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkCheckNameSpec] at h ⊢
  by_cases hb : env = 0#64 ∨ nm = 0#64
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hb] at h ⊢
    exact lkCps_mono lkEnvContainsSpec_mono h fun ⟨c, ⟨⟩⟩ m1 h1 => hi _ _ h1

/-- Shared 3-stage expression syntax-check walker (`S_st` → `no_mvar_no_fvar` → `no_loose_bvars`)
extracting `lkCheckNoMVarNoFVarPure eE = 0` and `lkCheckNoLooseBVarsPure eE = true` while preserving
`den.denEnv`, `den.denExpr`, `den.denLps`, and `den.denVExpr`. -/
theorem lkExprFlags_cic_walk
    {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {S_st : Spec [i64, i64] [i32]}
    (hStM : SpecMono S_st) {rt pool envPtr cvalPtr opsPtr ePtr : BitVec 64}
    {env : Spec.VEnv} {lkenv : LkEnv} {cv : LkConstantVal} {eE : LkExpr}
    (hfh : CValHeapFaithful den addrs S_st rt pool envPtr cvalPtr opsPtr env lkenv cv)
    {m : Mem 64} {errQ1 errQ2 : BitVec 32 → Mem 64 → Prop} {okK1 okK2 : Mem 64 → Prop}
    (hEnv : den.denEnv m envPtr lkenv) (hExpr : den.denExpr m ePtr eE)
    (hErr : ∀ e m', e ≠ 0#32 → errQ1 e m' → errQ2 e m')
    (hOk : ∀ m1,
      den.denEnv m1 envPtr lkenv → den.denExpr m1 ePtr eE →
      lkCheckNoMVarNoFVarPure eE = 0 → lkCheckNoLooseBVarsPure eE = true →
      (∀ p l, den.denLps m p l → den.denLps m1 p l) →
      (∀ p e, den.denExpr m p e → den.denExpr m1 p e) →
      (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v) →
      okK1 m1 → okK2 m1)
    (hSpec :
      lkCps S_st (rt, ePtr, ()) (fun (rc, ()) m1 =>
        lkExpVoidCps lkExpectOkRcSpec (rt, rc, ()) errQ1 (fun m2 =>
          lkCps lkCheckNoMVarNoFVarSpec (ePtr, ()) (fun (rc2, ()) m3 =>
            lkExpVoidCps lkExpectOkRcSpec (rt, rc2, ()) errQ1 (fun m4 =>
              lkCps lkCheckNoLooseBVarsSpec (ePtr, ()) (fun (rc3, ()) m5 =>
                lkExpVoidCps lkExpectOkRcSpec (rt, rc3, ()) errQ1 okK1 m5) m4) m3) m2) m1) m) :
    lkCps S_st (rt, ePtr, ()) (fun (rc, ()) m1 =>
      lkExpVoidCps lkExpectOkRcSpec (rt, rc, ()) errQ2 (fun m2 =>
        lkCps lkCheckNoMVarNoFVarSpec (ePtr, ()) (fun (rc2, ()) m3 =>
          lkExpVoidCps lkExpectOkRcSpec (rt, rc2, ()) errQ2 (fun m4 =>
            lkCps lkCheckNoLooseBVarsSpec (ePtr, ()) (fun (rc3, ()) m5 =>
              lkExpVoidCps lkExpectOkRcSpec (rt, rc3, ()) errQ2 okK2 m5) m4) m3) m2) m1) m := by
  have hExpP : ∀ {e : BitVec 32} {m' : Mem 64} {K1 K2 : Mem 64 → Prop},
      (e = 0#32 → K1 m' → K2 m') →
      lkExpVoidCps lkExpectOkRcSpec (rt, e, ()) errQ1 K1 m' →
      lkExpVoidCps lkExpectOkRcSpec (rt, e, ()) errQ2 K2 m' := by
    intro e m' K1 K2 hK h
    dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h ⊢
    by_cases he : e ≠ 0#32
    · rw [ite_eq_left he] at h ⊢; simp only [↓reduceIte] at h ⊢; exact hErr e m' he h
    · rw [ite_eq_right he] at h ⊢; simp only [Bool.true_eq_false, ↓reduceIte] at h ⊢
      exact hK (Classical.not_not.mp he) h
  refine lkCps_mono hStM (hfh.struct_faithful hEnv hExpr hSpec) fun ⟨e1s, ⟨⟩⟩ m1 ⟨h1, hSt1⟩ =>
    hExpP (fun he1s0 h1' => ?_) h1
  subst he1s0
  obtain ⟨hBnd, hEnv1, hExpr1, hLps1, hEx1, hVx1⟩ := hSt1 rfl
  have hMv : lkCps lkCheckNoMVarNoFVarSpec (ePtr, ())
      (fun (rc2, ()) m3 =>
        m3 = m1 ∧ (rc2 = 0#32 → lkCheckNoMVarNoFVarPure eE = 0) ∧
        lkExpVoidCps lkExpectOkRcSpec (rt, rc2, ()) errQ1
          (fun m4 => lkCps lkCheckNoLooseBVarsSpec (ePtr, ())
            (fun (rc3, ()) m5 => lkExpVoidCps lkExpectOkRcSpec (rt, rc3, ()) errQ1 okK1 m5) m4)
          m3) m1 := by
    dsimp only [lkCps, lkCheckNoMVarNoFVarSpec] at h1' ⊢
    by_cases hvb : ePtr = 0#64 ∨ isTaggedScalar ePtr = true
    · rw [ite_eq_left hvb] at h1' ⊢; exact ⟨rfl, fun h => absurd h (by decide), h1'⟩
    rw [ite_eq_right hvb] at h1' ⊢; rcases h1' with ⟨hdr, Rh, hmH, h1br⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    by_cases ht2 : hdr.tag.setWidth 32 = 2#32
    · rw [ite_eq_left ht2] at h1br ⊢; exact ⟨rfl, fun h => absurd h (by decide), h1br⟩
    rw [ite_eq_right ht2] at h1br ⊢
    by_cases htgt : (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
    · rw [ite_eq_left htgt] at h1br ⊢; exact ⟨rfl, fun h => absurd h (by decide), h1br⟩
    rw [ite_eq_right htgt] at h1br ⊢
    by_cases hcs : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
    · rw [ite_eq_left hcs] at h1br ⊢
      refine ⟨rfl, fun h => ?_, h1br⟩
      by_cases ht1 : hdr.tag.setWidth 32 = 1#32
      · rw [ite_eq_left ht1] at h; exact absurd h (by decide)
      · rw [ite_eq_right ht1] at h; exact absurd h (by decide)
    rw [ite_eq_right hcs] at h1br ⊢; rcases h1br with ⟨d, Rd, hmD, h2⟩
    refine ⟨d, Rd, hmD, rfl, ?_, h2⟩
    intro h0; have hdEq : d = eE.data := hfh.expr_data_faithful hExpr1 hmD
    by_cases hmv : (lkDataHasExprMVar d || lkDataHasLevelMVar d) = true
    · rw [ite_eq_left hmv] at h0; exact absurd h0 (by decide)
    rw [ite_eq_right hmv] at h0
    by_cases hfv : (hdr.tag.setWidth 32 = 1#32 || lkDataHasFVar d) = true
    · rw [ite_eq_left hfv] at h0; exact absurd h0 (by decide)
    rw [← lkCheckNoMVarNoFVar_data_sound eE hBnd, ← hdEq]
    have h1'' : (lkDataHasExprMVar d || lkDataHasLevelMVar d) = false := Bool.eq_false_iff.mpr hmv
    have h2'' : lkDataHasFVar d = false := by
      have hf' := Bool.eq_false_iff.mpr hfv
      simp only [Bool.or_eq_false_iff] at hf'; exact hf'.2
    simp [h1'', h2'']
  have hMvM : SpecMono lkCheckNoMVarNoFVarSpec := by
    rintro ⟨e, ⟨⟩⟩ m0 Qa Qb _ _ hs hi; dsimp only [lkCheckNoMVarNoFVarSpec] at hs ⊢
    by_cases h1a : e = 0#64 ∨ isTaggedScalar e = true
    · rw [ite_eq_left h1a] at hs ⊢; exact hi _ _ hs
    rw [ite_eq_right h1a] at hs ⊢; rcases hs with ⟨hd, Rh, hmh, hbr⟩; refine ⟨hd, Rh, hmh, ?_⟩
    by_cases h2a : hd.tag.setWidth 32 = 2#32; · rw [ite_eq_left h2a] at hbr ⊢; exact hi _ _ hbr
    rw [ite_eq_right h2a] at hbr ⊢
    by_cases h3a : (11#32 : BitVec 32).ult (hd.tag.setWidth 32) = true
    · rw [ite_eq_left h3a] at hbr ⊢; exact hi _ _ hbr
    rw [ite_eq_right h3a] at hbr ⊢
    by_cases h4a : hd.csSz.toNat < 16 + hd.other.toNat * 8
    · rw [ite_eq_left h4a] at hbr ⊢; exact hi _ _ hbr
    rw [ite_eq_right h4a] at hbr ⊢; rcases hbr with ⟨d, Rd, hmd, h5⟩; exact ⟨d, Rd, hmd, hi _ _ h5⟩
  have hLbM : SpecMono lkCheckNoLooseBVarsSpec := by
    rintro ⟨e, ⟨⟩⟩ m0 Qa Qb _ _ hs hi; dsimp only [lkCheckNoLooseBVarsSpec] at hs ⊢
    by_cases h1a : e = 0#64 ∨ isTaggedScalar e = true
    · rw [ite_eq_left h1a] at hs ⊢; exact hi _ _ hs
    rw [ite_eq_right h1a] at hs ⊢; rcases hs with ⟨hd, Rh, hmh, hbr⟩; refine ⟨hd, Rh, hmh, ?_⟩
    by_cases h2a : hd.tag.setWidth 32 = 0#32 ∨ (11#32 : BitVec 32).ult (hd.tag.setWidth 32) = true
    · rw [ite_eq_left h2a] at hbr ⊢; exact hi _ _ hbr
    rw [ite_eq_right h2a] at hbr ⊢
    by_cases h3a : hd.csSz.toNat < 16 + hd.other.toNat * 8
    · rw [ite_eq_left h3a] at hbr ⊢; exact hi _ _ hbr
    rw [ite_eq_right h3a] at hbr ⊢; rcases hbr with ⟨d, Rd, hmd, h4⟩; exact ⟨d, Rd, hmd, hi _ _ h4⟩
  refine lkCps_mono hMvM hMv fun ⟨rc2, ⟨⟩⟩ m2 ⟨hm2, hMvPureFn, h2⟩ =>
    hExpP (fun hrc20 h2' => ?_) h2
  subst m2; subst hrc20
  have hMvPure : lkCheckNoMVarNoFVarPure eE = 0 := hMvPureFn rfl
  have hLb : lkCps lkCheckNoLooseBVarsSpec (ePtr, ())
      (fun (rc3, ()) m5 =>
        m5 = m1 ∧ (rc3 = 0#32 → lkCheckNoLooseBVarsPure eE = true) ∧
        lkExpVoidCps lkExpectOkRcSpec (rt, rc3, ()) errQ1 okK1 m5) m1 := by
    dsimp only [lkCps, lkCheckNoLooseBVarsSpec] at h2' ⊢
    by_cases hvb : ePtr = 0#64 ∨ isTaggedScalar ePtr = true
    · rw [ite_eq_left hvb] at h2' ⊢; exact ⟨rfl, fun h => absurd h (by decide), h2'⟩
    rw [ite_eq_right hvb] at h2' ⊢; rcases h2' with ⟨hdr2, Rh2, hmH2, h2br⟩
    refine ⟨hdr2, Rh2, hmH2, ?_⟩
    by_cases ht02 : hdr2.tag.setWidth 32 = 0#32 ∨
        (11#32 : BitVec 32).ult (hdr2.tag.setWidth 32) = true
    · rw [ite_eq_left ht02] at h2br ⊢; exact ⟨rfl, fun h => absurd h (by decide), h2br⟩
    rw [ite_eq_right ht02] at h2br ⊢
    by_cases hcs2 : hdr2.csSz.toNat < 16 + hdr2.other.toNat * 8
    · rw [ite_eq_left hcs2] at h2br ⊢; exact ⟨rfl, fun h => absurd h (by decide), h2br⟩
    rw [ite_eq_right hcs2] at h2br ⊢; rcases h2br with ⟨d2, Rd2, hmD2, h3⟩
    refine ⟨d2, Rd2, hmD2, rfl, ?_, h3⟩
    intro h0; have hd2Eq : d2 = eE.data := hfh.expr_data_faithful hExpr1 hmD2
    by_cases hlb : lkDataLooseBVarRange d2 ≠ 0
    · rw [ite_eq_left hlb] at h0; exact absurd h0 (by decide)
    have h0d : lkDataLooseBVarRange eE.data = 0 := hd2Eq ▸ Classical.not_not.mp hlb
    simp [lkCheckNoLooseBVarsPure, lkCheckNoLooseBVars_data_sound hBnd h0d]
  refine lkCps_mono hLbM hLb fun ⟨rc3, ⟨⟩⟩ m3 ⟨hm3, hLbPureFn, h3⟩ =>
    hExpP (fun hrc30 h3' => ?_) h3
  subst m3; subst hrc30
  exact hOk m1 hEnv1 hExpr1 hMvPure (hLbPureFn rfl) hLps1 hEx1 hVx1 h3'

/-- **Direct CPS-Walking Soundness of `lean__check_constant_val` (Unbounded)**:
walks EVERY step of `lkLeanCheckConstantValSpec` (`safety = 1#32`), proving that whenever
`lean__check_constant_val` returns `(true, 0#32)`, `cv.name` is fresh in `lkenv`,
`cv.levelParams.Nodup`, existing `denExpr` denotations are preserved, and `cv.type` translates via
`TrExprS` to a well-formed sort-typed `VExpr` `ty'`
(`env.HasType cv.levelParams.length [] ty' (.sort u)`). -/
theorem lkLeanCheckConstantValSpec_cic_sound
    {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {Ψ : CodeSpecEnv}
    {S_st : Spec [i64, i64] [i32]} (hStM : SpecMono S_st)
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool envPtr cvalPtr opsPtr : BitVec 64}
    {cv : LkConstantVal}
    (htc : TcSoundOps den addrs Ψ env lkenv envPtr)
    (hfh : CValHeapFaithful den addrs S_st rt pool envPtr cvalPtr opsPtr env lkenv cv)
    {m : Mem 64} {Q : Post [.bool, i32]}
    (hEnv : den.denEnv m envPtr lkenv)
    (hSpec : lkLeanCheckConstantValSpec Ψ S_st
      (rt, pool, envPtr, cvalPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkLeanCheckConstantValSpec Ψ S_st
      (rt, pool, envPtr, cvalPtr, 1#32, opsPtr, ()) m
      (fun (ok, err, ()) m' =>
        Q (ok, err, ()) m' ∧
        (ok = false → err ≠ 0#32) ∧
        (ok = true →
          lkenv.find? cv.name = none ∧
          cv.levelParams.Nodup ∧
          den.denEnv m' envPtr lkenv ∧
          (∀ p e, den.denExpr m p e → den.denExpr m' p e) ∧
          ∃ (ty' : VExpr) (u : VLevel),
            TrExprS env lkenv cv.levelParams .empty cv.type ty' ∧
            env.HasType cv.levelParams.length [] ty' (.sort u) ∧
            ty'.WF cv.levelParams.length 0))
      (fun _ _ _ _ => False) := by
  let Q' : Post [.bool, i32] := fun (ok, err, ()) m' =>
    Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32) ∧
    (ok = true → lkenv.find? cv.name = none ∧ cv.levelParams.Nodup ∧
      den.denEnv m' envPtr lkenv ∧ (∀ p e, den.denExpr m p e → den.denExpr m' p e) ∧
      ∃ (ty' : VExpr) (u : VLevel),
        TrExprS env lkenv cv.levelParams .empty cv.type ty' ∧
        env.HasType cv.levelParams.length [] ty' (.sort u) ∧
        ty'.WF cv.levelParams.length 0)
  have hErr : ∀ {e : BitVec 32}, e ≠ 0#32 → ∀ m', Q (false, e, ()) m' → Q' (false, e, ()) m' :=
    fun he _ hq => ⟨hq, fun _ => he, fun h => by cases h⟩
  dsimp only [lkLeanCheckConstantValSpec] at hSpec ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ cvalPtr = 0#64 ∨ isTaggedScalar cvalPtr = true
  · rw [ite_eq_left h0] at hSpec ⊢; exact hErr (by decide) m hSpec
  rw [ite_eq_right h0] at hSpec ⊢
  by_cases hops : opsPtr = 0#64
  · rw [ite_eq_left hops] at hSpec ⊢; exact hErr (by decide) m hSpec
  rw [ite_eq_right hops] at hSpec ⊢
  rcases hSpec with ⟨chkFn, esFn, R0, hm0, hbr⟩; refine ⟨chkFn, esFn, R0, hm0, ?_⟩
  by_cases hfn : chkFn = 0#64 ∨ esFn = 0#64
  · rw [ite_eq_left hfn] at hbr ⊢; exact hErr (by decide) m hbr
  rw [ite_eq_right hfn] at hbr ⊢
  rcases hbr with ⟨nmP, Rn0, hmn0, lpsP, Rl0, hml0, tyP, Rt0, hmt0, hChkNm⟩
  have hFields := hfh.cval_fields hEnv hmn0 hml0 hmt0
  refine ⟨nmP, Rn0, hmn0, lpsP, Rl0, hml0, tyP, Rt0, hmt0, ?_⟩
  refine lkCps_mono lkCheckNameSpec_mono_cic (hfh.check_name_faithful hEnv hFields.1 hChkNm) ?_
  rintro ⟨e1, ⟨⟩⟩ m1 ⟨h1, hFresh1⟩; dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h1 ⊢
  by_cases he1 : e1 ≠ 0#32
  · rw [ite_eq_left he1] at h1 ⊢; exact hErr he1 m1 h1
  rw [ite_eq_right he1] at h1 ⊢
  have he10 : e1 = 0#32 := Classical.not_not.mp he1; subst he10
  obtain ⟨hFresh, hEnv1, hLps1Fn, hExpr1Fn⟩ := hFresh1 rfl
  have hLps1 := hLps1Fn lpsP cv.levelParams hFields.2.1
  have hTy1 := hExpr1Fn tyP cv.type hFields.2.2
  dsimp only [lkCheckDupUnivParamsSpec] at h1 ⊢
  by_cases hl0 : lpsP = 0#64
  · rw [ite_eq_left hl0] at h1 ⊢; dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h1 ⊢
    rw [ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)] at h1 ⊢
    exact hErr (by decide) m1 h1
  rw [ite_eq_right hl0] at h1 ⊢
  rcases h1 with ⟨xs, hxs, h2⟩; refine ⟨xs, hxs, ?_⟩
  have hxsEq : xs = cv.levelParams := hfh.check_dup_faithful hLps1 hxs; subst hxsEq
  dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h2 ⊢
  by_cases hnd : cv.levelParams.Nodup
  · rw [ite_eq_left hnd, ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)] at h2 ⊢
    refine lkExprFlags_cic_walk hStM hfh hEnv1 hTy1 (fun e m' he hq => hErr he m' hq)
      (fun m2 hEnv2 hTy2 hMvPure hLbPure hLps2Fn hExpr2Fn _ h5 => ?_) h2
    have hLps2 := hLps2Fn lpsP cv.levelParams hLps1
    dsimp only [lkExpValCps, lkTcExprCallSpec, lkCps] at h5 ⊢
    rcases h5 with ⟨fn1, tc1, oe1, R1, hm1, hk1⟩
    obtain ⟨hfn1s, rfl⟩ := ops_slot_fn_ctx hfh hEnv2 hm1
    have rflFn1 : fn1 = addrs.checkFn := hfn1s.1 rfl; subst rflFn1
    obtain ⟨mR1, mO1, hm1T, hmO1, hFrame1⟩ := sep_err_zero_frame (sep_cell64_pair_sing _ _ _ _)
      (by simpa only [sep_assoc] using hm1)
    refine ⟨addrs.checkFn, addrs.tcCtx, oe1, Eq mR1, by simpa only [sep_assoc] using hm1T,
      fun mw1 hmw1 => ?_⟩
    obtain ⟨hmw1R, hmw1O⟩ := hFrame1 mw1 (by simpa only [sep_assoc] using hmw1)
    obtain ⟨hEnvW1, hExprW1, _, hLpsW1⟩ := hfh.err_zero_stable hEnv2 hmO1 hmw1O
    have hCall1 := htc.check_sound hEnvW1 (hLpsW1 lpsP cv.levelParams hLps2)
      (hExprW1 tyP cv.type hTy2) hnd hMvPure hLbPure
      (hk1 mw1 (by simpa only [sep_assoc] using hmw1R))
    refine htc.codeSpec_mono _ _ _ _ _ _ _ hCall1
      fun ⟨raw1, ⟨⟩⟩ m3 ⟨⟨err1, R2, hm2, hbr1⟩, hS1⟩ => ?_
    refine ⟨err1, R2, hm2, ?_⟩
    by_cases hb1 : err1 ≠ 0#32 ∨ raw1 = 0#64
    · rw [ite_eq_left hb1] at hbr1 ⊢
      have hec1 : (if err1 ≠ 0#32 then err1 else 13#32) ≠ 0#32 := by
        by_cases h1e : err1 ≠ 0#32
        · rwa [ite_eq_left h1e]
        · rw [ite_eq_right h1e]; decide
      by_cases hr1 : raw1 ≠ 0#64
      · rw [ite_eq_left hr1] at hbr1 ⊢
        exact lkCps_mono lkDecCoreSpec_mono hbr1 fun _ m4 hq4 => hErr hec1 m4 hq4
      · rw [ite_eq_right hr1] at hbr1 ⊢; exact hErr hec1 m3 hbr1
    rw [ite_eq_right hb1] at hbr1 ⊢
    have he10' : err1 = 0#32 := Classical.not_not.mp fun hx => hb1 (Or.inl hx)
    have hr1ne : raw1 ≠ 0#64 := fun hx => hb1 (Or.inr hx)
    subst he10'
    obtain ⟨ty', sortE', htrTy, hDenSort, hHasSort, hTyWf, _, hEnv3, hExpr3Fn, _⟩ :=
      hS1 ⟨R2, hm2⟩ hr1ne
    have hTy3 := hExpr3Fn tyP cv.type (hExprW1 tyP cv.type hTy2)
    rcases hbr1 with ⟨fn2, tc2, oe2, R3, hm3, hk2⟩
    obtain ⟨hfn2s, rfl⟩ := ops_slot_fn_ctx hfh hEnv3 hm3
    have rflFn2 : fn2 = addrs.ensureSortFn := hfn2s.2.1 rfl; subst rflFn2
    obtain ⟨mR3, mO3, hm3T, hmO3, hFrame3⟩ := sep_err_zero_frame (sep_cell64_pair_sing _ _ _ _)
      (by simpa only [sep_assoc] using hm3)
    refine ⟨addrs.ensureSortFn, addrs.tcCtx, oe2, Eq mR3, by simpa only [sep_assoc] using hm3T,
      fun mw2 hmw2 => ?_⟩
    obtain ⟨hmw2R, hmw2O⟩ := hFrame3 mw2 (by simpa only [sep_assoc] using hmw2)
    obtain ⟨hEnvW2, hExprW2, hVExprW2, _⟩ := hfh.err_zero_stable hEnv3 hmO3 hmw2O
    have hCall2 := htc.ensure_sort_sound hEnvW2 (hVExprW2 raw1 sortE' hDenSort)
      (hExprW2 tyP cv.type hTy3) htrTy hHasSort (hk2 mw2 (by simpa only [sep_assoc] using hmw2R))
    refine htc.codeSpec_mono _ _ _ _ _ _ _ hCall2
      fun ⟨raw2, ⟨⟩⟩ m4 ⟨⟨err2, R4, hm4, hbr2⟩, hS2⟩ => ?_
    refine ⟨err2, R4, hm4, ?_⟩
    by_cases hb2 : err2 ≠ 0#32 ∨ raw2 = 0#64
    · rw [ite_eq_left hb2] at hbr2 ⊢
      have hec2 : (if err2 ≠ 0#32 then err2 else 7#32) ≠ 0#32 := by
        by_cases h2e : err2 ≠ 0#32
        · rwa [ite_eq_left h2e]
        · rw [ite_eq_right h2e]; decide
      by_cases hr2 : raw2 ≠ 0#64
      · rw [ite_eq_left hr2] at hbr2 ⊢
        exact lkCps_mono lkDecCoreSpec_mono hbr2 fun _ _ h5' =>
          lkCps_mono lkDecCoreSpec_mono h5' fun _ m6 hq6 => hErr hec2 m6 hq6
      · rw [ite_eq_right hr2] at hbr2 ⊢
        exact lkCps_mono lkDecCoreSpec_mono hbr2 fun _ m5 hq5 => hErr hec2 m5 hq5
    rw [ite_eq_right hb2] at hbr2 ⊢
    have he20' : err2 = 0#32 := Classical.not_not.mp fun hx => hb2 (Or.inl hx)
    have hr2ne : raw2 ≠ 0#64 := fun hx => hb2 (Or.inr hx)
    subst he20'
    obtain ⟨u', _, hHasSortU, hDenRaw2, hEnv4, hExpr4Fn, hVExpr4Fn⟩ := hS2 ⟨R4, hm4⟩ hr2ne
    have hDenRaw1_4 := hVExpr4Fn raw1 sortE' (hVExprW2 raw1 sortE' hDenSort)
    refine lkCps_mono lkDecCoreSpec_mono
      (hfh.dec_preserves_env hEnv4 ⟨.sort u', hDenRaw2⟩ hbr2)
      fun _ m5 ⟨h5', hEnv5, hExpr5Fn, hVExpr5Fn, _⟩ => ?_
    exact lkCps_mono lkDecCoreSpec_mono
      (hfh.dec_preserves_env hEnv5 ⟨sortE', hVExpr5Fn raw1 sortE' hDenRaw1_4⟩ h5')
      fun _ m6 ⟨hq6, hEnv6, hExpr6Fn, _, _⟩ =>
        ⟨hq6, (fun h => by cases h), fun _ =>
          ⟨hFresh, hnd, hEnv6,
            fun p e hp => hExpr6Fn p e (hExpr5Fn p e (hExpr4Fn p e
              (hExprW2 p e (hExpr3Fn p e (hExprW1 p e (hExpr2Fn p e (hExpr1Fn p e hp))))))),
            ty', u', htrTy, hHasSortU, hTyWf⟩⟩
  · rw [ite_eq_right hnd, ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)] at h2 ⊢
    exact hErr (by decide) m1 h2

/-- **Direct CPS-Walking Soundness of `lean__check_constant_val` (Bounded `≤ 8`)**:
walks EVERY step of `lkLeanCheckConstantValSpec` under `TcSoundOpsB (fun k => k ≤ 8) bud okVal`,
additionally extracting `ty'.hasConst (fun n => (env.constants n).isNone) = false` directly from
`TcSoundOpsB.check_bounded`! -/
theorem lkLeanCheckConstantValSpec_cic_sound_bounded
    {bud : VBudget} {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {Ψ : CodeSpecEnv}
    {S_st : Spec [i64, i64] [i32]} (hStM : SpecMono S_st)
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool envPtr cvalPtr opsPtr : BitVec 64}
    {cv : LkConstantVal} (okVal : List Nat → Prop)
    (htc : TcSoundOpsB (fun k => k ≤ 8) bud okVal den addrs Ψ env lkenv envPtr)
    (hfh : CValHeapFaithful den addrs S_st rt pool envPtr cvalPtr opsPtr env lkenv cv)
    {m : Mem 64} {Q : Post [.bool, i32]}
    (hEnv : den.denEnv m envPtr lkenv)
    (hSpec : lkLeanCheckConstantValSpec Ψ S_st
      (rt, pool, envPtr, cvalPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkLeanCheckConstantValSpec Ψ S_st
      (rt, pool, envPtr, cvalPtr, 1#32, opsPtr, ()) m
      (fun (ok, err, ()) m' =>
        Q (ok, err, ()) m' ∧
        (ok = false → err ≠ 0#32) ∧
        (ok = true →
          lkenv.find? cv.name = none ∧
          cv.levelParams.Nodup ∧
          den.denEnv m' envPtr lkenv ∧
          (∀ p e, den.denExpr m p e → den.denExpr m' p e) ∧
          ∃ (ty' : VExpr) (u : VLevel),
            TrExprS env lkenv cv.levelParams .empty cv.type ty' ∧
            env.HasType cv.levelParams.length [] ty' (.sort u) ∧
            ty'.WF cv.levelParams.length 0 ∧
            ty'.hasConst (fun n => (env.constants n).isNone) = false))
      (fun _ _ _ _ => False) := by
  let Q' : Post [.bool, i32] := fun (ok, err, ()) m' =>
    Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32) ∧
    (ok = true → lkenv.find? cv.name = none ∧ cv.levelParams.Nodup ∧
      den.denEnv m' envPtr lkenv ∧ (∀ p e, den.denExpr m p e → den.denExpr m' p e) ∧
      ∃ (ty' : VExpr) (u : VLevel),
        TrExprS env lkenv cv.levelParams .empty cv.type ty' ∧
        env.HasType cv.levelParams.length [] ty' (.sort u) ∧
        ty'.WF cv.levelParams.length 0 ∧
        ty'.hasConst (fun n => (env.constants n).isNone) = false)
  have hErr : ∀ {e : BitVec 32}, e ≠ 0#32 → ∀ m', Q (false, e, ()) m' → Q' (false, e, ()) m' :=
    fun he _ hq => ⟨hq, fun _ => he, fun h => by cases h⟩
  dsimp only [lkLeanCheckConstantValSpec] at hSpec ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ cvalPtr = 0#64 ∨ isTaggedScalar cvalPtr = true
  · rw [ite_eq_left h0] at hSpec ⊢; exact hErr (by decide) m hSpec
  rw [ite_eq_right h0] at hSpec ⊢
  by_cases hops : opsPtr = 0#64
  · rw [ite_eq_left hops] at hSpec ⊢; exact hErr (by decide) m hSpec
  rw [ite_eq_right hops] at hSpec ⊢
  rcases hSpec with ⟨chkFn, esFn, R0, hm0, hbr⟩; refine ⟨chkFn, esFn, R0, hm0, ?_⟩
  by_cases hfn : chkFn = 0#64 ∨ esFn = 0#64
  · rw [ite_eq_left hfn] at hbr ⊢; exact hErr (by decide) m hbr
  rw [ite_eq_right hfn] at hbr ⊢
  rcases hbr with ⟨nmP, Rn0, hmn0, lpsP, Rl0, hml0, tyP, Rt0, hmt0, hChkNm⟩
  have hFields := hfh.cval_fields hEnv hmn0 hml0 hmt0
  refine ⟨nmP, Rn0, hmn0, lpsP, Rl0, hml0, tyP, Rt0, hmt0, ?_⟩
  refine lkCps_mono lkCheckNameSpec_mono_cic (hfh.check_name_faithful hEnv hFields.1 hChkNm) ?_
  rintro ⟨e1, ⟨⟩⟩ m1 ⟨h1, hFresh1⟩; dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h1 ⊢
  by_cases he1 : e1 ≠ 0#32
  · rw [ite_eq_left he1] at h1 ⊢; exact hErr he1 m1 h1
  rw [ite_eq_right he1] at h1 ⊢
  have he10 : e1 = 0#32 := Classical.not_not.mp he1; subst he10
  obtain ⟨hFresh, hEnv1, hLps1Fn, hExpr1Fn⟩ := hFresh1 rfl
  have hLps1 := hLps1Fn lpsP cv.levelParams hFields.2.1
  have hTy1 := hExpr1Fn tyP cv.type hFields.2.2
  dsimp only [lkCheckDupUnivParamsSpec] at h1 ⊢
  by_cases hl0 : lpsP = 0#64
  · rw [ite_eq_left hl0] at h1 ⊢; dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h1 ⊢
    rw [ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)] at h1 ⊢
    exact hErr (by decide) m1 h1
  rw [ite_eq_right hl0] at h1 ⊢
  rcases h1 with ⟨xs, hxs, h2⟩; refine ⟨xs, hxs, ?_⟩
  have hxsEq : xs = cv.levelParams := hfh.check_dup_faithful hLps1 hxs; subst hxsEq
  dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h2 ⊢
  by_cases hnd : cv.levelParams.Nodup
  · rw [ite_eq_left hnd, ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)] at h2 ⊢
    refine lkExprFlags_cic_walk hStM hfh hEnv1 hTy1 (fun e m' he hq => hErr he m' hq)
      (fun m2 hEnv2 hTy2 hMvPure hLbPure hLps2Fn hExpr2Fn _ h5 => ?_) h2
    have hLps2 := hLps2Fn lpsP cv.levelParams hLps1
    dsimp only [lkExpValCps, lkTcExprCallSpec, lkCps] at h5 ⊢
    rcases h5 with ⟨fn1, tc1, oe1, R1, hm1, hk1⟩
    obtain ⟨hfn1s, rfl⟩ := ops_slot_fn_ctx hfh hEnv2 hm1
    have rflFn1 : fn1 = addrs.checkFn := hfn1s.1 rfl; subst rflFn1
    obtain ⟨mR1, mO1, hm1T, hmO1, hFrame1⟩ := sep_err_zero_frame (sep_cell64_pair_sing _ _ _ _)
      (by simpa only [sep_assoc] using hm1)
    refine ⟨addrs.checkFn, addrs.tcCtx, oe1, Eq mR1, by simpa only [sep_assoc] using hm1T,
      fun mw1 hmw1 => ?_⟩
    obtain ⟨hmw1R, hmw1O⟩ := hFrame1 mw1 (by simpa only [sep_assoc] using hmw1)
    obtain ⟨hEnvW1, hExprW1, _, hLpsW1⟩ := hfh.err_zero_stable hEnv2 hmO1 hmw1O
    have hCall1 := htc.check_bounded hEnvW1 (hLpsW1 lpsP cv.levelParams hLps2)
      (hExprW1 tyP cv.type hTy2) hnd hMvPure hLbPure
      (hk1 mw1 (by simpa only [sep_assoc] using hmw1R))
    refine htc.codeSpec_mono _ _ _ _ _ _ _ hCall1
      fun ⟨raw1, ⟨⟩⟩ m3 ⟨⟨err1, R2, hm2, hbr1⟩, hS1⟩ => ?_
    refine ⟨err1, R2, hm2, ?_⟩
    by_cases hb1 : err1 ≠ 0#32 ∨ raw1 = 0#64
    · rw [ite_eq_left hb1] at hbr1 ⊢
      have hec1 : (if err1 ≠ 0#32 then err1 else 13#32) ≠ 0#32 := by
        by_cases h1e : err1 ≠ 0#32
        · rwa [ite_eq_left h1e]
        · rw [ite_eq_right h1e]; decide
      by_cases hr1 : raw1 ≠ 0#64
      · rw [ite_eq_left hr1] at hbr1 ⊢
        exact lkCps_mono lkDecCoreSpec_mono hbr1 fun _ m4 hq4 => hErr hec1 m4 hq4
      · rw [ite_eq_right hr1] at hbr1 ⊢; exact hErr hec1 m3 hbr1
    rw [ite_eq_right hb1] at hbr1 ⊢
    have he10' : err1 = 0#32 := Classical.not_not.mp fun hx => hb1 (Or.inl hx)
    have hr1ne : raw1 ≠ 0#64 := fun hx => hb1 (Or.inr hx)
    subst he10'
    obtain ⟨ty', sortE', htrTy, hDenSort, hHasSort, hTyWf, _, hTyUses, _, _,
      hEnv3, hExpr3Fn, _⟩ := hS1 ⟨R2, hm2⟩ hr1ne
    have hTy3 := hExpr3Fn tyP cv.type (hExprW1 tyP cv.type hTy2)
    rcases hbr1 with ⟨fn2, tc2, oe2, R3, hm3, hk2⟩
    obtain ⟨hfn2s, rfl⟩ := ops_slot_fn_ctx hfh hEnv3 hm3
    have rflFn2 : fn2 = addrs.ensureSortFn := hfn2s.2.1 rfl; subst rflFn2
    obtain ⟨mR3, mO3, hm3T, hmO3, hFrame3⟩ := sep_err_zero_frame (sep_cell64_pair_sing _ _ _ _)
      (by simpa only [sep_assoc] using hm3)
    refine ⟨addrs.ensureSortFn, addrs.tcCtx, oe2, Eq mR3, by simpa only [sep_assoc] using hm3T,
      fun mw2 hmw2 => ?_⟩
    obtain ⟨hmw2R, hmw2O⟩ := hFrame3 mw2 (by simpa only [sep_assoc] using hmw2)
    obtain ⟨hEnvW2, hExprW2, hVExprW2, _⟩ := hfh.err_zero_stable hEnv3 hmO3 hmw2O
    have hCall2 := htc.ensure_sort_sound hEnvW2 (hVExprW2 raw1 sortE' hDenSort)
      (hExprW2 tyP cv.type hTy3) htrTy hHasSort (hk2 mw2 (by simpa only [sep_assoc] using hmw2R))
    refine htc.codeSpec_mono _ _ _ _ _ _ _ hCall2
      fun ⟨raw2, ⟨⟩⟩ m4 ⟨⟨err2, R4, hm4, hbr2⟩, hS2⟩ => ?_
    refine ⟨err2, R4, hm4, ?_⟩
    by_cases hb2 : err2 ≠ 0#32 ∨ raw2 = 0#64
    · rw [ite_eq_left hb2] at hbr2 ⊢
      have hec2 : (if err2 ≠ 0#32 then err2 else 7#32) ≠ 0#32 := by
        by_cases h2e : err2 ≠ 0#32
        · rwa [ite_eq_left h2e]
        · rw [ite_eq_right h2e]; decide
      by_cases hr2 : raw2 ≠ 0#64
      · rw [ite_eq_left hr2] at hbr2 ⊢
        exact lkCps_mono lkDecCoreSpec_mono hbr2 fun _ _ h5' =>
          lkCps_mono lkDecCoreSpec_mono h5' fun _ m6 hq6 => hErr hec2 m6 hq6
      · rw [ite_eq_right hr2] at hbr2 ⊢
        exact lkCps_mono lkDecCoreSpec_mono hbr2 fun _ m5 hq5 => hErr hec2 m5 hq5
    rw [ite_eq_right hb2] at hbr2 ⊢
    have he20' : err2 = 0#32 := Classical.not_not.mp fun hx => hb2 (Or.inl hx)
    have hr2ne : raw2 ≠ 0#64 := fun hx => hb2 (Or.inr hx)
    subst he20'
    obtain ⟨u', _, hHasSortU, hDenRaw2, hEnv4, hExpr4Fn, hVExpr4Fn⟩ := hS2 ⟨R4, hm4⟩ hr2ne
    have hDenRaw1_4 := hVExpr4Fn raw1 sortE' (hVExprW2 raw1 sortE' hDenSort)
    refine lkCps_mono lkDecCoreSpec_mono
      (hfh.dec_preserves_env hEnv4 ⟨.sort u', hDenRaw2⟩ hbr2)
      fun _ m5 ⟨h5', hEnv5, hExpr5Fn, hVExpr5Fn, _⟩ => ?_
    exact lkCps_mono lkDecCoreSpec_mono
      (hfh.dec_preserves_env hEnv5 ⟨sortE', hVExpr5Fn raw1 sortE' hDenRaw1_4⟩ h5')
      fun _ m6 ⟨hq6, hEnv6, hExpr6Fn, _, _⟩ =>
        ⟨hq6, (fun h => by cases h), fun _ =>
          ⟨hFresh, hnd, hEnv6,
            fun p e hp => hExpr6Fn p e (hExpr5Fn p e (hExpr4Fn p e
              (hExprW2 p e (hExpr3Fn p e (hExprW1 p e (hExpr2Fn p e (hExpr1Fn p e hp))))))),
            ty', u', htrTy, hHasSortU, hTyWf, hTyUses⟩⟩
  · rw [ite_eq_right hnd, ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)] at h2 ⊢
    exact hErr (by decide) m1 h2

/-- **Direct CPS-Walking Soundness of `lean__check_val_has_type` (Unbounded)**:
walks EVERY step of `lkLeanCheckValHasTypeSpec` (`safety = 1#32`), composing
`TcSoundOps.check_sound`, `TcSoundOps.is_def_eq_sound`, and `Spec.VEnv.HasType.defeq` to prove
`env.HasType ... val' ty'`. -/
theorem lkLeanCheckValHasTypeSpec_cic_sound
    {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {Ψ : CodeSpecEnv}
    {S_st : Spec [i64, i64] [i32]} (hStM : SpecMono S_st)
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool envPtr cvalPtr valPtr opsPtr : BitVec 64}
    {cv : LkConstantVal} {valE : LkExpr} {ty' : VExpr} {u : VLevel}
    (htc : TcSoundOps den addrs Ψ env lkenv envPtr)
    (hfh : CValHeapFaithful den addrs S_st rt pool envPtr cvalPtr opsPtr env lkenv cv)
    (hnd : cv.levelParams.Nodup)
    (htrTy : TrExprS env lkenv cv.levelParams .empty cv.type ty')
    (hTySort : env.HasType cv.levelParams.length [] ty' (.sort u))
    {m : Mem 64} {Q : Post [.bool, i32]}
    (hEnv : den.denEnv m envPtr lkenv) (hVal : den.denExpr m valPtr valE)
    (hSpec : lkLeanCheckValHasTypeSpec Ψ S_st
      (rt, envPtr, cvalPtr, valPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkLeanCheckValHasTypeSpec Ψ S_st
      (rt, envPtr, cvalPtr, valPtr, 1#32, opsPtr, ()) m
      (fun (ok, err, ()) m' =>
        Q (ok, err, ()) m' ∧
        (ok = false → err ≠ 0#32) ∧
        (ok = true →
          den.denEnv m' envPtr lkenv ∧
          ∃ val' : VExpr,
            TrExprS env lkenv cv.levelParams .empty valE val' ∧
            env.HasType cv.levelParams.length [] val' ty' ∧
            val'.WF cv.levelParams.length 0))
      (fun _ _ _ _ => False) := by
  let Q' : Post [.bool, i32] := fun (ok, err, ()) m' =>
    Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32) ∧
    (ok = true → den.denEnv m' envPtr lkenv ∧
      ∃ val' : VExpr, TrExprS env lkenv cv.levelParams .empty valE val' ∧
        env.HasType cv.levelParams.length [] val' ty' ∧ val'.WF cv.levelParams.length 0)
  have hErr : ∀ {e : BitVec 32}, e ≠ 0#32 → ∀ m', Q (false, e, ()) m' → Q' (false, e, ()) m' :=
    fun he _ hq => ⟨hq, fun _ => he, fun h => by cases h⟩
  dsimp only [lkLeanCheckValHasTypeSpec] at hSpec ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ cvalPtr = 0#64 ∨ isTaggedScalar cvalPtr = true
  · rw [ite_eq_left h0] at hSpec ⊢; exact hErr (by decide) m hSpec
  rw [ite_eq_right h0] at hSpec ⊢
  by_cases hops : opsPtr = 0#64
  · rw [ite_eq_left hops] at hSpec ⊢; exact hErr (by decide) m hSpec
  rw [ite_eq_right hops] at hSpec ⊢
  rcases hSpec with ⟨chkFn, deqFn, R0, hm0, hbr⟩; refine ⟨chkFn, deqFn, R0, hm0, ?_⟩
  by_cases hfn : chkFn = 0#64 ∨ deqFn = 0#64
  · rw [ite_eq_left hfn] at hbr ⊢; exact hErr (by decide) m hbr
  rw [ite_eq_right hfn] at hbr ⊢
  refine lkExprFlags_cic_walk hStM hfh hEnv hVal (fun e m' he hq => hErr he m' hq)
    (fun m1 hEnv1 hVal1 hMvPure hLbPure _ _ _ ⟨lpsP, Rl1, hml1, tyP, Rt1, hmt1, h4⟩ => ?_) hbr
  obtain ⟨hLps1, hTy1⟩ := hfh.cval_lps_ty hEnv1 hml1 hmt1
  refine ⟨lpsP, Rl1, hml1, tyP, Rt1, hmt1, ?_⟩
  dsimp only [lkExpValCps, lkTcExprCallSpec, lkCps] at h4 ⊢
  rcases h4 with ⟨fn1, tc1, oe1, R1, hm1, hk1⟩
  obtain ⟨hfn1s, rfl⟩ := ops_slot_fn_ctx hfh hEnv1 hm1
  have rflFn1 : fn1 = addrs.checkFn := hfn1s.1 rfl; subst rflFn1
  obtain ⟨mR1, mO1, hm1T, hmO1, hFrame1⟩ := sep_err_zero_frame (sep_cell64_pair_sing _ _ _ _)
    (by simpa only [sep_assoc] using hm1)
  refine ⟨addrs.checkFn, addrs.tcCtx, oe1, Eq mR1, by simpa only [sep_assoc] using hm1T,
    fun mw1 hmw1 => ?_⟩
  obtain ⟨hmw1R, hmw1O⟩ := hFrame1 mw1 (by simpa only [sep_assoc] using hmw1)
  obtain ⟨hEnvW1, hExprW1, _, hLpsW1⟩ := hfh.err_zero_stable hEnv1 hmO1 hmw1O
  have hCall1 := htc.check_sound hEnvW1 (hLpsW1 lpsP cv.levelParams hLps1)
    (hExprW1 valPtr valE hVal1) hnd hMvPure hLbPure
    (hk1 mw1 (by simpa only [sep_assoc] using hmw1R))
  refine htc.codeSpec_mono _ _ _ _ _ _ _ hCall1
    fun ⟨raw1, ⟨⟩⟩ m2 ⟨⟨err1, R2, hm2, hbr1⟩, hS1⟩ => ?_
  refine ⟨err1, R2, hm2, ?_⟩
  by_cases hb1 : err1 ≠ 0#32 ∨ raw1 = 0#64
  · rw [ite_eq_left hb1] at hbr1 ⊢
    have hec1 : (if err1 ≠ 0#32 then err1 else 13#32) ≠ 0#32 := by
      by_cases h1e : err1 ≠ 0#32
      · rwa [ite_eq_left h1e]
      · rw [ite_eq_right h1e]; decide
    by_cases hr1 : raw1 ≠ 0#64
    · rw [ite_eq_left hr1] at hbr1 ⊢
      exact lkCps_mono lkDecCoreSpec_mono hbr1 fun _ m3 hq3 => hErr hec1 m3 hq3
    · rw [ite_eq_right hr1] at hbr1 ⊢; exact hErr hec1 m2 hbr1
  rw [ite_eq_right hb1] at hbr1 ⊢
  have he10' : err1 = 0#32 := Classical.not_not.mp fun hx => hb1 (Or.inl hx)
  have hr1ne : raw1 ≠ 0#64 := fun hx => hb1 (Or.inr hx)
  subst he10'
  obtain ⟨val', valTy', htrVal, hDenValTy, hHasValTy, hValWf, _, hEnv2, hExpr2Fn, _⟩ :=
    hS1 ⟨R2, hm2⟩ hr1ne
  have hTy2 := hExpr2Fn tyP cv.type (hExprW1 tyP cv.type hTy1)
  have hDenTy2 : den.denVExpr m2 tyP ty' := hfh.ty_denV hEnv2 hTy2 htrTy
  dsimp only [lkExpBoolCps, lkTcIsDefEqSpec, lkCps] at hbr1 ⊢
  rcases hbr1 with ⟨fn2, tc2, oe2, R3, hm3, hk2⟩
  obtain ⟨hfn2s, rfl⟩ := ops_slot_fn_ctx hfh hEnv2 hm3
  have rflFn2 : fn2 = addrs.isDefEqFn := hfn2s.2.2.2.1 rfl; subst rflFn2
  obtain ⟨mR3, mO3, hm3T, hmO3, hFrame3⟩ := sep_err_zero_frame (sep_cell64_pair_sing _ _ _ _)
    (by simpa only [sep_assoc] using hm3)
  refine ⟨addrs.isDefEqFn, addrs.tcCtx, oe2, Eq mR3, by simpa only [sep_assoc] using hm3T,
    fun mw2 hmw2 => ?_⟩
  obtain ⟨hmw2R, hmw2O⟩ := hFrame3 mw2 (by simpa only [sep_assoc] using hmw2)
  obtain ⟨hEnvW2, _, hVExprW2, _⟩ := hfh.err_zero_stable hEnv2 hmO3 hmw2O
  have hDenRawW2 := hVExprW2 raw1 valTy' hDenValTy
  have hCall2 := htc.is_def_eq_sound hEnvW2 hDenRawW2 (hVExprW2 tyP ty' hDenTy2)
    hHasValTy hTySort (hk2 mw2 (by simpa only [sep_assoc] using hmw2R))
  refine htc.codeSpec_mono _ _ _ _ _ _ _ hCall2
    fun ⟨r2, ⟨⟩⟩ m3 ⟨⟨err2, R4, hm4, hbr2⟩, hS2⟩ => ?_
  refine ⟨err2, R4, hm4, ?_⟩
  by_cases he2 : err2 ≠ 0#32
  · rw [ite_eq_left he2] at hbr2 ⊢
    exact lkCps_mono lkDecCoreSpec_mono hbr2 fun _ m4 hq4 => hErr he2 m4 hq4
  rw [ite_eq_right he2] at hbr2 ⊢
  have he20' : err2 = 0#32 := Classical.not_not.mp he2; subst he20'
  by_cases hr2 : r2 = 0#32
  · subst hr2; simp only [ne_eq, not_true_eq_false, decide_false, ↓reduceIte] at hbr2 ⊢
    exact lkCps_mono lkDecCoreSpec_mono hbr2 fun _ m4 hq4 =>
      ⟨hq4, (fun _ => by decide), (fun h => by cases h)⟩
  simp only [ne_eq, hr2, not_false_eq_true, decide_true, Bool.true_eq_false, ↓reduceIte] at hbr2 ⊢
  obtain ⟨hDeq, hEnv3, hVExpr3Fn⟩ := hS2 ⟨R4, hm4⟩ hr2
  have hHasVal : env.HasType cv.levelParams.length [] val' ty' :=
    Spec.VEnv.HasType.defeq hDeq hHasValTy
  exact lkCps_mono lkDecCoreSpec_mono
    (hfh.dec_preserves_env hEnv3 ⟨valTy', hVExpr3Fn raw1 valTy' hDenRawW2⟩ hbr2)
    fun _ m4 ⟨hq4, hEnv4, _, _, _⟩ =>
      ⟨hq4, (fun h => by cases h), fun _ => ⟨hEnv4, val', htrVal, hHasVal, hValWf⟩⟩

/-- **Direct CPS-Walking Soundness of `lean__check_val_has_type` (Bounded `≤ 8`)**:
walks `lkLeanCheckValHasTypeSpec` under `TcSoundOpsB (fun k => k ≤ 8) bud`, composing
`check_bounded`, `is_def_eq_bounded`, and `IsDefEqB.defeq` to prove BOTH `env.HasType ... val' ty'`
AND `∀ us, us.length = cv.levelParams.length → okVal us → HasTypeB (fun k => k ≤ 8) bud env ...
val' ty'`. -/
theorem lkLeanCheckValHasTypeSpec_cic_sound_bounded
    {bud : VBudget} {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {Ψ : CodeSpecEnv}
    {S_st : Spec [i64, i64] [i32]} (hStM : SpecMono S_st)
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool envPtr cvalPtr valPtr opsPtr : BitVec 64}
    {cv : LkConstantVal} {valE : LkExpr} {ty' : VExpr} {u : VLevel}
    (okVal : List Nat → Prop)
    (htc : TcSoundOpsB (fun k => k ≤ 8) bud okVal den addrs Ψ env lkenv envPtr)
    (hfh : CValHeapFaithful den addrs S_st rt pool envPtr cvalPtr opsPtr env lkenv cv)
    (hnd : cv.levelParams.Nodup)
    (htrTy : TrExprS env lkenv cv.levelParams .empty cv.type ty')
    (hTySort : env.HasType cv.levelParams.length [] ty' (.sort u))
    {m : Mem 64} {Q : Post [.bool, i32]}
    (hEnv : den.denEnv m envPtr lkenv) (hVal : den.denExpr m valPtr valE)
    (hSpec : lkLeanCheckValHasTypeSpec Ψ S_st
      (rt, envPtr, cvalPtr, valPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkLeanCheckValHasTypeSpec Ψ S_st
      (rt, envPtr, cvalPtr, valPtr, 1#32, opsPtr, ()) m
      (fun (ok, err, ()) m' =>
        Q (ok, err, ()) m' ∧
        (ok = false → err ≠ 0#32) ∧
        (ok = true →
          den.denEnv m' envPtr lkenv ∧
          ∃ val' : VExpr,
            TrExprS env lkenv cv.levelParams .empty valE val' ∧
            env.HasType cv.levelParams.length [] val' ty' ∧
            val'.WF cv.levelParams.length 0 ∧
            val'.hasConst (fun n => (env.constants n).isNone) = false ∧
            ∀ us, us.length = cv.levelParams.length → okVal us →
              HasTypeB (fun k => k ≤ 8) bud env cv.levelParams.length (fun i => us.getD i 0) []
                val' ty'))
      (fun _ _ _ _ => False) := by
  let Q' : Post [.bool, i32] := fun (ok, err, ()) m' =>
    Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32) ∧
    (ok = true → den.denEnv m' envPtr lkenv ∧
      ∃ val' : VExpr, TrExprS env lkenv cv.levelParams .empty valE val' ∧
        env.HasType cv.levelParams.length [] val' ty' ∧ val'.WF cv.levelParams.length 0 ∧
        val'.hasConst (fun n => (env.constants n).isNone) = false ∧
        ∀ us, us.length = cv.levelParams.length → okVal us →
          HasTypeB (fun k => k ≤ 8) bud env cv.levelParams.length (fun i => us.getD i 0) []
            val' ty')
  have hErr : ∀ {e : BitVec 32}, e ≠ 0#32 → ∀ m', Q (false, e, ()) m' → Q' (false, e, ()) m' :=
    fun he _ hq => ⟨hq, fun _ => he, fun h => by cases h⟩
  dsimp only [lkLeanCheckValHasTypeSpec] at hSpec ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ cvalPtr = 0#64 ∨ isTaggedScalar cvalPtr = true
  · rw [ite_eq_left h0] at hSpec ⊢; exact hErr (by decide) m hSpec
  rw [ite_eq_right h0] at hSpec ⊢
  by_cases hops : opsPtr = 0#64
  · rw [ite_eq_left hops] at hSpec ⊢; exact hErr (by decide) m hSpec
  rw [ite_eq_right hops] at hSpec ⊢
  rcases hSpec with ⟨chkFn, deqFn, R0, hm0, hbr⟩; refine ⟨chkFn, deqFn, R0, hm0, ?_⟩
  by_cases hfn : chkFn = 0#64 ∨ deqFn = 0#64
  · rw [ite_eq_left hfn] at hbr ⊢; exact hErr (by decide) m hbr
  rw [ite_eq_right hfn] at hbr ⊢
  refine lkExprFlags_cic_walk hStM hfh hEnv hVal (fun e m' he hq => hErr he m' hq)
    (fun m1 hEnv1 hVal1 hMvPure hLbPure _ _ _ ⟨lpsP, Rl1, hml1, tyP, Rt1, hmt1, h4⟩ => ?_) hbr
  obtain ⟨hLps1, hTy1⟩ := hfh.cval_lps_ty hEnv1 hml1 hmt1
  refine ⟨lpsP, Rl1, hml1, tyP, Rt1, hmt1, ?_⟩
  dsimp only [lkExpValCps, lkTcExprCallSpec, lkCps] at h4 ⊢
  rcases h4 with ⟨fn1, tc1, oe1, R1, hm1, hk1⟩
  obtain ⟨hfn1s, rfl⟩ := ops_slot_fn_ctx hfh hEnv1 hm1
  have rflFn1 : fn1 = addrs.checkFn := hfn1s.1 rfl; subst rflFn1
  obtain ⟨mR1, mO1, hm1T, hmO1, hFrame1⟩ := sep_err_zero_frame (sep_cell64_pair_sing _ _ _ _)
    (by simpa only [sep_assoc] using hm1)
  refine ⟨addrs.checkFn, addrs.tcCtx, oe1, Eq mR1, by simpa only [sep_assoc] using hm1T,
    fun mw1 hmw1 => ?_⟩
  obtain ⟨hmw1R, hmw1O⟩ := hFrame1 mw1 (by simpa only [sep_assoc] using hmw1)
  obtain ⟨hEnvW1, hExprW1, _, hLpsW1⟩ := hfh.err_zero_stable hEnv1 hmO1 hmw1O
  have hCall1 := htc.check_bounded hEnvW1 (hLpsW1 lpsP cv.levelParams hLps1)
    (hExprW1 valPtr valE hVal1) hnd hMvPure hLbPure
    (hk1 mw1 (by simpa only [sep_assoc] using hmw1R))
  refine htc.codeSpec_mono _ _ _ _ _ _ _ hCall1
    fun ⟨raw1, ⟨⟩⟩ m2 ⟨⟨err1, R2, hm2, hbr1⟩, hS1⟩ => ?_
  refine ⟨err1, R2, hm2, ?_⟩
  by_cases hb1 : err1 ≠ 0#32 ∨ raw1 = 0#64
  · rw [ite_eq_left hb1] at hbr1 ⊢
    have hec1 : (if err1 ≠ 0#32 then err1 else 13#32) ≠ 0#32 := by
      by_cases h1e : err1 ≠ 0#32
      · rwa [ite_eq_left h1e]
      · rw [ite_eq_right h1e]; decide
    by_cases hr1 : raw1 ≠ 0#64
    · rw [ite_eq_left hr1] at hbr1 ⊢
      exact lkCps_mono lkDecCoreSpec_mono hbr1 fun _ m3 hq3 => hErr hec1 m3 hq3
    · rw [ite_eq_right hr1] at hbr1 ⊢; exact hErr hec1 m2 hbr1
  rw [ite_eq_right hb1] at hbr1 ⊢
  have he10' : err1 = 0#32 := Classical.not_not.mp fun hx => hb1 (Or.inl hx)
  have hr1ne : raw1 ≠ 0#64 := fun hx => hb1 (Or.inr hx)
  subst he10'
  obtain ⟨val', valTy', htrVal, hDenValTy, hHasValTy, hValWf, _, hValUses, _, hHasValTyB,
    hEnv2, hExpr2Fn, _⟩ := hS1 ⟨R2, hm2⟩ hr1ne
  have hTy2 := hExpr2Fn tyP cv.type (hExprW1 tyP cv.type hTy1)
  have hDenTy2 : den.denVExpr m2 tyP ty' := hfh.ty_denV hEnv2 hTy2 htrTy
  dsimp only [lkExpBoolCps, lkTcIsDefEqSpec, lkCps] at hbr1 ⊢
  rcases hbr1 with ⟨fn2, tc2, oe2, R3, hm3, hk2⟩
  obtain ⟨hfn2s, rfl⟩ := ops_slot_fn_ctx hfh hEnv2 hm3
  have rflFn2 : fn2 = addrs.isDefEqFn := hfn2s.2.2.2.1 rfl; subst rflFn2
  obtain ⟨mR3, mO3, hm3T, hmO3, hFrame3⟩ := sep_err_zero_frame (sep_cell64_pair_sing _ _ _ _)
    (by simpa only [sep_assoc] using hm3)
  refine ⟨addrs.isDefEqFn, addrs.tcCtx, oe2, Eq mR3, by simpa only [sep_assoc] using hm3T,
    fun mw2 hmw2 => ?_⟩
  obtain ⟨hmw2R, hmw2O⟩ := hFrame3 mw2 (by simpa only [sep_assoc] using hmw2)
  obtain ⟨hEnvW2, _, hVExprW2, _⟩ := hfh.err_zero_stable hEnv2 hmO3 hmw2O
  have hDenRawW2 := hVExprW2 raw1 valTy' hDenValTy
  have hCall2 := htc.is_def_eq_bounded hEnvW2 hDenRawW2 (hVExprW2 tyP ty' hDenTy2)
    hHasValTy hTySort (hk2 mw2 (by simpa only [sep_assoc] using hmw2R))
  refine htc.codeSpec_mono _ _ _ _ _ _ _ hCall2
    fun ⟨r2, ⟨⟩⟩ m3 ⟨⟨err2, R4, hm4, hbr2⟩, hS2⟩ => ?_
  refine ⟨err2, R4, hm4, ?_⟩
  by_cases he2 : err2 ≠ 0#32
  · rw [ite_eq_left he2] at hbr2 ⊢
    exact lkCps_mono lkDecCoreSpec_mono hbr2 fun _ m4 hq4 => hErr he2 m4 hq4
  rw [ite_eq_right he2] at hbr2 ⊢
  have he20' : err2 = 0#32 := Classical.not_not.mp he2; subst he20'
  by_cases hr2 : r2 = 0#32
  · subst hr2; simp only [ne_eq, not_true_eq_false, decide_false, ↓reduceIte] at hbr2 ⊢
    exact lkCps_mono lkDecCoreSpec_mono hbr2 fun _ m4 hq4 =>
      ⟨hq4, (fun _ => by decide), (fun h => by cases h)⟩
  simp only [ne_eq, hr2, not_false_eq_true, decide_true, Bool.true_eq_false, ↓reduceIte] at hbr2 ⊢
  obtain ⟨hDeq, hDeqB, hEnv3, hVExpr3Fn⟩ := hS2 ⟨R4, hm4⟩ hr2
  have hHasVal : env.HasType cv.levelParams.length [] val' ty' :=
    Spec.VEnv.HasType.defeq hDeq hHasValTy
  have hHasValB : ∀ us, us.length = cv.levelParams.length → okVal us →
      HasTypeB (fun k => k ≤ 8) bud env cv.levelParams.length (fun i => us.getD i 0) [] val' ty' :=
    fun us hlen hok =>
      let ⟨_, huB, hdeqB⟩ := hDeqB us hlen hok
      .defeq huB hdeqB (hHasValTyB us hlen hok)
  exact lkCps_mono lkDecCoreSpec_mono
    (hfh.dec_preserves_env hEnv3 ⟨valTy', hVExpr3Fn raw1 valTy' hDenRawW2⟩ hbr2)
    fun _ m4 ⟨hq4, hEnv4, _, _, _⟩ =>
      ⟨hq4, (fun h => by cases h),
        fun _ => ⟨hEnv4, val', htrVal, hHasVal, hValWf, hValUses, hHasValB⟩⟩

/-- **Direct Compiled CPS Proof: `lean__add_mutual` ALWAYS Rejects `vs = []` and
`safety = .safeDef`**: even when `check = 0#32`! Walks `lkLeanAddMutualSpec` directly and proves
`ok = false ∧ err = 13#32`. -/
theorem lkLeanAddMutualSpec_rejects_safe
    {S_chkCv S_chkVal : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32]}
    {S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32]}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {check : BitVec 32} {m : Mem 64}
    {Q : Post [.bool, i32]}
    (hSafeOrEmpty :
      ∀ vs R0 hd R1 saf R2,
        (cell64 (declPtr + 8#64) vs ⋆ R0) m →
        (vs = 0#64 ∨ isTaggedScalar vs = true) ∨
        ((cell64 (vs + 8#64) hd ⋆ R1) m →
          (cell (t := i8) (hd + 40#64) saf ⋆ R2) m → saf.setWidth 32 = 1#32))
    (hSpec : lkLeanAddMutualSpec S_chkCv S_chkVal S_store
      (rt, pool, envPtr, declPtr, check, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkLeanAddMutualSpec S_chkCv S_chkVal S_store
      (rt, pool, envPtr, declPtr, check, opsPtr, ()) m
      (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ ok = false ∧ err = 13#32)
      (fun _ _ _ _ => False) := by
  dsimp only [lkLeanAddMutualSpec] at hSpec ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64 ∨ isTaggedScalar declPtr = true
  · rw [ite_eq_left h0] at hSpec ⊢; exact ⟨hSpec, rfl, rfl⟩
  rw [ite_eq_right h0] at hSpec ⊢
  dsimp only [lkCps, lkObjTagSpec] at hSpec ⊢
  have hns : isTaggedScalar declPtr = false :=
    Bool.eq_false_iff.mpr fun hx => h0 (Or.inr (Or.inr (Or.inr hx)))
  rw [hns] at hSpec ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hSpec ⊢
  rcases hSpec with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  by_cases hk5 : hdr.tag.setWidth 32 ≠ 5#32
  · rw [ite_eq_left hk5] at hbr ⊢; exact ⟨hbr, trivial, trivial⟩
  rw [ite_eq_right hk5] at hbr ⊢
  rcases hbr with ⟨vs, R0, hm0, hbr1⟩; refine ⟨vs, R0, hm0, ?_⟩
  by_cases hvs : vs = 0#64 ∨ isTaggedScalar vs = true
  · rw [ite_eq_left hvs] at hbr1 ⊢; exact ⟨hbr1, trivial, trivial⟩
  rw [ite_eq_right hvs] at hbr1 ⊢
  rcases hbr1 with ⟨hd, R1, hm1, saf, R2, hm2, hbr2⟩
  refine ⟨hd, R1, hm1, saf, R2, hm2, ?_⟩
  have h1 : saf.setWidth 32 = 1#32 := by
    rcases hSafeOrEmpty vs R0 hd R1 saf R2 hm0 with hE | hS
    · exact False.elim (hvs hE)
    · exact hS hm1 hm2
  dsimp only at hbr2 ⊢
  rw [ite_eq_left h1] at hbr2 ⊢; exact ⟨hbr2, trivial, trivial⟩

/-- **Direct CPS-Walking Soundness of `lk_env_add_quot`**:
walks `lkEnvAddQuotSpec` → `lkLeanEnvAddQuotSpec` → `rt = 0 ∨ env = 0` → `lkEnvIsQuotInitSpec`.
On the idempotent path (`lkenv.quotInit = true`), directly proves `rc = 0#32` with unchanged
`(m, lkenv)` and `lkEnvAddQuotPure lkenv = .ok lkenv`; on the fresh-install path
(`lkenv.quotInit = false`), applies `QuotHeapFaithful.quot_install_faithful`. -/
theorem lkEnvAddQuotSpec_cic_sound
    {den : LkHeapDen} {S_eqv S_add : Spec [i64, i64, i64, i64] [i32]}
    {S_find : Spec [i64, i64, i64, i64] [i64]}
    {rt pool envPtr : BitVec 64} {lkenv : LkEnv}
    (hqf : QuotHeapFaithful den S_eqv S_add S_find rt pool envPtr lkenv)
    {m : Mem 64} {Q : Post [i32]}
    (hEnv : den.denEnv m envPtr lkenv)
    (hSpec : lkEnvAddQuotSpec S_eqv S_add S_find (rt, pool, envPtr, ()) m Q
      (fun _ _ _ _ => False)) :
    lkEnvAddQuotSpec S_eqv S_add S_find (rt, pool, envPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 → ∃ lkenv', den.denEnv m' envPtr lkenv' ∧ lkEnvAddQuotPure lkenv = .ok lkenv'))
      (fun _ _ _ _ => False) := by
  cases hqi : lkenv.quotInit with
  | false => exact hqf.quot_install_faithful hqi hEnv hSpec
  | true =>
    dsimp only [lkEnvAddQuotSpec, lkLeanEnvAddQuotSpec, lkCps] at hSpec ⊢
    by_cases hb : rt = 0#64 ∨ envPtr = 0#64
    · rw [ite_eq_left hb] at hSpec ⊢
      exact ⟨hSpec, fun h => absurd h (by decide)⟩
    rw [ite_eq_right hb] at hSpec ⊢
    refine lkCps_mono lkEnvIsQuotInitSpec_mono (hqf.quot_flag_faithful hEnv hSpec) ?_
    rintro ⟨qi, ⟨⟩⟩ m1 ⟨h1, rfl, hiff⟩
    have hqiNe : qi ≠ 0#32 := hiff.mpr hqi
    rw [ite_eq_left hqiNe] at h1 ⊢
    exact ⟨h1, fun _ => ⟨lkenv, hEnv, by simp [lkEnvAddQuotPure, hqi]⟩⟩

theorem lkLeanCheckValHasTypeSpec_mono_cic {Ψ : CodeSpecEnv} {S_st : Spec [i64, i64] [i32]}
    (hΨm : CodeSpecMono Ψ) (hStM : SpecMono S_st) :
    SpecMono (lkLeanCheckValHasTypeSpec Ψ S_st) := by
  rintro ⟨rt, env, cval, val, safety, ops, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkLeanCheckValHasTypeSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ isTaggedScalar cval = true
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢
  by_cases ho : ops = 0#64; · rw [ite_eq_left ho] at h ⊢; exact hi _ _ h
  rw [ite_eq_right ho] at h ⊢; rcases h with ⟨cF, dF, R0, hm0, hbr⟩; refine ⟨cF, dF, R0, hm0, ?_⟩
  by_cases hfn : cF = 0#64 ∨ dF = 0#64; · rw [ite_eq_left hfn] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hfn] at hbr ⊢
  refine lkExprFlags_err_ne_zero hStM (fun e m' _ hq => hi _ _ hq) (fun m1 h1 => ?_) hbr
  rcases h1 with ⟨lpsP, Rl, hml, tyP, Rt, hmt, h4⟩; refine ⟨lpsP, Rl, hml, tyP, Rt, hmt, ?_⟩
  dsimp only [lkExpValCps, lkTcExprCallSpec, lkCps] at h4 ⊢
  rcases h4 with ⟨fn1, tc1, oe1, R1, hm1, hk1⟩; refine ⟨fn1, tc1, oe1, R1, hm1, fun mw1 hmw1 => ?_⟩
  refine hΨm _ _ _ _ _ _ _ (hk1 mw1 hmw1) fun ⟨r1, ⟨⟩⟩ m2 ⟨e1, R2, hm2, hbr1⟩ => ⟨e1, R2, hm2, ?_⟩
  by_cases hb1 : e1 ≠ 0#32 ∨ r1 = 0#64
  · rw [ite_eq_left hb1] at hbr1 ⊢
    by_cases hr1 : r1 ≠ 0#64
    · rw [ite_eq_left hr1] at hbr1 ⊢; exact lkCps_mono lkDecCoreSpec_mono hbr1 fun _ _ => hi _ _
    · rw [ite_eq_right hr1] at hbr1 ⊢; exact hi _ _ hbr1
  rw [ite_eq_right hb1] at hbr1 ⊢
  dsimp only [lkExpBoolCps, lkTcIsDefEqSpec, lkCps] at hbr1 ⊢
  rcases hbr1 with ⟨fn2, tc2, oe2, R3, hm3, hk2⟩
  refine ⟨fn2, tc2, oe2, R3, hm3, fun mw2 hmw2 => ?_⟩
  refine hΨm _ _ _ _ _ _ _ (hk2 mw2 hmw2) fun ⟨r2, ⟨⟩⟩ m3 ⟨e2, R4, hm4, hbr2⟩ => ⟨e2, R4, hm4, ?_⟩
  by_cases he2 : e2 ≠ 0#32
  · rw [ite_eq_left he2] at hbr2 ⊢; exact lkCps_mono lkDecCoreSpec_mono hbr2 fun _ _ => hi _ _
  rw [ite_eq_right he2] at hbr2 ⊢
  refine lkCps_mono lkDecCoreSpec_mono hbr2 fun _ m4 h4' => ?_
  by_cases hr2 : r2 = 0#32
  · subst hr2; simp only [ne_eq, not_true_eq_false, decide_false, ↓reduceIte] at h4' ⊢
    exact hi _ _ h4'
  · simp only [ne_eq, hr2, not_false_eq_true, decide_true, Bool.true_eq_false, ↓reduceIte] at h4' ⊢
    exact hi _ _ h4'

end

private theorem lkDeclCicBridgeCore_std3_bundle : True := by
  let _ := @envFreshAligned_empty
  let _ := @envFreshAligned_addConstRaw
  let _ := @envFreshAligned_addDefn
  let _ := @envFreshAligned_addQuot
  let _ := @envFreshAligned_addInduct
  let _ := @isStd3Safe_ax_respectsStdHooks
  let _ := @quot_respectsStdHooks
  let _ := @singleName_respectsStdHooks
  let _ := @addDeclB_quot8
  let _ := @addDeclB_ax8
  let _ := @trEnv'_addConst_cic
  let _ := @lkQuotErrOfEnvRc_ne_zero
  let _ := @lkExprFlags_cic_walk
  let _ := @lkLeanCheckConstantValSpec_cic_sound
  let _ := @lkLeanCheckConstantValSpec_cic_sound_bounded
  let _ := @lkLeanCheckValHasTypeSpec_cic_sound
  let _ := @lkLeanCheckValHasTypeSpec_cic_sound_bounded
  let _ := @lkLeanAddMutualSpec_rejects_safe
  let _ := @lkEnvAddQuotSpec_cic_sound
  let _ := @lkLeanCheckValHasTypeSpec_mono_cic
  trivial

#assert_std3 lkDeclCicBridgeCore_std3_bundle

end LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
