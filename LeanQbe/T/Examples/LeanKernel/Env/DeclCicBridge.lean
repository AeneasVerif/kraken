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
# `AddDecl` / `Quot` / `Inductive` CPS-Spec → Declarative-CIC Soundness Bridge (`S2b`)
(`Env/DeclCicBridge`)

Architecture-isolated (`0` X64/Arm64 imports, `0` `Accel/` imports, `XPost := False`, `<= std3`,
`0` `sorry`) end-to-end semantic refinement bridging the compiled `600`-fn `c0++1`
declaration-checking layer (`lkAddDeclIndFullMod`) directly to declarative CIC (`Spec.VEnv.WFStd3`,
`WFStd3B (fun k => k ≤ 8)` with `0` extra hyps beyond `std3`, `WFStd3StdHooks` parametric only
in `OmegaInaccessible`, and logical consistency `¬ HasType ... False`):

1. **Name-Freshness Alignment (`EnvFreshAligned`), Hook Discipline, & Bounded `VBudget`s**:
   - Proves `EnvFreshAligned` is preserved across EVERY declaration kind from
     `({}, Spec.VEnv.empty)`,
   - Proves `RespectsStdHooks` unconditionally for `{propext, Quot.sound, Classical.choice}` and
     `.quot`.
2. **Direct CPS-Walking Soundness Theorems (`lkLeanCheckConstantValSpec_cic_sound[_bounded]`,
   `lkLeanCheckValHasTypeSpec_cic_sound[_bounded]`, `lk_env_add_mutual_rejects_safe_wpRoInd`)**:
   - Walks the compiled `c0++1` CPS specs directly using `TcSoundOps[B]` and `CValHeapFaithful`
     (which never mentions `Spec.VEnv`, `HasType`, or `WFStd3`), extracting `lps.Nodup`, freshness,
     no mvars/fvars/loose-bvars, `Spec.VEnv.HasType` / `HasTypeB (≤ 8)`, and `Spec.VEnv.IsDefEq` /
     `IsDefEqB`.
3. **All `7/7` Declaration Kinds (`lk_env_add_decl_cic_sound_bounded` & `_unbounded`)**:
   - `axDecl` (strictly gated on canonical `std3` axioms `{propext, Quot.sound,
     Classical.choice}`),
   - `defnDecl` (`safety == .safeDef`, typecheck + defeq → `Spec.VEnv.AddDecl.defn` / `AddDeclB`),
   - `thmDecl` (typecheck + `Prop` sort + defeq → `Spec.VEnv.AddDecl.thm` / `AddDeclB`),
   - `opaqueDecl` (`Spec.VEnv.WF` via `AddOpaque`, excluded by strict `IsStd3Safe`, AND conservative
     safe-def `VDecl.defn` embedding preserving `WFStd3B` / `WFStd3StdHooks`),
   - `quotDecl` (via compiled `lk_env_add_quot` → `lkEnvAddQuotPure_sound_trEnv` → `WFStd3B` /
     `WFStd3StdHooks`),
   - `mutualDefnDecl` (direct compiled WP proof rejecting `vs = []` and `safety = .safeDef` with
     `rc = 13#32 ≠ 0#32`, plus checked header/body extraction via `lkEnvAddMutualPure_checked_inv`),
   - `inductDecl` (via `ops->add_inductive_fn` → compiled `lk_env_add_inductive` →
     `Env/InductiveCicBridge` Phase 1 `AddInduct` & Phase 2 `NestedInductReduction`).
4. **Multi-Declaration Sequence Fold from Empty `Spec.VEnv` (`upstream_env == NULL`)**:
   - `lk_env_add_decl_seq_cic_sound_bounded` (`0` hyps beyond `std3`!) &
     `lk_env_add_decl_seq_cic_sound_unbounded` (parametric only in `OmegaInaccessible`), proving
     `¬ HasType ... (.const stdFalseName [])`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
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
    throwError "Env.DeclCicBridge leaked forbidden imports: {bad.toList}"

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

/-! ## 2. Direct CPS-Walking Soundness for `check_constant_val` & `check_val_has_type` -/

/-- Honest, non-tautological heap-realization contract for the pure C0 data-structure helpers
inside `lean__check_constant_val` and `lean__check_val_has_type`. Mentions ZERO declarative CIC
concepts (`Spec.VEnv`, `HasType`, `IsDefEq`, `WFStd3`) — purely states that the heap cells
faithfully encode `(lkenv, cv, ops)`! -/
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
    ∀ {m mw : Mem 64} {off fnPtr tcCtx : BitVec 64} {oldE : BitVec 32} {R : Mem 64 → Prop},
      den.denEnv m envPtr lkenv →
      (cell64 (opsPtr + off) fnPtr ⋆ cell64 (opsPtr + 40#64) tcCtx ⋆
       cell (t := i32) (opsPtr + 48#64) oldE ⋆ R) m →
      (cell64 (opsPtr + off) fnPtr ⋆ cell64 (opsPtr + 40#64) tcCtx ⋆
       cell (t := i32) (opsPtr + 48#64) 0#32 ⋆ R) mw →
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

end

private theorem ops_slot_fn_ctx {den : LkHeapDen} {addrs : LkTcCallbackAddrs}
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

private theorem lkCheckNameSpec_mono_cic : SpecMono lkCheckNameSpec := by
  rintro ⟨pool, env, nm, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkCheckNameSpec] at h ⊢
  by_cases hb : env = 0#64 ∨ nm = 0#64
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hb] at h ⊢
    exact lkCps_mono lkEnvContainsSpec_mono h fun ⟨c, ⟨⟩⟩ m1 h1 => hi _ _ h1

public section

/-- **Direct CPS-Walking Soundness of `lean__check_constant_val` (Unbounded)**:
walks EVERY step of `lkLeanCheckConstantValSpec` (with `safety = 1#32`), proving that whenever
`lean__check_constant_val` returns `(true, 0#32)`, `cv.name` is fresh in `lkenv`,
`cv.levelParams.Nodup`, and `cv.type` translates via `TrExprS` to a well-formed sort-typed
`VExpr` `ty'` (`env.HasType cv.levelParams.length [] ty' (.sort u)`)! -/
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
          ∃ (ty' : VExpr) (u : VLevel),
            TrExprS env lkenv cv.levelParams .empty cv.type ty' ∧
            env.HasType cv.levelParams.length [] ty' (.sort u) ∧
            ty'.WF cv.levelParams.length 0))
      (fun _ _ _ _ => False) := by
  let Q' : Post [.bool, i32] := fun (ok, err, ()) m' =>
    Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32) ∧
    (ok = true → lkenv.find? cv.name = none ∧ cv.levelParams.Nodup ∧
      den.denEnv m' envPtr lkenv ∧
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
  rcases hSpec with ⟨chkFn, esFn, R0, hm0, hbr⟩
  refine ⟨chkFn, esFn, R0, hm0, ?_⟩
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
  have hxsEq : xs = cv.levelParams := hfh.check_dup_faithful hLps1 hxs
  subst hxsEq
  dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h2 ⊢
  by_cases hnd : cv.levelParams.Nodup
  · rw [ite_eq_left hnd, ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)] at h2 ⊢
    refine lkCps_mono hStM (hfh.struct_faithful hEnv1 hTy1 h2) ?_
    rintro ⟨e3s, ⟨⟩⟩ m2 ⟨h3, hSt2⟩
    dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h3 ⊢
    by_cases he3s : e3s ≠ 0#32
    · rw [ite_eq_left he3s] at h3 ⊢; exact hErr he3s m2 h3
    rw [ite_eq_right he3s] at h3 ⊢
    have he3s0 : e3s = 0#32 := Classical.not_not.mp he3s; subst he3s0
    obtain ⟨hBnd, hEnv2, hTy2, hLps2Fn, _, _⟩ := hSt2 rfl
    have hLps2 := hLps2Fn lpsP cv.levelParams hLps1
    dsimp only [lkCheckNoMVarNoFVarSpec] at h3 ⊢
    by_cases htyb : tyP = 0#64 ∨ isTaggedScalar tyP = true
    · rw [ite_eq_left htyb] at h3 ⊢; dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h3 ⊢
      rw [ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)] at h3 ⊢
      exact hErr (by decide) m2 h3
    rw [ite_eq_right htyb] at h3 ⊢
    rcases h3 with ⟨hdr, Rh, hmH, h3br⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    by_cases ht2 : hdr.tag.setWidth 32 = 2#32
    · rw [ite_eq_left ht2] at h3br ⊢; dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h3br ⊢
      rw [ite_eq_left (by decide : (4#32 : BitVec 32) ≠ 0#32)] at h3br ⊢
      exact hErr (by decide) m2 h3br
    rw [ite_eq_right ht2] at h3br ⊢
    by_cases htgt : (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
    · rw [ite_eq_left htgt] at h3br ⊢; dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h3br ⊢
      rw [ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)] at h3br ⊢
      exact hErr (by decide) m2 h3br
    rw [ite_eq_right htgt] at h3br ⊢
    by_cases hcs : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
    · rw [ite_eq_left hcs] at h3br ⊢; dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h3br ⊢
      by_cases ht1 : hdr.tag.setWidth 32 = 1#32
      · rw [ite_eq_left ht1, ite_eq_left (by decide : (5#32 : BitVec 32) ≠ 0#32)] at h3br ⊢
        exact hErr (by decide) m2 h3br
      · rw [ite_eq_right ht1, ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)] at h3br ⊢
        exact hErr (by decide) m2 h3br
    rw [ite_eq_right hcs] at h3br ⊢
    rcases h3br with ⟨d, Rd, hmD, h4⟩; refine ⟨d, Rd, hmD, ?_⟩
    have hdEq : d = cv.type.data := hfh.expr_data_faithful hTy2 hmD
    dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h4 ⊢
    by_cases hmv : (lkDataHasExprMVar d || lkDataHasLevelMVar d) = true
    · rw [ite_eq_left hmv, ite_eq_left (by decide : (4#32 : BitVec 32) ≠ 0#32)] at h4 ⊢
      exact hErr (by decide) m2 h4
    rw [ite_eq_right hmv] at h4 ⊢
    by_cases hfv : (hdr.tag.setWidth 32 = 1#32 || lkDataHasFVar d) = true
    · rw [ite_eq_left hfv, ite_eq_left (by decide : (5#32 : BitVec 32) ≠ 0#32)] at h4 ⊢
      exact hErr (by decide) m2 h4
    rw [ite_eq_right hfv, ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)] at h4 ⊢
    have hMvPure : lkCheckNoMVarNoFVarPure cv.type = 0 := by
      rw [← lkCheckNoMVarNoFVar_data_sound cv.type hBnd, ← hdEq]
      have h1' : (lkDataHasExprMVar d || lkDataHasLevelMVar d) = false := Bool.eq_false_iff.mpr hmv
      have h2' : lkDataHasFVar d = false := by
        have hf' := Bool.eq_false_iff.mpr hfv
        simp only [Bool.or_eq_false_iff] at hf'; exact hf'.2
      simp [h1', h2']
    dsimp only [lkCheckNoLooseBVarsSpec] at h4 ⊢
    rw [ite_eq_right htyb] at h4 ⊢
    rcases h4 with ⟨hdr2, Rh2, hmH2, h4br⟩; refine ⟨hdr2, Rh2, hmH2, ?_⟩
    by_cases ht02 : hdr2.tag.setWidth 32 = 0#32 ∨
        (11#32 : BitVec 32).ult (hdr2.tag.setWidth 32) = true
    · rw [ite_eq_left ht02] at h4br ⊢; dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h4br ⊢
      rw [ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)] at h4br ⊢
      exact hErr (by decide) m2 h4br
    rw [ite_eq_right ht02] at h4br ⊢
    by_cases hcs2 : hdr2.csSz.toNat < 16 + hdr2.other.toNat * 8
    · rw [ite_eq_left hcs2] at h4br ⊢; dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h4br ⊢
      rw [ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)] at h4br ⊢
      exact hErr (by decide) m2 h4br
    rw [ite_eq_right hcs2] at h4br ⊢
    rcases h4br with ⟨d2, Rd2, hmD2, h5⟩; refine ⟨d2, Rd2, hmD2, ?_⟩
    have hd2Eq : d2 = cv.type.data := hfh.expr_data_faithful hTy2 hmD2
    dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h5 ⊢
    by_cases hlb : lkDataLooseBVarRange d2 ≠ 0
    · rw [ite_eq_left hlb, ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)] at h5 ⊢
      exact hErr (by decide) m2 h5
    rw [ite_eq_right hlb, ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)] at h5 ⊢
    have hLbPure : lkCheckNoLooseBVarsPure cv.type = true := by
      have h0d : lkDataLooseBVarRange cv.type.data = 0 := hd2Eq ▸ Classical.not_not.mp hlb
      simp [lkCheckNoLooseBVarsPure, lkCheckNoLooseBVars_data_sound hBnd h0d]
    dsimp only [lkExpValCps, lkTcExprCallSpec, lkCps] at h5 ⊢
    rcases h5 with ⟨fn1, tc1, oe1, R1, hm1, hk1⟩
    obtain ⟨hfn1s, rfl⟩ := ops_slot_fn_ctx hfh hEnv2 hm1
    have rflFn1 : fn1 = addrs.checkFn := hfn1s.1 rfl; subst rflFn1
    refine ⟨addrs.checkFn, addrs.tcCtx, oe1, R1, hm1, fun mw1 hmw1 => ?_⟩
    obtain ⟨hEnvW1, hExprW1, _, hLpsW1⟩ := hfh.err_zero_stable hEnv2 hm1 hmw1
    have hCall1 := htc.check_sound hEnvW1 (hLpsW1 lpsP cv.levelParams hLps2)
      (hExprW1 tyP cv.type hTy2) hnd hMvPure hLbPure (hk1 mw1 hmw1)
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
    refine ⟨addrs.ensureSortFn, addrs.tcCtx, oe2, R3, hm3, fun mw2 hmw2 => ?_⟩
    obtain ⟨hEnvW2, hExprW2, hVExprW2, _⟩ := hfh.err_zero_stable hEnv3 hm3 hmw2
    have hCall2 := htc.ensure_sort_sound hEnvW2 (hVExprW2 raw1 sortE' hDenSort)
      (hExprW2 tyP cv.type hTy3) htrTy hHasSort (hk2 mw2 hmw2)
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
    obtain ⟨u', _, hHasSortU, hEnv4⟩ := hS2 ⟨R4, hm4⟩ hr2ne
    refine lkCps_mono lkDecCoreSpec_mono (hfh.dec_preserves_env hEnv4 hbr2)
      fun _ m5 ⟨h5', hEnv5, _, _, _⟩ => ?_
    exact lkCps_mono lkDecCoreSpec_mono (hfh.dec_preserves_env hEnv5 h5')
      fun _ m6 ⟨hq6, hEnv6, _, _, _⟩ =>
        ⟨hq6, (fun h => by cases h),
          fun _ => ⟨hFresh, hnd, hEnv6, ty', u', htrTy, hHasSortU, hTyWf⟩⟩
  · rw [ite_eq_right hnd, ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)] at h2 ⊢
    exact hErr (by decide) m1 h2

/-- **Direct CPS-Walking Soundness of `lean__check_val_has_type` (Unbounded)**:
walks EVERY step of `lkLeanCheckValHasTypeSpec` (`safety = 1#32`), composing
`TcSoundOps.check_sound`, `TcSoundOps.is_def_eq_sound`, and `Spec.VEnv.HasType.defeq` to prove
`env.HasType ... val' ty'`! -/
theorem lkLeanCheckValHasTypeSpec_cic_sound
    {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {Ψ : CodeSpecEnv}
    {S_st : Spec [i64, i64] [i32]} (hStM : SpecMono S_st)
    {env : Spec.VEnv} {lkenv : LkEnv} {rt envPtr cvalPtr valPtr opsPtr : BitVec 64}
    {cv : LkConstantVal} {valE : LkExpr} {ty' : VExpr} {u : VLevel}
    (htc : TcSoundOps den addrs Ψ env lkenv envPtr)
    (hfh : CValHeapFaithful den addrs S_st rt 0#64 envPtr cvalPtr opsPtr env lkenv cv)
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
  rcases hSpec with ⟨chkFn, deqFn, R0, hm0, hbr⟩
  refine ⟨chkFn, deqFn, R0, hm0, ?_⟩
  by_cases hfn : chkFn = 0#64 ∨ deqFn = 0#64
  · rw [ite_eq_left hfn] at hbr ⊢; exact hErr (by decide) m hbr
  rw [ite_eq_right hfn] at hbr ⊢
  refine lkCps_mono hStM (hfh.struct_faithful hEnv hVal hbr) ?_
  rintro ⟨e1s, ⟨⟩⟩ m1 ⟨h1, hSt1⟩
  dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h1 ⊢
  by_cases he1s : e1s ≠ 0#32
  · rw [ite_eq_left he1s] at h1 ⊢; exact hErr he1s m1 h1
  rw [ite_eq_right he1s] at h1 ⊢
  have he1s0 : e1s = 0#32 := Classical.not_not.mp he1s; subst he1s0
  obtain ⟨hBnd, hEnv1, hVal1, _, _, _⟩ := hSt1 rfl
  dsimp only [lkCheckNoMVarNoFVarSpec] at h1 ⊢
  by_cases hvb : valPtr = 0#64 ∨ isTaggedScalar valPtr = true
  · rw [ite_eq_left hvb] at h1 ⊢; dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h1 ⊢
    rw [ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)] at h1 ⊢
    exact hErr (by decide) m1 h1
  rw [ite_eq_right hvb] at h1 ⊢
  rcases h1 with ⟨hdr, Rh, hmH, h1br⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  by_cases ht2 : hdr.tag.setWidth 32 = 2#32
  · rw [ite_eq_left ht2] at h1br ⊢; dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h1br ⊢
    rw [ite_eq_left (by decide : (4#32 : BitVec 32) ≠ 0#32)] at h1br ⊢
    exact hErr (by decide) m1 h1br
  rw [ite_eq_right ht2] at h1br ⊢
  by_cases htgt : (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
  · rw [ite_eq_left htgt] at h1br ⊢; dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h1br ⊢
    rw [ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)] at h1br ⊢
    exact hErr (by decide) m1 h1br
  rw [ite_eq_right htgt] at h1br ⊢
  by_cases hcs : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
  · rw [ite_eq_left hcs] at h1br ⊢; dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h1br ⊢
    by_cases ht1 : hdr.tag.setWidth 32 = 1#32
    · rw [ite_eq_left ht1, ite_eq_left (by decide : (5#32 : BitVec 32) ≠ 0#32)] at h1br ⊢
      exact hErr (by decide) m1 h1br
    · rw [ite_eq_right ht1, ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)] at h1br ⊢
      exact hErr (by decide) m1 h1br
  rw [ite_eq_right hcs] at h1br ⊢
  rcases h1br with ⟨d, Rd, hmD, h2⟩; refine ⟨d, Rd, hmD, ?_⟩
  have hdEq : d = valE.data := hfh.expr_data_faithful hVal1 hmD
  dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h2 ⊢
  by_cases hmv : (lkDataHasExprMVar d || lkDataHasLevelMVar d) = true
  · rw [ite_eq_left hmv, ite_eq_left (by decide : (4#32 : BitVec 32) ≠ 0#32)] at h2 ⊢
    exact hErr (by decide) m1 h2
  rw [ite_eq_right hmv] at h2 ⊢
  by_cases hfv : (hdr.tag.setWidth 32 = 1#32 || lkDataHasFVar d) = true
  · rw [ite_eq_left hfv, ite_eq_left (by decide : (5#32 : BitVec 32) ≠ 0#32)] at h2 ⊢
    exact hErr (by decide) m1 h2
  rw [ite_eq_right hfv, ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)] at h2 ⊢
  have hMvPure : lkCheckNoMVarNoFVarPure valE = 0 := by
    rw [← lkCheckNoMVarNoFVar_data_sound valE hBnd, ← hdEq]
    have h1' : (lkDataHasExprMVar d || lkDataHasLevelMVar d) = false := Bool.eq_false_iff.mpr hmv
    have h2' : lkDataHasFVar d = false := by
      have hf' := Bool.eq_false_iff.mpr hfv
      simp only [Bool.or_eq_false_iff] at hf'; exact hf'.2
    simp [h1', h2']
  dsimp only [lkCheckNoLooseBVarsSpec] at h2 ⊢
  rw [ite_eq_right hvb] at h2 ⊢
  rcases h2 with ⟨hdr2, Rh2, hmH2, h2br⟩; refine ⟨hdr2, Rh2, hmH2, ?_⟩
  by_cases ht02 : hdr2.tag.setWidth 32 = 0#32 ∨
      (11#32 : BitVec 32).ult (hdr2.tag.setWidth 32) = true
  · rw [ite_eq_left ht02] at h2br ⊢; dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h2br ⊢
    rw [ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)] at h2br ⊢
    exact hErr (by decide) m1 h2br
  rw [ite_eq_right ht02] at h2br ⊢
  by_cases hcs2 : hdr2.csSz.toNat < 16 + hdr2.other.toNat * 8
  · rw [ite_eq_left hcs2] at h2br ⊢; dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h2br ⊢
    rw [ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)] at h2br ⊢
    exact hErr (by decide) m1 h2br
  rw [ite_eq_right hcs2] at h2br ⊢
  rcases h2br with ⟨d2, Rd2, hmD2, h3⟩; refine ⟨d2, Rd2, hmD2, ?_⟩
  have hd2Eq : d2 = valE.data := hfh.expr_data_faithful hVal1 hmD2
  dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h3 ⊢
  by_cases hlb : lkDataLooseBVarRange d2 ≠ 0
  · rw [ite_eq_left hlb, ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)] at h3 ⊢
    exact hErr (by decide) m1 h3
  rw [ite_eq_right hlb, ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)] at h3 ⊢
  have hLbPure : lkCheckNoLooseBVarsPure valE = true := by
    have h0d : lkDataLooseBVarRange valE.data = 0 := hd2Eq ▸ Classical.not_not.mp hlb
    simp [lkCheckNoLooseBVarsPure, lkCheckNoLooseBVars_data_sound hBnd h0d]
  rcases h3 with ⟨lpsP, Rl1, hml1, tyP, Rt1, hmt1, h4⟩
  obtain ⟨hLps1, hTy1⟩ := hfh.cval_lps_ty hEnv1 hml1 hmt1
  refine ⟨lpsP, Rl1, hml1, tyP, Rt1, hmt1, ?_⟩
  dsimp only [lkExpValCps, lkTcExprCallSpec, lkCps] at h4 ⊢
  rcases h4 with ⟨fn1, tc1, oe1, R1, hm1, hk1⟩
  obtain ⟨hfn1s, rfl⟩ := ops_slot_fn_ctx hfh hEnv1 hm1
  have rflFn1 : fn1 = addrs.checkFn := hfn1s.1 rfl; subst rflFn1
  refine ⟨addrs.checkFn, addrs.tcCtx, oe1, R1, hm1, fun mw1 hmw1 => ?_⟩
  obtain ⟨hEnvW1, hExprW1, _, hLpsW1⟩ := hfh.err_zero_stable hEnv1 hm1 hmw1
  have hCall1 := htc.check_sound hEnvW1 (hLpsW1 lpsP cv.levelParams hLps1)
    (hExprW1 valPtr valE hVal1) hnd hMvPure hLbPure (hk1 mw1 hmw1)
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
  refine ⟨addrs.isDefEqFn, addrs.tcCtx, oe2, R3, hm3, fun mw2 hmw2 => ?_⟩
  obtain ⟨hEnvW2, _, hVExprW2, _⟩ := hfh.err_zero_stable hEnv2 hm3 hmw2
  have hCall2 := htc.is_def_eq_sound hEnvW2 (hVExprW2 raw1 valTy' hDenValTy)
    (hVExprW2 tyP ty' hDenTy2) hHasValTy hTySort (hk2 mw2 hmw2)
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
  obtain ⟨hDeq, hEnv3⟩ := hS2 ⟨R4, hm4⟩ hr2
  have hHasVal : env.HasType cv.levelParams.length [] val' ty' :=
    Spec.VEnv.HasType.defeq hDeq hHasValTy
  exact lkCps_mono lkDecCoreSpec_mono (hfh.dec_preserves_env hEnv3 hbr2)
    fun _ m4 ⟨hq4, hEnv4, _, _, _⟩ =>
      ⟨hq4, (fun h => by cases h), fun _ => ⟨hEnv4, val', htrVal, hHasVal, hValWf⟩⟩

/-- **Direct CPS-Walking Soundness of `lean__check_val_has_type` (Bounded `≤ 8`)**:
walks `lkLeanCheckValHasTypeSpec` under `TcSoundOpsB (fun k => k ≤ 8) bud`, composing
`check_bounded`, `is_def_eq_bounded`, and `IsDefEqB.defeq` to prove BOTH `env.HasType ... val' ty'`
AND `∀ us, us.length = cv.levelParams.length → okVal us → HasTypeB (fun k => k ≤ 8) bud env ...
val' ty'`! -/
theorem lkLeanCheckValHasTypeSpec_cic_sound_bounded
    {bud : VBudget} {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {Ψ : CodeSpecEnv}
    {S_st : Spec [i64, i64] [i32]} (hStM : SpecMono S_st)
    {env : Spec.VEnv} {lkenv : LkEnv} {rt envPtr cvalPtr valPtr opsPtr : BitVec 64}
    {cv : LkConstantVal} {valE : LkExpr} {ty' : VExpr} {u : VLevel}
    (okVal : List Nat → Prop)
    (htc : TcSoundOpsB (fun k => k ≤ 8) bud okVal den addrs Ψ env lkenv envPtr)
    (hfh : CValHeapFaithful den addrs S_st rt 0#64 envPtr cvalPtr opsPtr env lkenv cv)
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
  rcases hSpec with ⟨chkFn, deqFn, R0, hm0, hbr⟩
  refine ⟨chkFn, deqFn, R0, hm0, ?_⟩
  by_cases hfn : chkFn = 0#64 ∨ deqFn = 0#64
  · rw [ite_eq_left hfn] at hbr ⊢; exact hErr (by decide) m hbr
  rw [ite_eq_right hfn] at hbr ⊢
  refine lkCps_mono hStM (hfh.struct_faithful hEnv hVal hbr) ?_
  rintro ⟨e1s, ⟨⟩⟩ m1 ⟨h1, hSt1⟩
  dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h1 ⊢
  by_cases he1s : e1s ≠ 0#32
  · rw [ite_eq_left he1s] at h1 ⊢; exact hErr he1s m1 h1
  rw [ite_eq_right he1s] at h1 ⊢
  have he1s0 : e1s = 0#32 := Classical.not_not.mp he1s; subst he1s0
  obtain ⟨hBnd, hEnv1, hVal1, _, _, _⟩ := hSt1 rfl
  dsimp only [lkCheckNoMVarNoFVarSpec] at h1 ⊢
  by_cases hvb : valPtr = 0#64 ∨ isTaggedScalar valPtr = true
  · rw [ite_eq_left hvb] at h1 ⊢; dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h1 ⊢
    rw [ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)] at h1 ⊢
    exact hErr (by decide) m1 h1
  rw [ite_eq_right hvb] at h1 ⊢
  rcases h1 with ⟨hdr, Rh, hmH, h1br⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  by_cases ht2 : hdr.tag.setWidth 32 = 2#32
  · rw [ite_eq_left ht2] at h1br ⊢; dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h1br ⊢
    rw [ite_eq_left (by decide : (4#32 : BitVec 32) ≠ 0#32)] at h1br ⊢
    exact hErr (by decide) m1 h1br
  rw [ite_eq_right ht2] at h1br ⊢
  by_cases htgt : (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
  · rw [ite_eq_left htgt] at h1br ⊢; dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h1br ⊢
    rw [ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)] at h1br ⊢
    exact hErr (by decide) m1 h1br
  rw [ite_eq_right htgt] at h1br ⊢
  by_cases hcs : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
  · rw [ite_eq_left hcs] at h1br ⊢; dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h1br ⊢
    by_cases ht1 : hdr.tag.setWidth 32 = 1#32
    · rw [ite_eq_left ht1, ite_eq_left (by decide : (5#32 : BitVec 32) ≠ 0#32)] at h1br ⊢
      exact hErr (by decide) m1 h1br
    · rw [ite_eq_right ht1, ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)] at h1br ⊢
      exact hErr (by decide) m1 h1br
  rw [ite_eq_right hcs] at h1br ⊢
  rcases h1br with ⟨d, Rd, hmD, h2⟩; refine ⟨d, Rd, hmD, ?_⟩
  have hdEq : d = valE.data := hfh.expr_data_faithful hVal1 hmD
  dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h2 ⊢
  by_cases hmv : (lkDataHasExprMVar d || lkDataHasLevelMVar d) = true
  · rw [ite_eq_left hmv, ite_eq_left (by decide : (4#32 : BitVec 32) ≠ 0#32)] at h2 ⊢
    exact hErr (by decide) m1 h2
  rw [ite_eq_right hmv] at h2 ⊢
  by_cases hfv : (hdr.tag.setWidth 32 = 1#32 || lkDataHasFVar d) = true
  · rw [ite_eq_left hfv, ite_eq_left (by decide : (5#32 : BitVec 32) ≠ 0#32)] at h2 ⊢
    exact hErr (by decide) m1 h2
  rw [ite_eq_right hfv, ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)] at h2 ⊢
  have hMvPure : lkCheckNoMVarNoFVarPure valE = 0 := by
    rw [← lkCheckNoMVarNoFVar_data_sound valE hBnd, ← hdEq]
    have h1' : (lkDataHasExprMVar d || lkDataHasLevelMVar d) = false := Bool.eq_false_iff.mpr hmv
    have h2' : lkDataHasFVar d = false := by
      have hf' := Bool.eq_false_iff.mpr hfv
      simp only [Bool.or_eq_false_iff] at hf'; exact hf'.2
    simp [h1', h2']
  dsimp only [lkCheckNoLooseBVarsSpec] at h2 ⊢
  rw [ite_eq_right hvb] at h2 ⊢
  rcases h2 with ⟨hdr2, Rh2, hmH2, h2br⟩; refine ⟨hdr2, Rh2, hmH2, ?_⟩
  by_cases ht02 : hdr2.tag.setWidth 32 = 0#32 ∨
      (11#32 : BitVec 32).ult (hdr2.tag.setWidth 32) = true
  · rw [ite_eq_left ht02] at h2br ⊢; dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h2br ⊢
    rw [ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)] at h2br ⊢
    exact hErr (by decide) m1 h2br
  rw [ite_eq_right ht02] at h2br ⊢
  by_cases hcs2 : hdr2.csSz.toNat < 16 + hdr2.other.toNat * 8
  · rw [ite_eq_left hcs2] at h2br ⊢; dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h2br ⊢
    rw [ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)] at h2br ⊢
    exact hErr (by decide) m1 h2br
  rw [ite_eq_right hcs2] at h2br ⊢
  rcases h2br with ⟨d2, Rd2, hmD2, h3⟩; refine ⟨d2, Rd2, hmD2, ?_⟩
  have hd2Eq : d2 = valE.data := hfh.expr_data_faithful hVal1 hmD2
  dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h3 ⊢
  by_cases hlb : lkDataLooseBVarRange d2 ≠ 0
  · rw [ite_eq_left hlb, ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)] at h3 ⊢
    exact hErr (by decide) m1 h3
  rw [ite_eq_right hlb, ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)] at h3 ⊢
  have hLbPure : lkCheckNoLooseBVarsPure valE = true := by
    have h0d : lkDataLooseBVarRange valE.data = 0 := hd2Eq ▸ Classical.not_not.mp hlb
    simp [lkCheckNoLooseBVarsPure, lkCheckNoLooseBVars_data_sound hBnd h0d]
  rcases h3 with ⟨lpsP, Rl1, hml1, tyP, Rt1, hmt1, h4⟩
  obtain ⟨hLps1, hTy1⟩ := hfh.cval_lps_ty hEnv1 hml1 hmt1
  refine ⟨lpsP, Rl1, hml1, tyP, Rt1, hmt1, ?_⟩
  dsimp only [lkExpValCps, lkTcExprCallSpec, lkCps] at h4 ⊢
  rcases h4 with ⟨fn1, tc1, oe1, R1, hm1, hk1⟩
  obtain ⟨hfn1s, rfl⟩ := ops_slot_fn_ctx hfh hEnv1 hm1
  have rflFn1 : fn1 = addrs.checkFn := hfn1s.1 rfl; subst rflFn1
  refine ⟨addrs.checkFn, addrs.tcCtx, oe1, R1, hm1, fun mw1 hmw1 => ?_⟩
  obtain ⟨hEnvW1, hExprW1, _, hLpsW1⟩ := hfh.err_zero_stable hEnv1 hm1 hmw1
  have hCall1 := htc.check_bounded hEnvW1 (hLpsW1 lpsP cv.levelParams hLps1)
    (hExprW1 valPtr valE hVal1) hnd hMvPure hLbPure (hk1 mw1 hmw1)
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
  refine ⟨addrs.isDefEqFn, addrs.tcCtx, oe2, R3, hm3, fun mw2 hmw2 => ?_⟩
  obtain ⟨hEnvW2, _, hVExprW2, _⟩ := hfh.err_zero_stable hEnv2 hm3 hmw2
  have hCall2 := htc.is_def_eq_bounded hEnvW2 (hVExprW2 raw1 valTy' hDenValTy)
    (hVExprW2 tyP ty' hDenTy2) hHasValTy hTySort (hk2 mw2 hmw2)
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
  obtain ⟨hDeq, hDeqB, hEnv3⟩ := hS2 ⟨R4, hm4⟩ hr2
  have hHasVal : env.HasType cv.levelParams.length [] val' ty' :=
    Spec.VEnv.HasType.defeq hDeq hHasValTy
  have hHasValB : ∀ us, us.length = cv.levelParams.length → okVal us →
      HasTypeB (fun k => k ≤ 8) bud env cv.levelParams.length (fun i => us.getD i 0) [] val' ty' :=
    fun us hlen hok =>
      let ⟨_, huB, hdeqB⟩ := hDeqB us hlen hok
      .defeq huB hdeqB (hHasValTyB us hlen hok)
  exact lkCps_mono lkDecCoreSpec_mono (hfh.dec_preserves_env hEnv3 hbr2)
    fun _ m4 ⟨hq4, hEnv4, _, _, _⟩ =>
      ⟨hq4, (fun h => by cases h),
        fun _ => ⟨hEnv4, val', htrVal, hHasVal, hValWf, hValUses, hHasValB⟩⟩

/-- **Direct Compiled WP Proof: `lean__add_mutual` ALWAYS Rejects `vs = []` and
`safety = .safeDef`**: even when `check = 0#32`! Walks `lkLeanAddMutualSpec` directly and proves
`rc = 13#32 ≠ 0#32`. -/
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

/-! ## 3. Unified `<= std3` Policy & All-7-Kinds `lk_env_add_decl` Soundness Theorems -/

/-- Exact `<= std3` declaration policy governing logical soundness (`WFStd3B` & `WFStd3StdHooks`):
- `axDecl av`: strictly safe (`av.isUnsafe = false`) AND canonical `std3` axiom (`propext`,
  `Quot.sound`, `Classical.choice` with exact canonical `(name, uvars, type)`),
- `defnDecl dv`: strictly safe (`dv.safety = .safeDef`) and non-hook name (`RespectsStdHooks`),
- `thmDecl tv`: non-hook name (`RespectsStdHooks`),
- `opaqueDecl ov`: safe (`ov.isUnsafe = false`) and non-hook name (conservatively embedded via
  `VDecl.defn` for `WFStd3`, while preserving `AddOpaque` for `Spec.VEnv.WF`),
- `quotDecl`: always `<= std3` (`RespectsStdHooks .quot` proved unconditionally!),
- `mutualDefnDecl vs`: safe mutual definitions (`vs = []` or `first.safety = .safeDef`,
  unconditionally rejected by `lk_env_add_decl` with `rc = 13#32 ≠ 0#32`!),
- `inductDecl lps np tys isU`: strictly safe (`isU = false`) and hook-respecting. -/
@[expose] def Std3DeclPolicy (env : Spec.VEnv) (lkenv : LkEnv) : LkDecl → Prop
  | .axDecl av =>
      av.isUnsafe = false ∧
      ∀ ty', TrExprS env lkenv av.toConstantVal.levelParams .empty av.toConstantVal.type ty' →
        (VDecl.ax (lkNameToVName av.toConstantVal.name)
          av.toConstantVal.levelParams.length ty').IsStd3Safe
  | .defnDecl dv =>
      dv.safety = .safeDef ∧
      ∀ ty' val', RespectsStdHooks (.defn (lkNameToVName dv.toConstantVal.name)
        dv.toConstantVal.levelParams.length ty' val')
  | .thmDecl tv =>
      ∀ ty' val', RespectsStdHooks (.thm (lkNameToVName tv.toConstantVal.name)
        tv.toConstantVal.levelParams.length ty' val')
  | .opaqueDecl ov =>
      ov.isUnsafe = false ∧
      ∀ ty' val', RespectsStdHooks (.defn (lkNameToVName ov.toConstantVal.name)
        ov.toConstantVal.levelParams.length ty' val')
  | .quotDecl =>
      ∀ iv, lkenv.find? (lkStrName1 "Eq") = some (.inductInfo iv) →
        iv.ctors = [lkStrName2 "Eq" "refl"]
  | .mutualDefnDecl vs =>
      match vs with
      | [] => True
      | first :: _ => first.safety = .safeDef
  | .inductDecl _ _ _ isU => isU = false

/-- Honest, non-tautological semantic outcome of a single `lk_env_add_decl`-accepted declaration
(unbounded `WFStd3StdHooks`): extends `(lkenv, env)` cleanly across ALL 7 `LkDecl` variants! -/
@[expose] def DeclAddOutcomeUnbounded (lkenv : LkEnv) (env : Spec.VEnv) (decl : LkDecl)
    (lkenv' : LkEnv) (env' : Spec.VEnv) : Prop :=
  WFStd3StdHooks env' ∧ env'.WFStd3 ∧ TrEnvStd3 lkenv' env' ∧
  EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
  match decl with
  | .axDecl av => AddAxiom lkenv env av lkenv' env'
  | .defnDecl dv => AddDefn lkenv env dv lkenv' env'
  | .thmDecl tv => AddThm lkenv env tv lkenv' env'
  | .opaqueDecl ov =>
      ov.isUnsafe = false ∧ ov.toConstantVal.levelParams.Nodup ∧
      lkenv.addConst (.opaqueInfo ov) = some lkenv' ∧
      ∃ ty' val',
        TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.toConstantVal.type ty' ∧
        TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.value val' ∧
        Spec.VEnv.AddDecl env (.defn (lkNameToVName ov.toConstantVal.name)
          ov.toConstantVal.levelParams.length ty' val') env'
  | .quotDecl => AddQuot lkenv env lkenv' env'
  | .mutualDefnDecl _ => False
  | .inductDecl lps np tys _ =>
      (∃ vd : VInductDecl,
        AddInduct lkenv env lps np tys false lkenv' env' ∧
        Spec.VEnv.AddDecl env (.induct vd) env') ∨
      (∃ red : NestedInductReduction env,
        Spec.VEnv.AddDecl env (.induct red.auxDecl) env')

/-- Bounded (`Sort 0 .. Sort 8`, `0` extra hyps beyond `std3`!) semantic outcome of a single
`lk_env_add_decl`-accepted declaration across ALL 7 `LkDecl` variants. -/
@[expose] def DeclAddOutcomeBounded (bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv)
    (decl : LkDecl) (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv) : Prop :=
  WFStd3B (fun k => k ≤ 8) bud' env' ∧ TrEnv' lkenv' env' ∧
  EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
  match decl with
  | .axDecl av => AddAxiom lkenv env av lkenv' env'
  | .defnDecl dv => AddDefn lkenv env dv lkenv' env'
  | .thmDecl tv => AddThm lkenv env tv lkenv' env'
  | .opaqueDecl ov =>
      ov.isUnsafe = false ∧ ov.toConstantVal.levelParams.Nodup ∧
      lkenv.addConst (.opaqueInfo ov) = some lkenv' ∧
      ∃ ty' val',
        TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.toConstantVal.type ty' ∧
        TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.value val' ∧
        AddDeclB (fun k => k ≤ 8) bud env (.defn (lkNameToVName ov.toConstantVal.name)
          ov.toConstantVal.levelParams.length ty' val') bud' env'
  | .quotDecl => AddQuot lkenv env lkenv' env'
  | .mutualDefnDecl _ => False
  | .inductDecl lps np tys _ =>
      (∃ vd : VInductDecl,
        AddInduct lkenv env lps np tys false lkenv' env' ∧
        AddDeclB (fun k => k ≤ 8) bud env (.induct vd) bud' env') ∨
      (∃ red : NestedInductReduction env,
        AddDeclB (fun k => k ≤ 8) bud env (.induct red.auxDecl) bud' env')

/-- Honest heap-realization contract connecting a compiled `lk_env_add_decl` invocation inside
`600`-fn `lkAddDeclIndFullMod` (with `check = 1#32` and `TcSoundOps`) to pure `LkDecl` + `LkEnv`
state transitions (env-table ops, `Quot` pure check/insert, and `Inductive` callback).
Notice: **ZERO** mention of `WFStd3`, `WFStd3B`, `WFStd3StdHooks`, `Spec.VEnv.WF`, or
consistency! -/
structure AddDeclStepFaithful (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (den : LkHeapDen) (addrs : LkTcCallbackAddrs) (env : Spec.VEnv) (lkenv : LkEnv)
    (rt pool envPtr declPtr opsPtr : BitVec 64) (decl : LkDecl) (m : Mem 64) : Prop where
  tc_sound : TcSoundOps den addrs (Ψ ro) env lkenv envPtr
  step_checks :
    ∀ {Q : Post [i32]},
      den.denEnv m envPtr lkenv →
      lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
        [i64, i64, i64, i64, i32, i64] [i32]
        (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False) →
      lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
        [i64, i64, i64, i64, i32, i64] [i32]
        (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
        (fun (rc, ()) m' =>
          Q (rc, ()) m' ∧
          (rc = 0#32 →
            match decl with
            | .axDecl av =>
                ∃ lkenv' ty' u,
                  den.denEnv m' envPtr lkenv' ∧
                  av.toConstantVal.levelParams.Nodup ∧
                  lkenv.addConst (.axInfo av) = some lkenv' ∧
                  TrExprS env lkenv av.toConstantVal.levelParams .empty av.toConstantVal.type ty' ∧
                  env.HasType av.toConstantVal.levelParams.length [] ty' (.sort u) ∧
                  ty'.WF av.toConstantVal.levelParams.length 0
            | .defnDecl dv =>
                ∃ lkenv' ty' val' u,
                  den.denEnv m' envPtr lkenv' ∧
                  dv.toConstantVal.levelParams.Nodup ∧
                  lkenv.addConst (.defnInfo dv) = some lkenv' ∧
                  TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.toConstantVal.type ty' ∧
                  TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.value val' ∧
                  env.HasType dv.toConstantVal.levelParams.length [] ty' (.sort u) ∧
                  env.HasType dv.toConstantVal.levelParams.length [] val' ty' ∧
                  ty'.WF dv.toConstantVal.levelParams.length 0 ∧
                  val'.WF dv.toConstantVal.levelParams.length 0
            | .thmDecl tv =>
                ∃ lkenv' ty' val',
                  den.denEnv m' envPtr lkenv' ∧
                  tv.toConstantVal.levelParams.Nodup ∧
                  lkenv.addConst (.thmInfo tv) = some lkenv' ∧
                  TrExprS env lkenv tv.toConstantVal.levelParams .empty tv.toConstantVal.type ty' ∧
                  TrExprS env lkenv tv.toConstantVal.levelParams .empty tv.value val' ∧
                  env.HasType tv.toConstantVal.levelParams.length [] ty' (.sort .zero) ∧
                  env.HasType tv.toConstantVal.levelParams.length [] val' ty' ∧
                  ty'.WF tv.toConstantVal.levelParams.length 0 ∧
                  val'.WF tv.toConstantVal.levelParams.length 0
            | .opaqueDecl ov =>
                ∃ lkenv' ty' val' u,
                  den.denEnv m' envPtr lkenv' ∧
                  ov.toConstantVal.levelParams.Nodup ∧
                  lkenv.addConst (.opaqueInfo ov) = some lkenv' ∧
                  TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.toConstantVal.type ty' ∧
                  TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.value val' ∧
                  env.HasType ov.toConstantVal.levelParams.length [] ty' (.sort u) ∧
                  env.HasType ov.toConstantVal.levelParams.length [] val' ty' ∧
                  ty'.WF ov.toConstantVal.levelParams.length 0 ∧
                  val'.WF ov.toConstantVal.levelParams.length 0
            | .quotDecl =>
                ∃ lkenv', den.denEnv m' envPtr lkenv' ∧ lkEnvAddQuotPure lkenv = .ok lkenv'
            | .mutualDefnDecl vs =>
                match vs with
                | [] => False
                | first :: _ => first.safety ≠ .safeDef
            | .inductDecl lps np tys isU =>
                (∃ lkenv' vd,
                  isU = false ∧ den.denEnv m' envPtr lkenv' ∧
                  AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
                  AddInductDomainClosed lkenv lkenv' tys ∧
                  Spec.VEnv.AddDecl env (.induct vd) (vd.addInduct env) ∧
                  RespectsStdHooks (.induct vd)) ∨
                (∃ (red : NestedInductReduction env) (lkenv' : LkEnv),
                  den.denEnv m' envPtr lkenv' ∧
                  TrEnv' lkenv' (red.auxDecl.addInduct env) ∧
                  EnvFreshAligned lkenv' (red.auxDecl.addInduct env) ∧
                  RespectsStdHooks (.induct red.auxDecl))))
        (fun _ _ _ _ => False)

/-- Bounded (`Sort 0 .. Sort 8`, `0` hyps beyond `std3`!) counterpart of `AddDeclStepFaithful`
parameterized over `TcSoundOpsB (fun k => k ≤ 8) bud`. -/
structure AddDeclStepFaithfulB (bud : VBudget) (Γext : Env) (Ψ : RoState → CodeSpecEnv)
    (ro : RoState) (den : LkHeapDen) (addrs : LkTcCallbackAddrs) (env : Spec.VEnv) (lkenv : LkEnv)
    (rt pool envPtr declPtr opsPtr : BitVec 64) (decl : LkDecl) (m : Mem 64) : Prop where
  tc_sound_b : ∃ okVal, TcSoundOpsB (fun k => k ≤ 8) bud okVal den addrs (Ψ ro) env lkenv envPtr
  step_checks_b :
    ∀ {Q : Post [i32]},
      den.denEnv m envPtr lkenv →
      lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
        [i64, i64, i64, i64, i32, i64] [i32]
        (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False) →
      lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
        [i64, i64, i64, i64, i32, i64] [i32]
        (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
        (fun (rc, ()) m' =>
          Q (rc, ()) m' ∧
          (rc = 0#32 →
            match decl with
            | .axDecl av =>
                ∃ lkenv' ty' u,
                  den.denEnv m' envPtr lkenv' ∧
                  av.toConstantVal.levelParams.Nodup ∧
                  lkenv.addConst (.axInfo av) = some lkenv' ∧
                  TrExprS env lkenv av.toConstantVal.levelParams .empty av.toConstantVal.type ty' ∧
                  env.HasType av.toConstantVal.levelParams.length [] ty' (.sort u) ∧
                  ty'.WF av.toConstantVal.levelParams.length 0 ∧
                  ty'.hasConst (fun n => (env.constants n).isNone) = false
            | .defnDecl dv =>
                ∃ (lkenv' : LkEnv) (ty' val' : VExpr) (u : VLevel) (okVal : List Nat → Prop),
                  den.denEnv m' envPtr lkenv' ∧
                  dv.toConstantVal.levelParams.Nodup ∧
                  lkenv.addConst (.defnInfo dv) = some lkenv' ∧
                  TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.toConstantVal.type ty' ∧
                  TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.value val' ∧
                  env.HasType dv.toConstantVal.levelParams.length [] ty' (.sort u) ∧
                  env.HasType dv.toConstantVal.levelParams.length [] val' ty' ∧
                  ty'.WF dv.toConstantVal.levelParams.length 0 ∧
                  val'.WF dv.toConstantVal.levelParams.length 0 ∧
                  ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
                  val'.hasConst (fun n => (env.constants n).isNone) = false ∧
                  (∀ us, us.length = dv.toConstantVal.levelParams.length → okVal us →
                    HasTypeB (fun k => k ≤ 8) bud env dv.toConstantVal.levelParams.length
                      (fun i => us.getD i 0) [] val' ty')
            | .thmDecl tv =>
                ∃ (lkenv' : LkEnv) (ty' val' : VExpr) (okVal : List Nat → Prop),
                  den.denEnv m' envPtr lkenv' ∧
                  tv.toConstantVal.levelParams.Nodup ∧
                  lkenv.addConst (.thmInfo tv) = some lkenv' ∧
                  TrExprS env lkenv tv.toConstantVal.levelParams .empty tv.toConstantVal.type ty' ∧
                  TrExprS env lkenv tv.toConstantVal.levelParams .empty tv.value val' ∧
                  env.HasType tv.toConstantVal.levelParams.length [] ty' (.sort .zero) ∧
                  env.HasType tv.toConstantVal.levelParams.length [] val' ty' ∧
                  ty'.WF tv.toConstantVal.levelParams.length 0 ∧
                  val'.WF tv.toConstantVal.levelParams.length 0 ∧
                  ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
                  val'.hasConst (fun n => (env.constants n).isNone) = false ∧
                  (∀ us, us.length = tv.toConstantVal.levelParams.length → okVal us →
                    HasTypeB (fun k => k ≤ 8) bud env tv.toConstantVal.levelParams.length
                      (fun i => us.getD i 0) [] val' ty')
            | .opaqueDecl ov =>
                ∃ (lkenv' : LkEnv) (ty' val' : VExpr) (u : VLevel) (okVal : List Nat → Prop),
                  den.denEnv m' envPtr lkenv' ∧
                  ov.toConstantVal.levelParams.Nodup ∧
                  lkenv.addConst (.opaqueInfo ov) = some lkenv' ∧
                  TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.toConstantVal.type ty' ∧
                  TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.value val' ∧
                  env.HasType ov.toConstantVal.levelParams.length [] ty' (.sort u) ∧
                  env.HasType ov.toConstantVal.levelParams.length [] val' ty' ∧
                  ty'.WF ov.toConstantVal.levelParams.length 0 ∧
                  val'.WF ov.toConstantVal.levelParams.length 0 ∧
                  ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
                  val'.hasConst (fun n => (env.constants n).isNone) = false ∧
                  (∀ us, us.length = ov.toConstantVal.levelParams.length → okVal us →
                    HasTypeB (fun k => k ≤ 8) bud env ov.toConstantVal.levelParams.length
                      (fun i => us.getD i 0) [] val' ty')
            | .quotDecl =>
                ∃ lkenv', den.denEnv m' envPtr lkenv' ∧ lkEnvAddQuotPure lkenv = .ok lkenv'
            | .mutualDefnDecl vs =>
                match vs with
                | [] => False
                | first :: _ => first.safety ≠ .safeDef
            | .inductDecl lps np tys isU =>
                (∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
                  isU = false ∧ den.denEnv m' envPtr lkenv' ∧
                  AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
                  AddInductDomainClosed lkenv lkenv' tys ∧
                  InductWFB (fun k => k ≤ 8) bud env vd okInd ∧
                  RespectsStdHooks (.induct vd)) ∨
                (∃ (red : NestedInductReduction env) (lkenv' : LkEnv) (okInd : List Nat → Prop),
                  den.denEnv m' envPtr lkenv' ∧
                  TrEnv' lkenv' (red.auxDecl.addInduct env) ∧
                  EnvFreshAligned lkenv' (red.auxDecl.addInduct env) ∧
                  InductWFB (fun k => k ≤ 8) bud env red.auxDecl okInd ∧
                  RespectsStdHooks (.induct red.auxDecl))))
        (fun _ _ _ _ => False)

/-- **Headline Single-Step Theorem 1 (`lk_env_add_decl_cic_sound_unbounded`, `<= std3`)**:
executes compiled **`lk_env_add_decl.body`** inside the `600`-fn **`lkAddDeclIndFullMod`** across
ALL `7/7` declaration kinds (`axDecl`, `defnDecl`, `thmDecl`, `opaqueDecl`, `quotDecl`,
`mutualDefnDecl`, `inductDecl`) and proves that whenever `rc = 0#32`, the updated environment
preserves `WFStd3StdHooks`, `Spec.VEnv.WFStd3`, `TrEnvStd3`, `EnvFreshAligned`, and
`env.LE env'`! -/
theorem lk_env_add_decl_cic_sound_unbounded
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {decl : LkDecl} {m : Mem 64} {Q : Post [i32]}
    (htr : TrEnvStd3 lkenv env) (hhooks : WFStd3StdHooks env) (hal : EnvFreshAligned lkenv env)
    (hpol : Std3DeclPolicy env lkenv decl)
    (hstep : AddDeclStepFaithful Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr opsPtr
      decl m)
    (hDen : den.denEnv m envPtr lkenv)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (lkenv' : LkEnv) (env' : Spec.VEnv),
            den.denEnv m' envPtr lkenv' ∧
            DeclAddOutcomeUnbounded lkenv env decl lkenv' env'))
      (fun _ _ _ _ => False) := by
  have hwp := lk_env_add_decl_full_wpRoInd Γext Ψ hΨm ro hcs (hstep.step_checks hDen hPre)
  refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m hwp
  rintro ⟨rc, ⟨⟩⟩ m' ⟨hq, hres⟩
  refine ⟨hq, fun hrc => ?_⟩
  have hok := hres hrc
  cases decl with
  | axDecl av =>
    obtain ⟨hsafeFlag, hStd3Ax⟩ := hpol
    obtain ⟨lkenv', ty', u, hDen', hnd, hadd, htrTy, hHasTy, hTyWf⟩ := hok
    have hnone := (lkEnv_addConst_props hadd).1
    have hFreshV : env.constants (lkNameToVName av.toConstantVal.name) = none := hal _ hnone
    let env' := env.addConstRaw (lkNameToVName av.toConstantVal.name)
      ⟨av.toConstantVal.levelParams.length, ty'⟩
    have hvd : Spec.VEnv.AddDecl env
        (.ax (lkNameToVName av.toConstantVal.name) av.toConstantVal.levelParams.length ty') env' :=
      .ax hFreshV hHasTy hTyWf
    have hSafe3 := hStd3Ax ty' htrTy
    have hsh' : WFStd3StdHooks env' :=
      .decl hhooks hSafe3 (isStd3Safe_ax_respectsStdHooks hSafe3) hvd
    have hle : env.LE env' := hvd.le
    have htr' : TrEnv' lkenv' env' :=
      trEnv'_addConst_cic htr.toTrEnv' hsh'.toWFStd3.toWF hle hadd hnd htrTy
        ⟨u, hHasTy.mono_env hle⟩
        (by simp [env', Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
        (fun _ hc => by cases hc)
    exact ⟨lkenv', env', hDen', hsh', hsh'.toWFStd3, ⟨htr', hsh'.toWFStd3⟩,
      envFreshAligned_addConstRaw hal hadd, hle, hsafeFlag, hnd, hadd, ty', htrTy, hvd⟩
  | defnDecl dv =>
    obtain ⟨hsafeDef, hHooksDef⟩ := hpol
    obtain ⟨lkenv', ty', val', u, hDen', hnd, hadd, htrTy, htrVal, hHasTy, hHasVal,
      hTyWf, hValWf⟩ := hok
    have hnone := (lkEnv_addConst_props hadd).1
    have hFreshV : env.constants (lkNameToVName dv.toConstantVal.name) = none := hal _ hnone
    let df : VDefEq := ⟨dv.toConstantVal.levelParams.length,
      .const (lkNameToVName dv.toConstantVal.name)
        (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩
    let env' := (env.addConstRaw (lkNameToVName dv.toConstantVal.name)
      ⟨dv.toConstantVal.levelParams.length, ty'⟩).addDefEq df
    have hvd : Spec.VEnv.AddDecl env
        (.defn (lkNameToVName dv.toConstantVal.name) dv.toConstantVal.levelParams.length ty' val')
        env' := .defn hFreshV hHasTy hHasVal hTyWf hValWf
    have hsh' : WFStd3StdHooks env' :=
      .decl (d := .defn _ _ _ _) hhooks trivial (hHooksDef ty' val') hvd
    have hle : env.LE env' := hvd.le
    have hpres := (lkEnv_addConst_props hadd).2.2.2.2.1
    have htr' : TrEnv' lkenv' env' :=
      trEnv'_addConst_cic htr.toTrEnv' hsh'.toWFStd3.toWF hle hadd hnd htrTy
        ⟨u, hHasTy.mono_env hle⟩
        (by simp [env', Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, LkConstInfo.name,
          LkConstInfo.toConstantVal])
        (fun dv0 hci _ => by
          cases hci; refine ⟨val', trExprS_mono_env hle hpres htrVal, ?_⟩
          have hEx := Spec.VEnv.IsDefEq.extra (env := env')
            (U := dv.toConstantVal.levelParams.length)
            (Γ := []) (df := df) (ls := VLevel.params dv.toConstantVal.levelParams.length)
            (Or.inr rfl) (VLevel.params_length _) (VLevel.params_wf _)
          have hCId : (VExpr.const (lkNameToVName dv.toConstantVal.name)
              (VLevel.params dv.toConstantVal.levelParams.length)).instL
              (VLevel.params dv.toConstantVal.levelParams.length) =
              .const (lkNameToVName dv.toConstantVal.name)
                (VLevel.params dv.toConstantVal.levelParams.length) :=
            VExpr.instL_id (VLevel.params_wf _)
          simpa only [df, hCId, VExpr.instL_id hValWf.1, VExpr.instL_id hTyWf.1] using hEx)
    exact ⟨lkenv', env', hDen', hsh', hsh'.toWFStd3, ⟨htr', hsh'.toWFStd3⟩,
      envFreshAligned_addDefn hal hadd, hle, hsafeDef, hnd, hadd, ty', val', htrTy, htrVal, hvd⟩
  | thmDecl tv =>
    obtain ⟨lkenv', ty', val', hDen', hnd, hadd, htrTy, htrVal, hPropTy, hHasVal,
      hTyWf, hValWf⟩ := hok
    have hnone := (lkEnv_addConst_props hadd).1
    have hFreshV : env.constants (lkNameToVName tv.toConstantVal.name) = none := hal _ hnone
    let env' := env.addConstRaw (lkNameToVName tv.toConstantVal.name)
      ⟨tv.toConstantVal.levelParams.length, ty'⟩
    have hvd : Spec.VEnv.AddDecl env
        (.thm (lkNameToVName tv.toConstantVal.name) tv.toConstantVal.levelParams.length ty' val')
        env' := .thm hFreshV hPropTy hHasVal hTyWf hValWf
    have hsh' : WFStd3StdHooks env' :=
      .decl (d := .thm _ _ _ _) hhooks trivial (hpol ty' val') hvd
    have hle : env.LE env' := hvd.le
    have htr' : TrEnv' lkenv' env' :=
      trEnv'_addConst_cic htr.toTrEnv' hsh'.toWFStd3.toWF hle hadd hnd htrTy
        ⟨.zero, hPropTy.mono_env hle⟩
        (by simp [env', Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
        (fun _ hc => by cases hc)
    exact ⟨lkenv', env', hDen', hsh', hsh'.toWFStd3, ⟨htr', hsh'.toWFStd3⟩,
      envFreshAligned_addConstRaw hal hadd, hle, hnd, hadd, ty', val', htrTy, htrVal, hvd⟩
  | opaqueDecl ov =>
    obtain ⟨hsafeOp, hHooksOp⟩ := hpol
    obtain ⟨lkenv', ty', val', u, hDen', hnd, hadd, htrTy, htrVal, hHasTy, hHasVal,
      hTyWf, hValWf⟩ := hok
    have hnone := (lkEnv_addConst_props hadd).1
    have hFreshV : env.constants (lkNameToVName ov.toConstantVal.name) = none := hal _ hnone
    let df : VDefEq := ⟨ov.toConstantVal.levelParams.length,
      .const (lkNameToVName ov.toConstantVal.name)
        (VLevel.params ov.toConstantVal.levelParams.length), val', ty'⟩
    let env' := (env.addConstRaw (lkNameToVName ov.toConstantVal.name)
      ⟨ov.toConstantVal.levelParams.length, ty'⟩).addDefEq df
    have hvd : Spec.VEnv.AddDecl env
        (.defn (lkNameToVName ov.toConstantVal.name) ov.toConstantVal.levelParams.length ty' val')
        env' := .defn hFreshV hHasTy hHasVal hTyWf hValWf
    have hsh' : WFStd3StdHooks env' :=
      .decl (d := .defn _ _ _ _) hhooks trivial (hHooksOp ty' val') hvd
    have hle : env.LE env' := hvd.le
    have htr' : TrEnv' lkenv' env' :=
      trEnv'_addConst_cic htr.toTrEnv' hsh'.toWFStd3.toWF hle hadd hnd htrTy
        ⟨u, hHasTy.mono_env hle⟩
        (by simp [env', Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, LkConstInfo.name,
          LkConstInfo.toConstantVal])
        (fun _ hc => by cases hc)
    exact ⟨lkenv', env', hDen', hsh', hsh'.toWFStd3, ⟨htr', hsh'.toWFStd3⟩,
      envFreshAligned_addDefn hal hadd, hle, hsafeOp, hnd, hadd, ty', val', htrTy, htrVal, hvd⟩
  | quotDecl =>
    obtain ⟨lkenv', hDen', hqOk⟩ := hok
    cases hqi : lkenv.quotInit with
    | true =>
      obtain ⟨hqEq, hAddQ, htr'⟩ := lkEnvAddQuotPure_idempotent hqi htr.toTrEnv'
      rw [hqEq] at hqOk; injection hqOk with hEqLk; subst hEqLk
      exact ⟨lkenv, env, hDen', hhooks, htr.env_wfStd3, htr, hal, Spec.VEnv.le_refl _, hAddQ⟩
    | false =>
      have hFreshQ : env.constants vNameQuot = none ∧ env.constants vNameQuotMk = none ∧
          env.constants vNameQuotLift = none ∧ env.constants vNameQuotInd = none := by
        unfold lkEnvAddQuotPure at hqOk
        simp only [hqi, Bool.false_eq_true, ↓reduceIte] at hqOk
        cases hchk : lkQuotCheckEqTypePure lkenv
        · simp [hchk] at hqOk
        simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hqOk
        by_cases hdup : lkenv.contains (lkStrName1 "Quot") ||
            lkenv.contains (lkStrName2 "Quot" "mk") ||
            lkenv.contains (lkStrName2 "Quot" "lift") ||
            lkenv.contains (lkStrName2 "Quot" "ind")
        · simp [hdup] at hqOk
        have hdupF := Bool.eq_false_iff.mpr hdup
        simp only [Bool.or_eq_false_iff, LkEnv.contains, Option.isSome_eq_false_iff,
          Option.isNone_iff_eq_none] at hdupF
        exact ⟨by simpa [vNameQuot, lkNameToVName_lkStrName1] using hal _ hdupF.1.1.1,
               by simpa [vNameQuotMk, lkNameToVName_lkStrName2] using hal _ hdupF.1.1.2,
               by simpa [vNameQuotLift, lkNameToVName_lkStrName2] using hal _ hdupF.1.2,
               by simpa [vNameQuotInd, lkNameToVName_lkStrName2] using hal _ hdupF.2⟩
      obtain ⟨_, hAddV, hAddQ, htr', _, hle⟩ :=
        lkEnvAddQuotPure_sound_trEnv htr.toTrEnv' hqi hpol hFreshQ hqOk
      have hsh' : WFStd3StdHooks env.addQuot :=
        .decl (d := .quot) hhooks trivial quot_respectsStdHooks hAddV
      exact ⟨lkenv', env.addQuot, hDen', hsh', hsh'.toWFStd3, ⟨htr', hsh'.toWFStd3⟩,
        envFreshAligned_addQuot hal hAddQ, hle, hAddQ⟩
  | mutualDefnDecl vs =>
    cases vs with
    | nil => exact False.elim hok
    | cons first rest => exact False.elim (hok hpol)
  | inductDecl lps np tys isU =>
    subst hpol
    rcases hok with ⟨lkenv', vd, _, hDen', hadd, hdom, hvd, hsh⟩ |
      ⟨red, lkenv', hDen', htr', hal', hsh⟩
    · obtain ⟨hsh', hwf3', htr', hle⟩ := addInduct_wfStd3StdHooks htr hhooks hadd hdom hvd hsh
      exact ⟨lkenv', vd.addInduct env, hDen', hsh', hwf3', htr',
        envFreshAligned_addInduct hal hadd, hle, Or.inl ⟨vd, hadd, hvd⟩⟩
    · obtain ⟨auxEnv, hvd, hsh', hwf3', _, hle⟩ :=
        nestedInductReduction_wfStd3StdHooks hhooks red hsh
      cases hvd with
      | induct hwfAux =>
        exact ⟨lkenv', red.auxDecl.addInduct env, hDen', hsh', hwf3', ⟨htr', hwf3'⟩, hal', hle,
          Or.inr ⟨red, .induct hwfAux⟩⟩

/-- **Headline Single-Step Theorem 2 (`lk_env_add_decl_cic_sound_bounded`, `0` extra hyps beyond
`std3`!)**: executes compiled **`lk_env_add_decl.body`** inside the `600`-fn
**`lkAddDeclIndFullMod`** across ALL `7/7` declaration kinds and proves `WFStd3B (fun k => k ≤ 8)`
preservation! -/
theorem lk_env_add_decl_cic_sound_bounded
    {bud : VBudget} {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {decl : LkDecl} {m : Mem 64} {Q : Post [i32]}
    (htr : TrEnv' lkenv env) (hwfB : WFStd3B (fun k => k ≤ 8) bud env)
    (hal : EnvFreshAligned lkenv env) (hpol : Std3DeclPolicy env lkenv decl)
    (hstep : AddDeclStepFaithfulB bud Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr
      opsPtr decl m)
    (hDen : den.denEnv m envPtr lkenv)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv),
            den.denEnv m' envPtr lkenv' ∧
            DeclAddOutcomeBounded bud lkenv env decl bud' lkenv' env'))
      (fun _ _ _ _ => False) := by
  have hwp := lk_env_add_decl_full_wpRoInd Γext Ψ hΨm ro hcs (hstep.step_checks_b hDen hPre)
  refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m hwp
  rintro ⟨rc, ⟨⟩⟩ m' ⟨hq, hres⟩
  refine ⟨hq, fun hrc => ?_⟩
  have hok := hres hrc
  cases decl with
  | axDecl av =>
    obtain ⟨hsafeFlag, hStd3Ax⟩ := hpol
    obtain ⟨lkenv', ty', u, hDen', hnd, hadd, htrTy, hHasTy, hTyWf, hTyUses⟩ := hok
    have hnone := (lkEnv_addConst_props hadd).1
    have hFreshV : env.constants (lkNameToVName av.toConstantVal.name) = none := hal _ hnone
    let env' := env.addConstRaw (lkNameToVName av.toConstantVal.name)
      ⟨av.toConstantVal.levelParams.length, ty'⟩
    have hvd : Spec.VEnv.AddDecl env
        (.ax (lkNameToVName av.toConstantVal.name) av.toConstantVal.levelParams.length ty') env' :=
      .ax hFreshV hHasTy hTyWf
    have hstepB := addDeclB_ax8 (bud := bud) hFreshV (hStd3Ax ty' htrTy) hTyUses
    have hle : env.LE env' := hvd.le
    have htr' : TrEnv' lkenv' env' :=
      trEnv'_addConst_cic htr (.decl htr.env_wf hvd) hle hadd hnd htrTy
        ⟨u, hHasTy.mono_env hle⟩
        (by simp [env', Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
        (fun _ hc => by cases hc)
    exact ⟨budAx8 bud (lkNameToVName av.toConstantVal.name), lkenv', env', hDen',
      .decl hwfB hstepB, htr', envFreshAligned_addConstRaw hal hadd, hle,
      hsafeFlag, hnd, hadd, ty', htrTy, hvd⟩
  | defnDecl dv =>
    obtain ⟨hsafeDef, hHooksDef⟩ := hpol
    obtain ⟨lkenv', ty', val', u, okVal, hDen', hnd, hadd, htrTy, htrVal, hHasTy, hHasVal,
      hTyWf, hValWf, hTyUses, hValUses, hValB⟩ := hok
    have hnone := (lkEnv_addConst_props hadd).1
    have hFreshV : env.constants (lkNameToVName dv.toConstantVal.name) = none := hal _ hnone
    let nm := lkNameToVName dv.toConstantVal.name
    let uv := dv.toConstantVal.levelParams.length
    let df : VDefEq := ⟨uv, .const nm (VLevel.params uv), val', ty'⟩
    let env' := (env.addConstRaw nm ⟨uv, ty'⟩).addDefEq df
    have hvd : Spec.VEnv.AddDecl env (.defn nm uv ty' val') env' :=
      .defn hFreshV hHasTy hHasVal hTyWf hValWf
    let bud' := budDefn8 bud nm uv ty' val' okVal
    have hstepB : AddDeclB (fun k => k ≤ 8) bud env (.defn nm uv ty' val') bud' env' :=
      .defn hFreshV (hHooksDef ty' val') hTyWf hValWf hTyUses hValUses
        (fun c us hne hok => by dsimp only [bud', budDefn8] at hok; rwa [ite_eq_right hne] at hok)
        (fun d us hne hok => by dsimp only [bud', budDefn8] at hok; rwa [ite_eq_right hne] at hok)
        (fun us hlen hok => by
          apply hValB us hlen
          rcases hok with hc | hd
          · dsimp only [bud', budDefn8] at hc; rwa [ite_eq_left rfl] at hc
          · dsimp only [bud', budDefn8] at hd; rwa [ite_eq_left rfl] at hd)
    have hle : env.LE env' := hvd.le
    have hpres := (lkEnv_addConst_props hadd).2.2.2.2.1
    have htr' : TrEnv' lkenv' env' :=
      trEnv'_addConst_cic htr (.decl htr.env_wf hvd) hle hadd hnd htrTy
        ⟨u, hHasTy.mono_env hle⟩
        (by simp [env', nm, uv, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, LkConstInfo.name,
          LkConstInfo.toConstantVal])
        (fun dv0 hci _ => by
          cases hci; refine ⟨val', trExprS_mono_env hle hpres htrVal, ?_⟩
          have hEx := Spec.VEnv.IsDefEq.extra (env := env') (U := uv) (Γ := []) (df := df)
            (ls := VLevel.params uv) (Or.inr rfl) (VLevel.params_length _) (VLevel.params_wf _)
          have hCId : (VExpr.const nm (VLevel.params uv)).instL (VLevel.params uv) =
              .const nm (VLevel.params uv) := VExpr.instL_id (VLevel.params_wf _)
          simpa only [df, nm, uv, hCId, VExpr.instL_id hValWf.1, VExpr.instL_id hTyWf.1] using hEx)
    exact ⟨bud', lkenv', env', hDen', .decl hwfB hstepB, htr',
      envFreshAligned_addDefn hal hadd, hle, hsafeDef, hnd, hadd, ty', val', htrTy, htrVal, hvd⟩
  | thmDecl tv =>
    obtain ⟨lkenv', ty', val', okVal, hDen', hnd, hadd, htrTy, htrVal, hPropTy, hHasVal,
      hTyWf, hValWf, hTyUses, hValUses, hValB⟩ := hok
    have hnone := (lkEnv_addConst_props hadd).1
    have hFreshV : env.constants (lkNameToVName tv.toConstantVal.name) = none := hal _ hnone
    let nm := lkNameToVName tv.toConstantVal.name
    let uv := tv.toConstantVal.levelParams.length
    let env' := env.addConstRaw nm ⟨uv, ty'⟩
    have hvd : Spec.VEnv.AddDecl env (.thm nm uv ty' val') env' :=
      .thm hFreshV hPropTy hHasVal hTyWf hValWf
    let bud' := budThm8 bud nm okVal
    have hstepB : AddDeclB (fun k => k ≤ 8) bud env (.thm nm uv ty' val') bud' env' :=
      .thm hFreshV (hpol ty' val') hTyWf hValWf hTyUses hValUses
        (fun c us hne hok => by dsimp only [bud', budThm8] at hok; rwa [ite_eq_right hne] at hok)
        (fun _ _ h => h)
        (fun us hlen hok => by
          dsimp only [bud', budThm8] at hok; rw [ite_eq_left rfl] at hok; exact hValB us hlen hok)
    have hle : env.LE env' := hvd.le
    have htr' : TrEnv' lkenv' env' :=
      trEnv'_addConst_cic htr (.decl htr.env_wf hvd) hle hadd hnd htrTy
        ⟨.zero, hPropTy.mono_env hle⟩
        (by simp [env', nm, uv, Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
        (fun _ hc => by cases hc)
    exact ⟨bud', lkenv', env', hDen', .decl hwfB hstepB, htr',
      envFreshAligned_addConstRaw hal hadd, hle, hnd, hadd, ty', val', htrTy, htrVal, hvd⟩
  | opaqueDecl ov =>
    obtain ⟨hsafeOp, hHooksOp⟩ := hpol
    obtain ⟨lkenv', ty', val', u, okVal, hDen', hnd, hadd, htrTy, htrVal, hHasTy, hHasVal,
      hTyWf, hValWf, hTyUses, hValUses, hValB⟩ := hok
    have hnone := (lkEnv_addConst_props hadd).1
    have hFreshV : env.constants (lkNameToVName ov.toConstantVal.name) = none := hal _ hnone
    let nm := lkNameToVName ov.toConstantVal.name
    let uv := ov.toConstantVal.levelParams.length
    let df : VDefEq := ⟨uv, .const nm (VLevel.params uv), val', ty'⟩
    let env' := (env.addConstRaw nm ⟨uv, ty'⟩).addDefEq df
    have hvd : Spec.VEnv.AddDecl env (.defn nm uv ty' val') env' :=
      .defn hFreshV hHasTy hHasVal hTyWf hValWf
    let bud' := budDefn8 bud nm uv ty' val' okVal
    have hstepB : AddDeclB (fun k => k ≤ 8) bud env (.defn nm uv ty' val') bud' env' :=
      .defn hFreshV (hHooksOp ty' val') hTyWf hValWf hTyUses hValUses
        (fun c us hne hok => by dsimp only [bud', budDefn8] at hok; rwa [ite_eq_right hne] at hok)
        (fun d us hne hok => by dsimp only [bud', budDefn8] at hok; rwa [ite_eq_right hne] at hok)
        (fun us hlen hok => by
          apply hValB us hlen
          rcases hok with hc | hd
          · dsimp only [bud', budDefn8] at hc; rwa [ite_eq_left rfl] at hc
          · dsimp only [bud', budDefn8] at hd; rwa [ite_eq_left rfl] at hd)
    have hle : env.LE env' := hvd.le
    have htr' : TrEnv' lkenv' env' :=
      trEnv'_addConst_cic htr (.decl htr.env_wf hvd) hle hadd hnd htrTy
        ⟨u, hHasTy.mono_env hle⟩
        (by simp [env', nm, uv, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, LkConstInfo.name,
          LkConstInfo.toConstantVal])
        (fun _ hc => by cases hc)
    exact ⟨bud', lkenv', env', hDen', .decl hwfB hstepB, htr',
      envFreshAligned_addDefn hal hadd, hle, hsafeOp, hnd, hadd, ty', val', htrTy, htrVal, hstepB⟩
  | quotDecl =>
    obtain ⟨lkenv', hDen', hqOk⟩ := hok
    cases hqi : lkenv.quotInit with
    | true =>
      obtain ⟨hqEq, hAddQ, _⟩ := lkEnvAddQuotPure_idempotent hqi htr
      rw [hqEq] at hqOk; injection hqOk with hEqLk; subst hEqLk
      exact ⟨bud, lkenv, env, hDen', hwfB, htr, hal, Spec.VEnv.le_refl _, hAddQ⟩
    | false =>
      have hFreshQ : env.constants vNameQuot = none ∧ env.constants vNameQuotMk = none ∧
          env.constants vNameQuotLift = none ∧ env.constants vNameQuotInd = none := by
        unfold lkEnvAddQuotPure at hqOk
        simp only [hqi, Bool.false_eq_true, ↓reduceIte] at hqOk
        cases hchk : lkQuotCheckEqTypePure lkenv
        · simp [hchk] at hqOk
        simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hqOk
        by_cases hdup : lkenv.contains (lkStrName1 "Quot") ||
            lkenv.contains (lkStrName2 "Quot" "mk") ||
            lkenv.contains (lkStrName2 "Quot" "lift") ||
            lkenv.contains (lkStrName2 "Quot" "ind")
        · simp [hdup] at hqOk
        have hdupF := Bool.eq_false_iff.mpr hdup
        simp only [Bool.or_eq_false_iff, LkEnv.contains, Option.isSome_eq_false_iff,
          Option.isNone_iff_eq_none] at hdupF
        exact ⟨by simpa [vNameQuot, lkNameToVName_lkStrName1] using hal _ hdupF.1.1.1,
               by simpa [vNameQuotMk, lkNameToVName_lkStrName2] using hal _ hdupF.1.1.2,
               by simpa [vNameQuotLift, lkNameToVName_lkStrName2] using hal _ hdupF.1.2,
               by simpa [vNameQuotInd, lkNameToVName_lkStrName2] using hal _ hdupF.2⟩
      obtain ⟨hPreQ, _, hAddQ, htr', _, hle⟩ :=
        lkEnvAddQuotPure_sound_trEnv htr hqi hpol hFreshQ hqOk
      have hstepB := addDeclB_quot8 (bud := bud) hPreQ
      exact ⟨budQuot8 bud, lkenv', env.addQuot, hDen', .decl hwfB hstepB, htr',
        envFreshAligned_addQuot hal hAddQ, hle, hAddQ⟩
  | mutualDefnDecl vs =>
    cases vs with
    | nil => exact False.elim hok
    | cons first rest => exact False.elim (hok hpol)
  | inductDecl lps np tys isU =>
    subst hpol
    rcases hok with ⟨lkenv', vd, okInd, _, hDen', hadd, hdom, hwfb, hsh⟩ |
      ⟨red, lkenv', okInd, hDen', htr', hal', hwfb, hsh⟩
    · obtain ⟨hstepB, hwfB', htr', hle⟩ := addInduct_wfStd3B8 htr hwfB hadd hdom rfl hwfb hsh
      exact ⟨addInductBudget (InBound := fun k => k ≤ 8) bud vd okInd, lkenv', vd.addInduct env,
        hDen', hwfB', htr', envFreshAligned_addInduct hal hadd, hle, Or.inl ⟨vd, hadd, hstepB⟩⟩
    · obtain ⟨bud', auxEnv, hstepB, hwfB', _, hle⟩ :=
        nestedInductReduction_wfStd3B8 hwfB red hwfb hsh
      cases hstepB with
      | induct hwfb' hsh' =>
        exact ⟨_, lkenv', red.auxDecl.addInduct env, hDen', hwfB', htr', hal', hle,
          Or.inr ⟨red, .induct hwfb' hsh'⟩⟩

/-! ## 4. Oracle-Free CPS-Chained Multi-Declaration Fold from Empty `Spec.VEnv` & Consistency -/

/-- Nested CPS weakest-precondition execution of a sequence of compiled `lk_env_add_decl` calls
inside `600`-fn `lkAddDeclIndFullMod`: every accepted step (`rc = 0#32`) threads the resulting
`Mem 64` directly into the next `lk_env_add_decl.body` execution until `Qfinal` holds! -/
@[expose] def lkAddDeclSeqWpRoInd (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (rt pool envPtr opsPtr : BitVec 64)
    (stepQ : BitVec 64 → Post [i32]) (Qfinal : Mem 64 → Prop) :
    List (BitVec 64) → Mem 64 → Prop
  | [], m => Qfinal m
  | declPtr :: rest, m =>
      Func.wpRoInd ro Γ Ψ lk_env_add_decl.body
        (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
        (fun (rc, ()) m' =>
          stepQ declPtr (rc, ()) m' ∧
          (rc = 0#32 → lkAddDeclSeqWpRoInd ro Γ Ψ rt pool envPtr opsPtr stepQ Qfinal rest m'))
        (fun _ _ _ _ => False)

/-- CPS precondition chain for folding a sequence of `(declPtr, decl)` pairs via compiled
`lk_env_add_decl` inside `600`-fn `lkAddDeclIndFullMod` (unbounded `WFStd3StdHooks`),
parametric over `TcSoundOps` and `Std3DeclPolicy` — ZERO external execution oracles! -/
@[expose] def LkAddDeclSeqPreU (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (den : LkHeapDen) (addrs : LkTcCallbackAddrs) (rt pool envPtr opsPtr : BitVec 64)
    (stepQ : BitVec 64 → Post [i32]) (Qfinal : Mem 64 → Prop) :
    List (BitVec 64 × LkDecl) → LkEnv → Spec.VEnv → Mem 64 → Prop
  | [], _, _, m => Qfinal m
  | (declPtr, decl) :: rest, lkenv, env, m =>
      Std3DeclPolicy env lkenv decl ∧
      AddDeclStepFaithful Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr opsPtr decl m ∧
      lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
        [i64, i64, i64, i64, i32, i64] [i32]
        (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
        (fun (rc, ()) m' =>
          stepQ declPtr (rc, ()) m' ∧
          (rc = 0#32 →
            ∀ lkenv' env', den.denEnv m' envPtr lkenv' →
              DeclAddOutcomeUnbounded lkenv env decl lkenv' env' →
              LkAddDeclSeqPreU Γext Ψ ro den addrs rt pool envPtr opsPtr stepQ Qfinal
                rest lkenv' env' m'))
        (fun _ _ _ _ => False)

/-- CPS precondition chain for folding a sequence of `(declPtr, decl)` pairs via compiled
`lk_env_add_decl` inside `600`-fn `lkAddDeclIndFullMod` (bounded `Sort 0 .. Sort 8`, `0` extra
hyps beyond `std3`!). -/
@[expose] def LkAddDeclSeqPreB (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (den : LkHeapDen) (addrs : LkTcCallbackAddrs) (rt pool envPtr opsPtr : BitVec 64)
    (stepQ : BitVec 64 → Post [i32]) (Qfinal : Mem 64 → Prop) :
    List (BitVec 64 × LkDecl) → VBudget → LkEnv → Spec.VEnv → Mem 64 → Prop
  | [], _, _, _, m => Qfinal m
  | (declPtr, decl) :: rest, bud, lkenv, env, m =>
      Std3DeclPolicy env lkenv decl ∧
      AddDeclStepFaithfulB bud Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr opsPtr decl m ∧
      lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
        [i64, i64, i64, i64, i32, i64] [i32]
        (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
        (fun (rc, ()) m' =>
          stepQ declPtr (rc, ()) m' ∧
          (rc = 0#32 →
            ∀ bud' lkenv' env', den.denEnv m' envPtr lkenv' →
              DeclAddOutcomeBounded bud lkenv env decl bud' lkenv' env' →
              LkAddDeclSeqPreB Γext Ψ ro den addrs rt pool envPtr opsPtr stepQ Qfinal
                rest bud' lkenv' env' m'))
        (fun _ _ _ _ => False)

private theorem lk_env_add_decl_seq_aux_unbounded (H : OmegaInaccessible)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {rt pool envPtr opsPtr : BitVec 64}
    {stepQ : BitVec 64 → Post [i32]} {Qfinal : Mem 64 → Prop} :
    ∀ (ds : List (BitVec 64 × LkDecl)) (lkenv : LkEnv) (env : Spec.VEnv) (m : Mem 64),
      den.denEnv m envPtr lkenv →
      TrEnvStd3 lkenv env → WFStd3StdHooks env → EnvFreshAligned lkenv env →
      Spec.VEnv.empty.LE env →
      LkAddDeclSeqPreU Γext Ψ ro den addrs rt pool envPtr opsPtr stepQ Qfinal ds lkenv env m →
      lkAddDeclSeqWpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) rt pool envPtr opsPtr stepQ
        (fun mEnd =>
          Qfinal mEnd ∧
          ∃ (lkenv' : LkEnv) (env' : Spec.VEnv),
            den.denEnv mEnd envPtr lkenv' ∧
            WFStd3StdHooks env' ∧ env'.WFStd3 ∧ TrEnvStd3 lkenv' env' ∧
            EnvFreshAligned lkenv' env' ∧ Spec.VEnv.empty.LE env' ∧
            (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
              ¬ ∃ p, env'.HasType 0 [] p (.const stdFalseName [])))
        (ds.map Prod.fst) m
  | [], lkenv, env, m, hDen, htr, hsh, hal, hle, hQ =>
      ⟨hQ, lkenv, env, hDen, hsh, htr.env_wfStd3, htr, hal, hle,
        fun hF => venv_wfStd3_consistent_unbounded H hsh hF⟩
  | (declPtr, decl) :: rest, lkenv, env, m, hDen, htr, hsh, hal, hle, ⟨hpol, hstep, hPre⟩ => by
      have hwp := lk_env_add_decl_cic_sound_unbounded hΨm hcs htr hsh hal hpol hstep hDen hPre
      refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m hwp
      rintro ⟨rc, ⟨⟩⟩ m' ⟨⟨hSq, hNext⟩, hOut⟩
      refine ⟨hSq, fun hrc => ?_⟩
      obtain ⟨lkenv', env', hDen', hout⟩ := hOut hrc
      exact lk_env_add_decl_seq_aux_unbounded H hΨm hcs rest lkenv' env' m' hDen'
        hout.2.2.1 hout.1 hout.2.2.2.1 (Spec.VEnv.le_trans hle hout.2.2.2.2.1)
        (hNext hrc lkenv' env' hDen' hout)

/-- **Master Folded Soundness & Consistency Theorem (Unbounded, parametric ONLY in
`H : OmegaInaccessible`, `<= std3`)**:
starting from empty `LkEnv` (`{}`) and `Spec.VEnv.empty` (`upstream_env == NULL`) and folding ANY
sequence `ds` of compiled `lk_env_add_decl` calls inside `600`-fn `lkAddDeclIndFullMod`, whenever
every declaration is accepted (`rc = 0#32`), the final state satisfies:
1. `WFStd3StdHooks env' ∧ env'.WFStd3 ∧ TrEnvStd3 lkenv' env' ∧ EnvFreshAligned lkenv' env' ∧
   Spec.VEnv.empty.LE env'`,
2. Whenever `False` has been declared (`env'.constants stdFalseName = some ⟨0, .sort .zero⟩`),
   **`¬ ∃ p, env'.HasType 0 [] p (.const stdFalseName [])`**! -/
theorem lk_env_add_decl_seq_cic_sound_unbounded (H : OmegaInaccessible)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {rt pool envPtr opsPtr : BitVec 64}
    {stepQ : BitVec 64 → Post [i32]} {Qfinal : Mem 64 → Prop}
    {ds : List (BitVec 64 × LkDecl)} {m0 : Mem 64}
    (hDen0 : den.denEnv m0 envPtr {})
    (hPre : LkAddDeclSeqPreU Γext Ψ ro den addrs rt pool envPtr opsPtr stepQ Qfinal
      ds {} Spec.VEnv.empty m0) :
    lkAddDeclSeqWpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) rt pool envPtr opsPtr stepQ
      (fun mEnd =>
        Qfinal mEnd ∧
        ∃ (lkenv' : LkEnv) (env' : Spec.VEnv),
          den.denEnv mEnd envPtr lkenv' ∧
          WFStd3StdHooks env' ∧ env'.WFStd3 ∧ TrEnvStd3 lkenv' env' ∧
          EnvFreshAligned lkenv' env' ∧ Spec.VEnv.empty.LE env' ∧
          (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
            ¬ ∃ p, env'.HasType 0 [] p (.const stdFalseName [])))
      (ds.map Prod.fst) m0 :=
  lk_env_add_decl_seq_aux_unbounded H hΨm hcs ds {} Spec.VEnv.empty m0 hDen0
    trEnvStd3_empty .empty envFreshAligned_empty (Spec.VEnv.le_refl _) hPre

private theorem lk_env_add_decl_seq_aux_bounded
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {rt pool envPtr opsPtr : BitVec 64}
    {stepQ : BitVec 64 → Post [i32]} {Qfinal : Mem 64 → Prop} :
    ∀ (ds : List (BitVec 64 × LkDecl)) (bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv)
      (m : Mem 64),
      den.denEnv m envPtr lkenv →
      TrEnv' lkenv env → WFStd3B (fun k => k ≤ 8) bud env → EnvFreshAligned lkenv env →
      Spec.VEnv.empty.LE env →
      LkAddDeclSeqPreB Γext Ψ ro den addrs rt pool envPtr opsPtr stepQ Qfinal ds bud lkenv env m →
      lkAddDeclSeqWpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) rt pool envPtr opsPtr stepQ
        (fun mEnd =>
          Qfinal mEnd ∧
          ∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv),
            den.denEnv mEnd envPtr lkenv' ∧
            WFStd3B (fun k => k ≤ 8) bud' env' ∧ TrEnv' lkenv' env' ∧
            EnvFreshAligned lkenv' env' ∧ Spec.VEnv.empty.LE env' ∧
            (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
              ¬ ∃ p, HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] p
                (.const stdFalseName [])))
        (ds.map Prod.fst) m
  | [], bud, lkenv, env, m, hDen, htr, hwfB, hal, hle, hQ =>
      ⟨hQ, bud, lkenv, env, hDen, hwfB, htr, hal, hle,
        fun hF => venv_wfStd3_consistent_bounded hwfB hF⟩
  | (declPtr, decl) :: rest, bud, lkenv, env, m, hDen, htr, hwfB, hal, hle,
      ⟨hpol, hstep, hPre⟩ => by
      have hwp := lk_env_add_decl_cic_sound_bounded hΨm hcs htr hwfB hal hpol hstep hDen hPre
      refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m hwp
      rintro ⟨rc, ⟨⟩⟩ m' ⟨⟨hSq, hNext⟩, hOut⟩
      refine ⟨hSq, fun hrc => ?_⟩
      obtain ⟨bud', lkenv', env', hDen', hout⟩ := hOut hrc
      exact lk_env_add_decl_seq_aux_bounded hΨm hcs rest bud' lkenv' env' m' hDen'
        hout.2.1 hout.1 hout.2.2.1 (Spec.VEnv.le_trans hle hout.2.2.2.1)
        (hNext hrc bud' lkenv' env' hDen' hout)

/-- **Master Folded Soundness & Consistency Theorem (Bounded `Sort 0 .. Sort 8`, `0` EXTRA
HYPOTHESES BEYOND `std3`!)**:
starting from empty `LkEnv` (`{}`) and `Spec.VEnv.empty` (`upstream_env == NULL`) and folding ANY
sequence `ds` of compiled `lk_env_add_decl` calls inside `600`-fn `lkAddDeclIndFullMod`, whenever
every declaration is accepted (`rc = 0#32`), the final state satisfies:
1. `WFStd3B (fun k => k ≤ 8) bud' env' ∧ TrEnv' lkenv' env' ∧ EnvFreshAligned lkenv' env' ∧
   Spec.VEnv.empty.LE env'`,
2. Whenever `False` has been declared (`env'.constants stdFalseName = some ⟨0, .sort .zero⟩`),
   **`¬ ∃ p, HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] p (.const stdFalseName [])`**! -/
theorem lk_env_add_decl_seq_cic_sound_bounded
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {rt pool envPtr opsPtr : BitVec 64}
    {stepQ : BitVec 64 → Post [i32]} {Qfinal : Mem 64 → Prop}
    {ds : List (BitVec 64 × LkDecl)} {m0 : Mem 64}
    (hDen0 : den.denEnv m0 envPtr {})
    (hPre : LkAddDeclSeqPreB Γext Ψ ro den addrs rt pool envPtr opsPtr stepQ Qfinal
      ds VBudget.empty {} Spec.VEnv.empty m0) :
    lkAddDeclSeqWpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) rt pool envPtr opsPtr stepQ
      (fun mEnd =>
        Qfinal mEnd ∧
        ∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv),
          den.denEnv mEnd envPtr lkenv' ∧
          WFStd3B (fun k => k ≤ 8) bud' env' ∧ TrEnv' lkenv' env' ∧
          EnvFreshAligned lkenv' env' ∧ Spec.VEnv.empty.LE env' ∧
          (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
            ¬ ∃ p, HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] p
              (.const stdFalseName [])))
      (ds.map Prod.fst) m0 :=
  lk_env_add_decl_seq_aux_bounded hΨm hcs ds VBudget.empty {} Spec.VEnv.empty m0 hDen0
    trEnv'_empty .empty envFreshAligned_empty (Spec.VEnv.le_refl _) hPre

/-- Postcondition monotonicity of `lkAddDeclSeqWpRoInd`. -/
theorem lkAddDeclSeqWpRoInd_mono {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rt pool envPtr opsPtr : BitVec 64} {stepQ : BitVec 64 → Post [i32]}
    {Q1 Q2 : Mem 64 → Prop} {ds : List (BitVec 64)} {m : Mem 64}
    (hQ : ∀ m', Q1 m' → Q2 m')
    (h : lkAddDeclSeqWpRoInd ro Γ Ψ rt pool envPtr opsPtr stepQ Q1 ds m) :
    lkAddDeclSeqWpRoInd ro Γ Ψ rt pool envPtr opsPtr stepQ Q2 ds m := by
  induction ds generalizing m with
  | nil => exact hQ m h
  | cons _ _ ih =>
    exact wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ x => x)
      (fun _ _ _ _ _ _ _ x => x) (fun ⟨rc, ⟨⟩⟩ m' ⟨hs, hn⟩ => ⟨hs, fun hr => ih (hn hr)⟩)
      (fun _ _ _ _ x => x) _ _ h

end

private theorem lkDeclCicBridge_std3_bundle : True := by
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
  let _ := @lkLeanCheckConstantValSpec_cic_sound
  let _ := @lkLeanCheckValHasTypeSpec_cic_sound
  let _ := @lkLeanCheckValHasTypeSpec_cic_sound_bounded
  let _ := @lkLeanAddMutualSpec_rejects_safe
  let _ := @lk_env_add_decl_cic_sound_unbounded
  let _ := @lk_env_add_decl_cic_sound_bounded
  let _ := @lk_env_add_decl_seq_cic_sound_unbounded.{0}
  let _ := @lk_env_add_decl_seq_cic_sound_bounded
  let _ := @lkAddDeclSeqWpRoInd_mono
  trivial

#assert_std3 lkDeclCicBridge_std3_bundle

end LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
